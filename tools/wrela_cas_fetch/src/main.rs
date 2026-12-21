#![forbid(unsafe_code)]
mod manifest;
mod seed_ipc;

use holw_sdk::v2::{hv2_tagged, Digest128, DIGEST_ALG_NAME_V2, LEDGER_RECORD_BYTES};
use seed_ipc::{
    append_ledger_record, atomic_write_checked, build_snapshot, cas_blob_path, replay_ledger,
    SeedProcess, MAX_IPC_BYTES, TAG_MODULE, TAG_WEIGHTS,
};
use std::io::{Read, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::{env, fs, process};

fn default_cas() -> PathBuf {
    env::var("WRELA_CAS_DIR").ok().filter(|s| !s.is_empty()).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("./cas"))
}

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c { '"' => out.push_str("\\\""), '\\' => out.push_str("\\\\"), '\n' => out.push_str("\\n"), c => out.push(c) }
    }
    out
}

fn cmd_put(is_weights: bool, args: &[String]) -> Result<String, String> {
    let (mut file, mut cas, mut i) = (None, default_cas(), 0);
    while i < args.len() {
        match args[i].as_str() {
            "--cas" => { cas = PathBuf::from(args.get(i + 1).ok_or("missing --cas")?); i += 2; }
            s if !s.starts_with('-') && file.is_none() => { file = Some(PathBuf::from(s)); i += 1; }
            other => return Err(format!("unexpected arg '{other}'")),
        }
    }
    let src = file.ok_or("missing input file")?;
    let bytes = fs::read(&src).map_err(|e| format!("read {}: {e}", src.display()))?;
    if is_weights {
        let ok = bytes.len() >= 12 && &bytes[..4] == b"W5WT" && bytes[4] == 2 && bytes[5] <= 2 && bytes[6..8] == [0, 0]
            && u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize + 12 == bytes.len();
        if !ok { return Err("invalid W5WT weights header or length".into()); }
    }
    let (tag, sub, ext) = if is_weights { (TAG_WEIGHTS, "v2/weights", "w5wt") } else { (TAG_MODULE, "v2/modules", "wasm") };
    let digest = hv2_tagged(tag, &bytes);
    let sha512 = digest.sha512_hex();
    let dst = cas.join(sub).join(format!("{sha512}.{ext}"));
    atomic_write_checked(&dst, &bytes)?;
    Ok(format!("{{\"schema_version\":1,\"digest_alg\":\"{DIGEST_ALG_NAME_V2}\",\"digest\":\"{}\",\"sha512\":\"{sha512}\",\"path\":\"{}\"}}", digest.to_hex(), json_esc(&dst.to_string_lossy())))
}

fn parse_cas_only(args: &[String]) -> Result<PathBuf, String> {
    let (mut cas, mut i) = (default_cas(), 0);
    while i < args.len() {
        if args[i] == "--cas" { cas = PathBuf::from(args.get(i + 1).ok_or("missing --cas")?); i += 2; }
        else { return Err(format!("unexpected arg '{}'", args[i])); }
    }
    Ok(cas)
}

fn cmd_snapshot(args: &[String]) -> Result<String, String> {
    let cas = parse_cas_only(args)?;
    let mut seed = SeedProcess::spawn()?;
    let idx = replay_ledger(&cas, &mut seed)?;
    let s = build_snapshot(&cas, &mut seed, &idx)?;
    Ok(format!("{{\"schema_version\":1,\"digest_alg\":\"{DIGEST_ALG_NAME_V2}\",\"tip\":\"{}\",\"entries\":{},\"n_thms\":{},\"n_checkers\":{},\"snap_digest\":\"{}\",\"path\":\"{}\"}}",
        s.tip.to_hex(), s.n_entries, s.n_thms, s.n_checkers, s.snap_digest.to_hex(), json_esc(&s.path.to_string_lossy())))
}

fn write_ipc_resp(stream: &mut UnixStream, status: i32, payload: &[u8]) -> Result<(), String> {
    let mut hdr = [0u8; 8];
    hdr[..4].copy_from_slice(&status.to_le_bytes());
    hdr[4..8].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    stream.write_all(&hdr).map_err(|e| e.to_string())?;
    if !payload.is_empty() { stream.write_all(payload).map_err(|e| e.to_string())?; }
    stream.flush().map_err(|e| e.to_string())
}

fn handle_client(mut stream: UnixStream, cas: &Path, seed: &mut SeedProcess, idx: &mut seed_ipc::CasIndex) {
    loop {
        let mut hdr = [0u8; 8];
        if stream.read_exact(&mut hdr).is_err() { return; }
        let (cmd, len) = (hdr[0], u32::from_le_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]) as usize);
        if hdr[1..4] != [0, 0, 0] || len > MAX_IPC_BYTES || cmd == 0 || cmd == 4 { let _ = write_ipc_resp(&mut stream, -1, &[]); return; }
        let mut payload = vec![0u8; len];
        if len > 0 && stream.read_exact(&mut payload).is_err() { return; }
        let Ok((st, resp)) = seed.raw_req(cmd, &payload) else { let _ = write_ipc_resp(&mut stream, -100, &[]); return; };
        if st == 0 && (1..=3).contains(&cmd) && resp.len() == 128 + LEDGER_RECORD_BYTES {
            let (mut res_d, mut rec, mut blob_d) = ([0u8; 128], [0u8; LEDGER_RECORD_BYTES], [0u8; 128]);
            res_d.copy_from_slice(&resp[..128]);
            rec.copy_from_slice(&resp[128..]);
            blob_d.copy_from_slice(&rec[16..144]);
            let persist = cas_blob_path(cas, rec[12], &Digest128(blob_d))
                .and_then(|bp| atomic_write_checked(&bp, &payload))
                .and_then(|()| append_ledger_record(cas, &rec));
            if persist.is_err() { let _ = write_ipc_resp(&mut stream, -100, &[]); return; }
            idx.last_record = rec;
            idx.n_entries += 1;
            idx.track_blob(rec[12], &payload, &res_d);
            let _ = build_snapshot(cas, seed, idx);
        }
        if write_ipc_resp(&mut stream, st, &resp).is_err() { return; }
    }
}

fn cmd_daemon(args: &[String]) -> Result<(), String> {
    let cas = parse_cas_only(args)?;
    let mut seed = SeedProcess::spawn()?;
    let mut idx = replay_ledger(&cas, &mut seed)?;
    fs::create_dir_all(cas.join("v2")).map_err(|e| format!("mkdir: {e}"))?;
    let _ = build_snapshot(&cas, &mut seed, &idx)?;
    let sock = cas.join("v2/seed.sock");
    if sock.exists() { let _ = fs::remove_file(&sock); }
    let listener = UnixListener::bind(&sock).map_err(|e| format!("bind {}: {e}", sock.display()))?;
    for conn in listener.incoming().flatten() { handle_client(conn, &cas, &mut seed, &mut idx); }
    Ok(())
}

fn cmd_fetch(args: &[String]) -> Result<String, String> {
    let (mut mpath, mut cas, mut sdir, mut vg, mut i) = (PathBuf::from("archive/cas/manifest.json"), default_cas(), None, false, 0);
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => { mpath = PathBuf::from(args.get(i + 1).ok_or("missing --manifest")?); i += 2; }
            "--cas" => { cas = PathBuf::from(args.get(i + 1).ok_or("missing --cas")?); i += 2; }
            "--source-dir" => { sdir = Some(PathBuf::from(args.get(i + 1).ok_or("missing --source-dir")?)); i += 2; }
            "--verify-genesis" => { vg = true; i += 1; }
            other => return Err(format!("unexpected arg '{other}'")),
        }
    }
    manifest::run_fetch(&mpath, &cas, sdir.as_deref(), vg)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let sub = args.get(1).map(String::as_str).unwrap_or("");
    let rest = if args.len() > 2 { &args[2..] } else { &[] };
    let res = match sub {
        "put-module" => cmd_put(false, rest),
        "put-weights" => cmd_put(true, rest),
        "snapshot" => cmd_snapshot(rest),
        "daemon" => cmd_daemon(rest).map(|()| String::new()),
        "fetch" => cmd_fetch(rest),
        _ => Err("usage: wrela-cas-fetch <put-module|put-weights|snapshot|daemon|fetch> ...".into()),
    };
    match res {
        Ok(out) => if !out.is_empty() { println!("{out}"); },
        Err(e) => { eprintln!("error: {e}"); process::exit(if e.contains("ERR_SNAPSHOT_COLD") { 3 } else { 1 }); }
    }
}
