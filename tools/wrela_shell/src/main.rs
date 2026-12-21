#![forbid(unsafe_code)]
mod engine;

use engine::{Engine, MAX_FRAME_BYTES};
use holw_sdk::v2::{bytes_to_hex, hv2_tagged, hv2_thm, Digest128, Sha512};
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::unix::net::UnixStream;
use std::path::{Component, Path, PathBuf};
use std::{cmp::Ordering, env, process::{self, Command, Stdio}, thread, time::{Duration, Instant}};

const PART_MASKS: [u16; 5] = [0x0E7, 0x000, 0x0B8, 0x080, 0x380];
const TAG_ACTIVE: &[u8] = b"WRELA-V2-ACTIVE\0";
const TAG_MODULE: &[u8] = b"WRELA-V2-MODULE\0";
const PROT_DIRS: &[&str] = &["core", "specs", "verification", ".githooks", ".github", ".agents", "scripts"];

fn rd32(b: &[u8]) -> Option<u32> { Some(u32::from_le_bytes(b.get(..4)?.try_into().ok()?)) }
fn rd64(b: &[u8]) -> Option<u64> { Some(u64::from_le_bytes(b.get(..8)?.try_into().ok()?)) }
fn rd_bytes<'a>(b: &'a [u8], off: &mut usize) -> Option<&'a [u8]> {
    let n = rd32(b.get(*off..)?)? as usize;
    let s = b.get(*off + 4..(*off + 4).checked_add(n)?)?;
    *off += 4 + n; Some(s)
}
fn rd_str<'a>(b: &'a [u8], off: &mut usize) -> Option<&'a str> { std::str::from_utf8(rd_bytes(b, off)?).ok() }
fn rd_str_bytes(b: &[u8]) -> Option<(&str, &[u8])> { let mut o = 0; let pair = (rd_str(b, &mut o)?, rd_bytes(b, &mut o)?); (o == b.len()).then_some(pair) }
fn wr_str(dst: &mut Vec<u8>, s: &str) { dst.extend_from_slice(&(s.len() as u32).to_le_bytes()); dst.extend_from_slice(s.as_bytes()); }

fn enc_w5in(kind: u8, st: u8, seq: u32, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + body.len());
    out.extend_from_slice(&[b'W', b'5', b'I', b'N', kind, st, 0, 0]);
    out.extend_from_slice(&seq.to_le_bytes()); out.extend_from_slice(&(body.len() as u32).to_le_bytes()); out.extend_from_slice(body);
    out
}

fn ipc_resp(st: i32, pl: &[u8]) -> Vec<u8> {
    let mut r = Vec::with_capacity(8 + pl.len());
    r.extend_from_slice(&st.to_le_bytes()); r.extend_from_slice(&(pl.len() as u32).to_le_bytes()); r.extend_from_slice(pl);
    r
}

fn fail_closed(cas: &str, s_act: &Digest128, ctx: (u32, u8, u8), code: &str, head: &[u8], exit: i32) -> ! {
    let log = env::var("WRELA_FAIL_TRACE_LOG").ok().filter(|s| !s.is_empty()).map(PathBuf::from).unwrap_or_else(|| Path::new(cas).join("fail_closed.jsonl"));
    if let Some(p) = log.parent().filter(|p| !p.as_os_str().is_empty()) { let _ = fs::create_dir_all(p); }
    let line = format!("{{\"schema_version\":1,\"kind\":\"fail_closed_external\",\"seq\":{},\"part_id\":{},\"tag\":{},\"code\":\"{code}\",\"frame_head_hex\":\"{}\",\"s_active\":\"{}\"}}\n", ctx.0, ctx.1, ctx.2, bytes_to_hex(&head[..head.len().min(32)]), s_act.to_hex());
    if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(&log) { let _ = f.write_all(line.as_bytes()).and_then(|_| f.flush()); }
    process::exit(exit);
}

fn atomic_write(path: &Path, data: &[u8]) -> io::Result<()> {
    if let Some(p) = path.parent().filter(|p| !p.as_os_str().is_empty()) { fs::create_dir_all(p)?; }
    let tmp = PathBuf::from(format!("{}.wtmp.{}", path.display(), process::id()));
    let mut f = File::create(&tmp)?;
    f.write_all(data).and_then(|_| f.sync_all())?;
    drop(f); fs::rename(&tmp, path)
}

fn norm_path(base: &Path, raw: &Path) -> Vec<OsString> {
    let mut st: Vec<OsString> = Vec::new();
    for c in (!raw.is_absolute()).then(|| base.components()).into_iter().flatten().chain(raw.components()) {
        match c {
            Component::CurDir => {}
            Component::ParentDir => { if st.len() > 1 || (st.len() == 1 && st[0] != "/") { st.pop(); } }
            Component::RootDir => { st.clear(); st.push(c.as_os_str().to_os_string()); }
            Component::Normal(_) | Component::Prefix(_) => st.push(c.as_os_str().to_os_string()),
        }
    }
    st
}

fn valid_write_path(p: &str, cas: &str, forbid_curated: bool) -> bool {
    if p.is_empty() || p.starts_with('/') || p.contains('\0') || p.contains('\\') || p.split('/').any(|c| c.is_empty() || c == "." || c == ".." || c == ".git") { return false; }
    if p == "AGENTS.md" || p == "rust-toolchain.toml" || p.starts_with("docs/tcb.") || PROT_DIRS.iter().any(|d| p == *d || p.starts_with(&format!("{d}/"))) { return false; }
    if forbid_curated && (p == "archive/catalog/curated" || p.starts_with("archive/catalog/curated/")) { return false; }
    env::current_dir().map(|cwd| { let (c, t) = (norm_path(&cwd, Path::new(cas)), norm_path(&cwd, &cwd.join(p))); !c.is_empty() && !t.starts_with(&c) }).unwrap_or(false)
}

fn fetch_bin() -> PathBuf {
    env::var("WRELA_CAS_FETCH_BIN").ok().filter(|s| !s.is_empty()).map(PathBuf::from)
        .or_else(|| env::current_exe().ok()?.parent().map(|d| d.join("wrela-cas-fetch")).filter(|p| p.is_file()))
        .unwrap_or_else(|| PathBuf::from("wrela-cas-fetch"))
}

fn seed_bin() -> String {
    ["WRELA_HOLW_SEED_BIN", "HOLW_SEED_BIN"].iter().find_map(|k| env::var(k).ok().filter(|s| !s.is_empty()))
        .unwrap_or_else(|| if Path::new("core/seed/build/holw-seed").is_file() { "core/seed/build/holw-seed" } else { "core/seed/holw-seed" }.into())
}

fn snap_query(cas: &str, cmd: u8, pl: &[u8]) -> Option<Vec<u8>> {
    if cmd == 8 { return None; }
    let snap = fs::read(Path::new(cas).join("v2/snapshot.wsn2")).ok()?;
    if snap.len() < 688 || &snap[..8] != b"WSN2\x02\x02\x00\x00" { return None; }
    let (ne, nt, nc, plen) = (rd64(&snap[136..144])?, rd32(&snap[544..548])? as usize, rd32(&snap[548..552])? as usize, rd64(&snap[552..560])? as usize);
    let poff = 560usize.checked_add(nt.checked_mul(144)?)?.checked_add(nc.checked_mul(264)?)?;
    if poff.checked_add(plen)?.checked_add(128)? != snap.len() { return None; }
    let lp = Path::new(cas).join("v2/ledger.bin");
    if ne == 0 {
        let len = match fs::metadata(&lp) { Ok(m) => m.len(), Err(e) if e.kind() == io::ErrorKind::NotFound => 0, Err(_) => return None };
        if snap[144..416] != [0u8; 272] || len != 0 { return None; }
    } else {
        let (mut lf, mut tail) = (File::open(&lp).ok()?, [0u8; 272]);
        if lf.metadata().ok()?.len() != ne.checked_mul(272)? || lf.seek(SeekFrom::End(-272)).is_err() || lf.read_exact(&mut tail).is_err() || tail != snap[144..416] { return None; }
    }
    match cmd {
        7 if pl.is_empty() => Some(ipc_resp(0, &snap[8..144])),
        9 if pl.is_empty() => Some(if snap[416..544] == [0u8; 128] { ipc_resp(-9, &[]) } else { ipc_resp(0, &snap[416..544]) }),
        5 | 6 if pl.len() == 128 => {
            let (mut lo, mut hi) = (0usize, nt);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let off = 560 + mid * 144;
                match snap[off..off + 128].cmp(pl) {
                    Ordering::Less => lo = mid + 1,
                    Ordering::Greater => hi = mid,
                    Ordering::Equal => {
                        if cmd == 5 { return Some(ipc_resp(0, &[1])); }
                        let (ax, cl, co) = (rd32(&snap[off + 128..])?, rd32(&snap[off + 132..])? as usize, rd64(&snap[off + 136..])? as usize);
                        let canon = (co.checked_add(cl)? <= plen).then(|| &snap[poff + co..poff + co + cl])?;
                        if hv2_thm(canon).0 != pl { return None; }
                        let mut p = Vec::with_capacity(4 + cl);
                        p.extend_from_slice(&ax.to_le_bytes()); p.extend_from_slice(canon);
                        return Some(ipc_resp(0, &p));
                    }
                }
            }
            Some(if cmd == 5 { ipc_resp(0, &[0]) } else { ipc_resp(-3, &[]) })
        }
        _ => None,
    }
}

fn daemon_ipc(cas: &str, req: &[u8]) -> Vec<u8> {
    let sock = Path::new(cas).join("v2/seed.sock");
    let mut s = match UnixStream::connect(&sock) {
        Ok(s) => s,
        Err(_) => {
            let Ok(mut ch) = Command::new(fetch_bin()).args(["daemon", "--cas", cas]).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn() else { return ipc_resp(-100, &[]); };
            let dl = Instant::now() + Duration::from_secs(30);
            loop {
                if let Ok(s) = UnixStream::connect(&sock) { break s; }
                if ch.try_wait().ok().flatten().is_some() || Instant::now() >= dl { return ipc_resp(-100, &[]); }
                thread::sleep(Duration::from_millis(10));
            }
        }
    };
    let mut hdr = [0u8; 8];
    if s.write_all(req).is_err() || s.read_exact(&mut hdr).is_err() { return ipc_resp(-100, &[]); }
    let rlen = rd32(&hdr[4..8]).unwrap_or(u32::MAX) as usize;
    if rlen > MAX_FRAME_BYTES { return ipc_resp(-100, &[]); }
    let mut out = vec![0u8; 8 + rlen];
    out[..8].copy_from_slice(&hdr);
    if rlen > 0 && s.read_exact(&mut out[8..]).is_err() { return ipc_resp(-100, &[]); }
    out
}

fn main() {
    let argv: Vec<String> = env::args().collect();
    if argv.get(1).map(String::as_str) == Some("cas") { process::exit(Command::new(fetch_bin()).args(&argv[2..]).status().ok().and_then(|s| s.code()).unwrap_or(70)); }
    let cas = argv.windows(2).find(|w| w[0] == "--cas").map(|w| w[1].clone()).or_else(|| env::var("WRELA_CAS_DIR").ok().filter(|s| !s.is_empty())).unwrap_or_else(|| "./cas".into());
    let ptr = fs::read_to_string(Path::new(&cas).join("v2/active.ptr")).unwrap_or_else(|_| fail_closed(&cas, &Digest128::ZERO, (0, 0, 0), "INTEGRITY", &[], 71));
    let s_act = Digest128::from_hex(ptr.strip_suffix('\n').unwrap_or(&ptr)).unwrap_or_else(|_| fail_closed(&cas, &Digest128::ZERO, (0, 0, 0), "INTEGRITY", &[], 71));
    let fail = |seq, part, tag, code, head: &[u8], ex| -> ! { fail_closed(&cas, &s_act, (seq, part, tag), code, head, ex) };
    let wam = fs::read(Path::new(&cas).join(format!("v2/active/{}.wam", s_act.sha512_hex()))).unwrap_or_else(|_| fail(0, 0, 0, "INTEGRITY", &[], 71));
    if wam.len() != 656 || &wam[..8] != b"WAM2\x02\x02\x00\x00" || hv2_tagged(TAG_ACTIVE, &wam) != s_act { fail(0, 0, 0, "INTEGRITY", &[], 71); }
    let mod_dig = Digest128(wam[8..136].try_into().unwrap_or([0; 128]));
    let wasm = fs::read(Path::new(&cas).join(format!("v2/modules/{}.wasm", mod_dig.sha512_hex()))).unwrap_or_else(|_| fail(0, 0, 0, "INTEGRITY", &[], 71));
    let mod_ok = if env::var("WRELA_VERIFY_FULL").ok().as_deref() == Some("1") { hv2_tagged(TAG_MODULE, &wasm) == mod_dig } else { let mut h = Sha512::new(); h.update(TAG_MODULE); h.update(&wasm); h.finalize() == mod_dig.sha512_bytes() };
    if !mod_ok { fail(0, 0, 0, "INTEGRITY", &[], 71); }
    let mut eng = Engine::load(&wasm).unwrap_or_else(|c| fail(0, 0, 0, c, &[], 70));
    let mut start = Vec::new();
    wr_str(&mut start, &cas); start.extend_from_slice(&s_act.0); start.extend_from_slice(&(argv.len() as u32).to_le_bytes());
    for a in &argv { wr_str(&mut start, a); }
    let (mut next_in, mut exp_seq) = (enc_w5in(1, 0, 0, &start), 1u32);
    loop {
        let out = eng.step(&next_in).unwrap_or_else(|c| fail(exp_seq, 0, 0, c, &[], 70));
        if out.len() < 16 { fail(exp_seq, 0, 0, "BAD_LEN", &out, 70); }
        let (tag, part, flags, seq, blen) = (out[4], out[5], u16::from_le_bytes([out[6], out[7]]), rd32(&out[8..12]).unwrap_or(0), rd32(&out[12..16]).unwrap_or(u32::MAX) as usize);
        if &out[..4] != b"W5EF" { fail(seq, part, tag, "BAD_MAGIC", &out, 70); }
        if flags != 0 { fail(seq, part, tag, "RESERVED_NONZERO", &out, 70); }
        if seq != exp_seq { fail(seq, part, tag, "BAD_SEQ", &out, 70); }
        if blen > MAX_FRAME_BYTES || 16 + blen != out.len() { fail(seq, part, tag, "BAD_LEN", &out, 70); }
        if tag > 9 { fail(seq, part, tag, "UNKNOWN_TAG", &out, 70); }
        if part as usize >= PART_MASKS.len() || (PART_MASKS[part as usize] & (1u16 << tag)) == 0 { fail(seq, part, tag, "UNAUTHORIZED_PART", &out, 70); }
        let (body, mut st, mut rep) = (&out[16..], 0u8, Vec::new());
        match tag {
            0x00 => { let code = (body.len() == 4).then(|| rd32(body)).flatten().unwrap_or_else(|| fail(seq, part, tag, "BAD_LEN", &out, 70)); if code > 63 { fail(seq, part, tag, "BAD_EXIT_CODE", &out, 70); } else { process::exit(code as i32); } }
            0x01 => { let mut o = 0; let p = rd_str(body, &mut o).filter(|s| o == body.len() && !s.is_empty() && !s.contains('\0')).unwrap_or_else(|| fail(seq, part, tag, "BAD_PATH", &out, 70)); match fs::metadata(p) { Ok(m) if m.len() as usize <= MAX_FRAME_BYTES => match fs::read(p) { Ok(b) => rep = b, Err(_) => st = 1 }, Err(e) if e.kind() == io::ErrorKind::NotFound => st = 2, _ => st = 1 } }
            0x02 => { let (p, d) = rd_str_bytes(body).unwrap_or_else(|| fail(seq, part, tag, "BAD_LEN", &out, 70)); if !valid_write_path(p, &cas, false) { fail(seq, part, tag, "BAD_PATH", &out, 70); } else if atomic_write(Path::new(p), d).is_err() { st = 1; } }
            0x03..=0x05 => {
                if body.len() < 8 || rd32(&body[4..8]).unwrap_or(u32::MAX) as usize + 8 != body.len() { fail(seq, part, tag, "BAD_LEN", &out, 70); }
                if body[1..4] != [0, 0, 0] { fail(seq, part, tag, "RESERVED_NONZERO", &out, 70); }
                let cmd = body[0];
                if !((tag == 3 && (cmd == 1 || cmd == 3)) || (tag == 4 && cmd == 2) || (tag == 5 && (5..=9).contains(&cmd))) { fail(seq, part, tag, "BAD_IPC_CMD", &out, 70); }
                rep = if tag == 5 { snap_query(&cas, cmd, &body[8..]).unwrap_or_else(|| daemon_ipc(&cas, body)) } else { daemon_ipc(&cas, body) };
            }
            0x06 => {
                let mut o = 384usize;
                let wam2 = (body.len() >= 388).then(|| rd_bytes(body, &mut o)).flatten().filter(|w| o == body.len() && w.len() == 656 && &w[..8] == b"WAM2\x02\x02\x00\x00").unwrap_or_else(|| fail(seq, part, tag, "BAD_LEN", &out, 70));
                let s_new = hv2_tagged(TAG_ACTIVE, wam2);
                let wp = Path::new(&cas).join(format!("v2/active/{}.wam", s_new.sha512_hex()));
                if wp.exists() && fs::read(&wp).ok().as_deref() != Some(wam2) { fail(seq, part, tag, "INTEGRITY", &out, 71); }
                if atomic_write(&wp, wam2).is_err() { fail(seq, part, tag, "HOST_FAULT", &out, 70); }
                let (lbin, ptr_p, s_hex) = (env::var("WRELA_LAUNCHER_BIN").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| "specs/policy/launcher".into()), Path::new(&cas).join("v2/active.ptr"), s_new.to_hex());
                let rc = Command::new(&lbin).args(["--cas", &cas, "--pointer", &ptr_p.to_string_lossy(), "--holw-seed", &seed_bin(), "--policy", &bytes_to_hex(&body[..128]), "--contract", &bytes_to_hex(&body[128..256]), "--cur", &bytes_to_hex(&body[256..384]), "--new", &s_hex, "--target", &s_hex]).status().ok().and_then(|s| s.code()).unwrap_or(127) as u32;
                rep.extend_from_slice(&rc.to_le_bytes());
            }
            0x07 => { let mut o = 4usize; let (sid, d) = rd32(body).and_then(|s| rd_bytes(body, &mut o).map(|d| (s, d))).filter(|_| o == body.len()).unwrap_or_else(|| fail(seq, part, tag, "BAD_LEN", &out, 70)); let res = match sid { 1 => io::stdout().write_all(d).and_then(|_| io::stdout().flush()), 2 => io::stderr().write_all(d).and_then(|_| io::stderr().flush()), _ => fail(seq, part, tag, "BAD_KIND", &out, 70) }; if res.is_err() { st = 1; } }
            0x08 => { let sp = Path::new(&cas).join("scratch/conjectures.jsonl"); let _ = sp.parent().map(fs::create_dir_all); if OpenOptions::new().create(true).append(true).open(&sp).and_then(|mut f| { f.write_all(body)?; if !body.ends_with(b"\n") { f.write_all(b"\n")?; } f.flush() }).is_err() { st = 1; } }
            0x09 => { let (dst, d) = rd_str_bytes(body).unwrap_or_else(|| fail(seq, part, tag, "BAD_LEN", &out, 70)); if dst == "-" { if io::stdout().write_all(d).and_then(|_| io::stdout().flush()).is_err() { st = 1; } } else if !valid_write_path(dst, &cas, true) { fail(seq, part, tag, "BAD_PATH", &out, 70); } else if atomic_write(Path::new(dst), d).is_err() { st = 1; } }
            _ => unreachable!(),
        }
        exp_seq = exp_seq.checked_add(1).unwrap_or_else(|| fail(seq, part, tag, "BAD_SEQ", &out, 70));
        next_in = enc_w5in(2, st, seq, &rep);
    }
}
