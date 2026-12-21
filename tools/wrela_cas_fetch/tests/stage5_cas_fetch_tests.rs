use holw_sdk::v2::{
    hv2_file_untagged, hv2_holb, hv2_tagged, Digest128, LEDGER_RECORD_BYTES,
};
use std::fs;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "wrela_cas_fetch_test_{tag}_{}_{}",
            std::process::id(),
            DIR_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir temp");
        Self(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct ChildGuard(Child);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fetch_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela-cas-fetch"))
}

fn build_holw_seed(out_dir: &Path) -> PathBuf {
    let seed_dir = repo_root().join("core/seed");
    let bin = out_dir.join("holw-seed");
    let out = Command::new("cc")
        .args(["-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2"])
        .arg(seed_dir.join("hol.c"))
        .arg(seed_dir.join("vm.c"))
        .arg(seed_dir.join("ledger.c"))
        .arg(seed_dir.join("hash.c"))
        .arg(seed_dir.join("main.c"))
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("compile holw-seed");
    assert!(
        out.status.success(),
        "cc holw-seed failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    bin
}

fn refl_holb(fvar_id: u32) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(b"HOLB\x02\x02\x00\x00");
    b.extend_from_slice(&3u32.to_le_bytes());
    b.push(0x01);
    b.extend_from_slice(&0u32.to_le_bytes());
    b.extend_from_slice(&0u16.to_le_bytes());
    b.push(0x11);
    b.extend_from_slice(&fvar_id.to_le_bytes());
    b.extend_from_slice(&0u32.to_le_bytes());
    b.push(0x20);
    b.extend_from_slice(&0u32.to_le_bytes());
    b
}

fn ipc_roundtrip(sock: &Path, cmd: u8, payload: &[u8]) -> (i32, Vec<u8>) {
    let mut s = UnixStream::connect(sock).expect("connect seed.sock");
    let mut hdr = [0u8; 8];
    hdr[0] = cmd;
    hdr[4..8].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    s.write_all(&hdr).expect("write hdr");
    if !payload.is_empty() {
        s.write_all(payload).expect("write payload");
    }
    s.flush().expect("flush");
    let mut rh = [0u8; 8];
    s.read_exact(&mut rh).expect("read resp hdr");
    let st = i32::from_le_bytes([rh[0], rh[1], rh[2], rh[3]]);
    let rlen = u32::from_le_bytes([rh[4], rh[5], rh[6], rh[7]]) as usize;
    let mut resp = vec![0u8; rlen];
    if rlen > 0 {
        s.read_exact(&mut resp).expect("read resp body");
    }
    (st, resp)
}

fn wait_for_sock(sock: &Path) {
    let dl = Instant::now() + Duration::from_secs(5);
    while Instant::now() < dl {
        if UnixStream::connect(sock).is_ok() {
            return;
        }
        thread::sleep(Duration::from_millis(10));
    }
    panic!("daemon socket {} never became ready", sock.display());
}

#[test]
fn put_module_and_put_weights_store_and_validate() {
    let tmp = TempDir::new("put");
    let cas = tmp.path().join("cas");

    let mod_src = tmp.path().join("mod.wasm");
    let mod_bytes = b"\x00asm\x01\x00\x00\x00dummy-module-payload";
    fs::write(&mod_src, mod_bytes).unwrap();
    let expected_mod = hv2_tagged(b"WRELA-V2-MODULE\0", mod_bytes);

    let out = Command::new(fetch_bin())
        .args(["put-module", mod_src.to_str().unwrap(), "--cas", cas.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains(&format!("\"digest\":\"{}\"", expected_mod.to_hex())));
    assert!(stdout.contains(&format!("\"sha512\":\"{}\"", expected_mod.sha512_hex())));
    let mod_dst = cas.join(format!("v2/modules/{}.wasm", expected_mod.sha512_hex()));
    assert_eq!(fs::read(&mod_dst).unwrap(), mod_bytes);

    // Idempotent second put-module succeeds.
    let out2 = Command::new(fetch_bin())
        .args(["put-module", mod_src.to_str().unwrap(), "--cas", cas.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out2.status.success());

    // Valid W5WT weights file.
    let mut wt = Vec::new();
    wt.extend_from_slice(b"W5WT");
    wt.extend_from_slice(&[2u8, 1u8, 0u8, 0u8]);
    wt.extend_from_slice(&4u32.to_le_bytes());
    wt.extend_from_slice(&[1, 2, 3, 4]);
    let wt_src = tmp.path().join("w.w5wt");
    fs::write(&wt_src, &wt).unwrap();
    let expected_wt = hv2_tagged(b"WRELA-V2-WEIGHTS\0", &wt);

    let out_w = Command::new(fetch_bin())
        .args(["put-weights", wt_src.to_str().unwrap(), "--cas", cas.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out_w.status.success(), "stderr: {}", String::from_utf8_lossy(&out_w.stderr));
    let stdout_w = String::from_utf8(out_w.stdout).unwrap();
    assert!(stdout_w.contains(&format!("\"digest\":\"{}\"", expected_wt.to_hex())));
    let wt_dst = cas.join(format!("v2/weights/{}.w5wt", expected_wt.sha512_hex()));
    assert_eq!(fs::read(&wt_dst).unwrap(), wt);

    // Malformed W5WT rejected.
    let bad_wt = tmp.path().join("bad.w5wt");
    fs::write(&bad_wt, b"BAD!12345678").unwrap();
    let out_bad = Command::new(fetch_bin())
        .args(["put-weights", bad_wt.to_str().unwrap(), "--cas", cas.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out_bad.status.success());
}

#[test]
fn daemon_admit_snapshot_layout_and_err_snapshot_cold() {
    let tmp = TempDir::new("daemon");
    let seed = build_holw_seed(tmp.path());
    let cas = tmp.path().join("cas");
    fs::create_dir_all(&cas).unwrap();

    let daemon = ChildGuard(
        Command::new(fetch_bin())
            .args(["daemon", "--cas", cas.to_str().unwrap()])
            .env("WRELA_HOLW_SEED_BIN", &seed)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn daemon"),
    );
    let sock = cas.join("v2/seed.sock");
    wait_for_sock(&sock);

    // Initial TIP is zero.
    let (st, tip0) = ipc_roundtrip(&sock, 7, &[]);
    assert_eq!(st, 0);
    assert_eq!(tip0.len(), 136);
    assert_eq!(&tip0[..128], &[0u8; 128]);
    assert_eq!(u64::from_le_bytes(tip0[128..136].try_into().unwrap()), 0);

    // Forbidden QUIT (0) and REPLAY (4) rejected with -1.
    assert_eq!(ipc_roundtrip(&sock, 0, &[]).0, -1);
    assert_eq!(ipc_roundtrip(&sock, 4, &[0u8; 10]).0, -1);

    // Admit two distinct theorems via daemon.
    let h1 = refl_holb(11);
    let h2 = refl_holb(22);
    let (st1, r1) = ipc_roundtrip(&sock, 1, &h1);
    assert_eq!(st1, 0);
    assert_eq!(r1.len(), 128 + LEDGER_RECORD_BYTES);
    let thm1: [u8; 128] = r1[..128].try_into().unwrap();
    let (st2, r2) = ipc_roundtrip(&sock, 1, &h2);
    assert_eq!(st2, 0);
    let thm2: [u8; 128] = r2[..128].try_into().unwrap();

    // HAS_THM and THM_CANON work over Unix socket.
    let (st_h, resp_h) = ipc_roundtrip(&sock, 5, &thm1);
    assert_eq!((st_h, resp_h.as_slice()), (0, &[1u8][..]));
    let (st_c, resp_c) = ipc_roundtrip(&sock, 6, &thm2);
    assert_eq!(st_c, 0);
    assert!(resp_c.len() > 4);
    assert_eq!(u32::from_le_bytes(resp_c[..4].try_into().unwrap()), 0);

    // Stop daemon and verify standalone `snapshot` and `holw-seed replay`.
    drop(daemon);

    let snap_out = Command::new(fetch_bin())
        .args(["snapshot", "--cas", cas.to_str().unwrap()])
        .env("WRELA_HOLW_SEED_BIN", &seed)
        .output()
        .unwrap();
    assert!(
        snap_out.status.success(),
        "snapshot failed: {}",
        String::from_utf8_lossy(&snap_out.stderr)
    );

    // Verify WSN2 binary layout & trailer digest.
    let snap_bytes = fs::read(cas.join("v2/snapshot.wsn2")).unwrap();
    assert!(snap_bytes.len() > 688);
    assert_eq!(&snap_bytes[..8], b"WSN2\x02\x02\x00\x00");
    let n_entries = u64::from_le_bytes(snap_bytes[136..144].try_into().unwrap());
    let n_thms = u32::from_le_bytes(snap_bytes[544..548].try_into().unwrap()) as usize;
    let n_chks = u32::from_le_bytes(snap_bytes[548..552].try_into().unwrap()) as usize;
    let pool_len = u64::from_le_bytes(snap_bytes[552..560].try_into().unwrap()) as usize;
    assert_eq!(n_entries, 2);
    assert_eq!(n_thms, 2);
    assert_eq!(n_chks, 0);
    let trailer_off = 560 + n_thms * 144 + n_chks * 264 + pool_len;
    assert_eq!(trailer_off + 128, snap_bytes.len());
    // Sorted unique theorem table.
    let d0 = &snap_bytes[560..560 + 128];
    let d1 = &snap_bytes[560 + 144..560 + 144 + 128];
    assert!(d0 < d1, "WSN2 theorem table must be strictly sorted");
    let want_trailer = hv2_tagged(b"WRELA-V2-SNAP\0", &snap_bytes[..trailer_off]);
    assert_eq!(&snap_bytes[trailer_off..], want_trailer.as_bytes());

    // Cold holw-seed replay agrees on tip & entries.
    let rep = Command::new(&seed)
        .args(["replay", "--cas", cas.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(rep.status.success());
    let rep_s = String::from_utf8(rep.stdout).unwrap();
    let tip_hex = Digest128(snap_bytes[8..136].try_into().unwrap()).to_hex();
    assert_eq!(rep_s.trim(), format!("tip {tip_hex} entries 2"));

    // Remove genesis blobs and confirm daemon fails with ERR_SNAPSHOT_COLD.
    for ent in fs::read_dir(cas.join("v2")).unwrap() {
        let ent = ent.unwrap();
        let name = ent.file_name().to_string_lossy().to_string();
        if ent.path().is_dir() && name.len() == 2 {
            fs::remove_dir_all(ent.path()).unwrap();
        }
    }
    let cold = Command::new(fetch_bin())
        .args(["daemon", "--cas", cas.to_str().unwrap()])
        .env("WRELA_HOLW_SEED_BIN", &seed)
        .output()
        .unwrap();
    assert_eq!(cold.status.code(), Some(3));
    let err_s = String::from_utf8_lossy(&cold.stderr);
    assert!(err_s.contains("ERR_SNAPSHOT_COLD"), "got stderr: {err_s}");
    assert!(err_s.contains("wrela cas fetch"), "got stderr: {err_s}");
}

#[test]
fn fetch_source_dir_verify_genesis_and_rejects_corruption() {
    let tmp = TempDir::new("fetch");
    let seed = build_holw_seed(tmp.path());
    let src_cas = tmp.path().join("src_cas");
    fs::create_dir_all(&src_cas).unwrap();

    // Populate source CAS via daemon.
    let daemon = ChildGuard(
        Command::new(fetch_bin())
            .args(["daemon", "--cas", src_cas.to_str().unwrap()])
            .env("WRELA_HOLW_SEED_BIN", &seed)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let sock = src_cas.join("v2/seed.sock");
    wait_for_sock(&sock);
    let h1 = refl_holb(101);
    let (st, r1) = ipc_roundtrip(&sock, 1, &h1);
    assert_eq!(st, 0);
    let (_, tip_resp) = ipc_roundtrip(&sock, 7, &[]);
    let tip_hex = Digest128(tip_resp[..128].try_into().unwrap()).to_hex();
    drop(daemon);

    let b1_dig = hv2_holb(&h1);
    let b1_rel = b1_dig.cas_rel_path("holb");
    let ledger_bytes = fs::read(src_cas.join("v2/ledger.bin")).unwrap();
    let ledger_dig = hv2_file_untagged(&ledger_bytes);
    assert_eq!(r1.len(), 128 + LEDGER_RECORD_BYTES);

    let manifest_path = tmp.path().join("manifest.json");
    let manifest_json = format!(
        "{{\n  \"schema_version\": 2,\n  \"digest_alg\": \"v2:sha512+sha3_512\",\n  \"tip\": \"{tip_hex}\",\n  \"entries\": 1,\n  \"ledger_path\": \"v2/ledger.bin\",\n  \"ledger_digest\": \"{}\",\n  \"blobs\": [\n    {{\"kind\": \"holb\", \"path\": \"{b1_rel}\", \"digest\": \"{}\"}}\n  ]\n}}\n",
        ledger_dig.to_hex(),
        b1_dig.to_hex()
    );
    fs::write(&manifest_path, &manifest_json).unwrap();

    // Positive fetch + --verify-genesis.
    let dst_cas = tmp.path().join("dst_cas");
    let ok_out = Command::new(fetch_bin())
        .args([
            "fetch",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--cas",
            dst_cas.to_str().unwrap(),
            "--source-dir",
            src_cas.to_str().unwrap(),
            "--verify-genesis",
        ])
        .env("WRELA_HOLW_SEED_BIN", &seed)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "fetch failed: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let ok_s = String::from_utf8(ok_out.stdout).unwrap();
    assert!(ok_s.contains("\"ok\":true"));
    assert!(ok_s.contains("\"verified_genesis\":true"));
    assert!(ok_s.contains(&format!("\"tip\":\"{tip_hex}\"")));

    // 1-byte flip in source blob MUST fail fetch and leave dst2 clean.
    let mut corrupt = fs::read(src_cas.join(&b1_rel)).unwrap();
    corrupt[0] ^= 0x01;
    fs::write(src_cas.join(&b1_rel), &corrupt).unwrap();
    let dst_cas2 = tmp.path().join("dst_cas2");
    let bad_out = Command::new(fetch_bin())
        .args([
            "fetch",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--cas",
            dst_cas2.to_str().unwrap(),
            "--source-dir",
            src_cas.to_str().unwrap(),
            "--verify-genesis",
        ])
        .env("WRELA_HOLW_SEED_BIN", &seed)
        .output()
        .unwrap();
    assert!(!bad_out.status.success());
    assert!(
        String::from_utf8_lossy(&bad_out.stderr).contains("v2 digest mismatch"),
        "stderr: {}",
        String::from_utf8_lossy(&bad_out.stderr)
    );
    assert!(!dst_cas2.join(&b1_rel).exists());
}
