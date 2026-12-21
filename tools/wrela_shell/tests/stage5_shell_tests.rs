use holw_sdk::v2::{
    hv2_holb, hv2_tagged, Digest128, C_B8, C_BCONS, C_BNIL, C_NIB_BASE, LEDGER_RECORD_BYTES,
};
use std::fs;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "wrela_shell_test_{tag}_{}_{}",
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

fn shell_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela-shell"))
}

fn fetch_bin() -> PathBuf {
    let sb = shell_bin();
    let cand = sb.parent().unwrap().join("wrela-cas-fetch");
    assert!(cand.is_file(), "wrela-cas-fetch binary missing next to wrela-shell at {}", cand.display());
    cand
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
        .expect("cc holw-seed");
    assert!(out.status.success(), "cc holw-seed: {}", String::from_utf8_lossy(&out.stderr));
    bin
}

fn build_launcher(out_dir: &Path) -> PathBuf {
    let pol_dir = repo_root().join("specs/policy");
    let seed_dir = repo_root().join("core/seed");
    let bin = out_dir.join("launcher");
    let out = Command::new("cc")
        .args(["-std=c99", "-pedantic", "-Wall", "-Wextra", "-Werror", "-O2"])
        .arg(format!("-I{}", pol_dir.display()))
        .arg(format!("-I{}", seed_dir.display()))
        .arg(pol_dir.join("launcher.c"))
        .arg(seed_dir.join("hash.c"))
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("cc launcher");
    assert!(out.status.success(), "cc launcher: {}", String::from_utf8_lossy(&out.stderr));
    bin
}

// ============================================================================
// Hand-assembled zero-import DetWasm stub module builder (ABI v5)
// ============================================================================

#[derive(Clone)]
enum ScriptStep {
    /// Emit exact raw bytes into `out_ptr` and return `bytes.len()`.
    Raw(Vec<u8>),
    /// Emit a valid W5EF EMIT_JSON (stream 1) wrapping the previous W5IN input frame.
    EchoInputAsEmitJson { seq: u32, part_id: u8 },
    /// Trap via `unreachable`.
    Trap,
}

fn uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn sleb(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        out.push(if done { b } else { b | 0x80 });
        if done {
            break;
        }
    }
}

fn write_sec(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_stub_wasm(steps: &[ScriptStep]) -> Vec<u8> {
    // Layout in 16-page (1 MiB) linear memory:
    //   0x1000..: script table:
    //     [0..4]: count (u32)
    //     for each step: [mode: u32 (0=Raw, 1=EchoEmitJson, 2=Trap), arg0: u32, arg1: u32, raw_bytes...]
    //     (for mode 0: arg0 = len, arg1 = 0, followed by len bytes;
    //      for mode 1: arg0 = seq, arg1 = part_id;
    //      for mode 2: arg0 = 0, arg1 = 0)
    //   0x40000..0x100000: bump arena (768 KiB)
    let mut script = Vec::new();
    let mut offsets = Vec::with_capacity(steps.len());
    let table_start: u32 = 0x1004;
    let mut cursor: u32 = table_start + (steps.len() as u32) * 4;
    let mut payload_blob = Vec::new();
    for s in steps {
        offsets.push(cursor);
        match s {
            ScriptStep::Raw(bytes) => {
                payload_blob.extend_from_slice(&0u32.to_le_bytes());
                payload_blob.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
                payload_blob.extend_from_slice(&0u32.to_le_bytes());
                payload_blob.extend_from_slice(bytes);
                cursor += 12 + bytes.len() as u32;
            }
            ScriptStep::EchoInputAsEmitJson { seq, part_id } => {
                payload_blob.extend_from_slice(&1u32.to_le_bytes());
                payload_blob.extend_from_slice(&seq.to_le_bytes());
                payload_blob.extend_from_slice(&u32::from(*part_id).to_le_bytes());
                cursor += 12;
            }
            ScriptStep::Trap => {
                payload_blob.extend_from_slice(&2u32.to_le_bytes());
                payload_blob.extend_from_slice(&0u32.to_le_bytes());
                payload_blob.extend_from_slice(&0u32.to_le_bytes());
                cursor += 12;
            }
        }
    }
    script.extend_from_slice(&(steps.len() as u32).to_le_bytes());
    for off in offsets {
        script.extend_from_slice(&off.to_le_bytes());
    }
    script.extend_from_slice(&payload_blob);
    assert!(0x1000 + script.len() < 0x40000, "script exceeds 252 KiB");

    let mut wasm = Vec::new();
    wasm.extend_from_slice(b"\0asm\x01\0\0\0");

    // Type section (id=1):
    //   0: () -> i32
    //   1: (i32) -> i32
    //   2: (i32, i32, i32, i32) -> i32
    let mut sec = Vec::new();
    uleb(&mut sec, 3);
    sec.extend_from_slice(&[0x60, 0, 1, 0x7f]);
    sec.extend_from_slice(&[0x60, 1, 0x7f, 1, 0x7f]);
    sec.extend_from_slice(&[0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f]);
    write_sec(&mut wasm, 1, &sec);

    // Function section (id=3): f0=type0, f1=type1, f2=type2
    write_sec(&mut wasm, 3, &[3, 0, 1, 2]);

    // Memory section (id=5): 1 memory, min=16 pages, max=4096 pages
    sec.clear();
    uleb(&mut sec, 1);
    sec.push(0x01);
    uleb(&mut sec, 16);
    uleb(&mut sec, 4096);
    write_sec(&mut wasm, 5, &sec);

    // Global section (id=6):
    //   g0: mut i32 = 0x40000 (bump ptr)
    //   g1: mut i32 = 0       (step index)
    //   g2: mut i32 = 0       (in_arena_base, captured after first alloc)
    sec.clear();
    uleb(&mut sec, 3);
    // g0
    sec.extend_from_slice(&[0x7f, 0x01, 0x41]);
    sleb(&mut sec, 0x40000);
    sec.push(0x0b);
    // g1
    sec.extend_from_slice(&[0x7f, 0x01, 0x41]);
    sleb(&mut sec, 0);
    sec.push(0x0b);
    // g2
    sec.extend_from_slice(&[0x7f, 0x01, 0x41]);
    sleb(&mut sec, 0);
    sec.push(0x0b);
    write_sec(&mut wasm, 6, &sec);

    // Export section (id=7): memory, wrela_abi_version, wrela_alloc, wrela_step
    sec.clear();
    uleb(&mut sec, 4);
    for (name, kind, idx) in [
        ("memory", 0x02u8, 0u32),
        ("wrela_abi_version", 0x00, 0),
        ("wrela_alloc", 0x00, 1),
        ("wrela_step", 0x00, 2),
    ] {
        uleb(&mut sec, name.len() as u32);
        sec.extend_from_slice(name.as_bytes());
        sec.push(kind);
        uleb(&mut sec, idx);
    }
    write_sec(&mut wasm, 7, &sec);

    // Code section (id=10)
    // Func 0: wrela_abi_version() -> 5
    let mut f0 = vec![0u8]; // 0 locals
    f0.push(0x41);
    sleb(&mut f0, 5);
    f0.push(0x0b);

    // Func 1: wrela_alloc(len: local 0) -> i32
    //   locals: 1=aligned, 2=ptr, 3=end
    //   aligned = (len + 7) & !7; if aligned == 0 { aligned = 8; }
    //   if len < 0 || aligned < 0 { return 0; }
    //   ptr = g0; end = ptr + aligned;
    //   if end > 0x100000 || end < ptr { return 0; }
    //   g0 = end; if g2 == 0 { g2 = end; }
    //   return ptr;
    let mut f1 = Vec::new();
    uleb(&mut f1, 1);
    uleb(&mut f1, 3);
    f1.push(0x7f);
    // if len < 0 -> return 0
    f1.extend_from_slice(&[0x20, 0, 0x41, 0, 0x48, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b]);
    // aligned = (len + 7) & -8
    f1.extend_from_slice(&[0x20, 0, 0x41, 7, 0x6a, 0x41]);
    sleb(&mut f1, -8);
    f1.extend_from_slice(&[0x71, 0x22, 1, 0x45, 0x04, 0x40, 0x41, 8, 0x21, 1, 0x0b]);
    // ptr = g0; end = ptr + aligned
    f1.extend_from_slice(&[0x23, 0, 0x22, 2, 0x20, 1, 0x6a, 0x21, 3]);
    // if end >u 0x100000 || end <u ptr -> return 0
    f1.extend_from_slice(&[0x20, 3, 0x41]);
    sleb(&mut f1, 0x100000);
    f1.extend_from_slice(&[0x4b, 0x20, 3, 0x20, 2, 0x49, 0x72, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b]);
    // g0 = end; if g2 == 0 { g2 = end; } return ptr
    f1.extend_from_slice(&[0x20, 3, 0x24, 0, 0x23, 2, 0x45, 0x04, 0x40, 0x20, 3, 0x24, 2, 0x0b]);
    f1.extend_from_slice(&[0x20, 2, 0x0b]);

    // Func 2: wrela_step(in_ptr=0, in_len=1, out_ptr=2, out_cap=3) -> i32
    //   extra locals: 4=idx, 5=entry, 6=mode, 7=arg0, 8=arg1, 9=i
    let mut f2 = Vec::new();
    uleb(&mut f2, 1);
    uleb(&mut f2, 6);
    f2.push(0x7f);
    // idx = g1; g1 = idx + 1; reset input arena g0 = g2
    f2.extend_from_slice(&[0x23, 1, 0x22, 4, 0x41, 1, 0x6a, 0x24, 1, 0x23, 2, 0x24, 0]);
    // if idx >=u mem[0x1000] -> return -3
    f2.extend_from_slice(&[0x20, 4, 0x41]);
    sleb(&mut f2, 0x1000);
    f2.extend_from_slice(&[0x28, 2, 0, 0x4f, 0x04, 0x40, 0x41]);
    sleb(&mut f2, -3);
    f2.extend_from_slice(&[0x0f, 0x0b]);
    // entry = mem[0x1004 + idx*4]
    f2.extend_from_slice(&[0x20, 4, 0x41, 2, 0x74, 0x41]);
    sleb(&mut f2, 0x1004);
    f2.extend_from_slice(&[0x6a, 0x28, 2, 0, 0x21, 5]);
    // mode = mem[entry], arg0 = mem[entry+4], arg1 = mem[entry+8]
    f2.extend_from_slice(&[0x20, 5, 0x28, 2, 0, 0x21, 6]);
    f2.extend_from_slice(&[0x20, 5, 0x28, 2, 4, 0x21, 7]);
    f2.extend_from_slice(&[0x20, 5, 0x28, 2, 8, 0x21, 8]);

    // if mode == 2 -> unreachable
    f2.extend_from_slice(&[0x20, 6, 0x41, 2, 0x46, 0x04, 0x40, 0x00, 0x0b]);

    // if mode == 0 (Raw): copy arg0 bytes from entry+12 to out_ptr, return arg0
    f2.extend_from_slice(&[0x20, 6, 0x45, 0x04, 0x40]);
    f2.extend_from_slice(&[0x41, 0, 0x21, 9]); // i = 0
    f2.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]); // block { loop {
    // if i >=u arg0 break
    f2.extend_from_slice(&[0x20, 9, 0x20, 7, 0x4f, 0x0d, 1]);
    // mem8[out_ptr + i] = mem8[entry + 12 + i]
    f2.extend_from_slice(&[0x20, 2, 0x20, 9, 0x6a]);
    f2.extend_from_slice(&[0x20, 5, 0x20, 9, 0x6a, 0x2d, 0, 12, 0x3a, 0, 0]);
    // i = i + 1; br 0
    f2.extend_from_slice(&[0x20, 9, 0x41, 1, 0x6a, 0x21, 9, 0x0c, 0]);
    f2.extend_from_slice(&[0x0b, 0x0b]); // end loop, end block
    f2.extend_from_slice(&[0x20, 7, 0x0f, 0x0b]); // return arg0; end if

    // mode == 1 (EchoInputAsEmitJson):
    //   out[0..4] = "W5EF" (0x46453557 LE)
    //   out[4..8] = tag=7 | (part_id<<8) | (0<<16)
    //   out[8..12] = seq (arg0)
    //   out[12..16] = 8 + in_len (body_len = stream(4) + bytes_len(4) + in_len)
    //   out[16..20] = 1 (stdout)
    //   out[20..24] = in_len
    //   out[24..24+in_len] = mem[in_ptr..in_ptr+in_len]
    //   return 24 + in_len
    f2.extend_from_slice(&[0x20, 2, 0x41]);
    sleb(&mut f2, 0x4645_3557);
    f2.extend_from_slice(&[0x36, 2, 0]);
    // tag=7 | (arg1 << 8)
    f2.extend_from_slice(&[0x20, 2, 0x20, 8, 0x41, 8, 0x74, 0x41, 7, 0x72, 0x36, 2, 4]);
    // seq = arg0
    f2.extend_from_slice(&[0x20, 2, 0x20, 7, 0x36, 2, 8]);
    // body_len = 8 + in_len
    f2.extend_from_slice(&[0x20, 2, 0x20, 1, 0x41, 8, 0x6a, 0x36, 2, 12]);
    // stream = 1
    f2.extend_from_slice(&[0x20, 2, 0x41, 1, 0x36, 2, 16]);
    // bytes_len = in_len
    f2.extend_from_slice(&[0x20, 2, 0x20, 1, 0x36, 2, 20]);
    // copy in_len bytes from in_ptr to out_ptr+24
    f2.extend_from_slice(&[0x41, 0, 0x21, 9]);
    f2.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    f2.extend_from_slice(&[0x20, 9, 0x20, 1, 0x4f, 0x0d, 1]);
    f2.extend_from_slice(&[0x20, 2, 0x20, 9, 0x6a, 0x20, 0, 0x20, 9, 0x6a, 0x2d, 0, 0, 0x3a, 0, 24]);
    f2.extend_from_slice(&[0x20, 9, 0x41, 1, 0x6a, 0x21, 9, 0x0c, 0]);
    f2.extend_from_slice(&[0x0b, 0x0b]);
    // return 24 + in_len
    f2.extend_from_slice(&[0x20, 1, 0x41, 24, 0x6a, 0x0b]);

    sec.clear();
    uleb(&mut sec, 3);
    for f in [&f0, &f1, &f2] {
        uleb(&mut sec, f.len() as u32);
        sec.extend_from_slice(f);
    }
    write_sec(&mut wasm, 10, &sec);

    // Data section (id=11): 1 active segment at 0x1000
    sec.clear();
    uleb(&mut sec, 1);
    sec.push(0x00);
    sec.push(0x41);
    sleb(&mut sec, 0x1000);
    sec.push(0x0b);
    uleb(&mut sec, script.len() as u32);
    sec.extend_from_slice(&script);
    write_sec(&mut wasm, 11, &sec);

    wasm
}

fn w5ef(tag: u8, part_id: u8, flags: u16, seq: u32, body: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity(16 + body.len());
    f.extend_from_slice(b"W5EF");
    f.push(tag);
    f.push(part_id);
    f.extend_from_slice(&flags.to_le_bytes());
    f.extend_from_slice(&seq.to_le_bytes());
    f.extend_from_slice(&(body.len() as u32).to_le_bytes());
    f.extend_from_slice(body);
    f
}

fn wr_str(dst: &mut Vec<u8>, s: &str) {
    dst.extend_from_slice(&(s.len() as u32).to_le_bytes());
    dst.extend_from_slice(s.as_bytes());
}

fn wr_bytes(dst: &mut Vec<u8>, b: &[u8]) {
    dst.extend_from_slice(&(b.len() as u32).to_le_bytes());
    dst.extend_from_slice(b);
}

fn ef_exit(seq: u32, code: u32) -> ScriptStep {
    ScriptStep::Raw(w5ef(0x00, 0, 0, seq, &code.to_le_bytes()))
}

fn ef_read_file(seq: u32, path: &str) -> ScriptStep {
    let mut b = Vec::new();
    wr_str(&mut b, path);
    ScriptStep::Raw(w5ef(0x01, 0, 0, seq, &b))
}

fn ef_write_file(seq: u32, part: u8, path: &str, data: &[u8]) -> ScriptStep {
    let mut b = Vec::new();
    wr_str(&mut b, path);
    wr_bytes(&mut b, data);
    ScriptStep::Raw(w5ef(0x02, part, 0, seq, &b))
}

fn ef_ipc(tag: u8, part: u8, seq: u32, cmd: u8, payload: &[u8]) -> ScriptStep {
    let mut b = Vec::with_capacity(8 + payload.len());
    b.extend_from_slice(&[cmd, 0, 0, 0]);
    b.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    b.extend_from_slice(payload);
    ScriptStep::Raw(w5ef(tag, part, 0, seq, &b))
}

fn ef_emit_json(seq: u32, part: u8, stream: u32, data: &[u8]) -> ScriptStep {
    let mut b = Vec::new();
    b.extend_from_slice(&stream.to_le_bytes());
    wr_bytes(&mut b, data);
    ScriptStep::Raw(w5ef(0x07, part, 0, seq, &b))
}

fn ef_conjecture(seq: u32, part: u8, line: &[u8]) -> ScriptStep {
    ScriptStep::Raw(w5ef(0x08, part, 0, seq, line))
}

fn ef_catalog_entry(seq: u32, part: u8, out: &str, data: &[u8]) -> ScriptStep {
    let mut b = Vec::new();
    wr_str(&mut b, out);
    wr_bytes(&mut b, data);
    ScriptStep::Raw(w5ef(0x09, part, 0, seq, &b))
}

fn build_wam2(mod_digest: &Digest128) -> Vec<u8> {
    let mut w = vec![0u8; 656];
    w[..8].copy_from_slice(b"WAM2\x02\x02\x00\x00");
    w[8..136].copy_from_slice(mod_digest.as_bytes());
    w
}

fn install_active_module(cas: &Path, wasm: &[u8]) -> (Digest128, Digest128) {
    let mod_dig = hv2_tagged(b"WRELA-V2-MODULE\0", wasm);
    let mod_path = cas.join(format!("v2/modules/{}.wasm", mod_dig.sha512_hex()));
    fs::create_dir_all(mod_path.parent().unwrap()).unwrap();
    fs::write(&mod_path, wasm).unwrap();

    let wam = build_wam2(&mod_dig);
    let s_act = hv2_tagged(b"WRELA-V2-ACTIVE\0", &wam);
    let wam_path = cas.join(format!("v2/active/{}.wam", s_act.sha512_hex()));
    fs::create_dir_all(wam_path.parent().unwrap()).unwrap();
    fs::write(&wam_path, &wam).unwrap();
    fs::write(cas.join("v2/active.ptr"), format!("{}\n", s_act.to_hex())).unwrap();
    (s_act, mod_dig)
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

fn run_shell(cas: &Path, cwd: &Path, extra_env: &[(&str, &str)], extra_args: &[&str]) -> Output {
    let mut cmd = Command::new(shell_bin());
    cmd.current_dir(cwd)
        .args(["--cas", cas.to_str().unwrap()])
        .args(extra_args)
        .env("WRELA_CAS_FETCH_BIN", fetch_bin());
    for &(k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().expect("run wrela-shell")
}

/// Parse concatenated W5IN frames echoed to stdout by `EchoInputAsEmitJson`.
fn parse_w5in_stream(mut bytes: &[u8]) -> Vec<(u8, u8, u32, Vec<u8>)> {
    let mut out = Vec::new();
    while !bytes.is_empty() {
        assert!(bytes.len() >= 16, "short W5IN frame");
        assert_eq!(&bytes[..4], b"W5IN");
        let kind = bytes[4];
        let status = bytes[5];
        let seq = u32::from_le_bytes(bytes[8..12].try_into().unwrap());
        let len = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
        let body = bytes[16..16 + len].to_vec();
        out.push((kind, status, seq, body));
        bytes = &bytes[16 + len..];
    }
    out
}

fn wait_for_sock(sock: &Path) {
    let dl = Instant::now() + Duration::from_secs(5);
    while Instant::now() < dl {
        if UnixStream::connect(sock).is_ok() {
            return;
        }
        thread::sleep(Duration::from_millis(10));
    }
    panic!("seed.sock never appeared");
}

fn ipc_call(sock: &Path, cmd: u8, payload: &[u8]) -> (i32, Vec<u8>) {
    let mut s = UnixStream::connect(sock).unwrap();
    let mut hdr = [0u8; 8];
    hdr[0] = cmd;
    hdr[4..8].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    s.write_all(&hdr).unwrap();
    if !payload.is_empty() {
        s.write_all(payload).unwrap();
    }
    s.flush().unwrap();
    let mut rh = [0u8; 8];
    s.read_exact(&mut rh).unwrap();
    let st = i32::from_le_bytes(rh[..4].try_into().unwrap());
    let len = u32::from_le_bytes(rh[4..8].try_into().unwrap()) as usize;
    let mut resp = vec![0u8; len];
    if len > 0 {
        s.read_exact(&mut resp).unwrap();
    }
    (st, resp)
}

#[test]
fn all_effect_tags_happy_paths_and_cas_delegation() {
    let tmp = TempDir::new("happy");
    let seed = build_holw_seed(tmp.path());
    let cas = tmp.path().join("cas");
    let work = tmp.path().join("work");
    fs::create_dir_all(&work).unwrap();
    fs::write(work.join("input.txt"), b"hello-from-disk").unwrap();

    // Test `wrela-shell cas put-module` delegation directly.
    let dummy_mod = tmp.path().join("d.wasm");
    fs::write(&dummy_mod, b"\0asm\x01\0\0\0").unwrap();
    let cas_out = Command::new(shell_bin())
        .args(["cas", "put-module", dummy_mod.to_str().unwrap(), "--cas", cas.to_str().unwrap()])
        .env("WRELA_CAS_FETCH_BIN", fetch_bin())
        .output()
        .unwrap();
    assert!(cas_out.status.success(), "cas delegate failed: {}", String::from_utf8_lossy(&cas_out.stderr));
    assert!(String::from_utf8_lossy(&cas_out.stdout).contains("\"digest\":"));

    // Start warm daemon for CORE_ADMIT / CORE_REGISTER_CHECKER / CORE_QUERY tests.
    let _daemon = ChildGuard(
        Command::new(fetch_bin())
            .args(["daemon", "--cas", cas.to_str().unwrap()])
            .env("WRELA_HOLW_SEED_BIN", &seed)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    wait_for_sock(&cas.join("v2/seed.sock"));

    let holb = refl_holb(77);
    let wasm = build_stub_wasm(&[
        // 1: READ_FILE existing
        ef_read_file(1, "input.txt"),
        // 2: echo reply 1
        ScriptStep::EchoInputAsEmitJson { seq: 2, part_id: 0 },
        // 3: READ_FILE missing -> status 2
        ef_read_file(3, "missing.txt"),
        // 4: echo reply 3
        ScriptStep::EchoInputAsEmitJson { seq: 4, part_id: 2 },
        // 5: WRITE_FILE relative path
        ef_write_file(5, 0, "out/written.txt", b"written-atomically"),
        // 6: CORE_ADMIT (part 2, cmd 1)
        ef_ipc(0x03, 2, 6, 1, &holb),
        // 7: echo reply 6
        ScriptStep::EchoInputAsEmitJson { seq: 7, part_id: 3 },
        // 8: CORE_REGISTER_CHECKER (part 2, cmd 2 with malformed reg -> kernel ERR_DECODE -1)
        ef_ipc(0x04, 2, 8, 2, b"BADREG"),
        // 9: echo reply 8
        ScriptStep::EchoInputAsEmitJson { seq: 9, part_id: 4 },
        // 10: CORE_QUERY LAST_VM (part 0, cmd 8 -> daemon)
        ef_ipc(0x05, 0, 10, 8, &[]),
        // 11: echo reply 10
        ScriptStep::EchoInputAsEmitJson { seq: 11, part_id: 0 },
        // 12: EMIT_JSON to stderr (stream 2)
        ef_emit_json(12, 3, 2, b"stderr-ok\n"),
        // 13: CONJECTURE (part 4)
        ef_conjecture(13, 4, br#"{"conj":1}"#),
        // 14: CATALOG_ENTRY to file (part 4)
        ef_catalog_entry(14, 4, "out/mech.jsonl", b"{\"entry\":1}\n"),
        // 15: CATALOG_ENTRY to "-" (stdout, part 4)
        ef_catalog_entry(15, 4, "-", b""),
        // 16: EXIT 7
        ef_exit(16, 7),
    ]);
    install_active_module(&cas, &wasm);

    let out = run_shell(
        &cas,
        &work,
        &[("WRELA_HOLW_SEED_BIN", seed.to_str().unwrap())],
        &[],
    );
    assert_eq!(out.status.code(), Some(7), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stderr), "stderr-ok\n");
    assert_eq!(fs::read(work.join("out/written.txt")).unwrap(), b"written-atomically");
    assert_eq!(fs::read(work.join("out/mech.jsonl")).unwrap(), b"{\"entry\":1}\n");
    assert_eq!(
        fs::read_to_string(cas.join("scratch/conjectures.jsonl")).unwrap(),
        "{\"conj\":1}\n"
    );

    let frames = parse_w5in_stream(&out.stdout);
    assert_eq!(frames.len(), 5);
    // Reply 1: READ_FILE existing
    assert_eq!((frames[0].0, frames[0].1, frames[0].2), (2, 0, 1));
    assert_eq!(frames[0].3, b"hello-from-disk");
    // Reply 3: READ_FILE missing -> status 2 (ERR_NOT_FOUND)
    assert_eq!((frames[1].0, frames[1].1, frames[1].2), (2, 2, 3));
    assert!(frames[1].3.is_empty());
    // Reply 6: CORE_ADMIT -> IPC status 0, 400B payload (128B thm + 272B rec)
    assert_eq!((frames[2].0, frames[2].1, frames[2].2), (2, 0, 6));
    assert_eq!(i32::from_le_bytes(frames[2].3[..4].try_into().unwrap()), 0);
    assert_eq!(u32::from_le_bytes(frames[2].3[4..8].try_into().unwrap()), 128 + LEDGER_RECORD_BYTES as u32);
    // Reply 8: CORE_REGISTER_CHECKER malformed -> IPC status -1 (ERR_DECODE)
    assert_eq!((frames[3].0, frames[3].1, frames[3].2), (2, 0, 8));
    assert_eq!(i32::from_le_bytes(frames[3].3[..4].try_into().unwrap()), -1);
    // Reply 10: LAST_VM -> IPC status 0, 24B VmOut
    assert_eq!((frames[4].0, frames[4].1, frames[4].2), (2, 0, 10));
    assert_eq!(i32::from_le_bytes(frames[4].3[..4].try_into().unwrap()), 0);
    assert_eq!(u32::from_le_bytes(frames[4].3[4..8].try_into().unwrap()), 24);
}

#[test]
fn fail_closed_rejects_unauthorized_malformed_paths_and_tamper() {
    let tmp = TempDir::new("failclosed");
    let work = tmp.path().join("work");
    fs::create_dir_all(&work).unwrap();

    let mut cases: Vec<(&str, Vec<ScriptStep>, &str)> = vec![
        ("mine_write", vec![ef_write_file(1, 4, "ok.txt", b"x")], "UNAUTHORIZED_PART"),
        ("mine_admit", vec![ef_ipc(0x03, 4, 1, 1, b"x")], "UNAUTHORIZED_PART"),
        ("mine_reg", vec![ef_ipc(0x04, 4, 1, 2, b"x")], "UNAUTHORIZED_PART"),
        ("mine_activate", vec![ScriptStep::Raw(w5ef(0x06, 4, 0, 1, &[0u8; 4]))], "UNAUTHORIZED_PART"),
        ("lex_emit", vec![ef_emit_json(1, 1, 1, b"x")], "UNAUTHORIZED_PART"),
        ("coord_admit", vec![ef_ipc(0x03, 0, 1, 1, b"x")], "UNAUTHORIZED_PART"),
    ];
    // Framing & protocol violations
    let mut bad_magic = w5ef(0x00, 0, 0, 1, &0u32.to_le_bytes());
    bad_magic[..4].copy_from_slice(b"BAD!");
    cases.push(("bad_magic", vec![ScriptStep::Raw(bad_magic)], "BAD_MAGIC"));
    cases.push(("bad_flags", vec![ScriptStep::Raw(w5ef(0x00, 0, 1, 1, &0u32.to_le_bytes()))], "RESERVED_NONZERO"));
    cases.push(("seq_jump", vec![ScriptStep::Raw(w5ef(0x00, 0, 0, 2, &0u32.to_le_bytes()))], "BAD_SEQ"));
    let mut oversized = w5ef(0x00, 0, 0, 1, &0u32.to_le_bytes());
    oversized[12..16].copy_from_slice(&((16 * 1024 * 1024 + 1) as u32).to_le_bytes());
    cases.push(("oversized_len", vec![ScriptStep::Raw(oversized)], "BAD_LEN"));
    cases.push(("unknown_tag", vec![ScriptStep::Raw(w5ef(0x0A, 0, 0, 1, &[]))], "UNKNOWN_TAG"));
    cases.push(("bad_exit_64", vec![ef_exit(1, 64)], "BAD_EXIT_CODE"));
    cases.push(("ipc_quit", vec![ef_ipc(0x05, 0, 1, 0, &[])], "BAD_IPC_CMD"));
    cases.push(("ipc_replay", vec![ef_ipc(0x05, 0, 1, 4, &[])], "BAD_IPC_CMD"));
    cases.push(("ipc_admit_via_query", vec![ef_ipc(0x05, 2, 1, 1, &[])], "BAD_IPC_CMD"));
    cases.push(("engine_trap", vec![ScriptStep::Trap], "ENGINE_TRAP"));
    // Write path policy violations
    for bad_path in [
        "../escape.txt",
        "sub/../escape.txt",
        "/tmp/abs.txt",
        "core/evil.rs",
        "specs/evil.hol",
        "verification/evil.v",
        ".githooks/pre-commit",
        ".github/CODEOWNERS",
        ".agents/evil.md",
        "AGENTS.md",
        "docs/tcb.lock",
        "scripts/evil.sh",
        "rust-toolchain.toml",
        ".git/HEAD",
        "sub/.git/config",
        "./core/evil.rs",
    ] {
        cases.push((bad_path, vec![ef_write_file(1, 0, bad_path, b"pwn")], "BAD_PATH"));
    }
    cases.push((
        "curated_catalog",
        vec![ef_catalog_entry(1, 4, "archive/catalog/curated/dom/0123456789abcdef.json", b"{}")],
        "BAD_PATH",
    ));

    for (i, (label, steps, want_code)) in cases.into_iter().enumerate() {
        let cas = tmp.path().join(format!("cas_{i}"));
        let wasm = build_stub_wasm(&steps);
        let (s_act, _) = install_active_module(&cas, &wasm);
        let log_path = tmp.path().join(format!("fault_{i}.jsonl"));
        let out = run_shell(
            &cas,
            &work,
            &[("WRELA_FAIL_TRACE_LOG", log_path.to_str().unwrap())],
            &[],
        );
        assert_eq!(out.status.code(), Some(70), "case {label} expected exit 70");
        let log = fs::read_to_string(&log_path).expect("fault log written");
        assert!(log.contains("\"kind\":\"fail_closed_external\""), "case {label}: {log}");
        assert!(log.contains(&format!("\"code\":\"{want_code}\"")), "case {label}: {log}");
        assert!(log.contains(&format!("\"s_active\":\"{}\"", s_act.to_hex())), "case {label}: {log}");
    }

    // Writing inside cas_dir rejected!
    let cas_inside = work.join("my_cas");
    let wasm_in = build_stub_wasm(&[ef_write_file(1, 0, "my_cas/v2/active.ptr", b"pwn")]);
    install_active_module(&cas_inside, &wasm_in);
    let out_in = run_shell(&cas_inside, &work, &[], &[]);
    assert_eq!(out_in.status.code(), Some(70));
    let log_in = fs::read_to_string(cas_inside.join("fail_closed.jsonl")).unwrap();
    assert!(log_in.contains("\"code\":\"BAD_PATH\""));

    // Lexical cas_dir aliases (".//<rel_cas>", "../<cwd_basename>/<rel_cas>", "././<rel_cas>/")
    // MUST also reject writes into <rel_cas>!
    let cwd_base = work.file_name().unwrap().to_str().unwrap();
    for (idx, (cas_arg, target_rel)) in [
        (".//my_cas".to_string(), "my_cas/v2/active.ptr"),
        (format!("../{cwd_base}/my_cas"), "my_cas/v2/active.ptr"),
        ("././my_cas/".to_string(), "my_cas/foo"),
    ]
    .into_iter()
    .enumerate()
    {
        let wasm_alias = build_stub_wasm(&[ef_write_file(1, 0, target_rel, b"pwn")]);
        let (s_alias, _) = install_active_module(&cas_inside, &wasm_alias);
        let log_alias = tmp.path().join(format!("fault_cas_alias_{idx}.jsonl"));
        let out_alias = run_shell(
            Path::new(&cas_arg),
            &work,
            &[("WRELA_FAIL_TRACE_LOG", log_alias.to_str().unwrap())],
            &[],
        );
        assert_eq!(
            out_alias.status.code(),
            Some(70),
            "cas={cas_arg} target={target_rel} expected exit 70"
        );
        let log = fs::read_to_string(&log_alias).expect("fault log written");
        assert!(log.contains("\"kind\":\"fail_closed_external\""), "cas={cas_arg}: {log}");
        assert!(log.contains("\"code\":\"BAD_PATH\""), "cas={cas_arg}: {log}");
        assert!(
            log.contains(&format!("\"s_active\":\"{}\"", s_alias.to_hex())),
            "cas={cas_arg}: {log}"
        );
        assert_eq!(
            fs::read_to_string(cas_inside.join("v2/active.ptr")).unwrap().trim(),
            s_alias.to_hex(),
            "active.ptr must remain untouched for cas={cas_arg}"
        );
        assert!(!cas_inside.join("foo").exists(), "my_cas/foo must not be created");
    }

    // Integrity tamper: 1-byte flip in .wasm -> exit 71 (default SHA-512 & WRELA_VERIFY_FULL=1).
    let cas_t1 = tmp.path().join("cas_tamper_wasm");
    let wasm_ok = build_stub_wasm(&[ef_exit(1, 0)]);
    let (_, mod_dig) = install_active_module(&cas_t1, &wasm_ok);
    let mod_p = cas_t1.join(format!("v2/modules/{}.wasm", mod_dig.sha512_hex()));
    let mut b = fs::read(&mod_p).unwrap();
    b[8] ^= 0x01;
    fs::write(&mod_p, &b).unwrap();
    let out_t1 = run_shell(&cas_t1, &work, &[], &[]);
    assert_eq!(out_t1.status.code(), Some(71));
    assert!(fs::read_to_string(cas_t1.join("fail_closed.jsonl")).unwrap().contains("\"code\":\"INTEGRITY\""));
    let out_t1_full = run_shell(&cas_t1, &work, &[("WRELA_VERIFY_FULL", "1")], &[]);
    assert_eq!(out_t1_full.status.code(), Some(71));

    // Integrity tamper: 1-byte flip in .wam -> exit 71.
    let cas_t2 = tmp.path().join("cas_tamper_wam");
    let (s_act2, _) = install_active_module(&cas_t2, &wasm_ok);
    let wam_p = cas_t2.join(format!("v2/active/{}.wam", s_act2.sha512_hex()));
    let mut wb = fs::read(&wam_p).unwrap();
    wb[650] ^= 0x01;
    fs::write(&wam_p, &wb).unwrap();
    let out_t2 = run_shell(&cas_t2, &work, &[], &[]);
    assert_eq!(out_t2.status.code(), Some(71));
    assert!(fs::read_to_string(cas_t2.join("fail_closed.jsonl")).unwrap().contains("\"code\":\"INTEGRITY\""));
}

#[test]
fn live_checkpointed_snapshot_boot_without_genesis_blobs() {
    let tmp = TempDir::new("snap_boot");
    let seed = build_holw_seed(tmp.path());
    let cas = tmp.path().join("cas");
    let work = tmp.path().join("work");
    fs::create_dir_all(&work).unwrap();

    // Admit 2 real v2 theorems via daemon, then shut daemon down and build WSN2.
    let daemon = ChildGuard(
        Command::new(fetch_bin())
            .args(["daemon", "--cas", cas.to_str().unwrap()])
            .env("WRELA_HOLW_SEED_BIN", &seed)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let sock = cas.join("v2/seed.sock");
    wait_for_sock(&sock);
    let (_, r1) = ipc_call(&sock, 1, &refl_holb(301));
    let (_, r2) = ipc_call(&sock, 1, &refl_holb(302));
    let thm1: [u8; 128] = r1[..128].try_into().unwrap();
    let thm2: [u8; 128] = r2[..128].try_into().unwrap();
    let (_, tip_expected) = ipc_call(&sock, 7, &[]);
    let (_, canon1_expected) = ipc_call(&sock, 6, &thm1);
    drop(daemon);
    let _ = fs::remove_file(&sock);

    let snap_res = Command::new(fetch_bin())
        .args(["snapshot", "--cas", cas.to_str().unwrap()])
        .env("WRELA_HOLW_SEED_BIN", &seed)
        .output()
        .unwrap();
    assert!(snap_res.status.success(), "snapshot: {}", String::from_utf8_lossy(&snap_res.stderr));

    // Install stub module via `wrela-cas-fetch put-module` + WAM2 + active.ptr.
    let missing_thm = [0xEEu8; 128];
    let wasm = build_stub_wasm(&[
        ef_ipc(0x05, 0, 1, 7, &[]),
        ScriptStep::EchoInputAsEmitJson { seq: 2, part_id: 0 },
        ef_ipc(0x05, 2, 3, 5, &thm1),
        ScriptStep::EchoInputAsEmitJson { seq: 4, part_id: 2 },
        ef_ipc(0x05, 2, 5, 5, &missing_thm),
        ScriptStep::EchoInputAsEmitJson { seq: 6, part_id: 2 },
        ef_ipc(0x05, 2, 7, 6, &thm1),
        ScriptStep::EchoInputAsEmitJson { seq: 8, part_id: 2 },
        ef_ipc(0x05, 0, 9, 9, &[]),
        ScriptStep::EchoInputAsEmitJson { seq: 10, part_id: 0 },
        ef_exit(11, 0),
    ]);
    let wasm_tmp = tmp.path().join("stub.wasm");
    fs::write(&wasm_tmp, &wasm).unwrap();
    let put_out = Command::new(fetch_bin())
        .args(["put-module", wasm_tmp.to_str().unwrap(), "--cas", cas.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(put_out.status.success());
    let mod_dig = hv2_tagged(b"WRELA-V2-MODULE\0", &wasm);
    let wam = build_wam2(&mod_dig);
    let s_act = hv2_tagged(b"WRELA-V2-ACTIVE\0", &wam);
    fs::create_dir_all(cas.join("v2/active")).unwrap();
    fs::write(cas.join(format!("v2/active/{}.wam", s_act.sha512_hex())), &wam).unwrap();
    fs::write(cas.join("v2/active.ptr"), format!("{}\n", s_act.to_hex())).unwrap();

    // MOVE ALL GENESIS PROOF BLOBS ASIDE so zero genesis replay is possible!
    let moved_dir = cas.join("v2/blobs.moved");
    fs::create_dir_all(&moved_dir).unwrap();
    let mut moved_count = 0usize;
    for ent in fs::read_dir(cas.join("v2")).unwrap() {
        let ent = ent.unwrap();
        let name = ent.file_name().to_string_lossy().to_string();
        if ent.path().is_dir() && name.len() == 2 && name.bytes().all(|b| b.is_ascii_hexdigit()) {
            fs::rename(ent.path(), moved_dir.join(&name)).unwrap();
            moved_count += 1;
        }
    }
    assert!(moved_count > 0, "must have moved real genesis proof blobs aside");

    // Boot wrela-shell with ZERO genesis blobs present!
    let out = run_shell(&cas, &work, &[("WRELA_HOLW_SEED_BIN", seed.to_str().unwrap())], &[]);
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let frames = parse_w5in_stream(&out.stdout);
    assert_eq!(frames.len(), 5);
    // TIP matches exact 136 bytes.
    assert_eq!(i32::from_le_bytes(frames[0].3[..4].try_into().unwrap()), 0);
    assert_eq!(&frames[0].3[8..], tip_expected.as_slice());
    // HAS_THM present == 1.
    assert_eq!(&frames[1].3[8..], &[1u8]);
    // HAS_THM absent == 0.
    assert_eq!(&frames[2].3[8..], &[0u8]);
    // THM_CANON matches exact axioms || canon.
    assert_eq!(i32::from_le_bytes(frames[3].3[..4].try_into().unwrap()), 0);
    assert_eq!(&frames[3].3[8..], canon1_expected.as_slice());
    // DEFGRAPH returns ERR_PIN (-9) without touching daemon.
    assert_eq!(i32::from_le_bytes(frames[4].3[..4].try_into().unwrap()), -9);

    // Corrupt 1 byte of canon pool in snapshot -> THM_CANON self-auth detects corruption and falls back to daemon -> -100!
    let snap_p = cas.join("v2/snapshot.wsn2");
    let mut sb = fs::read(&snap_p).unwrap();
    let n_thms = u32::from_le_bytes(sb[544..548].try_into().unwrap()) as usize;
    let pool_off = 560 + n_thms * 144;
    sb[pool_off] ^= 0xFF;
    fs::write(&snap_p, &sb).unwrap();
    // Query thm2 or thm1 (whichever is first in canon pool): query both!
    let wasm_c = build_stub_wasm(&[
        ef_ipc(0x05, 2, 1, 6, &thm1),
        ScriptStep::EchoInputAsEmitJson { seq: 2, part_id: 2 },
        ef_ipc(0x05, 2, 3, 6, &thm2),
        ScriptStep::EchoInputAsEmitJson { seq: 4, part_id: 2 },
        ef_exit(5, 0),
    ]);
    install_active_module(&cas, &wasm_c);
    let out_c = run_shell(&cas, &work, &[("WRELA_HOLW_SEED_BIN", seed.to_str().unwrap())], &[]);
    assert_eq!(out_c.status.code(), Some(0));
    let cf = parse_w5in_stream(&out_c.stdout);
    let st_a = i32::from_le_bytes(cf[0].3[..4].try_into().unwrap());
    let st_b = i32::from_le_bytes(cf[1].3[..4].try_into().unwrap());
    assert!(
        st_a == -100 || st_b == -100,
        "corrupted canon pool entry must fail self-auth and miss to daemon (-100), got {st_a}, {st_b}"
    );
}

/// Build a real v2 .holb proving `ActivateAuthorized(lit(a0), lit(a1), lit(a2), lit(a3))`
/// matching `specs/policy/launcher.c` byte-for-byte with 0 axioms!
fn build_activate_authorized_holb(args: [&[u8]; 4]) -> Vec<u8> {
    const ACTIVATE_AUTH_EXT: u32 = 0x301A_0100;
    struct HolbEmit {
        recs: Vec<Vec<u8>>,
        n_ty: u32,
        n_tm: u32,
        n_op: u32,
    }
    impl HolbEmit {
        fn add_ty(&mut self, r: Vec<u8>) -> u32 { self.recs.push(r); let id = self.n_ty; self.n_ty += 1; id }
        fn add_tm(&mut self, r: Vec<u8>) -> u32 { self.recs.push(r); let id = self.n_tm; self.n_tm += 1; id }
        fn add_op(&mut self, r: Vec<u8>) -> u32 { self.recs.push(r); let id = self.n_op; self.n_op += 1; id }
    }
    let mut e = HolbEmit { recs: Vec::new(), n_ty: 0, n_tm: 0, n_op: 0 };

    let ty_app = |ctor: u32, a: &[u32]| -> Vec<u8> {
        let mut r = vec![0x01];
        r.extend_from_slice(&ctor.to_le_bytes());
        r.extend_from_slice(&(a.len() as u16).to_le_bytes());
        for &x in a {
            r.extend_from_slice(&x.to_le_bytes());
        }
        r
    };
    let tm_bvar = |idx: u32, ty: u32| -> Vec<u8> {
        let mut r = vec![0x10];
        r.extend_from_slice(&idx.to_le_bytes());
        r.extend_from_slice(&ty.to_le_bytes());
        r
    };
    let tm_const = |ext: u32, a: &[u32]| -> Vec<u8> {
        let mut r = vec![0x12];
        r.extend_from_slice(&ext.to_le_bytes());
        r.extend_from_slice(&(a.len() as u16).to_le_bytes());
        for &x in a {
            r.extend_from_slice(&x.to_le_bytes());
        }
        r
    };
    let tm_app = |f: u32, x: u32| -> Vec<u8> {
        let mut r = vec![0x13];
        r.extend_from_slice(&f.to_le_bytes());
        r.extend_from_slice(&x.to_le_bytes());
        r
    };
    let tm_abs = |dom: u32, body: u32| -> Vec<u8> {
        let mut r = vec![0x14];
        r.extend_from_slice(&dom.to_le_bytes());
        r.extend_from_slice(&body.to_le_bytes());
        r
    };
    let op_refl = |t: u32| -> Vec<u8> {
        let mut r = vec![0x20];
        r.extend_from_slice(&t.to_le_bytes());
        r
    };
    let op_trans = |s1: u32, s2: u32| -> Vec<u8> {
        let mut r = vec![0x21];
        r.extend_from_slice(&s1.to_le_bytes());
        r.extend_from_slice(&s2.to_le_bytes());
        r
    };
    let op_mk_comb = |s1: u32, s2: u32| -> Vec<u8> {
        let mut r = vec![0x22];
        r.extend_from_slice(&s1.to_le_bytes());
        r.extend_from_slice(&s2.to_le_bytes());
        r
    };
    let op_beta = |abs: u32, arg: u32| -> Vec<u8> {
        let mut r = vec![0x24];
        r.extend_from_slice(&abs.to_le_bytes());
        r.extend_from_slice(&arg.to_le_bytes());
        r
    };
    let op_eq_mp = |seq: u32, sp: u32| -> Vec<u8> {
        let mut r = vec![0x26];
        r.extend_from_slice(&seq.to_le_bytes());
        r.extend_from_slice(&sp.to_le_bytes());
        r
    };
    let op_def_const = |ext: u32, arity: u16, rhs: u32| -> Vec<u8> {
        let mut r = vec![0x2A];
        r.extend_from_slice(&ext.to_le_bytes());
        r.extend_from_slice(&arity.to_le_bytes());
        r.extend_from_slice(&rhs.to_le_bytes());
        r
    };

    // Types: bool, bool->bool
    let t_bool = e.add_ty(ty_app(0, &[]));
    let t_bb = e.add_ty(ty_app(1, &[t_bool, t_bool]));
    // I = λx:bool. x; T = (I = I)
    let bv0_bool = e.add_tm(tm_bvar(0, t_bool));
    let id_bool = e.add_tm(tm_abs(t_bool, bv0_bool));
    let eq_bb = e.add_tm(tm_const(0, &[t_bb]));
    let eq_id = e.add_tm(tm_app(eq_bb, id_bool));
    let tm_true = e.add_tm(tm_app(eq_id, id_bool));
    let eq_bool = e.add_tm(tm_const(0, &[t_bool]));

    // Define C_NIB_0..15 := T, C_BNIL := T, C_B8 := λa b. T, C_BCONS := λa b. T
    let mut nib_tms = [0u32; 16];
    for k in 0..16u32 {
        e.add_op(op_def_const(C_NIB_BASE + k, 0, tm_true));
        nib_tms[k as usize] = e.add_tm(tm_const(C_NIB_BASE + k, &[]));
    }
    e.add_op(op_def_const(C_BNIL, 0, tm_true));
    let tm_bnil = e.add_tm(tm_const(C_BNIL, &[]));
    let lam1 = e.add_tm(tm_abs(t_bool, tm_true));
    let lam2 = e.add_tm(tm_abs(t_bool, lam1));
    let lam3 = e.add_tm(tm_abs(t_bool, lam2));
    let lam4 = e.add_tm(tm_abs(t_bool, lam3));
    e.add_op(op_def_const(C_B8, 0, lam2));
    let tm_b8 = e.add_tm(tm_const(C_B8, &[]));
    e.add_op(op_def_const(C_BCONS, 0, lam2));
    let tm_bcons = e.add_tm(tm_const(C_BCONS, &[]));
    let s_def_auth = e.add_op(op_def_const(ACTIVATE_AUTH_EXT, 0, lam4));
    let tm_auth = e.add_tm(tm_const(ACTIVATE_AUTH_EXT, &[]));

    // Build byte-literal terms matching launcher.c emit_bytes_lit!
    let mut arg_tms = [0u32; 4];
    for (j, bytes) in args.iter().enumerate() {
        let mut cur = tm_bnil;
        for &b in bytes.iter().rev() {
            let lo = nib_tms[(b & 0x0F) as usize];
            let hi = nib_tms[((b >> 4) & 0x0F) as usize];
            let b8_lo = e.add_tm(tm_app(tm_b8, lo));
            let byte_tm = e.add_tm(tm_app(b8_lo, hi));
            let cons_b = e.add_tm(tm_app(tm_bcons, byte_tm));
            cur = e.add_tm(tm_app(cons_b, cur));
        }
        arg_tms[j] = cur;
    }

    // Prove App^4(tm_auth, a0, a1, a2, a3) = T:
    let mut eq_step = s_def_auth;
    let lams = [lam4, lam3, lam2, lam1];
    for (j, &lam_t) in lams.iter().enumerate() {
        let r_arg = e.add_op(op_refl(arg_tms[j]));
        let comb = e.add_op(op_mk_comb(eq_step, r_arg));
        let beta = e.add_op(op_beta(lam_t, arg_tms[j]));
        eq_step = e.add_op(op_trans(comb, beta));
    }
    // SYM(eq_step): T = App^4(tm_auth, ...)
    let app1 = e.add_tm(tm_app(tm_auth, arg_tms[0]));
    let app2 = e.add_tm(tm_app(app1, arg_tms[1]));
    let app3 = e.add_tm(tm_app(app2, arg_tms[2]));
    let app4 = e.add_tm(tm_app(app3, arg_tms[3]));
    let r_eq = e.add_op(op_refl(eq_bool));
    let r_c1 = e.add_op(op_mk_comb(r_eq, eq_step));
    let r_lhs = e.add_op(op_refl(app4));
    let r_c2 = e.add_op(op_mk_comb(r_c1, r_lhs));
    let s_sym = e.add_op(op_eq_mp(r_c2, r_lhs)); // ⊢ T = app4
    let s_true = e.add_op(op_refl(id_bool)); // ⊢ T
    e.add_op(op_eq_mp(s_sym, s_true)); // ⊢ app4

    let mut blob = Vec::new();
    blob.extend_from_slice(b"HOLB\x02\x02\x00\x00");
    blob.extend_from_slice(&(e.recs.len() as u32).to_le_bytes());
    for r in e.recs {
        blob.extend_from_slice(&r);
    }
    blob
}

#[test]
fn live_activate_against_real_launcher_and_holw_seed() {
    let tmp = TempDir::new("activate");
    let seed = build_holw_seed(tmp.path());
    let launcher = build_launcher(tmp.path());
    let cas = tmp.path().join("cas");
    let work = tmp.path().join("work");
    fs::create_dir_all(&work).unwrap();

    // Build target "new" module that exits 42 so we can verify booting the upgraded active.ptr!
    let wasm_new = build_stub_wasm(&[ef_exit(1, 42)]);
    let mod_new = hv2_tagged(b"WRELA-V2-MODULE\0", &wasm_new);
    fs::create_dir_all(cas.join("v2/modules")).unwrap();
    fs::write(cas.join(format!("v2/modules/{}.wasm", mod_new.sha512_hex())), &wasm_new).unwrap();
    let wam_new = build_wam2(&mod_new);
    let s_new = hv2_tagged(b"WRELA-V2-ACTIVE\0", &wam_new);

    let h_pol = Digest128([0x11u8; 128]);
    let h_con = Digest128([0x22u8; 128]);
    let s_cur_placeholder = Digest128([0x33u8; 128]);

    // Build forged WAM2 (1-bit different, NOT authorized in CAS).
    let mut wam_forged = wam_new.clone();
    wam_forged[648] ^= 0x01;

    // Build activator stub module:
    //   1. Attempt forged ACTIVATE -> echo launcher_exit (must be != 0)
    //   2. Attempt authorized ACTIVATE -> echo launcher_exit (must be == 0)
    let mut forged_body = Vec::new();
    forged_body.extend_from_slice(h_pol.as_bytes());
    forged_body.extend_from_slice(h_con.as_bytes());
    forged_body.extend_from_slice(s_cur_placeholder.as_bytes());
    wr_bytes(&mut forged_body, &wam_forged);

    let mut auth_body = Vec::new();
    auth_body.extend_from_slice(h_pol.as_bytes());
    auth_body.extend_from_slice(h_con.as_bytes());
    auth_body.extend_from_slice(s_cur_placeholder.as_bytes());
    wr_bytes(&mut auth_body, &wam_new);

    let wasm_cur = build_stub_wasm(&[
        ScriptStep::Raw(w5ef(0x06, 0, 0, 1, &forged_body)),
        ScriptStep::EchoInputAsEmitJson { seq: 2, part_id: 0 },
        ScriptStep::Raw(w5ef(0x06, 0, 0, 3, &auth_body)),
        ScriptStep::EchoInputAsEmitJson { seq: 4, part_id: 0 },
        ef_exit(5, 0),
    ]);
    let (s_cur_actual, _) = install_active_module(&cas, &wasm_cur);

    // Admit real ActivateAuthorized(h_pol, h_con, s_cur_placeholder, s_new) into CAS via daemon!
    let auth_holb = build_activate_authorized_holb([
        h_pol.as_bytes(),
        h_con.as_bytes(),
        s_cur_placeholder.as_bytes(),
        s_new.as_bytes(),
    ]);
    let daemon = ChildGuard(
        Command::new(fetch_bin())
            .args(["daemon", "--cas", cas.to_str().unwrap()])
            .env("WRELA_HOLW_SEED_BIN", &seed)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    wait_for_sock(&cas.join("v2/seed.sock"));
    let (adm_st, _) = ipc_call(&cas.join("v2/seed.sock"), 1, &auth_holb);
    assert_eq!(adm_st, 0, "ActivateAuthorized .holb admission must succeed");
    assert!(cas.join(hv2_holb(&auth_holb).cas_rel_path("holb")).is_file());
    drop(daemon);

    // First test forged-only module leaves active.ptr untouched!
    let ptr_before = fs::read_to_string(cas.join("v2/active.ptr")).unwrap();
    assert_eq!(ptr_before.trim(), s_cur_actual.to_hex());

    let out = run_shell(
        &cas,
        &work,
        &[
            ("WRELA_LAUNCHER_BIN", launcher.to_str().unwrap()),
            ("WRELA_HOLW_SEED_BIN", seed.to_str().unwrap()),
        ],
        &[],
    );
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let frames = parse_w5in_stream(&out.stdout);
    assert_eq!(frames.len(), 2);
    let forged_rc = u32::from_le_bytes(frames[0].3[..4].try_into().unwrap());
    let auth_rc = u32::from_le_bytes(frames[1].3[..4].try_into().unwrap());
    assert_ne!(forged_rc, 0, "forged activation MUST be rejected by launcher");
    assert_eq!(auth_rc, 0, "authorized activation MUST succeed via launcher");

    // Verify launcher updated active.ptr to S_new!
    let ptr_after = fs::read_to_string(cas.join("v2/active.ptr")).unwrap();
    assert_eq!(ptr_after.trim(), s_new.to_hex());

    // Booting wrela-shell again now boots the newly activated module (exits 42)!
    let out_new = run_shell(&cas, &work, &[], &[]);
    assert_eq!(out_new.status.code(), Some(42));
}

#[test]
fn perf_gate_and_loc_caps() {
    fn count_nbnc_str(src: &str) -> usize {
        let chars: Vec<char> = src.chars().collect();
        let (n, mut i, mut count) = (chars.len(), 0usize, 0usize);
        let (mut block_depth, mut in_line_comment, mut has_code) = (0usize, false, false);
        while i < n {
            let c = chars[i];
            if in_line_comment {
                if c == '\n' {
                    if has_code { count += 1; }
                    has_code = false;
                    in_line_comment = false;
                }
                i += 1;
            } else if block_depth > 0 {
                if c == '/' && chars.get(i + 1) == Some(&'*') {
                    block_depth += 1;
                    i += 2;
                } else if c == '*' && chars.get(i + 1) == Some(&'/') {
                    block_depth -= 1;
                    i += 2;
                } else {
                    if c == '\n' {
                        if has_code { count += 1; }
                        has_code = false;
                    }
                    i += 1;
                }
            } else if c == '/' && chars.get(i + 1) == Some(&'/') {
                in_line_comment = true;
                i += 2;
            } else if c == '/' && chars.get(i + 1) == Some(&'*') {
                block_depth = 1;
                i += 2;
            } else if c == 'r' && {
                let mut k = i + 1;
                while k < n && chars[k] == '#' { k += 1; }
                k < n && chars[k] == '"'
            } {
                has_code = true;
                let mut hashes = 0usize;
                i += 1;
                while i < n && chars[i] == '#' { hashes += 1; i += 1; }
                i += 1; // opening '"'
                while i < n {
                    if chars[i] == '\n' {
                        if has_code { count += 1; }
                        has_code = false;
                        i += 1;
                    } else if chars[i] == '"'
                        && i + hashes < n
                        && (1..=hashes).all(|h| chars[i + h] == '#')
                    {
                        has_code = true;
                        i += 1 + hashes;
                        break;
                    } else {
                        if !chars[i].is_whitespace() { has_code = true; }
                        i += 1;
                    }
                }
            } else if c == '"' {
                has_code = true;
                i += 1;
                while i < n {
                    if chars[i] == '\\' && i + 1 < n {
                        has_code = true;
                        i += 2;
                    } else if chars[i] == '"' {
                        has_code = true;
                        i += 1;
                        break;
                    } else if chars[i] == '\n' {
                        if has_code { count += 1; }
                        has_code = false;
                        i += 1;
                    } else {
                        if !chars[i].is_whitespace() { has_code = true; }
                        i += 1;
                    }
                }
            } else if c == '\'' {
                has_code = true;
                if i + 2 < n && chars[i + 1] != '\\' && chars[i + 1] != '\'' && chars[i + 1] != '\n' && chars[i + 2] == '\'' {
                    i += 3;
                } else if i + 1 < n && chars[i + 1] == '\\' {
                    let mut j = (i + 3).min(n);
                    while j < n && chars[j] != '\n' {
                        let ch = chars[j];
                        j += 1;
                        if ch == '\'' {
                            break;
                        }
                    }
                    i = j;
                } else {
                    i += 1;
                }
            } else if c == '\n' {
                if has_code { count += 1; }
                has_code = false;
                i += 1;
            } else {
                if !c.is_whitespace() { has_code = true; }
                i += 1;
            }
        }
        if has_code { count += 1; }
        count
    }
    fn count_nbnc(path: &Path) -> usize {
        count_nbnc_str(&fs::read_to_string(path).unwrap())
    }
    assert_eq!(count_nbnc_str("*off += 4 + n; Some(s)\n"), 1);
    assert_eq!(count_nbnc_str("/* outer\n * mid\n /* nested */\n still comment\n*/\ncode(); // trail\n"), 1);
    assert_eq!(count_nbnc_str("let c = '\\''; let s = \"/* not a comment //\";\n/* inline */ x();\n"), 2);
    let root = repo_root();
    let main_loc = count_nbnc(&root.join("tools/wrela_shell/src/main.rs"));
    let engine_loc = count_nbnc(&root.join("tools/wrela_shell/src/engine.rs"));
    let mut fetch_loc = 0usize;
    for ent in fs::read_dir(root.join("tools/wrela_cas_fetch/src")).unwrap() {
        let p = ent.unwrap().path();
        if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            fetch_loc += count_nbnc(&p);
        }
    }
    assert!(main_loc <= 200, "tools/wrela_shell/src/main.rs nbnc LOC {main_loc} > 200");
    assert!(engine_loc <= 80, "tools/wrela_shell/src/engine.rs nbnc LOC {engine_loc} > 80");
    assert!(fetch_loc <= 600, "tools/wrela_cas_fetch/src nbnc LOC {fetch_loc} > 600");

    let tmp = TempDir::new("perf");
    let cas = tmp.path().join("cas");
    let work = tmp.path().join("work");
    fs::create_dir_all(&work).unwrap();
    let wasm = build_stub_wasm(&[
        ef_emit_json(1, 0, 1, b"{\"ok\":true}\n"),
        ef_exit(2, 0),
    ]);
    install_active_module(&cas, &wasm);

    // Warm up once, then measure 10 runs.
    let w = run_shell(&cas, &work, &[], &[]);
    assert_eq!(w.status.code(), Some(0));
    let mut times_us = Vec::with_capacity(10);
    for _ in 0..10 {
        let t0 = Instant::now();
        let o = run_shell(&cas, &work, &[], &[]);
        let dt = t0.elapsed().as_micros() as u64;
        assert_eq!(o.status.code(), Some(0));
        assert_eq!(o.stdout, b"{\"ok\":true}\n");
        times_us.push(dt);
    }
    times_us.sort();
    let median_ms = (times_us[4] + times_us[5]) as f64 / 2000.0;
    eprintln!(
        "PR-54 metrics: main.rs={main_loc}/200, engine.rs={engine_loc}/80, cas_fetch={fetch_loc}/600, boot+EmitJson median={median_ms:.2} ms"
    );
    if !cfg!(debug_assertions) {
        assert!(
            median_ms <= 15.0,
            "PR-54 release boot + EmitJson median {median_ms:.2} ms exceeds 15.0 ms cap"
        );
    }
}
