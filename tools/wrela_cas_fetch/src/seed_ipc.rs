// Lock 1 IPC bridge to holw-seed, atomic CAS I/O, ledger replay, and WSN2 snapshot builder.
use holw_sdk::v2::{hv2_tagged, Digest128, LEDGER_RECORD_BYTES, TAG_V2_CHK, TAG_V2_HOLB, TAG_V2_REG};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::env;

pub const TAG_MODULE: &[u8] = b"WRELA-V2-MODULE\0";
pub const TAG_WEIGHTS: &[u8] = b"WRELA-V2-WEIGHTS\0";
pub const TAG_ACTIVE: &[u8] = b"WRELA-V2-ACTIVE\0";
pub const TAG_SNAP: &[u8] = b"WRELA-V2-SNAP\0";
pub const MAX_IPC_BYTES: usize = 16 * 1024 * 1024 + 512;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn resolve_seed_bin() -> String {
    for k in ["WRELA_HOLW_SEED_BIN", "HOLW_SEED_BIN"] {
        if let Ok(v) = env::var(k) { if !v.is_empty() { return v; } }
    }
    if Path::new("core/seed/build/holw-seed").is_file() { "core/seed/build/holw-seed".into() }
    else if Path::new("core/seed/holw-seed").is_file() { "core/seed/holw-seed".into() }
    else { "holw-seed".into() }
}

pub fn atomic_write_replace(path: &Path, data: &[u8]) -> Result<(), String> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
    if let Some(p) = parent { fs::create_dir_all(p).map_err(|e| format!("mkdir {}: {e}", p.display()))?; }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("blob");
    let tmp_name = format!(".{fname}.tmp.{}.{seq}", std::process::id());
    let tmp = parent.map(|p| p.join(&tmp_name)).unwrap_or_else(|| PathBuf::from(&tmp_name));
    let mut f = File::create(&tmp).map_err(|e| format!("create {}: {e}", tmp.display()))?;
    if let Err(e) = f.write_all(data).and_then(|_| f.sync_all()) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("write {}: {e}", tmp.display()));
    }
    drop(f);
    fs::rename(&tmp, path).map_err(|e| { let _ = fs::remove_file(&tmp); format!("rename {}: {e}", path.display()) })?;
    if let Some(p) = parent { if let Ok(d) = File::open(p) { let _ = d.sync_all(); } }
    Ok(())
}

pub fn atomic_write_checked(path: &Path, data: &[u8]) -> Result<(), String> {
    if path.exists() {
        let existing = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        if existing != data { return Err(format!("ERR_HASH_COLLISION at {}", path.display())); }
        return Ok(());
    }
    atomic_write_replace(path, data)
}

pub fn blob_tag(kind: u8) -> Result<&'static [u8], String> {
    match kind { 1 => Ok(TAG_V2_HOLB), 2 => Ok(TAG_V2_REG), 3 => Ok(TAG_V2_CHK), _ => Err(format!("bad kind {kind}")) }
}

pub fn cas_blob_path(cas: &Path, kind: u8, d: &Digest128) -> Result<PathBuf, String> {
    let ext = match kind { 1 => "holb", 2 => "reg", 3 => "chk", _ => return Err(format!("bad kind {kind}")) };
    let h = d.sha512_hex();
    Ok(cas.join("v2").join(&h[..2]).join(format!("{}.{ext}", &h[2..])))
}

pub struct SeedProcess { child: Child, stdin: Option<ChildStdin>, stdout: ChildStdout }

impl SeedProcess {
    pub fn spawn() -> Result<Self, String> {
        let bin = resolve_seed_bin();
        let mut child = Command::new(&bin).arg("serve").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null())
            .spawn().map_err(|e| format!("spawn {bin} serve: {e}"))?;
        let stdin = child.stdin.take().ok_or("missing seed stdin")?;
        let stdout = child.stdout.take().ok_or("missing seed stdout")?;
        Ok(Self { child, stdin: Some(stdin), stdout })
    }

    pub fn raw_req(&mut self, cmd: u8, payload: &[u8]) -> Result<(i32, Vec<u8>), String> {
        let len = u32::try_from(payload.len()).map_err(|_| "payload > u32")?;
        let mut hdr = [0u8; 8];
        hdr[0] = cmd;
        hdr[4..8].copy_from_slice(&len.to_le_bytes());
        let stdin = self.stdin.as_mut().ok_or("seed closed")?;
        stdin.write_all(&hdr).map_err(|e| e.to_string())?;
        if !payload.is_empty() { stdin.write_all(payload).map_err(|e| e.to_string())?; }
        stdin.flush().map_err(|e| e.to_string())?;
        let mut rh = [0u8; 8];
        self.stdout.read_exact(&mut rh).map_err(|e| e.to_string())?;
        let st = i32::from_le_bytes([rh[0], rh[1], rh[2], rh[3]]);
        let rlen = u32::from_le_bytes([rh[4], rh[5], rh[6], rh[7]]) as usize;
        if rlen > MAX_IPC_BYTES { return Err(format!("ipc resp > limit: {rlen}")); }
        let mut resp = vec![0u8; rlen];
        if rlen > 0 { self.stdout.read_exact(&mut resp).map_err(|e| e.to_string())?; }
        Ok((st, resp))
    }
}

impl Drop for SeedProcess {
    fn drop(&mut self) {
        if let Some(mut s) = self.stdin.take() { let _ = s.write_all(&[0u8; 8]).and_then(|_| s.flush()); }
        let _ = self.child.wait();
    }
}

pub struct CasIndex {
    pub thms: BTreeSet<[u8; 128]>,
    pub checkers: BTreeMap<[u8; 128], ([u8; 128], u32)>,
    pub last_record: [u8; LEDGER_RECORD_BYTES],
    pub n_entries: u64,
}

impl CasIndex {
    pub fn empty() -> Self { Self { thms: BTreeSet::new(), checkers: BTreeMap::new(), last_record: [0; LEDGER_RECORD_BYTES], n_entries: 0 } }

    pub fn track_blob(&mut self, kind: u8, blob: &[u8], rd: &[u8; 128]) {
        if kind == 1 || kind == 3 { self.thms.insert(*rd); }
        if kind == 2 && blob.len() >= 12 && &blob[..8] == b"CHKR\x02\x02\x00\x00" {
            let n = u32::from_le_bytes([blob[8], blob[9], blob[10], blob[11]]);
            let off = 12usize.saturating_add((n as usize).saturating_mul(4));
            if let Some(st) = blob.get(off..off + 128) {
                let mut sd = [0u8; 128];
                sd.copy_from_slice(st);
                self.checkers.insert(*rd, (sd, n));
                self.thms.insert(sd);
            }
        } else if kind == 3 && blob.len() >= 148 && &blob[..8] == b"CHKA\x02\x02\x00\x00" {
            let nu = u32::from_le_bytes([blob[144], blob[145], blob[146], blob[147]]) as usize;
            for i in 0..nu.min(256) {
                if let Some(u) = blob.get(148 + i * 128..148 + (i + 1) * 128) {
                    let mut ud = [0u8; 128];
                    ud.copy_from_slice(u);
                    self.thms.insert(ud);
                }
            }
        }
    }
}

pub fn replay_ledger(cas: &Path, seed: &mut SeedProcess) -> Result<CasIndex, String> {
    let mut idx = CasIndex::empty();
    let data = match fs::read(cas.join("v2/ledger.bin")) {
        Ok(b) => b,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(idx),
        Err(e) => return Err(format!("read ledger.bin: {e}")),
    };
    if !data.len().is_multiple_of(LEDGER_RECORD_BYTES) { return Err(format!("corrupt ledger.bin len {}", data.len())); }
    for (i, ch) in data.as_chunks::<LEDGER_RECORD_BYTES>().0.iter().enumerate() {
        if &ch[..4] != b"LDG2" { return Err(format!("bad ledger magic at {i}")); }
        let kind = ch[12];
        let (mut bd, mut rd) = ([0u8; 128], [0u8; 128]);
        bd.copy_from_slice(&ch[16..144]);
        rd.copy_from_slice(&ch[144..272]);
        let bp = cas_blob_path(cas, kind, &Digest128(bd))?;
        let blob = match fs::read(&bp) {
            Ok(b) => b,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(format!("ERR_SNAPSHOT_COLD: missing genesis blob {}; run `wrela cas fetch --cas {}`", bp.display(), cas.display())),
            Err(e) => return Err(format!("read {}: {e}", bp.display())),
        };
        if hv2_tagged(blob_tag(kind)?, &blob).0 != bd { return Err(format!("ERR_HASH_COLLISION at {}", bp.display())); }
        let mut pl = Vec::with_capacity(LEDGER_RECORD_BYTES + blob.len());
        pl.extend_from_slice(ch);
        pl.extend_from_slice(&blob);
        let (st, _) = seed.raw_req(4, &pl)?;
        if st != 0 { return Err(format!("replay entry {i} failed: {st}")); }
        idx.last_record.copy_from_slice(ch);
        idx.n_entries += 1;
        idx.track_blob(kind, &blob, &rd);
    }
    Ok(idx)
}

pub fn append_ledger_record(cas: &Path, rec: &[u8; LEDGER_RECORD_BYTES]) -> Result<(), String> {
    let lp = cas.join("v2/ledger.bin");
    if let Some(p) = lp.parent() { fs::create_dir_all(p).map_err(|e| e.to_string())?; }
    OpenOptions::new().create(true).append(true).open(&lp)
        .and_then(|mut f| { f.write_all(rec)?; f.sync_all() })
        .map_err(|e| format!("append ledger: {e}"))
}

pub struct SnapSummary { pub tip: Digest128, pub n_entries: u64, pub n_thms: usize, pub n_checkers: usize, pub snap_digest: Digest128, pub path: PathBuf }

pub fn build_snapshot(cas: &Path, seed: &mut SeedProcess, idx: &CasIndex) -> Result<SnapSummary, String> {
    let (st, tr) = seed.raw_req(7, &[])?;
    if st != 0 || tr.len() != 136 { return Err(format!("TIP failed: {st}")); }
    let mut tip = [0u8; 128];
    tip.copy_from_slice(&tr[..128]);
    let n_entries = u64::from_le_bytes(tr[128..136].try_into().map_err(|_| "tip len")?);
    if n_entries != idx.n_entries { return Err(format!("entries mismatch: {n_entries} vs {}", idx.n_entries)); }
    let (dg_st, dg_r) = seed.raw_req(9, &[])?;
    let mut defgraph = [0u8; 128];
    if dg_st == 0 && dg_r.len() == 128 { defgraph.copy_from_slice(&dg_r); } else if dg_st != -9 { return Err(format!("DEFGRAPH failed: {dg_st}")); }
    let (mut pool, mut rows) = (Vec::new(), Vec::new());
    for d in &idx.thms {
        let (cst, cr) = seed.raw_req(6, d)?;
        if cst == 0 && cr.len() >= 4 {
            let ax = u32::from_le_bytes([cr[0], cr[1], cr[2], cr[3]]);
            let canon = &cr[4..];
            rows.push((*d, ax, canon.len() as u32, pool.len() as u64));
            pool.extend_from_slice(canon);
        }
    }
    let mut buf = Vec::with_capacity(688 + rows.len() * 144 + idx.checkers.len() * 264 + pool.len());
    buf.extend_from_slice(b"WSN2\x02\x02\x00\x00");
    buf.extend_from_slice(&tip);
    buf.extend_from_slice(&n_entries.to_le_bytes());
    buf.extend_from_slice(&idx.last_record);
    buf.extend_from_slice(&defgraph);
    buf.extend_from_slice(&(rows.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(idx.checkers.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(pool.len() as u64).to_le_bytes());
    for (d, ax, clen, coff) in &rows {
        buf.extend_from_slice(d);
        buf.extend_from_slice(&ax.to_le_bytes());
        buf.extend_from_slice(&clen.to_le_bytes());
        buf.extend_from_slice(&coff.to_le_bytes());
    }
    for (ch, (st_d, ni)) in &idx.checkers {
        buf.extend_from_slice(ch);
        buf.extend_from_slice(st_d);
        buf.extend_from_slice(&ni.to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes());
    }
    buf.extend_from_slice(&pool);
    let snap_digest = hv2_tagged(TAG_SNAP, &buf);
    buf.extend_from_slice(&snap_digest.0);
    let path = cas.join("v2/snapshot.wsn2");
    atomic_write_replace(&path, &buf)?;
    Ok(SnapSummary { tip: Digest128(tip), n_entries, n_thms: rows.len(), n_checkers: idx.checkers.len(), snap_digest, path })
}
