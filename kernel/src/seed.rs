use std::env;
use std::error::Error;
use std::fmt;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub const DIGEST128_LEN: usize = 128;
pub const LEDGER_REC_LEN: usize = 272;
const MAX_IPC_RESP_LEN: usize = 4 * 1024 * 1024 + 512;

pub type Digest128 = [u8; DIGEST128_LEN];
pub type LedgerRec = [u8; LEDGER_REC_LEN];

const CMD_QUIT: u8 = 0;
const CMD_ADMIT_HOLB: u8 = 1;
const CMD_REGISTER: u8 = 2;
const CMD_ADMIT_CHK: u8 = 3;
const CMD_REPLAY: u8 = 4;
const CMD_HAS_THM: u8 = 5;
const CMD_THM_CANON: u8 = 6;
const CMD_TIP: u8 = 7;
const CMD_LAST_VM: u8 = 8;
const CMD_DEFGRAPH: u8 = 9;
const CMD_DEFGRAPH_ROOT: u8 = 10;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeedVmOut {
    pub status: u32,
    pub trap: u32,
    pub pc: u32,
    pub fuel_used: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeedError {
    Kernel(i32),
    Io(String),
    Protocol(&'static str),
    BuildFailed(String),
}

impl fmt::Display for SeedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kernel(code) => write!(f, "holw-seed kernel error {code}"),
            Self::Io(msg) => write!(f, "holw-seed io error: {msg}"),
            Self::Protocol(msg) => write!(f, "holw-seed ipc protocol error: {msg}"),
            Self::BuildFailed(msg) => write!(f, "holw-seed build failed: {msg}"),
        }
    }
}

impl Error for SeedError {}

fn map_io(err: std::io::Error) -> SeedError {
    SeedError::Io(err.to_string())
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, SeedError> {
    let slice = bytes
        .get(off..off.saturating_add(4))
        .ok_or(SeedError::Protocol("short u32 field"))?;
    let arr: [u8; 4] = slice
        .try_into()
        .map_err(|_| SeedError::Protocol("invalid u32 slice"))?;
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, SeedError> {
    let slice = bytes
        .get(off..off.saturating_add(8))
        .ok_or(SeedError::Protocol("short u64 field"))?;
    let arr: [u8; 8] = slice
        .try_into()
        .map_err(|_| SeedError::Protocol("invalid u64 slice"))?;
    Ok(u64::from_le_bytes(arr))
}

pub fn seed_binary_path() -> Result<PathBuf, SeedError> {
    resolve_seed_binary()
}

fn resolve_seed_binary() -> Result<PathBuf, SeedError> {
    if let Ok(explicit) = env::var("HOLW_SEED_BIN") {
        if !explicit.is_empty() {
            return Ok(PathBuf::from(explicit));
        }
    }
    let seed_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("c99");
    let bin = seed_dir.join("build").join("holw-seed");
    if !bin.is_file() {
        let output = Command::new("make")
            .arg("-s")
            .arg("-C")
            .arg(&seed_dir)
            .output()
            .map_err(map_io)?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
            return Err(SeedError::BuildFailed(if stderr.is_empty() {
                format!("make exited with status {}", output.status)
            } else {
                stderr
            }));
        }
    }
    Ok(bin)
}

pub struct SeedCore {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: ChildStdout,
}

impl SeedCore {
    pub fn spawn() -> Result<Self, SeedError> {
        let bin = resolve_seed_binary()?;
        Self::spawn_bin(&bin)
    }

    pub fn spawn_bin(bin_path: &Path) -> Result<Self, SeedError> {
        let mut child = Command::new(bin_path)
            .arg("serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(map_io)?;
        let stdin = child
            .stdin
            .take()
            .ok_or(SeedError::Protocol("missing child stdin pipe"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or(SeedError::Protocol("missing child stdout pipe"))?;
        Ok(Self {
            child,
            stdin: Some(stdin),
            stdout,
        })
    }

    fn request(&mut self, cmd: u8, payload: &[u8]) -> Result<Vec<u8>, SeedError> {
        let len_u32 =
            u32::try_from(payload.len()).map_err(|_| SeedError::Protocol("payload exceeds u32"))?;
        let mut req_hdr = [0u8; 8];
        req_hdr[0] = cmd;
        req_hdr[4..8].copy_from_slice(&len_u32.to_le_bytes());

        let stdin = self
            .stdin
            .as_mut()
            .ok_or(SeedError::Protocol("seed bridge already closed"))?;
        stdin.write_all(&req_hdr).map_err(map_io)?;
        if !payload.is_empty() {
            stdin.write_all(payload).map_err(map_io)?;
        }
        stdin.flush().map_err(map_io)?;

        let mut resp_hdr = [0u8; 8];
        self.stdout.read_exact(&mut resp_hdr).map_err(map_io)?;
        let status = read_u32_le(&resp_hdr, 0)? as i32;
        let resp_len = read_u32_le(&resp_hdr, 4)? as usize;
        if resp_len > MAX_IPC_RESP_LEN {
            return Err(SeedError::Protocol("response exceeds ipc limit"));
        }
        let mut resp = vec![0u8; resp_len];
        if resp_len > 0 {
            self.stdout.read_exact(&mut resp).map_err(map_io)?;
        }
        if status != 0 {
            return Err(SeedError::Kernel(status));
        }
        Ok(resp)
    }

    fn parse_digest_and_rec(resp: &[u8]) -> Result<(Digest128, LedgerRec), SeedError> {
        if resp.len() != DIGEST128_LEN + LEDGER_REC_LEN {
            return Err(SeedError::Protocol("expected 400-byte digest+record reply"));
        }
        let mut d = [0u8; DIGEST128_LEN];
        let mut rec = [0u8; LEDGER_REC_LEN];
        d.copy_from_slice(&resp[..DIGEST128_LEN]);
        rec.copy_from_slice(&resp[DIGEST128_LEN..]);
        Ok((d, rec))
    }

    pub fn admit_holb(&mut self, blob: &[u8]) -> Result<(Digest128, LedgerRec), SeedError> {
        let resp = self.request(CMD_ADMIT_HOLB, blob)?;
        Self::parse_digest_and_rec(&resp)
    }

    pub fn register_checker(&mut self, blob: &[u8]) -> Result<(Digest128, LedgerRec), SeedError> {
        let resp = self.request(CMD_REGISTER, blob)?;
        Self::parse_digest_and_rec(&resp)
    }

    pub fn admit_chk(&mut self, blob: &[u8]) -> Result<(Digest128, LedgerRec), SeedError> {
        let resp = self.request(CMD_ADMIT_CHK, blob)?;
        Self::parse_digest_and_rec(&resp)
    }

    pub fn replay_record(&mut self, rec: &LedgerRec, blob: &[u8]) -> Result<(), SeedError> {
        let total = LEDGER_REC_LEN
            .checked_add(blob.len())
            .ok_or(SeedError::Protocol("replay payload overflow"))?;
        let mut buf = Vec::with_capacity(total);
        buf.extend_from_slice(rec);
        buf.extend_from_slice(blob);
        let resp = self.request(CMD_REPLAY, &buf)?;
        if !resp.is_empty() {
            return Err(SeedError::Protocol("unexpected replay reply payload"));
        }
        Ok(())
    }

    pub fn has_thm(&mut self, digest: &Digest128) -> Result<bool, SeedError> {
        let resp = self.request(CMD_HAS_THM, digest)?;
        if resp.len() != 1 || resp[0] > 1 {
            return Err(SeedError::Protocol("invalid has-thm reply"));
        }
        Ok(resp[0] == 1)
    }

    pub fn thm_canon(&mut self, digest: &Digest128) -> Result<(u32, Vec<u8>), SeedError> {
        let resp = self.request(CMD_THM_CANON, digest)?;
        if resp.len() < 4 {
            return Err(SeedError::Protocol("short thm-canon reply"));
        }
        let axioms = read_u32_le(&resp, 0)?;
        Ok((axioms, resp[4..].to_vec()))
    }

    pub fn tip(&mut self) -> Result<(Digest128, u64), SeedError> {
        let resp = self.request(CMD_TIP, &[])?;
        if resp.len() != DIGEST128_LEN + 8 {
            return Err(SeedError::Protocol("expected 136-byte tip reply"));
        }
        let mut tip = [0u8; DIGEST128_LEN];
        tip.copy_from_slice(&resp[..DIGEST128_LEN]);
        let n_entries = read_u64_le(&resp, DIGEST128_LEN)?;
        Ok((tip, n_entries))
    }

    pub fn last_vm(&mut self) -> Result<SeedVmOut, SeedError> {
        let resp = self.request(CMD_LAST_VM, &[])?;
        if resp.len() != 24 {
            return Err(SeedError::Protocol("expected 24-byte last-vm reply"));
        }
        Ok(SeedVmOut {
            status: read_u32_le(&resp, 0)?,
            trap: read_u32_le(&resp, 4)?,
            pc: read_u32_le(&resp, 8)?,
            fuel_used: read_u64_le(&resp, 16)?,
        })
    }

    pub fn defgraph(&mut self) -> Result<Digest128, SeedError> {
        let resp = self.request(CMD_DEFGRAPH, &[])?;
        if resp.len() != DIGEST128_LEN {
            return Err(SeedError::Protocol("expected 128-byte defgraph reply"));
        }
        let mut out = [0u8; DIGEST128_LEN];
        out.copy_from_slice(&resp);
        Ok(out)
    }

    /// Defgraph digest over the closure of a single root constant
    /// (per-root pin-manifest entries; see `holw-seed defgraph --cas D <root>`).
    pub fn defgraph_root(&mut self, root_ext: u32) -> Result<Digest128, SeedError> {
        let resp = self.request(CMD_DEFGRAPH_ROOT, &root_ext.to_le_bytes())?;
        if resp.len() != DIGEST128_LEN {
            return Err(SeedError::Protocol("expected 128-byte defgraph reply"));
        }
        let mut out = [0u8; DIGEST128_LEN];
        out.copy_from_slice(&resp);
        Ok(out)
    }

    pub fn close(mut self) -> Result<(), SeedError> {
        if self.stdin.is_some() {
            let _ = self.request(CMD_QUIT, &[]);
            self.stdin = None;
        }
        let status = self.child.wait().map_err(map_io)?;
        if !status.success() {
            return Err(SeedError::Io(format!("holw-seed exited with {status}")));
        }
        Ok(())
    }
}

impl Drop for SeedCore {
    fn drop(&mut self) {
        if let Some(mut stdin) = self.stdin.take() {
            let _ = stdin.write_all(&[CMD_QUIT, 0, 0, 0, 0, 0, 0, 0]);
            let _ = stdin.flush();
            drop(stdin);
        }
        if let Ok(None) = self.child.try_wait() {
            let _ = self.child.wait();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_refl_holb() -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(b"HOLB");
        b.extend_from_slice(&[2u8, 2u8, 0u8, 0u8]);
        b.extend_from_slice(&3u32.to_le_bytes());
        // ty 0: TY_APP(TY_BOOL, 0)
        b.push(0x01);
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        // tm 0: FVar(7, ty 0)
        b.push(0x11);
        b.extend_from_slice(&7u32.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        // op 0: REFL(tm 0)
        b.push(0x20);
        b.extend_from_slice(&0u32.to_le_bytes());
        b
    }

    #[test]
    fn seed_core_ipc_roundtrip() {
        let mut s1 = SeedCore::spawn().expect("spawn holw-seed");
        let (tip0, n0) = s1.tip().expect("genesis tip");
        assert_eq!(tip0, [0u8; 128]);
        assert_eq!(n0, 0);

        // Defgraph fails with ERR_PIN (-9) before roots are defined.
        assert_eq!(s1.defgraph(), Err(SeedError::Kernel(-9)));

        // Malformed blob fails with ERR_DECODE (-1) without mutating tip.
        assert_eq!(s1.admit_holb(b"BAD!"), Err(SeedError::Kernel(-1)));
        assert_eq!(s1.tip().expect("tip unchanged"), ([0u8; 128], 0));

        // Valid v2 .holb admits cleanly, updates tip, and is queryable.
        let holb = sample_refl_holb();
        let (thm_hash, rec) = s1.admit_holb(&holb).expect("admit refl holb");
        assert!(s1.has_thm(&thm_hash).expect("has_thm"));
        assert!(!s1.has_thm(&[0xAAu8; 128]).expect("has_thm missing"));

        let (axioms, canon) = s1.thm_canon(&thm_hash).expect("thm_canon");
        assert_eq!(axioms, 0);
        assert!(!canon.is_empty());

        let (tip1, n1) = s1.tip().expect("tip after admit");
        assert_ne!(tip1, [0u8; 128]);
        assert_eq!(n1, 1);

        let vm = s1.last_vm().expect("last_vm");
        assert_eq!(vm.status, 0);
        assert_eq!(vm.fuel_used, 0);

        // Independent SeedCore replays the record to bit-identical tip.
        let mut s2 = SeedCore::spawn().expect("spawn second holw-seed");
        s2.replay_record(&rec, &holb).expect("replay record");
        assert_eq!(s2.tip().expect("replayed tip"), (tip1, 1));
        assert!(s2.has_thm(&thm_hash).expect("replayed has_thm"));

        s1.close().expect("close s1");
        s2.close().expect("close s2");
    }
}
