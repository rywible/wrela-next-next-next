// Zero-dep JSON manifest parser and verified CAS blob fetcher (Lock 2 §4.1 & §4.7).
use crate::seed_ipc::{atomic_write_replace, resolve_seed_bin, TAG_ACTIVE, TAG_MODULE, TAG_SNAP, TAG_WEIGHTS};
use holw_sdk::v2::{hv2_chk, hv2_file_untagged, hv2_holb, hv2_reg, hv2_tagged, Digest128, DIGEST_ALG_NAME_V2};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

enum JVal { Null, Bool, Num(u64), Str(String), Arr(Vec<JVal>), Obj(BTreeMap<String, JVal>) }
impl JVal {
    fn as_obj(&self) -> Option<&BTreeMap<String, JVal>> { if let JVal::Obj(m) = self { Some(m) } else { None } }
    fn as_arr(&self) -> Option<&[JVal]> { if let JVal::Arr(v) = self { Some(v) } else { None } }
    fn as_str(&self) -> Option<&str> { if let JVal::Str(s) = self { Some(s) } else { None } }
    fn as_u64(&self) -> Option<u64> { if let JVal::Num(n) = self { Some(*n) } else { None } }
}

struct JParser<'a> { b: &'a [u8], i: usize }
impl<'a> JParser<'a> {
    fn peek(&mut self) -> Option<u8> {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') { self.i += 1; }
        self.b.get(self.i).copied()
    }
    fn expect(&mut self, ch: u8) -> Result<(), String> {
        if self.peek() == Some(ch) { self.i += 1; Ok(()) } else { Err(format!("json expected '{}' at {}", ch as char, self.i)) }
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut s = String::new();
        while let Some(&c) = self.b.get(self.i) {
            self.i += 1;
            if c == b'"' { return Ok(s); }
            if c == b'\\' {
                let e = *self.b.get(self.i).ok_or("truncated escape")?;
                self.i += 1;
                s.push(match e { b'"' => '"', b'\\' => '\\', b'/' => '/', b'n' => '\n', b'r' => '\r', b't' => '\t', _ => return Err("bad escape".into()) });
            } else { s.push(c as char); }
        }
        Err("unterminated string".into())
    }
    fn parse_val(&mut self) -> Result<JVal, String> {
        match self.peek().ok_or("eof")? {
            b'"' => Ok(JVal::Str(self.parse_str()?)),
            b'{' => {
                self.i += 1;
                let mut m = BTreeMap::new();
                if self.peek() == Some(b'}') { self.i += 1; return Ok(JVal::Obj(m)); }
                loop {
                    let k = self.parse_str()?;
                    self.expect(b':')?;
                    m.insert(k, self.parse_val()?);
                    match self.peek() { Some(b',') => self.i += 1, Some(b'}') => { self.i += 1; return Ok(JVal::Obj(m)); } _ => return Err("bad object".into()) }
                }
            }
            b'[' => {
                self.i += 1;
                let mut v = Vec::new();
                if self.peek() == Some(b']') { self.i += 1; return Ok(JVal::Arr(v)); }
                loop {
                    v.push(self.parse_val()?);
                    match self.peek() { Some(b',') => self.i += 1, Some(b']') => { self.i += 1; return Ok(JVal::Arr(v)); } _ => return Err("bad array".into()) }
                }
            }
            b'0'..=b'9' => {
                let s = self.i;
                while self.i < self.b.len() && self.b[self.i].is_ascii_digit() { self.i += 1; }
                let num = std::str::from_utf8(&self.b[s..self.i]).map_err(|_| "num")?.parse::<u64>().map_err(|_| "u64")?;
                Ok(JVal::Num(num))
            }
            b't' if self.b[self.i..].starts_with(b"true") => { self.i += 4; Ok(JVal::Bool) }
            b'f' if self.b[self.i..].starts_with(b"false") => { self.i += 5; Ok(JVal::Bool) }
            b'n' if self.b[self.i..].starts_with(b"null") => { self.i += 4; Ok(JVal::Null) }
            c => Err(format!("unexpected byte 0x{c:02x}")),
        }
    }
}

fn safe_rel_path(p: &str) -> bool {
    !p.is_empty() && !p.starts_with('/') && !p.contains('\0') && !p.contains('\\') && p.split('/').all(|c| !c.is_empty() && c != "." && c != "..")
}

fn verify_blob(kind: &str, data: &[u8], exp: &Digest128) -> Result<(), String> {
    let ok = match kind {
        "holb" => hv2_holb(data) == *exp,
        "chk" => hv2_chk(data) == *exp,
        "reg" => hv2_reg(data) == *exp,
        "module" => hv2_tagged(TAG_MODULE, data) == *exp,
        "weights" => hv2_tagged(TAG_WEIGHTS, data) == *exp,
        "active" => hv2_tagged(TAG_ACTIVE, data) == *exp,
        "snapshot" => data.len() >= 688 && hv2_tagged(TAG_SNAP, &data[..data.len() - 128]) == *exp && &data[data.len() - 128..] == exp.as_bytes(),
        "ledger" | "file" | "raw" => hv2_file_untagged(data) == *exp,
        other => return Err(format!("unknown blob kind '{other}'")),
    };
    if ok { Ok(()) } else { Err(format!("v2 digest mismatch for {kind} (expected {})", exp.to_hex())) }
}

fn read_source_blob(rel: &str, url: Option<&str>, src_dir: Option<&Path>) -> Result<Vec<u8>, String> {
    if let Some(dir) = src_dir { return fs::read(dir.join(rel)).map_err(|e| format!("read {}: {e}", dir.join(rel).display())); }
    if let Some(u) = url {
        if let Some(local) = u.strip_prefix("file://") { return fs::read(local).map_err(|e| format!("read {local}: {e}")); }
        if u.starts_with("http://") || u.starts_with("https://") {
            let out = Command::new("curl").args(["-fsSL", u]).output().map_err(|e| format!("curl {u}: {e}"))?;
            if !out.status.success() { return Err(format!("curl {u} failed: {}", out.status)); }
            return Ok(out.stdout);
        }
    }
    Err(format!("no --source-dir or url for {rel}"))
}

pub fn run_fetch(manifest_path: &Path, cas: &Path, src_dir: Option<&Path>, verify_genesis: bool) -> Result<String, String> {
    let raw = fs::read(manifest_path).map_err(|e| format!("read {}: {e}", manifest_path.display()))?;
    let root = (JParser { b: &raw, i: 0 }).parse_val()?;
    let obj = root.as_obj().ok_or("manifest root must be object")?;
    if let Some(alg) = obj.get("digest_alg").and_then(JVal::as_str) {
        if alg != DIGEST_ALG_NAME_V2 { return Err(format!("unsupported digest_alg '{alg}'")); }
    }
    let mut items: Vec<(String, String, String, Option<String>)> = Vec::new();
    if let (Some(lp), Some(ld)) = (obj.get("ledger_path").and_then(JVal::as_str), obj.get("ledger_digest").and_then(JVal::as_str)) {
        items.push(("ledger".into(), lp.into(), ld.into(), None));
    }
    if let Some(blobs) = obj.get("blobs").and_then(JVal::as_arr) {
        for b in blobs {
            let bo = b.as_obj().ok_or("blob entry must be object")?;
            let kind = bo.get("kind").and_then(JVal::as_str).ok_or("blob missing kind")?;
            let path = bo.get("path").and_then(JVal::as_str).ok_or("blob missing path")?;
            let digest = bo.get("digest").and_then(JVal::as_str).ok_or("blob missing digest")?;
            items.push((kind.into(), path.into(), digest.into(), bo.get("url").and_then(JVal::as_str).map(String::from)));
        }
    }
    for (kind, rel, hex, url) in &items {
        if !safe_rel_path(rel) { return Err(format!("unsafe manifest path '{rel}'")); }
        let exp = Digest128::from_hex(hex).map_err(|e| format!("bad digest for {rel}: {e}"))?;
        let data = read_source_blob(rel, url.as_deref(), src_dir)?;
        verify_blob(kind, &data, &exp)?;
        atomic_write_replace(&cas.join(rel), &data)?;
    }
    let (mut tip_out, mut entries_out) = (obj.get("tip").and_then(JVal::as_str).unwrap_or("").to_string(), obj.get("entries").and_then(JVal::as_u64).unwrap_or(0));
    if verify_genesis {
        let bin = resolve_seed_bin();
        let out = Command::new(&bin).args(["replay", "--cas", &cas.to_string_lossy()]).output().map_err(|e| format!("run {bin} replay: {e}"))?;
        if !out.status.success() { return Err(format!("holw-seed replay failed: {}", String::from_utf8_lossy(&out.stderr))); }
        let text = String::from_utf8(out.stdout).map_err(|_| "non-utf8 replay output")?;
        let toks: Vec<&str> = text.split_whitespace().collect();
        if toks.len() != 4 || toks[0] != "tip" || toks[2] != "entries" { return Err(format!("unexpected replay output: {text:?}")); }
        let got_entries = toks[3].parse::<u64>().map_err(|_| "bad entries")?;
        if !tip_out.is_empty() && toks[1] != tip_out { return Err(format!("tip mismatch: got {}, want {tip_out}", toks[1])); }
        if obj.contains_key("entries") && got_entries != entries_out { return Err(format!("entries mismatch: got {got_entries}, want {entries_out}")); }
        tip_out = toks[1].into();
        entries_out = got_entries;
    }
    Ok(format!("{{\"schema_version\":1,\"digest_alg\":\"{DIGEST_ALG_NAME_V2}\",\"ok\":true,\"blobs_fetched\":{},\"verified_genesis\":{verify_genesis},\"tip\":\"{tip_out}\",\"entries\":{entries_out}}}", items.len()))
}
