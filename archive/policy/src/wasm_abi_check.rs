//! Minimal audited Wasm binary ABI scanner for `WasmAbi::verify_module_bytes`.
//!
//! Runs after `holw_sdk::detwasm::parse_det_wasm` has already validated DetWasm conformance.
//! Extracts only linear-memory presence, entry export arity (`check`/`run`/`search`/first),
//! and `0xFD` `v128` SIMD opcode presence without depending on untrusted `archive/policy/`.

use holw_sdk::detwasm::ParseError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WasmAbiSummary {
    pub has_memory: bool,
    pub entry_export_arity: Option<usize>,
    pub has_simd: bool,
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn is_eof(&self) -> bool {
        self.pos >= self.buf.len()
    }

    fn read_u8(&mut self) -> Result<u8, ParseError> {
        let b = *self.buf.get(self.pos).ok_or(ParseError::UnexpectedEof)?;
        self.pos += 1;
        Ok(b)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ParseError> {
        let end = self.pos.checked_add(len).ok_or(ParseError::UnexpectedEof)?;
        let out = self.buf.get(self.pos..end).ok_or(ParseError::UnexpectedEof)?;
        self.pos = end;
        Ok(out)
    }

    fn read_u32(&mut self) -> Result<u32, ParseError> {
        let mut res = 0u32;
        let mut shift = 0u32;
        for _ in 0..5 {
            let b = self.read_u8()?;
            res |= u32::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err(ParseError::BadModule("u32 leb128 overflow"))
    }

    fn skip_sleb(&mut self, max_bytes: usize) -> Result<(), ParseError> {
        for _ in 0..max_bytes {
            let b = self.read_u8()?;
            if (b & 0x80) == 0 {
                return Ok(());
            }
        }
        Err(ParseError::BadModule("sleb128 overflow"))
    }
}

pub fn inspect_wasm_abi(wasm: &[u8]) -> Result<WasmAbiSummary, ParseError> {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\0\0\0" {
        return Err(ParseError::BadHeader);
    }
    let mut r = Reader::new(&wasm[8..]);
    let mut type_arities: Vec<usize> = Vec::new();
    let mut func_type_idxs: Vec<u32> = Vec::new();
    let mut func_exports: Vec<(String, u32)> = Vec::new();
    let mut has_memory = false;
    let mut has_simd = false;

    while !r.is_eof() {
        let sec_id = r.read_u8()?;
        let sec_len = r.read_u32()? as usize;
        let payload = r.read_slice(sec_len)?;
        let mut sr = Reader::new(payload);

        match sec_id {
            1 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    if sr.read_u8()? != 0x60 {
                        return Err(ParseError::BadModule("expected func type 0x60"));
                    }
                    let p_cnt = sr.read_u32()? as usize;
                    sr.read_slice(p_cnt)?;
                    let r_cnt = sr.read_u32()? as usize;
                    sr.read_slice(r_cnt)?;
                    type_arities.push(p_cnt);
                }
            }
            3 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    func_type_idxs.push(sr.read_u32()?);
                }
            }
            5 => {
                let count = sr.read_u32()?;
                if count > 0 {
                    has_memory = true;
                }
            }
            7 => {
                let count = sr.read_u32()? as usize;
                for _ in 0..count {
                    let nlen = sr.read_u32()? as usize;
                    let name_bytes = sr.read_slice(nlen)?;
                    let name = std::str::from_utf8(name_bytes)
                        .map_err(|_| ParseError::BadModule("non-utf8 export name"))?
                        .to_owned();
                    let kind = sr.read_u8()?;
                    let idx = sr.read_u32()?;
                    if kind == 0x00 {
                        func_exports.push((name, idx));
                    }
                }
            }
            10 => {
                let func_count = sr.read_u32()? as usize;
                for _ in 0..func_count {
                    let body_len = sr.read_u32()? as usize;
                    let body = sr.read_slice(body_len)?;
                    if body_contains_simd(body)? {
                        has_simd = true;
                    }
                }
            }
            _ => {}
        }
    }

    let find = |target: &str| func_exports.iter().find(|(n, _)| n == target);
    let chosen = find("check")
        .or_else(|| find("run"))
        .or_else(|| find("search"))
        .or_else(|| func_exports.first());

    let entry_export_arity = chosen.and_then(|(_, fidx)| {
        let tidx = *func_type_idxs.get(*fidx as usize)? as usize;
        type_arities.get(tidx).copied()
    });

    Ok(WasmAbiSummary {
        has_memory,
        entry_export_arity,
        has_simd,
    })
}

fn body_contains_simd(body: &[u8]) -> Result<bool, ParseError> {
    let mut br = Reader::new(body);
    let local_groups = br.read_u32()? as usize;
    for _ in 0..local_groups {
        let _rep = br.read_u32()?;
        let _ty = br.read_u8()?;
    }
    while !br.is_eof() {
        let op = br.read_u8()?;
        match op {
            0x02..=0x04 => {
                let _bt = br.read_u8()?;
            }
            0x0c | 0x0d | 0x10 | 0x20..=0x24 => {
                let _idx = br.read_u32()?;
            }
            0x0e => {
                let cnt = br.read_u32()? as usize;
                for _ in 0..=cnt {
                    let _lbl = br.read_u32()?;
                }
            }
            0x11 => {
                let _tidx = br.read_u32()?;
                let _tbl = br.read_u32()?;
            }
            0x28..=0x3e => {
                let _align = br.read_u32()?;
                let _off = br.read_u32()?;
            }
            0x3f | 0x40 => {
                let _mem = br.read_u8()?;
            }
            0x41 => br.skip_sleb(5)?,
            0x42 => br.skip_sleb(10)?,
            0xfc => {
                let sub = br.read_u32()?;
                match sub {
                    10 => {
                        let _d = br.read_u8()?;
                        let _s = br.read_u8()?;
                    }
                    11 => {
                        let _m = br.read_u8()?;
                    }
                    _ => {}
                }
            }
            0xfd => return Ok(true),
            _ => {}
        }
    }
    Ok(false)
}
