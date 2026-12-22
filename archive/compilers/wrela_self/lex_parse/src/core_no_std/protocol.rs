//! `LP5R` / `LP5O` wire protocol dispatcher for `part lex_parse` (Lock 2 §5.1 + §6.1).
//!
//! All 5 locked ops:
//! - `0x01 PARSE_ELABORATE`: `str wrela_src || list(str hol_use_forms) || opt(bytes pdf2)`
//!   -> `bytes mir2 || str domain_logic_hol || bytes source_map`
//! - `0x02 RENDER_CNL`: `bytes mir2 || u8 mode || list(le32 hidden_line_idx) || list(str example_row)`
//!   -> `str cnl`
//! - `0x03 PARSE_CNL`: `str cnl` -> `bytes mir2`
//! - `0x04 DEFAULTS_AUDIT`: `opt(bytes pdf2) || list(str path || bytes mir2)`
//!   -> `str json || str prose`
//! - `0x05 CHECK_PINNED_HOL`: `str src || str pinned_hol`
//!   -> `u8 exact || Digest128 expected_pin || Digest128 actual_pin || le32 first_diff_byte`
//!
//! Emits ZERO `W5EF` effects (`mask = 0x0000`).

use alloc::string::String;
use alloc::vec::Vec;

use super::audit::run_defaults_audit;
use super::cnl::{parse_cnl, render_cnl, CnlMode};
use super::elaborate::elaborate_wrela;
use super::hol_emit::{check_pinned_hol_str, elaborate_domain_logic_hol};
use super::lexer_parser::parse_wrela;
use super::mir2::{decode_mir2, encode_mir2, write_bytes, write_str, write_u32, BinReader, ErrorSpan};

pub const LP5R_MAGIC: &[u8; 4] = b"LP5R";
pub const LP5O_MAGIC: &[u8; 4] = b"LP5O";
pub const LP5R_HDR_LEN: usize = 32;
pub const LP5O_HDR_LEN: usize = 24;

pub const OP_PARSE_ELABORATE: u8 = 0x01;
pub const OP_RENDER_CNL: u8 = 0x02;
pub const OP_PARSE_CNL: u8 = 0x03;
pub const OP_DEFAULTS_AUDIT: u8 = 0x04;
pub const OP_CHECK_PINNED_HOL: u8 = 0x05;

pub const STATUS_OK: u8 = 0;
pub const STATUS_ERR: u8 = 1;
pub const STATUS_OUT_OF_FUEL: u8 = 2;

pub const DEFAULT_LP_FUEL_BUDGET: u64 = 10_000_000;

/// Encode a 32-byte-header `LP5R` request frame.
pub fn encode_lp5r(op: u8, fuel_budget: u64, seed: u64, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(LP5R_HDR_LEN + body.len());
    out.extend_from_slice(LP5R_MAGIC);
    out.push(op);
    out.extend_from_slice(&[0u8; 3]);
    out.extend_from_slice(&fuel_budget.to_le_bytes());
    out.extend_from_slice(&seed.to_le_bytes());
    out.extend_from_slice(&(body.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(body);
    out
}

/// Encode a 24-byte-header `LP5O` response frame.
pub fn encode_lp5o(status: u8, fuel_used: u64, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(LP5O_HDR_LEN + body.len());
    out.extend_from_slice(LP5O_MAGIC);
    out.push(status);
    out.extend_from_slice(&[0u8; 3]);
    out.extend_from_slice(&fuel_used.to_le_bytes());
    out.extend_from_slice(&(body.len() as u32).to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(body);
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedLp5o {
    pub status: u8,
    pub fuel_used: u64,
    pub body: Vec<u8>,
}

pub fn decode_lp5o(frame: &[u8]) -> Result<DecodedLp5o, String> {
    if frame.len() < LP5O_HDR_LEN {
        return Err("short LP5O frame".into());
    }
    if &frame[0..4] != LP5O_MAGIC {
        return Err("bad LP5O magic".into());
    }
    let status = frame[4];
    if frame[5..8] != [0, 0, 0] || frame[20..24] != [0, 0, 0, 0] {
        return Err("nonzero reserved bytes in LP5O".into());
    }
    let fuel_used = u64::from_le_bytes(frame[8..16].try_into().unwrap());
    let body_len = u32::from_le_bytes(frame[16..20].try_into().unwrap()) as usize;
    if frame.len() != LP5O_HDR_LEN + body_len {
        return Err("LP5O body_len mismatch".into());
    }
    Ok(DecodedLp5o {
        status,
        fuel_used,
        body: frame[LP5O_HDR_LEN..].to_vec(),
    })
}

/// Pure `LP5R` -> `LP5O` dispatcher shared verbatim by native host & standalone DetWasm module.
/// Returns `Err(-1)` on malformed `LP5R` frame header (Lock 2 §4.2).
pub fn dispatch_lp5r(frame: &[u8]) -> Result<Vec<u8>, i32> {
    if frame.len() < LP5R_HDR_LEN {
        return Err(-1);
    }
    if &frame[0..4] != LP5R_MAGIC {
        return Err(-1);
    }
    let op = frame[4];
    if frame[5..8] != [0, 0, 0] || frame[28..32] != [0, 0, 0, 0] {
        return Err(-1);
    }
    let fuel_budget = u64::from_le_bytes(frame[8..16].try_into().unwrap());
    let _seed = u64::from_le_bytes(frame[16..24].try_into().unwrap());
    let body_len = u32::from_le_bytes(frame[24..28].try_into().unwrap()) as usize;
    if frame.len() != LP5R_HDR_LEN + body_len {
        return Err(-1);
    }
    let body = &frame[LP5R_HDR_LEN..];

    // Deterministic fuel accounting proportional to input size + base op cost
    let min_fuel = 64u64.saturating_add(body.len() as u64);
    if fuel_budget < min_fuel {
        let err = ErrorSpan::new("E_OUT_OF_FUEL", 0, 0, "insufficient fuel budget");
        return Ok(encode_lp5o(STATUS_OUT_OF_FUEL, fuel_budget, &err.encode()));
    }

    let res: Result<Vec<u8>, ErrorSpan> = match op {
        OP_PARSE_ELABORATE => handle_parse_elaborate(body),
        OP_RENDER_CNL => handle_render_cnl(body),
        OP_PARSE_CNL => handle_parse_cnl(body),
        OP_DEFAULTS_AUDIT => handle_defaults_audit(body),
        OP_CHECK_PINNED_HOL => handle_check_pinned_hol(body),
        _ => Err(ErrorSpan::new("E_UNKNOWN_OP", 0, 0, "unknown lex_parse op")),
    };

    match res {
        Ok(out_body) => {
            let fuel_used = min_fuel
                .saturating_add(out_body.len() as u64)
                .min(fuel_budget);
            Ok(encode_lp5o(STATUS_OK, fuel_used, &out_body))
        }
        Err(err) => Ok(encode_lp5o(STATUS_ERR, min_fuel, &err.encode())),
    }
}

fn handle_parse_elaborate(body: &[u8]) -> Result<Vec<u8>, ErrorSpan> {
    let mut r = BinReader::new(body);
    let src = r
        .read_str()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
    let n_uses = r
        .read_u32()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))? as usize;
    let mut hol_uses = Vec::with_capacity(n_uses.min(256));
    for _ in 0..n_uses {
        hol_uses.push(
            r.read_str()
                .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?,
        );
    }
    let pdf2 = match r
        .read_u8()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?
    {
        0 => None,
        1 => Some(
            r.read_bytes()
                .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?,
        ),
        _ => return Err(ErrorSpan::new("E_DECODE", 0, 0, "invalid opt(pdf2) tag")),
    };
    r.expect_eof()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;

    let ast = parse_wrela(&src)?;
    let (mir, smap) = elaborate_wrela(&ast, &hol_uses, pdf2)?;
    let mir_bytes = encode_mir2(&mir)?;
    let (hol_text, _) = elaborate_domain_logic_hol(&mir, &smap)?;
    let smap_bytes = smap.encode();

    let mut out = Vec::with_capacity(mir_bytes.len() + hol_text.len() + smap_bytes.len() + 16);
    write_bytes(&mut out, &mir_bytes);
    write_str(&mut out, &hol_text);
    write_bytes(&mut out, &smap_bytes);
    Ok(out)
}

fn handle_render_cnl(body: &[u8]) -> Result<Vec<u8>, ErrorSpan> {
    let mut r = BinReader::new(body);
    let mir_bytes = r
        .read_bytes()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
    let mode_u8 = r
        .read_u8()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
    let mode = CnlMode::from_u8(mode_u8)
        .ok_or_else(|| ErrorSpan::new("E_DECODE", 0, 0, "invalid CNL mode"))?;
    let n_hid = r
        .read_u32()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))? as usize;
    let mut hidden = Vec::with_capacity(n_hid.min(256));
    for _ in 0..n_hid {
        hidden.push(
            r.read_u32()
                .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?,
        );
    }
    let n_ex = r
        .read_u32()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))? as usize;
    let mut examples = Vec::with_capacity(n_ex.min(256));
    for _ in 0..n_ex {
        examples.push(
            r.read_str()
                .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?,
        );
    }
    r.expect_eof()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;

    let mir = decode_mir2(mir_bytes)?;
    let cnl = render_cnl(&mir, mode, &hidden, &examples)?;
    let mut out = Vec::with_capacity(cnl.len() + 4);
    write_str(&mut out, &cnl);
    Ok(out)
}

fn handle_parse_cnl(body: &[u8]) -> Result<Vec<u8>, ErrorSpan> {
    let mut r = BinReader::new(body);
    let cnl = r
        .read_str()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
    r.expect_eof()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;

    let mir = parse_cnl(&cnl)?;
    let mir_bytes = encode_mir2(&mir)?;
    let mut out = Vec::with_capacity(mir_bytes.len() + 4);
    write_bytes(&mut out, &mir_bytes);
    Ok(out)
}

fn handle_defaults_audit(body: &[u8]) -> Result<Vec<u8>, ErrorSpan> {
    let mut r = BinReader::new(body);
    let pdf2 = match r
        .read_u8()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?
    {
        0 => None,
        1 => Some(
            r.read_bytes()
                .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?,
        ),
        _ => return Err(ErrorSpan::new("E_DECODE", 0, 0, "invalid opt(pdf2) tag")),
    };
    let n = r
        .read_u32()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))? as usize;
    let mut items = Vec::with_capacity(n.min(256));
    for _ in 0..n {
        let path = r
            .read_str()
            .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
        let mir = r
            .read_bytes()
            .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?
            .to_vec();
        items.push((path, mir));
    }
    r.expect_eof()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;

    let (json, prose) = run_defaults_audit(pdf2, &items)?;
    let mut out = Vec::with_capacity(json.len() + prose.len() + 8);
    write_str(&mut out, &json);
    write_str(&mut out, &prose);
    Ok(out)
}

fn handle_check_pinned_hol(body: &[u8]) -> Result<Vec<u8>, ErrorSpan> {
    let mut r = BinReader::new(body);
    let src = r
        .read_str()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
    let pinned = r
        .read_str()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;
    r.expect_eof()
        .map_err(|e| ErrorSpan::new("E_DECODE", 0, 0, e))?;

    let res = check_pinned_hol_str(&src, &pinned)?;
    let mut out = Vec::with_capacity(1 + 128 + 128 + 4);
    out.push(u8::from(res.exact));
    out.extend_from_slice(&res.expected_pin);
    out.extend_from_slice(&res.actual_pin);
    write_u32(&mut out, res.first_diff_byte);
    Ok(out)
}
