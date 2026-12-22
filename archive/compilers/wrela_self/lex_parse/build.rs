//! Compiles `src/wasm_entry.rs` to a standalone zero-import DetWasm module
//! (`$OUT_DIR/lex_parse.wasm`) obeying Lock 2 §4.2, §5.1, and §7.4.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

const ALLOWED_EXPORTS: &[&str] = &["memory", "part_abi_version", "part_alloc", "part_step"];

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let entry_rs = manifest_dir.join("src/wasm_entry.rs");
    let raw_wasm = out_dir.join("lex_parse_raw.wasm");
    let final_wasm = out_dir.join("lex_parse.wasm");

    let watch_files = [
        "build.rs",
        "src/wasm_entry.rs",
        "src/core_no_std/mod.rs",
        "src/core_no_std/hash_v2.rs",
        "src/core_no_std/mir2.rs",
        "src/core_no_std/lexer_parser.rs",
        "src/core_no_std/elaborate.rs",
        "src/core_no_std/cnl.rs",
        "src/core_no_std/audit.rs",
        "src/core_no_std/hol_emit.rs",
        "src/core_no_std/hol_emit_stage4.rs",
        "src/core_no_std/protocol.rs",
    ];
    for f in watch_files {
        println!("cargo:rerun-if-changed={}", manifest_dir.join(f).display());
    }

    let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let status = Command::new(&rustc)
        .arg("--edition=2021")
        .arg("--crate-type=cdylib")
        .arg("--target=wasm32-unknown-unknown")
        .arg("-C")
        .arg("opt-level=3")
        .arg("-C")
        .arg("lto=fat")
        .arg("-C")
        .arg("codegen-units=1")
        .arg("-C")
        .arg("panic=abort")
        .arg("-C")
        .arg("debuginfo=0")
        .arg("-C")
        .arg("target-feature=-bulk-memory,-reference-types,-multivalue,-simd128")
        .arg("-C")
        .arg("link-arg=--initial-memory=10485760")
        .arg("-C")
        .arg("link-arg=--max-memory=268435456")
        .arg("-C")
        .arg("link-arg=--stack-first")
        .arg("-C")
        .arg("link-arg=-z")
        .arg("-C")
        .arg("link-arg=stack-size=262144")
        .arg("-C")
        .arg("link-arg=--export=part_abi_version")
        .arg("-C")
        .arg("link-arg=--export=part_alloc")
        .arg("-C")
        .arg("link-arg=--export=part_step")
        .arg("-o")
        .arg(&raw_wasm)
        .arg(&entry_rs)
        .status()
        .expect("invoke rustc for wasm32-unknown-unknown");
    assert!(
        status.success(),
        "failed to compile standalone DetWasm module lex_parse.wasm (status={status})"
    );

    let raw = fs::read(&raw_wasm).expect("read lex_parse_raw.wasm");
    let canonical = canonicalize_detwasm(&raw).expect("canonicalize DetWasm");
    fs::write(&final_wasm, canonical).expect("write lex_parse.wasm");
}

fn read_u32_leb(data: &[u8], pos: &mut usize) -> Result<u32, String> {
    let mut res = 0u32;
    let mut shift = 0u32;
    for _ in 0..5 {
        let b = *data.get(*pos).ok_or("unexpected EOF in LEB128")?;
        *pos += 1;
        res |= u32::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok(res);
        }
        shift += 7;
    }
    Err("LEB128 overflow".into())
}

fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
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

/// Strip custom/name/producer sections, filter exports to the 4 locked symbols,
/// enforce zero imports and Lock 2 §7.4 ascending section order.
fn canonicalize_detwasm(raw: &[u8]) -> Result<Vec<u8>, String> {
    if raw.len() < 8 || &raw[..8] != b"\0asm\x01\0\0\0" {
        return Err("bad wasm header".into());
    }
    let mut out = Vec::with_capacity(raw.len());
    out.extend_from_slice(&raw[..8]);
    let mut pos = 8usize;
    let mut last_sec = 0u8;

    while pos < raw.len() {
        let sec_id = raw[pos];
        pos += 1;
        let sec_len = read_u32_leb(raw, &mut pos)? as usize;
        let payload = raw
            .get(pos..pos + sec_len)
            .ok_or("truncated wasm section")?;
        pos += sec_len;

        // Drop custom sections (0) and DataCount (12) per Lock 2 §7.4 / DetWasm parser.
        if sec_id == 0 || sec_id == 12 {
            continue;
        }
        if sec_id == 2 {
            return Err("forbidden import section (sec 2) in standalone DetWasm".into());
        }
        if sec_id <= last_sec {
            return Err(format!("out-of-order wasm section {sec_id} after {last_sec}"));
        }
        last_sec = sec_id;

        if sec_id == 7 {
            // Filter Export section to ONLY the 4 locked exports.
            let mut ep = 0usize;
            let count = read_u32_leb(payload, &mut ep)?;
            let mut kept: Vec<(String, u8, u32)> = Vec::new();
            for _ in 0..count {
                let nlen = read_u32_leb(payload, &mut ep)? as usize;
                let nbytes = payload
                    .get(ep..ep + nlen)
                    .ok_or("truncated export name")?;
                ep += nlen;
                let name = std::str::from_utf8(nbytes)
                    .map_err(|_| "invalid utf8 export")?
                    .to_string();
                let kind = *payload.get(ep).ok_or("truncated export kind")?;
                ep += 1;
                let idx = read_u32_leb(payload, &mut ep)?;
                if ALLOWED_EXPORTS.contains(&name.as_str()) {
                    kept.push((name, kind, idx));
                }
            }
            if kept.len() != ALLOWED_EXPORTS.len() {
                return Err(format!(
                    "expected {} exports, found {:?}",
                    ALLOWED_EXPORTS.len(),
                    kept
                ));
            }
            let mut new_payload = Vec::new();
            write_u32_leb(&mut new_payload, kept.len() as u32);
            for (name, kind, idx) in kept {
                write_u32_leb(&mut new_payload, name.len() as u32);
                new_payload.extend_from_slice(name.as_bytes());
                new_payload.push(kind);
                write_u32_leb(&mut new_payload, idx);
            }
            out.push(7);
            write_u32_leb(&mut out, new_payload.len() as u32);
            out.extend_from_slice(&new_payload);
        } else {
            out.push(sec_id);
            write_u32_leb(&mut out, payload.len() as u32);
            out.extend_from_slice(payload);
        }
    }
    Ok(out)
}
