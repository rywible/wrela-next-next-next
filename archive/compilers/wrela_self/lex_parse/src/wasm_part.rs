//! Host runner for the standalone zero-import DetWasm `part lex_parse` module
//! (`LP5R`/`LP5O`, `part_abi_version() -> 5`, zero `W5EF` effects).

use holw_sdk::detwasm::{parse_det_wasm, DetWasmInstance, VmMemoryConfig};
use holw_sdk::v2::{hv2_tagged, Digest128};

use crate::core_no_std::hash_v2::TAG_V2_MODULE;
use crate::core_no_std::protocol::{
    decode_lp5o, encode_lp5r, DecodedLp5o, DEFAULT_LP_FUEL_BUDGET,
};

pub const LEX_PARSE_DETWASM: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/lex_parse.wasm"));
pub const DEFAULT_DETWASM_IN_CAP: u32 = 1024 * 1024;
pub const DEFAULT_DETWASM_OUT_CAP: u32 = 2 * 1024 * 1024;
pub const DEFAULT_DETWASM_STEP_FUEL: u64 = 500_000_000;

pub fn lex_parse_module_digest() -> Digest128 {
    hv2_tagged(TAG_V2_MODULE, LEX_PARSE_DETWASM)
}

pub struct LexParseDetWasmRunner {
    inst: DetWasmInstance,
    in_ptr: i32,
    in_cap: u32,
    out_ptr: i32,
    out_cap: u32,
}

impl LexParseDetWasmRunner {
    pub fn new() -> Result<Self, String> {
        let cfg = VmMemoryConfig {
            max_mem_pages: 4096,
            ..VmMemoryConfig::default()
        };
        let module = parse_det_wasm(LEX_PARSE_DETWASM)
            .map_err(|e| format!("parse_det_wasm(lex_parse.wasm) failed: {e:?}"))?;
        let mut inst = DetWasmInstance::instantiate(module, cfg)
            .map_err(|t| format!("instantiate(lex_parse.wasm) failed: {t:?}"))?;

        let abi = inst
            .call_i32_0("part_abi_version", 100_000)
            .map_err(|t| format!("part_abi_version trap: {t:?}"))?;
        if abi != 5 {
            return Err(format!("expected part_abi_version() == 5, got {abi}"));
        }

        let in_cap = DEFAULT_DETWASM_IN_CAP;
        let in_ptr = inst
            .call_i32_1("part_alloc", in_cap as i32, 100_000)
            .map_err(|t| format!("part_alloc(in_cap) trap: {t:?}"))?;
        if in_ptr <= 0 {
            return Err("part_alloc(in_cap) returned 0 (OOM)".into());
        }

        let out_cap = DEFAULT_DETWASM_OUT_CAP;
        let out_ptr = inst
            .call_i32_1("part_alloc", out_cap as i32, 100_000)
            .map_err(|t| format!("part_alloc(out_cap) trap: {t:?}"))?;
        if out_ptr <= 0 {
            return Err("part_alloc(out_cap) returned 0 (OOM)".into());
        }

        Ok(Self {
            inst,
            in_ptr,
            in_cap,
            out_ptr,
            out_cap,
        })
    }

    pub fn abi_version(&mut self) -> Result<i32, String> {
        self.inst
            .call_i32_0("part_abi_version", 100_000)
            .map_err(|t| format!("part_abi_version trap: {t:?}"))
    }

    /// Execute one raw `LP5R` frame inside the standalone zero-import DetWasm instance.
    /// Verifies that ZERO `W5EF` frames are emitted (`&resp[..4] != b"W5EF"`).
    pub fn step_raw(&mut self, lp5r_frame: &[u8]) -> Result<Vec<u8>, String> {
        let in_len = i32::try_from(lp5r_frame.len()).map_err(|_| "frame exceeds i32")?;
        let in_ptr = if lp5r_frame.len() <= self.in_cap as usize {
            self.in_ptr
        } else {
            let p = self
                .inst
                .call_i32_1("part_alloc", in_len, 1_000_000)
                .map_err(|t| format!("part_alloc(in_len) trap: {t:?}"))?;
            if p <= 0 {
                return Err("part_alloc(in_len) returned 0 (OOM)".into());
            }
            p
        };
        self.inst
            .memory_write(in_ptr as u32, lp5r_frame)
            .map_err(|t| format!("memory_write trap: {t:?}"))?;

        let n = self
            .inst
            .call_i32_4(
                "part_step",
                in_ptr,
                in_len,
                self.out_ptr,
                self.out_cap as i32,
                DEFAULT_DETWASM_STEP_FUEL,
            )
            .map_err(|t| format!("part_step trap: {t:?}"))?;
        if n < 0 {
            return Err(format!("part_step returned error code {n}"));
        }
        let resp = self
            .inst
            .memory_slice(self.out_ptr as u32, n as u32)
            .map_err(|t| format!("memory_slice trap: {t:?}"))?
            .to_vec();

        if resp.len() >= 4 && &resp[..4] == b"W5EF" {
            return Err("VIOLATION: part lex_parse emitted a W5EF effect frame (mask must be 0x0000)".into());
        }
        Ok(resp)
    }

    pub fn call_op(&mut self, op: u8, body: &[u8]) -> Result<DecodedLp5o, String> {
        let req = encode_lp5r(op, DEFAULT_LP_FUEL_BUDGET, 0x5752_454C_4135_0001, body);
        let raw = self.step_raw(&req)?;
        decode_lp5o(&raw)
    }

    pub fn total_fuel_consumed(&self) -> u64 {
        self.inst.total_fuel_consumed()
    }
}
