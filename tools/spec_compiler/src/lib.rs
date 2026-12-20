#![forbid(unsafe_code)]

mod fmt;
mod lower;

use std::{fmt as stdfmt, fmt::Write as _, path::Path};
use holw_core::{hol::{AxiomSet, Kernel}, holb::{encode_holb, hash_thm_concl}, sha256::{sha256, to_hex, Hash}};

pub const SPEC_CONST_BASE: u32 = 0x1000_0000;

pub fn spec_const_id(symbol: &str) -> u32 {
    let mut buf = Vec::with_capacity(20 + symbol.len());
    buf.extend_from_slice(b"HOLW-SPEC-CONST-V1\0");
    buf.extend_from_slice(symbol.as_bytes());
    let h = sha256(&buf);
    SPEC_CONST_BASE | (u32::from_le_bytes([h[0], h[1], h[2], h[3]]) & 0x6FFF_FFFF)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecError {
    Io(String), Parse(String), ForbiddenFloat(String), ForbiddenMutability(String), ForbiddenUnsafe(String),
    ForbiddenImpure(String), UnannotatedItem(String), TypeError(String), Unsupported(String), Kernel(String),
}

impl stdfmt::Display for SpecError {
    fn fmt(&self, f: &mut stdfmt::Formatter<'_>) -> stdfmt::Result {
        let (t, m) = match self {
            Self::Io(s) => ("io", s), Self::Parse(s) => ("parse", s), Self::ForbiddenFloat(s) => ("forbidden float", s),
            Self::ForbiddenMutability(s) => ("forbidden mutability", s), Self::ForbiddenUnsafe(s) => ("forbidden unsafe", s),
            Self::ForbiddenImpure(s) => ("forbidden impure", s), Self::UnannotatedItem(s) => ("unannotated item", s),
            Self::TypeError(s) => ("type error", s), Self::Unsupported(s) => ("unsupported", s), Self::Kernel(s) => ("kernel", s),
        };
        write!(f, "{t}: {m}")
    }
}
impl std::error::Error for SpecError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledDef { pub name: String, pub is_intent: bool, pub const_id: u32, pub sig: String, pub formula: String, pub thm_hash: Hash }

#[derive(Debug, Clone)]
pub struct CompiledSpec { pub holb: Vec<u8>, pub thm_hash: Hash, pub defs: Vec<CompiledDef> }

impl CompiledSpec {
    pub fn format_canonical(&self) -> String {
        let mut out = String::new();
        for d in &self.defs {
            let k = if d.is_intent { "intent" } else { "const" };
            let _ = writeln!(out, "{k} {} [id=0x{:08x}] : {}\n  = {}\n  thm_hash = {}", d.name, d.const_id, d.sig, d.formula, to_hex(&d.thm_hash));
        }
        let _ = writeln!(out, "final_thm_hash = {}", to_hex(&self.thm_hash));
        out
    }
}

pub fn compile_source(source: &str) -> Result<CompiledSpec, SpecError> {
    let file = syn::parse_file(source).map_err(|e| SpecError::Parse(e.to_string()))?;
    let mut lo = lower::lower_file(&file)?;
    let ke = |e| SpecError::Kernel(format!("{e:?}"));
    let holb = encode_holb(&lo.arena, &lo.ops).map_err(ke)?;
    let (thm_hash, final_thm) = Kernel::new().verify_holb(&holb).map_err(ke)?;
    if final_thm.used_axioms != AxiomSet::EMPTY { return Err(SpecError::Kernel("non-empty axiom set".into())); }
    let mut defs = Vec::with_capacity(lo.defs.len());
    for d in &lo.defs {
        let ty = lo.arena.type_of_mut(d.rhs).map_err(ke)?;
        let lhs = lo.arena.mk_const0(d.const_id);
        let concl = lo.arena.mk_eq_typed(ty, lhs, d.rhs);
        defs.push(CompiledDef {
            name: d.name.clone(), is_intent: d.is_intent, const_id: d.const_id, sig: fmt::format_type(&lo.arena, ty),
            formula: fmt::format_term(&mut lo.arena, &lo.const_names, d.rhs), thm_hash: hash_thm_concl(&lo.arena, concl).map_err(ke)?,
        });
    }
    if defs.last().is_none_or(|d| d.thm_hash != thm_hash) { return Err(SpecError::Kernel("thm_hash mismatch".into())); }
    Ok(CompiledSpec { holb, thm_hash, defs })
}

pub fn compile_file(path: &Path) -> Result<CompiledSpec, SpecError> {
    compile_source(&std::fs::read_to_string(path).map_err(|e| SpecError::Io(e.to_string()))?)
}
