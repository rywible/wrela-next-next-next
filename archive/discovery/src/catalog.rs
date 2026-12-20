//! Read-only mechanical CAS theorem index and `wrela catalog sync` backend (Stage 4 PR-44).
//!
//! Strictly read-only toward `core/`:
//! - `build_mechanical_catalog` and `sync_mechanical_catalog` take `&Core`, enforcing
//!   ledger immutability at compile time.
//! - Generates one deterministic JSONL line per admitted `thm_hash`, sorted by
//!   `entry_id` ascending, with zero human prose.
//! - Uses zero external crates and iterative, depth- and visit-bounded HOL-W AST
//!   traversal so shared term DAGs never overflow the call stack.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use archive_policy::obligation::collect_probabilistic_thm_hashes_from_core;
use archive_prelude::admit_prelude;
use archive_provers::admit_wrapping_i32_theory_library;
use archive_theories::{admit_logic, admit_nat_list};
use holw_core::core::Core;
use holw_core::hol::{
    HolArena, TermId, TermKind, TypeId, TypeKind, CONST_BYTES_GET32, CONST_BYTES_GET8,
    CONST_BYTES_LEN, CONST_CHOICE, CONST_ENCODE_I32_LE, CONST_EQ, CONST_EVAL_WASM,
    CONST_IND_TYPE_ID, CONST_OUTCOME_OK_I32, CONST_PACK_WCHK_INPUT, CONST_U64_ADD, CONST_U64_LE,
    CONST_U64_SUB, CONST_VM_CALL_DEPTH, CONST_VM_DONE, CONST_VM_FUEL, CONST_VM_FUEL_LT,
    CONST_VM_FUNC, CONST_VM_GLOBAL, CONST_VM_INIT, CONST_VM_LOCAL, CONST_VM_MEM32, CONST_VM_MEM8,
    CONST_VM_MEM_LEN, CONST_VM_PC, CONST_VM_RESULT, CONST_VM_RET_OK, CONST_VM_RET_VAL,
    CONST_VM_RUN, CONST_WASM_BYTES, CONST_WASM_DECODE_OK, CONST_WASM_IS_OK, CONST_WASM_STEP,
    MAX_AST_DEPTH, TY_BOOL, TY_BYTES, TY_FUN, TY_HASH, TY_OUTCOME, TY_U32, TY_U64, TY_VM_STATE,
};
use holw_core::relation::{AdmitEntry, Relationship};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash, Sha256};
use holw_core::wasm::{Val, VmOutcome};
use holw_sdk::{C_AND, C_IMP, C_TRUE};

use crate::machine_check::push_json_str;
use crate::store::ensure_outside_cas_ledger;

pub const CATALOG_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_DIGEST_ALG: &str = "v1:sha256";

/// Domain separation prefix hashed before `canonical_statement` UTF-8 bytes when
/// computing `MechanicalCatalogRow::statement_digest`:
/// `SHA-256(b"HOLW-STMT-V1\0" || canonical_statement.as_bytes())`.
pub const STATEMENT_DIGEST_DOMAIN: &[u8] = b"HOLW-STMT-V1\0";

const MAX_TERM_VISITS: usize = 500_000;
const MAX_CANONICAL_CHARS: usize = 4 * 1024 * 1024;
const INLINE_BYTES_LIT_MAX: usize = 32;

static TMP_CATALOG_SEQ: AtomicU64 = AtomicU64::new(0);

// Well-known archive constant IDs used for canonical pretty-printing.
const C_FORALL: u32 = 0x3000_0001;
const C_FALSE: u32 = 0x3000_0002;
const C_NOT: u32 = 0x3000_0003;
const C_OR: u32 = 0x3000_0004;
const C_EXISTS: u32 = 0x3000_0005;
const C_COND: u32 = 0x3000_0006;

/// Deductive vs probabilistic proof-scope classification for mechanical catalog rows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CatalogProofScope {
    Deductive,
    Probabilistic,
}

impl CatalogProofScope {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Deductive => "deductive",
            Self::Probabilistic => "probabilistic",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "deductive" => Ok(Self::Deductive),
            "probabilistic" => Ok(Self::Probabilistic),
            other => Err(format!("unknown proof_scope `{other}`")),
        }
    }
}

/// One deterministic machine-extracted catalog row backed by `Core::replay`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MechanicalCatalogRow {
    pub schema_version: u32,
    pub digest_alg: String,
    pub entry_id: u64,
    pub thm_hash: Hash,
    pub proof_hash: Hash,
    pub checker_id: u32,
    pub relationship: Relationship,
    pub used_axioms: u32,
    pub proof_scope: CatalogProofScope,
    pub used_thms: Vec<Hash>,
    pub used_modules: Vec<Hash>,
    pub canonical_statement: String,
    pub statement_digest: Hash,
    pub type_signature: String,
    pub head_symbols: Vec<String>,
    pub binder_arity: usize,
    pub term_nodes: usize,
    pub reuse_count: usize,
    pub admitted_commit: String,
}

/// Summary report returned by `sync_mechanical_catalog`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogSyncReport {
    pub out_path: PathBuf,
    pub row_count: usize,
    pub total_entries_scanned: usize,
    pub deductive_count: usize,
    pub probabilistic_count: usize,
    pub digest_alg: String,
    pub file_sha256: Hash,
    pub check_only: bool,
    pub changed: bool,
    pub admitted_commit: String,
}

impl CatalogSyncReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(320);
        let _ = write!(out, r#"{{"schema_version":{},"out_path":"#, CATALOG_SCHEMA_VERSION);
        push_json_str(&mut out, &self.out_path.to_string_lossy());
        let _ = write!(
            out,
            r#","row_count":{},"total_entries_scanned":{},"deductive_count":{},"probabilistic_count":{},"digest_alg":"#,
            self.row_count,
            self.total_entries_scanned,
            self.deductive_count,
            self.probabilistic_count,
        );
        push_json_str(&mut out, &self.digest_alg);
        let _ = write!(
            out,
            r#","file_sha256":"{}","check_only":{},"changed":{},"admitted_commit":"#,
            to_hex(&self.file_sha256),
            if self.check_only { "true" } else { "false" },
            if self.changed { "true" } else { "false" },
        );
        push_json_str(&mut out, &self.admitted_commit);
        out.push('}');
        out
    }
}

/// Computes the domain-tagged SHA-256 digest of a canonical HOL-W statement:
/// `SHA-256(b"HOLW-STMT-V1\0" || canonical_statement.as_bytes())`.
pub fn compute_statement_digest(canonical_statement: &str) -> Hash {
    let mut h = Sha256::new();
    h.update(STATEMENT_DIGEST_DOMAIN);
    h.update(canonical_statement.as_bytes());
    h.finalize()
}

/// Returns a deterministic canonical display name for a HOL-W type constructor ID.
pub fn type_display_name(id: u32) -> String {
    match id {
        TY_BOOL => "bool".to_owned(),
        TY_FUN => "fun".to_owned(),
        TY_BYTES => "bytes".to_owned(),
        TY_HASH => "hash".to_owned(),
        TY_U64 => "u64".to_owned(),
        TY_OUTCOME => "outcome".to_owned(),
        TY_U32 => "u32".to_owned(),
        CONST_IND_TYPE_ID => "ind".to_owned(),
        TY_VM_STATE => "vm_state".to_owned(),
        0x3000_0010 => "unit".to_owned(),
        0x3000_0022 => "pair".to_owned(),
        0x3000_0104 => "nat".to_owned(),
        0x3000_0123 => "list".to_owned(),
        0x3002_0000 => "seat".to_owned(),
        0x3002_0003 => "seat_mask".to_owned(),
        0x3002_0006 => "seats_event".to_owned(),
        0x3002_0009 => "seats_reply".to_owned(),
        0x3002_000C => "rep_ref".to_owned(),
        0x3002_000F => "rep_bitset".to_owned(),
        0x3003_0013 => "sw_nat".to_owned(),
        0x3004_0002 => "u32_endomap".to_owned(),
        0x300B_0000 => "holw_rule".to_owned(),
        0x300B_0040 => "check_envelope".to_owned(),
        other => format!("t_{other:08x}"),
    }
}

/// Returns a deterministic canonical display name for a HOL-W constant ID.
/// Unknown constants render deterministically as `c_<8-hex>`.
pub fn const_display_name(id: u32) -> String {
    if let Some(s) = known_const_name(id) {
        s.to_owned()
    } else {
        format!("c_{id:08x}")
    }
}

fn known_const_name(id: u32) -> Option<&'static str> {
    Some(match id {
        // Core built-in constants
        CONST_EQ => "eq",
        CONST_EVAL_WASM => "eval_wasm",
        CONST_CHOICE => "choice",
        CONST_WASM_DECODE_OK => "wasm_decode_ok",
        CONST_WASM_STEP => "wasm_step",
        CONST_WASM_IS_OK => "wasm_is_ok",
        CONST_ENCODE_I32_LE => "encode_i32_le",
        CONST_OUTCOME_OK_I32 => "outcome_ok_i32",
        CONST_PACK_WCHK_INPUT => "pack_wchk_input",
        CONST_WASM_BYTES => "wasm_bytes",
        CONST_BYTES_LEN => "bytes_len",
        CONST_BYTES_GET8 => "bytes_get8",
        CONST_BYTES_GET32 => "bytes_get32",
        CONST_VM_INIT => "vm_init",
        CONST_VM_RUN => "vm_run",
        CONST_VM_RESULT => "vm_result",
        CONST_VM_DONE => "vm_done",
        CONST_VM_RET_OK => "vm_ret_ok",
        CONST_VM_RET_VAL => "vm_ret_val",
        CONST_VM_FUNC => "vm_func",
        CONST_VM_PC => "vm_pc",
        CONST_VM_LOCAL => "vm_local",
        CONST_VM_GLOBAL => "vm_global",
        CONST_VM_MEM8 => "vm_mem8",
        CONST_VM_MEM32 => "vm_mem32",
        CONST_VM_MEM_LEN => "vm_mem_len",
        CONST_VM_CALL_DEPTH => "vm_call_depth",
        CONST_VM_FUEL => "vm_fuel",
        CONST_VM_FUEL_LT => "vm_fuel_lt",
        CONST_U64_LE => "u64_le",
        CONST_U64_SUB => "u64_sub",
        CONST_U64_ADD => "u64_add",
        // Prelude
        C_TRUE => "true",
        C_AND => "and",
        C_IMP => "imp",
        // Specs policy
        0x2000_0001 => "wrela_or",
        0x2000_0010 => "seats_ref_spec",
        0x2000_0011 => "seats_bitset_spec",
        0x2000_0012 => "seats_spec",
        0x2000_0013 => "seats_migrate_spec",
        0x2000_0014 => "seats_migrate_back_spec",
        0x2000_0020 => "store_trace_spec",
        0x2000_0030 => "universe_trace_spec",
        // Logic (`archive/theories/src/logic.rs`)
        C_FORALL => "forall",
        C_FALSE => "false",
        C_NOT => "not",
        C_OR => "or",
        C_EXISTS => "exists",
        C_COND => "cond",
        0x3000_0011 => "abs_unit",
        0x3000_0012 => "rep_unit",
        0x3000_0013 => "unit_val",
        0x3000_0020 => "mk_pair_rep",
        0x3000_0021 => "is_pair_rep",
        0x3000_0023 => "abs_pair",
        0x3000_0024 => "rep_pair",
        0x3000_0025 => "pair",
        0x3000_0026 => "fst",
        0x3000_0027 => "snd",
        // Nat & List (`archive/theories/src/nat_list.rs`)
        0x3000_0101 => "ind_suc",
        0x3000_0102 => "ind_zero",
        0x3000_0103 => "is_nat_rep",
        0x3000_0105 => "abs_nat",
        0x3000_0106 => "rep_nat",
        0x3000_0107 => "nat_zero",
        0x3000_0108 => "nat_suc",
        0x3000_0109 => "nat_pred",
        0x3000_0120 => "nil_rep",
        0x3000_0121 => "cons_rep",
        0x3000_0122 => "is_list_rep",
        0x3000_0124 => "abs_list",
        0x3000_0125 => "rep_list",
        0x3000_0126 => "nil",
        0x3000_0127 => "cons",
        0x3000_0128 => "fold_rel",
        0x3000_0129 => "list_fold",
        0x3000_012A => "append",
        // Simulation (`archive/theories/src/simulation.rs`)
        0x3001_0001 => "spec_trace",
        0x3001_0002 => "allowed_trace",
        0x3001_0003 => "impl_run_from",
        0x3001_0004 => "impl_run",
        0x3001_0005 => "run_with_migration",
        0x3001_0006 => "forward_sim",
        0x3001_0007 => "rel_forward_sim",
        0x3001_0010 => "choose_bool_step",
        0x3001_0011 => "always_false_step",
        0x3001_0012 => "always_true_step",
        // Switch / Rollout (`specs/bridges/src/rollout.rs`)
        0x3003_0001 => "sw_true",
        0x3003_0002 => "sw_and",
        0x3003_0003 => "sw_imp",
        0x3003_0004 => "sw_forall",
        0x3003_0005 => "sw_false",
        0x3003_0006 => "sw_not",
        0x3003_0007 => "sw_exists",
        0x3003_0016 => "sw_zero",
        0x3003_0017 => "sw_suc",
        0x3003_0021 => "sw_add",
        0x3003_0022 => "sw_bit0",
        0x3003_0023 => "sw_bit1",
        0x3003_0024 => "sw_le",
        0x3003_0025 => "sw_lt",
        0x3003_0026 => "sw_cond",
        0x3003_0027 => "sw_sub",
        0x3003_0029 => "sw_mul",
        0x3003_002A => "sw_div",
        0x3003_002C => "sw_eval_rollout",
        0x3003_0030 => "switch_gate_claim",
        0x3003_0031 => "switch_rollout_claim",
        // Rewrites (`archive/theories/src/rewrites.rs`)
        0x3004_0001 => "u32_fn_pred",
        0x3004_0003 => "abs_u32_endomap",
        0x3004_0004 => "rep_u32_endomap",
        0x3004_0010 => "w32_add",
        0x3004_0011 => "w32_sub",
        0x3004_0012 => "w32_mul",
        0x3004_0013 => "w32_and",
        0x3004_0014 => "w32_or",
        0x3004_0015 => "w32_xor",
        0x3004_0016 => "w32_shl",
        0x3004_0017 => "w32_shr_u",
        0x3004_0018 => "w32_eq",
        0x3004_0019 => "w32_ne",
        0x3004_001A => "w32_lt_u",
        0x3004_001B => "w32_le_s",
        0x3004_001C => "w32_ge_u",
        0x3004_001D => "w32_eqz",
        0x3004_0020 => "w32_wrap_step",
        0x3004_0021 => "w32_zero_noise",
        0x3004_0022 => "w32_one_unit",
        0x3004_0030 => "fn_eq_all",
        0x3004_0031 => "is_separating_pred",
        0x3004_0032 => "frag_const_u32",
        0x3004_0033 => "agrees_at_0",
        // Reflection (`specs/bridges/src/prov_holw.rs`)
        0x300B_0030 => "prov_holw_closed",
        0x300B_0031 => "prov_holw",
        0x300B_0032 => "k0_prov_holw",
        0x300B_0033 => "pack_check_input",
        0x300B_0034 => "detvm_accepts",
        0x300B_0035 => "checker_sound",
        0x300B_0036 => "checker_simulates",
        0x300B_0037 => "checker_byte_refines",
        0x300B_0038 => "checker_sim_refines",
        _ => return None,
    })
}

fn format_bytes_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Deterministic, iterative, depth-bounded canonical HOL-W type pretty-printer.
pub fn format_canonical_type(arena: &HolArena, ty: TypeId) -> Result<String, String> {
    let mut cache = HashMap::new();
    format_canonical_type_cached(arena, ty, &mut cache)
}

fn format_canonical_type_cached(
    arena: &HolArena,
    ty: TypeId,
    cache: &mut HashMap<TypeId, String>,
) -> Result<String, String> {
    if let Some(existing) = cache.get(&ty) {
        return Ok(existing.clone());
    }
    enum Frame {
        Emit(TypeId, u8, usize),
        Text(&'static str),
    }

    let mut out = String::with_capacity(32);
    let mut stack = vec![Frame::Emit(ty, 0, 0)];
    let mut visits = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.push_str(s),
            Frame::Emit(cur, min_prec, depth) => {
                if depth > MAX_AST_DEPTH as usize {
                    return Err("type AST depth limit exceeded".to_owned());
                }
                visits += 1;
                if visits > MAX_TERM_VISITS {
                    return Err("type visit limit exceeded".to_owned());
                }
                if let Some(cached) = cache.get(&cur) {
                    let is_fun = matches!(
                        arena.types.get(cur),
                        Ok(TypeKind::App(TY_FUN, args)) if args.len() == 2
                    );
                    if min_prec > 0 && is_fun {
                        out.push('(');
                        out.push_str(cached);
                        out.push(')');
                    } else {
                        out.push_str(cached);
                    }
                    continue;
                }
                match arena
                    .types
                    .get(cur)
                    .map_err(|e| format!("invalid TypeId {}: {e:?}", cur.0))?
                {
                    TypeKind::Var(v) => {
                        if *v < 26 {
                            out.push('\'');
                            out.push((b'a' + *v as u8) as char);
                        } else {
                            let _ = write!(out, "'t{v}");
                        }
                    }
                    TypeKind::App(TY_FUN, args) if args.len() == 2 => {
                        let needs_parens = min_prec > 0;
                        if needs_parens {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Emit(args[1], 0, depth + 1));
                        stack.push(Frame::Text(" -> "));
                        stack.push(Frame::Emit(args[0], 1, depth + 1));
                        if needs_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    TypeKind::App(ctor, args) => {
                        out.push_str(&type_display_name(*ctor));
                        if !args.is_empty() {
                            stack.push(Frame::Text(">"));
                            for (idx, &arg) in args.iter().enumerate().rev() {
                                stack.push(Frame::Emit(arg, 0, depth + 1));
                                if idx > 0 {
                                    stack.push(Frame::Text(", "));
                                }
                            }
                            stack.push(Frame::Text("<"));
                        }
                    }
                }
                if out.len() > MAX_CANONICAL_CHARS {
                    return Err("canonical type exceeded size limit".to_owned());
                }
            }
        }
    }

    cache.insert(ty, out.clone());
    Ok(out)
}

fn match_quantifier(arena: &HolArena, t: TermId) -> Option<(&'static str, TypeId, TermId)> {
    let &TermKind::App(f, pred) = arena.terms.get(t).ok()? else {
        return None;
    };
    let TermKind::Const(c, ty_args) = arena.terms.get(f).ok()? else {
        return None;
    };
    let kw = match *c {
        C_FORALL => "forall",
        C_EXISTS => "exists",
        _ => return None,
    };
    let [ty] = ty_args.as_slice() else {
        return None;
    };
    match arena.terms.get(pred).ok()? {
        &TermKind::Abs(abs_ty, body) if abs_ty == *ty => Some((kw, *ty, body)),
        _ => None,
    }
}

fn match_infix_binop(arena: &HolArena, t: TermId) -> Option<(&'static str, u8, u8, u8, TermId, TermId)> {
    let &TermKind::App(fl, rhs) = arena.terms.get(t).ok()? else {
        return None;
    };
    let &TermKind::App(head, lhs) = arena.terms.get(fl).ok()? else {
        return None;
    };
    let TermKind::Const(c, ty_args) = arena.terms.get(head).ok()? else {
        return None;
    };
    // Returns (operator, op_prec, lhs_min_prec, rhs_min_prec, lhs, rhs)
    match (*c, ty_args.as_slice()) {
        (C_IMP, []) => Some((" ==> ", 1, 2, 1, lhs, rhs)),
        (C_OR, []) => Some((" \\/ ", 2, 3, 2, lhs, rhs)),
        (C_AND, []) => Some((" /\\ ", 3, 4, 3, lhs, rhs)),
        (CONST_EQ, [_]) => Some((" = ", 4, 5, 5, lhs, rhs)),
        _ => None,
    }
}

fn format_outcome(outcome: VmOutcome) -> String {
    match outcome {
        VmOutcome::Ok(None) => "ok()".to_owned(),
        VmOutcome::Ok(Some(Val::I32(v))) => format!("ok_i32({v})"),
        VmOutcome::Ok(Some(Val::I64(v))) => format!("ok_i64({v})"),
        VmOutcome::Ok(Some(Val::V128(v))) => format!("ok_v128({})", format_bytes_hex(&v)),
        VmOutcome::Trap(t) => format!("trap({t:?})"),
    }
}

/// Deterministic, iterative, depth-bounded canonical HOL-W term pretty-printer.
pub fn format_canonical_term(arena: &HolArena, term: TermId) -> Result<String, String> {
    let mut type_cache = HashMap::new();
    format_canonical_term_with_cache(arena, term, &mut type_cache)
}

fn format_canonical_term_with_cache(
    arena: &HolArena,
    term: TermId,
    type_cache: &mut HashMap<TypeId, String>,
) -> Result<String, String> {
    enum Frame {
        Emit {
            tid: TermId,
            binder_depth: usize,
            min_prec: u8,
            ast_depth: usize,
        },
        Text(&'static str),
        Owned(String),
    }

    let mut out = String::with_capacity(128);
    let mut stack = vec![Frame::Emit {
        tid: term,
        binder_depth: 0,
        min_prec: 0,
        ast_depth: 0,
    }];
    let mut visits = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.push_str(s),
            Frame::Owned(s) => out.push_str(&s),
            Frame::Emit {
                tid,
                binder_depth,
                min_prec,
                ast_depth,
            } => {
                if ast_depth > MAX_AST_DEPTH as usize {
                    return Err("term AST depth limit exceeded".to_owned());
                }
                visits += 1;
                if visits > MAX_TERM_VISITS {
                    return Err("term formatting visit limit exceeded".to_owned());
                }

                if let Some((kw, q_ty, body)) = match_quantifier(arena, tid) {
                    let ty_str = format_canonical_type_cached(arena, q_ty, type_cache)?;
                    let needs_parens = min_prec > 0;
                    if needs_parens {
                        stack.push(Frame::Text(")"));
                    }
                    stack.push(Frame::Emit {
                        tid: body,
                        binder_depth: binder_depth + 1,
                        min_prec: 0,
                        ast_depth: ast_depth + 1,
                    });
                    stack.push(Frame::Owned(format!("{kw} x{binder_depth}:{ty_str}. ")));
                    if needs_parens {
                        stack.push(Frame::Text("("));
                    }
                    continue;
                }

                if let Some((op, op_prec, lhs_prec, rhs_prec, lhs, rhs)) =
                    match_infix_binop(arena, tid)
                {
                    let needs_parens = min_prec > op_prec;
                    if needs_parens {
                        stack.push(Frame::Text(")"));
                    }
                    stack.push(Frame::Emit {
                        tid: rhs,
                        binder_depth,
                        min_prec: rhs_prec,
                        ast_depth: ast_depth + 1,
                    });
                    stack.push(Frame::Text(op));
                    stack.push(Frame::Emit {
                        tid: lhs,
                        binder_depth,
                        min_prec: lhs_prec,
                        ast_depth: ast_depth + 1,
                    });
                    if needs_parens {
                        stack.push(Frame::Text("("));
                    }
                    continue;
                }

                match arena
                    .terms
                    .get(tid)
                    .map_err(|e| format!("invalid TermId {}: {e:?}", tid.0))?
                {
                    TermKind::BVar(idx, ty) => {
                        let i = *idx as usize;
                        if i < binder_depth {
                            let _ = write!(out, "x{}", binder_depth - 1 - i);
                        } else {
                            let ty_str = format_canonical_type_cached(arena, *ty, type_cache)?;
                            let _ = write!(out, "bvar#{idx}:{ty_str}");
                        }
                    }
                    TermKind::FVar(id, ty) => {
                        let ty_str = format_canonical_type_cached(arena, *ty, type_cache)?;
                        let _ = write!(out, "v{id}:{ty_str}");
                    }
                    TermKind::Const(id, ty_args) => {
                        if let Some(name) = known_const_name(*id) {
                            out.push_str(name);
                        } else {
                            let _ = write!(out, "c_{id:08x}");
                        }
                        if !ty_args.is_empty() {
                            out.push('[');
                            for (idx, &arg_ty) in ty_args.iter().enumerate() {
                                if idx > 0 {
                                    out.push_str(", ");
                                }
                                let ty_str =
                                    format_canonical_type_cached(arena, arg_ty, type_cache)?;
                                out.push_str(&ty_str);
                            }
                            out.push(']');
                        }
                    }
                    TermKind::Abs(ty, body) => {
                        let ty_str = format_canonical_type_cached(arena, *ty, type_cache)?;
                        let needs_parens = min_prec > 0;
                        if needs_parens {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Emit {
                            tid: *body,
                            binder_depth: binder_depth + 1,
                            min_prec: 0,
                            ast_depth: ast_depth + 1,
                        });
                        stack.push(Frame::Owned(format!("\\x{binder_depth}:{ty_str}. ")));
                        if needs_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    TermKind::App(f, a) => {
                        // Flatten left-nested application spine iteratively without absorbing
                        // a head that is itself a quantifier or infix expression.
                        let mut args = vec![*a];
                        let mut head = *f;
                        let mut spine_depth = ast_depth + 1;
                        while match_quantifier(arena, head).is_none()
                            && match_infix_binop(arena, head).is_none()
                        {
                            let Ok(&TermKind::App(next_f, next_a)) = arena.terms.get(head) else {
                                break;
                            };
                            spine_depth += 1;
                            if spine_depth > MAX_AST_DEPTH as usize {
                                return Err("application spine depth limit exceeded".to_owned());
                            }
                            args.push(next_a);
                            head = next_f;
                        }
                        let needs_parens = min_prec > 5;
                        if needs_parens {
                            stack.push(Frame::Text(")"));
                        }
                        for arg in args {
                            stack.push(Frame::Emit {
                                tid: arg,
                                binder_depth,
                                min_prec: 6,
                                ast_depth: ast_depth + 1,
                            });
                            stack.push(Frame::Text(" "));
                        }
                        stack.push(Frame::Emit {
                            tid: head,
                            binder_depth,
                            min_prec: 6,
                            ast_depth: ast_depth + 1,
                        });
                        if needs_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    TermKind::HashLit(h) => {
                        let _ = write!(out, "hash[{}]", to_hex(h));
                    }
                    TermKind::BytesLit(b) => {
                        if b.len() <= INLINE_BYTES_LIT_MAX {
                            let _ = write!(out, "bytes[{}]", format_bytes_hex(b));
                        } else {
                            let digest = sha256(b);
                            let _ = write!(out, "bytes[len={},sha256={}]", b.len(), to_hex(&digest));
                        }
                    }
                    TermKind::U32Lit(v) => {
                        let _ = write!(out, "{v}u32");
                    }
                    TermKind::U64Lit(v) => {
                        let _ = write!(out, "{v}u64");
                    }
                    TermKind::OutcomeLit(o) => {
                        out.push_str(&format_outcome(*o));
                    }
                }

                if out.len() > MAX_CANONICAL_CHARS {
                    return Err("canonical statement exceeded size limit".to_owned());
                }
            }
        }
    }

    Ok(out)
}

fn is_prim_or_const_true(arena: &HolArena, t: TermId) -> bool {
    if matches!(arena.terms.get(t), Ok(TermKind::Const(C_TRUE, args)) if args.is_empty()) {
        return true;
    }
    let b = arena.ty_bool();
    let Ok((ty, l, r)) = arena.dest_eq(t) else {
        return false;
    };
    if l != r || arena.dest_fun(ty) != Ok((b, b)) {
        return false;
    }
    matches!(
        arena.terms.get(l),
        Ok(&TermKind::Abs(at, bd)) if at == b && matches!(arena.terms.get(bd), Ok(TermKind::BVar(0, bt)) if *bt == b)
    )
}

fn extract_binders_and_type_signature(
    arena: &HolArena,
    term: TermId,
    type_cache: &mut HashMap<TypeId, String>,
) -> Result<(usize, String), String> {
    let mut binder_types: Vec<TypeId> = Vec::new();
    let mut cur = term;
    let mut saw_bool_quant = false;
    let mut steps = 0usize;

    loop {
        steps += 1;
        if steps > MAX_AST_DEPTH as usize {
            return Err("binder depth limit exceeded".to_owned());
        }
        if let Some((_, q_ty, body)) = match_quantifier(arena, cur) {
            binder_types.push(q_ty);
            saw_bool_quant = true;
            cur = body;
            continue;
        }
        if let Ok(&TermKind::Abs(ty, body)) = arena.terms.get(cur) {
            binder_types.push(ty);
            cur = body;
            continue;
        }
        if let Ok((eq_ty, lhs, rhs)) = arena.dest_eq(cur) {
            if let Ok((dom, cod)) = arena.dest_fun(eq_ty) {
                if cod == arena.ty_bool() {
                    if let (Ok(&TermKind::Abs(lt, lb)), Ok(&TermKind::Abs(rt, tr))) =
                        (arena.terms.get(lhs), arena.terms.get(rhs))
                    {
                        if lt == dom && rt == dom && is_prim_or_const_true(arena, tr) {
                            binder_types.push(dom);
                            saw_bool_quant = true;
                            cur = lb;
                            continue;
                        }
                    }
                }
            }
        }
        break;
    }

    let mut saw_common_lambda_eq = false;
    if binder_types.is_empty() {
        if let Ok((_, mut lhs, mut rhs)) = arena.dest_eq(cur) {
            let mut lam_steps = 0usize;
            while let (Ok(&TermKind::Abs(lt, lb)), Ok(&TermKind::Abs(rt, rb))) =
                (arena.terms.get(lhs), arena.terms.get(rhs))
            {
                if lt != rt {
                    break;
                }
                lam_steps += 1;
                if lam_steps > MAX_AST_DEPTH as usize {
                    return Err("lambda equality binder depth limit exceeded".to_owned());
                }
                binder_types.push(lt);
                lhs = lb;
                rhs = rb;
                saw_common_lambda_eq = true;
            }
        }
    }

    let binder_arity = binder_types.len();
    let term_ty = arena
        .type_of(term)
        .map_err(|e| format!("failed inferring theorem type: {e:?}"))?;

    if binder_types.is_empty() {
        let sig = format_canonical_type_cached(arena, term_ty, type_cache)?;
        return Ok((0, sig));
    }

    let codomain_ty = if saw_bool_quant || saw_common_lambda_eq {
        arena.ty_bool()
    } else {
        let mut cod = term_ty;
        for _ in 0..binder_arity {
            cod = arena
                .dest_fun(cod)
                .map(|(_, c)| c)
                .unwrap_or_else(|_| arena.ty_bool());
        }
        cod
    };

    let mut sig = String::with_capacity(64);
    for &bty in &binder_types {
        let formatted = format_canonical_type_cached(arena, bty, type_cache)?;
        let is_fun = matches!(
            arena.types.get(bty),
            Ok(TypeKind::App(TY_FUN, args)) if args.len() == 2
        );
        if is_fun {
            sig.push('(');
            sig.push_str(&formatted);
            sig.push(')');
        } else {
            sig.push_str(&formatted);
        }
        sig.push_str(" -> ");
    }
    sig.push_str(&format_canonical_type_cached(arena, codomain_ty, type_cache)?);

    Ok((binder_arity, sig))
}

/// Iteratively computes `(term_nodes, head_symbols)` over the hash-consed term DAG
/// with explicit depth and visit bounds.
fn analyze_term_dag(arena: &HolArena, root: TermId) -> Result<(usize, Vec<String>), String> {
    let mut stack: Vec<(TermId, usize)> = vec![(root, 0)];
    let mut visited: HashSet<TermId> = HashSet::new();
    let mut const_ids: BTreeSet<u32> = BTreeSet::new();

    while let Some((tid, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH as usize {
            return Err("term DAG depth limit exceeded".to_owned());
        }
        if !visited.insert(tid) {
            continue;
        }
        if visited.len() > MAX_TERM_VISITS {
            return Err("term DAG visit limit exceeded".to_owned());
        }
        match arena
            .terms
            .get(tid)
            .map_err(|e| format!("invalid TermId {}: {e:?}", tid.0))?
        {
            TermKind::Const(id, _) => {
                const_ids.insert(*id);
            }
            TermKind::App(f, a) => {
                stack.push((*a, depth + 1));
                stack.push((*f, depth + 1));
            }
            TermKind::Abs(_, body) => {
                stack.push((*body, depth + 1));
            }
            TermKind::BVar(_, _)
            | TermKind::FVar(_, _)
            | TermKind::HashLit(_)
            | TermKind::BytesLit(_)
            | TermKind::U32Lit(_)
            | TermKind::U64Lit(_)
            | TermKind::OutcomeLit(_) => {}
        }
    }

    let mut symbols: BTreeSet<String> = BTreeSet::new();
    for id in const_ids {
        symbols.insert(const_display_name(id));
    }

    Ok((visited.len(), symbols.into_iter().collect()))
}

/// Counts unique AST nodes in a term DAG iteratively with explicit depth and visit guards.
pub fn count_term_nodes(arena: &HolArena, root: TermId) -> Result<usize, String> {
    Ok(analyze_term_dag(arena, root)?.0)
}

/// Builds the read-only mechanical catalog rows directly from `&Core`.
///
/// Emits one deterministic row per admitted `thm_hash`, sorted by `entry_id` ascending.
/// When a `thm_hash` appears in multiple ledger entries (under different relationships),
/// the canonical first `entry_id` entry (matching `Core::by_thm`) is indexed.
pub fn build_mechanical_catalog(
    core: &Core,
    admitted_commit: &str,
) -> Result<Vec<MechanicalCatalogRow>, String> {
    let prob_hashes = collect_probabilistic_thm_hashes_from_core(core);
    let kernel = core.kernel();
    let arena = kernel.arena();

    let mut ordered_entries: Vec<&AdmitEntry> = core.entries().iter().collect();
    ordered_entries.sort_by_key(|e| e.entry_id);

    let mut seen_thms: HashSet<Hash> = HashSet::with_capacity(ordered_entries.len());
    let mut type_cache: HashMap<TypeId, String> = HashMap::new();
    let mut rows = Vec::with_capacity(ordered_entries.len());

    for entry in ordered_entries {
        if !seen_thms.insert(entry.thm_hash) {
            continue;
        }
        let thm = kernel.get_thm(&entry.thm_hash).ok_or_else(|| {
            format!(
                "kernel missing admitted theorem {} for entry_id {}",
                to_hex(&entry.thm_hash),
                entry.entry_id
            )
        })?;

        let canonical_statement =
            format_canonical_term_with_cache(arena, thm.concl, &mut type_cache)?;
        let statement_digest = compute_statement_digest(&canonical_statement);
        let (binder_arity, type_signature) =
            extract_binders_and_type_signature(arena, thm.concl, &mut type_cache)?;
        let (term_nodes, head_symbols) = analyze_term_dag(arena, thm.concl)?;
        let proof_scope = if prob_hashes.contains(&entry.thm_hash) {
            CatalogProofScope::Probabilistic
        } else {
            CatalogProofScope::Deductive
        };
        let reuse_count = core.dependents_of(&entry.thm_hash).len();

        let mut used_thms = entry.used_thms.clone();
        used_thms.sort_unstable();
        used_thms.dedup();
        let mut used_modules = entry.used_modules.clone();
        used_modules.sort_unstable();
        used_modules.dedup();

        rows.push(MechanicalCatalogRow {
            schema_version: CATALOG_SCHEMA_VERSION,
            digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
            entry_id: entry.entry_id,
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            checker_id: entry.checker_id,
            relationship: entry.relationship.clone(),
            used_axioms: entry.used_axioms,
            proof_scope,
            used_thms,
            used_modules,
            canonical_statement,
            statement_digest,
            type_signature,
            head_symbols,
            binder_arity,
            term_nodes,
            reuse_count,
            admitted_commit: admitted_commit.to_owned(),
        });
    }

    Ok(rows)
}

fn write_relationship_json(out: &mut String, rel: &Relationship) {
    let _ = match rel {
        Relationship::Theorem => write!(out, r#"{{"kind":"theorem"}}"#),
        Relationship::Implements {
            spec_hash,
            module_hash,
        } => write!(
            out,
            r#"{{"kind":"implements","spec_hash":"{}","module_hash":"{}"}}"#,
            to_hex(spec_hash),
            to_hex(module_hash)
        ),
        Relationship::Refines {
            old_module_hash,
            new_module_hash,
            spec_hash,
        } => write!(
            out,
            r#"{{"kind":"refines","old_module_hash":"{}","new_module_hash":"{}","spec_hash":"{}"}}"#,
            to_hex(old_module_hash),
            to_hex(new_module_hash),
            to_hex(spec_hash)
        ),
        Relationship::Equivalent { lhs_hash, rhs_hash } => write!(
            out,
            r#"{{"kind":"equivalent","lhs_hash":"{}","rhs_hash":"{}"}}"#,
            to_hex(lhs_hash),
            to_hex(rhs_hash)
        ),
        Relationship::SoundChecker {
            checker_hash,
            spec_hash,
        } => write!(
            out,
            r#"{{"kind":"sound_checker","checker_hash":"{}","spec_hash":"{}"}}"#,
            to_hex(checker_hash),
            to_hex(spec_hash)
        ),
        Relationship::ResourceBound {
            module_hash,
            max_fuel,
        } => write!(
            out,
            r#"{{"kind":"resource_bound","module_hash":"{}","max_fuel":{max_fuel}}}"#,
            to_hex(module_hash)
        ),
        Relationship::RegisterChecker {
            checker_id,
            checker_hash,
            soundness_thm_hash,
            switch_thm_hash,
            parent_checker_id,
        } => write!(
            out,
            r#"{{"kind":"register_checker","checker_id":{checker_id},"checker_hash":"{}","soundness_thm_hash":"{}","switch_thm_hash":"{}","parent_checker_id":{parent_checker_id}}}"#,
            to_hex(checker_hash),
            to_hex(soundness_thm_hash),
            to_hex(switch_thm_hash)
        ),
    };
}

fn push_hash_array(out: &mut String, hashes: &[Hash]) {
    out.push('[');
    for (i, h) in hashes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('"');
        out.push_str(&to_hex(h));
        out.push('"');
    }
    out.push(']');
}

fn push_string_array(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, s);
    }
    out.push(']');
}

impl MechanicalCatalogRow {
    pub fn to_json_line(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(out, r#"{{"schema_version":{},"digest_alg":"#, self.schema_version);
        push_json_str(&mut out, &self.digest_alg);
        let _ = write!(
            out,
            r#","entry_id":{},"thm_hash":"{}","proof_hash":"{}","checker_id":{},"relationship":"#,
            self.entry_id,
            to_hex(&self.thm_hash),
            to_hex(&self.proof_hash),
            self.checker_id,
        );
        write_relationship_json(&mut out, &self.relationship);
        let _ = write!(
            out,
            r#","used_axioms":{},"proof_scope":"{}","used_thms":"#,
            self.used_axioms,
            self.proof_scope.as_str(),
        );
        push_hash_array(&mut out, &self.used_thms);
        out.push_str(r#","used_modules":"#);
        push_hash_array(&mut out, &self.used_modules);
        out.push_str(r#","canonical_statement":"#);
        push_json_str(&mut out, &self.canonical_statement);
        let _ = write!(
            out,
            r#","statement_digest":"{}","type_signature":"#,
            to_hex(&self.statement_digest)
        );
        push_json_str(&mut out, &self.type_signature);
        out.push_str(r#","head_symbols":"#);
        push_string_array(&mut out, &self.head_symbols);
        let _ = write!(
            out,
            r#","binder_arity":{},"term_nodes":{},"reuse_count":{},"admitted_commit":"#,
            self.binder_arity, self.term_nodes, self.reuse_count,
        );
        push_json_str(&mut out, &self.admitted_commit);
        out.push('}');
        out
    }

    pub fn from_json_line(line: &str) -> Result<Self, String> {
        let mut c = JsonCursor::new(line);
        let mut schema_version = 0u32;
        let mut digest_alg = String::new();
        let mut entry_id = 0u64;
        let mut thm_hash = [0u8; 32];
        let mut proof_hash = [0u8; 32];
        let mut checker_id = 0u32;
        let mut relationship = Relationship::Theorem;
        let mut used_axioms = 0u32;
        let mut proof_scope = CatalogProofScope::Deductive;
        let mut used_thms = Vec::new();
        let mut used_modules = Vec::new();
        let mut canonical_statement = String::new();
        let mut statement_digest = [0u8; 32];
        let mut type_signature = String::new();
        let mut head_symbols = Vec::new();
        let mut binder_arity = 0usize;
        let mut term_nodes = 0usize;
        let mut reuse_count = 0usize;
        let mut admitted_commit = String::new();

        let mask = c.obj(|k, c| match k {
            "schema_version" => {
                schema_version = u32::try_from(c.u64()?)
                    .map_err(|_| "schema_version overflow".to_owned())?;
                Ok(0)
            }
            "digest_alg" => {
                digest_alg = c.str()?;
                Ok(1)
            }
            "entry_id" => {
                entry_id = c.u64()?;
                Ok(2)
            }
            "thm_hash" => {
                thm_hash = c.hash()?;
                Ok(3)
            }
            "proof_hash" => {
                proof_hash = c.hash()?;
                Ok(4)
            }
            "checker_id" => {
                checker_id =
                    u32::try_from(c.u64()?).map_err(|_| "checker_id overflow".to_owned())?;
                Ok(5)
            }
            "relationship" => {
                relationship = parse_relationship_json(c)?;
                Ok(6)
            }
            "used_axioms" => {
                used_axioms =
                    u32::try_from(c.u64()?).map_err(|_| "used_axioms overflow".to_owned())?;
                Ok(7)
            }
            "proof_scope" => {
                proof_scope = CatalogProofScope::parse(&c.str()?)?;
                Ok(8)
            }
            "used_thms" => {
                used_thms = c.hash_array()?;
                Ok(9)
            }
            "used_modules" => {
                used_modules = c.hash_array()?;
                Ok(10)
            }
            "canonical_statement" => {
                canonical_statement = c.str()?;
                Ok(11)
            }
            "statement_digest" => {
                statement_digest = c.hash()?;
                Ok(12)
            }
            "type_signature" => {
                type_signature = c.str()?;
                Ok(13)
            }
            "head_symbols" => {
                head_symbols = c.string_array()?;
                Ok(14)
            }
            "binder_arity" => {
                binder_arity = usize::try_from(c.u64()?)
                    .map_err(|_| "binder_arity overflow".to_owned())?;
                Ok(15)
            }
            "term_nodes" => {
                term_nodes =
                    usize::try_from(c.u64()?).map_err(|_| "term_nodes overflow".to_owned())?;
                Ok(16)
            }
            "reuse_count" => {
                reuse_count =
                    usize::try_from(c.u64()?).map_err(|_| "reuse_count overflow".to_owned())?;
                Ok(17)
            }
            "admitted_commit" => {
                admitted_commit = c.str()?;
                Ok(18)
            }
            other => Err(format!("unknown mechanical catalog field `{other}`")),
        })?;
        c.finish()?;

        const REQUIRED_MASK: u32 = (1u32 << 19) - 1;
        if mask != REQUIRED_MASK {
            return Err("missing required field in MechanicalCatalogRow".to_owned());
        }
        if schema_version != CATALOG_SCHEMA_VERSION {
            return Err(format!(
                "unsupported catalog schema_version {schema_version} (expected {CATALOG_SCHEMA_VERSION})"
            ));
        }
        let expected_digest = compute_statement_digest(&canonical_statement);
        if statement_digest != expected_digest {
            return Err(format!(
                "statement_digest mismatch: expected {}, got {}",
                to_hex(&expected_digest),
                to_hex(&statement_digest)
            ));
        }

        Ok(Self {
            schema_version,
            digest_alg,
            entry_id,
            thm_hash,
            proof_hash,
            checker_id,
            relationship,
            used_axioms,
            proof_scope,
            used_thms,
            used_modules,
            canonical_statement,
            statement_digest,
            type_signature,
            head_symbols,
            binder_arity,
            term_nodes,
            reuse_count,
            admitted_commit,
        })
    }
}

/// Serializes catalog rows into canonical newline-delimited JSON.
pub fn serialize_mechanical_jsonl(rows: &[MechanicalCatalogRow]) -> String {
    let mut out = String::with_capacity(rows.len() * 512);
    for row in rows {
        out.push_str(&row.to_json_line());
        out.push('\n');
    }
    out
}

/// Parses and validates all mechanical catalog rows from JSONL content.
pub fn parse_mechanical_jsonl(raw: &str) -> Result<Vec<MechanicalCatalogRow>, String> {
    let mut rows = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row = MechanicalCatalogRow::from_json_line(trimmed)
            .map_err(|e| format!("mechanical.jsonl line {}: {e}", idx + 1))?;
        rows.push(row);
    }
    Ok(rows)
}

fn describe_byte_drift(expected: &[u8], actual: &[u8]) -> String {
    let mut line = 1usize;
    let mut col = 1usize;
    let min_len = expected.len().min(actual.len());
    for i in 0..min_len {
        if expected[i] != actual[i] {
            return format!(
                "first diff at byte {i} (line {line}, col {col}): expected len={} sha256={}, actual len={} sha256={}",
                expected.len(),
                to_hex(&sha256(expected)),
                actual.len(),
                to_hex(&sha256(actual))
            );
        }
        if expected[i] == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    format!(
        "length mismatch at byte {min_len} (line {line}, col {col}): expected len={} sha256={}, actual len={} sha256={}",
        expected.len(),
        to_hex(&sha256(expected)),
        actual.len(),
        to_hex(&sha256(actual))
    )
}

/// Regenerates or checks `mechanical.jsonl` strictly from `&Core` (read-only).
///
/// When `check_only` is `true`, returns `Err` on any single-character drift or missing file.
pub fn sync_mechanical_catalog(
    core: &Core,
    out_path: &Path,
    check_only: bool,
    admitted_commit: &str,
) -> Result<CatalogSyncReport, String> {
    let rows = build_mechanical_catalog(core, admitted_commit)?;
    let rendered = serialize_mechanical_jsonl(&rows);
    let rendered_bytes = rendered.as_bytes();
    let file_sha256 = sha256(rendered_bytes);

    let deductive_count = rows
        .iter()
        .filter(|r| r.proof_scope == CatalogProofScope::Deductive)
        .count();
    let probabilistic_count = rows.len() - deductive_count;
    let total_entries_scanned = core.entries().len();

    if check_only {
        let existing = fs::read(out_path).map_err(|e| {
            format!(
                "catalog sync --check failed: cannot read {}: {e}",
                out_path.display()
            )
        })?;
        if existing.as_slice() != rendered_bytes {
            return Err(format!(
                "catalog drift detected in {}: {}",
                out_path.display(),
                describe_byte_drift(rendered_bytes, &existing)
            ));
        }
        return Ok(CatalogSyncReport {
            out_path: out_path.to_path_buf(),
            row_count: rows.len(),
            total_entries_scanned,
            deductive_count,
            probabilistic_count,
            digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
            file_sha256,
            check_only: true,
            changed: false,
            admitted_commit: admitted_commit.to_owned(),
        });
    }

    ensure_outside_cas_ledger(out_path, None)?;

    let existing = fs::read(out_path).ok();
    let changed = existing.as_deref() != Some(rendered_bytes);

    if changed {
        let parent = out_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        fs::create_dir_all(parent)
            .map_err(|e| format!("create_dir_all({}): {e}", parent.display()))?;

        let seq = TMP_CATALOG_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_path = parent.join(format!(
            ".mechanical-catalog-tmp-{}-{seq}.jsonl",
            std::process::id()
        ));
        let write_res = (|| -> std::io::Result<()> {
            let mut f = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp_path)?;
            f.write_all(rendered_bytes)?;
            f.sync_all()?;
            drop(f);
            fs::rename(&tmp_path, out_path)?;
            Ok(())
        })();
        if let Err(e) = write_res {
            let _ = fs::remove_file(&tmp_path);
            return Err(format!(
                "failed writing mechanical catalog to {}: {e}",
                out_path.display()
            ));
        }
    }

    Ok(CatalogSyncReport {
        out_path: out_path.to_path_buf(),
        row_count: rows.len(),
        total_entries_scanned,
        deductive_count,
        probabilistic_count,
        digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
        file_sha256,
        check_only: false,
        changed,
        admitted_commit: admitted_commit.to_owned(),
    })
}

/// Initializes a clean CAS directory with deterministic seeded Wrela theories:
/// prelude + `admit_wrapping_i32_theory_library` + `admit_logic` + `admit_nat_list`,
/// then verifies genesis replay via `Core::replay` and returns the replayed `Core`.
pub fn build_seeded_catalog_cas(cas_dir: &Path) -> Result<Core, String> {
    if cas_dir.as_os_str().is_empty() || cas_dir == Path::new("/") {
        return Err("refusing to initialize root or empty CAS directory".to_owned());
    }
    if cas_dir.exists() {
        fs::remove_dir_all(cas_dir)
            .map_err(|e| format!("remove_dir_all({}): {e}", cas_dir.display()))?;
    }
    fs::create_dir_all(cas_dir)
        .map_err(|e| format!("create_dir_all({}): {e}", cas_dir.display()))?;

    let mut core = Core::open(cas_dir)
        .map_err(|e| format!("Core::open({}): {e}", cas_dir.display()))?;
    admit_prelude(&mut core).map_err(|e| format!("admit_prelude failed: {e}"))?;
    admit_wrapping_i32_theory_library(&mut core)
        .map_err(|e| format!("admit_wrapping_i32_theory_library failed: {e}"))?;
    admit_logic(&mut core).map_err(|e| format!("admit_logic failed: {e}"))?;
    admit_nat_list(&mut core).map_err(|e| format!("admit_nat_list failed: {e}"))?;

    let expected_entries = core.entries().len();
    drop(core);

    let replayed = Core::replay(cas_dir)
        .map_err(|e| format!("Core::replay({}): {e}", cas_dir.display()))?;
    if replayed.entries().len() != expected_entries {
        return Err(format!(
            "seeded CAS replay entry mismatch: expected {expected_entries}, got {}",
            replayed.entries().len()
        ));
    }
    Ok(replayed)
}

// ============================================================================
// Zero-Dependency Strict JSON Parser for Mechanical Catalog Rows
// ============================================================================

fn parse_relationship_json(c: &mut JsonCursor<'_>) -> Result<Relationship, String> {
    let mut kind = String::new();
    let mut fuel = 0u64;
    let mut cid = 0u32;
    let mut pcid = 0u32;
    let mut h = [[0u8; 32]; 9];
    let mask = c.obj(|k, c| match k {
        "kind" => {
            kind = c.str()?;
            Ok(0)
        }
        "spec_hash" => {
            h[0] = c.hash()?;
            Ok(1)
        }
        "module_hash" => {
            h[1] = c.hash()?;
            Ok(2)
        }
        "old_module_hash" => {
            h[2] = c.hash()?;
            Ok(3)
        }
        "new_module_hash" => {
            h[3] = c.hash()?;
            Ok(4)
        }
        "lhs_hash" => {
            h[4] = c.hash()?;
            Ok(5)
        }
        "rhs_hash" => {
            h[5] = c.hash()?;
            Ok(6)
        }
        "checker_hash" => {
            h[6] = c.hash()?;
            Ok(7)
        }
        "max_fuel" => {
            fuel = c.u64()?;
            Ok(8)
        }
        "checker_id" => {
            cid = u32::try_from(c.u64()?).map_err(|_| "checker_id overflow".to_owned())?;
            Ok(9)
        }
        "soundness_thm_hash" => {
            h[7] = c.hash()?;
            Ok(10)
        }
        "switch_thm_hash" => {
            h[8] = c.hash()?;
            Ok(11)
        }
        "parent_checker_id" => {
            pcid =
                u32::try_from(c.u64()?).map_err(|_| "parent_checker_id overflow".to_owned())?;
            Ok(12)
        }
        other => Err(format!("unknown relationship field `{other}`")),
    })?;

    match (kind.as_str(), mask) {
        ("theorem", 0x0001) => Ok(Relationship::Theorem),
        ("implements", 0x0007) => Ok(Relationship::Implements {
            spec_hash: h[0],
            module_hash: h[1],
        }),
        ("refines", 0x001b) => Ok(Relationship::Refines {
            old_module_hash: h[2],
            new_module_hash: h[3],
            spec_hash: h[0],
        }),
        ("equivalent", 0x0061) => Ok(Relationship::Equivalent {
            lhs_hash: h[4],
            rhs_hash: h[5],
        }),
        ("sound_checker", 0x0083) => Ok(Relationship::SoundChecker {
            checker_hash: h[6],
            spec_hash: h[0],
        }),
        ("resource_bound", 0x0105) => Ok(Relationship::ResourceBound {
            module_hash: h[1],
            max_fuel: fuel,
        }),
        ("register_checker", 0x1e81) => Ok(Relationship::RegisterChecker {
            checker_id: cid,
            checker_hash: h[6],
            soundness_thm_hash: h[7],
            switch_thm_hash: h[8],
            parent_checker_id: pcid,
        }),
        _ => Err(format!("invalid relationship kind or fields: `{kind}`")),
    }
}

struct JsonCursor<'a> {
    raw: &'a str,
    s: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            raw: s,
            s: s.as_bytes(),
            pos: 0,
        }
    }

    fn ws(&mut self) {
        while self.pos < self.s.len() && matches!(self.s[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }

    fn eat(&mut self, b: u8) -> bool {
        self.ws();
        if self.s.get(self.pos) == Some(&b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_byte(&mut self, b: u8) -> Result<(), String> {
        if self.eat(b) {
            Ok(())
        } else {
            Err(format!("expected '{}'", b as char))
        }
    }

    fn finish(&mut self) -> Result<(), String> {
        self.ws();
        if self.pos == self.s.len() {
            Ok(())
        } else {
            Err("trailing characters after JSON object".to_owned())
        }
    }

    fn obj(
        &mut self,
        mut f: impl FnMut(&str, &mut Self) -> Result<u8, String>,
    ) -> Result<u32, String> {
        self.expect_byte(b'{')?;
        let mut mask = 0u32;
        if self.eat(b'}') {
            return Ok(mask);
        }
        loop {
            let key = self.str()?;
            self.expect_byte(b':')?;
            let bit = f(&key, self)?;
            if mask & (1u32 << bit) != 0 {
                return Err(format!("duplicate field `{key}`"));
            }
            mask |= 1u32 << bit;
            if !self.eat(b',') {
                self.expect_byte(b'}')?;
                return Ok(mask);
            }
        }
    }

    fn u64(&mut self) -> Result<u64, String> {
        self.ws();
        let start = self.pos;
        while self.pos < self.s.len() && self.s[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let slice = &self.s[start..self.pos];
        if slice.is_empty() || (slice.len() > 1 && slice[0] == b'0') {
            return Err("invalid u64".to_owned());
        }
        std::str::from_utf8(slice)
            .map_err(|_| "invalid utf8 in u64".to_owned())?
            .parse()
            .map_err(|_| "u64 overflow".to_owned())
    }

    fn hash(&mut self) -> Result<Hash, String> {
        let s = self.str()?;
        from_hex(&s).ok_or_else(|| format!("invalid hex hash `{s}`"))
    }

    fn str(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(&b) = self.s.get(self.pos) {
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .s
                        .get(self.pos)
                        .ok_or_else(|| "unterminated escape".to_owned())?;
                    self.pos += 1;
                    out.push(match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{08}',
                        b'f' => '\u{0c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hex = self
                                .s
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "truncated \\u escape".to_owned())?;
                            if !hex.iter().all(u8::is_ascii_hexdigit) {
                                return Err("invalid \\u hex digits".to_owned());
                            }
                            self.pos += 4;
                            let code = u32::from_str_radix(
                                std::str::from_utf8(hex)
                                    .map_err(|_| "invalid \\u utf8".to_owned())?,
                                16,
                            )
                            .map_err(|_| "invalid \\u codepoint".to_owned())?;
                            char::from_u32(code)
                                .ok_or_else(|| "invalid unicode scalar in \\u escape".to_owned())?
                        }
                        _ => return Err("unknown JSON escape".to_owned()),
                    });
                }
                c if c < 0x20 => return Err("unescaped control character in JSON string".to_owned()),
                c if c < 0x80 => out.push(c as char),
                _ => {
                    let ch = self
                        .raw
                        .get(self.pos - 1..)
                        .and_then(|tail| tail.chars().next())
                        .ok_or_else(|| "invalid utf8 in JSON string".to_owned())?;
                    self.pos += ch.len_utf8() - 1;
                    out.push(ch);
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn hash_array(&mut self) -> Result<Vec<Hash>, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(out);
        }
        loop {
            out.push(self.hash()?);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(out);
            }
        }
    }

    fn string_array(&mut self) -> Result<Vec<String>, String> {
        self.expect_byte(b'[')?;
        let mut out = Vec::new();
        if self.eat(b']') {
            return Ok(out);
        }
        loop {
            out.push(self.str()?);
            if !self.eat(b',') {
                self.expect_byte(b']')?;
                return Ok(out);
            }
        }
    }
}
