use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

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
use holw_core::holb::{HOLB_MAGIC, HOLB_VERSION};
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_sdk::detwasm::{Val, VmOutcome};
use holw_sdk::{C_AND, C_IMP, C_TRUE};

use crate::checker_registry::resolve_checker_hash_by_id;

pub const PROFILE_ARCHIVE_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_PROFILE_LIMIT: usize = 10;

const C_FORALL: u32 = 0x3000_0001;
const C_FALSE: u32 = 0x3000_0002;
const C_NOT: u32 = 0x3000_0003;
const C_OR: u32 = 0x3000_0004;
const C_EXISTS: u32 = 0x3000_0005;
const C_COND: u32 = 0x3000_0006;
const C_POLY34_AGREES: u32 = 0x300B_0060;
const MAX_TERM_VISITS: usize = 250_000;
const MAX_FORMAT_CHARS: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayHogEntry {
    pub entry_id: u64,
    pub thm_hash: Hash,
    pub proof_hash: Hash,
    pub checker_id: u32,
    pub checker_hash: Option<Hash>,
    pub proof_ops: u64,
    pub artifact_bytes: u64,
    pub term_nodes: usize,
    pub used_axioms: u32,
    pub relationship: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FanInLemmaEntry {
    pub entry_id: u64,
    pub thm_hash: Hash,
    pub reuse_count: usize,
    pub proof_ops: u64,
    pub canonical_statement: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerDispatchStat {
    pub checker_id: u32,
    pub checker_hash: Option<Hash>,
    pub admitted_count: usize,
    pub total_proof_ops: u64,
    pub total_artifact_bytes: u64,
    pub conditional_bridge: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ScoreFamilyStat {
    pub family: String,
    pub records: usize,
    pub solved: u64,
    pub total: u64,
    pub rejected: u64,
    pub rejection_rate: f64,
    pub fallback_count: usize,
    pub fallback_rate: f64,
    pub total_check_fuel: u64,
    pub total_search_fuel: u64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ArchiveFamilyStats {
    pub checkers: Vec<CheckerDispatchStat>,
    pub score_families: Vec<ScoreFamilyStat>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ArchiveProfileReport {
    pub schema_version: u32,
    pub cas_dir: PathBuf,
    pub total_entries: usize,
    pub total_proof_ops: u64,
    pub total_artifact_bytes: u64,
    pub conditional_bridges: usize,
    pub top_replay_hogs: Vec<ReplayHogEntry>,
    pub top_fan_in_lemmas: Vec<FanInLemmaEntry>,
    pub family_stats: ArchiveFamilyStats,
}

pub fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn format_f64_json(v: f64) -> String {
    if !v.is_finite() {
        return "0.0".to_owned();
    }
    let rounded = (v * 1_000_000.0).round() / 1_000_000.0;
    let normalized = if rounded == 0.0 { 0.0 } else { rounded };
    format!("{normalized:.6}")
}

pub fn hol_type_name(id: u32) -> String {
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
        other => format!("t_{other:08x}"),
    }
}

pub fn hol_const_name(id: u32) -> String {
    match id {
        CONST_EQ => "eq".to_owned(),
        CONST_EVAL_WASM => "eval_wasm".to_owned(),
        CONST_CHOICE => "choice".to_owned(),
        CONST_WASM_DECODE_OK => "wasm_decode_ok".to_owned(),
        CONST_WASM_STEP => "wasm_step".to_owned(),
        CONST_WASM_IS_OK => "wasm_is_ok".to_owned(),
        CONST_ENCODE_I32_LE => "encode_i32_le".to_owned(),
        CONST_OUTCOME_OK_I32 => "outcome_ok_i32".to_owned(),
        CONST_PACK_WCHK_INPUT => "pack_wchk_input".to_owned(),
        CONST_WASM_BYTES => "wasm_bytes".to_owned(),
        CONST_BYTES_LEN => "bytes_len".to_owned(),
        CONST_BYTES_GET8 => "bytes_get8".to_owned(),
        CONST_BYTES_GET32 => "bytes_get32".to_owned(),
        CONST_VM_INIT => "vm_init".to_owned(),
        CONST_VM_RUN => "vm_run".to_owned(),
        CONST_VM_RESULT => "vm_result".to_owned(),
        CONST_VM_DONE => "vm_done".to_owned(),
        CONST_VM_RET_OK => "vm_ret_ok".to_owned(),
        CONST_VM_RET_VAL => "vm_ret_val".to_owned(),
        CONST_VM_FUNC => "vm_func".to_owned(),
        CONST_VM_PC => "vm_pc".to_owned(),
        CONST_VM_LOCAL => "vm_local".to_owned(),
        CONST_VM_GLOBAL => "vm_global".to_owned(),
        CONST_VM_MEM8 => "vm_mem8".to_owned(),
        CONST_VM_MEM32 => "vm_mem32".to_owned(),
        CONST_VM_MEM_LEN => "vm_mem_len".to_owned(),
        CONST_VM_CALL_DEPTH => "vm_call_depth".to_owned(),
        CONST_VM_FUEL => "vm_fuel".to_owned(),
        CONST_VM_FUEL_LT => "vm_fuel_lt".to_owned(),
        CONST_U64_LE => "u64_le".to_owned(),
        CONST_U64_SUB => "u64_sub".to_owned(),
        CONST_U64_ADD => "u64_add".to_owned(),
        C_TRUE => "true".to_owned(),
        C_AND => "and".to_owned(),
        C_IMP => "imp".to_owned(),
        C_FORALL => "forall".to_owned(),
        C_FALSE => "false".to_owned(),
        C_NOT => "not".to_owned(),
        C_OR => "or".to_owned(),
        C_EXISTS => "exists".to_owned(),
        C_COND => "cond".to_owned(),
        C_POLY34_AGREES => "poly34_agrees".to_owned(),
        other => format!("c_{other:08x}"),
    }
}

pub fn format_hol_type_compact(arena: &HolArena, root: TypeId) -> String {
    enum Frame {
        Type(TypeId, bool),
        Text(&'static str),
        Owned(String),
    }

    let mut out = String::new();
    let mut stack = vec![Frame::Type(root, false)];
    let mut visits = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.push_str(s),
            Frame::Owned(s) => out.push_str(&s),
            Frame::Type(tid, need_fun_parens) => {
                visits += 1;
                if visits > MAX_TERM_VISITS || out.len() > MAX_FORMAT_CHARS {
                    out.push_str("...");
                    break;
                }
                match arena.types.get(tid) {
                    Ok(TypeKind::Var(v)) => {
                        let _ = write!(out, "a{v}");
                    }
                    Ok(TypeKind::App(TY_FUN, args)) if args.len() == 2 => {
                        if need_fun_parens {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Type(args[1], false));
                        stack.push(Frame::Text(" -> "));
                        stack.push(Frame::Type(args[0], true));
                        if need_fun_parens {
                            stack.push(Frame::Text("("));
                        }
                    }
                    Ok(TypeKind::App(ctor, args)) => {
                        let name = hol_type_name(*ctor);
                        if args.is_empty() {
                            out.push_str(&name);
                        } else {
                            stack.push(Frame::Text("]"));
                            for (i, &arg) in args.iter().enumerate().rev() {
                                stack.push(Frame::Type(arg, false));
                                if i > 0 {
                                    stack.push(Frame::Text(", "));
                                }
                            }
                            stack.push(Frame::Owned(format!("{name}[")));
                        }
                    }
                    Err(_) => {
                        let _ = write!(out, "?ty{}", tid.0);
                    }
                }
            }
        }
    }
    out
}

pub fn format_hol_term_compact(arena: &HolArena, root: TermId) -> String {
    enum Frame {
        Emit {
            tid: TermId,
            bdepth: usize,
            prec: u8,
        },
        Text(&'static str),
        Owned(String),
    }

    let mut out = String::new();
    let mut stack = vec![Frame::Emit {
        tid: root,
        bdepth: 0,
        prec: 0,
    }];
    let mut visits = 0usize;

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Text(s) => out.push_str(s),
            Frame::Owned(s) => out.push_str(&s),
            Frame::Emit { tid, bdepth, prec } => {
                visits += 1;
                if visits > MAX_TERM_VISITS || out.len() > MAX_FORMAT_CHARS {
                    out.push_str("...");
                    break;
                }
                if let Ok((_, l, r)) = arena.dest_eq(tid) {
                    if prec > 3 {
                        stack.push(Frame::Text(")"));
                    }
                    stack.push(Frame::Emit {
                        tid: r,
                        bdepth,
                        prec: 4,
                    });
                    stack.push(Frame::Text(" = "));
                    stack.push(Frame::Emit {
                        tid: l,
                        bdepth,
                        prec: 4,
                    });
                    if prec > 3 {
                        stack.push(Frame::Text("("));
                    }
                    continue;
                }
                match arena.terms.get(tid) {
                    Ok(TermKind::BVar(idx, ty)) => {
                        let i = *idx as usize;
                        if i < bdepth {
                            let _ = write!(out, "x{}", bdepth - 1 - i);
                        } else {
                            let ty_s = format_hol_type_compact(arena, *ty);
                            let _ = write!(out, "bvar#{idx}:{ty_s}");
                        }
                    }
                    Ok(TermKind::FVar(id, ty)) => {
                        let ty_s = format_hol_type_compact(arena, *ty);
                        let _ = write!(out, "v{id}:{ty_s}");
                    }
                    Ok(TermKind::Const(id, args)) => {
                        out.push_str(&hol_const_name(*id));
                        if !args.is_empty() {
                            out.push('[');
                            for (idx, &a) in args.iter().enumerate() {
                                if idx > 0 {
                                    out.push_str(", ");
                                }
                                out.push_str(&format_hol_type_compact(arena, a));
                            }
                            out.push(']');
                        }
                    }
                    Ok(TermKind::Abs(ty, body)) => {
                        let ty_s = format_hol_type_compact(arena, *ty);
                        if prec > 0 {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Emit {
                            tid: *body,
                            bdepth: bdepth + 1,
                            prec: 0,
                        });
                        stack.push(Frame::Owned(format!("\\x{bdepth}:{ty_s}. ")));
                        if prec > 0 {
                            stack.push(Frame::Text("("));
                        }
                    }
                    Ok(TermKind::App(f, a)) => {
                        if prec > 5 {
                            stack.push(Frame::Text(")"));
                        }
                        stack.push(Frame::Emit {
                            tid: *a,
                            bdepth,
                            prec: 6,
                        });
                        stack.push(Frame::Text(" "));
                        stack.push(Frame::Emit {
                            tid: *f,
                            bdepth,
                            prec: 5,
                        });
                        if prec > 5 {
                            stack.push(Frame::Text("("));
                        }
                    }
                    Ok(TermKind::HashLit(h)) => {
                        let _ = write!(out, "hash[{}]", &to_hex(h)[..16]);
                    }
                    Ok(TermKind::BytesLit(b)) => {
                        if b.len() <= 16 {
                            out.push_str("bytes[");
                            for byte in b {
                                let _ = write!(out, "{byte:02x}");
                            }
                            out.push(']');
                        } else {
                            let d = sha256(b);
                            let _ = write!(out, "bytes[len={},sha256={}]", b.len(), &to_hex(&d)[..16]);
                        }
                    }
                    Ok(TermKind::U32Lit(v)) => {
                        let _ = write!(out, "{v}u32");
                    }
                    Ok(TermKind::U64Lit(v)) => {
                        let _ = write!(out, "{v}u64");
                    }
                    Ok(k @ TermKind::OutcomeLit(_)) => match holw_sdk::outcome_lit_from_kind(k) {
                        Some(VmOutcome::Ok(None)) => out.push_str("Ok(void)"),
                        Some(VmOutcome::Ok(Some(Val::I32(v)))) => {
                            let _ = write!(out, "Ok(i32:{v})");
                        }
                        Some(VmOutcome::Ok(Some(Val::I64(v)))) => {
                            let _ = write!(out, "Ok(i64:{v})");
                        }
                        Some(VmOutcome::Ok(Some(Val::V128(_)))) => out.push_str("Ok(v128)"),
                        Some(VmOutcome::Trap(t)) => {
                            let _ = write!(out, "Trap({t:?})");
                        }
                        None => {}
                    },
                    Err(_) => {
                        let _ = write!(out, "?tm{}", tid.0);
                    }
                }
            }
        }
    }
    out
}

pub fn count_hol_term_nodes(arena: &HolArena, root: TermId) -> usize {
    let mut seen: HashSet<TermId> = HashSet::new();
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(tid) = stack.pop() {
        if !seen.insert(tid) {
            continue;
        }
        count += 1;
        if count >= MAX_TERM_VISITS {
            break;
        }
        match arena.terms.get(tid) {
            Ok(TermKind::App(f, a)) => {
                stack.push(*f);
                stack.push(*a);
            }
            Ok(TermKind::Abs(_, b)) => {
                stack.push(*b);
            }
            _ => {}
        }
    }
    count
}

pub fn measure_hol_term_depth(arena: &HolArena, root: TermId) -> usize {
    let mut stack = vec![(root, 1usize)];
    let mut max_depth = 0usize;
    let mut best_seen: HashMap<TermId, usize> = HashMap::new();
    let mut visits = 0usize;

    while let Some((tid, depth)) = stack.pop() {
        visits += 1;
        if visits > MAX_TERM_VISITS {
            break;
        }
        if depth > max_depth {
            max_depth = depth;
        }
        if depth >= MAX_AST_DEPTH as usize {
            continue;
        }
        if best_seen.get(&tid).is_some_and(|&prev| prev >= depth) {
            continue;
        }
        best_seen.insert(tid, depth);
        match arena.terms.get(tid) {
            Ok(TermKind::App(f, a)) => {
                stack.push((*f, depth + 1));
                stack.push((*a, depth + 1));
            }
            Ok(TermKind::Abs(_, b)) => {
                stack.push((*b, depth + 1));
            }
            _ => {}
        }
    }
    max_depth
}

struct FastCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> FastCursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    #[inline]
    fn read_u8(&mut self) -> Result<u8, String> {
        let b = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| "unexpected EOF in holb".to_owned())?;
        self.pos += 1;
        Ok(b)
    }

    #[inline]
    fn skip(&mut self, n: usize) -> Result<(), String> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| "offset overflow in holb".to_owned())?;
        if end > self.bytes.len() {
            return Err("unexpected EOF in holb".to_owned());
        }
        self.pos = end;
        Ok(())
    }

    #[inline]
    fn read_u64(&mut self) -> Result<u64, String> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            return Ok(u64::from(b0));
        }
        let mut res = u64::from(b0 & 0x7f);
        let mut shift = 7u32;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if shift == 63 && b > 1 {
                return Err("u64 varint overflow in holb".to_owned());
            }
            res |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err("unexpected EOF in varint".to_owned())
    }

    #[inline]
    fn read_u32(&mut self) -> Result<u32, String> {
        let v = self.read_u64()?;
        u32::try_from(v).map_err(|_| "u32 varint overflow in holb".to_owned())
    }
}

pub fn count_holb_ops_fast(bytes: &[u8]) -> Result<u64, String> {
    if bytes.len() < 5 || &bytes[..4] != HOLB_MAGIC || bytes[4] != HOLB_VERSION {
        return Err("invalid holb header".to_owned());
    }
    let mut r = FastCursor::new(&bytes[5..]);
    let ty_n = r.read_u32()? as usize;
    for _ in 0..ty_n {
        match r.read_u8()? {
            0 => {
                let _ = r.read_u32()?;
            }
            1 => {
                let _ = r.read_u32()?;
                let n = r.read_u32()? as usize;
                for _ in 0..n {
                    let _ = r.read_u32()?;
                }
            }
            tag => return Err(format!("unknown type tag {tag} in holb")),
        }
    }
    let tm_n = r.read_u32()? as usize;
    for _ in 0..tm_n {
        match r.read_u8()? {
            0 | 1 | 3 | 4 => {
                let _ = r.read_u32()?;
                let _ = r.read_u32()?;
            }
            2 => {
                let _ = r.read_u32()?;
                let n = r.read_u32()? as usize;
                for _ in 0..n {
                    let _ = r.read_u32()?;
                }
            }
            5 => r.skip(32)?,
            6 => {
                let n = r.read_u32()? as usize;
                r.skip(n)?;
            }
            7 => {
                let _ = r.read_u32()?;
            }
            8 => {
                let _ = r.read_u64()?;
            }
            9 => match r.read_u8()? {
                0 => {}
                1 => {
                    let _ = r.read_u32()?;
                }
                2 => {
                    let _ = r.read_u64()?;
                }
                3 => r.skip(1)?,
                4 => r.skip(16)?,
                sub => return Err(format!("unknown outcome tag {sub} in holb")),
            },
            tag => return Err(format!("unknown term tag {tag} in holb")),
        }
    }
    let op_n = r.read_u32()?;
    Ok(u64::from(op_n))
}

fn read_entry_proof_stats(
    blobs_dir: Option<&Path>,
    proof_hash: &Hash,
    checker_id: u32,
) -> (u64, u64) {
    let Some(dir) = blobs_dir else {
        return (if checker_id == 0 { 0 } else { 1 }, 0);
    };
    let ext = if checker_id == 0 { "holb" } else { "wchk" };
    let path = dir.join(format!("{}.{ext}", to_hex(proof_hash)));
    let Ok(bytes) = fs::read(&path) else {
        return (if checker_id == 0 { 0 } else { 1 }, 0);
    };
    let size = bytes.len() as u64;
    let ops = if checker_id == 0 {
        count_holb_ops_fast(&bytes).unwrap_or(0)
    } else {
        1
    };
    (ops, size)
}

pub fn profile_archive(cas_dir: &Path, limit: usize) -> Result<ArchiveProfileReport, String> {
    let core = Core::replay(cas_dir)
        .map_err(|e| format!("failed to replay CAS {}: {e}", cas_dir.display()))?;
    profile_archive_core(&core, Some(cas_dir), limit)
}

pub fn profile_archive_core(
    core: &Core,
    cas_dir: Option<&Path>,
    limit: usize,
) -> Result<ArchiveProfileReport, String> {
    let blobs_dir = cas_dir.map(|d| d.join("blobs"));
    let entries = core.entries();
    let conditional_bridges = core.conditional_checker_bridges().len();

    let mut total_proof_ops = 0u64;
    let mut total_artifact_bytes = 0u64;
    let mut entry_ops: Vec<(u64, u64)> = Vec::with_capacity(entries.len());
    let mut checker_counts: BTreeMap<u32, (usize, u64, u64)> = BTreeMap::new();
    for reg in core.checker_registry() {
        checker_counts.entry(reg.checker_id).or_insert((0, 0, 0));
    }

    for entry in entries {
        let (ops, bytes) =
            read_entry_proof_stats(blobs_dir.as_deref(), &entry.proof_hash, entry.checker_id);
        total_proof_ops = total_proof_ops.saturating_add(ops);
        total_artifact_bytes = total_artifact_bytes.saturating_add(bytes);
        entry_ops.push((ops, bytes));
        let slot = checker_counts.entry(entry.checker_id).or_insert((0, 0, 0));
        slot.0 += 1;
        slot.1 = slot.1.saturating_add(ops);
        slot.2 = slot.2.saturating_add(bytes);
    }

    let mut hog_indices: Vec<usize> = (0..entries.len()).collect();
    hog_indices.sort_by(|&a, &b| {
        entry_ops[b]
            .0
            .cmp(&entry_ops[a].0)
            .then_with(|| entry_ops[b].1.cmp(&entry_ops[a].1))
            .then_with(|| entries[a].entry_id.cmp(&entries[b].entry_id))
    });
    hog_indices.truncate(limit);

    let arena = core.kernel().arena();
    let mut top_replay_hogs = Vec::with_capacity(hog_indices.len());
    for idx in hog_indices {
        let entry = &entries[idx];
        let (ops, bytes) = entry_ops[idx];
        let term_nodes = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .map_or(0, |t| count_hol_term_nodes(arena, t.concl));
        top_replay_hogs.push(ReplayHogEntry {
            entry_id: entry.entry_id,
            thm_hash: entry.thm_hash,
            proof_hash: entry.proof_hash,
            checker_id: entry.checker_id,
            checker_hash: resolve_checker_hash_by_id(core, entry.checker_id),
            proof_ops: ops,
            artifact_bytes: bytes,
            term_nodes,
            used_axioms: entry.used_axioms,
            relationship: entry.relationship.format_cli(),
        });
    }

    let mut seen_thms: HashSet<Hash> = HashSet::with_capacity(entries.len());
    let mut fan_in_candidates: Vec<(usize, usize)> = Vec::new();
    for (idx, entry) in entries.iter().enumerate() {
        if !seen_thms.insert(entry.thm_hash) {
            continue;
        }
        let reuse = core.dependents_of(&entry.thm_hash).len();
        fan_in_candidates.push((idx, reuse));
    }
    fan_in_candidates.sort_by(|a, b| {
        b.1.cmp(&a.1)
            .then_with(|| entries[a.0].entry_id.cmp(&entries[b.0].entry_id))
    });
    fan_in_candidates.truncate(limit);

    let mut top_fan_in_lemmas = Vec::with_capacity(fan_in_candidates.len());
    for (idx, reuse_count) in fan_in_candidates {
        let entry = &entries[idx];
        let canonical_statement = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .map_or_else(String::new, |t| format_hol_term_compact(arena, t.concl));
        top_fan_in_lemmas.push(FanInLemmaEntry {
            entry_id: entry.entry_id,
            thm_hash: entry.thm_hash,
            reuse_count,
            proof_ops: entry_ops[idx].0,
            canonical_statement,
        });
    }

    let mut checkers = Vec::with_capacity(checker_counts.len());
    for (checker_id, (admitted_count, c_ops, c_bytes)) in checker_counts {
        let reg = core.get_checker(checker_id);
        checkers.push(CheckerDispatchStat {
            checker_id,
            checker_hash: resolve_checker_hash_by_id(core, checker_id),
            admitted_count,
            total_proof_ops: c_ops,
            total_artifact_bytes: c_bytes,
            conditional_bridge: reg.is_some_and(|r| r.conditional_bridge),
        });
    }

    let scores = core
        .scores()
        .map_err(|e| format!("failed to read CAS scores: {e}"))?;
    let mut fam_acc: BTreeMap<String, (usize, u64, u64, usize, u64, u64)> = BTreeMap::new();
    for rec in &scores {
        let slot = fam_acc
            .entry(rec.split.clone())
            .or_insert((0, 0, 0, 0, 0, 0));
        slot.0 += 1;
        slot.1 = slot.1.saturating_add(rec.solved);
        slot.2 = slot.2.saturating_add(rec.total);
        if rec.note.to_ascii_lowercase().contains("fallback") {
            slot.3 += 1;
        }
        slot.4 = slot.4.saturating_add(rec.check_fuel);
        slot.5 = slot.5.saturating_add(rec.search_fuel);
    }

    let mut score_families: Vec<ScoreFamilyStat> = fam_acc
        .into_iter()
        .map(
            |(family, (records, solved, total, fallback_count, total_check_fuel, total_search_fuel))| {
                let rejected = total.saturating_sub(solved);
                let rejection_rate = if total > 0 {
                    rejected as f64 / total as f64
                } else {
                    0.0
                };
                let fallback_rate = if records > 0 {
                    fallback_count as f64 / records as f64
                } else {
                    0.0
                };
                ScoreFamilyStat {
                    family,
                    records,
                    solved,
                    total,
                    rejected,
                    rejection_rate,
                    fallback_count,
                    fallback_rate,
                    total_check_fuel,
                    total_search_fuel,
                }
            },
        )
        .collect();
    score_families.sort_by(|a, b| {
        let wa = a.rejection_rate + a.fallback_rate;
        let wb = b.rejection_rate + b.fallback_rate;
        wb.total_cmp(&wa)
            .then_with(|| b.rejected.cmp(&a.rejected))
            .then_with(|| b.fallback_count.cmp(&a.fallback_count))
            .then_with(|| a.family.cmp(&b.family))
    });

    Ok(ArchiveProfileReport {
        schema_version: PROFILE_ARCHIVE_SCHEMA_VERSION,
        cas_dir: cas_dir.map_or_else(|| PathBuf::from("<in-memory>"), Path::to_path_buf),
        total_entries: entries.len(),
        total_proof_ops,
        total_artifact_bytes,
        conditional_bridges,
        top_replay_hogs,
        top_fan_in_lemmas,
        family_stats: ArchiveFamilyStats {
            checkers,
            score_families,
        },
    })
}

impl ArchiveProfileReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(2048);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"cas_dir":"#,
            self.schema_version
        );
        push_json_escaped(&mut out, &self.cas_dir.to_string_lossy());
        let _ = write!(
            out,
            r#","total_entries":{},"total_proof_ops":{},"total_artifact_bytes":{},"conditional_bridges":{},"top_replay_hogs":["#,
            self.total_entries,
            self.total_proof_ops,
            self.total_artifact_bytes,
            self.conditional_bridges,
        );
        for (i, hog) in self.top_replay_hogs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                r#"{{"entry_id":{},"thm_hash":"{}","proof_hash":"{}","checker_id":{},"checker_hash":"#,
                hog.entry_id,
                to_hex(&hog.thm_hash),
                to_hex(&hog.proof_hash),
                hog.checker_id,
            );
            match hog.checker_hash {
                Some(h) => {
                    let _ = write!(out, r#""{}""#, to_hex(&h));
                }
                None => out.push_str("null"),
            }
            let _ = write!(
                out,
                r#","proof_ops":{},"artifact_bytes":{},"term_nodes":{},"used_axioms":{},"relationship":"#,
                hog.proof_ops, hog.artifact_bytes, hog.term_nodes, hog.used_axioms,
            );
            push_json_escaped(&mut out, &hog.relationship);
            out.push('}');
        }
        out.push_str(r#"],"top_fan_in_lemmas":["#);
        for (i, lem) in self.top_fan_in_lemmas.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                r#"{{"entry_id":{},"thm_hash":"{}","reuse_count":{},"proof_ops":{},"canonical_statement":"#,
                lem.entry_id,
                to_hex(&lem.thm_hash),
                lem.reuse_count,
                lem.proof_ops,
            );
            push_json_escaped(&mut out, &lem.canonical_statement);
            out.push('}');
        }
        out.push_str(r#"],"family_stats":{"checkers":["#);
        for (i, chk) in self.family_stats.checkers.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, r#"{{"checker_id":{},"checker_hash":"#, chk.checker_id);
            match chk.checker_hash {
                Some(h) => {
                    let _ = write!(out, r#""{}""#, to_hex(&h));
                }
                None => out.push_str("null"),
            }
            let _ = write!(
                out,
                r#","admitted_count":{},"total_proof_ops":{},"total_artifact_bytes":{},"conditional_bridge":{}}}"#,
                chk.admitted_count,
                chk.total_proof_ops,
                chk.total_artifact_bytes,
                if chk.conditional_bridge {
                    "true"
                } else {
                    "false"
                },
            );
        }
        out.push_str(r#"],"score_families":["#);
        for (i, fam) in self.family_stats.score_families.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(r#"{"family":"#);
            push_json_escaped(&mut out, &fam.family);
            let _ = write!(
                out,
                r#","records":{},"solved":{},"total":{},"rejected":{},"rejection_rate":{},"fallback_count":{},"fallback_rate":{},"total_check_fuel":{},"total_search_fuel":{}}}"#,
                fam.records,
                fam.solved,
                fam.total,
                fam.rejected,
                format_f64_json(fam.rejection_rate),
                fam.fallback_count,
                format_f64_json(fam.fallback_rate),
                fam.total_check_fuel,
                fam.total_search_fuel,
            );
        }
        out.push_str("]}}");
        out
    }

    pub fn to_text(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "profile-archive cas={} entries={} proof_ops={} artifact_bytes={} conditional_bridges={}",
            self.cas_dir.display(),
            self.total_entries,
            self.total_proof_ops,
            self.total_artifact_bytes,
            self.conditional_bridges,
        );
        for hog in &self.top_replay_hogs {
            let _ = writeln!(
                out,
                "  hog entry={} ops={} bytes={} nodes={} checker={} thm={}",
                hog.entry_id,
                hog.proof_ops,
                hog.artifact_bytes,
                hog.term_nodes,
                hog.checker_id,
                &to_hex(&hog.thm_hash)[..16],
            );
        }
        for lem in &self.top_fan_in_lemmas {
            let _ = writeln!(
                out,
                "  fan_in entry={} reuse={} ops={} thm={} stmt={}",
                lem.entry_id,
                lem.reuse_count,
                lem.proof_ops,
                &to_hex(&lem.thm_hash)[..16],
                lem.canonical_statement,
            );
        }
        out
    }
}
