#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use holw_core::hol::{
    AxiomSet, FoundationalAxiomKind, HolArena, HolError, Kernel, ProofOp, TermId, TermKind,
    TypeId, CONST_CHOICE, CONST_EQ, CONST_EVAL_WASM, CONST_WASM_DECODE_OK, CONST_WASM_IS_OK,
    CONST_WASM_STEP, TY_BOOL, TY_FUN,
};
use holw_core::holb::{decode_holb, encode_holb, encode_term_canonical, hash_thm_concl};
use holw_core::sha256::{sha256, Hash};
use holw_core::wasm::{Trap, Val, VmOutcome};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};

const WASM_I32: u8 = 0x7f;
const WASM_VOID: u8 = 0x40;
const OP_UNREACHABLE: u8 = 0x00;
const OP_NOP: u8 = 0x01;
const OP_BLOCK: u8 = 0x02;
const OP_LOOP: u8 = 0x03;
const OP_IF: u8 = 0x04;
const OP_ELSE: u8 = 0x05;
const OP_END: u8 = 0x0b;
const OP_BR: u8 = 0x0c;
const OP_BR_IF: u8 = 0x0d;
const OP_RETURN: u8 = 0x0f;
const OP_DROP: u8 = 0x1a;
const OP_SELECT: u8 = 0x1b;
const OP_LOCAL_GET: u8 = 0x20;
const OP_LOCAL_SET: u8 = 0x21;
const OP_LOCAL_TEE: u8 = 0x22;
const OP_I32_CONST: u8 = 0x41;
const OP_I32_DIV_S: u8 = 0x6d;
const OP_I32_DIV_U: u8 = 0x6e;
const OP_I32_REM_S: u8 = 0x6f;
const OP_I32_REM_U: u8 = 0x70;

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }
}

fn to_hex_lower(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn hol_error_tag(err: &HolError) -> &'static str {
    match err {
        HolError::InvalidTypeId(_) => "InvalidTypeId",
        HolError::InvalidTermId(_) => "InvalidTermId",
        HolError::UnknownType(_) => "UnknownType",
        HolError::TypeArityMismatch { .. } => "TypeArityMismatch",
        HolError::UnknownConst(_) => "UnknownConst",
        HolError::ConstTypeArityMismatch { .. } => "ConstTypeArityMismatch",
        HolError::DuplicateConst(_) => "DuplicateConst",
        HolError::DuplicateType(_) => "DuplicateType",
        HolError::DanglingBVar(_) => "DanglingBVar",
        HolError::TypeMismatch => "TypeMismatch",
        HolError::NotFunctionType => "NotFunctionType",
        HolError::NotEquality => "NotEquality",
        HolError::NotAbstraction => "NotAbstraction",
        HolError::NotApplication => "NotApplication",
        HolError::NotBool => "NotBool",
        HolError::TermMismatch => "TermMismatch",
        HolError::VarFreeInHyps => "VarFreeInHyps",
        HolError::NonClosedDef => "NonClosedDef",
        HolError::FreeTypeVarInDef => "FreeTypeVarInDef",
        HolError::UnclosedHypotheses => "UnclosedHypotheses",
        HolError::EmptyProof => "EmptyProof",
        HolError::InvalidThmRef(_) => "InvalidThmRef",
        HolError::DuplicateSubst => "DuplicateSubst",
        HolError::UninternedType => "UninternedType",
        HolError::UnknownAxiom(_) => "UnknownAxiom",
        HolError::UnknownThm(_) => "UnknownThm",
        HolError::UnknownWasmModule(_) => "UnknownWasmModule",
        HolError::WasmParse(_) => "WasmParse",
        HolError::InvalidHolb(_) => "InvalidHolb",
        HolError::UnknownTag(_) => "UnknownTag",
        HolError::UnexpectedEof => "UnexpectedEof",
        HolError::TrailingBytes => "TrailingBytes",
        HolError::PoolIndexOutOfRange => "PoolIndexOutOfRange",
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct HolCase {
    label: String,
    modules: Vec<(Hash, Vec<u8>)>,
    proofs: Vec<Vec<u8>>,
    expect_ok: Vec<bool>,
}

fn metatheory_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace root")
        .join("metatheory")
}

fn path_with_elan() -> String {
    let base = std::env::var("PATH").unwrap_or_default();
    if let Ok(home) = std::env::var("HOME") {
        format!("{home}/.elan/bin:{base}")
    } else {
        base
    }
}

fn is_lean_bin_fresh(meta: &Path, bin: &Path) -> bool {
    let Ok(bin_mtime) = std::fs::metadata(bin).and_then(|m| m.modified()) else {
        return false;
    };
    let mut watch = vec![meta.join("lakefile.toml"), meta.join("Metatheory.lean")];
    if let Ok(entries) = std::fs::read_dir(meta.join("Metatheory")) {
        for entry in entries.flatten() {
            let p = entry.path();
            if p.extension().is_some_and(|e| e == "lean") {
                watch.push(p);
            }
        }
    }
    watch.into_iter().all(|p| {
        std::fs::metadata(&p)
            .and_then(|m| m.modified())
            .is_ok_and(|src_mtime| src_mtime <= bin_mtime)
    })
}

fn ensure_hol_conformance_cli() -> PathBuf {
    let meta = metatheory_dir();
    let bin = meta.join(".lake/build/bin/hol_conformance_cli");
    if is_lean_bin_fresh(&meta, &bin) {
        return bin;
    }
    let out = Command::new("lake")
        .arg("build")
        .arg("hol_conformance_cli")
        .current_dir(&meta)
        .env("PATH", path_with_elan())
        .output()
        .expect("invoke `lake build hol_conformance_cli`");
    assert!(
        out.status.success(),
        "lake build hol_conformance_cli failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        bin.is_file(),
        "expected hol_conformance_cli at {}",
        bin.display()
    );
    bin
}

fn run_rust_case(case: &HolCase) -> String {
    let mut k = Kernel::new();
    for (h, bytes) in &case.modules {
        let got_h = k.register_wasm_module(bytes.clone());
        assert_eq!(&got_h, h, "module hash mismatch in {}", case.label);
    }
    let mut parts = Vec::with_capacity(case.proofs.len());
    for holb in &case.proofs {
        let res = match decode_holb(k.arena_mut(), holb) {
            Err(err) => format!("ERR {}", hol_error_tag(&err)),
            Ok(ops) => match k.verify_ops(&ops) {
                Ok((_, thm)) => {
                    let canon = encode_term_canonical(k.arena(), thm.concl)
                        .expect("canonical encode derived conclusion");
                    format!("OK {} {}", to_hex_lower(&canon), thm.used_axioms.0)
                }
                Err(err) => format!("ERR {}", hol_error_tag(&err)),
            },
        };
        parts.push(res);
    }
    parts.join(" | ")
}

fn run_lean_batch(cli_path: &Path, cases: &[HolCase]) -> Vec<String> {
    let mut payload = String::with_capacity(cases.len() * 192);
    for c in cases {
        if c.modules.is_empty() {
            payload.push('-');
        } else {
            for (i, (h, w)) in c.modules.iter().enumerate() {
                if i > 0 {
                    payload.push(',');
                }
                payload.push_str(&to_hex_lower(h));
                payload.push(':');
                payload.push_str(&to_hex_lower(w));
            }
        }
        for holb in &c.proofs {
            payload.push(' ');
            payload.push_str(&to_hex_lower(holb));
        }
        payload.push('\n');
    }

    let mut child = Command::new(cli_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn Lean hol_conformance_cli");

    {
        let mut stdin = child.stdin.take().expect("open stdin");
        stdin
            .write_all(payload.as_bytes())
            .expect("write batch to hol_conformance_cli");
    }

    let output = child.wait_with_output().expect("wait for hol_conformance_cli");
    assert!(
        output.status.success(),
        "hol_conformance_cli exited with {}:\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    stdout.lines().map(str::to_owned).collect()
}

fn compare_batch(cases: &[HolCase], lean_lines: &[String]) -> Result<(usize, usize), String> {
    if cases.len() != lean_lines.len() {
        return Err(format!(
            "line count mismatch: expected {}, got {}",
            cases.len(),
            lean_lines.len()
        ));
    }
    let mut accepted = 0usize;
    let mut rejected = 0usize;
    for (idx, (case, lean_line)) in cases.iter().zip(lean_lines.iter()).enumerate() {
        let rust_line = run_rust_case(case);
        if &rust_line != lean_line {
            return Err(format!(
                "mismatch at case #{idx} ({}):\n  rust=`{rust_line}`\n  lean=`{lean_line}`",
                case.label
            ));
        }
        let verdicts: Vec<&str> = rust_line.split(" | ").collect();
        if verdicts.len() != case.expect_ok.len() {
            return Err(format!(
                "verdict count mismatch at case #{idx} ({}): expected {}, got {}",
                case.label,
                case.expect_ok.len(),
                verdicts.len()
            ));
        }
        let mut all_ok = true;
        for (pi, (&exp_ok, got)) in case.expect_ok.iter().zip(verdicts.iter()).enumerate() {
            let is_ok = got.starts_with("OK ");
            if is_ok != exp_ok {
                return Err(format!(
                    "expected {} for case #{idx} ({}) proof #{pi}, got `{got}`",
                    if exp_ok { "OK" } else { "ERR" },
                    case.label
                ));
            }
            all_ok &= is_ok;
        }
        if all_ok {
            accepted += 1;
        } else {
            rejected += 1;
        }
    }
    Ok((accepted, rejected))
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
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

fn push_i32_leb(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if done {
            out.push(b);
            break;
        } else {
            out.push(b | 0x80);
        }
    }
}

fn push_i32_const(out: &mut Vec<u8>, v: u32) {
    out.push(OP_I32_CONST);
    push_i32_leb(out, v as i32);
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_narrow_wasm(
    export_name: Option<&str>,
    param_count: u32,
    has_result: bool,
    extra_locals: u32,
    body_ops: &[u8],
) -> Vec<u8> {
    let mut m = b"\0asm\x01\0\0\0".to_vec();
    let mut type_sec = vec![1, 0x60];
    push_u32_leb(&mut type_sec, param_count);
    type_sec.extend(std::iter::repeat_n(WASM_I32, param_count as usize));
    if has_result {
        type_sec.push(1);
        type_sec.push(WASM_I32);
    } else {
        type_sec.push(0);
    }
    push_section(&mut m, 1, &type_sec);
    push_section(&mut m, 3, &[1, 0]);
    if let Some(name) = export_name {
        let mut exp = vec![1];
        push_u32_leb(&mut exp, name.len() as u32);
        exp.extend_from_slice(name.as_bytes());
        exp.push(0x00);
        exp.push(0);
        push_section(&mut m, 7, &exp);
    }
    let mut body = Vec::new();
    if extra_locals == 0 {
        body.push(0);
    } else {
        body.push(1);
        push_u32_leb(&mut body, extra_locals);
        body.push(WASM_I32);
    }
    body.extend_from_slice(body_ops);
    body.push(OP_END);
    let mut code = vec![1];
    push_u32_leb(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_section(&mut m, 10, &code);
    m
}

type CaseSignature = (Vec<(Hash, Vec<u8>)>, Vec<Vec<u8>>);

struct CaseBuilder {
    cases: Vec<HolCase>,
    seen: HashSet<CaseSignature>,
}

impl CaseBuilder {
    fn new() -> Self {
        Self {
            cases: Vec::with_capacity(1200),
            seen: HashSet::with_capacity(1400),
        }
    }

    fn push_single(&mut self, label: String, arena: &HolArena, ops: &[ProofOp], expect_ok: bool) {
        let holb = encode_holb(arena, ops).expect("encode_holb");
        self.push_raw(label, Vec::new(), vec![holb], vec![expect_ok]);
    }

    fn push_with_mods(
        &mut self,
        label: String,
        modules: Vec<(Hash, Vec<u8>)>,
        arena: &HolArena,
        ops: &[ProofOp],
        expect_ok: bool,
    ) {
        let holb = encode_holb(arena, ops).expect("encode_holb");
        self.push_raw(label, modules, vec![holb], vec![expect_ok]);
    }

    fn push_session(
        &mut self,
        label: String,
        modules: Vec<(Hash, Vec<u8>)>,
        proofs: Vec<Vec<u8>>,
        expect_ok: Vec<bool>,
    ) {
        self.push_raw(label, modules, proofs, expect_ok);
    }

    fn push_raw(
        &mut self,
        label: String,
        modules: Vec<(Hash, Vec<u8>)>,
        proofs: Vec<Vec<u8>>,
        expect_ok: Vec<bool>,
    ) {
        let key = (modules.clone(), proofs.clone());
        assert!(self.seen.insert(key), "duplicate conformance case: {label}");
        self.cases.push(HolCase {
            label,
            modules,
            proofs,
            expect_ok,
        });
    }

    fn len(&self) -> usize {
        self.cases.len()
    }
}

fn emit_sym(arena: &mut HolArena, ops: &mut Vec<ProofOp>, eq_idx: u32, lhs: TermId, ty: TypeId) -> u32 {
    let eq_c = arena.mk_const(CONST_EQ, vec![ty]);
    let r_eq = ops.len() as u32;
    ops.push(ProofOp::Refl(eq_c));
    let c1 = ops.len() as u32;
    ops.push(ProofOp::MkComb(r_eq, eq_idx));
    let r_lhs = ops.len() as u32;
    ops.push(ProofOp::Refl(lhs));
    let c2 = ops.len() as u32;
    ops.push(ProofOp::MkComb(c1, r_lhs));
    let res = ops.len() as u32;
    ops.push(ProofOp::EqMp { eq_thm: c2, p_thm: r_lhs });
    res
}

fn sample_types(arena: &mut HolArena) -> Vec<TypeId> {
    let b = arena.ty_bool();
    let u32_t = arena.ty_u32();
    let u64_t = arena.ty_u64();
    let bytes_t = arena.ty_bytes();
    let hash_t = arena.ty_hash();
    let out_t = arena.ty_outcome();
    let ind_t = arena.ty_ind();
    let tv0 = arena.ty_var(0);
    let tv1 = arena.ty_var(1);
    let bb = arena.ty_fun(b, b);
    let u32_b = arena.ty_fun(u32_t, b);
    let ind_ind = arena.ty_fun(ind_t, ind_t);
    let tv0_tv1 = arena.ty_fun(tv0, tv1);
    let nested = arena.ty_fun(ind_ind, bb);
    vec![
        b, u32_t, u64_t, bytes_t, hash_t, out_t, ind_t, tv0, tv1, bb, u32_b, ind_ind, tv0_tv1,
        nested,
    ]
}

fn closed_term_of_type(arena: &mut HolArena, idx: usize, salt: u32) -> (TypeId, TermId) {
    let b = arena.ty_bool();
    let u32_t = arena.ty_u32();
    let u64_t = arena.ty_u64();
    let bytes_t = arena.ty_bytes();
    let hash_t = arena.ty_hash();
    let out_t = arena.ty_outcome();
    let ind_t = arena.ty_ind();
    match idx % 9 {
        0 => {
            let u = arena.intern_term(TermKind::U32Lit(salt));
            let eq = arena.mk_eq_typed(u32_t, u, u);
            (b, eq)
        }
        1 => (u32_t, arena.intern_term(TermKind::U32Lit(salt))),
        2 => (u64_t, arena.intern_term(TermKind::U64Lit(u64::from(salt) * 13 + 7))),
        3 => (bytes_t, arena.intern_bytes(&salt.to_le_bytes())),
        4 => {
            let h = sha256(&salt.to_le_bytes());
            (hash_t, arena.intern_term(TermKind::HashLit(h)))
        }
        5 => {
            let o = match salt % 4 {
                0 => VmOutcome::Ok(None),
                1 => VmOutcome::Ok(Some(Val::I32(salt))),
                2 => VmOutcome::Trap(Trap::OutOfFuel),
                _ => VmOutcome::Trap(Trap::DivByZero),
            };
            let lit = arena.intern_term(TermKind::OutcomeLit(o));
            let u = arena.intern_term(TermKind::U32Lit(salt));
            let eq = arena.mk_eq_typed(u32_t, u, u);
            let _ = eq;
            if salt % 4 == 1 {
                (out_t, lit)
            } else {
                let bv = arena.mk_bvar(0, u32_t);
                let _ = bv;
                let lam = arena.mk_abs(u32_t, lit);
                let applied = arena.mk_app(lam, u);
                (out_t, applied)
            }
        }
        6 => {
            let u = arena.intern_term(TermKind::U32Lit(salt));
            let bv = arena.mk_bvar(0, ind_t);
            let inner = arena.mk_abs(ind_t, bv);
            let outer = arena.mk_abs(u32_t, inner);
            let applied = arena.mk_app(outer, u);
            (arena.ty_fun(ind_t, ind_t), applied)
        }
        7 => {
            let u = arena.intern_term(TermKind::U32Lit(salt));
            let bv = arena.mk_bvar(0, u32_t);
            let eq = arena.mk_eq_typed(u32_t, bv, u);
            (arena.ty_fun(u32_t, b), arena.mk_abs(u32_t, eq))
        }
        _ => {
            let tv0 = arena.ty_var(0);
            let u = arena.intern_term(TermKind::U32Lit(salt));
            let eq_u = arena.mk_eq_typed(u32_t, u, u);
            let bv = arena.mk_bvar(0, tv0);
            let eq_bv = arena.mk_eq_typed(tv0, bv, bv);
            let eq_both = arena.mk_eq_typed(b, eq_bv, eq_u);
            (arena.ty_fun(tv0, b), arena.mk_abs(tv0, eq_both))
        }
    }
}

fn generate_conformance_cases() -> Vec<HolCase> {
    let mut rng = SplitMix64::new(0x484f_4c57_5052_3135);
    let mut cb = CaseBuilder::new();

    // =========================================================================
    // 1. All 10 HOL Light inference rules — valid derivations (300 cases)
    // =========================================================================

    // 1a. Refl across types, terms, literals, lambdas, apps, built-ins (60 cases)
    for i in 0..60usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let term = if i < 20 {
            let ty = tys[i % tys.len()];
            a.mk_fvar(i as u32, ty)
        } else if i < 40 {
            let (_, t) = closed_term_of_type(&mut a, i, rng.next_u32());
            t
        } else if i < 50 {
            let ty = tys[i % tys.len()];
            let fty = a.ty_fun(ty, a.ty_bool());
            let f = a.mk_fvar(1, fty);
            let x = a.mk_fvar(2, ty);
            let app = a.mk_app(f, x);
            let ab = a.abstract_fvar(app, 2, ty, 0);
            a.mk_abs(ty, ab)
        } else {
            let c_idx = i - 50;
            match c_idx {
                0 => a.mk_const(CONST_EQ, vec![a.ty_bool()]),
                1 => a.mk_const(CONST_EQ, vec![a.ty_ind()]),
                2 => a.mk_const(CONST_CHOICE, vec![a.ty_ind()]),
                3 => a.mk_const(CONST_CHOICE, vec![a.ty_u32()]),
                4 => a.mk_const0(CONST_EVAL_WASM),
                5 => a.mk_const0(CONST_WASM_DECODE_OK),
                6 => a.mk_const0(CONST_WASM_STEP),
                7 => a.mk_const0(CONST_WASM_IS_OK),
                8 => a.mk_const(CONST_EQ, vec![tys[11]]),
                _ => a.mk_const(CONST_CHOICE, vec![tys[13]]),
            }
        };
        cb.push_single(format!("rule_refl_{i}"), &a, &[ProofOp::Refl(term)], true);
    }

    // 1b. Trans chains, symmetry, alpha-equivalence (40 cases)
    for i in 0..40usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let ty = tys[i % tys.len()];
        if i < 20 {
            // Prove symmetry of x = y under assumption, then discharge via DeductAntisym
            let x = a.mk_fvar(i as u32, ty);
            let y = a.mk_fvar((i + 100) as u32, ty);
            let eq_xy = a.mk_eq_typed(ty, x, y);
            let eq_yx = a.mk_eq_typed(ty, y, x);
            let mut ops = vec![ProofOp::Assume(eq_xy)];
            let sym_yx = emit_sym(&mut a, &mut ops, 0, x, ty);
            let a_yx = ops.len() as u32;
            ops.push(ProofOp::Assume(eq_yx));
            let sym_xy = emit_sym(&mut a, &mut ops, a_yx, y, ty);
            ops.push(ProofOp::DeductAntisym(sym_yx, sym_xy));
            cb.push_single(format!("rule_trans_sym_{i}"), &a, &ops, true);
        } else {
            // Multi-step Trans via Beta reductions: (\x. x) t = t and t = (\y. y) t -> (\x. x) t = (\y. y) t
            let (cty, val) = closed_term_of_type(&mut a, i, rng.next_u32());
            let bv0 = a.mk_bvar(0, cty);
            let id_lam = a.mk_abs(cty, bv0);
            let bv1 = a.mk_bvar(1, cty);
            let inner_const = a.mk_abs(cty, bv1);
            let const_lam = a.mk_abs(cty, inner_const);
            let app1 = a.mk_app(id_lam, val);
            let mut ops = vec![
                ProofOp::Beta { abs: id_lam, arg: val }, // 0: id val = val
                ProofOp::Refl(val),                      // 1: val = val
                ProofOp::Trans(0, 1),                    // 2: id val = val
                ProofOp::Beta { abs: const_lam, arg: val },
            ];
            let s = emit_sym(&mut a, &mut ops, 2, app1, cty);
            let c = ops.len() as u32;
            ops.push(ProofOp::Trans(2, s));
            let _ = c;
            cb.push_single(format!("rule_trans_chain_{i}"), &a, &ops, true);
        }
    }

    // 1c. MkComb congruences (40 cases)
    for i in 0..40usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let dom = tys[i % tys.len()];
        let cod = tys[(i * 3 + 1) % tys.len()];
        let fty = a.ty_fun(dom, cod);
        let base = (i as u32) * 4;
        let f = a.mk_fvar(base, fty);
        let g = a.mk_fvar(base + 1, fty);
        let x = a.mk_fvar(base + 2, dom);
        let y = a.mk_fvar(base + 3, dom);
        if i % 2 == 0 {
            // Beta + MkComb closed theorem
            let bv0 = a.mk_bvar(0, dom);
            let id_dom = a.mk_abs(dom, bv0);
            let ops = vec![
                ProofOp::Refl(f),
                ProofOp::Beta { abs: id_dom, arg: x },
                ProofOp::MkComb(0, 1),
            ];
            cb.push_single(format!("rule_mkcomb_beta_{i}"), &a, &ops, true);
        } else {
            // Discharge hypothesis with DeductAntisym after MkComb
            let eq_fg = a.mk_eq_typed(fty, f, g);
            let eq_xy = a.mk_eq_typed(dom, x, y);
            let fx = a.mk_app(f, x);
            let gy = a.mk_app(g, y);
            let eq_fx_gy = a.mk_eq_typed(cod, fx, gy);
            let ops = vec![
                ProofOp::Assume(eq_fg),       // 0
                ProofOp::Assume(eq_xy),       // 1
                ProofOp::MkComb(0, 1),        // 2: [f=g, x=y] |- f x = g y
                ProofOp::Assume(eq_fx_gy),    // 3: [f x = g y] |- f x = g y
                ProofOp::DeductAntisym(2, 3), // 4: [f=g, x=y] |- (f x = g y) = (f x = g y)
                ProofOp::Refl(eq_fx_gy),      // 5: |- (f x = g y) = (f x = g y)
                ProofOp::DeductAntisym(5, 4), // 6: [f=g, x=y] |- ...
                ProofOp::Trans(5, 5),         // 7: pure refl
            ];
            cb.push_single(format!("rule_mkcomb_hyp_{i}"), &a, &ops, true);
        }
    }

    // 1d. Abs rule — nested binders, shadowing ids with distinct types, unused vars (40 cases)
    for i in 0..40usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let t1 = tys[i % tys.len()];
        let t2 = tys[(i + 5) % tys.len()];
        let x1 = a.mk_fvar(0, t1);
        let x2 = a.mk_fvar(0, t2); // same id 0, potentially different type!
        let t2_b = a.ty_fun(t2, a.ty_bool());
        let fty = a.ty_fun(t1, t2_b);
        let fid = 100 + i as u32;
        let f = a.mk_fvar(fid, fty);
        let fx1 = a.mk_app(f, x1);
        let fx1x2 = a.mk_app(fx1, x2);
        let ops = vec![
            ProofOp::Refl(fx1x2),
            ProofOp::Abs { fvar_id: 0, ty: t2, thm: 0 },
            ProofOp::Abs { fvar_id: 0, ty: t1, thm: 1 },
            ProofOp::Abs { fvar_id: fid, ty: fty, thm: 2 },
            ProofOp::Abs { fvar_id: 99, ty: a.ty_ind(), thm: 3 },
        ];
        cb.push_single(format!("rule_abs_nested_{i}"), &a, &ops, true);
    }

    // 1e. Beta rule — capture-avoidance, de Bruijn shifting, nested lambdas (40 cases)
    for i in 0..40usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let t1 = tys[i % tys.len()];
        let t2 = tys[(i + 2) % tys.len()];
        let t3 = tys[(i + 4) % tys.len()];
        let depth = i % 4;
        let ops = match depth {
            0 => {
                // Capture-avoiding: (\x:t1. \y:t2. x) (FVar i t1)
                let bv1 = a.mk_bvar(1, t1);
                let inner = a.mk_abs(t2, bv1);
                let outer = a.mk_abs(t1, inner);
                let arg = a.mk_fvar(i as u32, t1);
                vec![ProofOp::Beta { abs: outer, arg }]
            }
            1 => {
                // 3-binder shifting: (\a:t1. \b:t2. \c:t3. eq a a) arg
                let bv2 = a.mk_bvar(2, t1);
                let eq = a.mk_eq_typed(t1, bv2, bv2);
                let l3 = a.mk_abs(t3, eq);
                let l2 = a.mk_abs(t2, l3);
                let abs = a.mk_abs(t1, l2);
                let arg = a.mk_fvar(i as u32, t1);
                vec![ProofOp::Beta { abs, arg }]
            }
            2 => {
                // Beta where bound var is NOT referenced
                let (_, closed) = closed_term_of_type(&mut a, i, rng.next_u32());
                let abs = a.mk_abs(t1, closed);
                let arg = a.mk_fvar(3 + i as u32, t1);
                vec![ProofOp::Beta { abs, arg }]
            }
            _ => {
                // Double beta via MkComb + Trans: ((\x. \y. eq x y) arg1) arg2 = (arg1 = arg2)
                let bv1 = a.mk_bvar(1, t1);
                let bv0 = a.mk_bvar(0, t1);
                let eq = a.mk_eq_typed(t1, bv1, bv0);
                let inner = a.mk_abs(t1, eq);
                let outer = a.mk_abs(t1, inner);
                let arg1 = a.mk_fvar(1 + i as u32, t1);
                let arg2 = a.mk_fvar(100 + i as u32, t1);
                let mid_body = a.mk_eq_typed(t1, arg1, bv0);
                let mid_abs = a.mk_abs(t1, mid_body);
                vec![
                    ProofOp::Beta { abs: outer, arg: arg1 },
                    ProofOp::Refl(arg2),
                    ProofOp::MkComb(0, 1),
                    ProofOp::Beta { abs: mid_abs, arg: arg2 },
                    ProofOp::Trans(2, 3),
                ]
            }
        };
        cb.push_single(format!("rule_beta_{i}"), &a, &ops, true);
    }

    // 1f. Assume + DeductAntisym + EqMp (40 cases)
    for i in 0..40usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let p = a.mk_fvar(i as u32, b);
        let q = a.mk_fvar((i + 1) as u32, b);
        let eq_pq = a.mk_eq_typed(b, p, q);
        if i % 2 == 0 {
            // DeductAntisym on Assume(p) and Assume(p), then EqMp with Refl
            let ops = vec![
                ProofOp::Assume(p),           // 0: [p] |- p
                ProofOp::Assume(p),           // 1: [p] |- p
                ProofOp::DeductAntisym(0, 1), // 2: |- p = p
                ProofOp::Refl(p),             // 3: |- p = p
                ProofOp::DeductAntisym(2, 3), // 4: |- (p = p) = (p = p)
                ProofOp::EqMp { eq_thm: 4, p_thm: 2 },
            ];
            cb.push_single(format!("rule_deduct_eqmp_a_{i}"), &a, &ops, true);
        } else {
            // Closed proof of |- (q = p) = (p = q) exercising Assume, EqMp, MkComb, Refl, DeductAntisym
            let eq_qp = a.mk_eq_typed(b, q, p);
            let mut ops = vec![
                ProofOp::Assume(eq_pq),                // 0: [p=q] |- p=q
                ProofOp::Assume(p),                    // 1: [p] |- p
                ProofOp::EqMp { eq_thm: 0, p_thm: 1 }, // 2: [p=q, p] |- q
                ProofOp::Assume(q),                    // 3: [q] |- q
            ];
            let sym_qp = emit_sym(&mut a, &mut ops, 0, p, b); // [p=q] |- q=p
            let p_from_q = ops.len() as u32;
            ops.push(ProofOp::EqMp { eq_thm: sym_qp, p_thm: 3 }); // [p=q, q] |- p
            let qp_from_pq = ops.len() as u32;
            ops.push(ProofOp::DeductAntisym(2, p_from_q)); // [p=q] |- q = p
            let a_qp = ops.len() as u32;
            ops.push(ProofOp::Assume(eq_qp)); // [q=p] |- q=p
            let pq_from_qp = emit_sym(&mut a, &mut ops, a_qp, q, b); // [q=p] |- p=q
            ops.push(ProofOp::DeductAntisym(qp_from_pq, pq_from_qp)); // [] |- (q=p) = (p=q)
            cb.push_single(format!("rule_deduct_eqmp_b_{i}"), &a, &ops, true);
        }
    }

    // 1g. InstType + InstTerm — simultaneous substitutions, capture avoidance, empty substs (40 cases)
    for i in 0..40usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let tgt0 = tys[i % tys.len()];
        let tgt1 = tys[(i + 7) % tys.len()];
        let x0 = a.mk_fvar(i as u32, tv0);
        let f_ty = a.ty_fun(tv0, tv1);
        let f = a.mk_fvar((i + 100) as u32, f_ty);
        let app = a.mk_app(f, x0);
        let bv0 = a.mk_bvar(0, tv0);
        let eq_bv_x = a.mk_eq_typed(tv0, bv0, x0);
        let lam = a.mk_abs(tv0, eq_bv_x);
        if i % 2 == 0 {
            let ops = vec![
                ProofOp::Refl(app),
                ProofOp::InstType {
                    subst: vec![(0, tgt0), (1, tgt1)],
                    thm: 0,
                },
                ProofOp::InstType { subst: vec![], thm: 1 },
            ];
            cb.push_single(format!("rule_inst_type_{i}"), &a, &ops, true);
        } else {
            let (cty, repl) = closed_term_of_type(&mut a, i, rng.next_u32());
            let repl2 = a.mk_fvar(50 + i as u32, cty);
            let ops = vec![
                ProofOp::Refl(lam),
                ProofOp::InstType { subst: vec![(0, cty)], thm: 0 },
                ProofOp::InstTerm { subst: vec![(i as u32, cty, repl)], thm: 1 },
                ProofOp::InstTerm { subst: vec![(i as u32, cty, repl2)], thm: 1 },
                ProofOp::DeductAntisym(2, 3),
            ];
            cb.push_single(format!("rule_inst_term_{i}"), &a, &ops, true);
        }
    }
    assert_eq!(cb.len(), 300);

    // =========================================================================
    // 2. Foundational Axioms & Wasm Axioms (160 cases)
    // =========================================================================

    // 2a. HolEta standalone + InstType + Beta/Trans (25 cases)
    {
        let a = HolArena::new();
        cb.push_single(
            "ax_hol_eta_base".into(),
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolEta)],
            true,
        );
    }
    for i in 0..24usize {
        let mut a = HolArena::new();
        let tys = sample_types(&mut a);
        let t0 = tys[(i / 4) % tys.len()];
        let t1 = tys[(i * 3 + i / 4) % tys.len()];
        let ops = vec![
            ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolEta),
            ProofOp::InstType {
                subst: vec![(0, t0), (1, t1)],
                thm: 0,
            },
        ];
        cb.push_single(format!("ax_hol_eta_inst_{i}"), &a, &ops, true);
    }

    // 2b. HolChoice standalone + InstType + InstTerm + union with HolEta (25 cases)
    {
        let a = HolArena::new();
        cb.push_single(
            "ax_hol_choice_base".into(),
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolChoice)],
            true,
        );
    }
    for i in 0..24usize {
        let mut a = HolArena::new();
        let (cty, val) = closed_term_of_type(&mut a, i, rng.next_u32());
        let pty = a.ty_fun(cty, a.ty_bool());
        let bv0 = a.mk_bvar(0, cty);
        let eq_bv = a.mk_eq_typed(cty, bv0, bv0);
        let pred = a.mk_abs(cty, eq_bv);
        let mut ops = vec![
            ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolChoice),
            ProofOp::InstType { subst: vec![(0, cty)], thm: 0 },
            ProofOp::InstTerm {
                subst: vec![(0, pty, pred), (1, cty, val)],
                thm: 1,
            },
        ];
        if i % 3 == 0 {
            ops.push(ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolEta));
            ops.push(ProofOp::DeductAntisym(2, 3));
        }
        cb.push_single(format!("ax_hol_choice_inst_{i}"), &a, &ops, true);
    }

    // 2c. HolInfinity standalone + combined with other axioms (20 cases)
    {
        let a = HolArena::new();
        cb.push_single(
            "ax_hol_infinity_base".into(),
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolInfinity)],
            true,
        );
    }
    for i in 0..19usize {
        let mut a = HolArena::new();
        let extra = match i % 5 {
            0 => FoundationalAxiomKind::HolEta,
            1 => FoundationalAxiomKind::HolChoice,
            2 => FoundationalAxiomKind::Wasm(WasmAxiomKind::DecodeDeterminism),
            3 => FoundationalAxiomKind::Wasm(WasmAxiomKind::FuelMonotonicity),
            _ => FoundationalAxiomKind::Wasm(WasmAxiomKind::AluStepEval {
                op: SymbolicAluOp::ALL[i % 14],
                a: rng.next_u32(),
                b: rng.next_u32(),
            }),
        };
        let t = a.ty_ind();
        let v = a.mk_fvar(i as u32, t);
        let ops = vec![
            ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolInfinity),
            ProofOp::FoundationalAxiom(extra),
            ProofOp::DeductAntisym(0, 1),
            ProofOp::Refl(v),
            ProofOp::DeductAntisym(2, 3),
        ];
        cb.push_single(format!("ax_hol_infinity_comb_{i}"), &a, &ops, true);
    }

    // 2d. DecodeDeterminism, FuelMonotonicity, OutOfFuelZero + InstTerm (20 cases)
    for (idx, wk) in [
        WasmAxiomKind::DecodeDeterminism,
        WasmAxiomKind::FuelMonotonicity,
        WasmAxiomKind::OutOfFuelZero,
    ]
    .into_iter()
    .enumerate()
    {
        let a = HolArena::new();
        cb.push_single(
            format!("ax_wasm_core_{idx}"),
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(wk))],
            true,
        );
    }
    for i in 0..17usize {
        let mut a = HolArena::new();
        let h_ty = a.ty_hash();
        let b_ty = a.ty_bytes();
        let u64_ty = a.ty_u64();
        let h1 = a.intern_term(TermKind::HashLit(sha256(&(i as u32).to_le_bytes())));
        let h2 = a.intern_term(TermKind::HashLit(sha256(&((i + 100) as u32).to_le_bytes())));
        let inp = a.intern_bytes(&(i as u32).to_le_bytes());
        let f1 = a.intern_term(TermKind::U64Lit((i as u64) * 10));
        let f2 = a.intern_term(TermKind::U64Lit((i as u64) * 20 + 5));
        let ops = match i % 3 {
            0 => vec![
                ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                    WasmAxiomKind::DecodeDeterminism,
                )),
                ProofOp::InstTerm {
                    subst: vec![(0, h_ty, h1), (1, h_ty, h2)],
                    thm: 0,
                },
            ],
            1 => vec![
                ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                    WasmAxiomKind::FuelMonotonicity,
                )),
                ProofOp::InstTerm {
                    subst: vec![(0, h_ty, h1), (1, b_ty, inp), (2, u64_ty, f1), (3, u64_ty, f2)],
                    thm: 0,
                },
            ],
            _ => vec![
                ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                    WasmAxiomKind::OutOfFuelZero,
                )),
                ProofOp::InstTerm {
                    subst: vec![(0, h_ty, h1), (1, b_ty, inp), (2, u64_ty, f2)],
                    thm: 0,
                },
            ],
        };
        cb.push_single(format!("ax_wasm_inst_{i}"), &a, &ops, true);
    }

    // 2e. All 14 AluIdentity standalone + concrete InstTerm (28 cases)
    for &op in &SymbolicAluOp::ALL {
        let mut a = HolArena::new();
        cb.push_single(
            format!("ax_alu_id_{op:?}"),
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(op),
            ))],
            true,
        );
        let u32_t = a.ty_u32();
        let val = a.intern_term(TermKind::U32Lit(rng.next_u32()));
        cb.push_single(
            format!("ax_alu_id_inst_{op:?}"),
            &a,
            &[
                ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                    WasmAxiomKind::AluIdentity(op),
                )),
                ProofOp::InstTerm {
                    subst: vec![(0, u32_t, val)],
                    thm: 0,
                },
            ],
            true,
        );
    }

    // 2f. All 14 AluStepEval across 3 boundary/PRNG pairs each (42 cases)
    let alu_pairs: [(u32, u32); 3] = [(0, 0), (0x8000_0000, 0xffff_ffff), (0x1234_5678, 31)];
    for &op in &SymbolicAluOp::ALL {
        for (pi, &(x, y)) in alu_pairs.iter().enumerate() {
            let (xv, yv) = if pi == 2 {
                (rng.next_u32(), rng.next_u32())
            } else {
                (x, y)
            };
            let a = HolArena::new();
            cb.push_single(
                format!("ax_alu_step_{op:?}_{pi}"),
                &a,
                &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                    WasmAxiomKind::AluStepEval { op, a: xv, b: yv },
                ))],
                true,
            );
        }
    }
    assert_eq!(cb.len(), 460);

    // =========================================================================
    // 3. Stateful DefConst, DefType, RefThm, and Rollback (180 cases)
    // =========================================================================

    // 3a. DefConst monomorphic & polymorphic + unfolding + InstType (70 cases)
    for i in 0..70usize {
        let mut a = HolArena::new();
        let cid = 100 + i as u32;
        if i < 20 {
            // Monomorphic DefConst over diverse closed terms + Refl on constant
            let (_, rhs) = closed_term_of_type(&mut a, i % 8, rng.next_u32());
            let c_term = a.mk_const0(cid);
            let ops = vec![
                ProofOp::DefConst { id: cid, ty_arity: 0, rhs },
                ProofOp::Refl(c_term),
                ProofOp::Trans(1, 0),
            ];
            cb.push_single(format!("defconst_mono_{i}"), &a, &ops, true);
        } else if i < 45 {
            // Polymorphic DefConst: ID, CONST, COMP + InstType + Beta unfolding
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let tv2 = a.ty_var(2);
            let tys = sample_types(&mut a);
            let tgt0 = tys[i % tys.len()];
            let tgt1 = tys[(i + 3) % tys.len()];
            let tgt2 = tys[(i + 6) % tys.len()];
            let ops = match i % 3 {
                0 => {
                    let bv0 = a.mk_bvar(0, tv0);
                    let id_rhs = a.mk_abs(tv0, bv0);
                    let arg = a.mk_fvar(0, tgt0);
                    let bv_tgt = a.mk_bvar(0, tgt0);
                    let id_inst = a.mk_abs(tgt0, bv_tgt);
                    vec![
                        ProofOp::DefConst { id: cid, ty_arity: 1, rhs: id_rhs },
                        ProofOp::InstType { subst: vec![(0, tgt0)], thm: 0 },
                        ProofOp::Refl(arg),
                        ProofOp::MkComb(1, 2),
                        ProofOp::Beta { abs: id_inst, arg },
                        ProofOp::Trans(3, 4),
                    ]
                }
                1 => {
                    let bv1 = a.mk_bvar(1, tv0);
                    let k_inner = a.mk_abs(tv1, bv1);
                    let k_rhs = a.mk_abs(tv0, k_inner);
                    vec![
                        ProofOp::DefConst { id: cid, ty_arity: 2, rhs: k_rhs },
                        ProofOp::InstType { subst: vec![(0, tgt0), (1, tgt1)], thm: 0 },
                    ]
                }
                _ => {
                    // COMP : (b -> c) -> (a -> b) -> a -> c
                    let f_ty = a.ty_fun(tv1, tv2);
                    let g_ty = a.ty_fun(tv0, tv1);
                    let bf = a.mk_bvar(2, f_ty);
                    let bg = a.mk_bvar(1, g_ty);
                    let bx = a.mk_bvar(0, tv0);
                    let gx = a.mk_app(bg, bx);
                    let fgx = a.mk_app(bf, gx);
                    let c1 = a.mk_abs(tv0, fgx);
                    let c2 = a.mk_abs(g_ty, c1);
                    let comp_rhs = a.mk_abs(f_ty, c2);
                    vec![
                        ProofOp::DefConst { id: cid, ty_arity: 3, rhs: comp_rhs },
                        ProofOp::InstType {
                            subst: vec![(0, tgt0), (1, tgt1), (2, tgt2)],
                            thm: 0,
                        },
                    ]
                }
            };
            cb.push_single(format!("defconst_poly_{i}"), &a, &ops, true);
        } else {
            // Chained DefConst: C1 = rhs1, C2 = \x. (C1 = C1) & ...
            let (_, rhs1) = closed_term_of_type(&mut a, i % 8, rng.next_u32());
            let c1 = a.mk_const0(cid);
            let rhs1_ty = a.type_of_mut(rhs1).unwrap();
            let c1_eq = a.mk_eq_typed(rhs1_ty, c1, c1);
            let ind = a.ty_ind();
            let rhs2 = a.mk_abs(ind, c1_eq);
            let c2 = a.mk_const0(cid + 1);
            let x_ind = a.mk_fvar(0, ind);
            let ops = vec![
                ProofOp::DefConst { id: cid, ty_arity: 0, rhs: rhs1 },
                ProofOp::DefConst { id: cid + 1, ty_arity: 0, rhs: rhs2 },
                ProofOp::Refl(x_ind),
                ProofOp::MkComb(1, 2),
                ProofOp::Beta { abs: rhs2, arg: x_ind },
                ProofOp::Trans(3, 4),
                ProofOp::Refl(c2),
            ];
            cb.push_single(format!("defconst_chain_{i}"), &a, &ops, true);
        }
    }

    // 3b. DefType monomorphic & polymorphic + abs_rep + RefThm(rep_abs) + axiom propagation (60 cases)
    for i in 0..60usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let ty_id = 50 + i as u32;
        let abs_id = 500 + (i as u32) * 2;
        let rep_id = 501 + (i as u32) * 2;
        if i < 20 {
            // Monomorphic DefType via Beta + Sym + EqMp(Refl) witness
            let (rep_ty, witness) = closed_term_of_type(&mut a, i % 6, rng.next_u32());
            let bv0 = a.mk_bvar(0, rep_ty);
            let eq0 = a.mk_eq_typed(rep_ty, bv0, bv0);
            let pred = a.mk_abs(rep_ty, eq0);
            let p_w = a.mk_app(pred, witness);
            let mut ops = vec![ProofOp::Beta { abs: pred, arg: witness }];
            let sym_idx = emit_sym(&mut a, &mut ops, 0, p_w, b);
            let r_w = ops.len() as u32;
            ops.push(ProofOp::Refl(witness));
            let wit_idx = ops.len() as u32;
            ops.push(ProofOp::EqMp { eq_thm: sym_idx, p_thm: r_w });
            ops.push(ProofOp::DefType {
                ty_id,
                ty_arity: 0,
                abs_id,
                rep_id,
                witness_thm: wit_idx,
            });
            cb.push_single(format!("deftype_mono_{i}"), &a, &ops, true);
        } else if i < 40 {
            // Polymorphic DefType (ty_arity = 1 or 2) with Refl witness `(=) x x` or `(\r. r = r) w`
            let tv0 = a.ty_var(0);
            let tv1 = a.ty_var(1);
            let (ty_arity, rep_ty) = if i % 2 == 0 {
                (1u16, tv0)
            } else {
                (2u16, a.ty_fun(tv0, tv1))
            };
            let witness = a.mk_fvar(0, rep_ty); // Note: witness has an FVar while pred is closed!
            let bv0 = a.mk_bvar(0, rep_ty);
            let eq0 = a.mk_eq_typed(rep_ty, bv0, bv0);
            let pred = a.mk_abs(rep_ty, eq0);
            let p_w = a.mk_app(pred, witness);
            let mut ops = vec![ProofOp::Beta { abs: pred, arg: witness }];
            let sym_idx = emit_sym(&mut a, &mut ops, 0, p_w, b);
            let r_w = ops.len() as u32;
            ops.push(ProofOp::Refl(witness));
            let wit_idx = ops.len() as u32;
            ops.push(ProofOp::EqMp { eq_thm: sym_idx, p_thm: r_w });
            let dt_idx = ops.len() as u32;
            ops.push(ProofOp::DefType {
                ty_id,
                ty_arity,
                abs_id,
                rep_id,
                witness_thm: wit_idx,
            });
            // Instantiate the resulting polymorphic abs_rep axiom!
            let subst = if ty_arity == 1 {
                vec![(0, a.ty_ind())]
            } else {
                vec![(0, a.ty_u32()), (1, a.ty_ind())]
            };
            ops.push(ProofOp::InstType { subst, thm: dt_idx });
            cb.push_single(format!("deftype_poly_{i}"), &a, &ops, true);
        } else {
            // DefType with tainted witness (axiom propagation) + RefThm(rep_abs_hash) in SAME verify_ops!
            let rep_ty = if i % 2 == 0 { a.ty_ind() } else { a.ty_u32() };
            let witness = a.mk_fvar(0, rep_ty);
            let bv0 = a.mk_bvar(0, rep_ty);
            let eq0 = a.mk_eq_typed(rep_ty, bv0, bv0);
            let pred = a.mk_abs(rep_ty, eq0);
            let p_w = a.mk_app(pred, witness);
            let ax = match i % 3 {
                0 => FoundationalAxiomKind::HolEta,
                1 => FoundationalAxiomKind::HolChoice,
                _ => FoundationalAxiomKind::HolInfinity,
            };
            let mut ops = vec![ProofOp::Beta { abs: pred, arg: witness }];
            let sym_idx = emit_sym(&mut a, &mut ops, 0, p_w, b);
            let r_w = ops.len() as u32;
            ops.push(ProofOp::Refl(witness));
            let pure_wit = ops.len() as u32;
            ops.push(ProofOp::EqMp { eq_thm: sym_idx, p_thm: r_w });
            // Taint witness with foundational axiom via DeductAntisym + EqMp
            let ax_idx = ops.len() as u32;
            ops.push(ProofOp::FoundationalAxiom(ax));
            let eq_idx = ops.len() as u32;
            ops.push(ProofOp::DeductAntisym(ax_idx, pure_wit));
            let tainted_wit = ops.len() as u32;
            ops.push(ProofOp::EqMp { eq_thm: eq_idx, p_thm: ax_idx });
            ops.push(ProofOp::DefType {
                ty_id,
                ty_arity: 0,
                abs_id,
                rep_id,
                witness_thm: tainted_wit,
            });
            // Compute exact rep_abs_hash to reference it via RefThm!
            let mut k_probe = Kernel::new();
            let probe_holb = encode_holb(&a, &ops).unwrap();
            k_probe.verify_holb(&probe_holb).expect("probe DefType");
            let ra_thm = k_probe.rep_abs_thm(ty_id).expect("rep_abs_thm");
            let ra_hash = hash_thm_concl(k_probe.arena(), ra_thm.concl).unwrap();
            ops.push(ProofOp::RefThm(ra_hash));
            cb.push_single(format!("deftype_repabs_refthm_{i}"), &a, &ops, true);
        }
    }

    // 3c. Multi-proof stateful sessions: RefThm across proofs, DefConst/DefType persistence & rollback (50 cases)
    for i in 0..50usize {
        if i < 20 {
            // Proof 1 proves theorem -> Proof 2 references via RefThm and instantiates
            let mut a = HolArena::new();
            let tv0 = a.ty_var(0);
            let x = a.mk_fvar(i as u32, tv0);
            let ops1 = vec![ProofOp::Refl(x)];
            let p1 = encode_holb(&a, &ops1).unwrap();
            let mut kp = Kernel::new();
            let (h1, _) = kp.verify_holb(&p1).unwrap();
            let ops2 = vec![
                ProofOp::RefThm(h1),
                ProofOp::InstType {
                    subst: vec![(0, if i % 2 == 0 { a.ty_ind() } else { a.ty_u32() })],
                    thm: 0,
                },
            ];
            let p2 = encode_holb(&a, &ops2).unwrap();
            cb.push_session(format!("session_refthm_{i}"), vec![], vec![p1, p2], vec![true, true]);
        } else if i < 35 {
            let mut a = HolArena::new();
            let cid = 200 + i as u32;
            let (_, rhs) = closed_term_of_type(&mut a, i % 8, rng.next_u32());
            let ops1 = vec![ProofOp::DefConst { id: cid, ty_arity: 0, rhs }];
            let p1 = encode_holb(&a, &ops1).unwrap();
            let c = a.mk_const0(cid);
            let ops2 = vec![ProofOp::Refl(c)];
            let p2 = encode_holb(&a, &ops2).unwrap();
            cb.push_session(format!("session_defconst_persist_{i}"), vec![], vec![p1, p2], vec![true, true]);
        } else if i % 2 == 0 {
            let mut a = HolArena::new();
            let b = a.ty_bool();
            let cid = 300 + i as u32;
            let tr = a.mk_true();
            let fvar_p = a.mk_fvar(0, b);
            let ops1 = vec![
                ProofOp::DefConst { id: cid, ty_arity: 0, rhs: tr },
                ProofOp::Assume(fvar_p),
            ];
            let p1 = encode_holb(&a, &ops1).unwrap();
            let ops2 = vec![ProofOp::DefConst { id: cid, ty_arity: 0, rhs: tr }];
            let p2 = encode_holb(&a, &ops2).unwrap();
            cb.push_session(format!("session_defconst_rollback_{i}"), vec![], vec![p1, p2], vec![false, true]);
        } else {
            let mut a = HolArena::new();
            let b = a.ty_bool();
            let ty_id = 300 + i as u32;
            let abs_id = 3000 + i as u32 * 2;
            let rep_id = 3001 + i as u32 * 2;
            let u = a.intern_term(TermKind::U32Lit(i as u32));
            let fvar_p = a.mk_fvar(0, b);
            let ops1 = vec![
                ProofOp::Refl(u),
                ProofOp::DefType { ty_id, ty_arity: 0, abs_id, rep_id, witness_thm: 0 },
                ProofOp::Assume(fvar_p),
            ];
            let p1 = encode_holb(&a, &ops1).unwrap();
            let ops2 = vec![
                ProofOp::Refl(u),
                ProofOp::DefType { ty_id, ty_arity: 0, abs_id, rep_id, witness_thm: 0 },
            ];
            let p2 = encode_holb(&a, &ops2).unwrap();
            cb.push_session(format!("session_deftype_rollback_{i}"), vec![], vec![p1, p2], vec![false, true]);
        }
    }
    assert_eq!(cb.len(), 640);

    // =========================================================================
    // 4. Narrow WasmEval Reflection (160 cases)
    // =========================================================================
    let mut wasm_mods: Vec<(String, Vec<u8>)> = Vec::new();
    // 14 symbolic ALU ops
    for &op in &SymbolicAluOp::ALL {
        let mut ops = vec![OP_LOCAL_GET, 0];
        if op != SymbolicAluOp::I32Eqz {
            push_i32_const(&mut ops, 0x1357_9bdf);
        }
        ops.push(op.opcode_byte());
        wasm_mods.push((format!("alu_{op:?}"), build_narrow_wasm(Some("check"), 1, true, 0, &ops)));
    }
    // 4 trapping div/rem ops
    for &(name, opc) in &[
        ("div_s", OP_I32_DIV_S),
        ("div_u", OP_I32_DIV_U),
        ("rem_s", OP_I32_REM_S),
        ("rem_u", OP_I32_REM_U),
    ] {
        let mut ops = vec![OP_LOCAL_GET, 0];
        push_i32_const(&mut ops, 0);
        ops.push(opc);
        wasm_mods.push((format!("{name}_zero"), build_narrow_wasm(Some("check"), 1, true, 0, &ops)));
        let mut ops2 = vec![OP_LOCAL_GET, 0];
        push_i32_const(&mut ops2, 0xffff_ffff);
        ops2.push(opc);
        wasm_mods.push((format!("{name}_m1"), build_narrow_wasm(Some("check"), 1, true, 0, &ops2)));
    }
    // Loop sum 1..n
    {
        let ops = [
            OP_BLOCK, WASM_VOID, OP_LOOP, WASM_VOID,
            OP_LOCAL_GET, 2, OP_LOCAL_GET, 0, SymbolicAluOp::I32GeU.opcode_byte(), OP_BR_IF, 1,
            OP_LOCAL_GET, 2, OP_I32_CONST, 1, SymbolicAluOp::I32Add.opcode_byte(), OP_LOCAL_TEE, 2,
            OP_LOCAL_GET, 1, SymbolicAluOp::I32Add.opcode_byte(), OP_LOCAL_SET, 1,
            OP_BR, 0, OP_END, OP_END, OP_LOCAL_GET, 1,
        ];
        wasm_mods.push(("sum_loop".into(), build_narrow_wasm(Some("check"), 1, true, 2, &ops)));
    }
    // If/else + select + drop + nop
    {
        let ops = [
            OP_NOP, OP_LOCAL_GET, 0, OP_I32_CONST, 1, SymbolicAluOp::I32And.opcode_byte(),
            OP_IF, WASM_I32,
            OP_LOCAL_GET, 0, OP_I32_CONST, 7, SymbolicAluOp::I32Add.opcode_byte(),
            OP_ELSE,
            OP_LOCAL_GET, 0, OP_I32_CONST, 3, SymbolicAluOp::I32Mul.opcode_byte(),
            OP_END,
            OP_I32_CONST, 9, OP_DROP,
            OP_I32_CONST, 42, OP_LOCAL_GET, 0, OP_SELECT,
        ];
        wasm_mods.push(("if_else_select".into(), build_narrow_wasm(Some("run"), 1, true, 0, &ops)));
    }
    // Void return
    wasm_mods.push(("void_ok".into(), build_narrow_wasm(Some("search"), 0, false, 0, &[OP_NOP])));
    // Unreachable trap
    wasm_mods.push(("trap_unreach".into(), build_narrow_wasm(Some("check"), 0, true, 0, &[OP_UNREACHABLE])));
    // Early return
    wasm_mods.push((
        "early_return".into(),
        build_narrow_wasm(Some("check"), 1, true, 0, &[OP_LOCAL_GET, 0, OP_RETURN, OP_UNREACHABLE]),
    ));
    // No export -> BadFunc
    wasm_mods.push(("bad_func".into(), build_narrow_wasm(None, 0, false, 0, &[OP_NOP])));

    for i in 0..160usize {
        let (name, wasm_bytes) = &wasm_mods[i % wasm_mods.len()];
        let wh = sha256(wasm_bytes);
        let inp: Vec<u8> = if name == "void_ok" || name == "trap_unreach" || name == "bad_func" {
            Vec::new()
        } else if i % 11 == 0 {
            0x8000_0000u32.to_le_bytes().to_vec()
        } else if name == "sum_loop" {
            ((i % 12) as u32).to_le_bytes().to_vec()
        } else {
            rng.next_u32().to_le_bytes().to_vec()
        };
        let fuel = if i < 25 {
            match i % 5 {
                0 => 0,
                1 => 5,
                2 => 25,
                3 => 100,
                _ => 5000,
            }
        } else {
            (i as u64) * 7 + (i % 3) as u64
        };
        let mut a = HolArena::new();
        let mut ops = vec![ProofOp::WasmEval {
            wasm_hash: wh,
            input_bytes: inp.clone(),
            fuel,
        }];
        // Compose some WasmEval steps with HOL rules & axioms!
        if i % 4 == 1 {
            let ax = match i % 3 {
                0 => FoundationalAxiomKind::HolEta,
                1 => FoundationalAxiomKind::HolInfinity,
                _ => FoundationalAxiomKind::Wasm(WasmAxiomKind::FuelMonotonicity),
            };
            ops.push(ProofOp::FoundationalAxiom(ax));
            ops.push(ProofOp::DeductAntisym(0, 1));
        } else if i % 4 == 2 {
            // Combine WasmEval with Beta + Trans
            let eval_c = a.mk_const0(CONST_EVAL_WASM);
            let h_lit = a.intern_term(TermKind::HashLit(wh));
            let b_lit = a.intern_bytes(&inp);
            let f_lit = a.intern_term(TermKind::U64Lit(fuel));
            let a1 = a.mk_app(eval_c, h_lit);
            let a2 = a.mk_app(a1, b_lit);
            let e = a.mk_app(a2, f_lit);
            let to = a.ty_outcome();
            let bv_o = a.mk_bvar(0, to);
            let id_o = a.mk_abs(to, bv_o);
            ops.push(ProofOp::Beta { abs: id_o, arg: e });
            ops.push(ProofOp::Trans(1, 0));
        }
        cb.push_with_mods(
            format!("wasm_eval_{name}_{i}"),
            vec![(wh, wasm_bytes.clone())],
            &a,
            &ops,
            true,
        );
    }
    assert_eq!(cb.len(), 800);

    // =========================================================================
    // 5. Negative / Malformed / Error Rejection Cases (350+ cases)
    // =========================================================================

    // 5a. EmptyProof (1 case)
    {
        let a = HolArena::new();
        cb.push_single("err_empty_proof".into(), &a, &[], false);
    }

    // 5b. InvalidThmRef across every op referencing prior steps (35 cases)
    for i in 0..35usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let tr = a.mk_true();
        let bad_idx = (i as u32) + 1;
        let ops = match i % 8 {
            0 => vec![ProofOp::Refl(tr), ProofOp::Trans(0, bad_idx)],
            1 => vec![ProofOp::Refl(tr), ProofOp::Trans(bad_idx, 0)],
            2 => vec![ProofOp::Refl(tr), ProofOp::MkComb(0, bad_idx)],
            3 => vec![ProofOp::Refl(tr), ProofOp::Abs { fvar_id: 0, ty: b, thm: bad_idx }],
            4 => vec![ProofOp::Refl(tr), ProofOp::EqMp { eq_thm: 0, p_thm: bad_idx }],
            5 => vec![ProofOp::Refl(tr), ProofOp::DeductAntisym(bad_idx, 0)],
            6 => vec![ProofOp::Refl(tr), ProofOp::InstType { subst: vec![], thm: bad_idx }],
            _ => vec![
                ProofOp::Refl(tr),
                ProofOp::DefType {
                    ty_id: 80 + i as u32,
                    ty_arity: 0,
                    abs_id: 800 + i as u32 * 2,
                    rep_id: 801 + i as u32 * 2,
                    witness_thm: bad_idx,
                },
            ],
        };
        cb.push_single(format!("err_invalid_thm_ref_{i}"), &a, &ops, false);
    }

    // 5c. UnclosedHypotheses (30 cases)
    for i in 0..30usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let p = a.mk_fvar(i as u32, b);
        let q = a.mk_fvar((i + 1) as u32, b);
        let ops = match i % 3 {
            0 => vec![ProofOp::Assume(p)],
            1 => vec![
                ProofOp::Assume(p),
                ProofOp::Assume(q),
                ProofOp::DeductAntisym(0, 1), // still has [p, q]
            ],
            _ => {
                // DefType with unclosed hypothesis witness
                let bv0 = a.mk_bvar(0, b);
                let eq0 = a.mk_eq_typed(b, bv0, bv0);
                let pred = a.mk_abs(b, eq0);
                let pw = a.mk_app(pred, p);
                vec![
                    ProofOp::Assume(pw),
                    ProofOp::DefType {
                        ty_id: 90 + i as u32,
                        ty_arity: 0,
                        abs_id: 900 + i as u32 * 2,
                        rep_id: 901 + i as u32 * 2,
                        witness_thm: 0,
                    },
                ]
            }
        };
        cb.push_single(format!("err_unclosed_hyps_{i}"), &a, &ops, false);
    }

    // 5d. TypeMismatch (45 cases)
    for i in 0..45usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let u32_t = a.ty_u32();
        let u64_t = a.ty_u64();
        let ind_t = a.ty_ind();
        let f_bb_ty = a.ty_fun(b, b);
        let f_bb = a.mk_fvar(i as u32, f_bb_ty);
        let x_u32 = a.mk_fvar(i as u32, u32_t);
        let x_ind = a.mk_fvar(i as u32, ind_t);
        let x_u64 = a.mk_fvar(i as u32, u64_t);
        let ops = match i % 5 {
            0 => vec![ProofOp::Refl(f_bb), ProofOp::Refl(x_u32), ProofOp::MkComb(0, 1)],
            1 => {
                let bv0 = a.mk_bvar(0, b);
                let id_b = a.mk_abs(b, bv0);
                vec![ProofOp::Beta { abs: id_b, arg: x_ind }]
            }
            2 => {
                let bad_bv = a.mk_bvar(0, u32_t);
                let bad_abs = a.mk_abs(b, bad_bv);
                let arg = a.mk_fvar(i as u32, b);
                vec![ProofOp::Beta { abs: bad_abs, arg }]
            }
            3 => {
                let p = a.mk_fvar(i as u32, b);
                vec![
                    ProofOp::Refl(p),
                    ProofOp::InstTerm {
                        subst: vec![(i as u32, b, x_u64)],
                        thm: 0,
                    },
                ]
            }
            _ => {
                let bad_app = a.mk_app(f_bb, x_ind);
                vec![ProofOp::Refl(bad_app)]
            }
        };
        cb.push_single(format!("err_type_mismatch_{i}"), &a, &ops, false);
    }

    // 5e. NotFunctionType (25 cases)
    for i in 0..25usize {
        let mut a = HolArena::new();
        let tys = [a.ty_bool(), a.ty_u32(), a.ty_u64(), a.ty_ind(), a.ty_bytes()];
        let t = tys[i % tys.len()];
        let x = a.mk_fvar(i as u32, t);
        let y = a.mk_fvar((i + 1) as u32, t);
        let ops = if i % 2 == 0 {
            vec![ProofOp::Refl(x), ProofOp::Refl(y), ProofOp::MkComb(0, 1)]
        } else {
            let bad_app = a.mk_app(x, y);
            vec![ProofOp::Refl(bad_app)]
        };
        cb.push_single(format!("err_not_fn_type_{i}"), &a, &ops, false);
    }

    // 5f. NotEquality (25 cases)
    for i in 0..25usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let p = a.mk_fvar(i as u32, b);
        let tr = a.mk_true();
        let ops = match i % 5 {
            0 => vec![ProofOp::Assume(p), ProofOp::Refl(tr), ProofOp::Trans(0, 1)],
            1 => vec![ProofOp::Refl(tr), ProofOp::Assume(p), ProofOp::Trans(0, 1)],
            2 => vec![ProofOp::Assume(p), ProofOp::Refl(tr), ProofOp::MkComb(0, 1)],
            3 => vec![ProofOp::Assume(p), ProofOp::Abs { fvar_id: 99, ty: b, thm: 0 }],
            _ => vec![
                ProofOp::Assume(p),
                ProofOp::Refl(tr),
                ProofOp::EqMp { eq_thm: 0, p_thm: 1 },
            ],
        };
        cb.push_single(format!("err_not_equality_{i}"), &a, &ops, false);
    }

    // 5g. NotAbstraction (20 cases)
    for i in 0..20usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let tr = a.mk_true();
        let bb_ty = a.ty_fun(b, b);
        let tys = sample_types(&mut a);
        let non_abs = match i % 4 {
            0 => a.mk_fvar(i as u32, bb_ty),
            1 => a.intern_term(TermKind::U32Lit(i as u32)),
            2 => a.mk_const(CONST_EQ, vec![tys[i % tys.len()]]),
            _ => {
                let fv = a.mk_fvar(i as u32, bb_ty);
                a.mk_app(fv, tr)
            }
        };
        cb.push_single(
            format!("err_not_abs_{i}"),
            &a,
            &[ProofOp::Beta { abs: non_abs, arg: tr }],
            false,
        );
    }

    // 5h. NotBool (25 cases)
    for i in 0..25usize {
        let mut a = HolArena::new();
        let tys = [a.ty_u32(), a.ty_u64(), a.ty_ind(), a.ty_bytes(), a.ty_outcome()];
        let t = tys[i % tys.len()];
        let x = a.mk_fvar(i as u32, t);
        let p = a.mk_fvar(99, a.ty_bool());
        let ops = if i % 2 == 0 {
            vec![ProofOp::Assume(x)]
        } else {
            vec![
                ProofOp::Refl(x),
                ProofOp::Assume(p),
                ProofOp::EqMp { eq_thm: 0, p_thm: 1 },
            ]
        };
        cb.push_single(format!("err_not_bool_{i}"), &a, &ops, false);
    }

    // 5i. TermMismatch (30 cases)
    for i in 0..30usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let u32_t = a.ty_u32();
        let x = a.mk_fvar(i as u32, u32_t);
        let y = a.mk_fvar((i + 1) as u32, u32_t);
        let p = a.mk_fvar(i as u32, b);
        let q = a.mk_fvar((i + 1) as u32, b);
        let ops = match i % 3 {
            0 => vec![ProofOp::Refl(x), ProofOp::Refl(y), ProofOp::Trans(0, 1)],
            1 => {
                // Alpha-inequivalent lambdas: (\x. \y. x) vs (\x. \y. y)
                let bv1 = a.mk_bvar(1, u32_t);
                let l1_in = a.mk_abs(u32_t, bv1);
                let l1 = a.mk_abs(u32_t, l1_in);
                let bv0 = a.mk_bvar(0, u32_t);
                let l2_in = a.mk_abs(u32_t, bv0);
                let l2 = a.mk_abs(u32_t, l2_in);
                let extra = a.intern_term(TermKind::U32Lit(i as u32));
                vec![
                    ProofOp::Refl(a.mk_app(l1, extra)),
                    ProofOp::Refl(a.mk_app(l2, extra)),
                    ProofOp::Trans(0, 1),
                ]
            }
            _ => vec![
                ProofOp::Refl(p),
                ProofOp::Assume(q),
                ProofOp::EqMp { eq_thm: 0, p_thm: 1 },
            ],
        };
        cb.push_single(format!("err_term_mismatch_{i}"), &a, &ops, false);
    }

    // 5j. VarFreeInHyps (25 cases)
    for i in 0..25usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let u32_t = a.ty_u32();
        let p = a.mk_fvar(i as u32, b);
        let x = a.mk_fvar(i as u32, u32_t);
        let eq_xx = a.mk_eq_typed(u32_t, x, x);
        let ops = if i % 2 == 0 {
            vec![
                ProofOp::Assume(p),
                ProofOp::Refl(p),
                ProofOp::DeductAntisym(0, 1),
                ProofOp::Abs { fvar_id: i as u32, ty: b, thm: 2 },
            ]
        } else {
            vec![
                ProofOp::Assume(eq_xx),
                ProofOp::Abs { fvar_id: i as u32, ty: u32_t, thm: 0 },
            ]
        };
        cb.push_single(format!("err_var_free_in_hyps_{i}"), &a, &ops, false);
    }

    // 5k. DanglingBVar (20 cases)
    for i in 0..20usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let u32_t = a.ty_u32();
        let bv = a.mk_bvar(i as u32, if i % 2 == 0 { b } else { u32_t });
        let ops = match i % 4 {
            0 => vec![ProofOp::Refl(bv)],
            1 => vec![ProofOp::Assume(bv)],
            2 => {
                let bv_bad = a.mk_bvar((i + 1) as u32, b);
                let under_abs = a.mk_abs(b, bv_bad);
                vec![ProofOp::Refl(under_abs)]
            }
            _ => vec![ProofOp::DefConst { id: 700 + i as u32, ty_arity: 0, rhs: bv }],
        };
        cb.push_single(format!("err_dangling_bvar_{i}"), &a, &ops, false);
    }

    // 5l. NonClosedDef & FreeTypeVarInDef in DefConst and DefType (30 cases)
    for i in 0..30usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let cid = 600 + i as u32;
        let ops = match i % 5 {
            0 => {
                // DefConst with free var
                let p = a.mk_fvar(i as u32, b);
                vec![ProofOp::DefConst { id: cid, ty_arity: 0, rhs: p }]
            }
            1 => {
                // DefConst with free var under Abs
                let f = a.mk_fvar(i as u32, b);
                let lam = a.mk_abs(a.ty_ind(), f);
                vec![ProofOp::DefConst { id: cid, ty_arity: 0, rhs: lam }]
            }
            2 => {
                // DefConst with FreeTypeVarInDef (Var(0) with ty_arity = 0, or Var(1) with ty_arity = 1)
                let (arity, tv) = if i % 2 == 0 { (0, tv0) } else { (1, tv1) };
                let bv = a.mk_bvar(0, tv);
                let lam = a.mk_abs(tv, bv);
                vec![ProofOp::DefConst { id: cid, ty_arity: arity, rhs: lam }]
            }
            3 => {
                // DefType with NonClosedDef (predicate `(=) x` has free var x)
                let x = a.mk_fvar(i as u32, a.ty_u32());
                vec![
                    ProofOp::Refl(x),
                    ProofOp::DefType {
                        ty_id: 600 + i as u32,
                        ty_arity: 0,
                        abs_id: 1600 + i as u32 * 2,
                        rep_id: 1601 + i as u32 * 2,
                        witness_thm: 0,
                    },
                ]
            }
            _ => {
                // DefType with FreeTypeVarInDef (`pred = \r:Var(0). r = r` with ty_arity = 0)
                let w = a.mk_fvar(i as u32, tv0);
                let bv0 = a.mk_bvar(0, tv0);
                let eq0 = a.mk_eq_typed(tv0, bv0, bv0);
                let pred = a.mk_abs(tv0, eq0);
                let pw = a.mk_app(pred, w);
                let mut ops = vec![ProofOp::Beta { abs: pred, arg: w }];
                let sym_idx = emit_sym(&mut a, &mut ops, 0, pw, b);
                let rw = ops.len() as u32;
                ops.push(ProofOp::Refl(w));
                let wit = ops.len() as u32;
                ops.push(ProofOp::EqMp { eq_thm: sym_idx, p_thm: rw });
                ops.push(ProofOp::DefType {
                    ty_id: 700 + i as u32,
                    ty_arity: 0,
                    abs_id: 1700 + i as u32 * 2,
                    rep_id: 1701 + i as u32 * 2,
                    witness_thm: wit,
                });
                ops
            }
        };
        cb.push_single(format!("err_def_closed_tyvar_{i}"), &a, &ops, false);
    }

    // 5m. DuplicateConst & DuplicateType (25 cases)
    for i in 0..25usize {
        let mut a = HolArena::new();
        let tr = a.mk_true();
        let u = a.intern_term(TermKind::U32Lit(i as u32));
        let ops = match i % 5 {
            0 => vec![ProofOp::DefConst {
                id: (i % 6) as u32, // collides with built-in CONST_*
                ty_arity: 0,
                rhs: u,
            }],
            1 => vec![
                ProofOp::DefConst { id: 800 + i as u32, ty_arity: 0, rhs: tr },
                ProofOp::DefConst { id: 800 + i as u32, ty_arity: 0, rhs: u },
            ],
            2 => vec![
                ProofOp::Refl(u),
                ProofOp::DefType {
                    ty_id: (i % 8) as u32, // collides with built-in TY_* / CONST_IND_TYPE_ID
                    ty_arity: 0,
                    abs_id: 2000 + i as u32 * 2,
                    rep_id: 2001 + i as u32 * 2,
                    witness_thm: 0,
                },
            ],
            3 => vec![
                ProofOp::Refl(u),
                ProofOp::DefType {
                    ty_id: 850 + i as u32,
                    ty_arity: 0,
                    abs_id: 2100 + i as u32,
                    rep_id: 2100 + i as u32, // abs_id == rep_id!
                    witness_thm: 0,
                },
            ],
            _ => vec![
                ProofOp::Refl(u),
                ProofOp::DefType {
                    ty_id: 860 + i as u32,
                    ty_arity: 0,
                    abs_id: CONST_EQ, // collides with built-in const
                    rep_id: 2200 + i as u32,
                    witness_thm: 0,
                },
            ],
        };
        cb.push_single(format!("err_duplicate_def_{i}"), &a, &ops, false);
    }

    // 5n. NotApplication in DefType (10 cases)
    for i in 0..10usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let cid = 950 + i as u32;
        let bv0 = a.mk_bvar(0, b);
        let id_b = a.mk_abs(b, bv0);
        let tr = a.mk_true();
        let c_true = a.mk_const0(cid);
        let mut ops = vec![ProofOp::DefConst { id: cid, ty_arity: 0, rhs: tr }];
        let sym_idx = emit_sym(&mut a, &mut ops, 0, c_true, b);
        let r_id = ops.len() as u32;
        ops.push(ProofOp::Refl(id_b));
        let truth = ops.len() as u32;
        ops.push(ProofOp::EqMp { eq_thm: sym_idx, p_thm: r_id }); // |- Const(cid, []) (NOT an App!)
        ops.push(ProofOp::DefType {
            ty_id: 950 + i as u32,
            ty_arity: 0,
            abs_id: 2500 + i as u32 * 2,
            rep_id: 2501 + i as u32 * 2,
            witness_thm: truth,
        });
        cb.push_single(format!("err_deftype_not_app_{i}"), &a, &ops, false);
    }

    // 5o. DuplicateSubst in InstType & InstTerm (15 cases)
    for i in 0..15usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let u32_t = a.ty_u32();
        let ind_t = a.ty_ind();
        let tv0 = a.ty_var(0);
        let ops = if i % 2 == 0 {
            let x = a.mk_fvar(i as u32, tv0);
            vec![
                ProofOp::Refl(x),
                ProofOp::InstType {
                    subst: vec![(0, u32_t), (0, ind_t)],
                    thm: 0,
                },
            ]
        } else {
            let p = a.mk_fvar(i as u32, b);
            let tr = a.mk_true();
            let fl = a.mk_false();
            vec![
                ProofOp::Refl(p),
                ProofOp::InstTerm {
                    subst: vec![(i as u32, b, tr), (i as u32, b, fl)],
                    thm: 0,
                },
            ]
        };
        cb.push_single(format!("err_dup_subst_{i}"), &a, &ops, false);
    }

    // 5p. UnknownType, TypeArityMismatch, UnknownConst, ConstTypeArityMismatch (20 cases)
    for i in 0..20usize {
        let mut a = HolArena::new();
        let b = a.ty_bool();
        let ops = match i % 4 {
            0 => {
                let bad_ty = a.ty_app(400 + i as u32, vec![]);
                let v = a.mk_fvar(0, bad_ty);
                vec![ProofOp::Refl(v)]
            }
            1 => {
                let bad_ty = if i % 8 == 1 {
                    a.ty_app(TY_BOOL, vec![b])
                } else {
                    a.ty_app(TY_FUN, vec![b])
                };
                let v = a.mk_fvar(i as u32, bad_ty);
                vec![ProofOp::Refl(v)]
            }
            2 => {
                let bad_c = a.mk_const(4000 + i as u32, vec![]);
                vec![ProofOp::Refl(bad_c)]
            }
            _ => {
                let t = a.ty_var(i as u16);
                let bad_c = match i % 12 {
                    3 => a.mk_const(CONST_EQ, vec![t, b]),
                    7 => a.mk_const(CONST_CHOICE, vec![t, b]),
                    _ => a.mk_const(CONST_EVAL_WASM, vec![t]),
                };
                vec![ProofOp::Refl(bad_c)]
            }
        };
        cb.push_single(format!("err_unknown_or_arity_{i}"), &a, &ops, false);
    }

    // 5q. UnknownThm, UnknownWasmModule, WasmParse (15 cases)
    for i in 0..15usize {
        let a = HolArena::new();
        let h = sha256(&(0xdead_0000u32 + i as u32).to_le_bytes());
        match i % 3 {
            0 => cb.push_single(format!("err_unknown_thm_{i}"), &a, &[ProofOp::RefThm(h)], false),
            1 => cb.push_single(
                format!("err_unknown_mod_{i}"),
                &a,
                &[ProofOp::WasmEval {
                    wasm_hash: h,
                    input_bytes: vec![],
                    fuel: 10,
                }],
                false,
            ),
            _ => {
                // Corrupt wasm header registered under its hash -> WasmParse
                let mut bad_wasm = b"NOPE\x01\0\0\0".to_vec();
                bad_wasm.push(i as u8);
                let bh = sha256(&bad_wasm);
                cb.push_with_mods(
                    format!("err_wasm_parse_{i}"),
                    vec![(bh, bad_wasm)],
                    &a,
                    &[ProofOp::WasmEval {
                        wasm_hash: bh,
                        input_bytes: vec![],
                        fuel: 10,
                    }],
                    false,
                );
            }
        }
    }

    // 5r. Malformed .holb codec cases (10 cases)
    {
        let mut a = HolArena::new();
        let tr = a.mk_true();
        let valid = encode_holb(&a, &[ProofOp::Refl(tr)]).unwrap();
        let malformed_list: Vec<(&str, Vec<u8>)> = vec![
            ("bad_magic", b"NOPE\x01\0\0\0".to_vec()),
            ("bad_version", b"HOLW\x02\0\0\0".to_vec()),
            ("truncated_hdr", b"HO".to_vec()),
            ("truncated_body", valid[..valid.len() - 1].to_vec()),
            ("trailing_bytes", {
                let mut v = valid.clone();
                v.push(0x99);
                v
            }),
            ("bad_ty_tag", b"HOLW\x01\x01\x7f".to_vec()),
            ("bad_tm_tag", b"HOLW\x01\x00\x01\x7f".to_vec()),
            ("bad_op_tag", b"HOLW\x01\x00\x00\x01\x7f".to_vec()),
            ("pool_oob_tm", b"HOLW\x01\x00\x00\x01\x00\x05".to_vec()),
            ("bad_axiom_tag", b"HOLW\x01\x00\x00\x01\x0c\x63".to_vec()),
        ];
        for (name, bytes) in malformed_list {
            cb.push_raw(format!("err_holb_{name}"), vec![], vec![bytes], vec![false]);
        }
    }

    assert!(
        cb.len() >= 1000,
        "expected 1000+ conformance cases, got {}",
        cb.len()
    );
    cb.cases
}

#[test]
fn hol_proof_step_differential_conformance_1000_plus() {
    let cli = ensure_hol_conformance_cli();
    let cases = generate_conformance_cases();
    assert!(
        cases.len() >= 1000,
        "expected >= 1000 cases, got {}",
        cases.len()
    );

    let lean_lines = run_lean_batch(&cli, &cases);
    let (accepted, rejected) =
        compare_batch(&cases, &lean_lines).expect("Lean vs Rust HOL conformance mismatch");

    println!(
        "HOL differential conformance passed: {} total cases ({} accepted, {} rejected)",
        cases.len(),
        accepted,
        rejected
    );
    assert!(accepted >= 750, "expected >= 750 accepted cases, got {accepted}");
    assert!(rejected >= 300, "expected >= 300 rejected cases, got {rejected}");
}

#[test]
fn negative_differential_catches_concl_mutation_and_verdict_flip() {
    let cli = ensure_hol_conformance_cli();

    // 1. Positive case (HolInfinity)
    let a = HolArena::new();
    let inf_holb = encode_holb(
        &a,
        &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolInfinity)],
    )
    .unwrap();
    let pos_case = HolCase {
        label: "neg_sanity_infinity".into(),
        modules: vec![],
        proofs: vec![inf_holb],
        expect_ok: vec![true],
    };

    let mut a2 = HolArena::new();
    let x_ind = a2.mk_fvar(0, a2.ty_ind());
    let err_holb = encode_holb(&a2, &[ProofOp::Assume(x_ind)]).unwrap();
    let neg_case = HolCase {
        label: "neg_sanity_not_bool".into(),
        modules: vec![],
        proofs: vec![err_holb],
        expect_ok: vec![false],
    };

    let cases = vec![pos_case, neg_case];
    let lean_lines = run_lean_batch(&cli, &cases);
    compare_batch(&cases, &lean_lines).expect("baseline pair must match");

    // Mutate conclusion hex in Lean response -> comparator MUST fail
    let parts: Vec<&str> = lean_lines[0].split(' ').collect();
    assert_eq!(parts.len(), 3);
    let mut mutated_concl = lean_lines.clone();
    let mut hex_bytes: Vec<u8> = parts[1].as_bytes().to_vec();
    hex_bytes[0] = if hex_bytes[0] == b'0' { b'1' } else { b'0' };
    mutated_concl[0] = format!(
        "OK {} {}",
        String::from_utf8(hex_bytes).unwrap(),
        parts[2]
    );
    assert!(
        compare_batch(&cases, &mutated_concl).is_err(),
        "mutated conclusion must fail differential comparator"
    );

    // Mutate axiom bitmask in Lean response -> comparator MUST fail
    let mut mutated_mask = lean_lines.clone();
    let wrong_mask = parts[2].parse::<u32>().unwrap() ^ AxiomSet::HOL_ETA.0;
    mutated_mask[0] = format!("OK {} {wrong_mask}", parts[1]);
    assert!(
        compare_batch(&cases, &mutated_mask).is_err(),
        "mutated axiom bitmask must fail differential comparator"
    );

    // Flip OK -> ERR -> comparator MUST fail
    let mut flipped_ok = lean_lines.clone();
    flipped_ok[0] = "ERR NotBool".to_string();
    assert!(
        compare_batch(&cases, &flipped_ok).is_err(),
        "flipped OK->ERR must fail differential comparator"
    );

    // Flip ERR -> OK -> comparator MUST fail
    let mut flipped_err = lean_lines.clone();
    flipped_err[1] = "OK 00 0".to_string();
    assert!(
        compare_batch(&cases, &flipped_err).is_err(),
        "flipped ERR->OK must fail differential comparator"
    );

    // Wrong error tag -> comparator MUST fail
    let mut wrong_err_tag = lean_lines.clone();
    wrong_err_tag[1] = "ERR TypeMismatch".to_string();
    assert!(
        compare_batch(&cases, &wrong_err_tag).is_err(),
        "mismatched error tag must fail differential comparator"
    );
}
