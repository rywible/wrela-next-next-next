#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use holw_core::core::{Core, CoreError};
use holw_core::hol::{
    AxiomSet, FoundationalAxiomKind, HolArena, HolError, Kernel, ProofOp, TermKind,
    CONST_EQ, CONST_EVAL_WASM, MAX_AST_DEPTH, TY_BOOL, TY_FUN,
};
use holw_core::holb::{
    decode_holb, encode_holb, encode_term_canonical, hash_thm_concl, HOLB_MAGIC, HOLB_VERSION,
};
use holw_core::relation::{Relationship, ScoreRecord};
use holw_core::sha256::{sha256, to_hex, Hash, Sha256};
use holw_core::wasm::{
    eval_export, eval_module_bytes, parse_det_wasm, ParseError, Trap, Val, VmOutcome,
    DEFAULT_MAX_MEM_PAGES,
};
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind, WasmBridgeAxiomKind};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("holw_tcb_audit_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }
    fn u8(&mut self) -> u8 {
        self.next() as u8
    }
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn wasm_header() -> Vec<u8> {
    b"\0asm\x01\0\0\0".to_vec()
}

fn wat_to_wasm(wat: &str) -> Vec<u8> {
    let dir = temp_dir("wat");
    let wat_path = dir.join("m.wat");
    let wasm_path = dir.join("m.wasm");
    fs::write(&wat_path, wat).expect("write wat");
    let out = Command::new("wat2wasm")
        .arg(&wat_path)
        .arg("-o")
        .arg(&wasm_path)
        .output()
        .expect("invoke wat2wasm");
    assert!(
        out.status.success(),
        "wat2wasm failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = fs::read(&wasm_path).expect("read wasm");
    let _ = fs::remove_dir_all(&dir);
    bytes
}

fn build_seed_holbs() -> Vec<Vec<u8>> {
    let mut seeds = Vec::new();
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let tr = a.mk_true();
    seeds.push(encode_holb(&a, &[ProofOp::Refl(tr)]).unwrap());
    seeds.push(encode_holb(&a, &[ProofOp::DefConst { id: 900, ty_arity: 0, rhs: tr }]).unwrap());
    let p = a.mk_fvar(0, b);
    seeds.push(
        encode_holb(&a, &[ProofOp::Assume(p), ProofOp::Assume(p), ProofOp::DeductAntisym(0, 1)])
            .unwrap(),
    );
    let bv0 = a.mk_bvar(0, b);
    let lam = a.mk_abs(b, bv0);
    seeds.push(encode_holb(&a, &[ProofOp::Beta { abs: lam, arg: tr }]).unwrap());
    seeds.push(
        encode_holb(
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Add),
            ))],
        )
        .unwrap(),
    );
    seeds.push(
        encode_holb(&a, &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolInfinity)])
            .unwrap(),
    );
    seeds.push(
        encode_holb(
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(
                WasmBridgeAxiomKind::OkIsOk,
            ))],
        )
        .unwrap(),
    );
    seeds.push(
        encode_holb(
            &a,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::WasmBridge(
                WasmBridgeAxiomKind::OkNeqOof,
            ))],
        )
        .unwrap(),
    );
    seeds.push(
        encode_holb(
            &a,
            &[ProofOp::WasmBridge {
                module_hash: [0x11; 32],
                fuel: 11,
            }],
        )
        .unwrap(),
    );
    seeds
}

fn build_seed_wasms() -> Vec<Vec<u8>> {
    vec![
        wat_to_wasm(r#"(module (func (export "check") (param i32) (result i32) (i32.add (local.get 0) (i32.const 1))))"#),
        wat_to_wasm(
            r#"(module
              (memory (export "mem") 1 2)
              (data (i32.const 0) "\01\02\03\04")
              (func (export "check") (param i32) (result i32)
                (memory.fill (i32.const 16) (i32.const 7) (i32.const 4))
                (memory.copy (i32.const 20) (i32.const 16) (i32.const 4))
                (i32.load (i32.const 20))))"#,
        ),
        wat_to_wasm(
            r#"(module
              (type $t (func (param i32) (result i32)))
              (table 2 funcref)
              (elem (i32.const 0) $f0 $f1)
              (func $f0 (type $t) (i32.add (local.get 0) (i32.const 10)))
              (func $f1 (type $t) (i32.mul (local.get 0) (i32.const 3)))
              (func (export "check") (param i32) (result i32)
                (call_indirect (type $t) (local.get 0) (i32.and (local.get 0) (i32.const 1)))))"#,
        ),
        wat_to_wasm(
            r#"(module
              (func (export "check") (param i32) (result i32)
                (i32x4.extract_lane 0 (i32x4.add (i32x4.splat (local.get 0)) (v128.const i32x4 1 2 3 4)))))"#,
        ),
    ]
}

fn mutate_bytes(rng: &mut Rng, seeds: &[Vec<u8>], out: &mut Vec<u8>) {
    out.clear();
    match rng.usize(6) {
        0 => {
            let len = rng.usize(96);
            for _ in 0..len {
                out.push(rng.u8());
            }
        }
        1 => {
            let s = &seeds[rng.usize(seeds.len())];
            let cut = rng.usize(s.len() + 1);
            out.extend_from_slice(&s[..cut]);
        }
        2 => {
            let s = &seeds[rng.usize(seeds.len())];
            out.extend_from_slice(s);
            let flips = 1 + rng.usize(6);
            for _ in 0..flips {
                if !out.is_empty() {
                    let i = rng.usize(out.len());
                    out[i] ^= 1u8 << rng.usize(8);
                }
            }
        }
        3 => {
            let s = &seeds[rng.usize(seeds.len())];
            out.extend_from_slice(s);
            let extra = 1 + rng.usize(16);
            for _ in 0..extra {
                out.push(rng.u8());
            }
        }
        4 => {
            let a = &seeds[rng.usize(seeds.len())];
            let b = &seeds[rng.usize(seeds.len())];
            let ca = rng.usize(a.len() + 1);
            let cb = rng.usize(b.len() + 1);
            out.extend_from_slice(&a[..ca]);
            out.extend_from_slice(&b[cb..]);
        }
        _ => {
            let s = &seeds[rng.usize(seeds.len())];
            out.extend_from_slice(s);
            if !out.is_empty() {
                let i = rng.usize(out.len());
                out[i] = match rng.usize(5) {
                    0 => 0x00,
                    1 => 0x7f,
                    2 => 0x80,
                    3 => 0xfe,
                    _ => 0xff,
                };
            }
        }
    }
}

#[test]
fn deterministic_fuzz_120k_mutated_holb_and_wasm_zero_panics() {
    const HOLB_CASES: usize = 60_000;
    const WASM_CASES: usize = 60_000;

    let mut rng = Rng(0x5052_3233_5443_4221);
    let holb_seeds = build_seed_holbs();
    let wasm_seeds = build_seed_wasms();
    let mut buf = Vec::with_capacity(256);

    let mut holb_ok = 0usize;
    let mut holb_err = 0usize;
    let mut kernel = Kernel::new();
    for _ in 0..HOLB_CASES {
        mutate_bytes(&mut rng, &holb_seeds, &mut buf);
        let pre_ty = kernel.arena().types.len();
        let pre_tm = kernel.arena().terms.len();
        match kernel.verify_holb(&buf) {
            Ok(_) => holb_ok += 1,
            Err(_) => {
                holb_err += 1;
                assert_eq!(kernel.arena().types.len(), pre_ty, "failed verify_holb leaked types");
                assert_eq!(kernel.arena().terms.len(), pre_tm, "failed verify_holb leaked terms");
            }
        }
        if holb_ok > 200 {
            kernel = Kernel::new();
            holb_ok = 0;
        }
    }
    assert!(holb_err > 50_000, "expected mostly invalid mutated .holb inputs");

    let mut wasm_parsed = 0usize;
    let mut wasm_err = 0usize;
    let inp = 42u32.to_le_bytes();
    for _ in 0..WASM_CASES {
        mutate_bytes(&mut rng, &wasm_seeds, &mut buf);
        match parse_det_wasm(&buf) {
            Ok(m) => {
                wasm_parsed += 1;
                let _ = eval_module_bytes(&m, &inp, 256);
            }
            Err(_) => wasm_err += 1,
        }
    }
    assert!(wasm_parsed > 0 && wasm_err > 50_000);
    assert_eq!(HOLB_CASES + WASM_CASES, 120_000);
}

#[test]
fn canonical_hash_injectivity_and_non_collision() {
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let u32_ty = a.ty_u32();
    let u64_ty = a.ty_u64();
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let bb = a.ty_fun(b, b);
    let b_u32 = a.ty_fun(b, u32_ty);
    let custom0 = a.ty_app(99, vec![]);
    let custom1 = a.ty_app(99, vec![b]);
    let custom2 = a.ty_app(99, vec![b, u32_ty]);
    let custom2_swapped = a.ty_app(99, vec![u32_ty, b]);

    let mut terms = Vec::new();
    for ty in [b, u32_ty, u64_ty, tv0, tv1, bb, b_u32, custom0, custom1, custom2, custom2_swapped] {
        let bv0 = a.mk_bvar(0, ty);
        terms.push(bv0);
        terms.push(a.mk_bvar(1, ty));
        terms.push(a.mk_fvar(0, ty));
        terms.push(a.mk_fvar(1, ty));
        terms.push(a.mk_abs(ty, bv0));
    }
    terms.push(a.mk_const(10, vec![]));
    terms.push(a.mk_const(10, vec![b]));
    terms.push(a.mk_const(10, vec![b, u32_ty]));
    terms.push(a.mk_const(11, vec![]));
    let x = a.mk_fvar(0, b);
    let y = a.mk_fvar(1, b);
    let z = a.mk_fvar(2, b);
    let xy = a.mk_app(x, y);
    let yz = a.mk_app(y, z);
    terms.push(a.mk_app(xy, z));
    terms.push(a.mk_app(x, yz));
    terms.push(a.intern_term(TermKind::HashLit([0u8; 32])));
    terms.push(a.intern_term(TermKind::HashLit([1u8; 32])));
    terms.push(a.intern_bytes(b""));
    terms.push(a.intern_bytes(b"a"));
    terms.push(a.intern_bytes(b"ab"));
    terms.push(a.intern_bytes(b"\0"));
    terms.push(a.intern_term(TermKind::U32Lit(0)));
    terms.push(a.intern_term(TermKind::U32Lit(1)));
    terms.push(a.intern_term(TermKind::U64Lit(0)));
    terms.push(a.intern_term(TermKind::U64Lit(1)));
    terms.push(a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(None))));
    terms.push(a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(0))))));
    terms.push(a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I64(0))))));
    terms.push(a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::V128([0; 16]))))));
    terms.push(a.intern_term(TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::V128([1; 16]))))));
    for trap in [
        Trap::Unreachable,
        Trap::OutOfFuel,
        Trap::StackUnderflow,
        Trap::TypeMismatch,
        Trap::BadLocal,
        Trap::BadGlobal,
        Trap::BadFunc,
        Trap::BadIndirectCall,
        Trap::OutOfBounds,
        Trap::DivByZero,
        Trap::IntOverflow,
        Trap::CallDepthExceeded,
    ] {
        terms.push(a.intern_term(TermKind::OutcomeLit(VmOutcome::Trap(trap))));
    }

    let mut seen_canon: HashSet<Vec<u8>> = HashSet::new();
    let mut seen_hashes: HashSet<Hash> = HashSet::new();
    for &t in &terms {
        let canon = encode_term_canonical(&a, t).expect("canonical encode");
        assert!(seen_canon.insert(canon.clone()), "canonical encoding collision!");
        let h = hash_thm_concl(&a, t).expect("hash_thm_concl");
        assert!(seen_hashes.insert(h), "hash_thm_concl collision!");
        let mut expected_buf = b"HOLW-THM-V1\0".to_vec();
        expected_buf.extend_from_slice(&canon);
        assert_eq!(h, sha256(&expected_buf), "streaming hash_thm_concl must match reference");
    }
    assert!(seen_hashes.len() >= 80);
}

fn build_type_dag_bomb_holb(levels: u32) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(HOLB_MAGIC);
    out.push(HOLB_VERSION);
    push_u32_leb(&mut out, levels + 1);
    // ty[0] = TY_BOOL
    out.push(1);
    push_u32_leb(&mut out, TY_BOOL);
    push_u32_leb(&mut out, 0);
    // ty[k] = TY_FUN(ty[k-1], ty[k-1])
    for k in 1..=levels {
        out.push(1);
        push_u32_leb(&mut out, TY_FUN);
        push_u32_leb(&mut out, 2);
        push_u32_leb(&mut out, k - 1);
        push_u32_leb(&mut out, k - 1);
    }
    // 1 term: FVar(0, ty[levels])
    push_u32_leb(&mut out, 1);
    out.push(1);
    push_u32_leb(&mut out, 0);
    push_u32_leb(&mut out, levels);
    // 1 op: Refl(tm[0])
    push_u32_leb(&mut out, 1);
    out.push(0);
    push_u32_leb(&mut out, 0);
    out
}

#[test]
fn dos_dag_bombs_deep_chains_and_alloc_amplification_rejected() {
    // 1. 180-byte 35-level type DAG bomb rejected cleanly by hash_thm_concl size cap
    let bomb = build_type_dag_bomb_holb(35);
    assert!(bomb.len() < 250, "expected tiny bomb, got {} bytes", bomb.len());
    let mut k = Kernel::new();
    let err = k.verify_holb(&bomb).expect_err("type DAG bomb must be rejected");
    assert!(matches!(err, HolError::InvalidHolb(_)), "unexpected err: {err:?}");
    assert_eq!(k.arena().types.len(), Kernel::new().arena().types.len());
    assert_eq!(k.arena().terms.len(), Kernel::new().arena().terms.len());

    // 2. 40-level closed binary DAG under an outer Abs binder (must NOT hang 2^40 in typecheck)
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let bb = arena.ty_fun(b, b);
    let bbb = arena.ty_fun(b, bb);
    let g = arena.mk_fvar(0, bbb);
    let mut cur = arena.mk_true();
    for _ in 0..40 {
        let g_cur = arena.mk_app(g, cur);
        cur = arena.mk_app(g_cur, cur);
    }
    let wrapped = arena.mk_abs(b, cur);
    assert_eq!(arena.type_of_mut(wrapped), Ok(arena.ty_fun(b, b)));

    // 3. 40-level OPEN BVar binary DAG under an outer Abs binder (memoized, must NOT hang 2^40)
    let mut cur_open = arena.mk_bvar(0, b);
    for _ in 0..40 {
        let g_cur = arena.mk_app(g, cur_open);
        cur_open = arena.mk_app(g_cur, cur_open);
    }
    let wrapped_open = arena.mk_abs(b, cur_open);
    assert_eq!(arena.type_of_mut(wrapped_open), Ok(arena.ty_fun(b, b)));

    // 4. Deep chain exceeding MAX_AST_DEPTH rejected during decode_holb without stack overflow
    let deep_n = u32::from(MAX_AST_DEPTH) + 20;
    let mut deep_holb = Vec::new();
    deep_holb.extend_from_slice(HOLB_MAGIC);
    deep_holb.push(HOLB_VERSION);
    push_u32_leb(&mut deep_holb, deep_n + 1);
    deep_holb.push(1);
    push_u32_leb(&mut deep_holb, TY_BOOL);
    push_u32_leb(&mut deep_holb, 0);
    for i in 1..=deep_n {
        deep_holb.push(1);
        push_u32_leb(&mut deep_holb, TY_FUN);
        push_u32_leb(&mut deep_holb, 2);
        push_u32_leb(&mut deep_holb, i - 1);
        push_u32_leb(&mut deep_holb, 0);
    }
    push_u32_leb(&mut deep_holb, 0);
    push_u32_leb(&mut deep_holb, 0);
    let mut tmp_arena = HolArena::new();
    assert!(matches!(decode_holb(&mut tmp_arena, &deep_holb), Err(HolError::InvalidHolb(_))));

    // 5. Forged op count allocation amplification (claims 500_000 ops > MAX_HOLB_OPS)
    let mut amp = Vec::new();
    amp.extend_from_slice(HOLB_MAGIC);
    amp.push(HOLB_VERSION);
    push_u32_leb(&mut amp, 0);
    push_u32_leb(&mut amp, 0);
    push_u32_leb(&mut amp, 500_000);
    amp.resize(amp.len() + 500_000, 0);
    assert!(matches!(decode_holb(&mut tmp_arena, &amp), Err(HolError::InvalidHolb(_))));
}

#[test]
fn rollback_completeness_on_every_error_site_including_hash_thm_concl() {
    let mut k = Kernel::new();
    let pre_ty = k.arena().types.len();
    let pre_tm = k.arena().terms.len();

    // 1. DefConst + DefType followed by hash_thm_concl failure (35-level type DAG) MUST roll back EVERYTHING!
    let mut a = HolArena::new();
    let b = a.ty_bool();
    let tr = a.mk_true();
    let bv0 = a.mk_bvar(0, b);
    let pred_body = a.mk_eq_typed(b, bv0, bv0);
    let pred = a.mk_abs(b, pred_body);
    let p_tr = a.mk_app(pred, tr);
    let eq_b = a.mk_const(CONST_EQ, vec![b]);

    let mut dag_ty = b;
    for _ in 0..35 {
        dag_ty = a.ty_fun(dag_ty, dag_ty);
    }
    let bomb_var = a.mk_fvar(77, dag_ty);

    let ops = vec![
        ProofOp::DefConst { id: 700, ty_arity: 0, rhs: tr },              // 0
        ProofOp::Beta { abs: pred, arg: tr },                             // 1
        ProofOp::Refl(eq_b),                                              // 2
        ProofOp::MkComb(2, 1),                                            // 3
        ProofOp::Refl(p_tr),                                              // 4
        ProofOp::MkComb(3, 4),                                            // 5
        ProofOp::EqMp { eq_thm: 5, p_thm: 4 },                            // 6
        ProofOp::Refl(tr),                                                // 7
        ProofOp::EqMp { eq_thm: 6, p_thm: 7 },                            // 8: |- pred tr
        ProofOp::DefType { ty_id: 70, ty_arity: 0, abs_id: 701, rep_id: 702, witness_thm: 8 }, // 9
        ProofOp::Refl(bomb_var),                                          // 10 -> hash_thm_concl FAILS!
    ];
    let holb = encode_holb(&a, &ops).unwrap();
    let err = k.verify_holb(&holb).expect_err("must fail on canonical hash limit");
    assert!(matches!(err, HolError::InvalidHolb(_)));
    assert!(!k.arena().has_const(700), "DefConst leaked after hash_thm_concl error");
    assert!(!k.arena().has_const(701), "DefType abs leaked after hash_thm_concl error");
    assert!(!k.arena().has_const(702), "DefType rep leaked after hash_thm_concl error");
    assert!(!k.arena().has_type(70), "DefType type leaked after hash_thm_concl error");
    assert!(k.rep_abs_thm(70).is_none(), "rep_abs_thm leaked after hash_thm_concl error");
    assert!(k.const_def(700).is_none(), "const_def leaked after hash_thm_concl error");
    assert_eq!(k.arena().types.len(), pre_ty, "types leaked on rollback");
    assert_eq!(k.arena().terms.len(), pre_tm, "terms leaked on rollback");

    // Confirm the same DefConst + DefType succeeds cleanly afterward!
    let good_holb = encode_holb(&a, &ops[..10]).unwrap();
    let (h, _) = k.verify_holb(&good_holb).expect("DefConst + DefType must succeed after rollback");
    assert!(k.arena().has_const(700));
    assert!(k.arena().has_type(70));
    assert!(k.get_thm(&h).is_some());

    // 2. Core::admit transactional rollback on UnboundRelationship (in-memory, no disk rebuild!)
    let mut core = Core::in_memory();
    let mod_h = core.put_wasm(&wat_to_wasm(r#"(module (func (export "check") (result i32) (i32.const 1)))"#)).unwrap();
    let pre_c_ty = core.kernel().arena().types.len();
    let pre_c_tm = core.kernel().arena().terms.len();
    let err = core
        .admit(&good_holb, Relationship::ResourceBound { module_hash: mod_h, max_fuel: 10 })
        .expect_err("DefType is not a ResourceBound");
    assert!(matches!(err, CoreError::UnboundRelationship(_)));
    assert!(!core.kernel().arena().has_const(700));
    assert!(!core.kernel().arena().has_type(70));
    assert!(core.kernel().const_def(700).is_none());
    assert!(core.kernel().rep_abs_thm(70).is_none());
    assert!(core.kernel().get_thm(&h).is_none());
    assert_eq!(core.kernel().arena().types.len(), pre_c_ty);
    assert_eq!(core.kernel().arena().terms.len(), pre_c_tm);

    // Admitting as Theorem now succeeds!
    let e = core.admit(&good_holb, Relationship::Theorem).expect("admit after rollback");
    assert_eq!(e.thm_hash, h);
    assert!(core.kernel().const_def(700).is_some(), "mid-proof DefConst must be tracked in const_defs");
}

#[test]
fn equivalent_rejects_shared_out_of_fuel_traps_and_entries_by_thm_tracks_all() {
    let mut core = Core::in_memory();
    // Two completely different modules that both take >1 step (so both trap OutOfFuel at fuel=1)
    let m1 = core
        .put_wasm(&wat_to_wasm(
            r#"(module (func (export "check") (param i32) (result i32) (i32.add (local.get 0) (i32.const 1))))"#,
        ))
        .unwrap();
    let m2 = core
        .put_wasm(&wat_to_wasm(
            r#"(module (func (export "check") (param i32) (result i32) (i32.sub (local.get 0) (i32.const 99))))"#,
        ))
        .unwrap();
    let inp = 5u32.to_le_bytes();
    let fuel = 1u64;

    let mut arena = HolArena::new();
    let to = arena.ty_outcome();
    let eq_o = arena.mk_const(CONST_EQ, vec![to]);
    let ev = arena.mk_const(CONST_EVAL_WASM, vec![]);
    let h2 = arena.intern_term(TermKind::HashLit(m2));
    let bi = arena.intern_bytes(&inp);
    let fl = arena.intern_term(TermKind::U64Lit(fuel));
    let a1 = arena.mk_app(ev, h2);
    let a2 = arena.mk_app(a1, bi);
    let eval2 = arena.mk_app(a2, fl);
    let ops = vec![
        ProofOp::WasmEval { wasm_hash: m1, input_bytes: inp.to_vec(), fuel }, // 0: eval(m1, inp, 1) = Trap(OutOfFuel)
        ProofOp::WasmEval { wasm_hash: m2, input_bytes: inp.to_vec(), fuel }, // 1: eval(m2, inp, 1) = Trap(OutOfFuel)
        ProofOp::Refl(eq_o),                                                  // 2
        ProofOp::MkComb(2, 1),                                                // 3
        ProofOp::Refl(eval2),                                                 // 4
        ProofOp::MkComb(3, 4),                                                // 5
        ProofOp::EqMp { eq_thm: 5, p_thm: 4 },                                // 6: Trap(OutOfFuel) = eval(m2, inp, 1)
        ProofOp::Trans(0, 6),                                                 // 7: eval(m1, inp, 1) = eval(m2, inp, 1)
    ];
    let holb = encode_holb(&arena, &ops).unwrap();
    let err = core
        .admit(&holb, Relationship::Equivalent { lhs_hash: m1, rhs_hash: m2 })
        .expect_err("shared OutOfFuel at fuel=1 must NOT be admitted as Equivalent");
    assert!(matches!(err, CoreError::UnboundRelationship(_)));

    // Multi-relationship lookup via entries_by_thm
    let rb_holb = encode_holb(
        &HolArena::new(),
        &[ProofOp::WasmEval { wasm_hash: m1, input_bytes: inp.to_vec(), fuel: 100 }],
    )
    .unwrap();
    let e1 = core.admit(&rb_holb, Relationship::Theorem).unwrap();
    let e2 = core
        .admit(&rb_holb, Relationship::ResourceBound { module_hash: m1, max_fuel: 100 })
        .unwrap();
    assert_eq!(e1.thm_hash, e2.thm_hash);
    assert_eq!(core.entries_by_thm(&e1.thm_hash).len(), 2);
}

#[test]
fn det_wasm_adversarial_stack_underflow_oom_dups_and_leb128_call_indirect() {
    // 1. Cross-frame stack underflow exploit: caller pushes 999, callee runs `drop; i32.const 7; end`
    let mut cross_frame = wasm_header();
    push_section(&mut cross_frame, 1, &[2, 0x60, 0, 1, 0x7f, 0x60, 0, 0]);
    push_section(&mut cross_frame, 3, &[2, 0, 1]);
    push_section(&mut cross_frame, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    // func 0: i32.const 999; call 1; end
    let body0 = [0u8, 0x41, 0xe7, 0x07, 0x10, 0x01, 0x0b];
    // func 1: drop; i32.const 7; end
    let body1 = [0u8, 0x1a, 0x41, 0x07, 0x0b];
    let mut code = vec![2];
    code.push(body0.len() as u8);
    code.extend_from_slice(&body0);
    code.push(body1.len() as u8);
    code.extend_from_slice(&body1);
    push_section(&mut cross_frame, 10, &code);
    let m = parse_det_wasm(&cross_frame).expect("parse cross-frame underflow");
    assert_eq!(eval_module_bytes(&m, &[], 1000).outcome, VmOutcome::Trap(Trap::StackUnderflow));

    // 2. Cross-block stack underflow exploit: i32.const 999; block; drop; i32.const 7; end; end
    let mut cross_block = wasm_header();
    push_section(&mut cross_block, 1, &[1, 0x60, 0, 1, 0x7f]);
    push_section(&mut cross_block, 3, &[1, 0]);
    push_section(&mut cross_block, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    let bbody = [0u8, 0x41, 0xe7, 0x07, 0x02, 0x40, 0x1a, 0x41, 0x07, 0x0b, 0x0b];
    let mut bcode = vec![1, bbody.len() as u8];
    bcode.extend_from_slice(&bbody);
    push_section(&mut cross_block, 10, &bcode);
    let mb = parse_det_wasm(&cross_block).expect("parse cross-block underflow");
    assert_eq!(eval_module_bytes(&mb, &[], 1000).outcome, VmOutcome::Trap(Trap::StackUnderflow));

    // 3. Operand stack growth exceeding MAX_STACK_HEIGHT (65_536) traps cleanly BEFORE MAX_CALL_DEPTH (256)
    // Each recursive call pushes 320 i32.const values (205 frames * 320 = 65_600 > 65_536, while 205 < 256).
    let mut stack_oom_wasm = wasm_header();
    push_section(&mut stack_oom_wasm, 1, &[1, 0x60, 0, 0]);
    push_section(&mut stack_oom_wasm, 3, &[1, 0]);
    push_section(&mut stack_oom_wasm, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 0]);
    let mut sbody = vec![0u8];
    for _ in 0..320 {
        sbody.push(0x41);
        sbody.push(0x01);
    }
    sbody.extend_from_slice(&[0x10, 0x00, 0x0b]); // call 0; end
    let mut scode = vec![1];
    push_u32_leb(&mut scode, sbody.len() as u32);
    scode.extend_from_slice(&sbody);
    push_section(&mut stack_oom_wasm, 10, &scode);
    let m_oom = parse_det_wasm(&stack_oom_wasm).expect("parse stack bomb");
    let r_oom = eval_module_bytes(&m_oom, &[], 500_000);
    assert_eq!(r_oom.outcome, VmOutcome::Trap(Trap::CallDepthExceeded));
    assert!(r_oom.fuel_used < 70_000, "expected MAX_STACK_HEIGHT trap around 66k fuel, got {}", r_oom.fuel_used);

    // 4. Control nesting > MAX_CTRL_DEPTH rejected cleanly
    let mut deep_wasm = wasm_header();
    push_section(&mut deep_wasm, 1, &[1, 0x60, 0, 0]);
    push_section(&mut deep_wasm, 3, &[1, 0]);
    let mut dbody = vec![0u8];
    for _ in 0..1050 {
        dbody.push(0x02);
        dbody.push(0x40);
    }
    dbody.resize(dbody.len() + 1051, 0x0b);
    let mut dcode = vec![1];
    push_u32_leb(&mut dcode, dbody.len() as u32);
    dcode.extend_from_slice(&dbody);
    push_section(&mut deep_wasm, 10, &dcode);
    assert_eq!(
        parse_det_wasm(&deep_wasm).unwrap_err(),
        ParseError::BadModule("control nesting too deep")
    );

    // 5. Parser total locals amplification rejected cleanly (300 funcs x 4096 locals > 1_048_576)
    let mut amp_wasm = wasm_header();
    push_section(&mut amp_wasm, 1, &[1, 0x60, 0, 0]);
    let mut fsec = Vec::new();
    push_u32_leb(&mut fsec, 300);
    fsec.resize(fsec.len() + 300, 0);
    push_section(&mut amp_wasm, 3, &fsec);
    let one_body = [0x01u8, 0x80, 0x20, 0x7f, 0x0b]; // 1 decl of 4096 i32 locals + end
    let mut csec = Vec::new();
    push_u32_leb(&mut csec, 300);
    for _ in 0..300 {
        push_u32_leb(&mut csec, one_body.len() as u32);
        csec.extend_from_slice(&one_body);
    }
    push_section(&mut amp_wasm, 10, &csec);
    assert_eq!(
        parse_det_wasm(&amp_wasm).unwrap_err(),
        ParseError::BadModule("too many total locals")
    );

    // 6. Duplicate export names rejected
    let mut dup_exp = wasm_header();
    push_section(&mut dup_exp, 1, &[1, 0x60, 0, 0]);
    push_section(&mut dup_exp, 3, &[1, 0]);
    push_section(&mut dup_exp, 7, &[2, 1, b'f', 0, 0, 1, b'f', 0, 0]);
    push_section(&mut dup_exp, 10, &[1, 2, 0, 0x0b]);
    assert_eq!(
        parse_det_wasm(&dup_exp).unwrap_err(),
        ParseError::BadModule("duplicate export name")
    );

    // 7. call_indirect with 5-byte relocatable LEB128 table_idx=0 (as emitted by wasm-ld) accepted!
    let mut reloc_ci = wasm_header();
    push_section(&mut reloc_ci, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    push_section(&mut reloc_ci, 3, &[2, 0, 0]);
    push_section(&mut reloc_ci, 4, &[1, 0x70, 0x00, 1]);
    push_section(&mut reloc_ci, 7, &[1, 5, b'c', b'h', b'e', b'c', b'k', 0, 1]);
    push_section(&mut reloc_ci, 9, &[1, 0, 0x41, 0, 0x0b, 1, 0]);
    // func 0: local.get 0; i32.const 42; i32.add; end
    let f0 = [0u8, 0x20, 0, 0x41, 42, 0x6a, 0x0b];
    // func 1: local.get 0; i32.const 0; call_indirect (5-byte type_idx=0, 5-byte table_idx=0); end
    let f1 = [
        0u8, 0x20, 0, 0x41, 0, 0x11, 0x80, 0x80, 0x80, 0x80, 0x00, 0x80, 0x80, 0x80, 0x80, 0x00,
        0x0b,
    ];
    let mut rcode = vec![2];
    rcode.push(f0.len() as u8);
    rcode.extend_from_slice(&f0);
    rcode.push(f1.len() as u8);
    rcode.extend_from_slice(&f1);
    push_section(&mut reloc_ci, 10, &rcode);
    let m_ci = parse_det_wasm(&reloc_ci).expect("relocatable 5-byte LEB128 call_indirect must parse");
    assert_eq!(
        eval_export(&m_ci, "check", &[Val::I32(8)], None, 1000).outcome,
        VmOutcome::Ok(Some(Val::I32(50)))
    );
}

#[test]
fn prelock_rustc_nostd_wasm32_integer_strategy_with_call_indirect_and_4mib_cap() {
    // Compile a real no_std integer-only Rust strategy using indirect function pointer table
    // (emitting 5-byte LEB128 call_indirect), match/br_table, and bulk slice copy.
    let dir = temp_dir("rustc_wasm32");
    let src = dir.join("strategy.rs");
    let wasm_compact = dir.join("strategy_compact.wasm");
    let wasm_default = dir.join("strategy_default.wasm");

    let code = r#"
#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[inline(never)]
fn step_add(x: u32) -> u32 { x.wrapping_add(13) }

#[inline(never)]
fn step_xor(x: u32) -> u32 { (x ^ 0x5a5a_1234).wrapping_mul(3) }

static DISPATCH: [fn(u32) -> u32; 2] = [step_add, step_xor];
static LUT: [u8; 8] = [3, 1, 4, 1, 5, 9, 2, 6];

#[no_mangle]
pub extern "C" fn strategy_select(seed: u32) -> u32 {
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&LUT);
    let idx = (seed & 1) as usize;
    let base = DISPATCH[idx](seed);
    let extra = match seed & 3 {
        0 => buf[0] as u32,
        1 => buf[2] as u32,
        2 => buf[5] as u32,
        _ => buf[7] as u32,
    };
    base.wrapping_add(extra)
}
"#;
    fs::write(&src, code).expect("write strategy.rs");

    for (out_path, extra_args) in [
        (&wasm_compact, &["-C", "link-arg=-zstack-size=65536"][..]),
        (&wasm_default, &[][..]),
    ] {
        let mut cmd = Command::new("rustc");
        cmd.args([
            "--edition=2021",
            "--crate-type=cdylib",
            "--target=wasm32-unknown-unknown",
            "-C",
            "opt-level=2",
            "-C",
            "panic=abort",
            "-o",
        ])
        .arg(out_path)
        .args(extra_args)
        .arg(&src);
        let res = cmd.output().expect("invoke rustc --target wasm32-unknown-unknown");
        assert!(
            res.status.success(),
            "rustc wasm32 failed: {}",
            String::from_utf8_lossy(&res.stderr)
        );
        let bytes = fs::read(out_path).expect("read compiled wasm");
        let parsed = parse_det_wasm(&bytes).expect("parse_det_wasm must accept rustc no_std strategy");
        let r0 = eval_export(&parsed, "strategy_select", &[Val::I32(10)], None, 100_000);
        let r1 = eval_export(&parsed, "strategy_select", &[Val::I32(11)], None, 100_000);
        assert_eq!(r0.outcome, VmOutcome::Ok(Some(Val::I32(10u32.wrapping_add(13).wrapping_add(9)))));
        assert_eq!(
            r1.outcome,
            VmOutcome::Ok(Some(Val::I32(((11u32 ^ 0x5a5a_1234).wrapping_mul(3)).wrapping_add(6))))
        );
        assert!(
            r0.memory.len() <= (DEFAULT_MAX_MEM_PAGES as usize) * 65_536,
            "compiled strategy memory {} exceeds 4 MiB cap",
            r0.memory.len()
        );
        // Also verify full Core::put_wasm + ProofOp::WasmEval admission!
        let mut core = Core::in_memory();
        let h = core.put_wasm(&bytes).expect("Core::put_wasm accepts rustc strategy");
        let eval_holb = encode_holb(
            &HolArena::new(),
            &[ProofOp::WasmEval { wasm_hash: h, input_bytes: 10u32.to_le_bytes().to_vec(), fuel: 100_000 }],
        )
        .unwrap();
        let e = core.admit(&eval_holb, Relationship::Theorem).expect("admit WasmEval");
        assert_eq!(e.used_axioms, AxiomSet::WASM_EVAL_REFL.0);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn sha256_nist_fips_180_4_streaming_and_sha256sum_differential() {
    // Official NIST FIPS 180-4 test vectors
    let vectors: Vec<(Vec<u8>, &str)> = vec![
        (b"".to_vec(), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (b"abc".to_vec(), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".to_vec(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".to_vec(),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        ),
        (vec![b'a'; 1_000_000], "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
    ];

    for (input, expected) in &vectors {
        let got = to_hex(&sha256(input));
        assert_eq!(&got, expected, "NIST SHA-256 mismatch for len={}", input.len());
        for chunk_size in [1usize, 7, 55, 56, 63, 64, 65, 137] {
            if input.len() > 2000 && chunk_size < 64 {
                continue;
            }
            let mut h = Sha256::new();
            for chunk in input.chunks(chunk_size) {
                h.update(chunk);
            }
            assert_eq!(&to_hex(&h.finalize()), expected);
        }
    }

    // Differential check against system `sha256sum` on block boundaries (0, 55, 56, 64, 128) + multi-MiB (2.5 MiB)
    let dir = temp_dir("sha256sum");
    let mut lengths = vec![0usize, 1, 54, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 256];
    lengths.push(2_621_440); // 2.5 MiB
    for len in lengths {
        let data: Vec<u8> = (0..len).map(|i| ((i * 37 + 11) & 0xff) as u8).collect();
        let path = dir.join(format!("in_{len}.bin"));
        fs::write(&path, &data).expect("write sha256 test file");
        let out = Command::new("sha256sum").arg(&path).output().expect("invoke sha256sum");
        assert!(out.status.success());
        let sys_hex = String::from_utf8(out.stdout).unwrap();
        let sys_hex = sys_hex.split_whitespace().next().unwrap();
        assert_eq!(to_hex(&sha256(&data)), sys_hex, "sha256sum mismatch at len={len}");
        let mut st = Sha256::new();
        for c in data.chunks(4099) {
            st.update(c);
        }
        assert_eq!(to_hex(&st.finalize()), sys_hex, "streaming Sha256 mismatch at len={len}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cas_crash_truncation_corrupt_blobs_unicode_json_and_reserved_split() {
    let dir = temp_dir("cas_crash");
    let wasm = wat_to_wasm(r#"(module (func (export "check") (result i32) (i32.const 7)))"#);
    let mut core = Core::open(&dir).expect("open disk cas");
    let mh = core.put_wasm(&wasm).expect("put_wasm");
    let holb = encode_holb(
        &HolArena::new(),
        &[ProofOp::WasmEval { wasm_hash: mh, input_bytes: vec![], fuel: 100 }],
    )
    .unwrap();
    let entry = core.admit(&holb, Relationship::Theorem).expect("admit");

    // 1. Long Unicode note parses in O(n) (not O(n^2))
    let long_unicode_note = "λ∀∃→✓".repeat(12_000); // ~180 KB UTF-8
    let score = ScoreRecord {
        module_hash: mh,
        split: "unicode_perf".into(),
        solved: 1,
        total: 1,
        note: long_unicode_note.clone(),
        ..ScoreRecord::default()
    };
    core.record_score(score).expect("record unicode score");
    let scores = Core::replay(&dir).expect("replay").scores().expect("read scores");
    assert_eq!(scores.len(), 1);
    assert_eq!(scores[0].note, long_unicode_note);

    // 2. Corrupt .holb blob rejected on Core::replay
    let holb_path = dir.join("blobs").join(format!("{}.holb", to_hex(&entry.proof_hash)));
    let orig_holb = fs::read(&holb_path).unwrap();
    let mut bad_holb = orig_holb.clone();
    bad_holb[0] ^= 0xff;
    fs::write(&holb_path, &bad_holb).unwrap();
    assert!(matches!(Core::replay(&dir), Err(CoreError::HashMismatch { .. })));
    fs::write(&holb_path, &orig_holb).unwrap();

    // 3. Corrupt .wasm blob rejected on Core::replay
    let wasm_path = dir.join("blobs").join(format!("{}.wasm", to_hex(&mh)));
    let orig_wasm = fs::read(&wasm_path).unwrap();
    let mut bad_wasm = orig_wasm.clone();
    bad_wasm[0] ^= 0xff;
    fs::write(&wasm_path, &bad_wasm).unwrap();
    assert!(matches!(Core::replay(&dir), Err(CoreError::HashMismatch { .. })));
    fs::write(&wasm_path, &orig_wasm).unwrap();

    // 4. Non-canonical uppercase .wasm filename rejected on Core::replay
    let upper_path = dir.join("blobs").join(format!("{}.wasm", to_hex(&mh).to_uppercase()));
    fs::write(&upper_path, &orig_wasm).unwrap();
    assert!(matches!(Core::replay(&dir), Err(CoreError::Json(_))));
    fs::remove_file(&upper_path).unwrap();

    // 5. Truncated ledger.jsonl (missing trailing newline) rejected on Core::replay
    let ledger_path = dir.join("ledger.jsonl");
    let orig_ledger = fs::read_to_string(&ledger_path).unwrap();
    assert!(orig_ledger.ends_with('\n'));
    fs::write(&ledger_path, orig_ledger.trim_end_matches('\n')).unwrap();
    assert!(matches!(Core::replay(&dir), Err(CoreError::Json(_))));
    // Partial line appended after valid line also rejected
    fs::write(&ledger_path, format!("{orig_ledger}{{\"entry_id\":1")).unwrap();
    assert!(matches!(Core::replay(&dir), Err(CoreError::Json(_))));
    fs::write(&ledger_path, &orig_ledger).unwrap();

    // 6. Truncated scores.jsonl (missing trailing newline) rejected on Core::scores
    let scores_path = dir.join("scores.jsonl");
    let orig_scores = fs::read_to_string(&scores_path).unwrap();
    fs::write(&scores_path, orig_scores.trim_end_matches('\n')).unwrap();
    assert!(matches!(Core::replay(&dir).unwrap().scores(), Err(CoreError::Json(_))));
    fs::write(&scores_path, &orig_scores).unwrap();

    // 7. CLI `holw-core record-score --split godel_activation` rejected
    let bin = env!("CARGO_BIN_EXE_holw-core");
    let out = Command::new(bin)
        .args([
            "record-score",
            "--cas",
            dir.to_str().unwrap(),
            "--module",
            &to_hex(&mh),
            "--split",
            "godel_activation",
            "--solved",
            "10",
            "--total",
            "5",
            "--search-fuel",
            "1",
            "--cert-prod-fuel",
            "1",
            "--check-fuel",
            "1",
            "--archive-fuel",
            "0",
            "--install-fuel",
            "1",
            "--wall-ns",
            "0",
            "--note",
            "forged",
        ])
        .output()
        .expect("invoke holw-core record-score");
    assert!(!out.status.success(), "record-score must reject reserved godel_activation split");
    assert!(String::from_utf8_lossy(&out.stderr).contains("godel_activation"));

    // Clean replay still succeeds after restoring valid state!
    let final_replayed = Core::replay(&dir).expect("clean replay after restore");
    assert_eq!(final_replayed.entries().len(), 1);
    let _ = fs::remove_dir_all(&dir);
}
