use std::path::Path;
use std::process::Command;

use holw_core::core::Core;
use holw_core::hol::{AxiomSet, Kernel};
use holw_core::relation::Relationship;
use holw_core::sha256::to_hex;
use spec_compiler::{compile_file, compile_source, spec_const_id, SpecError, SPEC_CONST_BASE};

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
}

#[test]
fn compiles_eq_checker_deterministically_and_replays_zero_axioms() {
    let spec_path = repo_root().join("specs/contracts/eq_checker.rs");
    let first = compile_file(&spec_path).expect("compile eq_checker.rs");
    let second = compile_file(&spec_path).expect("second compile eq_checker.rs");

    assert_eq!(first.holb, second.holb, "holb must be byte-for-byte deterministic");
    assert_eq!(first.thm_hash, second.thm_hash);
    assert_eq!(first.format_canonical(), second.format_canonical());

    let last = first.defs.last().expect("at least one def");
    assert!(last.is_intent);
    assert_eq!(last.name, "eq_checker_spec");
    assert_eq!(last.const_id, spec_const_id("eq_checker_spec"));
    assert!(first.defs.iter().all(|d| d.const_id >= SPEC_CONST_BASE));

    let names: Vec<&str> = first.defs.iter().map(|d| d.name.as_str()).collect();
    for expected in [
        "CheckVerdict::Reject",
        "CheckVerdict::Accept",
        "PairInput::new",
        "PairInput::lhs",
        "PairInput::rhs",
        "verdict_accepts",
        "outcome_ok_one",
        "same_eval",
        "pair_same_eval",
        "eq_checker_accepts_equiv",
        "eq_checker_spec",
    ] {
        assert!(names.contains(&expected), "missing def {expected} in {names:?}");
    }
    assert!(
        !names.contains(&"eq_checker_sound_all"),
        "unsound unbound universal eq_checker_sound_all must not appear in specs/contracts/eq_checker.rs"
    );

    let mut kernel = Kernel::new();
    let (verified_hash, thm) = kernel.verify_holb(&first.holb).expect("kernel verify_holb");
    assert_eq!(verified_hash, first.thm_hash);
    assert_eq!(thm.used_axioms, AxiomSet::EMPTY);

    let cas_dir = std::env::temp_dir().join(format!("holw-pr7-test-cas-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&cas_dir);
    let mut core = Core::open(&cas_dir).expect("open CAS");
    let entry = core.admit(&first.holb, Relationship::Theorem).expect("admit theorem");
    assert_eq!(entry.thm_hash, first.thm_hash);
    assert_eq!(entry.used_axioms, AxiomSet::EMPTY.0);

    let replayed = Core::replay(&cas_dir).expect("replay CAS");
    assert_eq!(replayed.entries().len(), 1);
    assert_eq!(replayed.entries()[0].thm_hash, first.thm_hash);
    assert_eq!(replayed.entries()[0].used_axioms, 0);
    let _ = std::fs::remove_dir_all(&cas_dir);

    let canon = first.format_canonical();
    assert!(canon.contains("intent eq_checker_spec"));
    assert!(canon.contains(&to_hex(&first.thm_hash)));
}

#[test]
fn lowers_full_declarative_subset_with_zero_axioms() {
    let src = r#"
#![no_std]
const DEFAULT_FUEL: u64 = 100;
const ADD_OP: u32 = 106;

#[spec_type]
enum Flag { Off, On }

#[spec_type]
struct Query { mod_h: Hash, fuel: u64 }

#[spec_fn]
fn step_id(x: u32) -> bool {
    wasm_step(ADD_OP, x, 0) == x
}

#[spec_fn]
fn helper_logic(a: bool, b: bool, o: Outcome) -> bool {
    let ok = wasm_is_ok(o) || (o != trap_out_of_fuel());
    if a && !b { ok } else { implies(a, b) }
}

#[intent]
fn full_spec(h: Hash, q: Query) -> bool {
    let built = Query { mod_h: h, fuel: DEFAULT_FUEL };
    requires!(wasm_decode_ok(built.mod_h));
    requires!(q.fuel == DEFAULT_FUEL);
    ensures!(forall(|x: u32| step_id(x)));
    ensures!(exists(|f: Flag| f == Flag::On || f == Flag::Off));
    ensures!(forall(|p: Query| p.mod_h == p.mod_h));
    ensures!(helper_logic(true, false, eval_wasm(h, b"abc", DEFAULT_FUEL)) || eval_wasm(h, b"", 0) == ok_i32(0));
}
"#;
    let compiled = compile_source(src).expect("compile full subset");
    let (h, thm) = Kernel::new().verify_holb(&compiled.holb).expect("verify");
    assert_eq!(h, compiled.thm_hash);
    assert_eq!(thm.used_axioms, AxiomSet::EMPTY);

    let canon = compiled.format_canonical();
    assert!(canon.contains("wasm_step"));
    assert!(canon.contains("wasm_is_ok"));
    assert!(canon.contains("wasm_decode_ok"));
    assert!(canon.contains("Trap(OutOfFuel)"));
    assert!(canon.contains("b\"abc\""));
    assert!(canon.contains("forall"));
}

#[test]
fn rejects_forbidden_floats() {
    let cases = [
        "#[intent] fn bad(x: f32) -> bool { true }",
        "#[intent] fn bad(x: f64) -> bool { true }",
        "#[spec_type] struct Bad { v: f32 } #[intent] fn ok() -> bool { true }",
        "#[intent] fn bad() -> bool { let x = 1.5; true }",
        "#[intent] fn bad() -> bool { requires!(0.0 == 0.0); ensures!(true); }",
        "#[intent] fn bad(x: u32) -> bool { let _ = x as f64; true }",
        "const BAD: f64 = 1.0; #[intent] fn ok() -> bool { true }",
    ];
    for src in cases {
        let err = compile_source(src).expect_err(&format!("expected float rejection for: {src}"));
        assert!(matches!(err, SpecError::ForbiddenFloat(_)), "expected ForbiddenFloat, got {err:?} for {src}");
    }
}

#[test]
fn rejects_forbidden_mutability() {
    let cases = [
        "#[intent] fn bad(x: &mut u32) -> bool { true }",
        "#[spec_type] struct Bad { r: &mut u32 } #[intent] fn ok() -> bool { true }",
        "#[intent] fn bad(mut x: u32) -> bool { x == 0 }",
        "#[intent] fn bad() -> bool { let mut x = 1u32; x == 1 }",
        "#[intent] fn bad(x: u32) -> bool { let _ = &mut x; true }",
        "#[intent] fn bad() -> bool { let x = 1u32; x = 2u32; x == 2 }",
        "static mut GLOBAL: u32 = 1; #[intent] fn ok() -> bool { true }",
    ];
    for src in cases {
        let err = compile_source(src).expect_err(&format!("expected mutability rejection for: {src}"));
        assert!(matches!(err, SpecError::ForbiddenMutability(_)), "expected ForbiddenMutability, got {err:?} for {src}");
    }
}

#[test]
fn rejects_forbidden_unsafe() {
    let cases = [
        "#[intent] fn bad() -> bool { unsafe { true } }",
        "#[intent] unsafe fn bad() -> bool { true }",
        "unsafe fn bad() -> bool { true }",
        "unsafe impl Send for Foo {}",
        "unsafe trait Bad {}",
    ];
    for src in cases {
        let err = compile_source(src).expect_err(&format!("expected unsafe rejection for: {src}"));
        assert!(matches!(err, SpecError::ForbiddenUnsafe(_)), "expected ForbiddenUnsafe, got {err:?} for {src}");
    }
}

#[test]
fn rejects_forbidden_impure_and_io() {
    let cases = [
        "use std::fs; #[intent] fn ok() -> bool { true }",
        "#[intent] fn bad() -> bool { let _ = std::fs::read(b\"x\"); true }",
        "#[intent] fn bad() -> bool { println!(\"hi\"); ensures!(true); }",
        "#[spec_fn] fn bad() -> bool { eprintln!(\"hi\"); true } #[intent] fn ok() -> bool { true }",
        "#[spec_fn] fn bad() -> bool { print!(\"hi\"); true } #[intent] fn ok() -> bool { true }",
        "#[spec_fn] fn bad() -> bool { eprint!(\"hi\"); true } #[intent] fn ok() -> bool { true }",
        "#[spec_fn] fn bad(x: u32) -> bool { dbg!(x) == 0 } #[intent] fn ok() -> bool { true }",
        "extern \"C\" { fn host(); } #[intent] fn ok() -> bool { true }",
        "#[intent] extern \"C\" fn bad() -> bool { true }",
        "#[intent] async fn bad() -> bool { true }",
        "#[intent] fn bad() -> bool { async { true }.await }",
        "static X: u32 = 1; #[intent] fn ok() -> bool { true }",
        "#[intent] fn bad() -> bool { loop {} }",
        "#[intent] fn bad() -> bool { while true {} true }",
        "#[intent] fn bad() -> bool { for _ in 0..1 {} true }",
    ];
    for src in cases {
        let err = compile_source(src).expect_err(&format!("expected impure rejection for: {src}"));
        assert!(matches!(err, SpecError::ForbiddenImpure(_)), "expected ForbiddenImpure, got {err:?} for {src}");
    }
}

#[test]
fn rejects_unannotated_items() {
    let cases = [
        "fn helper() -> bool { true } #[intent] fn ok() -> bool { true }",
        "struct Raw { x: u32 } #[intent] fn ok() -> bool { true }",
        "enum Raw { A } #[intent] fn ok() -> bool { true }",
        "trait Foo {} #[intent] fn ok() -> bool { true }",
    ];
    for src in cases {
        let err = compile_source(src).expect_err(&format!("expected unannotated rejection for: {src}"));
        assert!(matches!(err, SpecError::UnannotatedItem(_)), "expected UnannotatedItem, got {err:?} for {src}");
    }
}

#[test]
fn supports_nested_spec_types_and_downstream_ref_thm() {
    let nested = r#"
#![no_std]
#[spec_type]
enum Verdict { Reject, Accept }
#[spec_type]
struct Pair { lhs: Hash, rhs: Hash }
#[spec_type]
struct CheckCase { pair: Pair, verdict: Verdict, fuel: u64 }
#[spec_fn]
fn same_pair(p: Pair, inp: Bytes, fuel: u64) -> bool {
    eval_wasm(p.lhs, inp, fuel) == eval_wasm(p.rhs, inp, fuel)
}
#[intent]
fn nested_spec(c: CheckCase, inp: Bytes) -> bool {
    requires!(c.verdict == Verdict::Accept);
    ensures!(same_pair(c.pair, inp, c.fuel));
}
"#;
    let compiled = compile_source(nested).expect("compile nested spec types");
    let (_, thm) = Kernel::new().verify_holb(&compiled.holb).expect("verify nested");
    assert_eq!(thm.used_axioms, AxiomSet::EMPTY);

    let eq_spec = compile_file(&repo_root().join("specs/contracts/eq_checker.rs")).expect("compile eq_checker");
    let mut core = Core::in_memory();
    let spec_entry = core.admit(&eq_spec.holb, Relationship::Theorem).expect("admit eq_checker_spec");
    assert_eq!(spec_entry.thm_hash, eq_spec.thm_hash);

    let ref_ops = [holw_core::hol::ProofOp::RefThm(spec_entry.thm_hash)];
    let ref_holb = holw_core::holb::encode_holb(core.kernel().arena(), &ref_ops).expect("encode RefThm");
    let mut ref_k = Kernel::new();
    let (h1, _) = ref_k.verify_holb(&eq_spec.holb).expect("seed standalone kernel");
    assert_eq!(h1, spec_entry.thm_hash);
    let (h2, thm2) = ref_k.verify_holb(&ref_holb).expect("verify RefThm(spec_hash)");
    assert_eq!(h2, spec_entry.thm_hash);
    assert_eq!(thm2.used_axioms, AxiomSet::EMPTY);
    assert_eq!(thm2.used_thms, vec![spec_entry.thm_hash]);
}

#[test]
fn cli_exits_nonzero_on_invalid_spec_and_zero_on_eq_checker() {
    let bin = env!("CARGO_BIN_EXE_spec-compiler");
    let pid = std::process::id();
    let out_holb = std::env::temp_dir().join(format!("pr7_cli_ok_{pid}.holb"));
    let bad_rs = std::env::temp_dir().join(format!("pr7_cli_bad_{pid}.rs"));
    let bad_holb = std::env::temp_dir().join(format!("pr7_cli_bad_{pid}.holb"));

    let ok = Command::new(bin)
        .args(["compile", repo_root().join("specs/contracts/eq_checker.rs").to_str().unwrap(), "--out", out_holb.to_str().unwrap(), "--print-canonical"])
        .output()
        .expect("run spec-compiler");
    assert!(ok.status.success(), "stderr: {}", String::from_utf8_lossy(&ok.stderr));
    let stdout = String::from_utf8_lossy(&ok.stdout);
    assert!(stdout.contains("intent eq_checker_spec"));
    assert!(stdout.contains("final_thm_hash = "));
    assert!(out_holb.exists());

    std::fs::write(&bad_rs, "#![no_std]\n#[intent] fn bad(x: f64) -> bool { x == 1.0 }\n").unwrap();
    let bad = Command::new(bin)
        .args(["compile", bad_rs.to_str().unwrap(), "--out", bad_holb.to_str().unwrap()])
        .output()
        .expect("run spec-compiler on bad fixture");
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("forbidden float"));

    let _ = std::fs::remove_file(&out_holb);
    let _ = std::fs::remove_file(&bad_rs);
    let _ = std::fs::remove_file(&bad_holb);
}
