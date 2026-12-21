#![forbid(unsafe_code)]

pub mod certify;
pub mod compile;

pub use certify::{
    admit_eq_checker_spec, checker_domain_formula, expected_checker_domain_thm_hash,
    load_eq_checker_spec, precheck_checker_soundness, prove_checker_refines,
    prove_checker_resource_bound, prove_single_eq_checker_obligation, prove_sound_checker_domain,
    CertError, CheckerDomain, DomainCheckInput, EqCheckerSpec, EquivObligation, RefinesPair,
    RejectObligation,
};
pub use compile::{compile_file_to_wasm, compile_source_to_wasm, CompileError};

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::Instant;

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
    use holw_sdk::WasmBuilder;

    use crate::{
        admit_eq_checker_spec, compile_source_to_wasm, load_eq_checker_spec,
        precheck_checker_soundness, prove_checker_refines, prove_checker_resource_bound,
        prove_single_eq_checker_obligation, prove_sound_checker_domain, CertError, CompileError,
        DomainCheckInput, RefinesPair,
    };

    fn repo_spec_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../specs/contracts/eq_checker.rs")
    }

    fn repo_v0_checker_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../archive/checkers/eq_checker_v0.rs")
    }

    fn compile_const_prog_id() -> Vec<u8> {
        let mut wb = WasmBuilder::new();
        wb.local_get(0).i32_const(16).i32_shr_u().i32_const(15).i32_and();
        wb.finish_verified().expect("valid DetWasm")
    }

    fn compile_const_prog_not_not() -> Vec<u8> {
        let mut wb = WasmBuilder::new();
        wb.local_get(0)
            .i32_const(16)
            .i32_shr_u()
            .i32_const(15)
            .i32_and()
            .i32_const(15)
            .i32_xor()
            .i32_const(15)
            .i32_xor();
        wb.finish_verified().expect("valid DetWasm")
    }

    fn compile_const_prog_inc() -> Vec<u8> {
        let mut wb = WasmBuilder::new();
        wb.local_get(0)
            .i32_const(16)
            .i32_shr_u()
            .i32_const(15)
            .i32_and()
            .i32_const(1)
            .i32_add()
            .i32_const(15)
            .i32_and();
        wb.finish_verified().expect("valid DetWasm")
    }

    #[test]
    fn compiler_rejects_floats_unsafe_mut_refs_io_and_unbounded_loops() {
        assert!(matches!(
            compile_source_to_wasm("pub fn check(p: u32) -> u32 { let x: f32 = 1.0; p }"),
            Err(CompileError::ForbiddenFloat(_))
        ));
        assert!(matches!(
            compile_source_to_wasm("pub fn check(p: u32) -> u32 { unsafe { p } }"),
            Err(CompileError::ForbiddenUnsafe(_))
        ));
        assert!(matches!(
            compile_source_to_wasm("fn h(x: &mut u32) -> u32 { 0 } pub fn check(p: u32) -> u32 { p }"),
            Err(CompileError::ForbiddenMutability(_))
        ));
        assert!(matches!(
            compile_source_to_wasm("pub fn check(p: u32) -> u32 { println!(\"{}\", p); p }"),
            Err(CompileError::ForbiddenImpure(_))
        ));
        assert!(matches!(
            compile_source_to_wasm("use std::io; pub fn check(p: u32) -> u32 { p }"),
            Err(CompileError::ForbiddenImpure(_))
        ));
        assert!(matches!(
            compile_source_to_wasm("pub fn check(p: u32) -> u32 { loop { return p; } }"),
            Err(CompileError::UnboundedLoop(_))
        ));
        assert!(matches!(
            compile_source_to_wasm(
                "pub fn check(p: u32) -> u32 { let mut i: u32 = 0; while i < 16 { return p; } 0 }"
            ),
            Err(CompileError::UnboundedLoop(_))
        ));
        assert!(matches!(
            compile_source_to_wasm(
                "fn rec(x: u32) -> u32 { rec(x) } pub fn check(p: u32) -> u32 { rec(p) }"
            ),
            Err(CompileError::Recursion(_))
        ));
    }

    #[test]
    fn compiler_supports_helpers_bitwise_if_else_and_bounded_while() {
        let src = r#"
            #![no_std]
            const MASK: u32 = 15;

            fn mix(a: u32, b: u32) -> u32 {
                if a == b {
                    return 1;
                }
                (a ^ b) & MASK
            }

            pub fn check(packed: u32) -> u32 {
                let a: u32 = packed & MASK;
                let b: u32 = (packed >> 4) & MASK;
                let mut i: u32 = 0;
                let mut acc: u32 = 0;
                while i < 4 {
                    acc = acc + mix(a, b);
                    i = i + 1;
                }
                acc
            }
        "#;
        let wasm = compile_source_to_wasm(src).expect("compile");
        let module = parse_det_wasm(&wasm).expect("valid DetWasm");
        let r1 = eval_module_bytes(&module, &0x0000_0033u32.to_le_bytes(), 512);
        assert_eq!(r1.outcome, VmOutcome::Ok(Some(Val::I32(4))));
        let r2 = eval_module_bytes(&module, &0x0000_0053u32.to_le_bytes(), 512);
        assert_eq!(r2.outcome, VmOutcome::Ok(Some(Val::I32((5 ^ 3) * 4))));
    }

    #[test]
    fn zero_axiom_certification_admits_sound_and_rejects_buggy_checker() {
        let spec = load_eq_checker_spec(&repo_spec_path()).expect("load eq_checker_spec");
        let mut core = Core::in_memory();
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        let spec_hash = admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        assert_eq!(spec_hash, spec.spec_thm_hash);

        let sound_src = r#"
            #![no_std]
            pub fn check(packed: u32) -> u32 {
                let pair: u32 = packed & 65535;
                if pair == 0x0033 {
                    return 1;
                }
                0
            }
        "#;
        let buggy_src = r#"
            #![no_std]
            pub fn check(_packed: u32) -> u32 {
                1
            }
        "#;
        let sound_wasm = compile_source_to_wasm(sound_src).expect("compile sound");
        let buggy_wasm = compile_source_to_wasm(buggy_src).expect("compile buggy");
        let lhs_equiv = compile_const_prog_not_not();
        let rhs_equiv = compile_const_prog_id();
        let rhs_diff = compile_const_prog_inc();

        let sound_h = core.put_wasm(&sound_wasm).expect("put sound");
        let buggy_h = core.put_wasm(&buggy_wasm).expect("put buggy");
        let l_h = core.put_wasm(&lhs_equiv).expect("put lhs");
        let r_eq_h = core.put_wasm(&rhs_equiv).expect("put rhs_eq");
        let r_diff_h = core.put_wasm(&rhs_diff).expect("put rhs_diff");

        let equiv_word = 0x0000_0033u32.to_le_bytes();
        let diff_word = 0x0000_0133u32.to_le_bytes();
        let fuel = 512u64;

        let check_cases = [
            DomainCheckInput {
                pair_index: 0,
                lhs_wasm: &lhs_equiv,
                rhs_wasm: &rhs_equiv,
                lhs_hash: l_h,
                rhs_hash: r_eq_h,
                input_bytes: equiv_word,
                expect_equiv: true,
            },
            DomainCheckInput {
                pair_index: 1,
                lhs_wasm: &lhs_equiv,
                rhs_wasm: &rhs_diff,
                lhs_hash: l_h,
                rhs_hash: r_diff_h,
                input_bytes: diff_word,
                expect_equiv: false,
            },
        ];

        let domain = precheck_checker_soundness(&sound_wasm, &check_cases, fuel)
            .expect("sound checker precheck");
        let sound_holb =
            prove_sound_checker_domain(&prelude.refs, &spec, sound_h, &domain, fuel)
                .expect("prove sound domain");
        let sound_entry = core
            .admit(
                &sound_holb,
                Relationship::SoundChecker {
                    checker_hash: sound_h,
                    spec_hash,
                },
            )
            .expect("admit sound checker");
        assert_eq!(sound_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

        let rb_holb = prove_checker_resource_bound(&prelude.refs, sound_h, equiv_word, diff_word, fuel)
            .expect("prove resource bound");
        let rb_entry = core
            .admit(
                &rb_holb,
                Relationship::ResourceBound {
                    module_hash: sound_h,
                    max_fuel: fuel,
                },
            )
            .expect("admit resource bound");
        assert_eq!(rb_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

        let sound_v2_wasm = compile_source_to_wasm(
            r#"
            #![no_std]
            pub fn check(packed: u32) -> u32 {
                if (packed & 65535) == 0x0033 { 1 } else { 0 }
            }
            "#,
        )
        .expect("compile sound v2");
        let sound_v2_h = core.put_wasm(&sound_v2_wasm).expect("put v2");
        let v2_holb =
            prove_sound_checker_domain(&prelude.refs, &spec, sound_v2_h, &domain, fuel)
                .expect("prove v2");
        let v2_entry = core
            .admit(
                &v2_holb,
                Relationship::SoundChecker {
                    checker_hash: sound_v2_h,
                    spec_hash,
                },
            )
            .expect("admit v2");
        let ref_holb = prove_checker_refines(
            &prelude.refs,
            &spec,
            RefinesPair {
                old_sound_thm_hash: sound_entry.thm_hash,
                old_checker_hash: sound_h,
                new_sound_thm_hash: v2_entry.thm_hash,
                new_checker_hash: sound_v2_h,
            },
            &domain,
            fuel,
        )
        .expect("prove refines");
        let ref_entry = core
            .admit(
                &ref_holb,
                Relationship::Refines {
                    old_module_hash: sound_h,
                    new_module_hash: sound_v2_h,
                    spec_hash,
                },
            )
            .expect("admit refines");
        assert_eq!(ref_entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

        assert!(matches!(
            precheck_checker_soundness(&buggy_wasm, &check_cases, fuel),
            Err(CertError::UnsoundChecker { pair_index: 1, .. })
        ));

        let forged_holb =
            prove_single_eq_checker_obligation(&spec, buggy_h, l_h, r_diff_h, &diff_word, fuel)
                .expect("encode forged attempt");
        let forged_res = core.admit(
            &forged_holb,
            Relationship::SoundChecker {
                checker_hash: buggy_h,
                spec_hash,
            },
        );
        assert!(forged_res.is_err(), "Core::admit must reject forged unsound checker proof");
    }

    #[test]
    fn compiles_and_executes_baseline_eq_checker_v0() {
        let wasm = crate::compile_file_to_wasm(&repo_v0_checker_path())
            .expect("compile archive/checkers/eq_checker_v0.rs");
        let module = parse_det_wasm(&wasm).expect("valid DetWasm");
        let not_not_vs_id = 3u32 | (3u32 << 4);
        let run_eq = eval_module_bytes(&module, &not_not_vs_id.to_le_bytes(), 8192);
        assert_eq!(run_eq.outcome, VmOutcome::Ok(Some(Val::I32(1))));
        assert!(
            run_eq.fuel_used >= 1200,
            "expected baseline v0 to spend >= 1200 fuel, spent {}",
            run_eq.fuel_used
        );

        let inc_vs_dec = 1u32 | (2u32 << 8);
        let run_neq = eval_module_bytes(&module, &inc_vs_dec.to_le_bytes(), 8192);
        assert_eq!(run_neq.outcome, VmOutcome::Ok(Some(Val::I32(0))));
        assert!(
            run_neq.fuel_used >= 1200,
            "expected baseline v0 to run all 16 iterations, spent {}",
            run_neq.fuel_used
        );
    }

    #[test]
    fn compiler_lowers_le_and_gt_inside_narrow_fragment_and_preserves_eval_order() {
        let src = r#"
            #![no_std]
            pub fn check(packed: u32) -> u32 {
                let a: u32 = packed & 15;
                let b: u32 = (packed >> 4) & 15;
                let mode: u32 = (packed >> 8) & 3;
                if mode == 0 {
                    if a <= b { 1 } else { 0 }
                } else if mode == 1 {
                    if a > b { 1 } else { 0 }
                } else if mode == 2 {
                    let mut x: u32 = a;
                    let lhs_first: bool = { x = x + 1; x } <= x;
                    if lhs_first { 1 } else { 0 }
                } else {
                    let mut x: u32 = a;
                    let lhs_first: bool = { x = x + 1; x } > x;
                    if lhs_first { 1 } else { 0 }
                }
            }
        "#;
        let wasm = compile_source_to_wasm(src).expect("compile le/gt test");
        assert!(
            !wasm.contains(&0x4d) && !wasm.contains(&0x4b),
            "narrow profile must not emit i32.le_u (0x4d) or i32.gt_u (0x4b)"
        );
        let module = parse_det_wasm(&wasm).expect("valid DetWasm");
        for a in [0u32, 1, 7, 15] {
            for b in [0u32, 1, 7, 15] {
                let w_le = a | (b << 4);
                let r_le = eval_module_bytes(&module, &w_le.to_le_bytes(), 512);
                assert_eq!(
                    r_le.outcome,
                    VmOutcome::Ok(Some(Val::I32(u32::from(a <= b))))
                );
                let w_gt = a | (b << 4) | (1 << 8);
                let r_gt = eval_module_bytes(&module, &w_gt.to_le_bytes(), 512);
                assert_eq!(
                    r_gt.outcome,
                    VmOutcome::Ok(Some(Val::I32(u32::from(a > b))))
                );
            }
            let w_ord_le = a | (2 << 8);
            let r_ord_le = eval_module_bytes(&module, &w_ord_le.to_le_bytes(), 512);
            assert_eq!(r_ord_le.outcome, VmOutcome::Ok(Some(Val::I32(1))));
            let w_ord_gt = a | (3 << 8);
            let r_ord_gt = eval_module_bytes(&module, &w_ord_gt.to_le_bytes(), 512);
            assert_eq!(r_ord_gt.outcome, VmOutcome::Ok(Some(Val::I32(0))));
        }
    }

    #[test]
    fn warm_single_obligation_reflective_check_under_25_us_in_release() {
        let spec = load_eq_checker_spec(&repo_spec_path()).expect("load eq_checker_spec");
        let fast_checker_wasm = compile_source_to_wasm(
            r#"
            #![no_std]
            pub fn check(packed: u32) -> u32 {
                let l0: u32 = packed & 15;
                let l1: u32 = (packed >> 4) & 15;
                let r0: u32 = (packed >> 8) & 15;
                let r1: u32 = (packed >> 12) & 15;
                if l0 == 3 && l1 == 3 && r0 == 0 && r1 == 0 {
                    return 1;
                }
                0
            }
            "#,
        )
        .expect("compile fast checker");
        let lhs_wasm = compile_const_prog_not_not();
        let rhs_wasm = compile_const_prog_id();

        let mut setup = Core::in_memory();
        let spec_hash = admit_eq_checker_spec(&mut setup, &spec).expect("admit spec");
        let c_h = setup.put_wasm(&fast_checker_wasm).expect("put c");
        let l_h = setup.put_wasm(&lhs_wasm).expect("put l");
        let r_h = setup.put_wasm(&rhs_wasm).expect("put r");
        let inp = 0x0000_0033u32.to_le_bytes();

        const ROUNDS: usize = 7;
        const RUNS_PER_ROUND: usize = 500;
        let holbs: Vec<Vec<u8>> = (0..RUNS_PER_ROUND)
            .map(|k| {
                prove_single_eq_checker_obligation(&spec, c_h, l_h, r_h, &inp, 512 + k as u64)
                    .expect("encode single obligation")
            })
            .collect();

        let mut round_us = Vec::with_capacity(ROUNDS);
        for _ in 0..ROUNDS {
            let mut core = Core::in_memory();
            admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
            core.put_wasm(&fast_checker_wasm).expect("put c");
            core.put_wasm(&lhs_wasm).expect("put l");
            core.put_wasm(&rhs_wasm).expect("put r");

            let warmup = prove_single_eq_checker_obligation(&spec, c_h, l_h, r_h, &inp, 511)
                .expect("warmup holb");
            core.admit(
                &warmup,
                Relationship::SoundChecker {
                    checker_hash: c_h,
                    spec_hash,
                },
            )
            .expect("warmup admit");

            let before = core.entries().len();
            let t0 = Instant::now();
            for holb in &holbs {
                let entry = core
                    .admit(
                        holb,
                        Relationship::SoundChecker {
                            checker_hash: c_h,
                            spec_hash,
                        },
                    )
                    .expect("admit single obligation");
                assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
            }
            let elapsed_ns = t0.elapsed().as_nanos() as f64;
            assert_eq!(core.entries().len(), before + RUNS_PER_ROUND);
            round_us.push((elapsed_ns / RUNS_PER_ROUND as f64) / 1000.0);
        }

        round_us.sort_by(|a, b| a.total_cmp(b));
        let median_us = round_us[ROUNDS / 2];
        let min_us = round_us[0];
        let max_us = round_us[ROUNDS - 1];
        println!(
            "warm single-obligation Core::admit (7x500): median={median_us:.2}us range=[{min_us:.2}, {max_us:.2}]us"
        );
        if !cfg!(debug_assertions) {
            assert!(
                median_us < 25.0,
                "expected warm single-obligation median < 25 us in release, got {median_us:.2} us"
            );
        }
    }
}
