#![forbid(unsafe_code)]

pub mod abi;
pub mod cas_proofs;
pub mod effects_wasm;
pub mod expr_wasm;
pub mod ivm_plan;
pub mod physics_plan;
pub mod seats_wasm;
pub mod verify;
pub mod wasm_mem;

pub use abi::{
    abs_bitset_state, abs_plan_state, abs_ref_state, all_128_cases, all_16_migration_cases,
    decode_seats_output, encode_bitset_state, encode_plan_state, encode_ref_state,
    is_valid_bitset_state, is_valid_plan_state, is_valid_ref_state, pack_seats_input,
    pack_seats_output, seats_spec_step_from_ir, DecodedSeatsOutput, LowerError, SeatsEventKind,
    SeatsMigrationCase, SeatsPlanKind, SeatsReplyTag, SeatsTransitionCase,
};
pub use cas_proofs::{
    admit_seats_refinement_and_migration, admit_seats_specs, prove_io_table_implements,
    prove_io_table_resource_bound, prove_seats_refines, prove_shared_seats_spec, AdmitError,
    SeatsAdmissionReport, SeatsSpecHashes, C_SEATS_BITSET_SPEC, C_SEATS_MIGRATE_BACK_SPEC,
    C_SEATS_MIGRATE_SPEC, C_SEATS_REF_SPEC, C_SEATS_SPEC, C_WRELA_OR,
};
pub use effects_wasm::{
    burst_durable_store_trace, encode_durable_store_trace, encode_renderer_trace,
    eval_renderer_reference, lower_durable_store_buggy_drop_fsync,
    lower_durable_store_buggy_premature_respond, lower_durable_store_buggy_reorder_fsync,
    lower_durable_store_exact, lower_durable_store_group_commit,
    lower_renderer_buggy_stale_dirty_rect, lower_renderer_dirty_rect, lower_renderer_full_redraw,
    run_durable_store_plan_wasm, run_renderer_plan_wasm, sparse_renderer_trace,
    CompiledDurableStorePlan, CompiledRendererPlan, DurableEffect, DurableStoreEvent,
    DurableStorePlanKind, DurableStoreRefModel, DurableStoreRunResult, PresentFrameEffect,
    RendererFrameCmd, RendererPlanKind, RendererRunResult, DURABLE_EFFECT_OUT_BASE,
    DURABLE_MAX_KEYS, DURABLE_MEM_PAGES, DURABLE_READ_OUT_BASE, EFFECT_TAG_FSYNC,
    EFFECT_TAG_RESPOND, EFFECT_TAG_WAL_APPEND, RENDERER_EFFECT_OUT_BASE, RENDERER_FB_BASE,
    RENDERER_FB_BYTES, RENDERER_HEIGHT, RENDERER_MAX_MEM_PAGES, RENDERER_MEM_PAGES,
    RENDERER_PIXELS, RENDERER_WIDTH,
};
pub use expr_wasm::{
    admit_wrapping_i32_rewrite, decode_narrow_wasm_instructions,
    expected_instructions_for_expr, expected_symbolic_rewrite_thm_hash,
    extract_wrapping_i32_machine_spec, format_wasm_disassembly, is_pure_wrapping_i32_machine,
    lower_wrapping_i32_expr, mk_wasm_step_term, prove_extracted_rewrite, prove_io_table_refines,
    validate_emitted_wrapping_i32_bytes, wrapping_i32_from_ir_expr, ArithDomain,
    CompiledWrappingI32Plan, DecodedWasmInstr, EmittedBytesProofRecord,
    EmittedBytesValidationReport, ExprChild, ExtractedRewrite, ProverBudget, ProverOutcome,
    RewriteDirection, RewriteProofArtifact, RewriteRule, RewriteStep, SymbolicProofOutcome,
    SymbolicRewriteProofRecord, WrappingI32AdmissionReport, WrappingI32Expr,
    WrappingI32MachineSpec, C_WRAPPING_I32_IO_SPEC, DEFAULT_WRAPPING_I32_FUEL,
    DEFAULT_WRAPPING_I32_PROBES, EMITTED_BYTES_SCOPE_DESC, SYMBOLIC_SCOPE_DESC,
};
pub use ivm_plan::{
    encode_store_trace, lower_store_full_scan, lower_store_ivm_indexed, read_heavy_store_trace,
    run_store_plan_wasm, CompiledStorePlan, StoreEvent, StoreOutput, StorePlanKind, StoreRefModel,
    StoreTraceResult, STORE_MAX_IDS, STORE_MAX_USERS, STORE_REPLY_ASSIGNED, STORE_REPLY_COMPLETED,
    STORE_REPLY_MISSING, STORE_REPLY_REMOVED, STORE_REPLY_STORED,
};
pub use physics_plan::{
    encode_universe_trace, eval_universe_reference, lower_universe_aos,
    lower_universe_approx_symplectic, lower_universe_fused_soa, particle_batch_trace, q16_mul,
    q16_mul_i32_exact, run_universe_plan_wasm, validate_universe_plan, CompiledUniversePlan,
    UniverseAccuracyContract, UniversePlanKind, UniverseRunResult, UniverseTrace,
    UniverseValidationError, UniverseValidationReport, Q16_ONE, UNIVERSE_MAX_PARTICLES,
};
pub use seats_wasm::{
    emit_buggy_double_booking_seats, emit_buggy_state_dropping_migration, lower_seats_bitset,
    lower_seats_migrate_bitset_to_ref, lower_seats_migrate_ref_to_bitset, lower_seats_reference,
    CompiledMigration, CompiledPlan,
};
pub use verify::{
    box_office_trace, check_deploy_limits, run_migrated_trace_wasm, run_seats_trace_wasm,
    verify_seats_migration_exhaustive, verify_seats_plan_exhaustive, MigrationVerificationReport,
    StepVerificationReport, TracePerfResult, VerifyError, DEFAULT_MIGRATE_FUEL, DEFAULT_STEP_FUEL,
};
pub use wasm_mem::WasmMemBuilder;

#[cfg(test)]
mod tests {
    #[allow(dead_code)]
    mod fixture_reader {
        include!("../../../tests/fixtures/reader.rs");
    }

    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::wasm::{
        eval_module_bytes, eval_module_bytes_with_config, parse_det_wasm, Trap, Val,
        VmMemoryConfig, VmOutcome, PAGE_ALLOC_FUEL,
    };
    use wrela_ir::{compile_wrela_file, eval_machine_trace, EventCall, Value};

    use crate::{
        admit_seats_refinement_and_migration, all_128_cases, all_16_migration_cases,
        box_office_trace, emit_buggy_double_booking_seats, emit_buggy_state_dropping_migration,
        lower_seats_bitset, lower_seats_migrate_bitset_to_ref, lower_seats_migrate_ref_to_bitset,
        lower_seats_reference, prove_io_table_implements, run_migrated_trace_wasm,
        run_seats_trace_wasm, verify_seats_migration_exhaustive, verify_seats_plan_exhaustive,
        SeatsEventKind, SeatsPlanKind, SeatsReplyTag, VerifyError, C_SEATS_BITSET_SPEC,
        C_SEATS_MIGRATE_SPEC, DEFAULT_MIGRATE_FUEL, DEFAULT_STEP_FUEL,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_lower_test_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn seats_wrela_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/machines/seats.wrela")
    }

    fn trap_tag(t: Trap) -> &'static str {
        match t {
            Trap::Unreachable => "Unreachable",
            Trap::OutOfFuel => "OutOfFuel",
            Trap::StackUnderflow => "StackUnderflow",
            Trap::TypeMismatch => "TypeMismatch",
            Trap::BadLocal => "BadLocal",
            Trap::BadGlobal => "BadGlobal",
            Trap::BadFunc => "BadFunc",
            Trap::BadIndirectCall => "BadIndirectCall",
            Trap::OutOfBounds => "OutOfBounds",
            Trap::DivByZero => "DivByZero",
            Trap::IntOverflow => "IntOverflow",
            Trap::CallDepthExceeded => "CallDepthExceeded",
        }
    }

    fn format_rust_run(outcome: VmOutcome, fuel_used: u64) -> String {
        match outcome {
            VmOutcome::Ok(None) => format!("OK_NONE {fuel_used}"),
            VmOutcome::Ok(Some(Val::I32(v))) => format!("OK_I32 {v} {fuel_used}"),
            VmOutcome::Ok(Some(Val::I64(v))) => format!("OK_I64 {v} {fuel_used}"),
            VmOutcome::Ok(Some(Val::V128(v))) => {
                format!("OK_V128 {} {fuel_used}", fixture_reader::to_hex(&v))
            }
            VmOutcome::Trap(t) => format!("TRAP {} {fuel_used}", trap_tag(t)),
        }
    }

    fn assert_matches_detwasm_fixture(suite: &str, live_cases: &[(Vec<u8>, Vec<u8>, u64)]) {
        let store = fixture_reader::FixtureStore::workspace();
        let fixture_cases = store
            .load_detwasm_suite(suite)
            .unwrap_or_else(|e| panic!("load fixture suite `{suite}`: {e}"));
        assert_eq!(
            fixture_cases.len(),
            live_cases.len(),
            "case count mismatch for fixture suite `{suite}`"
        );
        for (idx, ((wasm, inp, fuel), fx)) in
            live_cases.iter().zip(fixture_cases.iter()).enumerate()
        {
            assert_eq!(
                &fx.wasm, wasm,
                "lowered wasm drifted from fixture in {suite} case #{idx} ({})",
                fx.label
            );
            assert_eq!(
                &fx.input, inp,
                "input bytes drifted from fixture in {suite} case #{idx} ({})",
                fx.label
            );
            assert_eq!(
                fx.fuel, *fuel,
                "fuel budget drifted from fixture in {suite} case #{idx} ({})",
                fx.label
            );
            let module = parse_det_wasm(wasm).expect("parse lowered wasm");
            let legacy =
                eval_module_bytes_with_config(&module, inp, *fuel, VmMemoryConfig::legacy_v1());
            let pages = (legacy.memory.len() / 65_536) as u64;
            let page_fuel = pages.saturating_mul(PAGE_ALLOC_FUEL);
            let metered = eval_module_bytes(&module, inp, fuel.saturating_add(page_fuel));
            assert_eq!(
                metered.outcome, legacy.outcome,
                "metered outcome drifted in {suite} case #{idx} ({})",
                fx.label
            );
            assert_eq!(
                metered.fuel_used,
                legacy.fuel_used.saturating_add(page_fuel),
                "metered fuel delta mismatch in {suite} case #{idx} ({})",
                fx.label
            );
            assert_eq!(
                metered.memory, legacy.memory,
                "metered memory drifted in {suite} case #{idx} ({})",
                fx.label
            );
            let rust_line = format_rust_run(legacy.outcome, legacy.fuel_used);
            assert_eq!(
                rust_line, fx.expected_output,
                "Rust vs fixture conformance mismatch in {suite} case #{idx} ({})",
                fx.label
            );
        }
    }

    #[test]
    fn exhaustive_128_case_refinement_16_case_migration_and_box_office_perf() {
        let prog = compile_wrela_file(&seats_wrela_path()).expect("compile seats.wrela");
        let seats = &prog.machines["Seats"];
        let deploy = &prog.deploys[0];

        let ref_plan = lower_seats_reference(seats).expect("lower reference");
        let bitset_plan = lower_seats_bitset(seats).expect("lower bitset");
        let mig_fwd = lower_seats_migrate_ref_to_bitset().expect("lower migrate ref->bitset");
        let mig_back = lower_seats_migrate_bitset_to_ref().expect("lower migrate bitset->ref");

        assert!(
            bitset_plan.code_size < ref_plan.code_size,
            "bitset code_size ({}) must be strictly smaller than reference ({})",
            bitset_plan.code_size,
            ref_plan.code_size
        );
        assert!(ref_plan.code_size <= deploy.limits[0].normalized_value as usize);
        assert!(bitset_plan.code_size <= deploy.limits[0].normalized_value as usize);

        let ref_rep = verify_seats_plan_exhaustive(
            seats,
            SeatsPlanKind::Reference,
            &ref_plan.wasm,
            DEFAULT_STEP_FUEL,
        )
        .expect("verify reference 128 cases");
        assert_eq!(ref_rep.cases_checked, 128);

        let bit_rep = verify_seats_plan_exhaustive(
            seats,
            SeatsPlanKind::Bitset,
            &bitset_plan.wasm,
            DEFAULT_STEP_FUEL,
        )
        .expect("verify bitset 128 cases");
        assert_eq!(bit_rep.cases_checked, 128);
        assert!(
            bit_rep.max_fuel < ref_rep.max_fuel,
            "bitset max_fuel ({}) must be strictly less than reference ({})",
            bit_rep.max_fuel,
            ref_rep.max_fuel
        );

        let mig_fwd_rep =
            verify_seats_migration_exhaustive(&mig_fwd.wasm, true, DEFAULT_MIGRATE_FUEL)
                .expect("verify migrate ref->bitset 16 cases");
        assert_eq!(mig_fwd_rep.states_checked, 16);

        let mig_back_rep =
            verify_seats_migration_exhaustive(&mig_back.wasm, false, DEFAULT_MIGRATE_FUEL)
                .expect("verify migrate bitset->ref 16 cases");
        assert_eq!(mig_back_rep.states_checked, 16);

        // Compare box-office trace across IR interpreter, reference Wasm, bitset Wasm, and live-migrated run!
        let trace = box_office_trace();
        let ir_events: Vec<EventCall> = trace
            .iter()
            .map(|&(ev, s)| EventCall {
                name: ev.event_name().to_owned(),
                args: vec![Value::U32(s)],
            })
            .collect();
        let ir_out = eval_machine_trace(seats, &ir_events).expect("ir trace");
        let ir_replies: Vec<SeatsReplyTag> = ir_out
            .replies
            .iter()
            .map(|r| match r {
                Value::Reply(name) => SeatsReplyTag::from_variant(name).expect("valid reply"),
                other => panic!("unexpected reply {other:?}"),
            })
            .collect();

        let ref_perf =
            run_seats_trace_wasm(&ref_plan.wasm, SeatsPlanKind::Reference, &trace, DEFAULT_STEP_FUEL)
                .expect("ref trace");
        let bit_perf =
            run_seats_trace_wasm(&bitset_plan.wasm, SeatsPlanKind::Bitset, &trace, DEFAULT_STEP_FUEL)
                .expect("bitset trace");

        assert_eq!(ref_perf.replies, ir_replies);
        assert_eq!(bit_perf.replies, ir_replies);
        assert_eq!(ref_perf.final_abs_mask, bit_perf.final_abs_mask);
        assert_eq!(ref_perf.final_free_mask, bit_perf.final_free_mask);
        assert!(
            bit_perf.total_fuel < ref_perf.total_fuel,
            "bitset trace fuel ({}) must be strictly lower than reference ({})",
            bit_perf.total_fuel,
            ref_perf.total_fuel
        );
        assert!(
            bit_perf.code_size < ref_perf.code_size,
            "bitset code size ({}) must be strictly smaller than reference ({})",
            bit_perf.code_size,
            ref_perf.code_size
        );

        println!(
            "SEATS_PERF ref_bytes={} bitset_bytes={} mig_fwd_bytes={} mig_back_bytes={} ref_max_fuel={} bitset_max_fuel={} mig_fwd_fuel={} mig_back_fuel={} ref_trace64_fuel={} bitset_trace64_fuel={}",
            ref_plan.code_size,
            bitset_plan.code_size,
            mig_fwd.code_size,
            mig_back.code_size,
            ref_rep.max_fuel,
            bit_rep.max_fuel,
            mig_fwd_rep.max_fuel,
            mig_back_rep.max_fuel,
            ref_perf.total_fuel,
            bit_perf.total_fuel
        );

        // Test live migration at EVERY commit boundary along a 16-step trace!
        let short_trace = &trace[..16];
        for split in 0..=short_trace.len() {
            let migrated = run_migrated_trace_wasm(
                &ref_plan.wasm,
                &bitset_plan.wasm,
                &mig_fwd.wasm,
                &short_trace[..split],
                &short_trace[split..],
                DEFAULT_STEP_FUEL,
            )
            .expect("migrated trace");
            assert_eq!(
                migrated.replies,
                &ir_replies[..16],
                "migrated trace diverged at split={split}"
            );
        }
    }

    #[test]
    fn cas_admission_replay_and_negative_controls() {
        let prog = compile_wrela_file(&seats_wrela_path()).expect("compile seats.wrela");
        let seats = &prog.machines["Seats"];
        let deploy = &prog.deploys[0];

        let dir = temp_cas("admit_replay");
        let mut core = Core::open(&dir).expect("open cas");
        let report = admit_seats_refinement_and_migration(&mut core, seats, Some(deploy))
            .expect("admit seats proofs");

        assert_eq!(report.non_foundational_axioms, 0);
        assert_eq!(report.ref_verify.cases_checked, 128);
        assert_eq!(report.bitset_verify.cases_checked, 128);
        assert_eq!(report.migrate_verify.states_checked, 16);
        assert_eq!(report.migrate_back_verify.states_checked, 16);
        assert!(report.bitset_verify.max_fuel < report.ref_verify.max_fuel);
        assert!(report.bitset_plan.code_size < report.ref_plan.code_size);

        // Verify all admitted entries respect ALLOWED_FOUNDATIONAL_AXIOMS only.
        for entry in core.entries() {
            assert_eq!(entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        }

        // Verify presence of Implements, Refines, and ResourceBound entries.
        assert!(core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::Implements { module_hash, .. } if module_hash == report.ref_hash
        )));
        assert!(core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::Implements { module_hash, .. } if module_hash == report.bitset_hash
        )));
        assert!(core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::Implements { module_hash, .. } if module_hash == report.migrate_hash
        )));
        assert!(core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::Refines { old_module_hash, new_module_hash, spec_hash }
            if old_module_hash == report.ref_hash
                && new_module_hash == report.bitset_hash
                && spec_hash == report.specs.shared_spec
        )));
        assert!(core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::ResourceBound { module_hash, max_fuel }
            if module_hash == report.bitset_hash && max_fuel == report.bitset_verify.max_fuel
        )));

        // Idempotent re-admission on the same CAS produces identical theorem hashes.
        let report_again = admit_seats_refinement_and_migration(&mut core, seats, Some(deploy))
            .expect("idempotent re-admission");
        assert_eq!(report_again.refines_thm, report.refines_thm);
        assert_eq!(
            report_again.migrate_implements_thm,
            report.migrate_implements_thm
        );

        // Clean-slate CAS replay from disk.
        let replayed = Core::replay(&dir).expect("clean-slate Core::replay");
        assert_eq!(replayed.entries().len(), core.entries().len());
        assert_eq!(replayed.wasm_count(), core.wasm_count());

        // Negative control 1: buggy double-booking implementation rejected by verifier AND Core::admit.
        let buggy_seats = emit_buggy_double_booking_seats().expect("emit buggy seats");
        let err_double = verify_seats_plan_exhaustive(
            seats,
            SeatsPlanKind::Bitset,
            &buggy_seats,
            DEFAULT_STEP_FUEL,
        )
        .expect_err("buggy double-booking must fail verification");
        assert!(matches!(
            err_double,
            VerifyError::StepMismatch {
                event_kind: SeatsEventKind::Reserve,
                ..
            }
        ));

        let buggy_seats_hash = core.put_wasm(&buggy_seats).expect("put buggy seats");
        let bitset_cases: Vec<(u32, u32)> = all_128_cases(seats, SeatsPlanKind::Bitset)
            .expect("cases")
            .into_iter()
            .map(|c| (c.input_word, c.expected_output_word))
            .collect();
        let forged_seats_holb = prove_io_table_implements(
            &report.specs.prelude.refs,
            C_SEATS_BITSET_SPEC,
            report.specs.bitset_spec,
            buggy_seats_hash,
            &bitset_cases,
            DEFAULT_STEP_FUEL,
        )
        .expect("build forged double-booking proof");
        assert!(
            core.admit(
                &forged_seats_holb,
                Relationship::Implements {
                    spec_hash: report.specs.bitset_spec,
                    module_hash: buggy_seats_hash,
                },
            )
            .is_err(),
            "Core::admit must reject forged double-booking proof"
        );

        // Negative control 2: state-dropping migration rejected by verifier AND Core::admit.
        let buggy_mig = emit_buggy_state_dropping_migration().expect("emit buggy migration");
        let err_mig = verify_seats_migration_exhaustive(&buggy_mig, true, DEFAULT_MIGRATE_FUEL)
            .expect_err("state-dropping migration must fail verification");
        assert!(matches!(
            err_mig,
            VerifyError::MigrationMismatch {
                mask: 8,
                expected_rep: 8,
                actual_rep: 0,
                ..
            }
        ));

        let buggy_mig_hash = core.put_wasm(&buggy_mig).expect("put buggy mig");
        let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
            .into_iter()
            .map(|c| (c.input_rep, c.expected_output_rep))
            .collect();
        let forged_mig_holb = prove_io_table_implements(
            &report.specs.prelude.refs,
            C_SEATS_MIGRATE_SPEC,
            report.specs.migrate_spec,
            buggy_mig_hash,
            &mig_cases,
            DEFAULT_MIGRATE_FUEL,
        )
        .expect("build forged migration proof");
        assert!(
            core.admit(
                &forged_mig_holb,
                Relationship::Implements {
                    spec_hash: report.specs.migrate_spec,
                    module_hash: buggy_mig_hash,
                },
            )
            .is_err(),
            "Core::admit must reject forged state-dropping migration proof"
        );

        // Confirm replay still succeeds cleanly after rejected negative-control admissions.
        let replayed2 = Core::replay(&dir).expect("clean-slate replay after rejections");
        assert_eq!(replayed2.entries().len(), core.entries().len());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn lean_conformance_matches_exact_outcome_and_fuel_on_all_seats_and_migration_cases() {
        let prog = compile_wrela_file(&seats_wrela_path()).expect("compile seats.wrela");
        let seats = &prog.machines["Seats"];

        let ref_plan = lower_seats_reference(seats).expect("lower ref");
        let bitset_plan = lower_seats_bitset(seats).expect("lower bitset");
        let mig_fwd = lower_seats_migrate_ref_to_bitset().expect("lower migrate fwd");
        let mig_back = lower_seats_migrate_bitset_to_ref().expect("lower migrate back");

        let ref_cases = all_128_cases(seats, SeatsPlanKind::Reference).expect("ref cases");
        let bit_cases = all_128_cases(seats, SeatsPlanKind::Bitset).expect("bit cases");
        let mig_fwd_cases = all_16_migration_cases(true);
        let mig_back_cases = all_16_migration_cases(false);

        let mut batch: Vec<(Vec<u8>, Vec<u8>, u64)> = Vec::with_capacity(128 + 128 + 16 + 16);
        for c in &ref_cases {
            batch.push((
                ref_plan.wasm.clone(),
                c.input_word.to_le_bytes().to_vec(),
                DEFAULT_STEP_FUEL,
            ));
        }
        for c in &bit_cases {
            batch.push((
                bitset_plan.wasm.clone(),
                c.input_word.to_le_bytes().to_vec(),
                DEFAULT_STEP_FUEL,
            ));
        }
        for c in &mig_fwd_cases {
            batch.push((
                mig_fwd.wasm.clone(),
                c.input_rep.to_le_bytes().to_vec(),
                DEFAULT_MIGRATE_FUEL,
            ));
        }
        for c in &mig_back_cases {
            batch.push((
                mig_back.wasm.clone(),
                c.input_rep.to_le_bytes().to_vec(),
                DEFAULT_MIGRATE_FUEL,
            ));
        }

        assert_matches_detwasm_fixture("lower_seats", &batch);
    }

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

    fn machine_path(file: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../archive/machines")
            .join(file)
    }

    #[test]
    fn store_ivm_index_maintenance_randomized_equivalence_lean_conformance_and_perf() {
        use std::collections::{BTreeMap, BTreeSet};

        use wrela_ir::{eval_machine_step, eval_view, initial_state};

        use crate::{
            encode_store_trace, lower_store_full_scan, lower_store_ivm_indexed,
            read_heavy_store_trace, run_store_plan_wasm, StoreEvent, StoreRefModel, STORE_MAX_IDS,
            STORE_MAX_USERS,
        };

        let prog = compile_wrela_file(&machine_path("store.wrela")).expect("compile store.wrela");
        let store_ir = &prog.machines["Store"];
        let deploy = &prog.deploys[0];
        let max_code_size = deploy.limits[0].normalized_value as usize;

        let scan_plan = lower_store_full_scan(store_ir).expect("lower store full scan");
        let ivm_plan = lower_store_ivm_indexed(store_ir).expect("lower store ivm");
        assert!(scan_plan.code_size <= max_code_size);
        assert!(ivm_plan.code_size <= max_code_size);

        // 1. Targeted index maintenance unit trace: insert, overwrite, done toggle, owner-change
        //    (both open and done tasks), delete (open, done, absent), across lo (0..31) and hi (32..63).
        let unit_events = vec![
            // Insert open tasks in lo (3) and hi (45) for owner 1, and done task (12) for owner 1.
            StoreEvent::Put { id: 3, owner: 1, done: false },
            StoreEvent::Put { id: 45, owner: 1, done: false },
            StoreEvent::Put { id: 12, owner: 1, done: true },
            StoreEvent::QueryOpen { owner: 1 },
            // Owner-change on open task 45: owner 1 -> owner 4 (must remove from 1 and insert into 4!).
            StoreEvent::Assign { id: 45, owner: 4 },
            StoreEvent::QueryOpen { owner: 1 },
            StoreEvent::QueryOpen { owner: 4 },
            // Owner-change on DONE task 12: owner 1 -> owner 4 (must NOT appear in owner 4's open!).
            StoreEvent::Assign { id: 12, owner: 4 },
            StoreEvent::QueryOpen { owner: 4 },
            // Self-assign on open task 3 (must keep exact count = 1).
            StoreEvent::Assign { id: 3, owner: 1 },
            StoreEvent::QueryOpen { owner: 1 },
            // Overwrite via Put: task 3 -> done=true, owner 2.
            StoreEvent::Put { id: 3, owner: 2, done: true },
            StoreEvent::QueryOpen { owner: 1 },
            StoreEvent::QueryOpen { owner: 2 },
            // Overwrite via Put: reopen task 3 for owner 2.
            StoreEvent::Put { id: 3, owner: 2, done: false },
            StoreEvent::QueryOpen { owner: 2 },
            // Complete open task 45, then idempotently complete again, plus complete missing id 60.
            StoreEvent::Complete { id: 45 },
            StoreEvent::Complete { id: 45 },
            StoreEvent::Complete { id: 60 },
            StoreEvent::Assign { id: 60, owner: 5 },
            StoreEvent::QueryOpen { owner: 4 },
            // Remove open task 3, done task 45, and absent task 60.
            StoreEvent::Remove { id: 3 },
            StoreEvent::Remove { id: 45 },
            StoreEvent::Remove { id: 60 },
            StoreEvent::QueryOpen { owner: 2 },
            StoreEvent::QueryOpen { owner: 4 },
        ];

        let mut ref_model = StoreRefModel::new();
        let (ref_outs, ref_digest) = ref_model.run_trace(&unit_events);
        let scan_unit = run_store_plan_wasm(&scan_plan, &unit_events, 1_000_000).expect("scan unit");
        let ivm_unit = run_store_plan_wasm(&ivm_plan, &unit_events, 1_000_000).expect("ivm unit");
        assert_eq!(scan_unit.outputs, ref_outs);
        assert_eq!(ivm_unit.outputs, ref_outs);
        assert_eq!(scan_unit.digest, ref_digest);
        assert_eq!(ivm_unit.digest, ref_digest);

        // Cross-check unit trace against wrela_ir interpreter directly on store.wrela!
        let mut ir_state = initial_state(store_ir).expect("init store ir");
        for (&ev, &expected_out) in unit_events.iter().zip(ref_outs.iter()) {
            match ev {
                StoreEvent::Put { id, owner, done } => {
                    let mut rec = BTreeMap::new();
                    rec.insert("owner".to_owned(), Value::U32(owner));
                    rec.insert("done".to_owned(), Value::Bool(done));
                    let step = eval_machine_step(
                        store_ir,
                        &ir_state,
                        &EventCall {
                            name: "put".to_owned(),
                            args: vec![Value::U32(id), Value::Record(rec)],
                        },
                    )
                    .expect("ir put");
                    assert_eq!(step.reply, Value::Reply("Stored".to_owned()));
                    ir_state = step.next_state;
                }
                StoreEvent::Remove { id } => {
                    let step = eval_machine_step(
                        store_ir,
                        &ir_state,
                        &EventCall {
                            name: "remove".to_owned(),
                            args: vec![Value::U32(id)],
                        },
                    )
                    .expect("ir remove");
                    assert_eq!(step.reply, Value::Reply("Removed".to_owned()));
                    ir_state = step.next_state;
                }
                StoreEvent::Assign { id, owner } => {
                    let step = eval_machine_step(
                        store_ir,
                        &ir_state,
                        &EventCall {
                            name: "assign".to_owned(),
                            args: vec![Value::U32(id), Value::U32(owner)],
                        },
                    )
                    .expect("ir assign");
                    ir_state = step.next_state;
                }
                StoreEvent::Complete { id } => {
                    let step = eval_machine_step(
                        store_ir,
                        &ir_state,
                        &EventCall {
                            name: "complete".to_owned(),
                            args: vec![Value::U32(id)],
                        },
                    )
                    .expect("ir complete");
                    ir_state = step.next_state;
                }
                StoreEvent::QueryOpen { owner } => {
                    let view_val = eval_view(store_ir, &ir_state, "open", &[Value::U32(owner)])
                        .expect("ir view open");
                    let expected_set: BTreeSet<Value> =
                        expected_out.open_ids().into_iter().map(Value::U32).collect();
                    assert_eq!(view_val, Value::Set(expected_set));
                }
            }
        }

        // 2. Randomized trace equivalence: 4 seeds x 150 events = 600 randomized events!
        let mut lean_cases: Vec<(Vec<u8>, Vec<u8>, u64)> = Vec::new();
        for seed in [0x1111_u64, 0x2222, 0x3333, 0x4444] {
            let mut rng = SplitMix64::new(seed);
            let mut events = Vec::with_capacity(150);
            for _ in 0..150 {
                let kind = rng.next_u32() % 10;
                let id = rng.next_u32() % STORE_MAX_IDS;
                let owner = rng.next_u32() % STORE_MAX_USERS;
                let done = (rng.next_u32() & 3) == 0;
                let ev = match kind {
                    0..=2 => StoreEvent::Put { id, owner, done },
                    3 => StoreEvent::Remove { id },
                    4 | 5 => StoreEvent::Assign { id, owner },
                    6 => StoreEvent::Complete { id },
                    _ => StoreEvent::QueryOpen { owner },
                };
                events.push(ev);
            }
            let mut model = StoreRefModel::new();
            let (m_outs, m_digest) = model.run_trace(&events);
            let s_res = run_store_plan_wasm(&scan_plan, &events, 2_000_000).expect("rand scan");
            let i_res = run_store_plan_wasm(&ivm_plan, &events, 2_000_000).expect("rand ivm");
            assert_eq!(s_res.outputs, m_outs, "scan mismatch on seed {seed}");
            assert_eq!(i_res.outputs, m_outs, "ivm mismatch on seed {seed}");
            assert_eq!(s_res.digest, m_digest);
            assert_eq!(i_res.digest, m_digest);

            let encoded = encode_store_trace(&events[..40]);
            lean_cases.push((scan_plan.wasm.clone(), encoded.clone(), 500_000));
            lean_cases.push((ivm_plan.wasm.clone(), encoded, 500_000));
        }

        // 3. Perf benchmark on read-heavy trace: IVM/indexed MUST strictly beat full scan!
        let perf_trace = read_heavy_store_trace();
        let mut perf_ref = StoreRefModel::new();
        let (perf_outs, perf_digest) = perf_ref.run_trace(&perf_trace);
        let scan_perf =
            run_store_plan_wasm(&scan_plan, &perf_trace, 10_000_000).expect("scan perf");
        let ivm_perf = run_store_plan_wasm(&ivm_plan, &perf_trace, 10_000_000).expect("ivm perf");
        assert_eq!(scan_perf.outputs, perf_outs);
        assert_eq!(ivm_perf.outputs, perf_outs);
        assert_eq!(scan_perf.digest, perf_digest);
        assert_eq!(ivm_perf.digest, perf_digest);
        assert!(
            ivm_perf.fuel_used < scan_perf.fuel_used,
            "IVM Store fuel ({}) must be strictly lower than full scan ({})",
            ivm_perf.fuel_used,
            scan_perf.fuel_used
        );

        println!(
            "STORE_PERF scan_bytes={} ivm_bytes={} scan_fuel={} ivm_fuel={} speedup={:.2}x",
            scan_plan.code_size,
            ivm_plan.code_size,
            scan_perf.fuel_used,
            ivm_perf.fuel_used,
            scan_perf.fuel_used as f64 / ivm_perf.fuel_used as f64
        );

        // 4. Versioned DetWasm fixture conformance on BOTH Store wasm.mem modules (including unit + random + perf)!
        let unit_encoded = encode_store_trace(&unit_events);
        lean_cases.push((scan_plan.wasm.clone(), unit_encoded.clone(), 1_000_000));
        lean_cases.push((ivm_plan.wasm.clone(), unit_encoded, 1_000_000));
        let perf_encoded = encode_store_trace(&perf_trace);
        lean_cases.push((scan_plan.wasm.clone(), perf_encoded.clone(), 10_000_000));
        lean_cases.push((ivm_plan.wasm.clone(), perf_encoded, 10_000_000));

        assert_matches_detwasm_fixture("lower_store", &lean_cases);
    }

    #[test]
    fn universe_q16_aos_vs_fused_soa_epsilon_contract_lean_conformance_and_perf() {
        use crate::{
            encode_universe_trace, eval_universe_reference, lower_universe_aos,
            lower_universe_approx_symplectic, lower_universe_fused_soa, particle_batch_trace,
            q16_mul, q16_mul_i32_exact, run_universe_plan_wasm, validate_universe_plan,
            UniverseAccuracyContract, UniverseTrace, UniverseValidationError,
        };

        // 1. Verify exact bit-for-bit Q16 i32 decomposition against i64 shift on corners + 50,000 random pairs.
        let corners = [
            0,
            1,
            -1,
            65535,
            65536,
            -65535,
            -65536,
            -65537,
            i32::MIN,
            i32::MAX,
            i32::MIN + 1,
            i32::MAX - 1,
        ];
        for &a in &corners {
            for &b in &corners {
                assert_eq!(q16_mul(a, b), q16_mul_i32_exact(a, b), "corner ({a}, {b})");
            }
        }
        let mut rng = SplitMix64::new(0x5131_365f_554e_4956);
        for _ in 0..50_000 {
            let a = rng.next_u32() as i32;
            let b = rng.next_u32() as i32;
            assert_eq!(q16_mul(a, b), q16_mul_i32_exact(a, b));
        }

        let prog =
            compile_wrela_file(&machine_path("universe.wrela")).expect("compile universe.wrela");
        let u_ir = &prog.machines["Universe"];
        let deploy = &prog.deploys[0];
        let max_code_size = deploy.limits[0].normalized_value as usize;

        let aos_plan = lower_universe_aos(u_ir).expect("lower universe aos");
        let soa_plan = lower_universe_fused_soa(u_ir).expect("lower universe fused soa");
        let symp_plan = lower_universe_approx_symplectic(u_ir).expect("lower universe symplectic");
        assert!(aos_plan.code_size <= max_code_size);
        assert!(soa_plan.code_size <= max_code_size);
        assert!(symp_plan.code_size <= max_code_size);

        // 2. Cross-check single-particle trace against wrela_ir interpreter on universe.wrela.
        let single_ticks = vec![(65_536, 16_384), (-32_768, 8_192), (49_152, 32_768)];
        let ir_events: Vec<EventCall> = single_ticks
            .iter()
            .map(|&(a, dt)| EventCall {
                name: "tick".to_owned(),
                args: vec![Value::Q16(a), Value::Q16(dt)],
            })
            .collect();
        let ir_out = eval_machine_trace(u_ir, &ir_events).expect("ir universe trace");
        let single_trace = UniverseTrace {
            init_x: vec![0],
            init_v: vec![0],
            ticks: single_ticks,
        };
        let (rx, rv, _) = eval_universe_reference(&single_trace);
        assert_eq!(ir_out.final_state["x"], Value::Q16(rx[0]));
        assert_eq!(ir_out.final_state["v"], Value::Q16(rv[0]));

        // 3. Randomized trace equivalence across multiple seeds & particle counts (reference == AoS == fused SoA).
        let mut lean_cases: Vec<(Vec<u8>, Vec<u8>, u64)> = Vec::new();
        for (seed, n_particles) in [(0xa1u64, 1usize), (0xb2, 8), (0xc3, 16), (0xd4, 24)] {
            let mut trng = SplitMix64::new(seed);
            let init_x: Vec<i32> = (0..n_particles)
                .map(|_| (trng.next_u32() as i32) >> 12)
                .collect();
            let init_v: Vec<i32> = (0..n_particles)
                .map(|_| (trng.next_u32() as i32) >> 14)
                .collect();
            let ticks: Vec<(i32, i32)> = (0..12)
                .map(|_| {
                    let a = (trng.next_u32() as i32) >> 14;
                    let dt = ((trng.next_u32() & 0x3fff) + 256) as i32;
                    (a, dt)
                })
                .collect();
            let trace = UniverseTrace {
                init_x,
                init_v,
                ticks,
            };
            let (ref_x, ref_v, ref_digest) = eval_universe_reference(&trace);
            let aos_res = run_universe_plan_wasm(&aos_plan, &trace, 2_000_000).expect("aos rand");
            let soa_res = run_universe_plan_wasm(&soa_plan, &trace, 2_000_000).expect("soa rand");
            assert_eq!(aos_res.final_x, ref_x, "aos x mismatch seed={seed}");
            assert_eq!(aos_res.final_v, ref_v, "aos v mismatch seed={seed}");
            assert_eq!(soa_res.final_x, ref_x, "soa x mismatch seed={seed}");
            assert_eq!(soa_res.final_v, ref_v, "soa v mismatch seed={seed}");
            assert_eq!(aos_res.digest, ref_digest);
            assert_eq!(soa_res.digest, ref_digest);

            let enc = encode_universe_trace(&trace);
            lean_cases.push((aos_plan.wasm.clone(), enc.clone(), 2_000_000));
            lean_cases.push((soa_plan.wasm.clone(), enc.clone(), 2_000_000));
            lean_cases.push((symp_plan.wasm.clone(), enc, 2_000_000));
        }

        // 4. AccuracyContract validator: exact positive controls, negative control without contract,
        //    negative control with epsilon too tight, and positive control with explicit sufficient contract!
        let bench = particle_batch_trace();
        let aos_rep = validate_universe_plan(&aos_plan, &bench, None, 10_000_000)
            .expect("AoS must pass exact validation");
        let soa_rep = validate_universe_plan(&soa_plan, &bench, None, 10_000_000)
            .expect("fused SoA must pass exact validation");
        assert!(aos_rep.exact_match && aos_rep.max_pos_error_q16 == 0);
        assert!(soa_rep.exact_match && soa_rep.max_pos_error_q16 == 0);

        // Negative control 1: reject approximate symplectic plan when NO contract is declared!
        let err_no_contract = validate_universe_plan(&symp_plan, &bench, None, 10_000_000)
            .expect_err("approximate plan MUST be rejected without an explicit ε-contract");
        let observed_pos_err = match err_no_contract {
            UniverseValidationError::AccuracyContractViolated {
                max_pos_error_q16,
                has_explicit_contract,
                ..
            } => {
                assert!(!has_explicit_contract);
                assert!(max_pos_error_q16 > 0, "symplectic plan must differ from explicit Euler");
                max_pos_error_q16
            }
            other => panic!("unexpected error: {other:?}"),
        };

        // Negative control 2: reject approximate plan when explicit contract epsilon == 0!
        let zero_contract = UniverseAccuracyContract {
            name: "exact_zero",
            max_pos_error_q16: 0,
            max_vel_error_q16: 0,
        };
        assert!(validate_universe_plan(&symp_plan, &bench, Some(&zero_contract), 10_000_000).is_err());

        // Negative control 3: reject approximate plan when explicit contract epsilon < observed error!
        let tight_contract = UniverseAccuracyContract {
            name: "too_tight",
            max_pos_error_q16: observed_pos_err - 1,
            max_vel_error_q16: 0,
        };
        assert!(validate_universe_plan(&symp_plan, &bench, Some(&tight_contract), 10_000_000).is_err());

        // Positive control: accept approximate plan ONLY when explicit contract has sufficient epsilon!
        let explicit_eps_contract = UniverseAccuracyContract {
            name: "euler_accuracy",
            max_pos_error_q16: observed_pos_err + 16,
            max_vel_error_q16: 0,
        };
        let symp_rep =
            validate_universe_plan(&symp_plan, &bench, Some(&explicit_eps_contract), 10_000_000)
                .expect("approximate plan must pass under sufficient explicit ε-contract");
        assert!(!symp_rep.exact_match);
        assert_eq!(symp_rep.max_pos_error_q16, observed_pos_err);
        assert_eq!(symp_rep.max_vel_error_q16, 0);

        // 5. Perf: fused SoA MUST strictly beat AoS baseline in fuel!
        assert!(
            soa_rep.fuel_used < aos_rep.fuel_used,
            "fused SoA fuel ({}) must be strictly lower than AoS ({})",
            soa_rep.fuel_used,
            aos_rep.fuel_used
        );
        println!(
            "UNIVERSE_PERF aos_bytes={} soa_bytes={} symp_bytes={} aos_fuel={} soa_fuel={} speedup={:.2}x symp_pos_err_q16={}",
            aos_plan.code_size,
            soa_plan.code_size,
            symp_plan.code_size,
            aos_rep.fuel_used,
            soa_rep.fuel_used,
            aos_rep.fuel_used as f64 / soa_rep.fuel_used as f64,
            observed_pos_err
        );

        // 6. Versioned DetWasm fixture conformance on ALL THREE Universe wasm.mem modules (including bench trace)!
        let bench_enc = encode_universe_trace(&bench);
        lean_cases.push((aos_plan.wasm.clone(), bench_enc.clone(), 10_000_000));
        lean_cases.push((soa_plan.wasm.clone(), bench_enc.clone(), 10_000_000));
        lean_cases.push((symp_plan.wasm.clone(), bench_enc, 10_000_000));

        assert_matches_detwasm_fixture("lower_universe", &lean_cases);
    }
}
