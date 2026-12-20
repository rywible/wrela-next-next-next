#![forbid(unsafe_code)]

pub mod abi;
pub mod cas_proofs;
pub mod seats_wasm;
pub mod verify;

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

#[cfg(test)]
mod tests {
    use std::fs;
    use std::io::Write;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};

    use holw_core::core::Core;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::wasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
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

    fn metatheory_dir() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../metatheory")
    }

    fn path_with_elan() -> String {
        let base = std::env::var("PATH").unwrap_or_default();
        if let Ok(home) = std::env::var("HOME") {
            format!("{home}/.elan/bin:{base}")
        } else {
            base
        }
    }

    fn ensure_conformance_cli() -> PathBuf {
        let meta = metatheory_dir();
        let bin = meta.join(".lake/build/bin/conformance_cli");
        if bin.is_file() {
            return bin;
        }
        let out = Command::new("lake")
            .arg("build")
            .arg("conformance_cli")
            .current_dir(&meta)
            .env("PATH", path_with_elan())
            .output()
            .expect("invoke `lake build conformance_cli`");
        assert!(
            out.status.success(),
            "lake build conformance_cli failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        bin
    }

    fn to_hex_lower(bytes: &[u8]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut s = String::with_capacity(bytes.len() * 2);
        for &b in bytes {
            s.push(HEX[(b >> 4) as usize] as char);
            s.push(HEX[(b & 0x0f) as usize] as char);
        }
        s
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
            VmOutcome::Trap(t) => format!("TRAP {} {fuel_used}", trap_tag(t)),
        }
    }

    fn run_lean_batch(cli_path: &Path, cases: &[(Vec<u8>, Vec<u8>, u64)]) -> Vec<String> {
        let mut payload = String::with_capacity(cases.len() * 128);
        for (wasm, inp, fuel) in cases {
            payload.push_str(&to_hex_lower(wasm));
            payload.push(' ');
            payload.push_str(&to_hex_lower(inp));
            payload.push(' ');
            payload.push_str(&fuel.to_string());
            payload.push('\n');
        }
        let mut child = Command::new(cli_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn conformance_cli");
        {
            let mut stdin = child.stdin.take().expect("open stdin");
            stdin
                .write_all(payload.as_bytes())
                .expect("write conformance batch");
        }
        let output = child.wait_with_output().expect("wait conformance_cli");
        assert!(
            output.status.success(),
            "conformance_cli failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout)
            .expect("utf8")
            .lines()
            .map(str::to_owned)
            .collect()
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

        let cli = ensure_conformance_cli();
        let lean_lines = run_lean_batch(&cli, &batch);
        assert_eq!(lean_lines.len(), batch.len());

        for (idx, ((wasm, inp, fuel), lean_line)) in batch.iter().zip(lean_lines.iter()).enumerate() {
            let module = parse_det_wasm(wasm).expect("parse wasm");
            let run = eval_module_bytes(&module, inp, *fuel);
            let rust_line = format_rust_run(run.outcome, run.fuel_used);
            assert_eq!(
                &rust_line, lean_line,
                "Rust vs Lean conformance mismatch at case #{idx}"
            );
        }
    }
}
