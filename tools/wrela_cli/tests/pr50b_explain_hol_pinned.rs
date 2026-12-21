//! Stage 4 PR-50b: Integration tests for `wrela explain --hol [--check-pinned] [--json]`
//! against all pinned `specs/contracts/*.hol` formulas.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use holw_sdk::v2::parse_hol_v2;
use wrela_cli::explain_hol::{check_pinned_hol, elaborate_wrela_file_to_hol};
use wrela_cli::{execute_command, execute_command_with_status, parse_cli_args};

const ALL_WRELA_CONTRACTS: [&str; 8] = [
    "seats",
    "store",
    "universe",
    "durable_store",
    "renderer",
    "history",
    "observatory",
    "wrapping_i32",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr50b_explain_{tag}_{pid}_{n}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_cli_status(args: &[&str]) -> Result<(String, i32), String> {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    let cmd = parse_cli_args(&owned)?;
    execute_command_with_status(&cmd)
}

#[test]
fn positive_all_specs_contracts_match_pinned_hol_text_json_and_dir() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");

    for stem in ALL_WRELA_CONTRACTS {
        let wrela_path = contracts_dir.join(format!("{stem}.wrela"));
        let hol_path = contracts_dir.join(format!("{stem}.hol"));
        let wrela_str = wrela_path.to_string_lossy().into_owned();
        let hol_str = hol_path.to_string_lossy().into_owned();

        // 1. Direct pinned .hol pin reference via holw_sdk::v2
        let pinned_raw = fs::read_to_string(&hol_path).expect("read pinned .hol");
        let parsed = parse_hol_v2(&pinned_raw, true)
            .unwrap_or_else(|e| panic!("parse_hol_v2 failed on {stem}.hol: {e}"));
        let expected_pin = parsed.pin.to_hex();

        // 2. `wrela explain <contract>.wrela --hol` prints exact canonical bytes
        let (hol_out, code) = run_cli_status(&["wrela", "explain", &wrela_str, "--hol"])
            .unwrap_or_else(|e| panic!("explain --hol failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: explain --hol non-zero");
        assert_eq!(
            hol_out, pinned_raw,
            "{stem}: elaborated --hol output must match specs/contracts/{stem}.hol byte-for-byte"
        );

        // 3. `wrela explain <contract>.wrela --hol --check-pinned`
        let (text_out, code) =
            run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
                .unwrap_or_else(|e| panic!("explain --hol --check-pinned failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: expected exit 0");
        assert!(
            text_out.contains("exact_match=true") && text_out.contains(&expected_pin),
            "{stem}: unexpected text output: {text_out}"
        );

        // 4. `wrela explain <contract>.wrela --hol --check-pinned --json`
        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--json",
        ])
        .unwrap_or_else(|e| panic!("explain --hol --check-pinned --json failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: expected JSON exit 0");
        assert!(json_out.contains(r#""ok":true"#), "{stem}: {json_out}");
        assert!(
            json_out.contains(r#""exact_match":true"#),
            "{stem}: {json_out}"
        );
        assert!(
            json_out.contains(&format!(r#""expected_pin":"{expected_pin}""#)),
            "{stem}: {json_out}"
        );
        assert!(
            json_out.contains(&format!(r#""actual_pin":"{expected_pin}""#)),
            "{stem}: {json_out}"
        );
        assert!(
            json_out.contains(r#""first_diff_byte":null"#),
            "{stem}: {json_out}"
        );
        assert!(json_out.contains(r#""error":null"#), "{stem}: {json_out}");

        // 5. `--pinned <file.hol>` explicit override
        let (_, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--pinned",
            &hol_str,
        ])
        .unwrap_or_else(|e| panic!("explain --hol --pinned failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: explicit --pinned failed");

        // 6. Renamed orphan copy in temp dir with `--pinned <specs/contracts/stem.hol>`
        let orphan_dir = TempDir::new(&format!("orphan_copy_{stem}"));
        let orphan_copy = orphan_dir.path().join("copy.wrela");
        fs::copy(&wrela_path, &orphan_copy).expect("copy to orphan");
        let orphan_str = orphan_copy.to_string_lossy().into_owned();
        let (orphan_out, orphan_code) = run_cli_status(&[
            "wrela",
            "explain",
            &orphan_str,
            "--hol",
            "--check-pinned",
            "--pinned",
            &hol_str,
        ])
        .unwrap_or_else(|e| panic!("orphan copy check failed on {stem}: {e}"));
        assert_eq!(orphan_code, 0, "{stem}: orphan copy non-zero");
        assert!(
            orphan_out.contains("exact_match=true"),
            "{stem}: orphan copy unexpected output: {orphan_out}"
        );

        println!("VERIFIED {stem}.wrela == {stem}.hol | pin={expected_pin}");
    }

    // 6. Directory batch mode: `wrela explain specs/contracts --hol --check-pinned --json`
    let dir_str = contracts_dir.to_string_lossy().into_owned();
    let (batch_json, batch_code) = run_cli_status(&[
        "wrela",
        "explain",
        &dir_str,
        "--hol",
        "--check-pinned",
        "--json",
    ])
    .expect("batch directory check");
    assert_eq!(batch_code, 0, "batch check failed: {batch_json}");
    assert!(batch_json.contains(r#""ok":true"#));
    assert!(batch_json.contains(r#""count":8"#));
}

#[test]
fn negative_1_char_wrela_semantic_mutations_fail_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("wrela_mutations");

    // Case A: 1-character constant mutation in seats.wrela (`0..3` -> `0..4`)
    {
        let dst_wrela = tmp.path().join("seats.wrela");
        let dst_hol = tmp.path().join("seats.hol");
        let orig = fs::read_to_string(contracts_dir.join("seats.wrela")).unwrap();
        let mutated = orig.replacen("0..3", "0..4", 1);
        assert_ne!(orig, mutated);
        fs::write(&dst_wrela, &mutated).unwrap();
        fs::copy(contracts_dir.join("seats.hol"), &dst_hol).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let err = run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
            .expect_err("mutated seats.wrela (0..3 -> 0..4) MUST fail closed");
        assert!(
            err.contains("differs from pinned"),
            "expected clear mismatch diagnostic, got: {err}"
        );

        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--json",
        ])
        .expect("json mode returns structured error with non-zero code");
        assert_ne!(code, 0);
        assert!(json_out.contains(r#""ok":false"#), "{json_out}");
        assert!(json_out.contains(r#""exact_match":false"#), "{json_out}");
        assert!(!json_out.contains(r#""first_diff_byte":null"#), "{json_out}");
    }

    // Case B: 1-character invariant operator mutation in seats.wrela (`<=` -> `==`)
    {
        let dst_wrela = tmp.path().join("seats_inv.wrela");
        let dst_hol = tmp.path().join("seats_inv.hol");
        let orig = fs::read_to_string(contracts_dir.join("seats.wrela")).unwrap();
        let mutated = orig.replacen("taken <= Seat.all", "taken == Seat.all", 1);
        assert_ne!(orig, mutated);
        fs::write(&dst_wrela, &mutated).unwrap();
        fs::copy(contracts_dir.join("seats.hol"), &dst_hol).unwrap();

        let res = check_pinned_hol(&dst_wrela, None);
        assert!(!res.ok, "mutated invariant MUST fail closed");
        assert!(!res.exact_match);
        assert!(res.first_diff_byte.is_some());
    }

    // Case C: 1-character arithmetic mutation in wrapping_i32.wrela (`(x + 0) * 1` -> `(x + 1) * 1`)
    {
        let dst_wrela = tmp.path().join("wrapping_i32.wrela");
        let dst_hol = tmp.path().join("wrapping_i32.hol");
        let orig = fs::read_to_string(contracts_dir.join("wrapping_i32.wrela")).unwrap();
        let mutated = orig.replacen("(x + 0) * 1", "(x + 1) * 1", 1);
        assert_ne!(orig, mutated);
        fs::write(&dst_wrela, &mutated).unwrap();
        fs::copy(contracts_dir.join("wrapping_i32.hol"), &dst_hol).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let err = run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
            .expect_err("mutated wrapping_i32.wrela MUST fail closed");
        assert!(
            err.contains("differs from pinned"),
            "expected clear mismatch diagnostic, got: {err}"
        );

        let hol_mut = elaborate_wrela_file_to_hol(&dst_wrela).expect("elaborate mutated");
        let hol_orig =
            elaborate_wrela_file_to_hol(&contracts_dir.join("wrapping_i32.wrela")).unwrap();
        assert_ne!(hol_mut.pin, hol_orig.pin);
    }
}

#[test]
fn negative_1_byte_hol_tamper_body_and_pin_fail_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("hol_tamper");

    let orig_hol = fs::read_to_string(contracts_dir.join("seats.hol")).unwrap();

    // 1. 1-byte body tamper
    {
        let dst_wrela = tmp.path().join("body_tamper.wrela");
        let dst_hol = tmp.path().join("body_tamper.hol");
        fs::copy(contracts_dir.join("seats.wrela"), &dst_wrela).unwrap();

        let idx = orig_hol.find("0x301b1040").expect("0x301b1040 in seats.hol");
        let mut tampered = orig_hol.clone();
        tampered.replace_range(idx..idx + 10, "0x301b104f");
        fs::write(&dst_hol, &tampered).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let err = run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
            .expect_err("1-byte .hol body tamper MUST fail closed");
        assert!(
            err.contains("pin mismatch") || err.contains("verification failed"),
            "unexpected error: {err}"
        );
    }

    // 2. 1-byte pin tamper
    {
        let dst_wrela = tmp.path().join("pin_tamper.wrela");
        let dst_hol = tmp.path().join("pin_tamper.hol");
        fs::copy(contracts_dir.join("seats.wrela"), &dst_wrela).unwrap();

        let pin_pos = orig_hol.rfind("(pin ").expect("(pin in seats.hol") + 5;
        let mut tampered = orig_hol.clone();
        let repl = if &orig_hol[pin_pos..pin_pos + 1] == "0" {
            "1"
        } else {
            "0"
        };
        tampered.replace_range(pin_pos..pin_pos + 1, repl);
        fs::write(&dst_hol, &tampered).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--json",
        ])
        .expect("json status");
        assert_ne!(code, 0);
        assert!(json_out.contains(r#""ok":false"#), "{json_out}");
        assert!(json_out.contains("pin mismatch"), "{json_out}");
    }
}

#[test]
fn negative_missing_pinned_hol_fails_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("missing_hol");

    let dst_wrela = tmp.path().join("orphan_seats.wrela");
    fs::copy(contracts_dir.join("seats.wrela"), &dst_wrela).unwrap();

    let wrela_str = dst_wrela.to_string_lossy().into_owned();
    let owned: Vec<String> = [
        "wrela",
        "explain",
        &wrela_str,
        "--hol",
        "--check-pinned",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    let cmd = parse_cli_args(&owned).unwrap();
    let err = execute_command(&cmd).expect_err("missing .hol MUST fail closed");
    assert!(
        err.contains("missing or unreadable pinned .hol"),
        "unexpected error: {err}"
    );

    let (json_out, code) = run_cli_status(&[
        "wrela",
        "explain",
        &wrela_str,
        "--hol",
        "--check-pinned",
        "--json",
    ])
    .expect("json status");
    assert_ne!(code, 0);
    assert!(json_out.contains(r#""ok":false"#), "{json_out}");
    assert!(json_out.contains("missing or unreadable pinned .hol"), "{json_out}");
}

#[test]
fn negative_adversarial_semantic_mutations_all_8_contracts_fail_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("adversarial_all8");

    // (contract_stem, case_label, needle, replacement)
    let cases: &[(&str, &str, &str, &str)] = &[
        // --- store (8) ---
        ("store", "open_filter_drop_not", "and not t.done", "and t.done"),
        (
            "store",
            "complete_drop_guard",
            "  on complete(id: Id) {\n    require id in tasks else Missing\n",
            "  on complete(id: Id) {\n",
        ),
        ("store", "complete_done_false", "done: true", "done: false"),
        ("store", "put_reply_renamed", "reply Stored", "reply Xxxxxx"),
        (
            "store",
            "complete_guard_reply_renamed",
            "  on complete(id: Id) {\n    require id in tasks else Missing",
            "  on complete(id: Id) {\n    require id in tasks else Missing2",
        ),
        ("store", "inv_rhs_tautology", "all_ids <= Id.all", "all_ids <= all_ids"),
        (
            "store",
            "remove_clears_all",
            "next tasks = tasks.without(id)",
            "next tasks = {}",
        ),
        (
            "store",
            "assign_forces_done_true",
            "owner: owner, done: tasks[id].done",
            "owner: owner, done: true",
        ),
        // --- history (6) ---
        ("history", "record_count_plus_2", "count + 1", "count + 2"),
        ("history", "record_guard_le", "count < capacity", "count <= capacity"),
        ("history", "clear_count_1", "next count = 0", "next count = 1"),
        ("history", "is_full_gt", "count >= capacity", "count > capacity"),
        ("history", "inv_strict_lt", "invariant count <= capacity", "invariant count < capacity"),
        ("history", "record_reply_renamed", "reply Recorded", "reply Rec0rded"),
        // --- observatory (6) ---
        ("observatory", "step_guard_dt_gt_1", "dt > 0", "dt > 1"),
        ("observatory", "reset_calls_universe_tick", "history.clear()", "universe.tick(0, 1)"),
        (
            "observatory",
            "step_records_velocity",
            "history.record(current_position)",
            "history.record(current_velocity)",
        ),
        (
            "observatory",
            "drift_add_instead_of_sub",
            "current_position - last_recorded",
            "current_position + last_recorded",
        ),
        (
            "observatory",
            "inv_bound_15",
            "invariant recorded_count <= 16",
            "invariant recorded_count <= 15",
        ),
        ("observatory", "step_reply_renamed", "reply Observed", "reply Obs3rved"),
        // --- durable_store (7) ---
        ("durable_store", "write_lsn_plus_2", "next lsn = lsn + 1", "next lsn = lsn + 2"),
        ("durable_store", "write_delete_fsync_emit", "    emit Fsync(lsn + 1)\n", ""),
        ("durable_store", "crash_keeps_lsn", "next lsn = durable_lsn", "next lsn = lsn"),
        ("durable_store", "fsync_guard_lt", "upto_lsn <= lsn", "upto_lsn < lsn"),
        (
            "durable_store",
            "fsync_respond_status_0",
            "emit Respond(upto_lsn, 1)",
            "emit Respond(upto_lsn, 0)",
        ),
        (
            "durable_store",
            "inv_strict_lt",
            "invariant durable_never_exceeds_lsn: durable_lsn <= lsn",
            "invariant durable_never_exceeds_lsn: durable_lsn < lsn",
        ),
        ("durable_store", "write_reply_renamed", "reply Pending", "reply Pend1ng"),
        // --- renderer (7) ---
        ("renderer", "init_sprite_x_1", "state sprite_x: U32 = 0", "state sprite_x: U32 = 1"),
        ("renderer", "draw_guard_x_lt", "x + w <= width", "x + w < width"),
        (
            "renderer",
            "draw_frame_id_plus_2",
            "  on draw_rect(x: U32, y: U32, w: U32, h: U32, color: Color) {\n    require x + w <= width else OutOfBounds\n    require y + h <= height else OutOfBounds\n    next frame_id = frame_id + 1",
            "  on draw_rect(x: U32, y: U32, w: U32, h: U32, color: Color) {\n    require x + w <= width else OutOfBounds\n    require y + h <= height else OutOfBounds\n    next frame_id = frame_id + 2",
        ),
        (
            "renderer",
            "inv_x_against_height",
            "invariant sprite_in_bounds_x: sprite_x + sprite_w <= width",
            "invariant sprite_in_bounds_x: sprite_x + sprite_w <= height",
        ),
        (
            "renderer",
            "inv_y_strict_lt",
            "invariant sprite_in_bounds_y: sprite_y + sprite_h <= height",
            "invariant sprite_in_bounds_y: sprite_y + sprite_h < height",
        ),
        ("renderer", "clear_bg_color_0", "next bg_color = color", "next bg_color = 0"),
        ("renderer", "draw_reply_renamed", "reply Presented", "reply Pres3nted"),
        // --- seats (2 additional; 2 already covered above) ---
        ("seats", "reserve_reply_renamed", "reply Booked", "reply Bokked"),
        (
            "seats",
            "reserve_guard_reply_renamed",
            "require s in free else Busy",
            "require s in free else Full",
        ),
        // --- universe (4) ---
        ("universe", "euler_acc_v_minus_pos", "abs(x - position)", "abs(v - position)"),
        ("universe", "position_view_v", "view position: Q16 = x", "view position: Q16 = v"),
        ("universe", "tick_guard_gt", "require dt >= 0 else InvalidDt", "require dt > 0 else InvalidDt"),
        ("universe", "tick_reply_renamed", "reply Stepped", "reply St3pped"),
        // --- wrapping_i32 (3 additional; 1 already covered above) ---
        ("wrapping_i32", "eval_reply_renamed", "reply Ok", "reply Done"),
        ("wrapping_i32", "out_view_plus_1", "view out: U32 = acc", "view out: U32 = acc + 1"),
        ("wrapping_i32", "acc_init_1", "state acc: U32 = 0", "state acc: U32 = 1"),
    ];

    let mut passed_fail_closed = 0usize;
    for (idx, (stem, label, needle, replacement)) in cases.iter().enumerate() {
        let orig = fs::read_to_string(contracts_dir.join(format!("{stem}.wrela")))
            .unwrap_or_else(|e| panic!("read {stem}.wrela: {e}"));
        assert!(
            orig.contains(needle),
            "[{stem}:{label}] needle `{needle}` not found in {stem}.wrela"
        );
        let mutated = orig.replacen(needle, replacement, 1);
        assert_ne!(orig, mutated, "[{stem}:{label}] mutation was a no-op");

        let dst_wrela = tmp.path().join(format!("{idx:02}_{stem}_{label}.wrela"));
        let pinned_hol = contracts_dir.join(format!("{stem}.hol"));
        fs::write(&dst_wrela, &mutated).unwrap();

        // Direct API check
        let res = check_pinned_hol(&dst_wrela, Some(&pinned_hol));
        assert!(
            !res.ok && !res.exact_match,
            "[{stem}:{label}] MUTATION SILENTLY PASSED! res={res:?}"
        );

        // CLI text mode must return Err
        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let hol_str = pinned_hol.to_string_lossy().into_owned();
        let text_res = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--pinned",
            &hol_str,
        ]);
        assert!(
            text_res.is_err(),
            "[{stem}:{label}] CLI text mode MUST fail closed, got {text_res:?}"
        );

        // CLI JSON mode must return non-zero exit with ok:false
        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--pinned",
            &hol_str,
            "--json",
        ])
        .unwrap_or_else(|e| panic!("[{stem}:{label}] JSON mode unexpected Err: {e}"));
        assert_ne!(code, 0, "[{stem}:{label}] JSON mode exit code must be non-zero");
        assert!(
            json_out.contains(r#""ok":false"#),
            "[{stem}:{label}] JSON mode must report ok:false: {json_out}"
        );

        passed_fail_closed += 1;
    }

    assert_eq!(passed_fail_closed, cases.len());
    println!(
        "VERIFIED {passed_fail_closed}/{} adversarial semantic mutations across all 8 contracts FAIL CLOSED",
        cases.len()
    );
}

#[test]
fn negative_metadata_type_deploy_and_invariant_name_mutations_fail_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("cat_b_metadata_all8");

    enum MutOp<'a> {
        Replace(&'a str, &'a str),
        Append(&'a str),
    }

    let cases: &[(&str, &str, MutOp<'_>)] = &[
        // --- 1. prog.machines & deploy count checks (4) ---
        (
            "seats",
            "extra_machine_decl",
            MutOp::Append("\nmachine Extra {\n  on noop() { reply Ok }\n}\n"),
        ),
        (
            "observatory",
            "extra_machine_decl",
            MutOp::Append("\nmachine Extra {\n  on noop() { reply Ok }\n}\n"),
        ),
        (
            "history",
            "unexpected_deploy_block",
            MutOp::Append("\ndeploy History on wasm.mem {\n  require code_size <= 8 KiB\n}\n"),
        ),
        (
            "seats",
            "duplicate_deploy_block",
            MutOp::Append("\ndeploy Seats on wasm.narrow {\n  require code_size <= 2 KiB\n}\n"),
        ),
        // --- 2. deploy target, limit operator, objective, and effect_equiv validation (9) ---
        (
            "seats",
            "deploy_limit_op_lt",
            MutOp::Replace("require code_size <= 2 KiB", "require code_size < 2 KiB"),
        ),
        (
            "seats",
            "deploy_objective_direction_minimize",
            MutOp::Replace("maximize completed_requests", "minimize completed_requests"),
        ),
        (
            "seats",
            "deploy_objective_metric_renamed",
            MutOp::Replace("maximize completed_requests", "maximize fuel_used"),
        ),
        (
            "seats",
            "deploy_objective_trace_renamed",
            MutOp::Replace("over box_office_trace", "over other_trace"),
        ),
        (
            "store",
            "deploy_target_changed",
            MutOp::Replace("deploy Store on wasm.mem", "deploy Store on wasm.simd"),
        ),
        (
            "universe",
            "deploy_objective_direction_maximize",
            MutOp::Replace("minimize fuel_used", "maximize fuel_used"),
        ),
        (
            "renderer",
            "deploy_memory_limit_op_lt",
            MutOp::Replace("require memory <= 6 MiB", "require memory < 6 MiB"),
        ),
        (
            "wrapping_i32",
            "deploy_objective_trace_renamed",
            MutOp::Replace("over wrapping_i32_trace", "over other_trace"),
        ),
        (
            "durable_store",
            "deploy_drop_effect_equiv",
            MutOp::Replace(
                "deploy DurableStore on wasm.mem {\n  require code_size <= 8 KiB\n  effect_equiv durable_before_reply(max_batch_ticks = 8)\n",
                "deploy DurableStore on wasm.mem {\n  require code_size <= 8 KiB\n",
            ),
        ),
        // --- 3. type, buffer, effect-signature, & record validation (12) ---
        (
            "seats",
            "state_taken_set_u32",
            MutOp::Replace("state taken: Set<Seat> = {}", "state taken: Set<U32> = {}"),
        ),
        (
            "seats",
            "reserve_param_u32",
            MutOp::Replace("on reserve(s: Seat)", "on reserve(s: U32)"),
        ),
        (
            "store",
            "task_record_field_order_swapped",
            MutOp::Replace(
                "type Task = { owner: User, done: Bool }",
                "type Task = { done: Bool, owner: User }",
            ),
        ),
        (
            "store",
            "task_record_owner_u32",
            MutOp::Replace(
                "type Task = { owner: User, done: Bool }",
                "type Task = { owner: U32, done: Bool }",
            ),
        ),
        (
            "store",
            "state_tasks_map_key_u32",
            MutOp::Replace(
                "state tasks: Map<Id, Task> = {}",
                "state tasks: Map<U32, Task> = {}",
            ),
        ),
        (
            "store",
            "view_open_param_u32",
            MutOp::Replace("view open(owner: User)", "view open(owner: U32)"),
        ),
        (
            "store",
            "assign_owner_param_u32",
            MutOp::Replace("on assign(id: Id, owner: User)", "on assign(id: Id, owner: U32)"),
        ),
        (
            "durable_store",
            "type_val_q16",
            MutOp::Replace("type Val = U32", "type Val = Q16"),
        ),
        (
            "durable_store",
            "effect_fsync_param_renamed",
            MutOp::Replace("effect Fsync(upto_lsn: U32)", "effect Fsync(bogus_arg: U32)"),
        ),
        (
            "durable_store",
            "effect_respond_status_q16",
            MutOp::Replace(
                "effect Respond(req_id: ReqId, status: U32)",
                "effect Respond(req_id: ReqId, status: Q16)",
            ),
        ),
        (
            "renderer",
            "buffer_elem_bytes",
            MutOp::Replace(
                "buffer framebuffer: U32[1310720]",
                "buffer framebuffer: Bytes[1310720]",
            ),
        ),
        (
            "renderer",
            "effect_present_frame_param_renamed",
            MutOp::Replace("dirty_h: U32)", "dirty_height: U32)"),
        ),
        // --- 4. strict invariant names (3) ---
        (
            "renderer",
            "invariant_x_renamed",
            MutOp::Replace("invariant sprite_in_bounds_x:", "invariant sprite_x_ok:"),
        ),
        (
            "durable_store",
            "invariant_renamed",
            MutOp::Replace("invariant durable_never_exceeds_lsn:", "invariant durable_ok:"),
        ),
        (
            "history",
            "unnamed_invariant_named_inv_0",
            MutOp::Replace(
                "invariant count <= capacity",
                "invariant inv_0: count <= capacity",
            ),
        ),
    ];

    let mut passed_fail_closed = 0usize;
    for (idx, (stem, label, op)) in cases.iter().enumerate() {
        let orig = fs::read_to_string(contracts_dir.join(format!("{stem}.wrela")))
            .unwrap_or_else(|e| panic!("read {stem}.wrela: {e}"));
        let mutated = match op {
            MutOp::Replace(needle, replacement) => {
                assert!(
                    orig.contains(needle),
                    "[{stem}:{label}] needle `{needle}` not found in {stem}.wrela"
                );
                orig.replacen(needle, replacement, 1)
            }
            MutOp::Append(suffix) => format!("{orig}{suffix}"),
        };
        assert_ne!(orig, mutated, "[{stem}:{label}] mutation was a no-op");

        let dst_wrela = tmp.path().join(format!("catb_{idx:02}_{stem}_{label}.wrela"));
        let pinned_hol = contracts_dir.join(format!("{stem}.hol"));
        fs::write(&dst_wrela, &mutated).unwrap();

        let res = check_pinned_hol(&dst_wrela, Some(&pinned_hol));
        assert!(
            !res.ok && !res.exact_match,
            "[{stem}:{label}] CAT-B MUTATION SILENTLY PASSED! res={res:?}"
        );

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let hol_str = pinned_hol.to_string_lossy().into_owned();
        let text_res = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--pinned",
            &hol_str,
        ]);
        assert!(
            text_res.is_err(),
            "[{stem}:{label}] CLI text mode MUST fail closed, got {text_res:?}"
        );

        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--pinned",
            &hol_str,
            "--json",
        ])
        .unwrap_or_else(|e| panic!("[{stem}:{label}] JSON mode unexpected Err: {e}"));
        assert_ne!(code, 0, "[{stem}:{label}] JSON mode exit code must be non-zero");
        assert!(
            json_out.contains(r#""ok":false"#),
            "[{stem}:{label}] JSON mode must report ok:false: {json_out}"
        );

        passed_fail_closed += 1;
    }

    assert_eq!(passed_fail_closed, cases.len());
    println!(
        "VERIFIED {passed_fail_closed}/{} Category-B/Extra metadata/type/deploy/invariant-name mutations FAIL CLOSED",
        cases.len()
    );
}
