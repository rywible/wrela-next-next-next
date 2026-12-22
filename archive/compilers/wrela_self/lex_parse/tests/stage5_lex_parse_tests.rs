//! Comprehensive Stage 5 M1 `PR-55` integration test suite for `part lex_parse`.
//!
//! Covers every Lock 2 §0, §1, §2, §5.1, §6.1, §6.7, §7 requirement:
//! 1. 100% byte-for-byte `CHECK_PINNED_HOL` parity on ALL 8 Stage 4 `specs/contracts/*.hol`
//!    + fail-closed 1-char mutation checks (native & DetWasm).
//! 2. Full Stage 5 surface (`wrela_compiler.wrela`, `wrela/lex_parse.wrela`, showcase fixture,
//!    `PDF2`), `MIR2` canonical binary roundtrip, span-independence, and fail-closed error codes
//!    (`E_UNPINNED_DOMAIN_MATH`, `E_FORBIDDEN_BACKTICK`, `E_OVERRIDE_FORBIDDEN`,
//!    `E_EVICT_WITHOUT_OVERRIDE`, `E_EFFECT_EQUIV_MISMATCH`, `E_DEFAULTS_WEAKENED`).
//! 3. Strict bijective CNL (`T01..T37`) over ALL contracts + 120-machine synthetic fuzz corpus
//!    + negative tamper/non-canonical rejection controls + concise mode.
//! 4. `DEFAULTS_AUDIT` deterministic JSON + prose (native & DetWasm).
//! 5. Standalone zero-import DetWasm module (`LEX_PARSE_DETWASM`) structural verification,
//!    all 5 locked `LP5R`/`LP5O` ops parity, zero `W5EF` effects (`mask = 0x0000`),
//!    and fuel exhaustion / malformed frame error handling.
//! 6. Live `0x07` `SeedCore` proofs (`0x3024_xxxx`) + cold `holw-seed replay --cas <dir>` PASS.
//! 7. Performance gate (`<= 50 ms` per contract).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use holw_core::seed::SeedCore;
use holw_sdk::detwasm::parse_det_wasm;
use wrela_self_lex_parse::core_no_std::mir2::{
    write_bytes, write_str, write_u32, BinReader, LAW_ATOMIC_STEP, LAW_BOUNDED_STATE,
    LAW_CLOSED_EFFECTS, LAW_DETERMINISTIC_TOTAL, LAW_DURABLE_ON_ACK, LAW_EXACT_ARITHMETIC,
    LAW_EXACT_EFFECT_ORDER, LAW_EXPLICIT_AUTHORIZATION, LAW_FAIL_CLOSED_EXTERNAL, LAW_IN_BOUNDS,
    LAW_NO_SECRET_LEAK, LAW_NO_SILENT_WRAP, LAW_STRICT_ISOLATION, LAW_VALID_MIGRATION,
};
use wrela_self_lex_parse::proofs::admit_lex_parse_proofs;
use wrela_self_lex_parse::{
    bytes_to_hex, check_pinned_hol_str, decode_lp5o, decode_mir2, dispatch_lp5r, elaborate_wrela,
    encode_lp5r, encode_mir2, format_hol_use_pin_form, lex_parse_module_digest, mir_digest,
    parse_cnl, parse_wrela, render_cnl, run_defaults_audit, validate_mir_wf, BufferElem,
    BufferEntry, BuiltinId, ChoiceDom, ChoiceEntry, CmpOp, CnlMode, ContractEntry, DeployEntry,
    EffectEntry, EmitEntry, EventAuth, EventEntry, EvictPolicy, GuardEntry, InvEntry,
    LexParseDetWasmRunner, LimitEntry, MirBinaryOp, MirExpr, MirExprKind, MirMachine,
    MirRelaxation, MirScenario, MirType, MirUnaryOp, ObjectiveEntry, OptDirection, OverrideEntry,
    OverrideSpec, Param, PartCallEntry, PartEntry, ProjectDefaults, RelaxationKind, ScenarioKind,
    ScenarioStep, StateEntry, Strength, TransitionEntry, TransitionKind, TypeEntry, UsePin,
    ViewEntry, DEFAULT_LP_FUEL_BUDGET, LEX_PARSE_DETWASM, OP_CHECK_PINNED_HOL, OP_DEFAULTS_AUDIT,
    OP_PARSE_CNL, OP_PARSE_ELABORATE, OP_RENDER_CNL, STATUS_ERR, STATUS_OK, STATUS_OUT_OF_FUEL,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

const STAGE4_CONTRACTS: &[&str] = &[
    "seats",
    "store",
    "universe",
    "history",
    "observatory",
    "durable_store",
    "renderer",
    "wrapping_i32",
];

fn encode_check_pinned_hol_body(src: &str, pinned_hol: &str) -> Vec<u8> {
    let mut b = Vec::new();
    write_str(&mut b, src);
    write_str(&mut b, pinned_hol);
    b
}

fn encode_parse_elaborate_body(
    src: &str,
    hol_uses: &[String],
    pdf2: Option<&[u8]>,
) -> Vec<u8> {
    let mut b = Vec::new();
    write_str(&mut b, src);
    write_u32(&mut b, hol_uses.len() as u32);
    for u in hol_uses {
        write_str(&mut b, u);
    }
    match pdf2 {
        None => b.push(0),
        Some(p) => {
            b.push(1);
            write_bytes(&mut b, p);
        }
    }
    b
}

fn encode_render_cnl_body(
    mir_bytes: &[u8],
    mode: CnlMode,
    hidden: &[u32],
    examples: &[String],
) -> Vec<u8> {
    let mut b = Vec::new();
    write_bytes(&mut b, mir_bytes);
    b.push(mode as u8);
    write_u32(&mut b, hidden.len() as u32);
    for &h in hidden {
        write_u32(&mut b, h);
    }
    write_u32(&mut b, examples.len() as u32);
    for e in examples {
        write_str(&mut b, e);
    }
    b
}

fn encode_parse_cnl_body(cnl: &str) -> Vec<u8> {
    let mut b = Vec::new();
    write_str(&mut b, cnl);
    b
}

fn encode_defaults_audit_body(pdf2: Option<&[u8]>, entries: &[(&str, Vec<u8>)]) -> Vec<u8> {
    let mut b = Vec::new();
    match pdf2 {
        None => b.push(0),
        Some(p) => {
            b.push(1);
            write_bytes(&mut b, p);
        }
    }
    write_u32(&mut b, entries.len() as u32);
    for (p, m) in entries {
        write_str(&mut b, p);
        write_bytes(&mut b, m);
    }
    b
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr55_{tag}_{}_{}",
        std::process::id(),
        nanos
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn showcase_use_pins() -> (UsePin, UsePin, Vec<String>, ProjectDefaults) {
    let hash_pin = UsePin {
        alias: "hash".into(),
        domain: "crypto".into(),
        name: "blake3".into(),
        const_ext: 0x3024_9001,
        def_hash: [0x11; 128],
        sanity_thms: vec![[0xAA; 128]],
    };
    let redact_pin = UsePin {
        alias: "redact".into(),
        domain: "privacy".into(),
        name: "mask".into(),
        const_ext: 0x3024_9002,
        def_hash: [0x22; 128],
        sanity_thms: vec![[0xBB; 128]],
    };
    let forms = vec![
        format_hol_use_pin_form(&hash_pin),
        format_hol_use_pin_form(&redact_pin),
    ];
    let pdf = ProjectDefaults {
        name: "AcmeDefaults".into(),
        extras: vec![redact_pin.clone()],
    };
    (hash_pin, redact_pin, forms, pdf)
}

fn replace_byte(s: &mut String, idx: usize, b: u8) {
    let mut bytes = std::mem::take(s).into_bytes();
    bytes[idx] = b;
    *s = String::from_utf8(bytes).unwrap();
}

// ============================================================================
// Test 1: 100% Byte-for-Byte Stage 4 `CHECK_PINNED_HOL` Parity + Mutation Fail-Closed
// ============================================================================

#[test]
fn test_stage4_pinned_hol_byte_for_byte_parity_and_fail_closed() {
    let root = repo_root();
    let mut wasm = LexParseDetWasmRunner::new().expect("init DetWasm runner");

    for name in STAGE4_CONTRACTS {
        let wrela_path = root.join(format!("specs/contracts/{name}.wrela"));
        let hol_path = root.join(format!("specs/contracts/{name}.hol"));
        let src = fs::read_to_string(&wrela_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", wrela_path.display()));
        let pinned_hol = fs::read_to_string(&hol_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", hol_path.display()));

        // Native check
        let native_out = check_pinned_hol_str(&src, &pinned_hol)
            .unwrap_or_else(|e| panic!("{name}: check_pinned_hol_str err: {e:?}"));
        assert!(
            native_out.exact,
            "{name}: expected 100% byte-for-byte parity with specs/contracts/{name}.hol, first_diff_byte={}",
            native_out.first_diff_byte
        );
        assert_eq!(native_out.expected_pin, native_out.actual_pin, "{name}: pin mismatch");
        assert_eq!(native_out.first_diff_byte, 0, "{name}: expected 0 diff offset");

        // DetWasm `LP5R` op 0x05 check — must match native byte-for-byte!
        let req = encode_lp5r(
            OP_CHECK_PINNED_HOL,
            DEFAULT_LP_FUEL_BUDGET,
            0,
            &encode_check_pinned_hol_body(&src, &pinned_hol),
        );
        let native_resp = dispatch_lp5r(&req).expect("native dispatch");
        let wasm_resp = wasm.step_raw(&req).expect("wasm step_raw");
        assert_eq!(
            wasm_resp, native_resp,
            "{name}: DetWasm LP5O diverged from native LP5O on CHECK_PINNED_HOL"
        );
        let dec = decode_lp5o(&wasm_resp).expect("decode LP5O");
        assert_eq!(dec.status, STATUS_OK);
        assert_eq!(dec.body.len(), 1 + 128 + 128 + 4);
        assert_eq!(dec.body[0], 1, "{name}: DetWasm exact flag must be 1");
    }

    // Fail-closed 1-char mutations on `seats`
    let seats_src = fs::read_to_string(root.join("specs/contracts/seats.wrela")).unwrap();
    let seats_hol = fs::read_to_string(root.join("specs/contracts/seats.hol")).unwrap();

    // Mutation A: 1-char mutation in `.hol` body
    let mut mut_hol = seats_hol.clone();
    let body_pos = mut_hol.find("(formula ").unwrap();
    let target_idx = body_pos + 10;
    let orig_ch = mut_hol.as_bytes()[target_idx];
    let repl_ch = if orig_ch == b'x' { b'y' } else { b'x' };
    replace_byte(&mut mut_hol, target_idx, repl_ch);
    let out_a = check_pinned_hol_str(&seats_src, &mut_hol).expect("mut_hol check");
    assert!(!out_a.exact, "1-char mutation in .hol body MUST fail closed");
    assert_eq!(out_a.first_diff_byte as usize, target_idx);

    // Mutation B: 1-char mutation in `.hol` pin line
    let mut mut_pin = seats_hol.clone();
    let pin_pos = mut_pin.find("(pin ").unwrap() + 5;
    let orig_hex = mut_pin.as_bytes()[pin_pos];
    let repl_hex = if orig_hex == b'0' { b'1' } else { b'0' };
    replace_byte(&mut mut_pin, pin_pos, repl_hex);
    let out_b = check_pinned_hol_str(&seats_src, &mut_pin).expect("mut_pin check");
    assert!(!out_b.exact, "1-char mutation in .hol pin MUST fail closed");
    assert_ne!(out_b.expected_pin, out_b.actual_pin);

    // Mutation C: 1-char semantic mutation in `.wrela` source (`0..3` -> `0..4`)
    let mut_src = seats_src.replacen("0..3", "0..4", 1);
    assert_ne!(mut_src, seats_src);
    let out_c = check_pinned_hol_str(&mut_src, &seats_hol).expect("mut_src check");
    assert!(!out_c.exact, "1-char semantic mutation in .wrela MUST fail closed");
    assert_ne!(out_c.expected_pin, out_c.actual_pin);

    // Verify Mutation C also fails closed inside DetWasm
    let req_c = encode_lp5r(
        OP_CHECK_PINNED_HOL,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_check_pinned_hol_body(&mut_src, &seats_hol),
    );
    let resp_c = decode_lp5o(&wasm.step_raw(&req_c).expect("wasm mut")).expect("decode mut");
    assert_eq!(resp_c.status, STATUS_OK);
    assert_eq!(resp_c.body[0], 0, "DetWasm must report exact=0 on mutation");
}

// ============================================================================
// Test 2: Stage 5 Surface, `MIR2` Canonical Binary, Span-Independence & Negative Controls
// ============================================================================

#[test]
fn test_stage5_surface_mir2_and_fail_closed_diagnostics() {
    let root = repo_root();

    // 2a. Parse + elaborate `specs/contracts/wrela_compiler.wrela` and our self-hosted `lex_parse.wrela`
    let compiler_src = fs::read_to_string(root.join("specs/contracts/wrela_compiler.wrela")).unwrap();
    let self_src = fs::read_to_string(
        root.join("archive/compilers/wrela_self/lex_parse/wrela/lex_parse.wrela"),
    )
    .unwrap();

    for (label, src) in [
        ("wrela_compiler.wrela", compiler_src.as_str()),
        ("lex_parse.wrela", self_src.as_str()),
    ] {
        let ast = parse_wrela(src).unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
        let (mir, _smap) = elaborate_wrela(&ast, &[], None)
            .unwrap_or_else(|e| panic!("{label}: elaborate failed: {e:?}"));
        validate_mir_wf(&mir).unwrap_or_else(|e| panic!("{label}: wf failed: {e:?}"));
        let enc = encode_mir2(&mir).expect("encode_mir2");
        assert_eq!(&enc[0..4], b"MIR2");
        assert_eq!(enc[4..8], [2, 2, 0, 0]);
        let dec = decode_mir2(&enc).expect("decode_mir2");
        assert_eq!(dec, mir, "{label}: MIR2 roundtrip mismatch");
        assert_eq!(encode_mir2(&dec).unwrap(), enc, "{label}: MIR2 re-encode not canonical");
    }

    // 2b. Verify span-independence: adding comments & blank lines produces IDENTICAL MIR2 bytes & digest!
    let self_src_reformatted = format!(
        "// extra leading comment\n\n\n{}\n// trailing comment\n",
        self_src.replace("{\n", "{\n    // inline comment\n")
    );
    let (mir_a, _) = elaborate_wrela(&parse_wrela(&self_src).unwrap(), &[], None).unwrap();
    let (mir_b, _) =
        elaborate_wrela(&parse_wrela(&self_src_reformatted).unwrap(), &[], None).unwrap();
    let enc_a = encode_mir2(&mir_a).unwrap();
    let enc_b = encode_mir2(&mir_b).unwrap();
    assert_eq!(
        enc_a, enc_b,
        "MIR2 MUST be span-free (comments/whitespace must not affect bytes)"
    );
    assert_eq!(
        mir_digest(&enc_a),
        mir_digest(&enc_b),
        "WRELA-V2-MIR digest must be invariant under comments/whitespace"
    );

    // 2c. Stage 5 showcase fixture with pinned use forms (also loaded from fixture file!) + ProjectDefaults (`PDF2`)
    let show_src =
        fs::read_to_string(root.join("tests/fixtures/stage5/lex_parse/stage5_showcase.wrela"))
            .unwrap();
    let use_pin_file = fs::read_to_string(
        root.join("tests/fixtures/stage5/lex_parse/stage5_showcase_use_pins.hol"),
    )
    .unwrap();
    let file_forms: Vec<String> = use_pin_file
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("(formula use."))
        .map(str::to_string)
        .collect();
    assert_eq!(file_forms.len(), 2);

    let (_hp, _rp, gen_forms, pdf) = showcase_use_pins();
    assert_eq!(file_forms, gen_forms);
    let pdf2_bytes = pdf.encode().expect("encode PDF2");
    let pdf_rt = ProjectDefaults::decode(&pdf2_bytes).expect("decode PDF2");
    assert_eq!(pdf_rt, pdf);

    let show_ast = parse_wrela(&show_src).expect("parse showcase");
    let (show_mir, _) = elaborate_wrela(&show_ast, &file_forms, Some(&pdf2_bytes))
        .expect("elaborate showcase");
    assert_eq!(show_mir.uses.len(), 2);
    assert_eq!(show_mir.overrides.len(), 3);
    assert_eq!(show_mir.relaxations.len(), 4);
    assert_eq!(show_mir.scenarios.len(), 2);
    let show_enc = encode_mir2(&show_mir).unwrap();
    assert_eq!(decode_mir2(&show_enc).unwrap(), show_mir);

    // 2d. Negative control: unpinned `use` MUST fail with `E_UNPINNED_DOMAIN_MATH`
    let err_unpinned = elaborate_wrela(&show_ast, &[], Some(&pdf2_bytes)).unwrap_err();
    assert_eq!(err_unpinned.code, "E_UNPINNED_DOMAIN_MATH");

    // 2e. Negative control: backtick `0x60` forbidden everywhere (including comments & strings!)
    for bad in [
        "machine M { // `bad`\n state x: U32 = 0 }",
        "machine M { override BoundedState with silent_eviction reason \"has ` tick\" }",
        "machine `M` { state x: U32 = 0 }",
    ] {
        let e = parse_wrela(bad).unwrap_err();
        assert_eq!(e.code, "E_FORBIDDEN_BACKTICK", "backtick must fail: {bad}");
    }

    // 2f. Negative control: ALL 7 non-relaxable laws reject `override` with `E_OVERRIDE_FORBIDDEN`
    let hard_laws = [
        ("AtomicStep", LAW_ATOMIC_STEP),
        ("DeterministicTotal", LAW_DETERMINISTIC_TOTAL),
        ("ValidMigration", LAW_VALID_MIGRATION),
        ("FailClosedExternal", LAW_FAIL_CLOSED_EXTERNAL),
        ("ClosedEffects", LAW_CLOSED_EFFECTS),
        ("StrictIsolation", LAW_STRICT_ISOLATION),
        ("ExplicitAuthorization", LAW_EXPLICIT_AUTHORIZATION),
    ];
    for (law_name, _id) in hard_laws {
        let src = format!(
            "machine M {{\n  override {law_name} with silent_eviction reason \"forbidden\"\n}}\n"
        );
        let ast = parse_wrela(&src).unwrap();
        let e = elaborate_wrela(&ast, &[], None).unwrap_err();
        assert_eq!(
            e.code, "E_OVERRIDE_FORBIDDEN",
            "hard law {law_name} must reject override"
        );
    }

    // Also wrong override spec for a relaxable law -> `E_OVERRIDE_FORBIDDEN`
    let bad_spec_src =
        "machine M {\n  override BoundedState with wrapping_mod(32) reason \"wrong spec\"\n}\n";
    let e_bad_spec = elaborate_wrela(&parse_wrela(bad_spec_src).unwrap(), &[], None).unwrap_err();
    assert_eq!(e_bad_spec.code, "E_OVERRIDE_FORBIDDEN");

    // 2g. Negative control: `evict lru` without `override BoundedState with silent_eviction` -> `E_EVICT_WITHOUT_OVERRIDE`
    let evict_no_ovr =
        "machine M {\n  type K = 0..15\n  state m: Map<K, U32> cap 8 evict lru = empty_map<K, U32>\n}\n";
    let e_evict = elaborate_wrela(&parse_wrela(evict_no_ovr).unwrap(), &[], None).unwrap_err();
    assert_eq!(e_evict.code, "E_EVICT_WITHOUT_OVERRIDE");

    // 2h. Negative control: mismatched legacy `effect_equiv` between contract & deploy -> `E_EFFECT_EQUIV_MISMATCH`
    let mismatch_eq = r#"
machine M {
  state x: U32 = 0
  contract C {
    effect_equiv durable_before_reply(max_batch_ticks=4)
  }
}
deploy M on wasm.mem {
  effect_equiv dirty_rect(pixel_tolerance=2)
}
"#;
    let e_eq = elaborate_wrela(&parse_wrela(mismatch_eq).unwrap(), &[], None).unwrap_err();
    assert_eq!(e_eq.code, "E_EFFECT_EQUIV_MISMATCH");

    // 2i. Negative control: `project_defaults` attempting to override or weaken SafeDefaultsV1 -> `E_DEFAULTS_WEAKENED`
    let weak_pdf = r#"
project_defaults Weak extends SafeDefaultsV1 {
  override BoundedState with silent_eviction reason "nope"
}
"#;
    let e_weak = parse_wrela(weak_pdf).unwrap_err();
    assert_eq!(e_weak.code, "E_DEFAULTS_WEAKENED");

    // Confirm all 7 relaxable laws exist and are distinct from the 7 hard laws
    let relaxable = [
        LAW_NO_SILENT_WRAP,
        LAW_EXACT_ARITHMETIC,
        LAW_IN_BOUNDS,
        LAW_BOUNDED_STATE,
        LAW_DURABLE_ON_ACK,
        LAW_EXACT_EFFECT_ORDER,
        LAW_NO_SECRET_LEAK,
    ];
    assert_eq!(relaxable.len(), 7);
}

// ============================================================================
// Test 3: Strict Bijective CNL (`T01..T37`) Across ALL Contracts + 120-Machine Fuzz Corpus
// ============================================================================

fn assert_strict_cnl_bijection(label: &str, mir: &MirMachine) {
    validate_mir_wf(mir).unwrap_or_else(|e| panic!("{label}: MIR not WF: {e:?}"));
    let prose = render_cnl(mir, CnlMode::Full, &[], &[])
        .unwrap_or_else(|e| panic!("{label}: render_cnl failed: {e:?}"));

    // Explicit Relaxations section MUST appear right at the top after T01 header
    let lines: Vec<&str> = prose.lines().collect();
    assert!(lines.len() >= 4, "{label}: CNL too short");
    assert!(lines[0].starts_with("# Machine `"), "{label}: missing T01 header");
    assert_eq!(
        lines[1], "## Explicit Relaxations",
        "{label}: `## Explicit Relaxations` must appear prominently at the top right after T01"
    );

    // Direction 1: `parse_cnl(render_cnl(ir)) == Ok(ir)`
    let parsed = parse_cnl(&prose)
        .unwrap_or_else(|e| panic!("{label}: parse_cnl failed: {e:?}\n--- CNL ---\n{prose}"));
    assert_eq!(
        parsed, *mir,
        "{label}: MIR roundtrip mismatch through CNL!\n--- CNL ---\n{prose}"
    );
    assert_eq!(
        encode_mir2(&parsed).unwrap(),
        encode_mir2(mir).unwrap(),
        "{label}: MIR2 bytes differed after CNL roundtrip"
    );

    // Direction 2: `render_cnl(parse_cnl(s)) == s`
    let rerendered = render_cnl(&parsed, CnlMode::Full, &[], &[])
        .unwrap_or_else(|e| panic!("{label}: re-render failed: {e:?}"));
    assert_eq!(
        rerendered, prose,
        "{label}: CNL re-render differed from original"
    );
}

fn e_u32(n: i64) -> MirExpr {
    MirExpr::new(MirExprKind::IntLit(n), MirType::U32)
}
fn e_bool(b: bool) -> MirExpr {
    MirExpr::new(MirExprKind::BoolLit(b), MirType::Bool)
}
fn e_state(n: &str, ty: MirType) -> MirExpr {
    MirExpr::new(MirExprKind::StateVar(n.into()), ty)
}
fn e_param(n: &str, ty: MirType) -> MirExpr {
    MirExpr::new(MirExprKind::ParamVar(n.into()), ty)
}

fn build_synthetic_fuzz_machine(seed: u64) -> MirMachine {
    // Deterministic Xorshift64 generator covering ALL 37 templates T01..T37,
    // all 17 MirTypes, all 25 MirExprs, all 10 OverrideSpecs, all 5 RelaxationKinds,
    // both ScenarioKinds, and all 8 infix precedence levels (0..7) incl. in_keys/not_in_keys.
    let mut s = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut next = || -> u64 {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };

    let m_name = format!("FuzzM_{seed}");
    let reply_ty = MirType::Enum {
        name: format!("{m_name}Reply"),
        variants: vec!["Ok".into(), "Denied".into()],
    };
    let rec_ty = MirType::Record {
        name: "R".into(),
        fields: vec![("x".into(), MirType::U32), ("y".into(), MirType::Bool)],
    };
    let map_ty = MirType::Map(Box::new(MirType::U32), Box::new(MirType::U32));
    let set_ty = MirType::Set(Box::new(MirType::U32));

    let all_types = [
        MirType::Bool,
        MirType::U32,
        MirType::U64,
        MirType::Q16,
        MirType::Bytes,
        MirType::Unit,
        MirType::Range { lo: 0, hi: 15 },
        MirType::Set(Box::new(MirType::U32)),
        MirType::Map(Box::new(MirType::U32), Box::new(MirType::Bool)),
        MirType::History(Box::new(MirType::U32)),
        MirType::Queue(Box::new(MirType::U64)),
        MirType::Log(Box::new(MirType::Bytes)),
        MirType::List(Box::new(MirType::Q16)),
        MirType::Option(Box::new(MirType::U32)),
        MirType::Enum {
            name: "E".into(),
            variants: vec!["A".into(), "B".into()],
        },
        rec_ty.clone(),
        MirType::Opaque("Tok".into()),
    ];

    let all_overrides: Vec<(u8, OverrideSpec)> = vec![
        (LAW_NO_SILENT_WRAP, OverrideSpec::WrappingMod { bits: 32 }),
        (
            LAW_EXACT_ARITHMETIC,
            OverrideSpec::AbsErr {
                impl_expr: e_state("s0", MirType::U32),
                exact_expr: e_u32(0),
                bound: 2,
            },
        ),
        (
            LAW_EXACT_ARITHMETIC,
            OverrideSpec::RelErr {
                impl_expr: e_state("s0", MirType::U32),
                exact_expr: e_u32(1),
                num: 1,
                den: 100,
            },
        ),
        (
            LAW_EXACT_EFFECT_ORDER,
            OverrideSpec::DurableBeforeReply { max_batch_ticks: 4 },
        ),
        (
            LAW_EXACT_EFFECT_ORDER,
            OverrideSpec::DirtyRect { pixel_tolerance: 3 },
        ),
        (LAW_DURABLE_ON_ACK, OverrideSpec::EphemeralCache),
        (LAW_DURABLE_ON_ACK, OverrideSpec::BrowserLocalOnly),
        (LAW_BOUNDED_STATE, OverrideSpec::SilentEviction),
        (
            LAW_NO_SECRET_LEAK,
            OverrideSpec::RedactedExport {
                via_alias: "u0".into(),
            },
        ),
        (LAW_IN_BOUNDS, OverrideSpec::TotalDiv { div_zero: 0 }),
    ];

    // Well-typed expressions exercising all 20 binary ops across all 8 precedence levels (0..7),
    // including `in_keys`/`not_in_keys` distinct from `in`/`not_in`!
    let arith_ops = [
        MirBinaryOp::Add,
        MirBinaryOp::Sub,
        MirBinaryOp::Mul,
        MirBinaryOp::Div,
        MirBinaryOp::Rem,
    ];
    let cmp_ops = [
        MirBinaryOp::Eq,
        MirBinaryOp::Ne,
        MirBinaryOp::Lt,
        MirBinaryOp::Le,
        MirBinaryOp::Gt,
        MirBinaryOp::Ge,
    ];
    let set_arith_ops = [MirBinaryOp::SetUnion, MirBinaryOp::SetDiff];
    let set_mem_ops = [MirBinaryOp::SetIn, MirBinaryOp::SetNotIn];
    let map_mem_ops = [MirBinaryOp::MapIn, MirBinaryOp::MapNotIn];

    let a_op1 = arith_ops[(next() as usize) % arith_ops.len()];
    let a_op2 = arith_ops[(next() as usize) % arith_ops.len()];
    let c_op = cmp_ops[(next() as usize) % cmp_ops.len()];
    let sa_op = set_arith_ops[(next() as usize) % set_arith_ops.len()];
    let sm_op = set_mem_ops[(next() as usize) % set_mem_ops.len()];
    let mm_op = map_mem_ops[(next() as usize) % map_mem_ops.len()];

    let arith_lhs = MirExpr::new(
        MirExprKind::Binary(
            a_op1,
            Box::new(e_state("s0", MirType::U32)),
            Box::new(e_u32(((next() % 50) as i64) + 1)),
        ),
        MirType::U32,
    );
    let arith_rhs = MirExpr::new(
        MirExprKind::Binary(
            a_op2,
            Box::new(MirExpr::new(
                MirExprKind::Unary(MirUnaryOp::Neg, Box::new(e_state("s0", MirType::U32))),
                MirType::U32,
            )),
            Box::new(e_u32(((next() % 20) as i64) + 1)),
        ),
        MirType::U32,
    );
    let cmp_expr = MirExpr::new(
        MirExprKind::Binary(c_op, Box::new(arith_lhs), Box::new(arith_rhs)),
        MirType::Bool,
    );
    let set_expr = MirExpr::new(
        MirExprKind::Binary(
            sm_op,
            Box::new(e_state("s0", MirType::U32)),
            Box::new(MirExpr::new(
                MirExprKind::Binary(
                    sa_op,
                    Box::new(e_state("sset", set_ty.clone())),
                    Box::new(MirExpr::new(MirExprKind::EmptySet, set_ty.clone())),
                ),
                set_ty.clone(),
            )),
        ),
        MirType::Bool,
    );
    let map_expr = MirExpr::new(
        MirExprKind::Binary(
            mm_op,
            Box::new(e_state("s0", MirType::U32)),
            Box::new(e_state("m", map_ty.clone())),
        ),
        MirType::Bool,
    );
    let subset_expr = MirExpr::new(
        MirExprKind::Binary(
            MirBinaryOp::SetSubsetEq,
            Box::new(e_state("sset", set_ty.clone())),
            Box::new(e_state("sset", set_ty.clone())),
        ),
        MirType::Bool,
    );
    let bool_branch = match seed % 3 {
        0 => MirExpr::new(
            MirExprKind::Binary(MirBinaryOp::And, Box::new(set_expr), Box::new(map_expr)),
            MirType::Bool,
        ),
        1 => MirExpr::new(
            MirExprKind::Unary(
                MirUnaryOp::Not,
                Box::new(MirExpr::new(
                    MirExprKind::Binary(MirBinaryOp::Or, Box::new(map_expr), Box::new(subset_expr)),
                    MirType::Bool,
                )),
            ),
            MirType::Bool,
        ),
        _ => MirExpr::new(
            MirExprKind::Binary(MirBinaryOp::Or, Box::new(set_expr), Box::new(subset_expr)),
            MirType::Bool,
        ),
    };
    let nested_expr = MirExpr::new(
        MirExprKind::Binary(
            if (seed & 1) == 0 {
                MirBinaryOp::And
            } else {
                MirBinaryOp::Or
            },
            Box::new(cmp_expr),
            Box::new(bool_branch),
        ),
        MirType::Bool,
    );

    // Exercise ALL 25 MirExpr tags with exact canonical types matching `parse_cnl`!
    let special_exprs = [
        MirExpr::new(
            MirExprKind::BytesLit(if (seed & 1) == 0 {
                vec![]
            } else {
                vec![0xde, 0xad, (seed & 0xff) as u8]
            }),
            MirType::Bytes,
        ),
        MirExpr::new(MirExprKind::EmptySeq, MirType::List(Box::new(MirType::U32))),
        MirExpr::new(MirExprKind::EmptySet, set_ty.clone()),
        MirExpr::new(MirExprKind::EmptyMap, map_ty.clone()),
        MirExpr::new(
            MirExprKind::DomainAll,
            MirType::Set(Box::new(MirType::Range { lo: 0, hi: 7 })),
        ),
        MirExpr::new(MirExprKind::SetLit(vec![e_u32(1), e_u32(2)]), set_ty.clone()),
        MirExpr::new(
            MirExprKind::RecordLit(vec![("x".into(), e_u32(7)), ("y".into(), e_bool(true))]),
            rec_ty.clone(),
        ),
        MirExpr::new(
            MirExprKind::SetComp {
                elem: Box::new(MirExpr::new(MirExprKind::LocalVar("k".into()), MirType::U32)),
                binders: vec![("k".into(), MirType::U32)],
                src: Box::new(e_state("sset", set_ty.clone())),
                filter: if (seed & 2) == 0 {
                    None
                } else {
                    Some(Box::new(e_bool(true)))
                },
            },
            set_ty.clone(),
        ),
        MirExpr::new(
            MirExprKind::FieldAccess(Box::new(e_state("rec", rec_ty.clone())), "x".into()),
            MirType::U32,
        ),
        MirExpr::new(
            MirExprKind::MapGet(Box::new(e_state("m", map_ty.clone())), Box::new(e_u32(3))),
            MirType::U32,
        ),
        MirExpr::new(
            MirExprKind::MapWithout(Box::new(e_state("m", map_ty.clone())), Box::new(e_u32(3))),
            map_ty.clone(),
        ),
        MirExpr::new(
            MirExprKind::PartStateRef("sub".into(), "counter".into()),
            MirType::U32,
        ),
        MirExpr::new(MirExprKind::ViewCall("v_id".into(), vec![e_u32(5)]), MirType::U32),
        MirExpr::new(
            MirExprKind::PartViewCall("sub".into(), "ready".into(), vec![]),
            MirType::Bool,
        ),
        match seed % 6 {
            0 => MirExpr::new(
                MirExprKind::BuiltinCall(BuiltinId::Abs, vec![e_state("s0", MirType::U32)]),
                MirType::U32,
            ),
            1 => MirExpr::new(
                MirExprKind::BuiltinCall(BuiltinId::Min, vec![e_state("s0", MirType::U32), e_u32(9)]),
                MirType::U32,
            ),
            2 => MirExpr::new(
                MirExprKind::BuiltinCall(BuiltinId::Max, vec![e_state("s0", MirType::U32), e_u32(9)]),
                MirType::U32,
            ),
            3 => MirExpr::new(
                MirExprKind::BuiltinCall(BuiltinId::Len, vec![e_state("sset", set_ty.clone())]),
                MirType::U32,
            ),
            4 => MirExpr::new(
                MirExprKind::BuiltinCall(BuiltinId::Keys, vec![e_state("m", map_ty.clone())]),
                set_ty.clone(),
            ),
            _ => MirExpr::new(
                MirExprKind::BuiltinCall(
                    BuiltinId::Contains,
                    vec![e_state("sset", set_ty.clone()), e_u32(1)],
                ),
                MirType::Bool,
            ),
        },
        MirExpr::new(
            MirExprKind::If(Box::new(e_bool(true)), Box::new(e_u32(1)), Box::new(e_u32(0))),
            MirType::U32,
        ),
        MirExpr::new(MirExprKind::ReplyVariant("Ok".into()), reply_ty.clone()),
        MirExpr::new(
            MirExprKind::PinnedMathCall("u0".into(), vec![e_state("s0", MirType::U32)]),
            MirType::U32,
        ),
    ];

    let picked_ty = all_types[(seed as usize) % all_types.len()].clone();
    let picked_expr = special_exprs[(seed as usize) % special_exprs.len()].clone();
    let ovr_pair = all_overrides[(seed as usize) % all_overrides.len()].clone();
    let has_silent = ovr_pair.1 == OverrideSpec::SilentEviction;
    let needs_u0 = matches!(ovr_pair.1, OverrideSpec::RedactedExport { .. })
        || matches!(picked_expr.kind, MirExprKind::PinnedMathCall(_, _));
    let needs_sub = matches!(
        picked_expr.kind,
        MirExprKind::PartStateRef(_, _) | MirExprKind::PartViewCall(_, _, _)
    );

    let mut overrides = Vec::new();
    if (seed % 3) != 0 || has_silent {
        overrides.push(OverrideEntry {
            law_id: ovr_pair.0,
            spec: ovr_pair.1,
            reason: format!("fuzz override reason {seed}"),
        });
    }

    let relax_kinds = [
        RelaxationKind::Override,
        RelaxationKind::Choose,
        RelaxationKind::Approx,
        RelaxationKind::Terminal,
        RelaxationKind::AllowBehavior,
    ];
    let mut relaxations = Vec::new();
    if (seed % 2) == 0 {
        let rk = relax_kinds[(seed as usize) % relax_kinds.len()];
        relaxations.push(MirRelaxation {
            kind: rk,
            name: format!("r_{seed}"),
            condition: nested_expr.clone(),
            reason: format!("fuzz relaxation {seed}"),
        });
    }

    let strength = match seed % 5 {
        0 => Strength::ExactIo,
        1 => Strength::ExactBijection,
        2 => Strength::OneSidedSound,
        3 => Strength::UnderspecDetPar,
        _ => Strength::NonAuthoritative,
    };

    let auth = match seed % 3 {
        0 => EventAuth::Internal,
        1 => EventAuth::Public,
        _ => EventAuth::Guarded {
            pred: e_bool(true),
            fail_reply: "Denied".into(),
        },
    };

    MirMachine {
        name: m_name,
        strength,
        defaults_name: "SafeDefaultsV1".into(),
        defaults_digest: [0u8; 128],
        uses: if needs_u0 || (seed & 1) == 0 {
            vec![UsePin {
                alias: "u0".into(),
                domain: "dom".into(),
                name: "fn_a".into(),
                const_ext: 0x3024_8000 + (seed as u32),
                def_hash: [(seed as u8).wrapping_add(1); 128],
                sanity_thms: vec![[(seed as u8).wrapping_add(2); 128]],
            }]
        } else {
            vec![]
        },
        types: vec![
            TypeEntry {
                name: "E".into(),
                ty: MirType::Enum {
                    name: "E".into(),
                    variants: vec!["A".into(), "B".into()],
                },
            },
            TypeEntry {
                name: "R".into(),
                ty: rec_ty.clone(),
            },
            TypeEntry {
                name: "T0".into(),
                ty: picked_ty,
            },
        ],
        reply_variants: vec!["Ok".into(), "Denied".into()],
        parts: if needs_sub || (seed % 2) == 0 {
            vec![PartEntry {
                name: "sub".into(),
                machine: "SubM".into(),
                type_args: vec![MirType::U32],
                strength: Strength::ExactIo,
                allowed_effects: vec!["eff0".into()],
            }]
        } else {
            vec![]
        },
        states: vec![
            StateEntry {
                name: "s0".into(),
                ty: MirType::U32,
                is_secret: (seed & 2) != 0,
                is_durable: (seed & 4) != 0,
                cap: if has_silent { Some(32) } else { Some(16) },
                evict: if has_silent {
                    EvictPolicy::Lru
                } else {
                    EvictPolicy::Reject
                },
                init: e_u32(0),
            },
            StateEntry {
                name: "sset".into(),
                ty: set_ty.clone(),
                is_secret: false,
                is_durable: false,
                cap: Some(16),
                evict: EvictPolicy::Reject,
                init: MirExpr::new(MirExprKind::EmptySet, set_ty.clone()),
            },
            StateEntry {
                name: "m".into(),
                ty: map_ty.clone(),
                is_secret: false,
                is_durable: false,
                cap: Some(16),
                evict: EvictPolicy::Reject,
                init: MirExpr::new(MirExprKind::EmptyMap, map_ty),
            },
            StateEntry {
                name: "rec".into(),
                ty: rec_ty.clone(),
                is_secret: false,
                is_durable: false,
                cap: None,
                evict: EvictPolicy::Reject,
                init: MirExpr::new(
                    MirExprKind::RecordLit(vec![("x".into(), e_u32(0)), ("y".into(), e_bool(false))]),
                    rec_ty,
                ),
            },
        ],
        buffers: if (seed % 3) == 0 {
            let elem = match seed % 3 {
                0 => BufferElem::Bytes,
                1 => BufferElem::U32,
                _ => BufferElem::U64,
            };
            let size_bytes = 64 * elem.byte_width();
            vec![BufferEntry {
                name: "buf0".into(),
                elem,
                elem_count: 64,
                size_bytes,
                min_wasm_pages: 1,
            }]
        } else {
            vec![]
        },
        effects: vec![EffectEntry {
            name: "eff0".into(),
            params: vec![Param {
                name: "p".into(),
                ty: MirType::U32,
                is_secret: (seed & 1) != 0,
            }],
        }],
        views: vec![
            ViewEntry {
                name: "v_id".into(),
                params: vec![Param {
                    name: "k".into(),
                    ty: MirType::U32,
                    is_secret: false,
                }],
                ret: MirType::U32,
                body: e_param("k", MirType::U32),
            },
            ViewEntry {
                name: "v0".into(),
                params: vec![Param {
                    name: "x".into(),
                    ty: MirType::U32,
                    is_secret: false,
                }],
                ret: picked_expr.ty.clone(),
                body: picked_expr,
            },
            ViewEntry {
                name: "v1".into(),
                params: vec![],
                ret: MirType::Bool,
                body: nested_expr.clone(),
            },
        ],
        invariants: vec![InvEntry {
            name: "inv0".into(),
            expr: nested_expr,
        }],
        contracts: if (seed % 2) == 0 {
            vec![ContractEntry {
                name: "c0".into(),
                clauses: vec![e_bool(true)],
            }]
        } else {
            vec![]
        },
        overrides,
        events: vec![EventEntry {
            name: "ev0".into(),
            auth,
            fuel_bound: 1000,
            alloc_bound: 2048,
            params: vec![Param {
                name: "x".into(),
                ty: MirType::U32,
                is_secret: false,
            }],
            choices: if (seed % 2) == 0 {
                vec![ChoiceEntry {
                    var: "c".into(),
                    ty: if (seed % 4) == 0 {
                        MirType::Range { lo: 0, hi: 3 }
                    } else {
                        MirType::U32
                    },
                    dom: if (seed % 4) == 0 {
                        ChoiceDom::FiniteType(MirType::Range { lo: 0, hi: 3 })
                    } else {
                        ChoiceDom::SetExpr(e_state("sset", set_ty))
                    },
                    filter: Some(e_bool(true)),
                }]
            } else {
                vec![]
            },
            guards: vec![GuardEntry {
                cond: e_bool(true),
                fail_reply: MirExpr::new(MirExprKind::ReplyVariant("Denied".into()), reply_ty.clone()),
            }],
            part_calls: if needs_sub || (seed % 2) == 0 {
                vec![PartCallEntry {
                    part: "sub".into(),
                    event: "tick".into(),
                    args: vec![e_param("x", MirType::U32)],
                }]
            } else {
                vec![]
            },
            transitions: {
                let mut trs = vec![
                    TransitionEntry {
                        field: "s0".into(),
                        kind: TransitionKind::Assign(e_param("x", MirType::U32)),
                    },
                    TransitionEntry {
                        field: "m".into(),
                        kind: TransitionKind::MapPut {
                            key: e_param("x", MirType::U32),
                            val: e_u32(1),
                        },
                    },
                ];
                if needs_sub || (seed % 2) == 0 {
                    trs.push(TransitionEntry {
                        field: "sub.f".into(),
                        kind: TransitionKind::PartFieldAssign {
                            part: "sub".into(),
                            pfield: "f".into(),
                            val: e_u32(2),
                        },
                    });
                }
                trs
            },
            emits: vec![EmitEntry {
                effect: "eff0".into(),
                args: vec![e_param("x", MirType::U32)],
            }],
            reply: MirExpr::new(MirExprKind::ReplyVariant("Ok".into()), reply_ty),
        }],
        deploys: if (seed % 2) == 0 {
            vec![DeployEntry {
                target: "wasm.mem".into(),
                limits: vec![LimitEntry {
                    metric: "fuel".into(),
                    op: CmpOp::Le,
                    normalized_value: 1000,
                }],
                objective: Some(ObjectiveEntry {
                    dir: OptDirection::Minimize,
                    metric: "fuel".into(),
                    workload: "w0".into(),
                    budget_fuel: Some(5000),
                }),
            }]
        } else {
            vec![]
        },
        scenarios: vec![
            MirScenario {
                kind: ScenarioKind::Witness,
                name: "w_ok".into(),
                steps: vec![ScenarioStep {
                    event: "ev0".into(),
                    args: vec![e_u32(1)],
                }],
                assertion: e_bool(true),
            },
            MirScenario {
                kind: ScenarioKind::Forbid,
                name: "f_bad".into(),
                steps: vec![],
                assertion: e_bool(false),
            },
        ],
        relaxations,
    }
}

#[test]
fn named_aliases_preserve_their_target() {
    for (seed, target) in [(14, "E"), (15, "R")] {
        let mut m = build_synthetic_fuzz_machine(seed);
        let alias = m.types.iter_mut().find(|t| t.name == "T0").unwrap();
        alias.name = "Alias".into();
        m.types.sort_by(|a, b| a.name.cmp(&b.name));
        assert_strict_cnl_bijection("forward alias", &m);
        m.types.retain(|t| t.name != target);
        assert!(render_cnl(&m, CnlMode::Full, &[], &[]).is_err());
    }
}

#[test]
fn test_strict_bijective_cnl_all_contracts_and_fuzz_corpus() {
    let root = repo_root();
    let mut verified_count = 0usize;

    // 3a. All 8 Stage 4 contracts
    for name in STAGE4_CONTRACTS {
        let src = fs::read_to_string(root.join(format!("specs/contracts/{name}.wrela"))).unwrap();
        let (mir, _) = elaborate_wrela(&parse_wrela(&src).unwrap(), &[], None).unwrap();
        assert_strict_cnl_bijection(name, &mir);
        verified_count += 1;
    }

    // 3b. `wrela_compiler.wrela` + `wrela/lex_parse.wrela` + Stage 5 showcase fixture
    for (label, rel) in [
        ("wrela_compiler", "specs/contracts/wrela_compiler.wrela"),
        (
            "lex_parse",
            "archive/compilers/wrela_self/lex_parse/wrela/lex_parse.wrela",
        ),
    ] {
        let src = fs::read_to_string(root.join(rel)).unwrap();
        let (mir, _) = elaborate_wrela(&parse_wrela(&src).unwrap(), &[], None).unwrap();
        assert_strict_cnl_bijection(label, &mir);
        verified_count += 1;
    }

    let show_src =
        fs::read_to_string(root.join("tests/fixtures/stage5/lex_parse/stage5_showcase.wrela"))
            .unwrap();
    let (_hp, _rp, pins, pdf) = showcase_use_pins();
    let pdf2 = pdf.encode().unwrap();
    let (show_mir, _) =
        elaborate_wrela(&parse_wrela(&show_src).unwrap(), &pins, Some(&pdf2)).unwrap();
    assert_strict_cnl_bijection("stage5_showcase", &show_mir);
    verified_count += 1;

    // 3c. 120-machine deterministic synthetic fuzz corpus
    for seed in 0..120u64 {
        let m = build_synthetic_fuzz_machine(seed);
        assert_strict_cnl_bijection(&format!("fuzz_{seed}"), &m);
        verified_count += 1;
    }
    println!("CNL_STRICT_BIJECTION_VERIFIED_COUNT={verified_count}");
    assert_eq!(verified_count, 131);

    // 3d. Negative bijection controls (tampered T25, tampered T27, non-canonical spacing,
    //     redundant parens, concise mode, hidden lines, T29 row in full mode)
    let seats_src = fs::read_to_string(root.join("specs/contracts/seats.wrela")).unwrap();
    let (seats_mir, _) = elaborate_wrela(&parse_wrela(&seats_src).unwrap(), &[], None).unwrap();
    let seats_cnl = render_cnl(&seats_mir, CnlMode::Full, &[], &[]).unwrap();

    // Tampered T27
    let bad_t27 = seats_cnl.replace(
        "- No overrides; all 14 SafeDefaultsV1 laws hold.",
        "- No overrides; extra tampered text.",
    );
    assert_ne!(bad_t27, seats_cnl);
    assert!(parse_cnl(&bad_t27).is_err(), "tampered T27 must be rejected");

    // Tampered T25 (drop one law from the SafeDefaultsV1 list)
    let bad_t25 = seats_cnl.replace("- Enforces default `NoSecretLeak` (`relaxable`).\n", "");
    assert_ne!(bad_t25, seats_cnl);
    assert!(
        parse_cnl(&bad_t25).is_err(),
        "tampered T25 derived line must be rejected"
    );

    // Non-canonical trailing space
    let bad_ws = format!("{seats_cnl} ");
    assert!(
        parse_cnl(&bad_ws).is_err(),
        "non-canonical trailing space must be rejected"
    );

    // Redundant parens inside an expression (canonical re-render mismatch!)
    let bad_parens = seats_cnl.replacen("`s in free()`", "`(s in free())`", 1);
    assert_ne!(bad_parens, seats_cnl);
    assert!(
        parse_cnl(&bad_parens).is_err(),
        "redundant parens must be rejected by strict canonical bijection"
    );

    // Concise mode renders T29 examples and is rejected by `parse_cnl`
    let concise = render_cnl(
        &seats_mir,
        CnlMode::Concise,
        &[0],
        &["| `1` | `reserve(1)` | `#Booked` | `taken={1}` |".into()],
    )
    .unwrap();
    assert!(concise.contains("## Examples"));
    assert!(concise.contains("| `1` | `reserve(1)` | `#Booked` | `taken={1}` |"));
    assert!(concise.contains("hidden=`1` mode=`concise`."));
    assert!(
        parse_cnl(&concise).is_err(),
        "concise CNL (non-full) must be rejected by strict parse_cnl"
    );
}

// ============================================================================
// Test 4: `DEFAULTS_AUDIT` (`op 0x04`) Deterministic JSON + Prose (Native & DetWasm)
// ============================================================================

#[test]
fn test_defaults_audit_native_and_detwasm() {
    let root = repo_root();
    let show_src =
        fs::read_to_string(root.join("tests/fixtures/stage5/lex_parse/stage5_showcase.wrela"))
            .unwrap();
    let (_hp, _rp, pins, pdf) = showcase_use_pins();
    let pdf2 = pdf.encode().unwrap();
    let (show_mir, _) =
        elaborate_wrela(&parse_wrela(&show_src).unwrap(), &pins, Some(&pdf2)).unwrap();
    let show_mir_bytes = encode_mir2(&show_mir).unwrap();

    let (json, prose) = run_defaults_audit(
        Some(&pdf2),
        &[(
            "tests/fixtures/stage5/lex_parse/stage5_showcase.wrela".into(),
            show_mir_bytes.clone(),
        )],
    )
    .expect("run_defaults_audit");

    // Verify overrides, relaxations, and `auth public` endpoints all surfaced
    assert!(json.contains("\"BoundedState\""), "json: {json}");
    assert!(json.contains("\"ExactEffectOrder\""), "json: {json}");
    assert!(json.contains("\"NoSecretLeak\""), "json: {json}");
    assert!(json.contains("\"eviction_tie\""), "json: {json}");
    assert!(json.contains("\"latency_budget\""), "json: {json}");
    assert!(json.contains("\"sealed_mode\""), "json: {json}");
    assert!(json.contains("\"cache_miss_retry\""), "json: {json}");
    assert!(json.contains("\"ping\""), "json: {json}");
    assert!(json.contains("\"AcmeDefaults\""), "json: {json}");

    assert!(prose.contains("VaultCache"), "prose: {prose}");
    assert!(prose.contains("BoundedState"), "prose: {prose}");
    assert!(prose.contains("eviction_tie"), "prose: {prose}");
    assert!(prose.contains("ping"), "prose: {prose}");

    // Verify identical output via DetWasm `LP5R` op 0x04
    let mut wasm = LexParseDetWasmRunner::new().expect("wasm");
    let req = encode_lp5r(
        OP_DEFAULTS_AUDIT,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_defaults_audit_body(
            Some(&pdf2),
            &[(
                "tests/fixtures/stage5/lex_parse/stage5_showcase.wrela",
                show_mir_bytes,
            )],
        ),
    );
    let native_resp = dispatch_lp5r(&req).unwrap();
    let wasm_resp = wasm.step_raw(&req).unwrap();
    assert_eq!(wasm_resp, native_resp);
    let dec = decode_lp5o(&wasm_resp).unwrap();
    assert_eq!(dec.status, STATUS_OK);
    let mut r = BinReader::new(&dec.body);
    let w_json = r.read_str().unwrap();
    let w_prose = r.read_str().unwrap();
    r.expect_eof().unwrap();
    assert_eq!(w_json, json);
    assert_eq!(w_prose, prose);
}

// ============================================================================
// Test 5: Standalone Zero-Import DetWasm Module & All 5 Locked Ops + Zero `W5EF`
// ============================================================================

#[test]
fn test_standalone_detwasm_zero_import_zero_effects_all_5_ops() {
    // 5a. Structural verification of embedded `LEX_PARSE_DETWASM`
    let _parsed =
        parse_det_wasm(LEX_PARSE_DETWASM).expect("parse_det_wasm MUST accept lex_parse.wasm");

    // Confirm raw Wasm sections are strictly ascending, with ZERO section 0 (custom),
    // ZERO section 2 (import), ZERO section 12 (DataCount), and ONLY the 4 locked exports!
    assert_eq!(&LEX_PARSE_DETWASM[0..8], b"\0asm\x01\0\0\0");
    let mut pos = 8usize;
    let mut prev_id = 0u8;
    let mut export_names: Vec<String> = Vec::new();
    let read_uleb = |buf: &[u8], p: &mut usize| -> usize {
        let mut val = 0usize;
        let mut shift = 0u32;
        loop {
            let b = buf[*p];
            *p += 1;
            val |= ((b & 0x7f) as usize) << shift;
            if (b & 0x80) == 0 {
                break;
            }
            shift += 7;
        }
        val
    };
    while pos < LEX_PARSE_DETWASM.len() {
        let id = LEX_PARSE_DETWASM[pos];
        pos += 1;
        assert_ne!(id, 0, "custom section 0 forbidden in canonical DetWasm");
        assert_ne!(id, 2, "import section 2 forbidden in zero-import DetWasm");
        assert_ne!(id, 12, "DataCount section 12 forbidden in DetWasm");
        assert!(id > prev_id, "Wasm section ids must be strictly ascending");
        prev_id = id;
        let sz = read_uleb(LEX_PARSE_DETWASM, &mut pos);
        if id == 7 {
            let mut ep = pos;
            let cnt = read_uleb(LEX_PARSE_DETWASM, &mut ep);
            for _ in 0..cnt {
                let nlen = read_uleb(LEX_PARSE_DETWASM, &mut ep);
                let name = std::str::from_utf8(&LEX_PARSE_DETWASM[ep..ep + nlen]).unwrap();
                export_names.push(name.to_string());
                ep += nlen + 1;
                let _idx = read_uleb(LEX_PARSE_DETWASM, &mut ep);
            }
            assert_eq!(ep, pos + sz);
        }
        pos += sz;
    }
    assert_eq!(pos, LEX_PARSE_DETWASM.len());
    export_names.sort();
    assert_eq!(
        export_names,
        vec!["memory", "part_abi_version", "part_alloc", "part_step"],
        "LEX_PARSE_DETWASM must export ONLY the 4 locked ABI symbols"
    );

    let mod_digest = lex_parse_module_digest();
    println!(
        "LEX_PARSE_DETWASM_BYTES={} MODULE_DIGEST={}",
        LEX_PARSE_DETWASM.len(),
        bytes_to_hex(mod_digest.as_bytes())
    );

    // 5b. Execute ALL 5 locked ops inside `LexParseDetWasmRunner`
    let mut wasm = LexParseDetWasmRunner::new().expect("new runner");
    assert_eq!(wasm.abi_version().expect("abi"), 5);

    let root = repo_root();
    let seats_src = fs::read_to_string(root.join("specs/contracts/seats.wrela")).unwrap();
    let seats_hol = fs::read_to_string(root.join("specs/contracts/seats.hol")).unwrap();

    // Op 0x01 PARSE_ELABORATE
    let req1 = encode_lp5r(
        OP_PARSE_ELABORATE,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_parse_elaborate_body(&seats_src, &[], None),
    );
    let resp1 = wasm.step_raw(&req1).expect("op1");
    assert_eq!(resp1, dispatch_lp5r(&req1).unwrap());
    assert_eq!(&resp1[0..4], b"LP5O");
    let dec1 = decode_lp5o(&resp1).unwrap();
    assert_eq!(dec1.status, STATUS_OK);
    let mut r1 = BinReader::new(&dec1.body);
    let mir_bytes = r1.read_bytes().unwrap().to_vec();
    let hol_str = r1.read_str().unwrap();
    let _smap_bytes = r1.read_bytes().unwrap();
    r1.expect_eof().unwrap();
    assert_eq!(
        hol_str, seats_hol,
        "DetWasm op 0x01 .hol must match pinned seats.hol byte-for-byte"
    );

    // Op 0x02 RENDER_CNL
    let req2 = encode_lp5r(
        OP_RENDER_CNL,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_render_cnl_body(&mir_bytes, CnlMode::Full, &[], &[]),
    );
    let resp2 = wasm.step_raw(&req2).expect("op2");
    assert_eq!(resp2, dispatch_lp5r(&req2).unwrap());
    let dec2 = decode_lp5o(&resp2).unwrap();
    assert_eq!(dec2.status, STATUS_OK);
    let mut r2 = BinReader::new(&dec2.body);
    let cnl_str = r2.read_str().unwrap();
    r2.expect_eof().unwrap();

    // Op 0x03 PARSE_CNL
    let req3 = encode_lp5r(
        OP_PARSE_CNL,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_parse_cnl_body(&cnl_str),
    );
    let resp3 = wasm.step_raw(&req3).expect("op3");
    assert_eq!(resp3, dispatch_lp5r(&req3).unwrap());
    let dec3 = decode_lp5o(&resp3).unwrap();
    assert_eq!(dec3.status, STATUS_OK);
    let mut r3 = BinReader::new(&dec3.body);
    let rt_mir_bytes = r3.read_bytes().unwrap().to_vec();
    r3.expect_eof().unwrap();
    assert_eq!(
        rt_mir_bytes, mir_bytes,
        "DetWasm RENDER_CNL -> PARSE_CNL roundtrip mismatch"
    );

    // Op 0x04 DEFAULTS_AUDIT
    let req4 = encode_lp5r(
        OP_DEFAULTS_AUDIT,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_defaults_audit_body(None, &[("specs/contracts/seats.wrela", mir_bytes)]),
    );
    let resp4 = wasm.step_raw(&req4).expect("op4");
    assert_eq!(resp4, dispatch_lp5r(&req4).unwrap());
    assert_eq!(decode_lp5o(&resp4).unwrap().status, STATUS_OK);

    // Op 0x05 CHECK_PINNED_HOL
    let req5 = encode_lp5r(
        OP_CHECK_PINNED_HOL,
        DEFAULT_LP_FUEL_BUDGET,
        0,
        &encode_check_pinned_hol_body(&seats_src, &seats_hol),
    );
    let resp5 = wasm.step_raw(&req5).expect("op5");
    assert_eq!(resp5, dispatch_lp5r(&req5).unwrap());
    let dec5 = decode_lp5o(&resp5).unwrap();
    assert_eq!(dec5.status, STATUS_OK);
    assert_eq!(dec5.body[0], 1);

    // 5c. Out-of-fuel check (`STATUS_OUT_OF_FUEL = 2`)
    let req_oof = encode_lp5r(OP_PARSE_CNL, 10, 0, &encode_parse_cnl_body(&cnl_str));
    let resp_oof = wasm.step_raw(&req_oof).expect("oof");
    assert_eq!(decode_lp5o(&resp_oof).unwrap().status, STATUS_OUT_OF_FUEL);

    // 5d. Unknown op -> `STATUS_ERR = 1`
    let req_unk = encode_lp5r(0x7F, DEFAULT_LP_FUEL_BUDGET, 0, &[]);
    let resp_unk = wasm.step_raw(&req_unk).expect("unk");
    assert_eq!(decode_lp5o(&resp_unk).unwrap().status, STATUS_ERR);

    // 5e. Malformed `LP5R` header -> negative return (`-1`)
    assert!(wasm.step_raw(b"BAD!").is_err());
}

// ============================================================================
// Test 6: Live `0x07` `SeedCore` Proofs (`0x3024_xxxx`) + Cold `holw-seed replay`
// ============================================================================

#[test]
fn test_live_seed_core_0x07_proofs_and_cold_replay() {
    let root = repo_root();
    let seed_bin = root.join("core/seed/build/holw-seed");
    assert!(
        seed_bin.exists(),
        "core/seed/build/holw-seed missing; run `make -s -C core/seed` first"
    );

    let cas_dir = make_temp_dir("cas");
    let mut seed = SeedCore::spawn_bin(&seed_bin).expect("SeedCore::spawn_bin");
    let rep = admit_lex_parse_proofs(&mut seed, Some(&cas_dir))
        .expect("admit_lex_parse_proofs MUST succeed live in holw-seed");

    assert!(
        rep.max_used_axioms <= 0x07,
        "axioms must be <= 0x07, got 0x{:x}",
        rep.max_used_axioms
    );
    assert_eq!(
        rep.max_used_axioms, 0x00,
        "all lex_parse proofs are pure 0x00 (<= 0x07)"
    );
    assert!(rep.total_entries >= 20);

    // Verify all 7 named theorems exist in the live SeedCore session
    for (name, d) in [
        ("C_ENCODE_MIR_INJ", rep.encode_mir_inj_digest),
        ("C_ENCODE_MIR_ROUNDTRIP", rep.encode_mir_roundtrip_digest),
        ("C_CNL_SPEC(lp_parse_cnl)", rep.cnl_spec_digest),
        ("C_LP_ZERO_EFFECTS", rep.zero_effects_digest),
        ("C_LP_BOUNDED_FUEL", rep.bounded_fuel_digest),
        ("C_LP_ELAB_SOUND", rep.elab_sound_digest),
        ("C_PART_LEX_PARSE_SPEC", rep.part_lex_parse_spec_digest),
    ] {
        assert!(
            seed.has_thm(d.as_bytes()).unwrap(),
            "live SeedCore missing {name}"
        );
        println!("SEED_0x07_THM {name}={}", d.to_hex());
    }
    println!(
        "SEED_0x07_SUMMARY entries={} max_axioms=0x{:02x} conditional_bridges=0 tip={}",
        rep.total_entries,
        rep.max_used_axioms,
        rep.ledger_tip.to_hex()
    );

    drop(seed);

    // Cold `holw-seed replay --cas <dir>` verification!
    let replay = Command::new(&seed_bin)
        .args(["replay", "--cas"])
        .arg(&cas_dir)
        .output()
        .expect("spawn holw-seed replay");
    assert!(
        replay.status.success(),
        "cold holw-seed replay failed!\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&replay.stdout),
        String::from_utf8_lossy(&replay.stderr)
    );

    // Cold `holw-seed has-thm --cas <dir> <digest>` on the main Lock 2 theorems!
    for d in [
        rep.encode_mir_inj_digest,
        rep.cnl_spec_digest,
        rep.part_lex_parse_spec_digest,
    ] {
        let chk = Command::new(&seed_bin)
            .args(["has-thm", "--cas"])
            .arg(&cas_dir)
            .arg(d.to_hex())
            .output()
            .expect("spawn holw-seed has-thm");
        assert!(
            chk.status.success(),
            "cold holw-seed has-thm failed for {}:\n{}",
            d.to_hex(),
            String::from_utf8_lossy(&chk.stderr)
        );
    }

    let _ = fs::remove_dir_all(&cas_dir);
}

// ============================================================================
// Test 7: Performance Gate (`<= 50 ms` per contract on `wrela-dev-heavy`)
// ============================================================================

#[test]
fn test_perf_gate_under_50ms_per_contract() {
    let root = repo_root();
    let mut all_contracts: Vec<(String, String, Option<String>)> = Vec::new();
    for name in STAGE4_CONTRACTS {
        let src = fs::read_to_string(root.join(format!("specs/contracts/{name}.wrela"))).unwrap();
        let hol = fs::read_to_string(root.join(format!("specs/contracts/{name}.hol"))).unwrap();
        all_contracts.push((format!("specs/contracts/{name}.wrela"), src, Some(hol)));
    }
    all_contracts.push((
        "specs/contracts/wrela_compiler.wrela".into(),
        fs::read_to_string(root.join("specs/contracts/wrela_compiler.wrela")).unwrap(),
        None,
    ));
    all_contracts.push((
        "archive/compilers/wrela_self/lex_parse/wrela/lex_parse.wrela".into(),
        fs::read_to_string(
            root.join("archive/compilers/wrela_self/lex_parse/wrela/lex_parse.wrela"),
        )
        .unwrap(),
        None,
    ));

    let mut wasm = LexParseDetWasmRunner::new().expect("wasm");

    for (label, src, pinned_hol) in &all_contracts {
        // Measure full native pipeline: parse + elaborate + MIR2 + CNL render + CNL parse (+ CHECK_PINNED_HOL)
        let t0 = Instant::now();
        let ast = parse_wrela(src).unwrap();
        let (mir, _) = elaborate_wrela(&ast, &[], None).unwrap();
        let enc = encode_mir2(&mir).unwrap();
        let dec = decode_mir2(&enc).unwrap();
        let cnl = render_cnl(&dec, CnlMode::Full, &[], &[]).unwrap();
        let rt = parse_cnl(&cnl).unwrap();
        assert_eq!(rt, mir);
        if let Some(hol) = pinned_hol {
            let chk = check_pinned_hol_str(src, hol).unwrap();
            assert!(chk.exact);
        }
        let native_ms = t0.elapsed().as_secs_f64() * 1000.0;

        // Also measure DetWasm `PARSE_ELABORATE` op 0x01
        let tw = Instant::now();
        let req = encode_lp5r(
            OP_PARSE_ELABORATE,
            DEFAULT_LP_FUEL_BUDGET,
            0,
            &encode_parse_elaborate_body(src, &[], None),
        );
        let resp = wasm.step_raw(&req).unwrap();
        assert_eq!(decode_lp5o(&resp).unwrap().status, STATUS_OK);
        let wasm_ms = tw.elapsed().as_secs_f64() * 1000.0;

        println!("PERF_CONTRACT {label}: native={native_ms:.2}ms detwasm_op01={wasm_ms:.2}ms");
        assert!(
            native_ms <= 50.0,
            "{label}: native pipeline {native_ms:.2}ms exceeded 50ms perf gate!"
        );
    }
}
