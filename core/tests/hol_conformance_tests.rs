#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "../../tests/fixtures/reader.rs"]
mod fixture_reader;

use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use fixture_reader::{sha256, to_hex, FixtureStore, HolFixtureCase, FIXTURE_FORMAT_VERSION};
use holw_core::hol::{AxiomSet, HolError, Kernel};
use holw_core::holb::{decode_holb, encode_term_canonical};

fn to_hex_lower(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    to_hex(bytes)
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

fn run_rust_case(case: &HolFixtureCase) -> String {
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

fn compare_fixture_cases(cases: &[HolFixtureCase]) -> Result<(usize, usize), String> {
    let mut accepted = 0usize;
    let mut rejected = 0usize;
    for (idx, case) in cases.iter().enumerate() {
        let rust_line = run_rust_case(case);
        if rust_line != case.expected_output {
            return Err(format!(
                "mismatch at case #{idx} ({}):\n  rust=`{rust_line}`\n  fixture=`{}`",
                case.label, case.expected_output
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

#[test]
fn hol_proof_step_differential_conformance_1000_plus() {
    let store = FixtureStore::workspace();
    let cases = store
        .load_hol_suite("hol_conformance")
        .expect("load versioned HOL conformance fixtures");
    assert_eq!(
        cases.len(),
        1206,
        "expected exact 1,206 HOL conformance cases, got {}",
        cases.len()
    );

    let (accepted, rejected) =
        compare_fixture_cases(&cases).expect("Rust vs versioned HOL fixture mismatch");

    println!(
        "HOL fixture conformance passed: {} total cases ({} accepted, {} rejected)",
        cases.len(),
        accepted,
        rejected
    );
    assert!(
        accepted >= 750,
        "expected >= 750 accepted cases, got {accepted}"
    );
    assert!(
        rejected >= 300,
        "expected >= 300 rejected cases, got {rejected}"
    );
}

#[test]
fn negative_differential_catches_concl_mutation_and_verdict_flip() {
    let store = FixtureStore::workspace();
    let cases = store
        .load_hol_suite("hol_negative_base")
        .expect("load HOL negative base fixtures");
    assert_eq!(cases.len(), 2);
    compare_fixture_cases(&cases).expect("baseline pair must match");

    // 1. Shifted conclusion (canonical term bytes changed) -> MUST fail immediately
    let parts: Vec<&str> = cases[0].expected_output.split(' ').collect();
    assert_eq!(parts.len(), 3);
    let mut mutated_concl = cases.clone();
    let mut hex_bytes: Vec<u8> = parts[1].as_bytes().to_vec();
    hex_bytes[0] = if hex_bytes[0] == b'0' { b'1' } else { b'0' };
    mutated_concl[0].expected_output = format!(
        "OK {} {}",
        String::from_utf8(hex_bytes).unwrap(),
        parts[2]
    );
    assert!(
        compare_fixture_cases(&mutated_concl).is_err(),
        "shifted conclusion must fail fixture comparator"
    );

    // 2. Changed axiom bitmask -> MUST fail immediately
    let mut mutated_mask = cases.clone();
    let wrong_mask = parts[2].parse::<u32>().unwrap() ^ AxiomSet::HOL_ETA.0;
    mutated_mask[0].expected_output = format!("OK {} {wrong_mask}", parts[1]);
    assert!(
        compare_fixture_cases(&mutated_mask).is_err(),
        "changed axiom mask must fail fixture comparator"
    );

    // 3. Mutated verdict OK -> ERR -> MUST fail immediately
    let mut flipped_ok = cases.clone();
    flipped_ok[0].expected_output = "ERR NotBool".to_string();
    assert!(
        compare_fixture_cases(&flipped_ok).is_err(),
        "flipped OK->ERR verdict must fail fixture comparator"
    );

    // 4. Mutated verdict ERR -> OK -> MUST fail immediately
    let mut flipped_err = cases.clone();
    flipped_err[1].expected_output = "OK 00 0".to_string();
    assert!(
        compare_fixture_cases(&flipped_err).is_err(),
        "flipped ERR->OK verdict must fail fixture comparator"
    );

    // 5. Wrong error tag -> MUST fail immediately
    let mut wrong_err_tag = cases;
    wrong_err_tag[1].expected_output = "ERR TypeMismatch".to_string();
    assert!(
        compare_fixture_cases(&wrong_err_tag).is_err(),
        "mismatched error tag must fail fixture comparator"
    );
}

#[test]
fn fixture_manifest_integrity_and_negative_reader_checks() {
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    // Verify FIPS 180-4 vectors on the reader's pure-std SHA-256 implementation.
    assert_eq!(
        to_hex(&sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        to_hex(&sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    let store = FixtureStore::workspace();
    let manifest = store.manifest();
    assert_eq!(manifest.format_version, FIXTURE_FORMAT_VERSION);
    assert_eq!(manifest.lean_toolchain, "leanprover/lean4:v4.36.0");
    assert!(
        matches!(manifest.source_git_revision.len(), 40 | 64)
            && manifest
                .source_git_revision
                .bytes()
                .all(|b| b.is_ascii_hexdigit()),
        "unexpected source_git_revision `{}`",
        manifest.source_git_revision
    );
    assert_eq!(manifest.entries.len(), 15);
    assert!(store.blob_count() > 2000);

    let total_items = store
        .verify_all_manifest_files()
        .expect("all 15 fixture files must match manifest SHA-256 digests and exact case counts");
    assert_eq!(total_items, 5302);

    // Negative check A: removed case fails exact case-count validation in parser.
    let hol_neg_raw = fs::read_to_string(store.dir().join("hol_negative_base.tsv"))
        .expect("read hol_negative_base.tsv");
    let lines: Vec<&str> = hol_neg_raw.lines().collect();
    let truncated = format!("{}\n", lines[..lines.len() - 1].join("\n"));
    let count_err = store
        .parse_hol_suite_str("hol_negative_base", &truncated, 2)
        .expect_err("removed case must fail case count check");
    assert!(
        count_err.contains("case count mismatch"),
        "unexpected removed-case error: {count_err}"
    );

    // Negative checks B & C on a minimal isolated fixture directory:
    //   B1) Removing a case without updating manifest fails SHA-256 verification.
    //   B2) Removing a case and updating SHA-256 without updating case count fails count mismatch.
    //   C)  Altering a single opcode byte in blobs.tsv fails blob SHA-256 verification.
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!(
        "wrela_fixture_neg_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("create temp fixture dir");

    let sample_wasm: &[u8] = b"\0asm\x01\0\0\0\x01\x05\x01\x60\0\x01\x7f\x03\x02\x01\0\x07\x09\x01\x05check\0\0\x0a\x06\x01\x04\0\x41\x2a\x0b";
    let sample_hash = to_hex(&sha256(sample_wasm));
    let sample_bid = &sample_hash[..16];
    let blobs_txt = format!(
        "# format=wrela-fixtures-blobs-v1\nblob_id\tsha256\tbyte_len\thex\n{sample_bid}\t{sample_hash}\t{}\t{}\n",
        sample_wasm.len(),
        to_hex(sample_wasm)
    );
    let suite_txt = format!(
        "# format=wrela-fixtures-detwasm-v1\nlabel\tmode\twasm\tinput\tfuel\texpected_output\ncase_a\tnarrow\t@{sample_bid}\t-\t32\tOK_I32 42 2\ncase_b\tnarrow\t@{sample_bid}\t-\t64\tOK_I32 42 2\n"
    );
    let write_manifest = |blobs_bytes: &[u8], suite_bytes: &[u8], suite_cases: usize| {
        let m = format!(
            "# format_version\t{FIXTURE_FORMAT_VERSION}\n# lean_toolchain\tleanprover/lean4:v4.36.0\n# source_git_revision\t0000000000000000000000000000000000000000\nsuite\tfile\tkind\tgenerator_seed\tcases\tsha256\nblobs\tblobs.tsv\tblobs\tcontent-addressed\t1\t{}\nsample\tsample.tsv\tdetwasm\tdeterministic-fixed\t{suite_cases}\t{}\n",
            to_hex(&sha256(blobs_bytes)),
            to_hex(&sha256(suite_bytes)),
        );
        fs::write(tmp.join("manifest.tsv"), m).expect("write manifest");
    };

    fs::write(tmp.join("blobs.tsv"), &blobs_txt).expect("write blobs");
    fs::write(tmp.join("sample.tsv"), &suite_txt).expect("write suite");
    write_manifest(blobs_txt.as_bytes(), suite_txt.as_bytes(), 2);

    // Baseline minimal fixture directory loads cleanly.
    let loaded = FixtureStore::load_dir(&tmp).expect("load clean temp fixture dir");
    assert_eq!(loaded.load_detwasm_suite("sample").expect("load sample").len(), 2);

    // B1: Remove case_b without touching manifest -> fails SHA-256 digest verification!
    let removed_suite_txt = format!(
        "# format=wrela-fixtures-detwasm-v1\nlabel\tmode\twasm\tinput\tfuel\texpected_output\ncase_a\tnarrow\t@{sample_bid}\t-\t32\tOK_I32 42 2\n"
    );
    fs::write(tmp.join("sample.tsv"), &removed_suite_txt).expect("write truncated suite");
    let err_sha = loaded
        .load_detwasm_suite("sample")
        .expect_err("removed case must fail manifest SHA-256 verification");
    assert!(
        err_sha.contains("SHA-256 mismatch"),
        "unexpected digest error: {err_sha}"
    );

    // B2: Update manifest SHA-256 while keeping expected case count = 2 -> fails case-count verification!
    write_manifest(blobs_txt.as_bytes(), removed_suite_txt.as_bytes(), 2);
    let loaded_b2 = FixtureStore::load_dir(&tmp).expect("load manifest for count check");
    let err_cnt = loaded_b2
        .load_detwasm_suite("sample")
        .expect_err("removed case with updated digest must still fail manifest case count");
    assert!(
        err_cnt.contains("case count mismatch"),
        "unexpected count error: {err_cnt}"
    );

    // C: Alter 1 opcode byte inside blobs.tsv (0x2a -> 0x2b) and update manifest -> fails blob SHA-256 check!
    let mut bad_wasm = sample_wasm.to_vec();
    let idx = bad_wasm.iter().rposition(|&b| b == 0x2a).expect("const 42");
    bad_wasm[idx] = 0x2b;
    let bad_blobs_txt = format!(
        "# format=wrela-fixtures-blobs-v1\nblob_id\tsha256\tbyte_len\thex\n{sample_bid}\t{sample_hash}\t{}\t{}\n",
        bad_wasm.len(),
        to_hex(&bad_wasm)
    );
    fs::write(tmp.join("blobs.tsv"), &bad_blobs_txt).expect("write tampered blobs");
    write_manifest(bad_blobs_txt.as_bytes(), removed_suite_txt.as_bytes(), 1);
    let loaded_c = FixtureStore::load_dir(&tmp).expect("load tampered blob index");
    let err_blob = loaded_c
        .load_detwasm_suite("sample")
        .expect_err("tampered opcode byte in blobs.tsv must fail blob SHA-256 check");
    assert!(
        err_blob.contains("SHA-256 mismatch"),
        "unexpected blob tamper error: {err_blob}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
