#![forbid(unsafe_code)]

//! Stage 5 M1 (`PR-53b`) End-to-End CLI tests for all 4 proof accelerators:
//! - `wrela falsify --json` (exit 0 / 1 / 2)
//! - `wrela sketch --check --json` (dry-run `SeedCore`, forbids `--admit`)
//! - `wrela goals --json` + `wrela stitch --check --json` (`.hld2` -> live `SeedCore` `.holb`)
//! - `wrela catalog match --goal --json` (cold build + warm `UIX2` cache)

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_policy::parse_json_value;
use holw_core::seed::SeedCore;
use holw_sdk::v2::{
    encode_holb_v2, hv2_holb, V2Holb, V2LedgerRecord, V2ProofOp, V2Record, LEDGER_KIND_HOLB,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_stage5_accel_e2e_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        Self(dir)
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

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn wrela_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wrela")
}

fn run_wrela(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(wrela_bin())
        .args(args)
        .output()
        .expect("spawn wrela");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn write_v2_cas_with_poly_refl(cas_dir: &Path) -> [u8; 128] {
    let holb = encode_holb_v2(&V2Holb {
        records: vec![
            V2Record::TyVar { var_id: 0 },
            V2Record::TmFVar { id: 0, ty_idx: 0 },
            V2Record::Op(V2ProofOp::Refl { term: 0 }),
        ],
    })
    .expect("encode poly refl");

    let mut seed = SeedCore::spawn().expect("spawn seed");
    let (thm_digest, rec_bytes) = seed.admit_holb(&holb).expect("admit poly refl");
    seed.close().expect("close seed");

    let rec = V2LedgerRecord::decode(&rec_bytes).expect("decode rec");
    assert_eq!(rec.kind, LEDGER_KIND_HOLB);
    assert_eq!(rec.blob_digest, hv2_holb(&holb));

    let blob_path = cas_dir.join(rec.blob_digest.cas_rel_path("holb"));
    fs::create_dir_all(blob_path.parent().expect("parent")).expect("mkdir blob");
    fs::write(&blob_path, &holb).expect("write blob");

    let ledger_path = cas_dir.join("v2").join("ledger.bin");
    fs::create_dir_all(ledger_path.parent().expect("parent")).expect("mkdir ledger");
    fs::write(&ledger_path, rec_bytes).expect("write ledger");

    thm_digest
}

#[test]
fn e2e_falsify_goal_checker_and_machine_exit_codes_and_json() {
    let tmp = TempDir::new("falsify");

    // 1. True goal -> exit 0
    let true_goal = "(app (app (const 0x00000000 bool) (fvar 0 bool)) (fvar 0 bool))";
    let (c0, out0, err0) = run_wrela(&["falsify", "--goal", true_goal, "--json"]);
    assert_eq!(c0, 0, "true goal failed: stdout={out0} stderr={err0}");
    let j0 = parse_json_value(&out0).expect("valid json");
    assert_eq!(
        j0.as_obj()
            .and_then(|o| o.get("verdict"))
            .and_then(|v| v.as_str()),
        Some("no_counterexample_found")
    );
    assert_eq!(
        j0.as_obj()
            .and_then(|o| o.get("digest_alg"))
            .and_then(|v| v.as_str()),
        Some("v2:sha512+sha3_512")
    );

    // 2. False goal -> exit 1
    let false_goal = "(app (app (const 0x00000000 bool) (fvar 0 bool)) (fvar 1 bool))";
    let (c1, out1, err1) = run_wrela(&["falsify", "--goal", false_goal, "--json"]);
    assert_eq!(c1, 1, "false goal must exit 1: stdout={out1} stderr={err1}");
    let j1 = parse_json_value(&out1).expect("valid json");
    assert_eq!(
        j1.as_obj()
            .and_then(|o| o.get("verdict"))
            .and_then(|v| v.as_str()),
        Some("counterexample_found")
    );

    // 3. Unsupported fragment (`ind`) -> exit 2
    let ind_goal = "(app (app (const 0x00000000 ind) (fvar 0 ind)) (fvar 1 ind))";
    let (c2, out2, _) = run_wrela(&["falsify", "--goal", ind_goal, "--json"]);
    assert_eq!(c2, 2, "unsupported fragment must exit 2: stdout={out2}");

    // 4. Checker mode (always-accept on reject corpus -> exit 1)
    let chk_path = tmp.path().join("bad.chkisa");
    let corpus_path = tmp.path().join("corpus.jsonl");
    fs::write(&chk_path, [22u8, 1, 0, 0]).expect("write chkisa");
    fs::write(
        &corpus_path,
        "{\"claim_pkg_hex\":\"010203\",\"cert_hex\":\"aabbcc\",\"expect\":\"reject\"}\n",
    )
    .expect("write corpus");
    let (cc, cout, cerr) = run_wrela(&[
        "falsify",
        "--checker",
        &chk_path.to_string_lossy(),
        "--corpus",
        &corpus_path.to_string_lossy(),
        "--json",
    ]);
    assert_eq!(cc, 1, "broken checker must exit 1: stdout={cout} stderr={cerr}");

    // 5. Machine mode (`specs/contracts/seats.wrela` -> exit 0)
    let seats = workspace_root().join("specs/contracts/seats.wrela");
    let (cm, mout, merr) = run_wrela(&[
        "falsify",
        "--machine",
        &seats.to_string_lossy(),
        "--max-samples",
        "64",
        "--json",
    ]);
    assert_eq!(cm, 0, "seats falsify must exit 0: stdout={mout} stderr={merr}");
}

#[test]
fn e2e_sketch_goals_stitch_and_catalog_match_live_seed() {
    let tmp = TempDir::new("pipeline");
    let cas_dir = tmp.path().join("cas");
    let cat_dir = tmp.path().join("catalog");
    fs::create_dir_all(&cat_dir).expect("mkdir catalog");
    let _poly_thm = write_v2_cas_with_poly_refl(&cas_dir);

    // 1. `wrela catalog match` cold build + warm cache hit!
    let goal_s = "(app (app (const 0x00000000 bool) (fvar 7 bool)) (fvar 7 bool))";
    let cas_s = cas_dir.to_string_lossy().into_owned();
    let cat_s = cat_dir.to_string_lossy().into_owned();

    let (mc1, mout1, merr1) = run_wrela(&[
        "catalog",
        "match",
        "--goal",
        goal_s,
        "--cas",
        &cas_s,
        "--catalog",
        &cat_s,
        "--json",
    ]);
    assert_eq!(mc1, 0, "catalog match cold failed: {mout1} {merr1}");
    let jm1 = parse_json_value(&mout1).expect("match json");
    assert_eq!(
        jm1.as_obj()
            .and_then(|o| o.get("corpus_size"))
            .and_then(|v| v.as_u64()),
        Some(1)
    );
    let hits_len = jm1
        .as_obj()
        .and_then(|o| o.get("hits"))
        .and_then(|v| v.as_array())
        .map(<[_]>::len);
    assert_eq!(hits_len, Some(1));

    // Warm run uses cached UIX2!
    let (mc2, mout2, merr2) = run_wrela(&[
        "catalog",
        "match",
        "--goal",
        goal_s,
        "--cas",
        &cas_s,
        "--catalog",
        &cat_s,
        "--json",
    ]);
    assert_eq!(mc2, 0, "catalog match warm failed: {mout2} {merr2}");
    assert!(cas_dir.join("v2").join("unify").is_dir());

    // 2. `wrela sketch` with `auto` using `--catalog` + `--check` (live SeedCore!)
    let auto_sketch_path = tmp.path().join("auto.sketch");
    let auto_out_path = tmp.path().join("auto.holb");
    fs::write(
        &auto_sketch_path,
        format!("sketch auto_e2e {{\n  goal {goal_s};\n  exact auto;\n}}\n"),
    )
    .expect("write auto.sketch");

    let (sc, sout, serr) = run_wrela(&[
        "sketch",
        &auto_sketch_path.to_string_lossy(),
        "--cas",
        &cas_s,
        "--catalog",
        &cat_s,
        "--out",
        &auto_out_path.to_string_lossy(),
        "--check",
        "--json",
    ]);
    assert_eq!(sc, 0, "sketch auto --check failed: stdout={sout} stderr={serr}");
    let js = parse_json_value(&sout).expect("sketch json");
    assert_eq!(
        js.as_obj()
            .and_then(|o| o.get("verified_by_seed"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );

    // Reject `--admit` on `wrela sketch`!
    let (bad_sc, _, bad_serr) = run_wrela(&[
        "sketch",
        &auto_sketch_path.to_string_lossy(),
        "--out",
        &auto_out_path.to_string_lossy(),
        "--admit",
    ]);
    assert_ne!(bad_sc, 0, "--admit must be rejected");
    assert!(bad_serr.contains("--admit"));

    // 3. `wrela sketch` (with hole) -> `.hld2` -> `wrela goals --catalog` -> `wrela stitch --check`
    let hole_sketch_path = tmp.path().join("draft.sketch");
    let draft_path = tmp.path().join("draft.hld2");
    fs::write(
        &hole_sketch_path,
        format!("sketch hole_e2e {{\n  goal {goal_s};\n  hole 0 \"fill_refl\";\n}}\n"),
    )
    .expect("write draft.sketch");

    let (hc, hout, herr) = run_wrela(&[
        "sketch",
        &hole_sketch_path.to_string_lossy(),
        "--out",
        &draft_path.to_string_lossy(),
        "--json",
    ]);
    assert_eq!(hc, 0, "sketch hole failed: {hout} {herr}");
    let jh = parse_json_value(&hout).expect("hole sketch json");
    assert_eq!(
        jh.as_obj()
            .and_then(|o| o.get("format"))
            .and_then(|v| v.as_str()),
        Some("hld2")
    );

    // `wrela goals` with `--catalog` enrichment!
    let (gc, gout, gerr) = run_wrela(&[
        "goals",
        &draft_path.to_string_lossy(),
        "--cas",
        &cas_s,
        "--catalog",
        &cat_s,
        "--json",
    ]);
    assert_eq!(gc, 0, "goals failed: {gout} {gerr}");
    let jg = parse_json_value(&gout).expect("goals json");
    let matches_len = jg
        .as_obj()
        .and_then(|o| o.get("holes"))
        .and_then(|v| v.as_array())
        .and_then(|a| a.first())
        .and_then(|h| h.as_obj())
        .and_then(|o| o.get("top_catalog_matches"))
        .and_then(|v| v.as_array())
        .map(<[_]>::len);
    assert_eq!(matches_len, Some(1), "goals must enrich top_catalog_matches");

    // `wrela stitch --check` using `auto.holb` as fragment 0!
    let stitched_path = tmp.path().join("stitched.holb");
    let fill_arg = format!("0={}", auto_out_path.to_string_lossy());
    let (stc, stout, sterr) = run_wrela(&[
        "stitch",
        "--draft",
        &draft_path.to_string_lossy(),
        "--fill",
        &fill_arg,
        "--out",
        &stitched_path.to_string_lossy(),
        "--cas",
        &cas_s,
        "--check",
        "--json",
    ]);
    assert_eq!(stc, 0, "stitch --check failed: {stout} {sterr}");
    let jst = parse_json_value(&stout).expect("stitch json");
    assert_eq!(
        jst.as_obj()
            .and_then(|o| o.get("verified_by_seed"))
            .and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        jst.as_obj()
            .and_then(|o| o.get("holes_filled"))
            .and_then(|v| v.as_u64()),
        Some(1)
    );
}
