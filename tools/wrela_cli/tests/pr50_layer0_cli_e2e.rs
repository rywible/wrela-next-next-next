#![forbid(unsafe_code)]

//! PR-50 live Layer-0 `SeedCore` + `holw-seed replay --cas` end-to-end CLI verification.
//!
//! Exercises:
//! 1. `wrela check <contract.wrela> --json`
//! 2. `wrela compile <contract.wrela> --plan all --out <dir>`
//! 3. `wrela submit --cas <dir> --suite default --json` (`genesis_replay.ok == true`, `conditional_bridges == 0`)
//! 4. `wrela catalog sync --cas <dir> --out <mechanical.jsonl> --digest-alg v2 --json` + `--check`
//! 5. Live `holw_core::seed::SeedCore` IPC admission (`used_axioms <= 0x07`, `conditional_bridges == 0`)
//!    followed by standalone `kernel/c99/build/holw-seed replay --cas <v2_cas>` and
//!    `holw-seed has-thm --cas <v2_cas> <256-hex>` from genesis, plus a 1-byte tamper rejection control.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::seed_fresh_store_with_theories;
use archive_policy::parse_json_value;
use holw_core::seed::SeedCore;
use holw_sdk::cas::CasStore;
use holw_sdk::core::Core;
use holw_sdk::hol::HolArena;
use holw_sdk::holb::decode_holb;
use holw_sdk::v2::{encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, V2Error};

const FOUNDATIONAL_0X07: u32 = 0x07;
static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let n = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_pr50_layer0_cli_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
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
        .expect("spawn wrela binary");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn resolve_holw_seed_bin() -> PathBuf {
    if let Ok(explicit) = std::env::var("HOLW_SEED_BIN") {
        if !explicit.is_empty() {
            return PathBuf::from(explicit);
        }
    }
    let seed_dir = workspace_root().join("kernel/c99");
    let bin = seed_dir.join("build/holw-seed");
    if !bin.is_file() {
        let status = Command::new("make")
            .args(["-s", "-C"])
            .arg(&seed_dir)
            .status()
            .expect("build kernel/c99/build/holw-seed");
        assert!(status.success(), "make -C kernel/c99 failed");
    }
    bin
}

#[test]
fn pr50_layer0_cli_and_holw_seed_genesis_replay_e2e() {
    let ws = workspace_root();
    let root = TempDir::new("e2e");
    let contract = ws.join("specs/contracts/wrapping_i32.wrela");
    let contract_s = contract.to_string_lossy().into_owned();

    // 1. Live `wrela check --json`
    let (chk_code, chk_out, chk_err) = run_wrela(&["check", &contract_s, "--json"]);
    assert_eq!(
        chk_code, 0,
        "wrela check failed: stdout={chk_out} stderr={chk_err}"
    );
    let chk_json = parse_json_value(&chk_out).expect("valid JSON from wrela check");
    assert_eq!(
        chk_json
            .as_obj()
            .and_then(|o| o.get("ok"))
            .and_then(|v| v.as_bool()),
        Some(true),
        "expected ok=true in wrela check JSON: {chk_out}"
    );

    // 2. Live `wrela compile --plan all --out <out_dir>`
    let out_dir = root.path().join("compiled");
    let out_s = out_dir.to_string_lossy().into_owned();
    let (cmp_code, cmp_out, cmp_err) =
        run_wrela(&["compile", &contract_s, "--plan", "all", "--out", &out_s]);
    assert_eq!(
        cmp_code, 0,
        "wrela compile failed: stdout={cmp_out} stderr={cmp_err}"
    );
    assert!(
        fs::read_dir(&out_dir)
            .expect("read compile out_dir")
            .next()
            .is_some(),
        "wrela compile produced no output artifacts"
    );

    // 3. Seed CAS and run live `wrela submit --json`
    let cas_dir = root.path().join("cas");
    let cas_s = cas_dir.to_string_lossy().into_owned();
    {
        let mut core = Core::open(&cas_dir).expect("open CAS");
        seed_fresh_store_with_theories(&mut core).expect("seed fresh store with theories");
        assert_eq!(
            core.conditional_checker_bridges().len(),
            0,
            "seeded CAS must have conditional_bridges = 0"
        );
    }

    let (sub_code, sub_out, sub_err) =
        run_wrela(&["submit", "--cas", &cas_s, "--suite", "default", "--json"]);
    assert!(
        sub_code == 0 || sub_code == 1,
        "unexpected wrela submit exit code {sub_code}: stdout={sub_out} stderr={sub_err}"
    );
    let sub_json = parse_json_value(&sub_out).expect("valid JSON from wrela submit");
    let replay_obj = sub_json
        .as_obj()
        .and_then(|o| o.get("genesis_replay"))
        .and_then(|v| v.as_obj())
        .expect("genesis_replay object in wrela submit JSON");
    assert_eq!(
        replay_obj.get("ok").and_then(|v| v.as_bool()),
        Some(true),
        "genesis_replay.ok must be true: {sub_out}"
    );
    assert_eq!(
        replay_obj.get("conditional_bridges").and_then(|v| v.as_u64()),
        Some(0),
        "genesis_replay.conditional_bridges must be 0: {sub_out}"
    );

    // 4. Live `wrela catalog sync --digest-alg v2 --json` + `--check`
    let mech_path = root.path().join("catalog/mechanical.jsonl");
    let mech_s = mech_path.to_string_lossy().into_owned();
    let (sync_code, sync_out, sync_err) = run_wrela(&[
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--digest-alg",
        "v2",
        "--commit",
        "pr50layer0e2e",
        "--json",
    ]);
    assert_eq!(
        sync_code, 0,
        "wrela catalog sync failed: stdout={sync_out} stderr={sync_err}"
    );
    assert!(
        sync_out.contains(r#""digest_alg":"v2:sha512+sha3_512""#),
        "expected v2 digest_alg in sync output: {sync_out}"
    );
    let (sync_chk_code, sync_chk_out, sync_chk_err) = run_wrela(&[
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--digest-alg",
        "v2",
        "--commit",
        "pr50layer0e2e",
        "--check",
    ]);
    assert_eq!(
        sync_chk_code, 0,
        "wrela catalog sync --check failed: stdout={sync_chk_out} stderr={sync_chk_err}"
    );

    // 5. Live Layer-0 `SeedCore` admission + standalone `holw-seed replay --cas` from genesis
    let core = Core::replay(&cas_dir).expect("replay SDK CAS");
    assert_eq!(core.conditional_checker_bridges().len(), 0);
    let cas = CasStore::open(&cas_dir).expect("open SDK CasStore");

    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let mut legacy_to_v2: HashMap<[u8; 32], Digest128> = HashMap::new();
    let mut skipped_legacy: HashSet<[u8; 32]> = HashSet::new();
    let v2_cas_dir = root.path().join("v2_cas");
    let v2_root = v2_cas_dir.join("v2");
    fs::create_dir_all(&v2_root).expect("create v2 cas dir");

    let mut ledger_bytes = Vec::new();
    let mut first_blob_path: Option<PathBuf> = None;
    let mut admitted_digests: Vec<[u8; 128]> = Vec::new();
    let mut max_axioms = 0u32;

    for entry in core.entries() {
        if (entry.used_axioms & !FOUNDATIONAL_0X07) != 0 {
            skipped_legacy.insert(entry.thm_hash);
            continue;
        }
        let Ok(legacy_blob) = cas.get_holb(&entry.proof_hash) else {
            skipped_legacy.insert(entry.thm_hash);
            continue;
        };
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob).expect("decode legacy holb");
        let v2_blob = match encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = legacy_to_v2.get(h) {
                return Ok(d);
            }
            if skipped_legacy.contains(h) {
                return Err(V2Error::LegacyBuiltinForbidden(0));
            }
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            let d = hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)?;
            if seed.has_thm(&d.0).unwrap_or(false) {
                Ok(d)
            } else {
                Err(V2Error::LegacyBuiltinForbidden(0))
            }
        }) {
            Ok(b) => b,
            Err(V2Error::LegacyBuiltinForbidden(_)) => {
                skipped_legacy.insert(entry.thm_hash);
                continue;
            }
            Err(e) => panic!("transcode entry {} to v2 holb failed: {e}", entry.entry_id),
        };

        let (v2_digest, rec) = match seed.admit_holb(&v2_blob) {
            Ok(pair) => pair,
            Err(holw_core::seed::SeedError::Kernel(-3)) => {
                // Entry references a constant/type defined only in a skipped legacy Wasm-axiom entry.
                skipped_legacy.insert(entry.thm_hash);
                continue;
            }
            Err(e) => panic!("SeedCore rejected entry {}: {e}", entry.entry_id),
        };
        assert!(seed.has_thm(&v2_digest).expect("SeedCore has_thm"));
        let (axioms, canon) = seed.thm_canon(&v2_digest).expect("SeedCore thm_canon");
        assert!(!canon.is_empty(), "empty canonical theorem in SeedCore");
        assert_eq!(
            axioms & !FOUNDATIONAL_0X07,
            0,
            "entry {} exceeded 0x07 axioms: 0x{axioms:x}",
            entry.entry_id
        );
        max_axioms |= axioms;
        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));
        admitted_digests.push(v2_digest);

        // Persist exact `holw-seed replay --cas` v2 layout:
        //   <v2_cas>/v2/ledger.bin
        //   <v2_cas>/v2/<h64[..2]>/<h64[2..]>.holb
        let h64 = hex_encode(&rec[16..80]);
        let shard_dir = v2_root.join(&h64[..2]);
        fs::create_dir_all(&shard_dir).expect("create shard dir");
        let blob_path = shard_dir.join(format!("{}.holb", &h64[2..]));
        fs::write(&blob_path, &v2_blob).expect("write v2 holb blob");
        if first_blob_path.is_none() {
            first_blob_path = Some(blob_path);
        }
        ledger_bytes.extend_from_slice(&rec);
    }

    assert!(
        admitted_digests.len() >= 80,
        "expected >= 80 pure 0x07 theorems admitted into live SeedCore, got {}",
        admitted_digests.len()
    );
    assert_eq!(max_axioms & !FOUNDATIONAL_0X07, 0);

    let (expected_tip, expected_n) = seed.tip().expect("SeedCore tip");
    assert_eq!(expected_n as usize, admitted_digests.len());
    seed.close().expect("close SeedCore");

    fs::write(v2_root.join("ledger.bin"), &ledger_bytes).expect("write v2 ledger.bin");

    let seed_bin = resolve_holw_seed_bin();
    let v2_cas_s = v2_cas_dir.to_string_lossy().into_owned();
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas", &v2_cas_s])
        .output()
        .expect("run holw-seed replay --cas");
    assert!(
        replay_out.status.success(),
        "holw-seed replay --cas failed: stdout={} stderr={}",
        String::from_utf8_lossy(&replay_out.stdout),
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout);
    let expected_line = format!("tip {} entries {}", hex_encode(&expected_tip), expected_n);
    assert_eq!(
        replay_stdout.trim(),
        expected_line,
        "holw-seed replay tip/count mismatch"
    );

    // Verify `holw-seed has-thm --cas` accepts the last admitted theorem
    let last_hex = hex_encode(admitted_digests.last().expect("last digest"));
    let has_thm_out = Command::new(&seed_bin)
        .args(["has-thm", "--cas", &v2_cas_s, &last_hex])
        .output()
        .expect("run holw-seed has-thm");
    assert!(
        has_thm_out.status.success(),
        "holw-seed has-thm failed on admitted theorem"
    );

    // Negative control: 1-byte mutation of a stored v2 .holb blob MUST fail genesis replay
    let tamper_path = first_blob_path.expect("at least one stored v2 holb blob");
    let mut tampered = fs::read(&tamper_path).expect("read v2 holb blob");
    let last_idx = tampered.len() - 1;
    tampered[last_idx] ^= 0x01;
    fs::write(&tamper_path, &tampered).expect("write tampered blob");
    let tamper_out = Command::new(&seed_bin)
        .args(["replay", "--cas", &v2_cas_s])
        .output()
        .expect("run holw-seed replay on tampered CAS");
    assert!(
        !tamper_out.status.success(),
        "holw-seed replay MUST reject 1-byte tampered .holb blob"
    );
}
