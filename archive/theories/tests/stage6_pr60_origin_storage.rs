//! Stage 6 PR-60 Shard 2b integration, genesis-replay, zero-collision,
//! strict `0x07` axiom-purity, live C99 `core/seed/` (`SeedCore` & `holw-seed
//! replay`) verification, 1-byte tamper rejection, and replay wall-time budget
//! tests for `archive/theories/src/origin_storage.rs` (`0x3032_xxxx`).

use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_theories::{
    admit_logic, admit_nat_list, admit_pr47_machine_theories, admit_simulation,
    chkvm::admit_chkvm_v2,
    deciders::admit_decider_theories,
    detvm_sem::admit_detvm_sem,
    detwasm_laws::admit_detwasm_laws_with_deps,
    effects::admit_effects_theory,
    godel_switch::admit_nat_arith,
    las_vegas::admit_las_vegas_theory,
    origin_storage::{
        admit_origin_storage_theory, admit_origin_storage_theory_with_bv, ALL_ORIGIN_STORAGE_IDS,
        _ORIGIN_STORAGE_ID_RANGE,
    },
    prov_holw::admit_prov_holw,
    rewrites::admit_rewrite_theory_package,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::seed::SeedCore;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, hv2_holb, Digest128, V2Error,
};

const FOUNDATIONAL_0X07: u32 = 0x07;
const WASM_BRIDGE_AXIOMS: u32 = 0x38;
const MAX_REPLAY_WALL_MS: u128 = 500;

struct TempCasDir(PathBuf);

impl TempCasDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr60_origin_storage_{tag}_{pid}_{n}"));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp CAS dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempCasDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn resolve_holw_seed_bin() -> PathBuf {
    if let Ok(explicit) = std::env::var("HOLW_SEED_BIN") {
        if !explicit.is_empty() {
            return PathBuf::from(explicit);
        }
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../core/seed/build/holw-seed")
}

fn write_v2_cas_entry(cas_dir: &Path, rec: &[u8; 272], blob: &[u8]) -> PathBuf {
    let blob_digest = hv2_holb(blob);
    assert_eq!(
        &rec[16..144],
        blob_digest.as_bytes(),
        "ledger blob digest mismatch"
    );
    let rel = blob_digest.cas_rel_path("holb");
    let blob_path = cas_dir.join(&rel);
    std::fs::create_dir_all(blob_path.parent().expect("blob parent dir"))
        .expect("create v2 cas bucket dir");
    std::fs::write(&blob_path, blob).expect("write v2 .holb blob");
    let ledger_path = cas_dir.join("v2/ledger.bin");
    std::fs::create_dir_all(ledger_path.parent().expect("ledger parent dir"))
        .expect("create v2 cas dir");
    let mut f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&ledger_path)
        .expect("open v2 ledger.bin");
    f.write_all(rec).expect("append ledger record");
    blob_path
}

#[test]
fn pr60_origin_storage_admit_genesis_replay_and_strict_0x07_purity() {
    let dir = TempCasDir::new("genesis_replay");
    let mut core = Core::open(dir.path()).expect("open temp CAS");
    let orig = admit_origin_storage_theory(&mut core).expect("admit origin_storage");

    let thm_hashes = orig.origin_storage_theorem_hashes();
    let total_entries = core.entries().len();
    let mut max_axioms = 0u32;

    for entry in core.entries() {
        assert_eq!(
            entry.used_axioms & !FOUNDATIONAL_0X07,
            0,
            "entry {} used forbidden axioms 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        assert_eq!(
            entry.used_axioms & WASM_BRIDGE_AXIOMS,
            0,
            "entry {} used Wasm bridge axioms 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        assert!(
            entry.used_modules.is_empty(),
            "entry {} unexpectedly referenced wasm modules",
            entry.entry_id
        );
        max_axioms |= entry.used_axioms;

        let thm = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .expect("admitted theorem missing from kernel");
        assert!(
            thm.hyps.is_empty(),
            "entry {} has non-empty hypotheses ({})",
            entry.entry_id,
            thm.hyps.len()
        );
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Spot-check all 3 required Lock 3 §2.3 theorems plus operational & corollary lemmas.
    let required_theorems = [
        (
            "origin_only_cannot_satisfy_durable_on_ack",
            orig.origin_only_cannot_satisfy_durable_on_ack,
        ),
        (
            "origin_only_persisted_hint_cannot_satisfy_durable_on_ack",
            orig.origin_only_persisted_hint_cannot_satisfy_durable_on_ack,
        ),
        (
            "remote_ack_restores_durable_on_ack",
            orig.remote_ack_restores_durable_on_ack,
        ),
        (
            "browser_local_only_contract_allows_eviction",
            orig.browser_local_only_contract_allows_eviction,
        ),
        (
            "origin_put_flush_survives_tab_reload",
            orig.origin_put_flush_survives_tab_reload,
        ),
        (
            "durable_on_ack_implies_browser_local_only",
            orig.durable_on_ack_implies_browser_local_only,
        ),
        ("kv_set_same", orig.kv_set_same),
        ("kv_set_other", orig.kv_set_other),
        ("crash_reload_eq", orig.crash_reload_eq),
        ("crash_evict_eq", orig.crash_evict_eq),
        ("evict_wipes_kv", orig.evict_wipes_kv),
        ("evict_sets_evicted", orig.evict_sets_evicted),
        ("evict_preserves_remote_ack", orig.evict_preserves_remote_ack),
        ("put_flush_get_same", orig.put_flush_get_same),
        ("put_flush_evicted_false", orig.put_flush_evicted_false),
    ];

    for (name, h) in required_theorems {
        let thm = core
            .kernel()
            .get_thm(&h)
            .unwrap_or_else(|| panic!("missing required origin_storage theorem {name}"));
        assert!(thm.hyps.is_empty(), "{name} has non-empty hypotheses");
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    for h in &thm_hashes {
        let thm = core
            .kernel()
            .get_thm(h)
            .expect("cataloged origin_storage theorem missing from kernel");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Idempotent re-admission check
    let orig2 = admit_origin_storage_theory(&mut core).expect("idempotent second admit");
    assert_eq!(orig, orig2);

    // Clean-slate legacy Core genesis replay
    let replayed = Core::replay(dir.path()).expect("replay from genesis");
    assert_eq!(replayed.entries().len(), core.entries().len());
    for h in &thm_hashes {
        let thm = replayed
            .kernel()
            .get_thm(h)
            .expect("replayed origin_storage theorem missing");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    println!(
        "PR-60 origin_storage purity & genesis replay OK: total_entries={total_entries}, origin_storage_theorems={}, max_axioms=0x{:02x}",
        thm_hashes.len(),
        max_axioms
    );
}

#[test]
fn pr60_origin_storage_zero_id_collisions_and_namespace_isolation() {
    // 1. Every ID lies strictly in `0x3032_0000..=0x3032_FFFF` and is unique.
    let mut seen = HashSet::new();
    for &id in ALL_ORIGIN_STORAGE_IDS {
        assert!(
            id >= _ORIGIN_STORAGE_ID_RANGE.0 && id <= _ORIGIN_STORAGE_ID_RANGE.1,
            "ID 0x{id:08x} outside 0x3032_xxxx block"
        );
        assert!(seen.insert(id), "duplicate origin_storage ID 0x{id:08x}");
    }

    // 2. Track A: full theory stack + PR-47 + PR-49 + origin_storage.
    let mut core_a = Core::in_memory();
    let _ = admit_logic(&mut core_a).expect("admit_logic");
    let _ = admit_nat_list(&mut core_a).expect("admit_nat_list");
    let _ = admit_nat_arith(&mut core_a).expect("admit_nat_arith");
    let _ = admit_simulation(&mut core_a).expect("admit_simulation");
    let _ = admit_rewrite_theory_package(&mut core_a).expect("admit_rewrite_theory_package");
    let _ = admit_effects_theory(&mut core_a).expect("admit_effects_theory");
    let _ = admit_decider_theories(&mut core_a).expect("admit_decider_theories");
    let _ = admit_las_vegas_theory(&mut core_a).expect("admit_las_vegas_theory");
    let _ = admit_chkvm_v2(&mut core_a).expect("admit_chkvm_v2");
    let pr47 = admit_pr47_machine_theories(&mut core_a).expect("admit_pr47_machine_theories");
    let _ = admit_detwasm_laws_with_deps(
        &mut core_a,
        pr47.proof_combinators,
        pr47.bv,
        pr47.linmem,
        pr47.abstract_vm,
    )
    .expect("admit_detwasm_laws_with_deps");
    let orig_a =
        admit_origin_storage_theory_with_bv(&mut core_a, pr47.bv).expect("admit origin_storage A");

    // 3. Verify origin_storage claimed ZERO IDs in sibling Stage 6 blocks `0x3030..0x3031` and `0x3033..0x303F`.
    let mut core_iso = Core::in_memory();
    let orig_iso = admit_origin_storage_theory(&mut core_iso).expect("admit origin_storage iso");
    assert_eq!(orig_a, orig_iso);
    let arena_iso = core_iso.kernel().arena();
    for block in (0x3030u32..=0x3031u32).chain(0x3033u32..=0x303Fu32) {
        let base = block << 16;
        for off in 0u32..256u32 {
            let id = base | off;
            assert!(
                !arena_iso.has_const(id),
                "unexpected const collision in sibling Stage 6 block 0x{id:08x}"
            );
            assert!(
                !arena_iso.has_type(id),
                "unexpected type collision in sibling Stage 6 block 0x{id:08x}"
            );
        }
    }

    // 4. Track B: prov_holw + detvm_sem + origin_storage.
    let mut core_b = Core::in_memory();
    let prov = admit_prov_holw(&mut core_b).expect("admit_prov_holw");
    let _ = admit_detvm_sem(&mut core_b, &prov).expect("admit_detvm_sem");
    let orig_b = admit_origin_storage_theory(&mut core_b).expect("admit origin_storage B");
    assert_eq!(orig_a, orig_b);

    println!(
        "PR-60 origin_storage zero ID collisions verified across Track A & Track B ({} unique 0x3032 IDs).",
        seen.len()
    );
}

#[test]
fn pr60_origin_storage_live_seed_core_replay_tamper_and_perf() {
    let legacy_dir = TempCasDir::new("seed_legacy");
    let v2_cas_dir = TempCasDir::new("seed_v2_cas");
    let mut core = Core::open(legacy_dir.path()).expect("open legacy CAS");
    let orig = admit_origin_storage_theory(&mut core).expect("admit origin_storage");
    let thm_hashes = orig.origin_storage_theorem_hashes();

    let cas = CasStore::open(legacy_dir.path()).expect("open CasStore");
    let mut seed = SeedCore::spawn().expect("spawn live C99 holw-seed");
    let mut legacy_to_v2: HashMap<[u8; 32], Digest128> = HashMap::new();
    let mut records: Vec<([u8; 272], Vec<u8>, PathBuf)> = Vec::with_capacity(core.entries().len());
    let mut max_seed_axioms = 0u32;
    let mut skipped_legacy_prelude = 0usize;

    for entry in core.entries() {
        let legacy_blob = cas
            .get_holb(&entry.proof_hash)
            .expect("read legacy .holb from CAS");
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob).expect("decode legacy .holb");
        let v2_blob = match encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = legacy_to_v2.get(h) {
                return Ok(d);
            }
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        }) {
            Ok(b) => b,
            Err(V2Error::LegacyBuiltinForbidden(_)) => {
                assert!(
                    !thm_hashes.contains(&entry.thm_hash),
                    "origin_storage theorem {} used forbidden legacy builtin",
                    entry.entry_id
                );
                skipped_legacy_prelude += 1;
                assert!(
                    skipped_legacy_prelude <= 1,
                    "unexpectedly skipped more than 1 legacy prelude entry"
                );
                continue;
            }
            Err(e) => panic!(
                "transcode legacy .holb to v2 .holb failed on entry {}: {e}",
                entry.entry_id
            ),
        };

        let (v2_digest, rec) = seed
            .admit_holb(&v2_blob)
            .unwrap_or_else(|e| panic!("SeedCore rejected entry {}: {e}", entry.entry_id));
        assert!(
            seed.has_thm(&v2_digest).expect("SeedCore has_thm"),
            "SeedCore missing admitted entry {}",
            entry.entry_id
        );
        let (axioms, canon) = seed.thm_canon(&v2_digest).expect("SeedCore thm_canon");
        assert!(
            !canon.is_empty(),
            "SeedCore returned empty canonical theorem for entry {}",
            entry.entry_id
        );
        assert_eq!(
            axioms & !FOUNDATIONAL_0X07,
            0,
            "SeedCore entry {} used forbidden axioms 0x{:x}",
            entry.entry_id,
            axioms
        );
        assert_eq!(
            axioms & WASM_BRIDGE_AXIOMS,
            0,
            "SeedCore entry {} used Wasm axioms 0x{:x}",
            entry.entry_id,
            axioms
        );
        max_seed_axioms |= axioms;
        let blob_path = write_v2_cas_entry(v2_cas_dir.path(), &rec, &v2_blob);
        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));
        records.push((rec, v2_blob, blob_path));
    }

    // Confirm EVERY origin_storage theorem is admitted in SeedCore under <= 0x07.
    for h in &thm_hashes {
        let d = legacy_to_v2
            .get(h)
            .expect("origin_storage theorem missing from SeedCore digest map");
        assert!(
            seed.has_thm(&d.0)
                .expect("SeedCore has_thm for origin_storage")
        );
        let (ax, _) = seed
            .thm_canon(&d.0)
            .expect("SeedCore thm_canon for origin_storage");
        assert_eq!(ax & !FOUNDATIONAL_0X07, 0);
    }

    let (tip1, n1) = seed.tip().expect("SeedCore tip");
    assert_eq!(n1 as usize + skipped_legacy_prelude, core.entries().len());
    assert_ne!(tip1, [0u8; 128]);
    seed.close().expect("close SeedCore 1");

    // 1. Live IPC SeedCore genesis replay + wall-time measurement.
    let ipc_replay_start = Instant::now();
    let mut seed2 = SeedCore::spawn().expect("spawn second holw-seed for replay");
    for (rec, v2_blob, _) in &records {
        seed2
            .replay_record(rec, v2_blob)
            .expect("SeedCore replay_record");
    }
    let (tip2, n2) = seed2.tip().expect("SeedCore 2 tip");
    let ipc_replay_elapsed = ipc_replay_start.elapsed();
    assert_eq!((tip2, n2), (tip1, n1));
    seed2.close().expect("close SeedCore 2");
    assert!(
        ipc_replay_elapsed.as_millis() <= MAX_REPLAY_WALL_MS,
        "SeedCore IPC replay took {} ms > {} ms budget",
        ipc_replay_elapsed.as_millis(),
        MAX_REPLAY_WALL_MS
    );

    // 2. Live CLI `holw-seed replay --cas <v2_cas>` from genesis + wall-time measurement.
    let seed_bin = resolve_holw_seed_bin();
    assert!(
        seed_bin.is_file(),
        "holw-seed binary missing at {}",
        seed_bin.display()
    );
    let cli_replay_start = Instant::now();
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas", v2_cas_dir.path().to_str().unwrap()])
        .output()
        .expect("run holw-seed replay");
    let cli_replay_elapsed = cli_replay_start.elapsed();
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let expected_stdout = format!("tip {} entries {n1}\n", bytes_to_hex(&tip1));
    assert_eq!(
        String::from_utf8_lossy(&replay_out.stdout),
        expected_stdout,
        "holw-seed replay tip mismatch"
    );
    assert!(
        cli_replay_elapsed.as_millis() <= MAX_REPLAY_WALL_MS,
        "holw-seed CLI replay took {} ms > {} ms budget",
        cli_replay_elapsed.as_millis(),
        MAX_REPLAY_WALL_MS
    );

    // 3. Verify `holw-seed has-thm` for all 3 required Lock 3 §2.3 theorems.
    for (name, h) in [
        (
            "origin_only_cannot_satisfy_durable_on_ack",
            orig.origin_only_cannot_satisfy_durable_on_ack,
        ),
        (
            "remote_ack_restores_durable_on_ack",
            orig.remote_ack_restores_durable_on_ack,
        ),
        (
            "browser_local_only_contract_allows_eviction",
            orig.browser_local_only_contract_allows_eviction,
        ),
    ] {
        let d = legacy_to_v2.get(&h).expect("required theorem digest");
        let hex = bytes_to_hex(&d.0);
        let st = Command::new(&seed_bin)
            .args([
                "has-thm",
                "--cas",
                v2_cas_dir.path().to_str().unwrap(),
                &hex,
            ])
            .status()
            .expect("run holw-seed has-thm");
        assert!(st.success(), "holw-seed has-thm failed for {name}");
    }

    // 4. 1-byte tamper rejection (both IPC `SeedCore::replay_record` and CLI `holw-seed replay`).
    let (last_rec, last_blob, last_path) = records.last().expect("non-empty records");
    let mut tampered_blob = last_blob.clone();
    let last_idx = tampered_blob.len() - 1;
    tampered_blob[last_idx] ^= 0x01;

    // 4a. IPC tamper rejection
    let mut seed_tamper = SeedCore::spawn().expect("spawn holw-seed for tamper test");
    for (rec, v2_blob, _) in &records[..records.len() - 1] {
        seed_tamper
            .replay_record(rec, v2_blob)
            .expect("replay valid prefix");
    }
    let tamper_ipc_res = seed_tamper.replay_record(last_rec, &tampered_blob);
    assert!(
        tamper_ipc_res.is_err(),
        "SeedCore MUST reject 1-byte tampered .holb blob!"
    );
    seed_tamper.close().expect("close tamper SeedCore");

    // 4b. On-disk CLI `holw-seed replay` tamper rejection
    std::fs::write(last_path, &tampered_blob).expect("overwrite blob with 1-byte tamper");
    let tampered_cli = Command::new(&seed_bin)
        .args(["replay", "--cas", v2_cas_dir.path().to_str().unwrap()])
        .output()
        .expect("run tampered holw-seed replay");
    assert!(
        !tampered_cli.status.success(),
        "holw-seed replay MUST reject 1-byte tampered CAS blob!"
    );

    println!(
        "PR-60 origin_storage live SeedCore verification OK: admitted_entries={n1}, origin_storage_theorems={}, max_seed_axioms=0x{:02x}, ipc_replay_ms={}, cli_replay_ms={}",
        thm_hashes.len(),
        max_seed_axioms,
        ipc_replay_elapsed.as_millis(),
        cli_replay_elapsed.as_millis()
    );
}
