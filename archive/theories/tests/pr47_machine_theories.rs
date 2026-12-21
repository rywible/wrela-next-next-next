//! Integration, genesis-replay, zero-collision, axiom-purity (`<= 0x07`), and
//! release-performance tests for Stage 4 PR-47 Step 1a (`proof_combinators`,
//! `bv`, `linmem`, `abstract_vm`, `detpar`).

use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use archive_theories::{
    admit_logic, admit_nat_list, admit_pr47_machine_theories, admit_simulation,
    deciders::admit_decider_theories,
    detvm_sem::admit_detvm_sem,
    effects::admit_effects_theory,
    godel_switch::admit_nat_arith,
    las_vegas::admit_las_vegas_theory,
    prov_holw::admit_prov_holw,
    rewrites::admit_rewrite_theory_package,
};
use holw_core::core::Core;

const FOUNDATIONAL_0X07: u32 = 0x07;
const WASM_BRIDGE_AXIOMS: u32 = 0x38;

struct TempCasDir(PathBuf);

impl TempCasDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr47_step1a_{tag}_{pid}_{n}"));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp CAS dir");
        Self(path)
    }

    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempCasDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn pr47_step1a_admit_genesis_replay_and_strict_0x07_purity() {
    let dir = TempCasDir::new("genesis_replay");
    let mut core = Core::open(dir.path()).expect("open temp CAS");
    let thms = admit_pr47_machine_theories(&mut core).expect("admit PR-47 machine theories");

    let step1a_hashes = thms.pr47_step1a_theorem_hashes();
    let total_entries = core.entries().len();
    let mut max_axioms = 0u32;
    let mut unique_ledger_thms = HashSet::new();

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
        max_axioms |= entry.used_axioms;
        unique_ledger_thms.insert(entry.thm_hash);

        let thm = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .expect("admitted theorem present in kernel");
        assert!(
            thm.hyps.is_empty(),
            "entry {} has non-empty hypotheses ({})",
            entry.entry_id,
            thm.hyps.len()
        );
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Confirm every cataloged PR-47 Step 1a theorem is admitted, closed, and <= 0x07
    for h in &step1a_hashes {
        let thm = core
            .kernel()
            .get_thm(h)
            .expect("cataloged PR-47 theorem missing from kernel");
        assert!(thm.hyps.is_empty(), "cataloged PR-47 theorem has hyps");
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Idempotency check: second admission produces identical hashes with zero errors
    let thms2 = admit_pr47_machine_theories(&mut core).expect("idempotent second admit");
    assert_eq!(thms, thms2);

    // Replay from genesis in a brand-new Core
    let replayed = Core::replay(dir.path()).expect("replay from genesis");
    assert_eq!(replayed.entries().len(), core.entries().len());
    for h in &step1a_hashes {
        let thm = replayed
            .kernel()
            .get_thm(h)
            .expect("replayed theorem missing from fresh genesis Core");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }
    for entry in replayed.entries() {
        assert_eq!(entry.used_axioms & !FOUNDATIONAL_0X07, 0);
    }

    println!(
        "PR-47 Step 1a purity & replay OK: {} total ledger entries ({} distinct theorems, {} Step 1a cataloged theorems), max(used_axioms)=0x{:02x}",
        total_entries,
        unique_ledger_thms.len(),
        step1a_hashes.len(),
        max_axioms
    );
}

#[test]
fn pr47_step1a_zero_id_collisions_with_all_existing_theories() {
    // Track A: core mathematical + rewrite + effects + deciders + las_vegas + simulation + PR-47 Step 1a
    let mut core_a = Core::in_memory();
    let _ = admit_logic(&mut core_a).expect("admit_logic");
    let _ = admit_nat_list(&mut core_a).expect("admit_nat_list");
    let _ = admit_nat_arith(&mut core_a).expect("admit_nat_arith");
    let _ = admit_simulation(&mut core_a).expect("admit_simulation");
    let _ = admit_rewrite_theory_package(&mut core_a).expect("admit_rewrite_theory_package");
    let _ = admit_effects_theory(&mut core_a).expect("admit_effects_theory");
    let _ = admit_decider_theories(&mut core_a).expect("admit_decider_theories");
    let _ = admit_las_vegas_theory(&mut core_a).expect("admit_las_vegas_theory");
    let thms_a = admit_pr47_machine_theories(&mut core_a).expect("PR-47 alongside Track A");

    for h in thms_a.pr47_step1a_theorem_hashes() {
        let thm = core_a
            .kernel()
            .get_thm(&h)
            .expect("PR-47 theorem missing in Track A");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Track B: prov_holw + detvm_sem + PR-47 Step 1a (separate Core due to pre-existing
    // 0x300C_0001..000A overlap between effects.rs and detvm_sem.rs documented in m2_locked_abi_spec.md)
    let mut core_b = Core::in_memory();
    let prov = admit_prov_holw(&mut core_b).expect("admit_prov_holw");
    let _ = admit_detvm_sem(&mut core_b, &prov).expect("admit_detvm_sem");
    let thms_b = admit_pr47_machine_theories(&mut core_b).expect("PR-47 alongside Track B");
    assert_eq!(thms_a, thms_b);

    for h in thms_b.pr47_step1a_theorem_hashes() {
        let thm = core_b
            .kernel()
            .get_thm(&h)
            .expect("PR-47 theorem missing in Track B");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    println!(
        "Zero ID collisions verified across Track A (logic, nat_list, nat_arith, simulation, rewrites, effects, deciders, las_vegas) and Track B (prov_holw, detvm_sem)."
    );
}

#[test]
fn pr47_step1a_release_admission_and_replay_perf() {
    const RUNS: usize = 7;

    // Persist once to disk CAS so `Core::replay` replays all 734 `.holb` proofs
    // cleanly from genesis without per-entry ext4 `fsync` dominating the CPU benchmark.
    let dir = TempCasDir::new("perf_cas");
    let t_persist = Instant::now();
    let mut disk_core = Core::open(dir.path()).expect("open temp CAS");
    let disk_thms = admit_pr47_machine_theories(&mut disk_core).expect("admit PR-47 to CAS");
    let disk_persist_ms = t_persist.elapsed().as_secs_f64() * 1000.0;
    let expected_entries = disk_core.entries().len();
    let expected_hashes = disk_thms.pr47_step1a_theorem_hashes();

    let mut admit_times = Vec::with_capacity(RUNS);
    let mut replay_times = Vec::with_capacity(RUNS);
    let mut total_times = Vec::with_capacity(RUNS);

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let mut mem_core = Core::in_memory();
        let thms = admit_pr47_machine_theories(&mut mem_core).expect("admit PR-47 in-memory");
        let t1 = Instant::now();
        let replayed = Core::replay(dir.path()).expect("replay from genesis");
        let t2 = Instant::now();

        assert_eq!(thms, disk_thms);
        assert_eq!(mem_core.entries().len(), expected_entries);
        assert_eq!(replayed.entries().len(), expected_entries);
        for h in &expected_hashes {
            assert!(replayed.kernel().get_thm(h).is_some());
        }
        admit_times.push(t1.duration_since(t0));
        replay_times.push(t2.duration_since(t1));
        total_times.push(t2.duration_since(t0));
    }

    let stats = |mut v: Vec<Duration>| -> (f64, f64, f64) {
        v.sort();
        let min_ms = v[0].as_secs_f64() * 1000.0;
        let med_ms = v[v.len() / 2].as_secs_f64() * 1000.0;
        let max_ms = v[v.len() - 1].as_secs_f64() * 1000.0;
        (min_ms, med_ms, max_ms)
    };

    let (a_min, a_med, a_max) = stats(admit_times);
    let (r_min, r_med, r_max) = stats(replay_times);
    let (t_min, t_med, t_max) = stats(total_times);

    println!(
        "PR-47 Step 1a perf ({RUNS} runs, {expected_entries} ledger entries / {} Step 1a theorems): admit_in_memory median={a_med:.2}ms (range {a_min:.2}..{a_max:.2}ms), genesis_replay median={r_med:.2}ms (range {r_min:.2}..{r_max:.2}ms), admit+replay median={t_med:.2}ms (range {t_min:.2}..{t_max:.2}ms) [one-time fsynced disk persist={disk_persist_ms:.2}ms]",
        expected_hashes.len()
    );

    if !cfg!(debug_assertions) {
        assert!(
            t_med < 1000.0,
            "release admit+replay median {t_med:.2}ms exceeded 1000ms budget"
        );
    }
}
