//! Admits the complete PR-20 `Seats` machine refinement & migration theory into
//! a fresh CAS directory, audits the premise boundary and 28-theorem Lean
//! inventory, counts total `ProofOp`s and ledger entries, and benchmarks
//! clean-slate `Core::replay` wall time across multiple runs.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use archive_theories::{
    admit_seats_theory, machine_refinement_inventory, SeatsPremiseBoundary,
    LEAN_DEFINITION_INVENTORY,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::sha256::to_hex;

fn main() {
    let mut cas_dir: Option<PathBuf> = None;
    let mut runs: usize = 7;
    let mut keep = false;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--cas" => {
                let p = args.next().expect("--cas requires a path");
                cas_dir = Some(PathBuf::from(p));
            }
            "--runs" => {
                let n = args.next().expect("--runs requires a count");
                runs = n.parse().expect("invalid --runs integer");
            }
            "--keep" => keep = true,
            other => panic!("unknown argument: {other}"),
        }
    }

    let cas_dir = cas_dir.unwrap_or_else(|| {
        env::temp_dir().join(format!("wrela-pr20-bench-{}", std::process::id()))
    });
    let _ = fs::remove_dir_all(&cas_dir);

    let t_admit = Instant::now();
    let mut core = Core::open(&cas_dir).expect("open fresh CAS");
    let h = admit_seats_theory(&mut core).expect("admit Seats theory");
    let admit_ms = t_admit.elapsed().as_secs_f64() * 1000.0;

    let inv = machine_refinement_inventory(&h);
    let boundary = SeatsPremiseBoundary::audit(&core, &h).expect("audit premise boundary");

    let cas = CasStore::open(&cas_dir).expect("open CasStore");
    let mut total_proof_ops: usize = 0;
    let mut total_holb_bytes: usize = 0;
    let mut per_entry_ops: Vec<(u64, usize, usize)> = Vec::with_capacity(core.entries().len());
    for entry in core.entries() {
        let proof_bytes = cas.get_holb(&entry.proof_hash).expect("proof bytes present");
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &proof_bytes).expect("decode holb");
        total_proof_ops += ops.len();
        total_holb_bytes += proof_bytes.len();
        per_entry_ops.push((entry.entry_id, ops.len(), proof_bytes.len()));
    }
    per_entry_ops.sort_by_key(|a| std::cmp::Reverse(a.1));

    println!("cas_dir={}", cas_dir.display());
    println!("admit_wall_ms={admit_ms:.2}");
    println!("ledger_entries={}", core.entries().len());
    println!("total_proof_ops={total_proof_ops}");
    println!("total_holb_bytes={total_holb_bytes}");
    println!("lean_theorems_mapped={}", inv.len());
    println!("lean_definitions_mapped={}", LEAN_DEFINITION_INVENTORY.len());
    println!(
        "premise_boundary_math={} premise_boundary_wasm={} union_axioms=0x{:x}",
        boundary.mathematical_theorems.len(),
        boundary.wasm_byte_theorems.len(),
        boundary.union_used_axioms
    );
    println!("top5_entries_by_proof_ops:");
    for &(eid, ops, bytes) in per_entry_ops.iter().take(5) {
        let entry = &core.entries()[eid as usize];
        println!(
            "  entry_id={eid} ops={ops} holb_bytes={bytes} thm_hash={} used_axioms=0x{:x}",
            &to_hex(&entry.thm_hash)[..16],
            entry.used_axioms
        );
    }

    let mut samples_ms = Vec::with_capacity(runs);
    for i in 0..runs {
        let t0 = Instant::now();
        let replayed = Core::replay(&cas_dir).expect("Core::replay from genesis");
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(replayed.entries().len(), core.entries().len());
        samples_ms.push(dt_ms);
        println!("replay_run_{}={dt_ms:.2}ms", i + 1);
    }
    let mut sorted = samples_ms.clone();
    sorted.sort_by(|a, b| a.total_cmp(b));
    let median = sorted[sorted.len() / 2];
    let min = sorted[0];
    let max = *sorted.last().unwrap();
    println!("replay_median_ms={median:.2}");
    println!("replay_range_ms={min:.2}..{max:.2}");
    assert!(
        median <= 2000.0,
        "FAIL: release Core::replay median {median:.2}ms exceeds 2000.0ms gate"
    );

    println!("inventory_hashes:");
    for item in &inv {
        println!(
            "  {:2} | {} | {}::{} | {:?} | {}",
            item.index,
            item.lean_name,
            item.holw_module,
            item.holw_name,
            item.premise_layer,
            to_hex(&item.thm_hash)
        );
    }

    if !keep {
        let _ = fs::remove_dir_all(&cas_dir);
    }
}
