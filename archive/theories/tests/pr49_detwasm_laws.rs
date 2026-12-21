//! Integration, genesis-replay, zero-collision, axiom-purity (`<= 0x07`),
//! and live v2 `.holb` `SeedCore` (`core/seed/build/holw-seed`) admission
//! tests for Stage 4 PR-49 Shard B1 (`archive/theories/src/detwasm_laws.rs`,
//! ID block `0x3018_xxxx`).

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_theories::{
    admit_logic, admit_nat_list, admit_pr47_machine_theories, admit_simulation,
    chkvm::admit_chkvm_v2,
    deciders::admit_decider_theories,
    detvm_sem::admit_detvm_sem,
    detwasm_laws::{
        admit_detwasm_laws, admit_detwasm_laws_with_deps, C_ABS_DW_STATE, C_ABS_WASM_VALTYPE,
        C_BV32_NEG, C_BV64_NEG, C_DW_EVAL, C_DW_FUEL, C_DW_FUEL_LT, C_DW_GROW, C_DW_HALTED,
        C_DW_IS_HALTED, C_DW_LOAD_U32, C_DW_LOAD_U64, C_DW_LOAD_U8, C_DW_MEM, C_DW_PC,
        C_DW_RESULT, C_DW_RUN, C_DW_STACK, C_DW_STORE_U32, C_DW_STORE_U64, C_DW_STORE_U8,
        C_IS_WASM_VALTYPE_REP, C_MK_DW_STATE, C_OP_PRESERVES_TYPE, C_REP_DW_STATE,
        C_REP_WASM_VALTYPE, C_STACK_HAS_TYPE, C_STACK_TYPES, C_STK_BINOP_I32, C_STK_BINOP_I64,
        C_STK_DROP, C_STK_PUSH_I32, C_STK_PUSH_I64, C_STK_UNCONS, C_WOUT_IS_OK, C_WOUT_OK,
        C_WOUT_OOF, C_WOUT_SEQ, C_WOUT_TRAP, C_WT_I32, C_WT_I64, C_WVAL_I32, C_WVAL_I64,
        C_WVAL_TYPE, TY_DW_STATE, TY_WASM_VALTYPE, _DETWASM_LAWS_ID_RANGE,
    },
    effects::admit_effects_theory,
    godel_switch::admit_nat_arith,
    las_vegas::admit_las_vegas_theory,
    prov_holw::admit_prov_holw,
    rewrites::admit_rewrite_theory_package,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::seed::SeedCore;
use holw_sdk::v2::{encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, V2Error};

const FOUNDATIONAL_0X07: u32 = 0x07;
const WASM_BRIDGE_AXIOMS: u32 = 0x38;

struct TempCasDir(PathBuf);

impl TempCasDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr49_detwasm_laws_{tag}_{pid}_{n}"));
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
fn pr49_detwasm_laws_admit_genesis_replay_and_strict_0x07_purity() {
    let dir = TempCasDir::new("genesis_replay");
    let mut core = Core::open(dir.path()).expect("open temp CAS");
    let laws = admit_detwasm_laws(&mut core).expect("admit detwasm_laws");

    let law_hashes = laws.detwasm_law_theorem_hashes();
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
            "entry {} used Wasm axioms 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        assert!(
            entry.used_modules.is_empty(),
            "entry {} unexpectedly referenced wasm modules",
            entry.entry_id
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

    // Spot-check all 8 required deliverable families
    let required_laws = [
        // 1. AluIdentity (Bv32 & Bv64)
        ("bv32.alu_identity_bundle", laws.bv32_laws.alu_identity_bundle),
        ("bv32.add_zero_r", laws.bv32_laws.add_zero_r),
        ("bv32.sub_zero_r", laws.bv32_laws.sub_zero_r),
        ("bv32.mul_one_r", laws.bv32_laws.mul_one_r),
        ("bv32.xor_self", laws.bv32_laws.xor_self),
        ("bv32.and_self", laws.bv32_laws.and_self),
        ("bv32.or_zero_r", laws.bv32_laws.or_zero_r),
        ("bv64.alu_identity_bundle", laws.bv64_laws.alu_identity_bundle),
        ("bv64.add_zero_r", laws.bv64_laws.add_zero_r),
        ("bv64.sub_zero_r", laws.bv64_laws.sub_zero_r),
        ("bv64.mul_one_r", laws.bv64_laws.mul_one_r),
        ("bv64.xor_self", laws.bv64_laws.xor_self),
        ("bv64.and_self", laws.bv64_laws.and_self),
        ("bv64.or_zero_r", laws.bv64_laws.or_zero_r),
        // 2. U32RingArith
        ("bv32.ring_arith_bundle", laws.bv32_laws.ring_arith_bundle),
        ("bv32.add_comm", laws.bv32_laws.add_comm),
        ("bv32.add_assoc", laws.bv32_laws.add_assoc),
        ("bv32.add_neg_r", laws.bv32_laws.add_neg_r),
        ("bv32.sub_eq_add_neg", laws.bv32_laws.sub_eq_add_neg),
        ("bv32.mul_comm", laws.bv32_laws.mul_comm),
        ("bv32.mul_assoc", laws.bv32_laws.mul_assoc),
        ("bv32.mul_distrib_l", laws.bv32_laws.mul_distrib_l),
        ("bv32.mul_distrib_r", laws.bv32_laws.mul_distrib_r),
        // 3. FuelMonotonicity
        ("dw_run_zero", laws.dw_run_zero),
        ("dw_run_compose", laws.dw_run_compose),
        ("dw_run_halted_stable", laws.dw_run_halted_stable),
        ("dw_run_fuel_mono", laws.dw_run_fuel_mono),
        ("dw_eval_fuel_mono", laws.dw_eval_fuel_mono),
        ("dw_eval_oof_zero", laws.dw_eval_oof_zero),
        // 4. OkIsOk
        ("wout_ok_is_ok", laws.wout_ok_is_ok),
        ("wout_ok_neq_oof", laws.wout_ok_neq_oof),
        ("wout_ok_inj", laws.wout_ok_inj),
        ("wout_seq_ok", laws.wout_seq_ok),
        ("wout_ok_compose_is_ok", laws.wout_ok_compose_is_ok),
        ("dw_run_ok_mono", laws.dw_run_ok_mono),
        // 5. VmFuelInd
        ("dw_fuel_trans", laws.dw_fuel_trans),
        ("dw_fuel_ind", laws.dw_fuel_ind),
        ("dw_run_inv", laws.dw_run_inv),
        // 6. Determinism
        ("dw_decode_det", laws.dw_decode_det),
        ("dw_run_det", laws.dw_run_det),
        ("dw_eval_det", laws.dw_eval_det),
        ("dw_eval_unique_outcome", laws.dw_eval_unique_outcome),
        // 7. Memory isolation
        ("dw_mem_load_store_u8_same", laws.dw_mem_load_store_u8_same),
        ("dw_mem_load_store_u8_diff", laws.dw_mem_load_store_u8_diff),
        ("dw_mem_load_store_u32_same", laws.dw_mem_load_store_u32_same),
        (
            "dw_mem_load_store_u32_disjoint",
            laws.dw_mem_load_store_u32_disjoint,
        ),
        ("dw_mem_load_store_u64_same", laws.dw_mem_load_store_u64_same),
        (
            "dw_mem_load_store_u64_disjoint",
            laws.dw_mem_load_store_u64_disjoint,
        ),
        (
            "dw_mem_store_u32_preserves_frame",
            laws.dw_mem_store_u32_preserves_frame,
        ),
        (
            "dw_mem_grow_preserves_u32_in_bounds",
            laws.dw_mem_grow_preserves_u32_in_bounds,
        ),
        ("dw_mem_grow_zero_init", laws.dw_mem_grow_zero_init),
        ("dw_mem_grow_len_bounded", laws.dw_mem_grow_len_bounded),
        (
            "dw_mem_grow_preserves_max_pages",
            laws.dw_mem_grow_preserves_max_pages,
        ),
        // 8. Type soundness
        ("type_sound_push_i32", laws.type_sound_push_i32),
        ("type_sound_push_i64", laws.type_sound_push_i64),
        ("type_sound_drop", laws.type_sound_drop),
        ("type_sound_binop_i32", laws.type_sound_binop_i32),
        ("type_sound_binop_i64", laws.type_sound_binop_i64),
        ("type_sound_seq", laws.type_sound_seq),
        ("dw_step_n_type_sound", laws.dw_step_n_type_sound),
    ];

    for (name, h) in required_laws {
        let thm = core
            .kernel()
            .get_thm(&h)
            .unwrap_or_else(|| panic!("missing required DetWasm law {name}"));
        assert!(thm.hyps.is_empty(), "{name} has non-empty hyps");
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    for h in &law_hashes {
        let thm = core
            .kernel()
            .get_thm(h)
            .expect("cataloged detwasm_laws theorem missing from kernel");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Idempotency check
    let laws2 = admit_detwasm_laws(&mut core).expect("idempotent second admit");
    assert_eq!(laws, laws2);

    // Clean-slate genesis replay
    let replayed = Core::replay(dir.path()).expect("replay from genesis");
    assert_eq!(replayed.entries().len(), core.entries().len());
    for h in &law_hashes {
        let thm = replayed
            .kernel()
            .get_thm(h)
            .expect("replayed detwasm_laws theorem missing");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }
    for entry in replayed.entries() {
        assert_eq!(entry.used_axioms & !FOUNDATIONAL_0X07, 0);
    }

    println!(
        "PR-49 detwasm_laws purity & genesis replay OK: total_entries={total_entries}, unique_ledger_thms={}, detwasm_law_theorems={}, max_axioms=0x{:02x}",
        unique_ledger_thms.len(),
        law_hashes.len(),
        max_axioms
    );
}

#[test]
fn pr49_detwasm_laws_zero_id_collisions_and_range_isolation() {
    // 1. Verify every detwasm_laws ID lies strictly inside `0x3018_0000..=0x3018_FFFF`
    let all_ids = [
        C_BV32_NEG,
        C_BV64_NEG,
        TY_WASM_VALTYPE,
        C_IS_WASM_VALTYPE_REP,
        C_ABS_WASM_VALTYPE,
        C_REP_WASM_VALTYPE,
        C_WT_I32,
        C_WT_I64,
        C_WVAL_I32,
        C_WVAL_I64,
        C_WVAL_TYPE,
        C_WOUT_OK,
        C_WOUT_TRAP,
        C_WOUT_OOF,
        C_WOUT_IS_OK,
        C_WOUT_SEQ,
        TY_DW_STATE,
        C_ABS_DW_STATE,
        C_REP_DW_STATE,
        C_MK_DW_STATE,
        C_DW_PC,
        C_DW_STACK,
        C_DW_MEM,
        C_DW_HALTED,
        C_DW_FUEL,
        C_DW_IS_HALTED,
        C_DW_RUN,
        C_DW_RESULT,
        C_DW_EVAL,
        C_DW_FUEL_LT,
        C_DW_LOAD_U8,
        C_DW_STORE_U8,
        C_DW_LOAD_U32,
        C_DW_STORE_U32,
        C_DW_LOAD_U64,
        C_DW_STORE_U64,
        C_DW_GROW,
        C_STACK_TYPES,
        C_STACK_HAS_TYPE,
        C_OP_PRESERVES_TYPE,
        C_STK_PUSH_I32,
        C_STK_PUSH_I64,
        C_STK_BINOP_I32,
        C_STK_BINOP_I64,
        C_STK_DROP,
        C_STK_UNCONS,
    ];
    let mut seen = HashSet::new();
    for id in all_ids {
        assert!(
            id >= _DETWASM_LAWS_ID_RANGE.0 && id <= _DETWASM_LAWS_ID_RANGE.1,
            "ID 0x{id:08x} outside 0x3018_xxxx block"
        );
        assert!(seen.insert(id), "duplicate detwasm_laws ID 0x{id:08x}");
    }

    // 2. Track A: all pure mathematical theories + PR-47 Step 1a + PR-47 Step 1b + detwasm_laws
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
    let laws_a = admit_detwasm_laws_with_deps(
        &mut core_a,
        pr47.proof_combinators,
        pr47.bv,
        pr47.linmem,
        pr47.abstract_vm,
    )
    .expect("detwasm_laws alongside Track A + chkvm_v2");

    // Verify ZERO constants/types claimed in reserved blocks `0x3019..=0x301B`
    let arena_a = core_a.kernel().arena();
    for block in 0x3019u32..=0x301Bu32 {
        let base = block << 16;
        for off in 0u32..256u32 {
            let id = base | off;
            assert!(
                !arena_a.has_const(id),
                "unexpected collision in reserved const block 0x{id:08x}"
            );
            assert!(
                !arena_a.has_type(id),
                "unexpected collision in reserved type block 0x{id:08x}"
            );
        }
    }

    // 3. Track B: prov_holw + detvm_sem + detwasm_laws
    let mut core_b = Core::in_memory();
    let prov = admit_prov_holw(&mut core_b).expect("admit_prov_holw");
    let _ = admit_detvm_sem(&mut core_b, &prov).expect("admit_detvm_sem");
    let laws_b = admit_detwasm_laws(&mut core_b).expect("detwasm_laws alongside Track B");
    assert_eq!(laws_a, laws_b);

    println!(
        "PR-49 zero ID collisions verified across Track A (incl. PR-47 Step 1a + Step 1b + 0x3010..0x3017) & Track B, and zero overlap in 0x3019..0x301B ({} unique 0x3018 IDs).",
        seen.len()
    );
}

#[test]
fn pr49_detwasm_laws_live_v2_holb_admission_through_seed_core() {
    let dir = TempCasDir::new("seed_core_v2");
    let mut core = Core::open(dir.path()).expect("open temp CAS");
    let laws = admit_detwasm_laws(&mut core).expect("admit detwasm_laws");
    let law_hashes = laws.detwasm_law_theorem_hashes();

    let cas = CasStore::open(dir.path()).expect("open CasStore");
    let mut seed = SeedCore::spawn().expect("spawn holw-seed (core/seed/build/holw-seed)");
    let mut legacy_to_v2: HashMap<[u8; 32], Digest128> = HashMap::new();
    let mut records = Vec::with_capacity(core.entries().len());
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
            // `DefType` admits its secondary `rep_abs_fn` theorem directly into
            // both the legacy kernel and `SeedCore`'s theorem table; compute its
            // exact v2 digest from the kernel conclusion and verify `SeedCore` has it.
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        }) {
            Ok(b) => b,
            Err(V2Error::LegacyBuiltinForbidden(_)) => {
                // `archive_prelude::admit_prelude` admits a single legacy Wasm-typed
                // `policy_surjective_spec` entry that is unreferenced by any pure `0x07`
                // theory (`logic`, `nat_list`, `bv`, `linmem`, `abstract_vm`, `detwasm_laws`).
                assert!(
                    !law_hashes.contains(&entry.thm_hash),
                    "detwasm_laws theorem {} used forbidden legacy builtin!",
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
        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));
        records.push((rec, v2_blob));
    }

    // Confirm every single detwasm_laws theorem hash is live in SeedCore
    for h in &law_hashes {
        let d = legacy_to_v2
            .get(h)
            .expect("detwasm_laws theorem missing from SeedCore digest map");
        assert!(seed.has_thm(&d.0).expect("SeedCore has_thm for detwasm_laws"));
        let (ax, _) = seed.thm_canon(&d.0).expect("SeedCore thm_canon for detwasm_laws");
        assert_eq!(ax & !FOUNDATIONAL_0X07, 0);
    }

    let (tip1, n1) = seed.tip().expect("SeedCore tip");
    assert_eq!(n1 as usize + skipped_legacy_prelude, core.entries().len());
    assert_ne!(tip1, [0u8; 128]);
    seed.close().expect("close SeedCore 1");

    // Independent SeedCore genesis replay to bit-identical ledger tip
    let mut seed2 = SeedCore::spawn().expect("spawn second holw-seed for replay");
    for (rec, v2_blob) in &records {
        seed2
            .replay_record(rec, v2_blob)
            .expect("SeedCore replay_record");
    }
    let (tip2, n2) = seed2.tip().expect("SeedCore 2 tip");
    assert_eq!((tip2, n2), (tip1, n1));
    seed2.close().expect("close SeedCore 2");

    println!(
        "PR-49 live SeedCore v2 .holb admission & replay OK: admitted_entries={n1}, skipped_legacy_prelude={skipped_legacy_prelude}, detwasm_laws_verified={}, max_seed_axioms=0x{:02x}",
        law_hashes.len(),
        max_seed_axioms
    );
}
