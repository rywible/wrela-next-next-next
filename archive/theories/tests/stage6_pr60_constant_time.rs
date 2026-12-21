//! Integration, strict `0x07` purity, zero-collision namespace isolation,
//! live C99 `core/seed/` (`SeedCore` + `holw-seed replay`) verification,
//! 1-byte tamper rejection, and replay performance tests for Stage 6 PR-60
//! Shard 1b (`archive/theories/src/constant_time.rs`, ID blocks `0x3033_xxxx`
//! + `0x3034_0080..=0x3034_00FF`).

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_theories::{
    admit_logic, admit_nat_list, admit_pr47_machine_theories, admit_simulation,
    chkvm::admit_chkvm_v2,
    constant_time::{
        admit_constant_time_theory, admit_constant_time_theory_with_bv, C_ABS_BV16,
        C_ABS_CT_ENV, C_ABS_CT_INSTR, C_ABS_CT_STATE, C_ABS_ISA_ROW, C_ABS_LABEL,
        C_ABS_LEAK_EVENT, C_ALU_SEM, C_BV16_MOD, C_BV16_OF_NAT, C_BV16_ZERO,
        C_CONSTANT_TIME_SECRETS, C_CT_CALL_PROG, C_CT_CHECK_INSTR, C_CT_ENV_LE, C_CT_EXEC,
        C_CT_EXEC_STATE, C_CT_REPEAT, C_CT_STEP_LEAK, C_CT_STEP_LEAK_NONMEM,
        C_CT_STEP_PC_NONMEM, C_CT_STEP_STATE, C_CT_TAINT_CHECK, C_CT_TAINT_FINAL,
        C_CT_TAINT_STEP, C_CT_WITH_POST, C_ENV_FLAGS, C_ENV_HEAP, C_ENV_HEAP_LAUNDER,
        C_ENV_NEG_BRANCH, C_ENV_NEG_DIV, C_ENV_NEG_SBOX, C_ENV_POS_ARX_QR, C_ENV_POS_CMOV,
        C_ENV_REGS, C_ENV_STACK, C_FLAGS_SEM, C_FN_UPDATE, C_IN_DST, C_IN_IMM,
        C_IN_IS_SELF_ZERO, C_IN_IS_STACK, C_IN_IS_STORE, C_IN_OP, C_IN_SRC1, C_IN_SRC2,
        C_ISA_ENC_FORM_OR_MASK, C_ISA_ENC_PREFIX, C_ISA_IS_CONSTANT_TIME, C_ISA_OP_CLASS,
        C_ISA_OP_ID, C_ISA_ROLE_FLAGS, C_ISA_ROW, C_ISA_ROW_WF, C_ISA_SEM_FN, C_IS_BV16_REP,
        C_IS_LABEL_REP, C_LABEL_JOIN, C_LABEL_LE, C_LBL_PUBLIC, C_LBL_SECRET, C_LEAK_ARG1,
        C_LEAK_ARG2, C_LEAK_BRANCH, C_LEAK_IS_WRITE, C_LEAK_MEM, C_LEAK_OP_ID, C_LEAK_PC,
        C_LEAK_SYSCALL, C_LEAK_TAG, C_LEAK_TRACE, C_LEAK_TRAP, C_LEAK_VARLAT, C_LEAK_WIDTH,
        C_LOW_EQUIV, C_MK_CT_ENV, C_MK_CT_INSTR, C_MK_CT_STATE, C_MK_LEAK_EVENT,
        C_PROG_HEAP_LAUNDER, C_PROG_NEG_BRANCH, C_PROG_NEG_DIV, C_PROG_NEG_SBOX,
        C_PROG_POS_ARX_QR, C_PROG_POS_CMOV, C_REP_BV16, C_REP_CT_ENV, C_REP_CT_INSTR,
        C_REP_CT_STATE, C_REP_ISA_ROW, C_REP_LABEL, C_REP_LEAK_EVENT, C_RF_HAS_LEAK_ROLE,
        C_RF_IS_COND_BRANCH, C_RF_IS_INDIRECT_CF, C_RF_IS_MEM, C_RF_IS_SYSCALL, C_RF_IS_TRAP,
        C_RF_IS_VARLAT, C_RF_READS_FLAGS, C_RF_WRITES_FLAGS, C_STD_ISA, C_ST_FLAGS, C_ST_HEAP,
        C_ST_PC, C_ST_REGS, C_ST_STACK, TY_BV16, TY_CT_ENV, TY_CT_INSTR, TY_CT_STATE, TY_ISA_ROW,
        TY_LABEL, TY_LEAK_EVENT, _CONSTANT_TIME_ID_RANGE, _ISA_ROW_ID_RANGE,
    },
    deciders::admit_decider_theories,
    detwasm_laws::admit_detwasm_laws_with_deps,
    effects::admit_effects_theory,
    godel_switch::admit_nat_arith,
    las_vegas::admit_las_vegas_theory,
    rewrites::admit_rewrite_theory_package,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::seed::SeedCore;
use holw_sdk::v2::{
    bytes_to_hex, encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, hv2_holb, Digest128,
    V2Error,
};

const FOUNDATIONAL_0X07: u32 = 0x07;
const WASM_BRIDGE_AXIOMS: u32 = 0x38;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr60_ct_{tag}_{pid}_{n}"));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn holw_seed_bin_path() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .join("../../core/seed/build/holw-seed")
        .canonicalize()
        .expect("core/seed/build/holw-seed should exist after SeedCore::spawn")
}

#[test]
fn stage6_pr60_constant_time_admit_purity_and_all_required_theorems() {
    let dir = TempDir::new("genesis_purity");
    let mut core = Core::open(dir.path()).expect("open temp CAS");
    let ct = admit_constant_time_theory(&mut core).expect("admit constant_time theory");

    let ct_hashes = ct.constant_time_theorem_hashes();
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
            "entry {} used legacy Wasm axioms 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        assert!(
            entry.used_modules.is_empty(),
            "entry {} referenced Wasm modules",
            entry.entry_id
        );
        max_axioms |= entry.used_axioms;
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

    // Spot-check every required PR-60 Shard 1b deliverable (Lock 3 §2.4 & §3.2)
    let required = [
        // IsaRow & Bv16
        ("isa_row.mk_def", ct.isa_row_rec.mk_def),
        ("isa_row.surj", ct.isa_row_rec.surj),
        ("isa_row.inj", ct.isa_row_rec.inj),
        ("isa_row_wf_def", ct.isa_row_wf_def),
        // Label lattice
        ("label_join_public_l", ct.label_join_public_l),
        ("label_join_secret_l", ct.label_join_secret_l),
        ("label_join_comm", ct.label_join_comm),
        ("label_join_assoc", ct.label_join_assoc),
        ("label_join_eq_public_iff", ct.label_join_eq_public_iff),
        // LeakEvent injectivity & disjointness
        ("leak_branch_inj", ct.leak_branch_inj),
        ("leak_mem_inj", ct.leak_mem_inj),
        ("leak_varlat_inj", ct.leak_varlat_inj),
        ("leak_syscall_inj", ct.leak_syscall_inj),
        ("leak_branch_neq_mem", ct.leak_branch_neq_mem),
        ("leak_branch_neq_varlat", ct.leak_branch_neq_varlat),
        ("leak_mem_neq_varlat", ct.leak_mem_neq_varlat),
        // Soundness, composition & heap-taint anti-laundering
        ("ct_step_sound", ct.ct_step_sound),
        ("ct_taint_check_sound_full", ct.ct_taint_check_sound_full),
        (
            "ct_taint_check_implies_constant_time",
            ct.ct_taint_check_implies_constant_time,
        ),
        ("ct_seq_with_post", ct.ct_seq_with_post),
        ("ct_seq", ct.ct_seq),
        ("ct_for_public_bound", ct.ct_for_public_bound),
        ("ct_call", ct.ct_call),
        ("ct_heap_taint_sound", ct.ct_heap_taint_sound),
        ("ct_heap_laundering_rejected", ct.ct_heap_laundering_rejected),
        ("ct_self_zero_public", ct.ct_self_zero_public),
        // 3 Negative Controls (0 hypotheses!)
        (
            "neg_ctrl_secret_branch_violates_ct",
            ct.neg_ctrl_secret_branch_violates_ct,
        ),
        (
            "neg_ctrl_secret_branch_rejected",
            ct.neg_ctrl_secret_branch_rejected,
        ),
        (
            "neg_ctrl_secret_sbox_violates_ct",
            ct.neg_ctrl_secret_sbox_violates_ct,
        ),
        (
            "neg_ctrl_secret_sbox_rejected",
            ct.neg_ctrl_secret_sbox_rejected,
        ),
        (
            "neg_ctrl_secret_div_violates_ct",
            ct.neg_ctrl_secret_div_violates_ct,
        ),
        (
            "neg_ctrl_secret_div_rejected",
            ct.neg_ctrl_secret_div_rejected,
        ),
        // 2 Positive Witnesses (0 hypotheses!)
        ("pos_witness_cmov_taint_ok", ct.pos_witness_cmov_taint_ok),
        (
            "pos_witness_cmov_constant_time",
            ct.pos_witness_cmov_constant_time,
        ),
        ("pos_witness_arx_qr_taint_ok", ct.pos_witness_arx_qr_taint_ok),
        (
            "pos_witness_arx_qr_constant_time",
            ct.pos_witness_arx_qr_constant_time,
        ),
    ];

    for (name, h) in required {
        let thm = core
            .kernel()
            .get_thm(&h)
            .unwrap_or_else(|| panic!("missing required constant_time theorem {name}"));
        assert!(thm.hyps.is_empty(), "{name} has non-empty hypotheses");
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    for h in &ct_hashes {
        let thm = core
            .kernel()
            .get_thm(h)
            .expect("cataloged constant_time theorem missing");
        assert!(thm.hyps.is_empty());
        assert_eq!(thm.used_axioms.0 & !FOUNDATIONAL_0X07, 0);
    }

    // Idempotency
    let ct2 = admit_constant_time_theory(&mut core).expect("idempotent second admit");
    assert_eq!(ct, ct2);

    // Genesis replay
    let replayed = Core::replay(dir.path()).expect("Core::replay from genesis");
    assert_eq!(replayed.entries().len(), core.entries().len());
    for h in &ct_hashes {
        assert!(replayed.kernel().get_thm(h).is_some());
    }

    println!(
        "PR-60 Shard 1b purity & genesis replay OK: total_entries={total_entries}, constant_time_theorems={}, max_axioms=0x{:02x}",
        ct_hashes.len(),
        max_axioms
    );
}

#[test]
fn stage6_pr60_constant_time_zero_id_collisions_and_namespace_isolation() {
    assert_eq!(C_ISA_ROW, 0x3034_0080);

    let isa_row_ids = [
        C_ISA_ROW,
        TY_ISA_ROW,
        C_ABS_ISA_ROW,
        C_REP_ISA_ROW,
        C_ISA_OP_ID,
        C_ISA_ENC_PREFIX,
        C_ISA_ENC_FORM_OR_MASK,
        C_ISA_OP_CLASS,
        C_ISA_ROLE_FLAGS,
        C_ISA_SEM_FN,
        C_ISA_IS_CONSTANT_TIME,
        C_ISA_ROW_WF,
        TY_BV16,
        C_BV16_MOD,
        C_IS_BV16_REP,
        C_ABS_BV16,
        C_REP_BV16,
        C_BV16_OF_NAT,
        C_BV16_ZERO,
    ];
    let mut seen = HashSet::new();
    for id in isa_row_ids {
        assert!(
            id >= _ISA_ROW_ID_RANGE.0 && id <= _ISA_ROW_ID_RANGE.1,
            "IsaRow ID 0x{id:08x} outside 0x3034_0080..=0x3034_00FF"
        );
        assert!(seen.insert(id), "duplicate ID 0x{id:08x}");
    }

    let ct_ids = [
        TY_LABEL,
        C_IS_LABEL_REP,
        C_ABS_LABEL,
        C_REP_LABEL,
        C_LBL_PUBLIC,
        C_LBL_SECRET,
        C_LABEL_JOIN,
        C_LABEL_LE,
        C_RF_IS_MEM,
        C_RF_IS_COND_BRANCH,
        C_RF_IS_INDIRECT_CF,
        C_RF_IS_VARLAT,
        C_RF_IS_SYSCALL,
        C_RF_IS_TRAP,
        C_RF_READS_FLAGS,
        C_RF_WRITES_FLAGS,
        C_RF_HAS_LEAK_ROLE,
        TY_LEAK_EVENT,
        C_ABS_LEAK_EVENT,
        C_REP_LEAK_EVENT,
        C_MK_LEAK_EVENT,
        C_LEAK_TAG,
        C_LEAK_PC,
        C_LEAK_ARG1,
        C_LEAK_ARG2,
        C_LEAK_OP_ID,
        C_LEAK_WIDTH,
        C_LEAK_IS_WRITE,
        C_LEAK_BRANCH,
        C_LEAK_MEM,
        C_LEAK_VARLAT,
        C_LEAK_SYSCALL,
        C_LEAK_TRAP,
        TY_CT_STATE,
        C_ABS_CT_STATE,
        C_REP_CT_STATE,
        C_MK_CT_STATE,
        C_ST_PC,
        C_ST_REGS,
        C_ST_FLAGS,
        C_ST_STACK,
        C_ST_HEAP,
        TY_CT_ENV,
        C_ABS_CT_ENV,
        C_REP_CT_ENV,
        C_MK_CT_ENV,
        C_ENV_REGS,
        C_ENV_FLAGS,
        C_ENV_STACK,
        C_ENV_HEAP,
        TY_CT_INSTR,
        C_ABS_CT_INSTR,
        C_REP_CT_INSTR,
        C_MK_CT_INSTR,
        C_IN_OP,
        C_IN_DST,
        C_IN_SRC1,
        C_IN_SRC2,
        C_IN_IMM,
        C_IN_IS_SELF_ZERO,
        C_IN_IS_STACK,
        C_IN_IS_STORE,
        C_FN_UPDATE,
        C_ALU_SEM,
        C_FLAGS_SEM,
        C_LOW_EQUIV,
        C_CT_ENV_LE,
        C_CT_STEP_LEAK_NONMEM,
        C_CT_STEP_PC_NONMEM,
        C_CT_STEP_STATE,
        C_CT_STEP_LEAK,
        C_CT_EXEC,
        C_CT_EXEC_STATE,
        C_LEAK_TRACE,
        C_CONSTANT_TIME_SECRETS,
        C_CT_WITH_POST,
        C_CT_CHECK_INSTR,
        C_CT_TAINT_STEP,
        C_CT_TAINT_CHECK,
        C_CT_TAINT_FINAL,
        C_CT_REPEAT,
        C_CT_CALL_PROG,
        C_STD_ISA,
        C_PROG_NEG_BRANCH,
        C_ENV_NEG_BRANCH,
        C_PROG_NEG_SBOX,
        C_ENV_NEG_SBOX,
        C_PROG_NEG_DIV,
        C_ENV_NEG_DIV,
        C_PROG_HEAP_LAUNDER,
        C_ENV_HEAP_LAUNDER,
        C_PROG_POS_CMOV,
        C_ENV_POS_CMOV,
        C_PROG_POS_ARX_QR,
        C_ENV_POS_ARX_QR,
    ];
    for id in ct_ids {
        assert!(
            id >= _CONSTANT_TIME_ID_RANGE.0 && id <= _CONSTANT_TIME_ID_RANGE.1,
            "constant_time ID 0x{id:08x} outside 0x3033_0000..=0x3033_FFFF"
        );
        assert!(seen.insert(id), "duplicate ID 0x{id:08x}");
    }

    // Co-admission alongside all existing pure theories
    let mut core = Core::in_memory();
    let _ = admit_logic(&mut core).expect("admit_logic");
    let _ = admit_nat_list(&mut core).expect("admit_nat_list");
    let _ = admit_nat_arith(&mut core).expect("admit_nat_arith");
    let _ = admit_simulation(&mut core).expect("admit_simulation");
    let _ = admit_rewrite_theory_package(&mut core).expect("admit_rewrite_theory_package");
    let _ = admit_effects_theory(&mut core).expect("admit_effects_theory");
    let _ = admit_decider_theories(&mut core).expect("admit_decider_theories");
    let _ = admit_las_vegas_theory(&mut core).expect("admit_las_vegas_theory");
    let _ = admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pr47 = admit_pr47_machine_theories(&mut core).expect("admit_pr47_machine_theories");
    let _ = admit_detwasm_laws_with_deps(
        &mut core,
        pr47.proof_combinators,
        pr47.bv,
        pr47.linmem,
        pr47.abstract_vm,
    )
    .expect("admit_detwasm_laws_with_deps");
    let _ = admit_constant_time_theory_with_bv(&mut core, pr47.bv)
        .expect("admit_constant_time_theory_with_bv alongside all theories");

    // Verify ZERO encroachment into neighbor Stage 6 blocks (`0x3030..0x3032`, `0x3034_0000..007F`, `0x3035..0x303F`)
    let arena = core.kernel().arena();
    for id in 0x3034_0000u32..=0x3034_007Fu32 {
        assert!(!arena.has_const(id), "encroached on 0x3034_0000..007F const 0x{id:08x}");
        assert!(!arena.has_type(id), "encroached on 0x3034_0000..007F type 0x{id:08x}");
    }
    for block in [0x3030u32, 0x3031, 0x3032, 0x3035, 0x3036, 0x3037, 0x3038, 0x3039, 0x303A] {
        let base = block << 16;
        for off in 0u32..256u32 {
            let id = base | off;
            assert!(!arena.has_const(id), "encroached on const 0x{id:08x}");
            assert!(!arena.has_type(id), "encroached on type 0x{id:08x}");
        }
    }
}

#[test]
fn stage6_pr60_constant_time_live_seed_core_replay_tamper_and_perf() {
    let legacy_dir = TempDir::new("seed_legacy");
    let v2_cas_dir = TempDir::new("seed_v2_cas");

    let mut core = Core::open(legacy_dir.path()).expect("open temp legacy CAS");
    let ct = admit_constant_time_theory(&mut core).expect("admit constant_time theory");
    let ct_hashes = ct.constant_time_theorem_hashes();

    let cas = CasStore::open(legacy_dir.path()).expect("open legacy CasStore");
    let mut seed = SeedCore::spawn().expect("spawn live C99 holw-seed");

    let mut legacy_to_v2: HashMap<[u8; 32], Digest128> = HashMap::new();
    let mut records: Vec<([u8; 272], Vec<u8>, PathBuf)> = Vec::with_capacity(core.entries().len());
    let mut ledger_bytes = Vec::with_capacity(core.entries().len() * 272);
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
                    !ct_hashes.contains(&entry.thm_hash),
                    "constant_time theorem {} used forbidden legacy builtin!",
                    entry.entry_id
                );
                skipped_legacy_prelude += 1;
                assert!(
                    skipped_legacy_prelude <= 1,
                    "unexpectedly skipped > 1 legacy prelude entry"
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
        assert!(!canon.is_empty());
        assert_eq!(
            axioms & !FOUNDATIONAL_0X07,
            0,
            "SeedCore entry {} used forbidden axioms 0x{:x}",
            entry.entry_id,
            axioms
        );
        assert_eq!(axioms & WASM_BRIDGE_AXIOMS, 0);
        max_seed_axioms |= axioms;

        // Write v2 CAS artifact (`v2/<aa>/<rest>.holb`) for `holw-seed replay --cas`
        let blob_digest = hv2_holb(&v2_blob);
        let rel_path = blob_digest.cas_rel_path("holb");
        let abs_path = v2_cas_dir.path().join(&rel_path);
        if let Some(parent) = abs_path.parent() {
            std::fs::create_dir_all(parent).expect("create v2 CAS shard dir");
        }
        std::fs::write(&abs_path, &v2_blob).expect("write v2 .holb");
        ledger_bytes.extend_from_slice(&rec);

        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));
        records.push((rec, v2_blob, abs_path));
    }

    // Write v2/ledger.bin
    let ledger_path = v2_cas_dir.path().join("v2/ledger.bin");
    std::fs::write(&ledger_path, &ledger_bytes).expect("write v2/ledger.bin");

    // Verify EVERY cataloged constant_time theorem is live in SeedCore with axioms <= 0x07
    for h in &ct_hashes {
        let d = legacy_to_v2
            .get(h)
            .expect("constant_time theorem missing from SeedCore digest map");
        assert!(seed.has_thm(&d.0).expect("SeedCore has_thm"));
        let (ax, _) = seed.thm_canon(&d.0).expect("SeedCore thm_canon");
        assert_eq!(ax & !FOUNDATIONAL_0X07, 0);
    }

    let (tip1, n1) = seed.tip().expect("SeedCore tip");
    assert_eq!(n1 as usize + skipped_legacy_prelude, core.entries().len());
    assert_ne!(tip1, [0u8; 128]);
    seed.close().expect("close SeedCore 1");

    // 1. IPC replay in a fresh SeedCore to bit-identical tip
    let t_ipc = Instant::now();
    let mut seed2 = SeedCore::spawn().expect("spawn second holw-seed");
    for (rec, v2_blob, _) in &records {
        seed2
            .replay_record(rec, v2_blob)
            .expect("SeedCore replay_record");
    }
    let ipc_replay_ms = t_ipc.elapsed().as_secs_f64() * 1000.0;
    let (tip2, n2) = seed2.tip().expect("SeedCore 2 tip");
    assert_eq!((tip2, n2), (tip1, n1));
    seed2.close().expect("close SeedCore 2");

    // 2. Live CLI `holw-seed replay --cas <v2_cas_dir>` + wall time check (`<= 500 ms`!)
    let bin = holw_seed_bin_path();
    let expected_tip_hex = bytes_to_hex(&tip1);
    let mut cli_times_ms = Vec::new();
    for _ in 0..3 {
        let t0 = Instant::now();
        let out = Command::new(&bin)
            .arg("replay")
            .arg("--cas")
            .arg(v2_cas_dir.path())
            .output()
            .expect("run holw-seed replay");
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(
            out.status.success(),
            "holw-seed replay failed: status={}, stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let expected_line = format!("tip {expected_tip_hex} entries {n1}");
        assert_eq!(stdout.trim(), expected_line);
        cli_times_ms.push(elapsed_ms);
    }
    cli_times_ms.sort_by(|a, b| a.total_cmp(b));
    let med_cli_ms = cli_times_ms[cli_times_ms.len() / 2];

    println!(
        "PR-60 Shard 1b live SeedCore + holw-seed replay OK: admitted_entries={n1}, constant_time_theorems={}, max_seed_axioms=0x{:02x}, ipc_replay={ipc_replay_ms:.2}ms, holw-seed_cli_replay_median={med_cli_ms:.2}ms",
        ct_hashes.len(),
        max_seed_axioms
    );

    assert!(
        med_cli_ms <= 500.0,
        "holw-seed replay wall time {med_cli_ms:.2}ms exceeded 500ms budget"
    );

    // 3. 1-byte tamper rejection on `.holb` blob (both CLI and IPC)
    let (last_rec, last_blob, last_path) = records.last().expect("non-empty records");
    let mut tampered_blob = last_blob.clone();
    let flip_idx = tampered_blob.len() - 1;
    tampered_blob[flip_idx] ^= 0x01;

    // 3a. CLI tamper rejection on .holb
    std::fs::write(last_path, &tampered_blob).expect("write tampered .holb");
    let out_tamper_holb = Command::new(&bin)
        .arg("replay")
        .arg("--cas")
        .arg(v2_cas_dir.path())
        .output()
        .expect("run holw-seed replay on tampered .holb");
    assert!(
        !out_tamper_holb.status.success(),
        "holw-seed replay MUST reject 1-byte tampered .holb!"
    );
    // Restore original .holb
    std::fs::write(last_path, last_blob).expect("restore .holb");

    // 3b. CLI tamper rejection on ledger.bin
    let mut tampered_ledger = ledger_bytes.clone();
    tampered_ledger[0] ^= 0x01;
    std::fs::write(&ledger_path, &tampered_ledger).expect("write tampered ledger.bin");
    let out_tamper_ledger = Command::new(&bin)
        .arg("replay")
        .arg("--cas")
        .arg(v2_cas_dir.path())
        .output()
        .expect("run holw-seed replay on tampered ledger.bin");
    assert!(
        !out_tamper_ledger.status.success(),
        "holw-seed replay MUST reject 1-byte tampered ledger.bin!"
    );

    // 3c. IPC tamper rejection via SeedCore::replay_record
    let mut seed3 = SeedCore::spawn().expect("spawn third holw-seed for tamper test");
    for (rec, v2_blob, _) in &records[..records.len() - 1] {
        seed3
            .replay_record(rec, v2_blob)
            .expect("replay valid prefix");
    }
    assert!(
        seed3.replay_record(last_rec, &tampered_blob).is_err(),
        "SeedCore::replay_record MUST reject 1-byte tampered .holb!"
    );
    seed3.close().expect("close SeedCore 3");
}
