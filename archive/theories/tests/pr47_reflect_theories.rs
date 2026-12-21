use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::{
    admit_chkvm_v2, compute_pin_reflect_defgraph, compute_pin_reflect_defgraph_with_counts,
    exec_chkisa_ref, ins_const, ins_halt, ins_jmp, ins_jz, ins_mem, ins_mov, ins_rrr,
    pack_chk_env_bytes, register_chkvm_v2_sigs, VmStatus, VmTrap, OP_ADD, OP_AND, OP_DIVU, OP_EQ,
    OP_LOAD32, OP_LOAD64, OP_LOAD8, OP_LTU, OP_MODU, OP_MUL, OP_OR, OP_SHL, OP_SHRU, OP_STORE32,
    OP_STORE64, OP_STORE8, OP_SUB, OP_XOR,
};
use archive_theories::logic::TheoryArena;
use archive_theories::{admit_seats_theory, prov_holw};
use holw_core::core::Core;
use holw_sdk::v2::{
    build_prog_tree, canon_type_from_legacy, encode_pkg_from_arena, hash_v2_thm_from_legacy,
    soundness_template_with, Digest128, ALLOWED_AXIOMS_V2, MAX_CHK_ENV, REFLECT_PIN_ROOTS,
    VM_MEM_BYTES,
};

fn make_temp_cas_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("wrela_pr47_{tag}_{pid}_{nanos}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp cas dir");
    dir
}

fn concat_ins(insns: &[[u8; 4]]) -> Vec<u8> {
    let mut out = Vec::with_capacity(insns.len() * 4);
    for w in insns {
        out.extend_from_slice(w);
    }
    out
}

#[test]
fn admit_replay_and_pin_reflect_defgraph() {
    let cas_dir = make_temp_cas_dir("admit_replay");
    let mut core = Core::open(&cas_dir).expect("open fresh core");
    let thms = admit_chkvm_v2(&mut core).expect("admit prov_holw_v2 + chkvm");

    // Verify all 25 locked REFLECT_PIN_ROOTS exist in kernel
    for &cid in &REFLECT_PIN_ROOTS {
        assert!(
            core.kernel().arena().has_const(cid),
            "missing pinned reflection root constant 0x{cid:08x}"
        );
        assert!(
            core.kernel().const_def(cid).is_some(),
            "pinned reflection root 0x{cid:08x} has no DefConst RHS"
        );
    }

    // Verify EVERY admitted ledger entry has used_axioms <= 0x07 (zero 0x38 Wasm axioms!) and empty hyps
    let entry_count = core.entries().len();
    assert!(entry_count > 0, "expected admitted theorems");
    let mut max_axioms: u32 = 0;
    let mut unique_thms = BTreeSet::new();
    for entry in core.entries() {
        assert_eq!(
            entry.used_axioms & !ALLOWED_AXIOMS_V2,
            0,
            "theorem entry {} used forbidden axioms 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        assert_eq!(
            entry.used_axioms & 0x38,
            0,
            "theorem entry {} used Wasm axioms 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        assert!(
            entry.used_modules.is_empty(),
            "theorem entry {} unexpectedly referenced wasm modules",
            entry.entry_id
        );
        let thm = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .expect("entry thm present in kernel");
        assert!(
            thm.hyps.is_empty(),
            "theorem entry {} has non-empty hyps",
            entry.entry_id
        );
        let thm_ax = thm.used_axioms.0;
        assert_eq!(
            thm_ax & !ALLOWED_AXIOMS_V2,
            0,
            "kernel thm {} has axioms 0x{:x} > 0x07",
            entry.entry_id,
            thm_ax
        );
        if thm_ax > max_axioms {
            max_axioms = thm_ax;
        }
        unique_thms.insert(entry.thm_hash);
    }

    // Spot-check all key exported theorem hashes exist with empty hyps and axioms <= 0x07
    let key_hashes = [
        ("encode_pkg_injective", thms.prov_holw.encode_pkg_injective),
        ("hol_derivable_ind", thms.prov_holw.hol_derivable_ind),
        ("hol_deriv_refl", thms.prov_holw.hol_deriv_refl),
        ("hol_deriv_trans", thms.prov_holw.hol_deriv_trans),
        ("hol_deriv_mk_comb", thms.prov_holw.hol_deriv_mk_comb),
        ("hol_deriv_abs", thms.prov_holw.hol_deriv_abs),
        ("hol_deriv_beta", thms.prov_holw.hol_deriv_beta),
        ("hol_deriv_assume", thms.prov_holw.hol_deriv_assume),
        ("hol_deriv_eq_mp", thms.prov_holw.hol_deriv_eq_mp),
        (
            "hol_deriv_deduct_antisym",
            thms.prov_holw.hol_deriv_deduct_antisym,
        ),
        ("hol_deriv_inst_type", thms.prov_holw.hol_deriv_inst_type),
        ("hol_deriv_inst_term", thms.prov_holw.hol_deriv_inst_term),
        ("hol_deriv_ax_eta", thms.prov_holw.hol_deriv_ax_eta),
        ("hol_deriv_ax_choice", thms.prov_holw.hol_deriv_ax_choice),
        ("hol_deriv_ax_infinity", thms.prov_holw.hol_deriv_ax_infinity),
        ("hol_deriv_ref_ctx", thms.prov_holw.hol_deriv_ref_ctx),
        ("prov_holw_def", thms.prov_holw.prov_holw_def),
        ("prov_holw_intro", thms.prov_holw.prov_holw_intro),
        ("prov_holw_refl_example", thms.prov_holw.prov_holw_refl_example),
        ("vm_reject_neq_accept", thms.vm_reject_neq_accept),
        ("vm_fallback_neq_accept", thms.vm_fallback_neq_accept),
        ("vm_trap_neq_accept", thms.vm_trap_neq_accept),
        ("vm_oof_neq_accept", thms.vm_oof_neq_accept),
        ("prog_len_leaf", thms.prog_len_leaf),
        ("prog_len_node", thms.prog_len_node),
        ("prog_fetch_leaf", thms.prog_fetch_leaf),
        ("prog_fetch_node", thms.prog_fetch_node),
        ("vm_exec_state_zero", thms.vm_exec_state_zero),
        ("vm_exec_state_suc", thms.vm_exec_state_suc),
        ("vm_exec_zero", thms.vm_exec_zero),
        ("vm_exec_suc", thms.vm_exec_suc),
        ("vm_exec_state_compose", thms.vm_exec_state_compose),
        ("vm_run_compose", thms.vm_run_compose),
        ("vm_run_compose_cont", thms.vm_run_compose_cont),
        ("vm_run_compose_halt", thms.vm_run_compose_halt),
        ("vm_run_loop_ind", thms.vm_run_loop_ind),
        ("vm_run_loop_ind_accept", thms.vm_run_loop_ind_accept),
        ("vm_step_ro_frame", thms.vm_step_ro_frame),
        ("vm_run_ro_frame", thms.vm_run_ro_frame),
    ];
    for (name, h) in key_hashes {
        let thm = core
            .kernel()
            .get_thm(&h)
            .unwrap_or_else(|| panic!("missing exported theorem {name}"));
        assert!(thm.hyps.is_empty(), "{name} has non-empty hyps");
        assert!(
            thm.used_axioms.0 <= ALLOWED_AXIOMS_V2,
            "{name} used_axioms 0x{:x} > 0x07",
            thm.used_axioms.0
        );
    }

    // Compute PIN_REFLECT_DEFGRAPH and verify exact 256 lowercase hex chars
    let (digest, n_consts, n_ctors) =
        compute_pin_reflect_defgraph_with_counts(&core).expect("compute PIN_REFLECT_DEFGRAPH");
    let hex = digest.to_hex();
    assert_eq!(hex.len(), 256, "PIN_REFLECT_DEFGRAPH must be 256 hex chars");
    assert!(
        hex.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        "PIN_REFLECT_DEFGRAPH must be lowercase hex"
    );
    assert_eq!(
        compute_pin_reflect_defgraph(&core).expect("pin digest"),
        digest
    );

    // Replay from genesis CAS and confirm bit-identical state and digest
    let replayed = Core::replay(&cas_dir).expect("replay from genesis CAS");
    assert_eq!(replayed.entries().len(), entry_count);
    let (replayed_digest, r_consts, r_ctors) =
        compute_pin_reflect_defgraph_with_counts(&replayed)
            .expect("compute replayed PIN_REFLECT_DEFGRAPH");
    assert_eq!(replayed_digest, digest);
    assert_eq!((r_consts, r_ctors), (n_consts, n_ctors));

    // Verify idempotency: admitting into the same Core a second time preserves digest & theorem count
    let thms2 = admit_chkvm_v2(&mut core).expect("idempotent re-admit");
    assert_eq!(thms2, thms);
    assert_eq!(
        compute_pin_reflect_defgraph(&core).expect("pin digest after re-admit"),
        digest
    );

    println!("PR47_STEP1B_ENTRIES={entry_count}");
    println!("PR47_STEP1B_UNIQUE_THMS={}", unique_thms.len());
    println!("PR47_STEP1B_MAX_AXIOMS=0x{:02x}", max_axioms);
    println!("PR47_STEP1B_CLOSURE_CONSTS={n_consts}");
    println!("PR47_STEP1B_CLOSURE_CTORS={n_ctors}");
    println!("PR47_STEP1B_PIN_ROOTS={}", REFLECT_PIN_ROOTS.len());
    println!("PIN_REFLECT_DEFGRAPH={hex}");

    let _ = std::fs::remove_dir_all(&cas_dir);
}

#[test]
fn zero_id_collisions_with_existing_theories_and_reserved_blocks() {
    // 1. Admit legacy seats + legacy prov_holw + new prov_holw_v2 + chkvm into ONE Core!
    let mut core = Core::in_memory();
    let _seats = admit_seats_theory(&mut core).expect("admit legacy seats theory");
    let _legacy_prov = prov_holw::admit_prov_holw(&mut core).expect("admit legacy prov_holw");
    let _v2 = admit_chkvm_v2(&mut core).expect("admit prov_holw_v2 + chkvm alongside legacy");

    // 2. Verify NO constant or type in reserved Step 1a / wasm blocks (0x3013..=0x301B) was claimed!
    let arena = core.kernel().arena();
    for block in 0x3013u32..=0x301Bu32 {
        let base = block << 16;
        for off in 0u32..256u32 {
            let id = base | off;
            assert!(
                !arena.has_const(id),
                "unexpected collision in reserved const block 0x{id:08x}"
            );
            assert!(
                !arena.has_type(id),
                "unexpected collision in reserved type block 0x{id:08x}"
            );
        }
    }
}

#[test]
fn soundness_template_and_encode_pkg_integration() {
    let mut ta = TheoryArena::new();
    register_chkvm_v2_sigs(&mut ta);
    let extra = ta.consts.clone();

    let code = concat_ins(&[ins_const(0, 0, false, 42), ins_halt(1)]);
    let prog_tm = build_prog_tree(&mut ta, &code).expect("build_prog_tree");
    let prog_ty = ta.type_of_mut(prog_tm).expect("type_of prog_tm");
    assert_eq!(prog_ty, archive_theories::chkvm::ty_prog(&mut ta));

    let sound_tm = soundness_template_with(&mut ta, &code, |a, id| {
        a.const_sig(id).or_else(|| extra.get(&id).copied())
    })
    .expect("soundness_template_with");
    let sound_ty = ta.type_of_mut(sound_tm).expect("type_of soundness_template");
    assert_eq!(sound_ty, ta.ty_bool());
    assert_eq!(ta.terms.bvar_depth(sound_tm), 0);
    assert!(!ta.terms.has_fvar(sound_tm));

    // Also test encode_pkg_from_arena + pack_chk_env_bytes + exact root signature match
    // against a real admitted kernel!
    let mut core = Core::in_memory();
    let thms = admit_chkvm_v2(&mut core).expect("admit for encode_pkg");
    let arena = core.kernel().arena();
    for &cid in &REFLECT_PIN_ROOTS {
        let k_sig = arena
            .const_sig(cid)
            .unwrap_or_else(|| panic!("kernel missing pinned root 0x{cid:08x}"));
        let t_sig = extra
            .get(&cid)
            .copied()
            .unwrap_or_else(|| panic!("TheoryArena missing pinned root 0x{cid:08x}"));
        assert_eq!(k_sig.ty_arity, t_sig.ty_arity);
        assert_eq!(
            canon_type_from_legacy(arena, k_sig.ty).expect("kernel root canon ty"),
            canon_type_from_legacy(&ta, t_sig.ty).expect("TheoryArena root canon ty"),
            "canonical type mismatch on pinned root 0x{cid:08x}"
        );
    }
    let refl_thm = core
        .kernel()
        .get_thm(&thms.prov_holw.prov_holw_refl_example)
        .expect("refl example thm");
    let claim = refl_thm.concl;
    let pkg = encode_pkg_from_arena(arena, &[], claim).expect("encode_pkg_from_arena");
    let claim_hash = hash_v2_thm_from_legacy(arena, claim).expect("hash_v2_thm_from_legacy");
    let cert = b"test-certificate";
    let env = pack_chk_env_bytes(&claim_hash, &pkg, cert).expect("pack_chk_env_bytes");
    assert_eq!(env.len(), 136 + pkg.len() + cert.len());
    assert_eq!(&env[0..128], &claim_hash.0);
    assert_eq!(
        u32::from_le_bytes([env[128], env[129], env[130], env[131]]) as usize,
        pkg.len()
    );
    assert_eq!(
        u32::from_le_bytes([env[132], env[133], env[134], env[135]]) as usize,
        cert.len()
    );
    assert_eq!(&env[136..136 + pkg.len()], pkg.as_slice());
    assert_eq!(&env[136 + pkg.len()..], cert.as_slice());
}

#[test]
fn chkisa_ref_all_23_opcodes_and_all_traps() {
    let claim_hash = Digest128([0xA5u8; 128]);
    let claim_bytes = [0x11u8, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
    let cert_bytes = [0x99u8, 0xAA, 0xBB, 0xCC];
    let env = pack_chk_env_bytes(&claim_hash, &claim_bytes, &cert_bytes).expect("pack env");
    let ro_end = env.len();
    assert_eq!(ro_end, 136 + 8 + 4);

    // 1. CONST MOVZ + MOVK 64-bit construction + MOV + ALL ALU ops (opcodes 0..13)
    let alu_prog = concat_ins(&[
        // r0 = 0x0123_4567_89AB_CDEF via MOVZ lane 0 + MOVK lanes 1, 2, 3
        ins_const(0, 0, false, 0xCDEF),
        ins_const(0, 1, true, 0x89AB),
        ins_const(0, 2, true, 0x4567),
        ins_const(0, 3, true, 0x0123),
        // Overwrite lane 2 with MOVK and verify other 48 bits preserved: 0x0123_BEEF_89AB_CDEF
        ins_const(0, 2, true, 0xBEEF),
        // r1 = MOV r0
        ins_mov(1, 0),
        // r2 = 100, r3 = 7
        ins_const(2, 0, false, 100),
        ins_const(3, 0, false, 7),
        // r4 = ADD (107), r5 = SUB (7 - 100 mod 2^64)
        ins_rrr(OP_ADD, 4, 2, 3),
        ins_rrr(OP_SUB, 5, 3, 2),
        // r6 = MUL (700), r7 = DIVU (100 / 7 = 14), r8 = MODU (100 % 7 = 2)
        ins_rrr(OP_MUL, 6, 2, 3),
        ins_rrr(OP_DIVU, 7, 2, 3),
        ins_rrr(OP_MODU, 8, 2, 3),
        // r9 = AND (100 & 7 = 4), r10 = OR (100 | 7 = 103), r11 = XOR (100 ^ 7 = 99)
        ins_rrr(OP_AND, 9, 2, 3),
        ins_rrr(OP_OR, 10, 2, 3),
        ins_rrr(OP_XOR, 11, 2, 3),
        // Shift masking `& 63`: r12 = 66 (66 & 63 == 2), r13 = 100 << 2 = 400, r14 = 100 >> 2 = 25
        ins_const(12, 0, false, 66),
        ins_rrr(OP_SHL, 13, 2, 12),
        ins_rrr(OP_SHRU, 14, 2, 12),
        // EQ & LTU: r15 = (r0 == r1) == 1, r12 = (r3 < r2) == 1
        ins_rrr(OP_EQ, 15, 0, 1),
        ins_rrr(OP_LTU, 12, 3, 2),
        ins_halt(1),
    ]);
    let out = exec_chkisa_ref(&alu_prog, &env, 1000).expect("exec alu");
    assert_eq!(out.status, VmStatus::Accept);
    assert_eq!(out.trap, VmTrap::None);
    assert_eq!(out.regs[0], 0x0123_BEEF_89AB_CDEF);
    assert_eq!(out.regs[1], 0x0123_BEEF_89AB_CDEF);
    assert_eq!(out.regs[4], 107);
    assert_eq!(out.regs[5], 7u64.wrapping_sub(100));
    assert_eq!(out.regs[6], 700);
    assert_eq!(out.regs[7], 14);
    assert_eq!(out.regs[8], 2);
    assert_eq!(out.regs[9], 4);
    assert_eq!(out.regs[10], 103);
    assert_eq!(out.regs[11], 99);
    assert_eq!(out.regs[13], 400);
    assert_eq!(out.regs[14], 25);
    assert_eq!(out.regs[15], 1);
    assert_eq!(out.regs[12], 1);

    // 2. LOAD8/32/64 from RO header & claim_bytes + STORE8/32/64 to scratch RAM (opcodes 14..19)
    let mem_prog = concat_ins(&[
        // r0 = 0 (header base)
        ins_const(0, 0, false, 0),
        // r1 = LOAD8(r0 + 0) = 0xA5 (first byte of claim_hash)
        ins_mem(OP_LOAD8, 1, 0, 0),
        // r2 = LOAD32(r0 + 128) = claim_len (8)
        ins_mem(OP_LOAD32, 2, 0, 128),
        // r3 = LOAD32(r0 + 132) = cert_len (4)
        ins_mem(OP_LOAD32, 3, 0, 132),
        // r4 = LOAD64(r0 + 136) = 0x8877_6655_4433_2211 (claim_bytes LE)
        ins_mem(OP_LOAD64, 4, 0, 136),
        // r5 = 256 (scratch base >= ro_end = 148)
        ins_const(5, 0, false, 256),
        // STORE64 r4 at 256+0, STORE32 r4 at 256+16, STORE8 r4 at 256+32
        ins_mem(OP_STORE64, 4, 5, 0),
        ins_mem(OP_STORE32, 4, 5, 16),
        ins_mem(OP_STORE8, 4, 5, 32),
        // Read back into r6, r7, r8
        ins_mem(OP_LOAD64, 6, 5, 0),
        ins_mem(OP_LOAD32, 7, 5, 16),
        ins_mem(OP_LOAD8, 8, 5, 32),
        ins_halt(2), // Fallback
    ]);
    let out_m = exec_chkisa_ref(&mem_prog, &env, 1000).expect("exec mem");
    assert_eq!(out_m.status, VmStatus::Fallback);
    assert_eq!(out_m.trap, VmTrap::None);
    assert_eq!(out_m.regs[1], 0xA5);
    assert_eq!(out_m.regs[2], 8);
    assert_eq!(out_m.regs[3], 4);
    assert_eq!(out_m.regs[4], 0x8877_6655_4433_2211);
    assert_eq!(out_m.regs[6], 0x8877_6655_4433_2211);
    assert_eq!(out_m.regs[7], 0x4433_2211);
    assert_eq!(out_m.regs[8], 0x11);
    assert_eq!(out_m.mem_hi, 256 + 32 + 1);

    // 3. JZ + JMP countdown loop + HALT Reject (opcodes 20, 21, 22)
    let loop_prog = concat_ins(&[
        ins_const(0, 0, false, 5), // 0: r0 = 5
        ins_const(1, 0, false, 1), // 1: r1 = 1
        ins_const(2, 0, false, 0), // 2: r2 = 0 (sum)
        ins_jz(0, 7),              // 3: if r0 == 0 goto 7
        ins_rrr(OP_ADD, 2, 2, 0),  // 4: r2 += r0
        ins_rrr(OP_SUB, 0, 0, 1),  // 5: r0 -= 1
        ins_jmp(3),                // 6: goto 3
        ins_halt(0),               // 7: HALT Reject
    ]);
    let out_l = exec_chkisa_ref(&loop_prog, &env, 1000).expect("exec loop");
    assert_eq!(out_l.status, VmStatus::Reject);
    assert_eq!(out_l.trap, VmTrap::None);
    assert_eq!(out_l.regs[0], 0);
    assert_eq!(out_l.regs[2], 15); // 5+4+3+2+1

    // 4. All 6 traps + OOF + env_len > MAX_CHK_ENV
    // TRAP_PC (fall off end & out-of-range JMP)
    let out_pc = exec_chkisa_ref(&concat_ins(&[ins_const(0, 0, false, 1)]), &env, 100).expect("pc");
    assert_eq!((out_pc.status, out_pc.trap), (VmStatus::Trap, VmTrap::Pc));
    let out_jmp_pc = exec_chkisa_ref(&concat_ins(&[ins_jmp(99)]), &env, 100).expect("jmp pc");
    assert_eq!(
        (out_jmp_pc.status, out_jmp_pc.trap),
        (VmStatus::Trap, VmTrap::Pc)
    );

    // TRAP_BAD_OP (op = 23 and op = 255)
    for bad_op in [23u8, 255u8] {
        let out_op = exec_chkisa_ref(&[bad_op, 0, 0, 0], &env, 10).expect("bad op");
        assert_eq!(
            (out_op.status, out_op.trap),
            (VmStatus::Trap, VmTrap::BadOp)
        );
    }

    // TRAP_BAD_FIELD (all field checks)
    let bad_field_insns: [[u8; 4]; 10] = [
        [0, 0x80, 0, 0],  // CONST bit 7 = 1
        [1, 16, 0, 0],    // MOV dst >= 16
        [1, 0, 16, 0],    // MOV a >= 16
        [1, 0, 0, 1],     // MOV b != 0
        [2, 0, 0, 16],    // ADD b >= 16
        [14, 16, 0, 0],   // LOAD8 dst >= 16
        [20, 16, 0, 0],   // JZ dst >= 16
        [21, 1, 0, 0],    // JMP dst != 0
        [22, 3, 0, 0],    // HALT dst > 2
        [22, 0, 1, 0],    // HALT a != 0
    ];
    for ins in bad_field_insns {
        let out_bf = exec_chkisa_ref(&ins, &env, 10).expect("bad field");
        assert_eq!(
            (out_bf.status, out_bf.trap),
            (VmStatus::Trap, VmTrap::BadField),
            "expected BadField for {ins:?}"
        );
    }

    // TRAP_DIV_ZERO (DIVU & MODU)
    for op in [OP_DIVU, OP_MODU] {
        let code = concat_ins(&[ins_const(0, 0, false, 10), ins_rrr(op, 2, 0, 1)]);
        let out_dz = exec_chkisa_ref(&code, &env, 10).expect("div zero");
        assert_eq!(
            (out_dz.status, out_dz.trap),
            (VmStatus::Trap, VmTrap::DivZero)
        );
    }

    // TRAP_RO_WRITE (write to ea = 0 and ea = ro_end - 1 traps; ea = ro_end succeeds!)
    let ro_trap_0 = concat_ins(&[ins_mem(OP_STORE8, 0, 0, 0), ins_halt(1)]);
    let out_ro0 = exec_chkisa_ref(&ro_trap_0, &env, 10).expect("ro 0");
    assert_eq!(
        (out_ro0.status, out_ro0.trap),
        (VmStatus::Trap, VmTrap::RoWrite)
    );
    let ro_trap_last = concat_ins(&[
        ins_const(1, 0, false, (ro_end - 1) as u16),
        ins_mem(OP_STORE64, 0, 1, 0),
        ins_halt(1),
    ]);
    let out_rol = exec_chkisa_ref(&ro_trap_last, &env, 10).expect("ro last");
    assert_eq!(
        (out_rol.status, out_rol.trap),
        (VmStatus::Trap, VmTrap::RoWrite)
    );
    let ro_ok_boundary = concat_ins(&[
        ins_const(1, 0, false, ro_end as u16),
        ins_mem(OP_STORE64, 0, 1, 0),
        ins_halt(1),
    ]);
    let out_ro_ok = exec_chkisa_ref(&ro_ok_boundary, &env, 10).expect("ro ok");
    assert_eq!(out_ro_ok.status, VmStatus::Accept);

    // TRAP_MEM_OOB (at VM_MEM_BYTES, VM_MEM_BYTES - 7 for LOAD64, and base = u64::MAX overflow)
    let oob_high = concat_ins(&[
        ins_const(0, 1, false, (VM_MEM_BYTES >> 16) as u16), // r0 = 8 MiB
        ins_mem(OP_LOAD8, 1, 0, 0),
    ]);
    let out_oob1 = exec_chkisa_ref(&oob_high, &env, 10).expect("oob high");
    assert_eq!(
        (out_oob1.status, out_oob1.trap),
        (VmStatus::Trap, VmTrap::MemOob)
    );
    let oob_wrap = concat_ins(&[
        ins_const(1, 0, false, 1),
        ins_rrr(OP_SUB, 0, 0, 1), // r0 = u64::MAX
        ins_mem(OP_LOAD64, 2, 0, 1),
    ]);
    let out_oob2 = exec_chkisa_ref(&oob_wrap, &env, 10).expect("oob wrap");
    assert_eq!(
        (out_oob2.status, out_oob2.trap),
        (VmStatus::Trap, VmTrap::MemOob)
    );

    // VM_OOF (fuel = 0 and infinite loop)
    let out_oof0 = exec_chkisa_ref(&concat_ins(&[ins_halt(1)]), &env, 0).expect("oof 0");
    assert_eq!((out_oof0.status, out_oof0.trap), (VmStatus::Oof, VmTrap::None));
    assert_eq!(out_oof0.fuel_used, 0);
    let out_oof_loop = exec_chkisa_ref(&concat_ins(&[ins_jmp(0)]), &env, 50).expect("oof loop");
    assert_eq!(
        (out_oof_loop.status, out_oof_loop.trap),
        (VmStatus::Oof, VmTrap::None)
    );
    assert_eq!(out_oof_loop.fuel_used, 50);

    // env_len > MAX_CHK_ENV -> Trap(MemOob) before running
    let huge_env = vec![0u8; MAX_CHK_ENV + 1];
    let out_huge = exec_chkisa_ref(&concat_ins(&[ins_halt(1)]), &huge_env, 10).expect("huge env");
    assert_eq!(
        (out_huge.status, out_huge.trap),
        (VmStatus::Trap, VmTrap::MemOob)
    );
    assert_eq!(out_huge.fuel_used, 0);
}

#[test]
fn release_admission_and_replay_timing_7_runs() {
    const RUNS: usize = 7;
    // Populate one persistent CAS directory on disk for genesis replay benchmarking
    // (avoiding 1,900+ per-entry ext4 `fsync` stalls inside the admission loop).
    let cas_dir = make_temp_cas_dir("bench_cas");
    let expected_digest = {
        let mut disk_core = Core::open(&cas_dir).expect("open disk core");
        let _thms = admit_chkvm_v2(&mut disk_core).expect("admit disk core");
        compute_pin_reflect_defgraph(&disk_core).expect("disk digest")
    };

    let mut admit_ms = Vec::with_capacity(RUNS);
    let mut replay_ms = Vec::with_capacity(RUNS);
    let mut total_ms = Vec::with_capacity(RUNS);

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let mut core = Core::in_memory();
        let _thms = admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
        let dt_admit = t0.elapsed();
        let d1 = compute_pin_reflect_defgraph(&core).expect("digest");
        assert_eq!(d1, expected_digest);

        let t1 = Instant::now();
        let replayed = Core::replay(&cas_dir).expect("replay core");
        let dt_replay = t1.elapsed();
        let d2 = compute_pin_reflect_defgraph(&replayed).expect("replayed digest");
        assert_eq!(d2, expected_digest);

        admit_ms.push(dt_admit);
        replay_ms.push(dt_replay);
        total_ms.push(dt_admit + dt_replay);
    }
    let _ = std::fs::remove_dir_all(&cas_dir);

    let stats = |v: &mut Vec<Duration>| -> (f64, f64, f64) {
        v.sort();
        let min = v[0].as_secs_f64() * 1000.0;
        let med = v[v.len() / 2].as_secs_f64() * 1000.0;
        let max = v[v.len() - 1].as_secs_f64() * 1000.0;
        (min, med, max)
    };
    let (a_min, a_med, a_max) = stats(&mut admit_ms);
    let (r_min, r_med, r_max) = stats(&mut replay_ms);
    let (t_min, t_med, t_max) = stats(&mut total_ms);

    println!(
        "TIMING_7_RUNS: admit median={a_med:.2}ms (range {a_min:.2}..{a_max:.2}ms), \
         replay median={r_med:.2}ms (range {r_min:.2}..{r_max:.2}ms), \
         total median={t_med:.2}ms (range {t_min:.2}..{t_max:.2}ms)"
    );
    if !cfg!(debug_assertions) {
        assert!(
            t_med < 1000.0,
            "release median admission+replay time {t_med:.2}ms exceeded 1000ms budget!"
        );
    }
}
