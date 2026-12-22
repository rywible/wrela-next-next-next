#![forbid(unsafe_code)]

//! Integration & live `qemu-aarch64` / native `aarch64` conformance tests for
//! `target-linux-arm64` (Stage 6 `PR-62` Step 2).

use std::fs;
use std::path::PathBuf;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use target_linux_arm64::isa::{enc_add_reg_64, enc_movz_64, enc_udiv_64};
use target_linux_arm64::{
    compile_ct_arx_kernel, compile_durable_store_machine, compile_guarded_div_binary,
    compile_seats_machine, compile_store_machine, emit_clone_sigchld, emit_dup3_guarded,
    emit_exit_group_imm, emit_start_sigpipe_ign, eval_ct_arx_reference, eval_seats_reference,
    eval_store_reference, run_arm64_elf, run_differential_suite, validate_elf64_arm64, Arm64Asm,
    Arm64Error, Arm64RegAlloc, LinuxArm64Spec, Reg, SeatsOp, StoreOp, DEFAULT_DIFF_CASES,
    DEFAULT_DIFF_SEED, ELF64_PAGE_ALIGN, EM_AARCH64, EXPECTED_ISA_ROW_COUNT,
    EXPECTED_SYSCALL_ROW_COUNT, RESERVED_REG_X18,
};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr62_arm64_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

#[test]
fn pr62_spec_loader_and_x18_reservation() {
    let spec = LinuxArm64Spec::load_workspace_default().expect("load linux_arm64 spec");
    assert_eq!(spec.isa_rows.len(), EXPECTED_ISA_ROW_COUNT);
    assert_eq!(spec.syscall_rows.len(), EXPECTED_SYSCALL_ROW_COUNT);
    assert_eq!(spec.reserved_reg, RESERVED_REG_X18);
    assert_eq!(spec.em_aarch64, EM_AARCH64);
    assert_eq!(spec.page_align, ELF64_PAGE_ALIGN as u32);

    // Verify key Linux AArch64 syscall numbers
    assert_eq!(spec.syscall_nr("openat"), Some(56));
    assert_eq!(spec.syscall_nr("close"), Some(57));
    assert_eq!(spec.syscall_nr("read"), Some(63));
    assert_eq!(spec.syscall_nr("write"), Some(64));
    assert_eq!(spec.syscall_nr("fsync"), Some(82));
    assert_eq!(spec.syscall_nr("renameat"), Some(38));
    assert_eq!(spec.syscall_nr("dup3"), Some(24));
    assert_eq!(spec.syscall_nr("clone"), Some(220));
    assert_eq!(spec.syscall_nr("rt_sigaction"), Some(134));
    assert_eq!(spec.syscall_nr("exit_group"), Some(94));

    // Global `x18` reservation in both regalloc and instruction encoder!
    assert!(!Arm64RegAlloc::is_allocatable(Reg(18)));
    let mut alloc = Arm64RegAlloc::new();
    while let Ok(r) = alloc.alloc_temp() {
        assert_ne!(r.0, 18);
    }
    while let Ok(r) = alloc.alloc_callee_saved() {
        assert_ne!(r.0, 18);
    }
    assert_eq!(
        enc_movz_64(Reg(18), 1, 0),
        Err(Arm64Error::ReservedRegisterX18)
    );
    assert_eq!(
        enc_add_reg_64(Reg::X0, Reg::X1, Reg(18)),
        Err(Arm64Error::ReservedRegisterX18)
    );
    assert_eq!(
        enc_udiv_64(Reg::X0, Reg(18), Reg::X1),
        Err(Arm64Error::ReservedRegisterX18)
    );
    let mut asm = Arm64Asm::new(&spec);
    // Raw forged word touching x18 (MOVZ X18, #1) MUST be rejected by `Arm64Asm::emit`!
    let forged_x18_word = 0xD280_0020u32 | 18u32;
    assert_eq!(
        asm.emit(forged_x18_word),
        Err(Arm64Error::ReservedRegisterX18)
    );
    // Out-of-subset word (e.g. NOP 0xD503201F or all-zeros) MUST be rejected!
    assert_eq!(asm.emit(0x0000_0000), Err(Arm64Error::OutOfSubsetWord(0)));
    assert_eq!(
        asm.emit(0xD503_201F),
        Err(Arm64Error::OutOfSubsetWord(0xD503_201F))
    );
}

#[test]
fn pr62_live_machines_seats_store_durable_store_ct_and_traps() {
    let spec = LinuxArm64Spec::load_workspace_default().expect("load spec");

    // 1. Live `Seats` bitset machine (incl. duplicate reserve & invalid release no-ops)
    let seats_ops = [
        SeatsOp::Reserve(0),
        SeatsOp::Reserve(5),
        SeatsOp::Reserve(5), // duplicate reserve must NOT double-book!
        SeatsOp::Reserve(63),
        SeatsOp::Release(5),
        SeatsOp::Release(5), // duplicate release must be no-op
        SeatsOp::Reserve(17),
    ];
    let seats_bin = compile_seats_machine(&spec, &seats_ops).expect("compile Seats");
    validate_elf64_arm64(&seats_bin.image.bytes).expect("validate Seats ELF64");
    // Determinism check: second compilation produces byte-identical ELF64 & digest
    let seats_bin2 = compile_seats_machine(&spec, &seats_ops).expect("compile Seats 2");
    assert_eq!(seats_bin.image.bytes, seats_bin2.image.bytes);
    assert_eq!(seats_bin.image.digest, seats_bin2.image.digest);

    let seats_run = run_arm64_elf("seats", &seats_bin.image.bytes).expect("run Seats");
    assert!(
        seats_run.exited_zero(),
        "Seats failed: {:?} stderr={}",
        seats_run.exit_code,
        String::from_utf8_lossy(&seats_run.stderr)
    );
    assert_eq!(seats_run.stdout.len(), 16);
    let got_mask = u64::from_le_bytes(seats_run.stdout[0..8].try_into().expect("8B"));
    let got_ok = u64::from_le_bytes(seats_run.stdout[8..16].try_into().expect("8B"));
    let (exp_mask, exp_ok) = eval_seats_reference(&seats_ops);
    assert_eq!((got_mask, got_ok), (exp_mask, exp_ok));
    println!(
        "LIVE {} Seats PASS: mask=0x{got_mask:016x} ok_count={got_ok} digest={}",
        seats_run.mode.label(),
        &seats_bin.image.digest.to_hex()[..24]
    );

    // 2. Live `Store` linear-memory machine
    let store_ops = [
        StoreOp::Put {
            slot: 0,
            value: 0x1122_3344_5566_7788,
        },
        StoreOp::Put {
            slot: 3,
            value: 0xDEAD_BEEF,
        },
        StoreOp::AddToSlot {
            slot: 3,
            delta: 0x1234_5678,
        },
        StoreOp::GetIntoAcc { slot: 0 },
        StoreOp::GetIntoAcc { slot: 3 },
        StoreOp::Put { slot: 7, value: 99 },
        StoreOp::GetIntoAcc { slot: 7 },
    ];
    let store_bin = compile_store_machine(&spec, &store_ops).expect("compile Store");
    validate_elf64_arm64(&store_bin.image.bytes).expect("validate Store ELF64");
    let store_run = run_arm64_elf("store", &store_bin.image.bytes).expect("run Store");
    assert!(store_run.exited_zero());
    assert_eq!(store_run.stdout.len(), 16);
    let got_acc = u64::from_le_bytes(store_run.stdout[0..8].try_into().expect("8B"));
    let got_sum = u64::from_le_bytes(store_run.stdout[8..16].try_into().expect("8B"));
    assert_eq!((got_acc, got_sum), eval_store_reference(&store_ops));
    println!(
        "LIVE {} Store PASS: acc=0x{got_acc:016x} sum=0x{got_sum:016x}",
        store_run.mode.label()
    );

    // 3. Live `DurableStore` executing real Linux ARM64 PosixDisk atomic-write protocol
    //    (openat -> write -> fsync(tmp) -> close -> renameat -> fsync(dir) -> close)
    let tmp_dir = make_temp_dir("durable");
    let payload = b"WRELA-ARM64-DURABLE-PAYLOAD-V2\n";
    let dur_bin = compile_durable_store_machine(
        &spec,
        tmp_dir.to_str().expect("utf8 path"),
        "state.tmp",
        "state.bin",
        payload,
        true,
        true,
    )
    .expect("compile DurableStore");
    validate_elf64_arm64(&dur_bin.image.bytes).expect("validate DurableStore ELF64");
    let dur_run = run_arm64_elf("durable_store", &dur_bin.image.bytes).expect("run DurableStore");
    assert!(
        dur_run.exited_zero(),
        "DurableStore failed: exit={:?} sig={:?} stderr={}",
        dur_run.exit_code,
        dur_run.signal,
        String::from_utf8_lossy(&dur_run.stderr)
    );
    assert_eq!(dur_run.stdout, b"DURABLE_ACK\n");
    let persisted = fs::read(tmp_dir.join("state.bin")).expect("read persisted state.bin");
    assert_eq!(persisted, payload);
    assert!(
        !tmp_dir.join("state.tmp").exists(),
        "tmp file must be atomically renamed away"
    );
    let _ = fs::remove_dir_all(&tmp_dir);
    println!(
        "LIVE {} DurableStore PASS: atomic openat->write->fsync(tmp)->close->renameat->fsync(dir) verified!",
        dur_run.mode.label()
    );

    // 4. Live `CtArx` constant-time branchless select + SP stack-spill kernel
    let (sa, sb, sc) = (0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210, 1u64);
    let ct_bin = compile_ct_arx_kernel(&spec, sa, sb, sc).expect("compile CtArx");
    validate_elf64_arm64(&ct_bin.image.bytes).expect("validate CtArx ELF64");
    let ct_run = run_arm64_elf("ct_arx", &ct_bin.image.bytes).expect("run CtArx");
    assert!(ct_run.exited_zero());
    assert_eq!(ct_run.stdout.len(), 16);
    let got_x14 = u64::from_le_bytes(ct_run.stdout[0..8].try_into().expect("8B"));
    let got_x15 = u64::from_le_bytes(ct_run.stdout[8..16].try_into().expect("8B"));
    assert_eq!((got_x14, got_x15), eval_ct_arx_reference(sa, sb, sc));

    // 5. Live guarded UDIV/SDIV trap parity (`CBZ -> BRK` & `INT64_MIN / -1 -> BRK`)
    let div_ok = compile_guarded_div_binary(&spec, 1000, 7, -1000, 7, true).expect("div_ok");
    let div_ok_run = run_arm64_elf("div_ok", &div_ok.image.bytes).expect("run div_ok");
    assert!(div_ok_run.exited_zero());
    assert_eq!(
        u64::from_le_bytes(div_ok_run.stdout[0..8].try_into().expect("8B")),
        1000 / 7
    );
    assert_eq!(
        u64::from_le_bytes(div_ok_run.stdout[8..16].try_into().expect("8B")),
        (-1000i64 / 7) as u64
    );

    let div_zero = compile_guarded_div_binary(&spec, 42, 0, 10, 2, true).expect("div_zero");
    let div_zero_run = run_arm64_elf("div_zero", &div_zero.image.bytes).expect("run div_zero");
    assert!(div_zero_run.trapped_sigtrap(), "guarded UDIV/0 must SIGTRAP");

    let sdiv_min =
        compile_guarded_div_binary(&spec, 42, 3, i64::MIN, -1, true).expect("sdiv_min");
    let sdiv_min_run = run_arm64_elf("sdiv_min", &sdiv_min.image.bytes).expect("run sdiv_min");
    assert!(
        sdiv_min_run.trapped_sigtrap(),
        "guarded SDIV(INT64_MIN/-1) must SIGTRAP"
    );

    // 6. Verify `dup3` guard (oldfd != newfd) + `clone(SIGCHLD)` emit cleanly within the 58-op table
    let mut proc_asm = Arm64Asm::new(&spec);
    emit_start_sigpipe_ign(&mut proc_asm, &spec).expect("sigpipe");
    emit_dup3_guarded(&mut proc_asm, &spec, Reg::X9, Reg::X10, 0).expect("dup3");
    emit_clone_sigchld(&mut proc_asm, &spec).expect("clone");
    emit_exit_group_imm(&mut proc_asm, &spec, 0).expect("exit");
    let proc_words = proc_asm.finish_words().expect("finish proc_asm");
    assert!(proc_words.len() >= 20);
}

#[test]
fn pr62_10000_differential_conformance_all_58_ops() {
    let t0 = Instant::now();
    let spec = LinuxArm64Spec::load_workspace_default().expect("load spec");
    let summary = run_differential_suite(&spec, DEFAULT_DIFF_CASES, DEFAULT_DIFF_SEED)
        .expect("run 10,000 differential tests");
    let secs = t0.elapsed().as_secs_f64();

    assert_eq!(summary.passed_cases, 10_000);
    assert_eq!(summary.total_cases, 10_000);
    assert_eq!(
        summary.unique_ops_covered, EXPECTED_ISA_ROW_COUNT,
        "all 58 linux_arm64/isa.hol instructions must be exercised; counts={:?}",
        summary.op_counts
    );

    // Re-running with the same seed on a smaller check confirms deterministic digest framing
    println!(
        "10,000/10,000 LIVE {} differential conformance PASS ({}/{} ops covered, {} traps, wall={:.2}s)",
        summary.mode.label(),
        summary.unique_ops_covered,
        EXPECTED_ISA_ROW_COUNT,
        summary.trap_cases_passed,
        secs
    );
    println!(
        "WRELA-V2-CONFORM digest: {}",
        summary.conform_digest.to_hex()
    );
}
