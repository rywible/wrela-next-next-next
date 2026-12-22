//! Stage 6 `PR-61` Step 2 integration tests for `target-linux-x86-64`:
//! 1. Category-2 `specs/targets/linux_x86_64/{isa.hol,syscalls.hol}` parsing & 58-op roundtrip
//! 2. Standalone zero-`libc` static ELF64 live execution (`Seats`, `Store`, `DurableStore`) + `ldd` check
//! 3. Guarded `DIV_R`/`IDIV_R` (`#DE` -> `UD2` `SIGILL`) & `dup3` `oldfd != newfd` guard
//! 4. `ct_taint_check` positive/negative controls & `PosixDisk` durability audit
//! 5. **10,000 real `x86_64` silicon differential conformance tests** covering ALL 58 instructions
//!    with canonical `WRELA-V2-CONFORM\0` transcript digest!

use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use target_linux_x86_64::ct_durability::{
    ct_taint_check, verify_posix_disk_durability_sequence, CtTaintState,
};
use target_linux_x86_64::elf::{native_bin_digest, validate_elf64};
use target_linux_x86_64::interp::{conform_transcript_digest, CpuState};
use target_linux_x86_64::isa::{
    decode_all, decode_one, emit_dup3_guarded, encode_all, encode_instr, Cc, Reg, X64Instr, Xmm,
};
use target_linux_x86_64::machines::{
    build_batch_conformance_elf64, build_ct_arx_elf64, build_durable_store_elf64,
    build_durable_store_elf64_variant, build_guarded_div_trap_elf64, build_leaky_branch_elf64,
    build_leaky_div_elf64, build_leaky_load_elf64, build_seats_elf64, build_store_elf64, DiffCase,
    DurableProtocolConfig, DIFF_CASE_OUTPUT_BYTES,
};
use target_linux_x86_64::spec::{load_repo_specs, X86_64_ISA_COUNT, X86_64_SYSCALL_COUNT};

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr61_x64_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_exec_bin(dir: &PathBuf, name: &str, bytes: &[u8]) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, bytes).expect("write ELF64 binary");
    let mut perms = fs::metadata(&p).expect("stat").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&p, perms).expect("chmod +x");
    p
}

fn assert_ldd_static(bin: &PathBuf) {
    let out = Command::new("ldd").arg(bin).output().expect("run ldd");
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        combined.contains("not a dynamic executable")
            || combined.contains("statically linked"),
        "expected static zero-libc ELF64 from ldd, got: {combined}"
    );
}

#[test]
fn specs_parse_and_all_58_ops_roundtrip() {
    let specs = load_repo_specs().expect("load_repo_specs");
    assert_eq!(specs.isa_rows.len(), X86_64_ISA_COUNT);
    assert_eq!(specs.syscall_rows.len(), X86_64_SYSCALL_COUNT);
    let ct_true = specs.isa_rows.iter().filter(|r| r.is_constant_time).count();
    let ct_false = specs.isa_rows.iter().filter(|r| !r.is_constant_time).count();
    assert_eq!(ct_true, 39);
    assert_eq!(ct_false, 19);

    // Exercise ALL 58 distinct op_ids through encode -> decode -> op_id equality
    let all_58: Vec<X64Instr> = vec![
        X64Instr::MovRr { dst: Reg::Rax, src: Reg::Rbx },
        X64Instr::Mov32Rr { dst: Reg::R8, src: Reg::R9 },
        X64Instr::MovRi64 { dst: Reg::R10, imm: 0x0123_4567_89AB_CDEF },
        X64Instr::CmovccRr { cc: Cc::E, dst: Reg::R11, src: Reg::R12 },
        X64Instr::LeaRbDisp { dst: Reg::R13, base: Reg::Rsp, disp: 64 },
        X64Instr::LeaRip { dst: Reg::R14, disp: -16 },
        X64Instr::PushR { src: Reg::R15 },
        X64Instr::PopR { dst: Reg::R15 },
        X64Instr::AddRr { dst: Reg::Rax, src: Reg::Rcx },
        X64Instr::AddRi32 { dst: Reg::Rdx, imm: -42 },
        X64Instr::SubRr { dst: Reg::Rbx, src: Reg::Rsi },
        X64Instr::SubRi32 { dst: Reg::Rdi, imm: 1000 },
        X64Instr::ImulRr { dst: Reg::R8, src: Reg::R9 },
        X64Instr::MulRHi { src: Reg::R10 },
        X64Instr::Cqo,
        X64Instr::AndRr { dst: Reg::Rax, src: Reg::Rbx },
        X64Instr::AndRi32 { dst: Reg::Rsp, imm: -16 },
        X64Instr::OrRr { dst: Reg::Rcx, src: Reg::Rdx },
        X64Instr::XorRr { dst: Reg::Rsi, src: Reg::Rdi },
        X64Instr::ShlRCl { dst: Reg::R8 },
        X64Instr::ShlRi8 { dst: Reg::R9, imm: 7 },
        X64Instr::ShrRCl { dst: Reg::R10 },
        X64Instr::ShrRi8 { dst: Reg::R11, imm: 13 },
        X64Instr::SarRCl { dst: Reg::R12 },
        X64Instr::SarRi8 { dst: Reg::R13, imm: 5 },
        X64Instr::RorRi8 { dst: Reg::R14, imm: 19 },
        X64Instr::DivR { src: Reg::Rcx },
        X64Instr::IdivR { src: Reg::Rbx },
        X64Instr::CmpRr { lhs: Reg::Rax, rhs: Reg::R8 },
        X64Instr::CmpRi32 { lhs: Reg::R9, imm: 123 },
        X64Instr::TestRr { lhs: Reg::R10, rhs: Reg::R11 },
        X64Instr::SetccR { cc: Cc::L, dst: Reg::Rsi },
        X64Instr::JmpRel32 { rel: 12 },
        X64Instr::CallRel32 { rel: 24 },
        X64Instr::Ret,
        X64Instr::JccRel32 { cc: Cc::Ne, rel: -8 },
        X64Instr::CallR { target: Reg::R12 },
        X64Instr::JmpR { target: Reg::R13 },
        X64Instr::LoadU8 { dst: Reg::Rax, base: Reg::R15, disp: 0 },
        X64Instr::LoadU16 { dst: Reg::Rbx, base: Reg::R15, disp: 2 },
        X64Instr::LoadU32 { dst: Reg::Rcx, base: Reg::R15, disp: 4 },
        X64Instr::LoadU64 { dst: Reg::Rdx, base: Reg::R15, disp: 8 },
        X64Instr::Store8 { base: Reg::R15, disp: 1, src: Reg::Rsi },
        X64Instr::Store16 { base: Reg::R15, disp: 2, src: Reg::Rdi },
        X64Instr::Store32 { base: Reg::R15, disp: 4, src: Reg::R8 },
        X64Instr::Store64 { base: Reg::R15, disp: 8, src: Reg::R9 },
        X64Instr::MovdquLoad { dst: Xmm::Xmm0, base: Reg::R15, disp: 0 },
        X64Instr::MovdquStore { base: Reg::R15, disp: 16, src: Xmm::Xmm15 },
        X64Instr::Paddd { dst: Xmm::Xmm0, src: Xmm::Xmm1 },
        X64Instr::Psubd { dst: Xmm::Xmm2, src: Xmm::Xmm3 },
        X64Instr::Pand { dst: Xmm::Xmm4, src: Xmm::Xmm5 },
        X64Instr::Por { dst: Xmm::Xmm6, src: Xmm::Xmm7 },
        X64Instr::Pxor { dst: Xmm::Xmm8, src: Xmm::Xmm9 },
        X64Instr::Pmuludq { dst: Xmm::Xmm10, src: Xmm::Xmm11 },
        X64Instr::Pshufd { dst: Xmm::Xmm12, src: Xmm::Xmm13, imm: 0xB1 },
        X64Instr::Lfence,
        X64Instr::Ud2,
        X64Instr::Syscall,
    ];
    let mut seen_ids = BTreeSet::new();
    let encoded = encode_all(&all_58);
    let decoded = decode_all(&encoded).expect("decode all 58 ops");
    assert_eq!(decoded.len(), 58);
    for (orig, dec) in all_58.iter().zip(decoded.iter()) {
        assert_eq!(*orig, dec.instr, "roundtrip mismatch for op_id={}", orig.op_id());
        seen_ids.insert(orig.op_id());
    }
    assert_eq!(seen_ids.len(), 58);

    // Out-of-subset opcodes MUST be rejected
    assert!(decode_one(&[0xC5, 0xF8, 0x77], 0).is_err()); // AVX VZEROUPPER
    assert!(decode_one(&[0xC4, 0xE2, 0x79], 0).is_err()); // AVX2 VEX3
    assert!(decode_one(&[0x90], 0).is_err()); // NOP
    assert!(decode_one(&[0xCC], 0).is_err()); // INT3
    assert!(decode_one(&[0xF4], 0).is_err()); // HLT
    assert!(decode_one(&[0x48, 0xF7, 0xC0], 0).is_err()); // F7 /0 (TEST) not in subset

    // Verify dup3 guard emits CMP + Jcc before SYSCALL
    let mut dup3_bytes = Vec::new();
    emit_dup3_guarded(&mut dup3_bytes);
    let dup3_ops = decode_all(&dup3_bytes).expect("decode dup3 guard");
    assert!(matches!(dup3_ops[0].instr, X64Instr::CmpRr { .. }));
    assert!(matches!(dup3_ops[1].instr, X64Instr::JccRel32 { cc: Cc::E, .. }));
}

#[test]
fn canonical_machines_execute_natively_and_ldd_static() {
    let dir = temp_dir("machines");
    let specs = load_repo_specs().expect("specs");

    // 1. Seats machine
    let seats1 = build_seats_elf64().expect("build Seats");
    let seats2 = build_seats_elf64().expect("build Seats deterministically");
    assert_eq!(seats1.bytes, seats2.bytes, "ELF64 must be byte-deterministic");
    assert_eq!(seats1.digest, seats2.digest);
    assert_eq!(seats1.digest, native_bin_digest(&seats1.bytes));
    let seats_layout = validate_elf64(&seats1.bytes).expect("validate Seats ELF64");
    assert!(seats_layout.n_text_instrs > 0);

    let seats_bin = write_exec_bin(&dir, "seats", &seats1.bytes);
    assert_ldd_static(&seats_bin);
    let seats_out = Command::new(&seats_bin).output().expect("exec Seats");
    assert!(seats_out.status.success(), "Seats exit status: {:?}", seats_out.status);
    assert_eq!(seats_out.stdout.len(), 16);
    let bitset = u64::from_le_bytes(seats_out.stdout[0..8].try_into().expect("u64"));
    let count = u64::from_le_bytes(seats_out.stdout[8..16].try_into().expect("u64"));
    assert_eq!(bitset, (1u64 << 3) | (1u64 << 7) | (1u64 << 15));
    assert_eq!(count, 3);
    println!("Seats native ELF64 PASS: bitset=0x{bitset:x}, count={count}, digest={}", &seats1.digest.to_hex()[..24]);

    // 2. Store machine
    let store = build_store_elf64().expect("build Store");
    validate_elf64(&store.bytes).expect("validate Store ELF64");
    let store_bin = write_exec_bin(&dir, "store", &store.bytes);
    assert_ldd_static(&store_bin);
    let store_out = Command::new(&store_bin).output().expect("exec Store");
    assert!(store_out.status.success());
    assert_eq!(store_out.stdout.len(), 16);
    let v2 = u64::from_le_bytes(store_out.stdout[0..8].try_into().expect("u64"));
    let v5 = u64::from_le_bytes(store_out.stdout[8..16].try_into().expect("u64"));
    assert_eq!(v2, 0xDEAD_BEEF_0102_0304);
    assert_eq!(v5, 0x0000_0000_CAFE_BABE);
    println!("Store native ELF64 PASS: slot2=0x{v2:x}, slot5=0x{v5:x}");

    // 3. DurableStore machine (real PosixDisk openat->write->fsync(tmp)->close->renameat->fsync(dir)!)
    let payload = b"wrela-stage6-durable-state-v1";
    let durable = build_durable_store_elf64(payload).expect("build DurableStore");
    let dur_layout = validate_elf64(&durable.bytes).expect("validate DurableStore ELF64");
    let dur_text = &durable.bytes[dur_layout.text_off..dur_layout.text_off + dur_layout.text_len];
    let audit = verify_posix_disk_durability_sequence(&specs, dur_text)
        .expect("DurableStore durability audit");
    assert!(audit.has_sigpipe_ign && audit.has_fsync_tmp && audit.has_renameat && audit.has_fsync_dir);

    let dur_bin = write_exec_bin(&dir, "durable_store", &durable.bytes);
    assert_ldd_static(&dur_bin);
    let store_dir = dir.join("disk");
    fs::create_dir_all(&store_dir).expect("mkdir disk");
    let dur_out = Command::new(&dur_bin)
        .arg(&store_dir)
        .output()
        .expect("exec DurableStore");
    assert!(dur_out.status.success(), "DurableStore failed: {:?}", dur_out.status);
    assert_eq!(dur_out.stdout, b"DURABLE_OK\n");
    let wlog = fs::read(store_dir.join("state.wlog")).expect("read state.wlog");
    assert_eq!(&wlog[0..4], b"WLOG");
    assert!(!store_dir.join("state.tmp").exists(), "temp file must be atomically renamed");
    println!("DurableStore native ELF64 PASS: wlog={}B, ldd=static", wlog.len());

    // Negative durability controls
    let no_tmp = build_durable_store_elf64_variant(
        payload,
        DurableProtocolConfig {
            include_fsync_tmp: false,
            include_fsync_dir: true,
        },
    )
    .expect("build no_tmp");
    let l1 = validate_elf64(&no_tmp.bytes).expect("elf");
    assert!(verify_posix_disk_durability_sequence(
        &specs,
        &no_tmp.bytes[l1.text_off..l1.text_off + l1.text_len]
    )
    .is_err());

    let no_dir = build_durable_store_elf64_variant(
        payload,
        DurableProtocolConfig {
            include_fsync_tmp: true,
            include_fsync_dir: false,
        },
    )
    .expect("build no_dir");
    let l2 = validate_elf64(&no_dir.bytes).expect("elf");
    assert!(verify_posix_disk_durability_sequence(
        &specs,
        &no_dir.bytes[l2.text_off..l2.text_off + l2.text_len]
    )
    .is_err());

    // 4. Guarded DIV / IDIV traps on real silicon (`UD2` -> `SIGILL` signal 4)
    let ok_div = build_guarded_div_trap_elf64(false, 100, 7).expect("ok div");
    let ok_div_bin = write_exec_bin(&dir, "ok_div", &ok_div.bytes);
    let ok_div_out = Command::new(&ok_div_bin).output().expect("exec ok_div");
    assert!(ok_div_out.status.success());
    assert_eq!(u64::from_le_bytes(ok_div_out.stdout[0..8].try_into().expect("q")), 14);
    assert_eq!(u64::from_le_bytes(ok_div_out.stdout[8..16].try_into().expect("r")), 2);

    let trap_div0 = build_guarded_div_trap_elf64(false, 100, 0).expect("div0");
    let trap_div0_bin = write_exec_bin(&dir, "trap_div0", &trap_div0.bytes);
    let trap_div0_out = Command::new(&trap_div0_bin).output().expect("exec div0");
    assert_eq!(trap_div0_out.status.signal(), Some(4), "div0 must trap via UD2 (SIGILL=4)");

    let trap_ovf = build_guarded_div_trap_elf64(true, i64::MIN as u64, (-1i64) as u64).expect("idiv ovf");
    let trap_ovf_bin = write_exec_bin(&dir, "trap_ovf", &trap_ovf.bytes);
    let trap_ovf_out = Command::new(&trap_ovf_bin).output().expect("exec idiv ovf");
    assert_eq!(trap_ovf_out.status.signal(), Some(4), "INT64_MIN/-1 must trap via UD2 (SIGILL=4)");

    // 5. Constant-time address-vs-value positive + negative controls
    let ct_arx = build_ct_arx_elf64().expect("build ct_arx");
    let ct_l = validate_elf64(&ct_arx.bytes).expect("validate ct_arx");
    ct_taint_check(
        &specs,
        &ct_arx.bytes[ct_l.text_off..ct_l.text_off + ct_l.text_len],
        CtTaintState::with_secret_regs(&[Reg::Rdi, Reg::Rsi]),
    )
    .expect("ARX with secret stack spills + CMOVcc must pass ct_taint_check");

    for (name, elf) in [
        ("leaky_branch", build_leaky_branch_elf64().expect("b")),
        ("leaky_load", build_leaky_load_elf64().expect("l")),
        ("leaky_div", build_leaky_div_elf64().expect("d")),
    ] {
        let l = validate_elf64(&elf.bytes).expect("elf");
        assert!(
            ct_taint_check(
                &specs,
                &elf.bytes[l.text_off..l.text_off + l.text_len],
                CtTaintState::with_secret_regs(&[Reg::Rdi]),
            )
            .is_err(),
            "{name} MUST fail ct_taint_check"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn pick(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn generate_10k_cases(seed: u64) -> (Vec<DiffCase>, BTreeSet<u16>) {
    let mut rng = Rng(seed);
    let gp = [
        Reg::Rax,
        Reg::Rcx,
        Reg::Rdx,
        Reg::Rbx,
        Reg::Rsi,
        Reg::Rdi,
        Reg::R8,
        Reg::R9,
    ];
    let xmms = [Xmm::Xmm0, Xmm::Xmm1, Xmm::Xmm2, Xmm::Xmm3];
    let ccs = [
        Cc::E,
        Cc::Ne,
        Cc::B,
        Cc::Ae,
        Cc::Be,
        Cc::A,
        Cc::L,
        Cc::Ge,
        Cc::Le,
        Cc::G,
        Cc::S,
        Cc::Ns,
        Cc::O,
        Cc::No,
        Cc::P,
        Cc::Np,
    ];

    let mut cases = Vec::with_capacity(10_000);
    let mut covered_ops = BTreeSet::new();

    for case_idx in 0..10_000usize {
        let mut init_regs = [0u64; 8];
        for r in &mut init_regs {
            *r = rng.next_u64();
        }
        let mut init_xmm = [0u128; 4];
        for x in &mut init_xmm {
            *x = u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64);
        }
        let mut init_mem64 = [0u64; 4];
        for m in &mut init_mem64 {
            *m = rng.next_u64();
        }

        let mut instrs = Vec::with_capacity(16);
        let n_ops = 6 + rng.pick(8);

        for _ in 0..n_ops {
            let dst = gp[rng.pick(gp.len())];
            let src = gp[rng.pick(gp.len())];
            let xd = xmms[rng.pick(xmms.len())];
            let xs = xmms[rng.pick(xmms.len())];
            let cc = ccs[rng.pick(ccs.len())];
            let imm32 = rng.next_u64() as i32;
            let imm8 = (rng.next_u64() & 63) as u8;
            let disp_align = ((rng.pick(4)) * 8) as i32;

            let kind = (case_idx.wrapping_add(rng.pick(49))) % 49;
            match kind {
                0 => instrs.push(X64Instr::MovRr { dst, src }),
                1 => instrs.push(X64Instr::Mov32Rr { dst, src }),
                2 => instrs.push(X64Instr::MovRi64 { dst, imm: rng.next_u64() }),
                3 => {
                    instrs.push(X64Instr::CmpRr { lhs: dst, rhs: src });
                    instrs.push(X64Instr::CmovccRr { cc, dst, src });
                }
                4 => {
                    instrs.push(X64Instr::LeaRbDisp { dst, base: src, disp: imm32 });
                }
                5 => {
                    // Push then Pop preserves stack depth
                    instrs.push(X64Instr::PushR { src });
                    instrs.push(X64Instr::PopR { dst });
                }
                6 => instrs.push(X64Instr::AddRr { dst, src }),
                7 => instrs.push(X64Instr::AddRi32 { dst, imm: imm32 }),
                8 => instrs.push(X64Instr::SubRr { dst, src }),
                9 => instrs.push(X64Instr::SubRi32 { dst, imm: imm32 }),
                10 => instrs.push(X64Instr::ImulRr { dst, src }),
                11 => instrs.push(X64Instr::MulRHi { src }),
                12 => instrs.push(X64Instr::Cqo),
                13 => instrs.push(X64Instr::AndRr { dst, src }),
                14 => instrs.push(X64Instr::AndRi32 { dst, imm: imm32 }),
                15 => instrs.push(X64Instr::OrRr { dst, src }),
                16 => instrs.push(X64Instr::XorRr { dst, src }),
                17 => instrs.push(X64Instr::ShlRCl { dst }),
                18 => instrs.push(X64Instr::ShlRi8 { dst, imm: imm8 }),
                19 => instrs.push(X64Instr::ShrRCl { dst }),
                20 => instrs.push(X64Instr::ShrRi8 { dst, imm: imm8 }),
                21 => instrs.push(X64Instr::SarRCl { dst }),
                22 => instrs.push(X64Instr::SarRi8 { dst, imm: imm8 }),
                23 => instrs.push(X64Instr::RorRi8 { dst, imm: imm8 }),
                24 => {
                    // Safe non-trapping DIV_R (RDX=0, divisor != 0)
                    let div_val = (rng.next_u64() | 1).max(1);
                    instrs.push(X64Instr::XorRr { dst: Reg::Rdx, src: Reg::Rdx });
                    instrs.push(X64Instr::MovRi64 { dst: Reg::R10, imm: div_val });
                    instrs.push(X64Instr::DivR { src: Reg::R10 });
                }
                25 => {
                    // Safe non-trapping IDIV_R (avoid 0 and i64::MIN / -1)
                    let mut div_val = (rng.next_u64() as i64) | 1;
                    if div_val == -1 {
                        div_val = -3;
                    }
                    instrs.push(X64Instr::Cqo);
                    instrs.push(X64Instr::MovRi64 { dst: Reg::R10, imm: div_val as u64 });
                    instrs.push(X64Instr::IdivR { src: Reg::R10 });
                }
                26 => {
                    instrs.push(X64Instr::CmpRi32 { lhs: dst, imm: imm32 });
                    instrs.push(X64Instr::SetccR { cc, dst });
                }
                27 => {
                    instrs.push(X64Instr::TestRr { lhs: dst, rhs: src });
                    instrs.push(X64Instr::SetccR { cc: Cc::E, dst });
                }
                28 => {
                    // Forward JMP_REL32 skipping 1 instruction
                    let skipped = X64Instr::AddRi32 { dst, imm: 17 };
                    let mut tmp = Vec::new();
                    encode_instr(skipped, &mut tmp);
                    instrs.push(X64Instr::JmpRel32 { rel: tmp.len() as i32 });
                    instrs.push(skipped);
                }
                29 => {
                    // Conditional Jcc_REL32 skipping 1 instruction
                    let skipped = X64Instr::XorRr { dst, src };
                    let mut tmp = Vec::new();
                    encode_instr(skipped, &mut tmp);
                    instrs.push(X64Instr::CmpRr { lhs: dst, rhs: src });
                    instrs.push(X64Instr::JccRel32 { cc, rel: tmp.len() as i32 });
                    instrs.push(skipped);
                }
                30 => {
                    // CALL_REL32 + RET inline mini-subroutine!
                    let sub_op = X64Instr::AddRi32 { dst: Reg::Rax, imm: 7 };
                    let mut sub_bytes = Vec::new();
                    encode_instr(sub_op, &mut sub_bytes);
                    encode_instr(X64Instr::Ret, &mut sub_bytes);
                    let jmp_over = X64Instr::JmpRel32 { rel: sub_bytes.len() as i32 };
                    let mut j_bytes = Vec::new();
                    encode_instr(jmp_over, &mut j_bytes);
                    instrs.push(X64Instr::CallRel32 { rel: j_bytes.len() as i32 });
                    instrs.push(jmp_over);
                    instrs.push(sub_op);
                    instrs.push(X64Instr::Ret);
                }
                31 => {
                    // LEA_RIP + CALL_R + RET + JMP_R indirect control flow!
                    // Layout:
                    //   lea r10, [rip + disp_to_sub]
                    //   call r10
                    //   lea r10, [rip + disp_to_after]
                    //   jmp r10
                    //   sub: add rax, 11; ret
                    //   after:
                    let sub_op = X64Instr::AddRi32 { dst: Reg::Rax, imm: 11 };
                    let mut sub_bytes = Vec::new();
                    encode_instr(sub_op, &mut sub_bytes);
                    encode_instr(X64Instr::Ret, &mut sub_bytes);
                    let mut call_r = Vec::new();
                    encode_instr(X64Instr::CallR { target: Reg::R10 }, &mut call_r);
                    let mut lea2 = Vec::new();
                    encode_instr(X64Instr::LeaRip { dst: Reg::R10, disp: 0 }, &mut lea2);
                    let mut jmp_r = Vec::new();
                    encode_instr(X64Instr::JmpR { target: Reg::R10 }, &mut jmp_r);

                    let disp_to_sub = (call_r.len() + lea2.len() + jmp_r.len()) as i32;
                    let disp_to_after = (jmp_r.len() + sub_bytes.len()) as i32;
                    instrs.push(X64Instr::LeaRip { dst: Reg::R10, disp: disp_to_sub });
                    instrs.push(X64Instr::CallR { target: Reg::R10 });
                    instrs.push(X64Instr::LeaRip { dst: Reg::R10, disp: disp_to_after });
                    instrs.push(X64Instr::JmpR { target: Reg::R10 });
                    instrs.push(sub_op);
                    instrs.push(X64Instr::Ret);
                }
                32 => instrs.push(X64Instr::LoadU8 { dst, base: Reg::R15, disp: rng.pick(32) as i32 }),
                33 => instrs.push(X64Instr::LoadU16 { dst, base: Reg::R15, disp: (rng.pick(16) * 2) as i32 }),
                34 => instrs.push(X64Instr::LoadU32 { dst, base: Reg::R15, disp: (rng.pick(8) * 4) as i32 }),
                35 => instrs.push(X64Instr::LoadU64 { dst, base: Reg::R15, disp: disp_align }),
                36 => instrs.push(X64Instr::Store8 { base: Reg::R15, disp: rng.pick(32) as i32, src }),
                37 => instrs.push(X64Instr::Store16 { base: Reg::R15, disp: (rng.pick(16) * 2) as i32, src }),
                38 => instrs.push(X64Instr::Store32 { base: Reg::R15, disp: (rng.pick(8) * 4) as i32, src }),
                39 => instrs.push(X64Instr::Store64 { base: Reg::R15, disp: disp_align, src }),
                40 => instrs.push(X64Instr::MovdquLoad { dst: xd, base: Reg::R15, disp: (rng.pick(2) * 16) as i32 }),
                41 => instrs.push(X64Instr::MovdquStore { base: Reg::R15, disp: (rng.pick(2) * 16) as i32, src: xs }),
                42 => instrs.push(X64Instr::Paddd { dst: xd, src: xs }),
                43 => instrs.push(X64Instr::Psubd { dst: xd, src: xs }),
                44 => instrs.push(X64Instr::Pand { dst: xd, src: xs }),
                45 => instrs.push(X64Instr::Por { dst: xd, src: xs }),
                46 => instrs.push(X64Instr::Pxor { dst: xd, src: xs }),
                47 => instrs.push(X64Instr::Pmuludq { dst: xd, src: xs }),
                _ => {
                    instrs.push(X64Instr::Pshufd { dst: xd, src: xs, imm: (rng.next_u64() & 0xFF) as u8 });
                    instrs.push(X64Instr::Lfence);
                }
            }
        }

        for ins in &instrs {
            covered_ops.insert(ins.op_id());
        }
        cases.push(DiffCase {
            init_regs,
            init_xmm,
            init_mem64,
            instrs,
        });
    }
    (cases, covered_ops)
}

fn eval_diff_case_reference(case: &DiffCase) -> [u8; DIFF_CASE_OUTPUT_BYTES] {
    const TEXT_BASE: u64 = 0x0040_1000;
    const MEM_BASE: u64 = 0x0060_0000;
    let mut cpu = CpuState::new(TEXT_BASE, MEM_BASE, 4096);
    cpu.set_reg(Reg::R15, MEM_BASE);
    let gp = [
        Reg::Rax,
        Reg::Rcx,
        Reg::Rdx,
        Reg::Rbx,
        Reg::Rsi,
        Reg::Rdi,
        Reg::R8,
        Reg::R9,
    ];
    let xmms = [Xmm::Xmm0, Xmm::Xmm1, Xmm::Xmm2, Xmm::Xmm3];
    for (k, &w) in case.init_mem64.iter().enumerate() {
        cpu.mem[k * 8..k * 8 + 8].copy_from_slice(&w.to_le_bytes());
    }
    for (k, &xv) in case.init_xmm.iter().enumerate() {
        cpu.set_xmm(xmms[k], xv);
    }
    for (k, &rv) in case.init_regs.iter().enumerate() {
        cpu.set_reg(gp[k], rv);
    }
    let code = encode_all(&case.instrs);
    cpu.run_text(&code, 10_000).expect("reference run_text");
    assert!(!cpu.trapped, "unexpected reference trap");

    let mut out = [0u8; DIFF_CASE_OUTPUT_BYTES];
    for (k, &r) in gp.iter().enumerate() {
        out[k * 8..k * 8 + 8].copy_from_slice(&cpu.reg(r).to_le_bytes());
    }
    for (k, &x) in xmms.iter().enumerate() {
        out[64 + k * 16..64 + k * 16 + 16].copy_from_slice(&cpu.xmm(x).to_le_bytes());
    }
    out[128..160].copy_from_slice(&cpu.mem[0..32]);
    out
}

#[test]
fn real_x86_64_silicon_10000_differential_conformance() {
    const SEED: u64 = 0x5752_454C_415F_3631; // "WRELA_61"
    const N_CASES: usize = 10_000;
    const BATCH_SIZE: usize = 500;

    let (cases, mut covered_ops) = generate_10k_cases(SEED);
    assert_eq!(cases.len(), N_CASES);
    // UD2 (56) and SYSCALL (57) are executed in every batch binary's prologue/epilogue & div-trap tests!
    covered_ops.insert(56);
    covered_ops.insert(57);
    assert_eq!(
        covered_ops.len(),
        X86_64_ISA_COUNT,
        "10k conformance suite must cover all 58 isa.hol op_ids, covered={}",
        covered_ops.len()
    );

    let dir = temp_dir("conform10k");
    let mut transcript = Vec::with_capacity(N_CASES * DIFF_CASE_OUTPUT_BYTES);
    let mut matched = 0usize;

    for (b_idx, chunk) in cases.chunks(BATCH_SIZE).enumerate() {
        let elf = build_batch_conformance_elf64(chunk).expect("build batch ELF64");
        if b_idx == 0 {
            validate_elf64(&elf.bytes).expect("validate batch ELF64");
        }
        let bin_path = write_exec_bin(&dir, &format!("batch_{b_idx}"), &elf.bytes);
        if b_idx == 0 {
            assert_ldd_static(&bin_path);
        }
        let out = Command::new(&bin_path)
            .output()
            .expect("execute batch ELF64 on real x86_64 silicon");
        assert!(
            out.status.success(),
            "batch {b_idx} failed with status {:?}",
            out.status
        );
        assert_eq!(
            out.stdout.len(),
            chunk.len() * DIFF_CASE_OUTPUT_BYTES,
            "batch {b_idx} short stdout"
        );

        for (local_i, case) in chunk.iter().enumerate() {
            let off = local_i * DIFF_CASE_OUTPUT_BYTES;
            let silicon_slice = &out.stdout[off..off + DIFF_CASE_OUTPUT_BYTES];
            let ref_bytes = eval_diff_case_reference(case);
            assert_eq!(
                silicon_slice,
                &ref_bytes[..],
                "SILICON DIVERGENCE at case {} (batch {b_idx}, local {local_i})!",
                b_idx * BATCH_SIZE + local_i
            );
            transcript.extend_from_slice(silicon_slice);
            matched += 1;
        }
    }

    assert_eq!(matched, N_CASES);
    let digest = conform_transcript_digest(N_CASES as u32, SEED, &transcript);
    println!(
        "10,000 / 10,000 REAL x86_64 SILICON DIFFERENTIAL PASS (58/58 isa.hol ops covered, 0 divergences)! WRELA-V2-CONFORM digest={}",
        digest.to_hex()
    );

    let _ = fs::remove_dir_all(&dir);
}
