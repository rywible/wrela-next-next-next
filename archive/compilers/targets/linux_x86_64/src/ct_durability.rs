//! Lock 3 §2.4 `ct_taint_check` address-vs-value constant-time analyzer (grounded in
//! `specs/targets/linux_x86_64/isa.hol` `role_flags` and `is_constant_time`) and
//! `PosixDisk` durability syscall sequence verifier (`openat -> write -> fsync(tmp) ->
//! close -> renameat -> fsync(dir)`).

use std::collections::BTreeMap;

use crate::isa::{decode_all, nr, DecodedInstr, Reg, X64Instr};
use crate::spec::{
    X86_64Specs, RF_IS_COND_BRANCH, RF_IS_INDIRECT_CF, RF_IS_MEM, RF_IS_SYSCALL, RF_IS_TRAP,
    RF_IS_VARLAT, RF_READS_FLAGS,
};
use crate::TargetError;

/// Two-point secrecy lattice (`Public = 0`, `Secret = 1`, Lock 3 §2.4).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Label {
    Public = 0,
    Secret = 1,
}

impl Label {
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Public, Self::Public) => Self::Public,
            _ => Self::Secret,
        }
    }

    pub const fn is_secret(self) -> bool {
        matches!(self, Self::Secret)
    }
}

/// Abstract taint state for `ct_taint_check` address-vs-value fixpoint analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtTaintState {
    pub regs: [Label; 16],
    pub xmm: [Label; 16],
    pub flags: Label,
    /// Fixed public-offset stack slots (`[RSP + disp]`): per-slot label.
    pub stack_slots: BTreeMap<i32, Label>,
    /// Conservative heap-region taint (Lock 3 §2.4 anti-laundering rule).
    pub heap_taint: Label,
}

impl Default for CtTaintState {
    fn default() -> Self {
        Self {
            regs: [Label::Public; 16],
            xmm: [Label::Public; 16],
            flags: Label::Public,
            stack_slots: BTreeMap::new(),
            heap_taint: Label::Public,
        }
    }
}

impl CtTaintState {
    pub fn with_secret_regs(secret_regs: &[Reg]) -> Self {
        let mut st = Self::default();
        for &r in secret_regs {
            st.regs[r.idx() as usize] = Label::Secret;
        }
        st
    }

    pub fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for i in 0..16 {
            let j = self.regs[i].join(other.regs[i]);
            if j != self.regs[i] {
                self.regs[i] = j;
                changed = true;
            }
            let xj = self.xmm[i].join(other.xmm[i]);
            if xj != self.xmm[i] {
                self.xmm[i] = xj;
                changed = true;
            }
        }
        let fj = self.flags.join(other.flags);
        if fj != self.flags {
            self.flags = fj;
            changed = true;
        }
        let hj = self.heap_taint.join(other.heap_taint);
        if hj != self.heap_taint {
            self.heap_taint = hj;
            changed = true;
        }
        for (&slot, &lbl) in &other.stack_slots {
            let entry = self.stack_slots.entry(slot).or_insert(Label::Public);
            let sj = entry.join(lbl);
            if sj != *entry {
                *entry = sj;
                changed = true;
            }
        }
        changed
    }

    /// Encodes the 16-bit register taint mask (`bit r = 1` iff `regs[r] == Secret`)
    /// plus `bit 16 = flags`, `bit 17 = heap_taint`.
    pub fn to_mask(&self) -> u32 {
        let mut m = 0u32;
        for (i, lbl) in self.regs.iter().enumerate() {
            if lbl.is_secret() {
                m |= 1u32 << i;
            }
        }
        if self.flags.is_secret() {
            m |= 1u32 << 16;
        }
        if self.heap_taint.is_secret() {
            m |= 1u32 << 17;
        }
        m
    }
}

/// Runs the Lock 3 §2.4 `ct_taint_check` address-vs-value fixpoint over `.text` bytes,
/// querying `role_flags` and `is_constant_time` directly from parsed `isa.hol`.
///
/// - Permits `PUSH`/`POP`/`LOAD`/`STORE` with `Public` base address and `Secret` value
///   (stack spills `[RSP+off]`).
/// - Resets `dst = Public` on self-zeroing `XOR_RR r, r` / `SUB_RR r, r`.
/// - Rejects secret `Jcc`, secret-indexed `LOAD`/`STORE`/`MOVDQU`, secret `DIV`/`IDIV`,
///   and secret indirect `CALL_R`/`JMP_R`.
pub fn ct_taint_check(
    specs: &X86_64Specs,
    text: &[u8],
    init: CtTaintState,
) -> Result<Vec<(usize, u32)>, TargetError> {
    let decoded = decode_all(text)?;
    let mut offset_to_idx = BTreeMap::new();
    for (i, d) in decoded.iter().enumerate() {
        offset_to_idx.insert(d.offset, i);
    }

    let n = decoded.len();
    if n == 0 {
        return Ok(Vec::new());
    }
    let mut states: Vec<Option<CtTaintState>> = vec![None; n];
    states[0] = Some(init);
    let mut worklist = vec![0usize];
    let mut iters = 0usize;
    let max_iters = n.saturating_mul(32).max(64);

    while let Some(idx) = worklist.pop() {
        iters += 1;
        if iters > max_iters {
            return Err(TargetError::CtViolation {
                pc: decoded[idx].offset,
                reason: "ct_taint_check fixpoint did not converge".to_string(),
            });
        }
        let Some(cur) = states[idx].clone() else {
            continue;
        };
        let dec = decoded[idx];
        let row = specs.isa_row(dec.instr.op_id()).ok_or_else(|| {
            TargetError::Spec(format!("missing isa.hol row for op_id={}", dec.instr.op_id()))
        })?;

        let next = step_ct_instr(dec, row.role_flags, row.is_constant_time, &cur)?;

        let mut succs = Vec::new();
        match dec.instr {
            X64Instr::Ret | X64Instr::Ud2 => {}
            X64Instr::JmpRel32 { rel } => {
                let tgt = (dec.offset as i64) + (dec.len as i64) + i64::from(rel);
                if let Some(&tidx) = usize::try_from(tgt).ok().and_then(|u| offset_to_idx.get(&u)) {
                    succs.push(tidx);
                }
            }
            X64Instr::JccRel32 { rel, .. } => {
                if idx + 1 < n {
                    succs.push(idx + 1);
                }
                let tgt = (dec.offset as i64) + (dec.len as i64) + i64::from(rel);
                if let Some(&tidx) = usize::try_from(tgt).ok().and_then(|u| offset_to_idx.get(&u)) {
                    succs.push(tidx);
                }
            }
            _ => {
                if idx + 1 < n {
                    succs.push(idx + 1);
                }
            }
        }

        for sidx in succs {
            match &mut states[sidx] {
                None => {
                    states[sidx] = Some(next.clone());
                    worklist.push(sidx);
                }
                Some(existing) => {
                    if existing.join_from(&next) {
                        worklist.push(sidx);
                    }
                }
            }
        }
    }

    let mut summary = Vec::with_capacity(n);
    for (i, st) in states.iter().enumerate() {
        let mask = st.as_ref().map(CtTaintState::to_mask).unwrap_or(0);
        summary.push((decoded[i].offset, mask));
    }
    Ok(summary)
}

fn step_ct_instr(
    dec: DecodedInstr,
    role_flags: u8,
    is_ct: bool,
    cur: &CtTaintState,
) -> Result<CtTaintState, TargetError> {
    let mut next = cur.clone();
    let pc = dec.offset;

    // Cross-check isa.hol role_flags invariant (Lock 3 Rule 3.2).
    if is_ct && (role_flags & 0x3F) != 0 {
        return Err(TargetError::CtViolation {
            pc,
            reason: format!("isa.hol metadata violated Rule 3.2 (role=0x{role_flags:02x})"),
        });
    }

    // Check flags requirement for conditional branches (Jcc)
    if (role_flags & RF_IS_COND_BRANCH) != 0 && (role_flags & RF_READS_FLAGS) != 0 {
        if cur.flags.is_secret() {
            return Err(TargetError::CtViolation {
                pc,
                reason: "secret-dependent conditional branch (Jcc)".to_string(),
            });
        }
        return Ok(next);
    }

    match dec.instr {
        X64Instr::MovRr { dst, src } | X64Instr::Mov32Rr { dst, src } => {
            next.regs[dst.idx() as usize] = cur.regs[src.idx() as usize];
        }
        X64Instr::MovRi64 { dst, .. } | X64Instr::LeaRip { dst, .. } => {
            next.regs[dst.idx() as usize] = Label::Public;
        }
        X64Instr::CmovccRr { dst, src, .. } => {
            // Constant-time branchless select! Joins flags, dst, and src.
            let lbl = cur.flags.join(cur.regs[dst.idx() as usize]).join(cur.regs[src.idx() as usize]);
            next.regs[dst.idx() as usize] = lbl;
        }
        X64Instr::LeaRbDisp { dst, base, .. } => {
            next.regs[dst.idx() as usize] = cur.regs[base.idx() as usize];
        }
        X64Instr::PushR { src } => {
            if (role_flags & RF_IS_MEM) != 0 && cur.regs[Reg::Rsp.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret RSP on PUSH_R".to_string(),
                });
            }
            // Value may be secret (stack spill allowed!).
            let val_lbl = cur.regs[src.idx() as usize];
            next.heap_taint = next.heap_taint.join(val_lbl);
        }
        X64Instr::PopR { dst } => {
            if (role_flags & RF_IS_MEM) != 0 && cur.regs[Reg::Rsp.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret RSP on POP_R".to_string(),
                });
            }
            next.regs[dst.idx() as usize] = cur.heap_taint;
        }
        X64Instr::SubRr { dst, src } | X64Instr::XorRr { dst, src } => {
            if dst == src {
                // Lock 3 §2.4 self-zeroing exception resets dst_label := Public!
                next.regs[dst.idx() as usize] = Label::Public;
                next.flags = Label::Public;
            } else {
                let lbl = cur.regs[dst.idx() as usize].join(cur.regs[src.idx() as usize]);
                next.regs[dst.idx() as usize] = lbl;
                next.flags = lbl;
            }
        }
        X64Instr::AddRr { dst, src }
        | X64Instr::ImulRr { dst, src }
        | X64Instr::AndRr { dst, src }
        | X64Instr::OrRr { dst, src } => {
            let lbl = cur.regs[dst.idx() as usize].join(cur.regs[src.idx() as usize]);
            next.regs[dst.idx() as usize] = lbl;
            next.flags = lbl;
        }
        X64Instr::AddRi32 { dst, .. }
        | X64Instr::SubRi32 { dst, .. }
        | X64Instr::AndRi32 { dst, .. }
        | X64Instr::ShlRi8 { dst, .. }
        | X64Instr::ShrRi8 { dst, .. }
        | X64Instr::SarRi8 { dst, .. }
        | X64Instr::RorRi8 { dst, .. } => {
            let lbl = cur.regs[dst.idx() as usize];
            next.regs[dst.idx() as usize] = lbl;
            next.flags = lbl;
        }
        X64Instr::ShlRCl { dst } | X64Instr::ShrRCl { dst } | X64Instr::SarRCl { dst } => {
            let lbl = cur.regs[dst.idx() as usize].join(cur.regs[Reg::Rcx.idx() as usize]);
            next.regs[dst.idx() as usize] = lbl;
            next.flags = lbl;
        }
        X64Instr::MulRHi { src } => {
            let lbl = cur.regs[Reg::Rax.idx() as usize].join(cur.regs[src.idx() as usize]);
            next.regs[Reg::Rax.idx() as usize] = lbl;
            next.regs[Reg::Rdx.idx() as usize] = lbl;
            next.flags = lbl;
        }
        X64Instr::Cqo => {
            next.regs[Reg::Rdx.idx() as usize] = cur.regs[Reg::Rax.idx() as usize];
        }
        X64Instr::DivR { src } | X64Instr::IdivR { src } => {
            if (role_flags & RF_IS_VARLAT) != 0
                && (cur.regs[src.idx() as usize].is_secret()
                    || cur.regs[Reg::Rax.idx() as usize].is_secret()
                    || cur.regs[Reg::Rdx.idx() as usize].is_secret())
            {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret operand in variable-latency DIV/IDIV".to_string(),
                });
            }
            next.regs[Reg::Rax.idx() as usize] = Label::Public;
            next.regs[Reg::Rdx.idx() as usize] = Label::Public;
            next.flags = Label::Public;
        }
        X64Instr::CmpRr { lhs, rhs } | X64Instr::TestRr { lhs, rhs } => {
            next.flags = cur.regs[lhs.idx() as usize].join(cur.regs[rhs.idx() as usize]);
        }
        X64Instr::CmpRi32 { lhs, .. } => {
            next.flags = cur.regs[lhs.idx() as usize];
        }
        X64Instr::SetccR { dst, .. } => {
            next.regs[dst.idx() as usize] = cur.flags.join(cur.regs[dst.idx() as usize]);
        }
        X64Instr::JmpRel32 { .. } | X64Instr::CallRel32 { .. } | X64Instr::Ret | X64Instr::Lfence => {}
        X64Instr::JccRel32 { .. } => {}
        X64Instr::CallR { target } | X64Instr::JmpR { target } => {
            if (role_flags & RF_IS_INDIRECT_CF) != 0 && cur.regs[target.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret indirect control-flow target".to_string(),
                });
            }
        }
        X64Instr::LoadU8 { dst, base, disp }
        | X64Instr::LoadU16 { dst, base, disp }
        | X64Instr::LoadU32 { dst, base, disp }
        | X64Instr::LoadU64 { dst, base, disp } => {
            if cur.regs[base.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret-indexed memory LOAD (sbox[secret])".to_string(),
                });
            }
            let val_lbl = if base == Reg::Rsp {
                cur.stack_slots.get(&disp).copied().unwrap_or(Label::Public)
            } else {
                cur.heap_taint
            };
            next.regs[dst.idx() as usize] = val_lbl;
        }
        X64Instr::Store8 { base, disp, src }
        | X64Instr::Store16 { base, disp, src }
        | X64Instr::Store32 { base, disp, src }
        | X64Instr::Store64 { base, disp, src } => {
            if cur.regs[base.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret-indexed memory STORE".to_string(),
                });
            }
            let val_lbl = cur.regs[src.idx() as usize];
            if base == Reg::Rsp {
                next.stack_slots.insert(disp, val_lbl);
            } else if val_lbl.is_secret() {
                // Lock 3 §2.4 conservative heap-taint anti-laundering rule.
                next.heap_taint = Label::Secret;
            }
        }
        X64Instr::MovdquLoad { dst, base, disp } => {
            if cur.regs[base.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret-indexed MOVDQU_LOAD".to_string(),
                });
            }
            let val_lbl = if base == Reg::Rsp {
                cur.stack_slots.get(&disp).copied().unwrap_or(Label::Public)
            } else {
                cur.heap_taint
            };
            next.xmm[dst.idx() as usize] = val_lbl;
        }
        X64Instr::MovdquStore { base, disp, src } => {
            if cur.regs[base.idx() as usize].is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "secret-indexed MOVDQU_STORE".to_string(),
                });
            }
            let val_lbl = cur.xmm[src.idx() as usize];
            if base == Reg::Rsp {
                next.stack_slots.insert(disp, val_lbl);
            } else if val_lbl.is_secret() {
                next.heap_taint = Label::Secret;
            }
        }
        X64Instr::Paddd { dst, src }
        | X64Instr::Psubd { dst, src }
        | X64Instr::Pand { dst, src }
        | X64Instr::Por { dst, src }
        | X64Instr::Pmuludq { dst, src } => {
            next.xmm[dst.idx() as usize] =
                cur.xmm[dst.idx() as usize].join(cur.xmm[src.idx() as usize]);
        }
        X64Instr::Pxor { dst, src } => {
            if dst == src {
                next.xmm[dst.idx() as usize] = Label::Public;
            } else {
                next.xmm[dst.idx() as usize] =
                    cur.xmm[dst.idx() as usize].join(cur.xmm[src.idx() as usize]);
            }
        }
        X64Instr::Pshufd { dst, src, .. } => {
            next.xmm[dst.idx() as usize] = cur.xmm[src.idx() as usize];
        }
        X64Instr::Ud2 => {
            if (role_flags & RF_IS_TRAP) != 0 && cur.flags.is_secret() {
                return Err(TargetError::CtViolation {
                    pc,
                    reason: "UD2 trap reachable under secret flags".to_string(),
                });
            }
        }
        X64Instr::Syscall => {
            if (role_flags & RF_IS_SYSCALL) != 0 {
                for &r in &[Reg::Rax, Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::R10, Reg::R8, Reg::R9] {
                    if cur.regs[r.idx() as usize].is_secret() {
                        return Err(TargetError::CtViolation {
                            pc,
                            reason: format!("secret register {:?} passed to SYSCALL", r),
                        });
                    }
                }
            }
        }
    }

    Ok(next)
}

/// Verified `PosixDisk` durability syscall sequence summary extracted from `.text`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurabilityAudit {
    pub syscall_sequence: Vec<u64>,
    pub has_sigpipe_ign: bool,
    pub has_fsync_tmp: bool,
    pub has_renameat: bool,
    pub has_fsync_dir: bool,
}

/// Verifies that `.text` implements the complete `PosixDisk` atomic-write durability
/// protocol (`openat(tmp) -> write(tmp) -> fsync(tmp) -> close(tmp) -> renameat -> fsync(dir)`)
/// using only syscalls listed in `specs/targets/linux_x86_64/syscalls.hol`.
///
/// Rejects any binary that omits `fsync(tmp)` before `renameat` OR omits `fsync(dir)` after `renameat`.
pub fn verify_posix_disk_durability_sequence(
    specs: &X86_64Specs,
    text: &[u8],
) -> Result<DurabilityAudit, TargetError> {
    let decoded = decode_all(text)?;
    let mut last_rax: Option<u64> = None;
    let mut seq = Vec::new();

    for d in &decoded {
        match d.instr {
            X64Instr::MovRi64 { dst: Reg::Rax, imm } => last_rax = Some(imm),
            X64Instr::XorRr {
                dst: Reg::Rax,
                src: Reg::Rax,
            }
            | X64Instr::SubRr {
                dst: Reg::Rax,
                src: Reg::Rax,
            } => last_rax = Some(0),
            X64Instr::Syscall => {
                let Some(nr_val) = last_rax else {
                    return Err(TargetError::DurabilityViolation(format!(
                        "SYSCALL at +{} without statically known RAX syscall number",
                        d.offset
                    )));
                };
                let nr_u16 = u16::try_from(nr_val).map_err(|_| {
                    TargetError::DurabilityViolation(format!("syscall nr {nr_val} out of range"))
                })?;
                if !specs.is_allowed_syscall(nr_u16) {
                    return Err(TargetError::DurabilityViolation(format!(
                        "syscall nr {nr_val} not in syscalls.hol"
                    )));
                }
                seq.push(nr_val);
                last_rax = None;
            }
            _ => {}
        }
    }

    // Automaton states:
    // 0: start
    // 1: opened tmp (openat)
    // 2: wrote tmp (write)
    // 3: synced tmp (fsync)
    // 4: closed tmp (close)
    // 5: renamed tmp -> target (renameat)
    // 6: synced dir (fsync after renameat) -> DURABLE!
    let mut state = 0u8;
    let mut has_sigpipe_ign = false;
    let mut has_fsync_tmp = false;
    let mut has_renameat = false;
    let mut has_fsync_dir = false;

    for &sc in &seq {
        match sc {
            nr::RT_SIGACTION => has_sigpipe_ign = true,
            nr::OPENAT if state == 0 => state = 1,
            nr::WRITE if state == 1 => state = 2,
            nr::FSYNC if state == 2 => {
                state = 3;
                has_fsync_tmp = true;
            }
            nr::CLOSE if state == 3 => state = 4,
            nr::RENAMEAT => {
                if state < 3 {
                    return Err(TargetError::DurabilityViolation(
                        "renameat executed without prior fsync(tmp) (omitted file fsync!)".to_string(),
                    ));
                }
                state = 5;
                has_renameat = true;
            }
            nr::FSYNC if state == 5 => {
                state = 6;
                has_fsync_dir = true;
            }
            _ => {}
        }
    }

    if !has_fsync_tmp {
        return Err(TargetError::DurabilityViolation(
            "missing fsync(tmp) in DurableStore protocol".to_string(),
        ));
    }
    if !has_renameat {
        return Err(TargetError::DurabilityViolation(
            "missing renameat in DurableStore protocol".to_string(),
        ));
    }
    if !has_fsync_dir {
        return Err(TargetError::DurabilityViolation(
            "missing fsync(dir) after renameat in DurableStore protocol".to_string(),
        ));
    }

    Ok(DurabilityAudit {
        syscall_sequence: seq,
        has_sigpipe_ign,
        has_fsync_tmp,
        has_renameat,
        has_fsync_dir,
    })
}
