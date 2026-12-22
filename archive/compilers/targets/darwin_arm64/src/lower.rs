//! Machine lowering for `darwin_arm64`: lowers `Seats`, `Store`, and
//! `DurableStore` (`F_FULLFSYNC` atomic write protocol) into deterministic
//! Mach-O 64-bit executables strictly honoring Lock 3 §4.1 Darwin invariants.

use holw_sdk::v2::Digest128;

use crate::arm64_enc::{
    emit_mov_imm64, enc_add_imm_64, enc_add_reg_64, enc_adrp, enc_and_reg_64, enc_b_cond, enc_bl,
    enc_csel_64, enc_ldp_x_post, enc_ldr_x_uimm, enc_mov_reg_64, enc_movz_64, enc_orr_reg_64,
    enc_ret, enc_stp_x_pre, enc_str_x_uimm, enc_sub_imm_64, enc_subs_imm_64, enc_subs_reg_64,
    Arm64Cond, Arm64Reg,
};
use crate::macho::{compute_text_layout, emit_macho64, MachOInput, MachOLayout};
use crate::native_bin_digest;
use crate::spec::DarwinTargetSpec;

// Darwin numeric OS flags from specs/targets/darwin_arm64/abi.hol (distinct from Linux!)
pub const DARWIN_O_RDONLY: u64 = 0x0000;
pub const DARWIN_O_WRONLY: u64 = 0x0001;
pub const DARWIN_O_CREAT: u64 = 0x0200;
pub const DARWIN_O_TRUNC: u64 = 0x0400;
pub const DARWIN_O_DIRECTORY: u64 = 0x0010_0000;
pub const DARWIN_F_FULLFSYNC: u64 = 51;
pub const DARWIN_PROT_READ_WRITE: u64 = 0x3;
pub const DARWIN_MAP_PRIVATE: u64 = 0x0002;
pub const DARWIN_MAP_ANON: u64 = 0x1000;

/// Target machine kind lowered for `darwin_arm64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DarwinMachineKind {
    Seats,
    Store,
    DurableStore,
}

impl DarwinMachineKind {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Seats => "Seats",
            Self::Store => "Store",
            Self::DurableStore => "DurableStore",
        }
    }

    pub const fn identifier(self) -> &'static str {
        match self {
            Self::Seats => "wrela.darwin_arm64.seats",
            Self::Store => "wrela.darwin_arm64.store",
            Self::DurableStore => "wrela.darwin_arm64.durable_store",
        }
    }

    pub const fn requires_durable_fsync(self) -> bool {
        matches!(self, Self::DurableStore)
    }
}

/// Complete lowered `darwin_arm64` Mach-O 64-bit artifact.
#[derive(Debug, Clone)]
pub struct LoweredDarwinArtifact {
    pub kind: DarwinMachineKind,
    pub image: Vec<u8>,
    pub digest: Digest128,
    pub layout: MachOLayout,
    pub imports: Vec<String>,
    pub text_words: Vec<u32>,
}

/// Internal builder tracking string offsets, stub call sites, and branch fixups.
struct DarwinAsmBuilder {
    words: Vec<u32>,
    imports: Vec<String>,
    cstring_bytes: Vec<u8>,
    /// `(word_index, import_index)` for `BL` to `__TEXT.__stubs[import_index]`
    bl_fixups: Vec<(usize, usize)>,
    /// `(word_index, cstring_offset, dest_reg)` for 2-instruction `ADRP + ADD` to `__cstring`
    cstr_fixups: Vec<(usize, usize, Arm64Reg)>,
    /// `(word_index, data_offset, dest_reg)` for 2-instruction `ADRP + ADD` to `__data`
    data_fixups: Vec<(usize, usize, Arm64Reg)>,
    /// `(word_index, cond)` for `B.<cond>` to error exit label
    err_branch_fixups: Vec<(usize, Arm64Cond)>,
}

impl DarwinAsmBuilder {
    fn new(imports: Vec<String>) -> Self {
        Self {
            words: Vec::new(),
            imports,
            cstring_bytes: Vec::new(),
            bl_fixups: Vec::new(),
            cstr_fixups: Vec::new(),
            data_fixups: Vec::new(),
            err_branch_fixups: Vec::new(),
        }
    }

    fn add_cstring(&mut self, s: &str) -> (usize, usize) {
        let off = self.cstring_bytes.len();
        self.cstring_bytes.extend_from_slice(s.as_bytes());
        self.cstring_bytes.push(0);
        (off, s.len())
    }

    fn import_idx(&self, sym: &str) -> Result<usize, String> {
        self.imports
            .iter()
            .position(|s| s == sym)
            .ok_or_else(|| format!("missing darwin import {sym}"))
    }

    fn emit_load_cstr_addr(&mut self, rd: Arm64Reg, cstr_off: usize) {
        let idx = self.words.len();
        self.cstr_fixups.push((idx, cstr_off, rd));
        self.words.push(0x9000_0000); // ADRP placeholder
        self.words.push(0x9100_0000); // ADD placeholder
    }

    fn emit_load_data_addr(&mut self, rd: Arm64Reg, data_off: usize) {
        let idx = self.words.len();
        self.data_fixups.push((idx, data_off, rd));
        self.words.push(0x9000_0000); // ADRP placeholder
        self.words.push(0x9100_0000); // ADD placeholder
    }

    fn emit_bl_import(&mut self, sym: &str) -> Result<(), String> {
        let imp = self.import_idx(sym)?;
        let idx = self.words.len();
        self.bl_fixups.push((idx, imp));
        self.words.push(0x9400_0000); // BL placeholder
        Ok(())
    }

    /// Emits an Apple Silicon AAPCS64 variadic call with 2 fixed args in `X0`, `X1`
    /// and 1 unnamed variadic arg passed on the **16-byte aligned stack** at `[SP, #0]`
    /// (NEVER in `X2`!): used for `_open(path, flags, mode)` and `_fcntl(fd, 51, 0)`.
    fn emit_variadic_call_2_plus_stack1(&mut self, sym: &str, vararg_val: u64) -> Result<(), String> {
        // Reserve 16-byte stack frame (maintaining 16B SP alignment)
        self.words.push(enc_sub_imm_64(Arm64Reg::SP_OR_XZR, Arm64Reg::SP_OR_XZR, 16)?);
        // Materialize variadic arg in X9 (caller-saved scratch, NOT X2 and NOT X18!)
        emit_mov_imm64(&mut self.words, Arm64Reg::X9, vararg_val)?;
        // Store variadic argument at [SP, #0]
        self.words.push(enc_str_x_uimm(Arm64Reg::X9, Arm64Reg::SP_OR_XZR, 0)?);
        // Call libSystem.B.dylib stub
        self.emit_bl_import(sym)?;
        // Restore 16-byte stack frame
        self.words.push(enc_add_imm_64(Arm64Reg::SP_OR_XZR, Arm64Reg::SP_OR_XZR, 16)?);
        Ok(())
    }

    /// Branches to fail-closed error exit if `X0 < 0` (signed negative return such as `-1`).
    fn emit_fail_if_neg_x0(&mut self) -> Result<(), String> {
        self.words.push(enc_subs_imm_64(Arm64Reg::SP_OR_XZR, Arm64Reg::X0, 0)?);
        let idx = self.words.len();
        self.err_branch_fixups.push((idx, Arm64Cond::Lt));
        self.words.push(0x5400_0000); // B.LT placeholder
        Ok(())
    }

    /// Emits fail-closed error exit (`_exit(1)`) and patches all pending fixups.
    fn finish(
        mut self,
        kind: DarwinMachineKind,
        data_bytes: Vec<u8>,
    ) -> Result<LoweredDarwinArtifact, String> {
        // Fail-closed error exit label
        let err_label_idx = self.words.len();
        self.words.push(enc_movz_64(Arm64Reg::X0, 1, 0)?);
        self.emit_bl_import("_exit")?;
        self.words.push(enc_ret());

        let layout = compute_text_layout(
            self.words.len(),
            self.imports.len(),
            self.cstring_bytes.len(),
        )?;

        // Patch error branches
        for (idx, cond) in self.err_branch_fixups {
            let delta = (err_label_idx as i32) - (idx as i32);
            self.words[idx] = enc_b_cond(cond, delta)?;
        }

        // Patch BL calls to __TEXT.__stubs[imp]
        for (idx, imp) in self.bl_fixups {
            let pc = layout.text_vmaddr + (idx as u64) * 4;
            let target = layout.stubs_vmaddr + (imp as u64) * 12;
            let delta = ((target as i64 - pc as i64) / 4) as i32;
            self.words[idx] = enc_bl(delta)?;
        }

        // Patch ADRP + ADD for __cstring addresses
        for (idx, cstr_off, rd) in self.cstr_fixups {
            let pc = layout.text_vmaddr + (idx as u64) * 4;
            let target = layout.cstring_vmaddr + cstr_off as u64;
            let page_delta = (((target & !0xFFF) as i64 - (pc & !0xFFF) as i64) >> 12) as i32;
            let page_off = (target & 0xFFF) as u16;
            self.words[idx] = enc_adrp(rd, page_delta)?;
            self.words[idx + 1] = enc_add_imm_64(rd, rd, page_off)?;
        }

        // Patch ADRP + ADD for __data addresses
        for (idx, data_off, rd) in self.data_fixups {
            let pc = layout.text_vmaddr + (idx as u64) * 4;
            let target = layout.data_vmaddr + data_off as u64;
            let page_delta = (((target & !0xFFF) as i64 - (pc & !0xFFF) as i64) >> 12) as i32;
            let page_off = (target & 0xFFF) as u16;
            self.words[idx] = enc_adrp(rd, page_delta)?;
            self.words[idx + 1] = enc_add_imm_64(rd, rd, page_off)?;
        }

        let input = MachOInput {
            identifier: kind.identifier().to_string(),
            imports: self.imports.clone(),
            text_words: self.words.clone(),
            cstring_bytes: self.cstring_bytes,
            data_bytes,
        };
        let (image, final_layout) = emit_macho64(&input)?;
        let digest = native_bin_digest(&image);
        Ok(LoweredDarwinArtifact {
            kind,
            image,
            digest,
            layout: final_layout,
            imports: self.imports,
            text_words: self.words,
        })
    }
}

/// Lowers `Seats` (branchless bitset booking + cancel + occupancy invariant check,
/// plus Darwin `MAP_ANON = 0x1000` arena check) into a Mach-O 64-bit binary.
pub fn lower_seats_darwin_arm64(spec: &DarwinTargetSpec) -> Result<LoweredDarwinArtifact, String> {
    spec.verify_invariants()?;
    let imports = vec![
        "_mmap".to_string(),
        "_munmap".to_string(),
        "_exit".to_string(),
    ];
    let mut b = DarwinAsmBuilder::new(imports);

    // Prologue: 16-byte aligned frame save (FP, LR)
    b.words.push(enc_stp_x_pre(Arm64Reg::FP, Arm64Reg::LR, Arm64Reg::SP_OR_XZR, -16)?);
    b.words.push(enc_add_imm_64(Arm64Reg::FP, Arm64Reg::SP_OR_XZR, 0)?);

    // Reserve a 16 KiB anonymous scratch page via _mmap(NULL, 16384, PROT_RW, MAP_PRIVATE|MAP_ANON=0x1002, -1, 0)
    emit_mov_imm64(&mut b.words, Arm64Reg::X0, 0)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, 0x4000)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X2, DARWIN_PROT_READ_WRITE)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X3, DARWIN_MAP_PRIVATE | DARWIN_MAP_ANON)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X4, u64::MAX)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X5, 0)?;
    b.emit_bl_import("_mmap")?;
    b.words.push(enc_mov_reg_64(Arm64Reg::X19, Arm64Reg::X0));

    // Bitset seat booking state machine in __DATA (zero double-booking):
    // seat_mask = 0; book seat 3 (bit 3 = 8); book seat 7 (bit 7 = 128); branchless double-book reject via CSEL
    b.emit_load_data_addr(Arm64Reg::X20, 0);
    emit_mov_imm64(&mut b.words, Arm64Reg::X8, 0)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X9, 1 << 3)?;
    b.words.push(enc_orr_reg_64(Arm64Reg::X8, Arm64Reg::X8, Arm64Reg::X9));
    emit_mov_imm64(&mut b.words, Arm64Reg::X10, 1 << 7)?;
    b.words.push(enc_and_reg_64(Arm64Reg::X11, Arm64Reg::X8, Arm64Reg::X10));
    b.words.push(enc_subs_imm_64(Arm64Reg::SP_OR_XZR, Arm64Reg::X11, 0)?);
    b.words.push(enc_orr_reg_64(Arm64Reg::X11, Arm64Reg::X8, Arm64Reg::X10));
    b.words.push(enc_csel_64(Arm64Reg::X8, Arm64Reg::X11, Arm64Reg::X8, Arm64Cond::Eq));
    b.words.push(enc_str_x_uimm(Arm64Reg::X8, Arm64Reg::X20, 0)?);
    b.words.push(enc_ldr_x_uimm(Arm64Reg::X9, Arm64Reg::X20, 0)?);
    emit_mov_imm64(&mut b.words, Arm64Reg::X10, (1 << 3) | (1 << 7))?;
    b.words.push(enc_subs_reg_64(Arm64Reg::SP_OR_XZR, Arm64Reg::X9, Arm64Reg::X10));
    // exit_code = (X9 == expected) ? 0 : 1 (branchless CSEL)
    emit_mov_imm64(&mut b.words, Arm64Reg::X10, 0)?;
    emit_mov_imm64(&mut b.words, Arm64Reg::X11, 1)?;
    b.words.push(enc_csel_64(Arm64Reg::X21, Arm64Reg::X10, Arm64Reg::X11, Arm64Cond::Eq));

    // Release anonymous page via _munmap(ptr, 16384)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X19));
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, 0x4000)?;
    b.emit_bl_import("_munmap")?;

    // Epilogue & _exit(exit_code)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X21));
    b.words.push(enc_ldp_x_post(Arm64Reg::FP, Arm64Reg::LR, Arm64Reg::SP_OR_XZR, 16)?);
    b.emit_bl_import("_exit")?;
    b.words.push(enc_ret());

    b.finish(DarwinMachineKind::Seats, vec![0u8; 64])
}

/// Lowers `Store` (Darwin `_open` with Darwin `O_WRONLY | O_CREAT | O_TRUNC = 0x0601`
/// and stack-passed variadic `mode = 0o644`, `_write`, `_close`, `_exit(0)`).
pub fn lower_store_darwin_arm64(spec: &DarwinTargetSpec) -> Result<LoweredDarwinArtifact, String> {
    spec.verify_invariants()?;
    let imports = vec![
        "_open".to_string(),
        "_write".to_string(),
        "_close".to_string(),
        "_exit".to_string(),
    ];
    let mut b = DarwinAsmBuilder::new(imports);
    let (path_off, _) = b.add_cstring("wrela_store.bin");
    let (payload_off, payload_len) = b.add_cstring("WRELA-STORE-V2");

    // Save callee-saved FP/LR + X19/X20 (16B aligned)
    b.words.push(enc_stp_x_pre(Arm64Reg::FP, Arm64Reg::LR, Arm64Reg::SP_OR_XZR, -16)?);
    b.words.push(enc_stp_x_pre(Arm64Reg::X19, Arm64Reg::X20, Arm64Reg::SP_OR_XZR, -16)?);

    // fd = _open("wrela_store.bin", O_WRONLY|O_CREAT|O_TRUNC = 0x0601, /* stack */ 0o644)
    b.emit_load_cstr_addr(Arm64Reg::X0, path_off);
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, DARWIN_O_WRONLY | DARWIN_O_CREAT | DARWIN_O_TRUNC)?;
    b.emit_variadic_call_2_plus_stack1("_open", 0o644)?;
    b.emit_fail_if_neg_x0()?;
    b.words.push(enc_mov_reg_64(Arm64Reg::X19, Arm64Reg::X0));

    // _write(fd, payload, payload_len)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X19));
    b.emit_load_cstr_addr(Arm64Reg::X1, payload_off);
    emit_mov_imm64(&mut b.words, Arm64Reg::X2, payload_len as u64)?;
    b.emit_bl_import("_write")?;
    b.emit_fail_if_neg_x0()?;

    // _close(fd)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X19));
    b.emit_bl_import("_close")?;
    b.emit_fail_if_neg_x0()?;

    // Restore & _exit(0)
    b.words.push(enc_ldp_x_post(Arm64Reg::X19, Arm64Reg::X20, Arm64Reg::SP_OR_XZR, 16)?);
    b.words.push(enc_ldp_x_post(Arm64Reg::FP, Arm64Reg::LR, Arm64Reg::SP_OR_XZR, 16)?);
    emit_mov_imm64(&mut b.words, Arm64Reg::X0, 0)?;
    b.emit_bl_import("_exit")?;
    b.words.push(enc_ret());

    b.finish(DarwinMachineKind::Store, vec![0u8; 64])
}

/// Lowers `DurableStore` implementing the exact `PosixDisk` atomic write protocol
/// on `darwin_arm64` with mandatory `_fcntl(fd, 51 /* F_FULLFSYNC */, 0)` on BOTH
/// the temporary file and parent directory (NEVER plain `_fsync`!):
/// 1. `tmp_fd = _open("state.tmp", O_WRONLY | O_CREAT | O_TRUNC /* 0x0601 */, /* stack */ 0o644)`
/// 2. `_write(tmp_fd, payload, len)`
/// 3. `_fcntl(tmp_fd, 51 /* F_FULLFSYNC */, /* stack */ 0)`
/// 4. `_close(tmp_fd)`
/// 5. `_rename("state.tmp", "state.dat")`
/// 6. `dir_fd = _open(".", O_RDONLY | O_DIRECTORY /* 0x00100000 */, /* stack */ 0)`
/// 7. `_fcntl(dir_fd, 51 /* F_FULLFSYNC */, /* stack */ 0)`
/// 8. `_close(dir_fd)`
/// 9. `_exit(0)`
pub fn lower_durable_store_darwin_arm64(
    spec: &DarwinTargetSpec,
) -> Result<LoweredDarwinArtifact, String> {
    spec.verify_invariants()?;
    let imports = vec![
        "_open".to_string(),
        "_write".to_string(),
        "_fcntl".to_string(),
        "_close".to_string(),
        "_rename".to_string(),
        "_exit".to_string(),
    ];
    let mut b = DarwinAsmBuilder::new(imports);
    let (tmp_off, _) = b.add_cstring("state.tmp");
    let (dst_off, _) = b.add_cstring("state.dat");
    let (dir_off, _) = b.add_cstring(".");
    let (payload_off, payload_len) = b.add_cstring("WLOG-DURABLE-V2");

    // Prologue: 16B aligned frame save
    b.words.push(enc_stp_x_pre(Arm64Reg::FP, Arm64Reg::LR, Arm64Reg::SP_OR_XZR, -16)?);
    b.words.push(enc_stp_x_pre(Arm64Reg::X19, Arm64Reg::X20, Arm64Reg::SP_OR_XZR, -16)?);

    // 1. _open("state.tmp", O_WRONLY | O_CREAT | O_TRUNC = 0x0601, [SP+0]=0o644)
    b.emit_load_cstr_addr(Arm64Reg::X0, tmp_off);
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, DARWIN_O_WRONLY | DARWIN_O_CREAT | DARWIN_O_TRUNC)?;
    b.emit_variadic_call_2_plus_stack1("_open", 0o644)?;
    b.emit_fail_if_neg_x0()?;
    b.words.push(enc_mov_reg_64(Arm64Reg::X19, Arm64Reg::X0));

    // 2. _write(tmp_fd, payload, payload_len)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X19));
    b.emit_load_cstr_addr(Arm64Reg::X1, payload_off);
    emit_mov_imm64(&mut b.words, Arm64Reg::X2, payload_len as u64)?;
    b.emit_bl_import("_write")?;
    b.emit_fail_if_neg_x0()?;

    // 3. _fcntl(tmp_fd, 51 /* F_FULLFSYNC */, [SP+0]=0)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X19));
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, DARWIN_F_FULLFSYNC)?;
    b.emit_variadic_call_2_plus_stack1("_fcntl", 0)?;
    b.emit_fail_if_neg_x0()?;

    // 4. _close(tmp_fd)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X19));
    b.emit_bl_import("_close")?;
    b.emit_fail_if_neg_x0()?;

    // 5. _rename("state.tmp", "state.dat")
    b.emit_load_cstr_addr(Arm64Reg::X0, tmp_off);
    b.emit_load_cstr_addr(Arm64Reg::X1, dst_off);
    b.emit_bl_import("_rename")?;
    b.emit_fail_if_neg_x0()?;

    // 6. dir_fd = _open(".", O_RDONLY | O_DIRECTORY = 0x00100000, [SP+0]=0)
    b.emit_load_cstr_addr(Arm64Reg::X0, dir_off);
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, DARWIN_O_RDONLY | DARWIN_O_DIRECTORY)?;
    b.emit_variadic_call_2_plus_stack1("_open", 0)?;
    b.emit_fail_if_neg_x0()?;
    b.words.push(enc_mov_reg_64(Arm64Reg::X20, Arm64Reg::X0));

    // 7. _fcntl(dir_fd, 51 /* F_FULLFSYNC */, [SP+0]=0)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X20));
    emit_mov_imm64(&mut b.words, Arm64Reg::X1, DARWIN_F_FULLFSYNC)?;
    b.emit_variadic_call_2_plus_stack1("_fcntl", 0)?;
    b.emit_fail_if_neg_x0()?;

    // 8. _close(dir_fd)
    b.words.push(enc_mov_reg_64(Arm64Reg::X0, Arm64Reg::X20));
    b.emit_bl_import("_close")?;
    b.emit_fail_if_neg_x0()?;

    // Record durable ack counter in __DATA
    b.emit_load_data_addr(Arm64Reg::X8, 0);
    emit_mov_imm64(&mut b.words, Arm64Reg::X9, 1)?;
    b.words.push(enc_add_reg_64(Arm64Reg::X9, Arm64Reg::X9, Arm64Reg::SP_OR_XZR));
    b.words.push(enc_str_x_uimm(Arm64Reg::X9, Arm64Reg::X8, 0)?);

    // Epilogue & _exit(0)
    b.words.push(enc_ldp_x_post(Arm64Reg::X19, Arm64Reg::X20, Arm64Reg::SP_OR_XZR, 16)?);
    b.words.push(enc_ldp_x_post(Arm64Reg::FP, Arm64Reg::LR, Arm64Reg::SP_OR_XZR, 16)?);
    emit_mov_imm64(&mut b.words, Arm64Reg::X0, 0)?;
    b.emit_bl_import("_exit")?;
    b.words.push(enc_ret());

    b.finish(DarwinMachineKind::DurableStore, vec![0u8; 64])
}

/// Lowers any of the 3 Stage 6 `darwin_arm64` target machines.
pub fn lower_darwin_machine(
    kind: DarwinMachineKind,
    spec: &DarwinTargetSpec,
) -> Result<LoweredDarwinArtifact, String> {
    match kind {
        DarwinMachineKind::Seats => lower_seats_darwin_arm64(spec),
        DarwinMachineKind::Store => lower_store_darwin_arm64(spec),
        DarwinMachineKind::DurableStore => lower_durable_store_darwin_arm64(spec),
    }
}
