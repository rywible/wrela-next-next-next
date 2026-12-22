//! Machine lowering for `windows_x86_64`: lowers `Seats`, `Store`, and
//! `DurableStore` (`FlushFileBuffers` + `MoveFileExW(..., 0x09)`) into
//! deterministic PE32+ executables strictly obeying Lock 3 §4.1 Win64 invariants.

use holw_sdk::v2::Digest128;

use crate::native_bin_digest;
use crate::pe32plus::{build_rdata_section, emit_pe32plus, PeLayout, TEXT_RVA};
use crate::spec::WindowsTargetSpec;
use crate::x64_enc::{
    emit_add_ri32, emit_and_rr, emit_call_reg, emit_cmov_rr, emit_cmp_ri32, emit_cmp_rr,
    emit_jcc_rel32, emit_lea_rip, emit_load_u64_base, emit_load_u64_rip, emit_mov_ri64,
    emit_mov_rr, emit_or_rr, emit_pop, emit_push, emit_ret, emit_store_u64_base,
    emit_store_u64_rsp, emit_sub_ri32, emit_test_rr, emit_xor_rr, encode_utf16le_nul, X64Cond,
    X64Reg,
};

// Win32 flags from specs/targets/windows_x86_64/abi.hol
pub const WIN_GENERIC_WRITE: u64 = 0x4000_0000;
pub const WIN_FILE_SHARE_READ: u64 = 0x0000_0001;
pub const WIN_CREATE_ALWAYS: u64 = 0x0000_0002;
pub const WIN_FILE_ATTRIBUTE_NORMAL: u64 = 0x0000_0080;
pub const WIN_MOVEFILE_REPLACE_EXISTING: u64 = 0x0000_0001;
pub const WIN_MOVEFILE_WRITE_THROUGH: u64 = 0x0000_0008;
pub const WIN_MOVEFILE_ATOMIC_FLAGS: u64 =
    WIN_MOVEFILE_REPLACE_EXISTING | WIN_MOVEFILE_WRITE_THROUGH; // 0x09

/// Target machine kind lowered for `windows_x86_64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WindowsMachineKind {
    Seats,
    Store,
    DurableStore,
}

impl WindowsMachineKind {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Seats => "Seats",
            Self::Store => "Store",
            Self::DurableStore => "DurableStore",
        }
    }

    pub const fn requires_durable_flush_move(self) -> bool {
        matches!(self, Self::DurableStore)
    }
}

/// Complete lowered `windows_x86_64` PE32+ artifact.
#[derive(Debug, Clone)]
pub struct LoweredWindowsArtifact {
    pub kind: WindowsMachineKind,
    pub image: Vec<u8>,
    pub digest: Digest128,
    pub layout: PeLayout,
    pub imports: Vec<String>,
    pub text_bytes: Vec<u8>,
}

enum RipTarget {
    IatSlot(usize),
    RodataOff(u32),
    DataOff(u32),
}

/// Win64 RIP-relative assembler tracking `.rdata` UTF-16LE paths, IAT calls, and branches.
struct Win64AsmBuilder {
    code: Vec<u8>,
    imports: Vec<String>,
    rodata: Vec<u8>,
    /// `(disp32_offset_in_code, next_ip_offset_in_code, target)`
    rip_fixups: Vec<(usize, usize, RipTarget)>,
    /// `(rel32_offset_in_code, next_ip_offset_in_code)` jumping to fail-closed error exit
    err_jcc_fixups: Vec<(usize, usize)>,
}

impl Win64AsmBuilder {
    fn new(imports: Vec<String>) -> Self {
        Self {
            code: Vec::new(),
            imports,
            rodata: Vec::new(),
            rip_fixups: Vec::new(),
            err_jcc_fixups: Vec::new(),
        }
    }

    fn add_utf16le(&mut self, s: &str) -> u32 {
        while self.rodata.len() % 2 != 0 {
            self.rodata.push(0);
        }
        let off = self.rodata.len() as u32;
        self.rodata.extend_from_slice(&encode_utf16le_nul(s));
        off
    }

    fn add_robytes(&mut self, bytes: &[u8]) -> (u32, usize) {
        let off = self.rodata.len() as u32;
        self.rodata.extend_from_slice(bytes);
        (off, bytes.len())
    }

    fn import_idx(&self, sym: &str) -> Result<usize, String> {
        self.imports
            .iter()
            .position(|s| s == sym)
            .ok_or_else(|| format!("missing win64 KERNEL32.dll import {sym}"))
    }

    fn emit_lea_rodata(&mut self, dst: X64Reg, ro_off: u32) {
        let disp_off = emit_lea_rip(&mut self.code, dst, 0);
        let next_ip = self.code.len();
        self.rip_fixups
            .push((disp_off, next_ip, RipTarget::RodataOff(ro_off)));
    }

    fn emit_lea_data(&mut self, dst: X64Reg, data_off: u32) {
        let disp_off = emit_lea_rip(&mut self.code, dst, 0);
        let next_ip = self.code.len();
        self.rip_fixups
            .push((disp_off, next_ip, RipTarget::DataOff(data_off)));
    }

    /// Emits 100% RIP-relative IAT call: `MOV RAX, [RIP + disp32(iat[sym])]; CALL RAX`.
    fn emit_call_iat(&mut self, sym: &str) -> Result<(), String> {
        let idx = self.import_idx(sym)?;
        let disp_off = emit_load_u64_rip(&mut self.code, X64Reg::Rax, 0);
        let next_ip = self.code.len();
        self.rip_fixups
            .push((disp_off, next_ip, RipTarget::IatSlot(idx)));
        emit_call_reg(&mut self.code, X64Reg::Rax);
        Ok(())
    }

    /// Branches to fail-closed error exit if `RAX == 0` (`FALSE` Win32 return).
    fn emit_fail_if_rax_zero(&mut self) {
        emit_test_rr(&mut self.code, X64Reg::Rax, X64Reg::Rax);
        let rel_off = emit_jcc_rel32(&mut self.code, X64Cond::E, 0);
        self.err_jcc_fixups.push((rel_off, self.code.len()));
    }

    /// Branches to fail-closed error exit if `RAX == -1` (`INVALID_HANDLE_VALUE`).
    fn emit_fail_if_invalid_handle(&mut self) {
        emit_cmp_ri32(&mut self.code, X64Reg::Rax, -1);
        let rel_off = emit_jcc_rel32(&mut self.code, X64Cond::E, 0);
        self.err_jcc_fixups.push((rel_off, self.code.len()));
    }

    /// Emits Win64 prologue saving callee-saved `RBX, RBP, RDI, RSI` (even count = 4 pushes,
    /// keeping `RSP % 16 == 8` as on Win64 entry) and subtracting `frame_size` (`frame_size % 16 == 8`,
    /// `frame_size >= 0x28`) so `RSP % 16 == 0` AND >= 32 bytes of shadow space are reserved!
    fn emit_win64_prologue(&mut self, frame_size: i32) -> Result<(), String> {
        if frame_size < 0x28 || frame_size % 16 != 8 {
            return Err(format!(
                "Win64 frame_size must be >= 0x28 and 8 mod 16 (32B shadow + alignment), got 0x{frame_size:x}"
            ));
        }
        emit_push(&mut self.code, X64Reg::Rbx);
        emit_push(&mut self.code, X64Reg::Rbp);
        emit_push(&mut self.code, X64Reg::Rdi);
        emit_push(&mut self.code, X64Reg::Rsi);
        emit_sub_ri32(&mut self.code, X64Reg::Rsp, frame_size);
        Ok(())
    }

    fn emit_win64_epilogue(&mut self, frame_size: i32) {
        emit_add_ri32(&mut self.code, X64Reg::Rsp, frame_size);
        emit_pop(&mut self.code, X64Reg::Rsi);
        emit_pop(&mut self.code, X64Reg::Rdi);
        emit_pop(&mut self.code, X64Reg::Rbp);
        emit_pop(&mut self.code, X64Reg::Rbx);
        emit_ret(&mut self.code);
    }

    fn finish(
        mut self,
        kind: WindowsMachineKind,
        frame_size: i32,
        data_bytes: Vec<u8>,
    ) -> Result<LoweredWindowsArtifact, String> {
        // Fail-closed error exit label: ExitProcess(1) with shadow space & 16B alignment still live!
        let err_label = self.code.len();
        emit_mov_ri64(&mut self.code, X64Reg::Rcx, 1);
        self.emit_call_iat("ExitProcess")?;
        self.emit_win64_epilogue(frame_size);

        // Patch error Jcc relative offsets
        for (rel_off, next_ip) in self.err_jcc_fixups {
            let delta = (err_label as i64 - next_ip as i64) as i32;
            self.code[rel_off..rel_off + 4].copy_from_slice(&delta.to_le_bytes());
        }

        // Build .rdata layout using final .text size
        let rdata = build_rdata_section(self.code.len() as u32, &self.imports, &self.rodata);

        // Patch all RIP-relative displacements (`target_rva - (TEXT_RVA + next_ip)`)
        for (disp_off, next_ip, target) in self.rip_fixups {
            let target_rva = match target {
                RipTarget::IatSlot(idx) => rdata.iat_rva + (idx as u32) * 8,
                RipTarget::RodataOff(off) => rdata.rodata_start_rva + off,
                RipTarget::DataOff(off) => rdata.data_rva + off,
            };
            let rip_rva = TEXT_RVA + next_ip as u32;
            let disp = (i64::from(target_rva) - i64::from(rip_rva)) as i32;
            self.code[disp_off..disp_off + 4].copy_from_slice(&disp.to_le_bytes());
        }

        let (image, layout) = emit_pe32plus(&self.code, &rdata, &data_bytes)?;
        let digest = native_bin_digest(&image);
        Ok(LoweredWindowsArtifact {
            kind,
            image,
            digest,
            layout,
            imports: self.imports,
            text_bytes: self.code,
        })
    }
}

/// Lowers `Seats` (branchless seat booking exercising callee-saved `RDI`/`RSI`,
/// RIP-relative `.data`, Win64 32B shadow space + 16B alignment, and `ExitProcess`).
pub fn lower_seats_windows_x86_64(spec: &WindowsTargetSpec) -> Result<LoweredWindowsArtifact, String> {
    spec.verify_invariants()?;
    let imports = vec!["ExitProcess".to_string()];
    let mut b = Win64AsmBuilder::new(imports);
    let frame_size = 0x28; // 32B shadow + 8B alignment -> RSP % 16 == 0
    b.emit_win64_prologue(frame_size)?;

    // Use callee-saved RDI & RSI (saved in prologue, restored in epilogue)
    b.emit_lea_data(X64Reg::Rdi, 0);
    emit_xor_rr(&mut b.code, X64Reg::Rsi, X64Reg::Rsi);
    emit_mov_ri64(&mut b.code, X64Reg::R8, 1 << 3);
    emit_or_rr(&mut b.code, X64Reg::Rsi, X64Reg::R8);
    emit_mov_ri64(&mut b.code, X64Reg::R9, 1 << 7);
    emit_mov_rr(&mut b.code, X64Reg::R10, X64Reg::Rsi);
    emit_and_rr(&mut b.code, X64Reg::R10, X64Reg::R9);
    emit_cmp_ri32(&mut b.code, X64Reg::R10, 0);
    emit_mov_rr(&mut b.code, X64Reg::R11, X64Reg::Rsi);
    emit_or_rr(&mut b.code, X64Reg::R11, X64Reg::R9);
    emit_cmov_rr(&mut b.code, X64Cond::E, X64Reg::Rsi, X64Reg::R11);
    emit_store_u64_base(&mut b.code, X64Reg::Rdi, 0, X64Reg::Rsi)?;
    emit_load_u64_base(&mut b.code, X64Reg::Rdx, X64Reg::Rdi, 0)?;
    emit_mov_ri64(&mut b.code, X64Reg::R8, (1 << 3) | (1 << 7));
    emit_cmp_rr(&mut b.code, X64Reg::Rdx, X64Reg::R8);
    emit_mov_ri64(&mut b.code, X64Reg::Rcx, 1);
    emit_xor_rr(&mut b.code, X64Reg::R9, X64Reg::R9);
    emit_cmov_rr(&mut b.code, X64Cond::E, X64Reg::Rcx, X64Reg::R9);

    b.emit_call_iat("ExitProcess")?;

    b.finish(WindowsMachineKind::Seats, frame_size, vec![0u8; 64])
}

/// Lowers `Store` (`CreateFileW` with UTF-16LE path & `GENERIC_WRITE`, `WriteFile`,
/// `CloseHandle`, `ExitProcess(0)`).
pub fn lower_store_windows_x86_64(spec: &WindowsTargetSpec) -> Result<LoweredWindowsArtifact, String> {
    spec.verify_invariants()?;
    let imports = vec![
        "CreateFileW".to_string(),
        "WriteFile".to_string(),
        "CloseHandle".to_string(),
        "ExitProcess".to_string(),
    ];
    let mut b = Win64AsmBuilder::new(imports);
    let path_off = b.add_utf16le("wrela_store.bin");
    let (payload_off, payload_len) = b.add_robytes(b"WRELA-STORE-V2");

    // 32B shadow space + 32B stack args (args 5,6,7) + 8B alignment = 0x48
    let frame_size = 0x48;
    b.emit_win64_prologue(frame_size)?;

    // h = CreateFileW(L"wrela_store.bin", GENERIC_WRITE, FILE_SHARE_READ, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL)
    b.emit_lea_rodata(X64Reg::Rcx, path_off);
    emit_mov_ri64(&mut b.code, X64Reg::Rdx, WIN_GENERIC_WRITE);
    emit_mov_ri64(&mut b.code, X64Reg::R8, WIN_FILE_SHARE_READ);
    emit_xor_rr(&mut b.code, X64Reg::R9, X64Reg::R9);
    emit_mov_ri64(&mut b.code, X64Reg::R10, WIN_CREATE_ALWAYS);
    emit_store_u64_rsp(&mut b.code, 0x20, X64Reg::R10);
    emit_mov_ri64(&mut b.code, X64Reg::R10, WIN_FILE_ATTRIBUTE_NORMAL);
    emit_store_u64_rsp(&mut b.code, 0x28, X64Reg::R10);
    emit_xor_rr(&mut b.code, X64Reg::R10, X64Reg::R10);
    emit_store_u64_rsp(&mut b.code, 0x30, X64Reg::R10);
    b.emit_call_iat("CreateFileW")?;
    b.emit_fail_if_invalid_handle();
    emit_mov_rr(&mut b.code, X64Reg::Rbx, X64Reg::Rax); // save handle in callee-saved RBX

    // WriteFile(h, payload, payload_len, &written_slot_in_data, NULL)
    emit_mov_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rbx);
    b.emit_lea_rodata(X64Reg::Rdx, payload_off);
    emit_mov_ri64(&mut b.code, X64Reg::R8, payload_len as u64);
    b.emit_lea_data(X64Reg::R9, 0);
    emit_xor_rr(&mut b.code, X64Reg::R10, X64Reg::R10);
    emit_store_u64_rsp(&mut b.code, 0x20, X64Reg::R10);
    b.emit_call_iat("WriteFile")?;
    b.emit_fail_if_rax_zero();

    // CloseHandle(h)
    emit_mov_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rbx);
    b.emit_call_iat("CloseHandle")?;
    b.emit_fail_if_rax_zero();

    // ExitProcess(0) (shared epilogue emitted in finish() after err_label)
    emit_xor_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rcx);
    b.emit_call_iat("ExitProcess")?;

    b.finish(WindowsMachineKind::Store, frame_size, vec![0u8; 64])
}

/// Lowers `DurableStore` implementing the exact Win64 `PosixDisk` durability protocol:
/// 1. `CreateFileW(L"state.tmp", GENERIC_WRITE (0x40000000), FILE_SHARE_READ, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL)`
/// 2. `WriteFile(h, payload, payload_len, &written, NULL)`
/// 3. `FlushFileBuffers(h)` (on `GENERIC_WRITE` handle!)
/// 4. `CloseHandle(h)`
/// 5. `MoveFileExW(L"state.tmp", L"state.dat", 0x09 /* MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH */)`
/// 6. `ExitProcess(0)`
pub fn lower_durable_store_windows_x86_64(
    spec: &WindowsTargetSpec,
) -> Result<LoweredWindowsArtifact, String> {
    spec.verify_invariants()?;
    let imports = vec![
        "CreateFileW".to_string(),
        "WriteFile".to_string(),
        "FlushFileBuffers".to_string(),
        "CloseHandle".to_string(),
        "MoveFileExW".to_string(),
        "ExitProcess".to_string(),
    ];
    let mut b = Win64AsmBuilder::new(imports);
    let tmp_off = b.add_utf16le("state.tmp");
    let dst_off = b.add_utf16le("state.dat");
    let (payload_off, payload_len) = b.add_robytes(b"WLOG-DURABLE-V2");

    let frame_size = 0x48; // 32B shadow space + 32B stack args + 8B alignment -> RSP % 16 == 0
    b.emit_win64_prologue(frame_size)?;

    // 1. CreateFileW(L"state.tmp", GENERIC_WRITE, ...)
    b.emit_lea_rodata(X64Reg::Rcx, tmp_off);
    emit_mov_ri64(&mut b.code, X64Reg::Rdx, WIN_GENERIC_WRITE);
    emit_mov_ri64(&mut b.code, X64Reg::R8, WIN_FILE_SHARE_READ);
    emit_xor_rr(&mut b.code, X64Reg::R9, X64Reg::R9);
    emit_mov_ri64(&mut b.code, X64Reg::R10, WIN_CREATE_ALWAYS);
    emit_store_u64_rsp(&mut b.code, 0x20, X64Reg::R10);
    emit_mov_ri64(&mut b.code, X64Reg::R10, WIN_FILE_ATTRIBUTE_NORMAL);
    emit_store_u64_rsp(&mut b.code, 0x28, X64Reg::R10);
    emit_xor_rr(&mut b.code, X64Reg::R10, X64Reg::R10);
    emit_store_u64_rsp(&mut b.code, 0x30, X64Reg::R10);
    b.emit_call_iat("CreateFileW")?;
    b.emit_fail_if_invalid_handle();
    emit_mov_rr(&mut b.code, X64Reg::Rbx, X64Reg::Rax);

    // 2. WriteFile(h, payload, payload_len, &written, NULL)
    emit_mov_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rbx);
    b.emit_lea_rodata(X64Reg::Rdx, payload_off);
    emit_mov_ri64(&mut b.code, X64Reg::R8, payload_len as u64);
    b.emit_lea_data(X64Reg::R9, 0);
    emit_xor_rr(&mut b.code, X64Reg::R10, X64Reg::R10);
    emit_store_u64_rsp(&mut b.code, 0x20, X64Reg::R10);
    b.emit_call_iat("WriteFile")?;
    b.emit_fail_if_rax_zero();

    // 3. FlushFileBuffers(h) (handle opened with GENERIC_WRITE = 0x40000000)
    emit_mov_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rbx);
    b.emit_call_iat("FlushFileBuffers")?;
    b.emit_fail_if_rax_zero();

    // 4. CloseHandle(h)
    emit_mov_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rbx);
    b.emit_call_iat("CloseHandle")?;
    b.emit_fail_if_rax_zero();

    // 5. MoveFileExW(L"state.tmp", L"state.dat", 0x09 /* REPLACE_EXISTING | WRITE_THROUGH */)
    b.emit_lea_rodata(X64Reg::Rcx, tmp_off);
    b.emit_lea_rodata(X64Reg::Rdx, dst_off);
    emit_mov_ri64(&mut b.code, X64Reg::R8, WIN_MOVEFILE_ATOMIC_FLAGS);
    b.emit_call_iat("MoveFileExW")?;
    b.emit_fail_if_rax_zero();

    // Record durable ack in .data (using callee-saved RDI, saved/restored in prologue/epilogue)
    b.emit_lea_data(X64Reg::Rdi, 8);
    emit_mov_ri64(&mut b.code, X64Reg::Rsi, 1);
    emit_store_u64_base(&mut b.code, X64Reg::Rdi, 0, X64Reg::Rsi)?;

    // 6. ExitProcess(0) (shared epilogue emitted in finish() after err_label)
    emit_xor_rr(&mut b.code, X64Reg::Rcx, X64Reg::Rcx);
    b.emit_call_iat("ExitProcess")?;

    b.finish(WindowsMachineKind::DurableStore, frame_size, vec![0u8; 64])
}

/// Lowers any of the 3 Stage 6 `windows_x86_64` target machines.
pub fn lower_windows_machine(
    kind: WindowsMachineKind,
    spec: &WindowsTargetSpec,
) -> Result<LoweredWindowsArtifact, String> {
    match kind {
        WindowsMachineKind::Seats => lower_seats_windows_x86_64(spec),
        WindowsMachineKind::Store => lower_store_windows_x86_64(spec),
        WindowsMachineKind::DurableStore => lower_durable_store_windows_x86_64(spec),
    }
}
