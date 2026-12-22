//! Private Lock 1 §2 ChkISA VM interpreter matching `core/seed/vm.c` instruction-for-instruction.
//! Used by `0x01 FALSIFY` (checker mode) and `0x08 CHECKER_BENCH` with zero TCB imports.

pub const VM_MEM_BYTES: usize = 8 * 1024 * 1024;
pub const MAX_CHK_ENV: u32 = 4 * 1024 * 1024;
pub const CHK_HEADER_BYTES: usize = 136;

pub const VM_REJECT: u32 = 0;
pub const VM_ACCEPT: u32 = 1;
pub const VM_FALLBACK: u32 = 2;
pub const VM_TRAP: u32 = 3;
pub const VM_OOF: u32 = 4;

pub const TRAP_NONE: u32 = 0;
pub const TRAP_PC: u32 = 1;
pub const TRAP_BAD_OP: u32 = 2;
pub const TRAP_BAD_FIELD: u32 = 3;
pub const TRAP_MEM_OOB: u32 = 4;
pub const TRAP_RO_WRITE: u32 = 5;
pub const TRAP_DIV_ZERO: u32 = 6;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChkVmOut {
    pub status: u32,
    pub trap: u32,
    pub pc: u32,
    pub fuel_used: u64,
}

impl ChkVmOut {
    pub fn from_bytes_24(b: &[u8]) -> Option<Self> {
        if b.len() != 24 {
            return None;
        }
        let status = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let trap = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let pc = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let fuel_used = u64::from_le_bytes([
            b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23],
        ]);
        Some(Self {
            status,
            trap,
            pc,
            fuel_used,
        })
    }

    pub fn to_bytes_24(&self) -> [u8; 24] {
        let mut out = [0u8; 24];
        out[0..4].copy_from_slice(&self.status.to_le_bytes());
        out[4..8].copy_from_slice(&self.trap.to_le_bytes());
        out[8..12].copy_from_slice(&self.pc.to_le_bytes());
        out[16..24].copy_from_slice(&self.fuel_used.to_le_bytes());
        out
    }

    pub fn status_name(status: u32) -> &'static str {
        match status {
            VM_REJECT => "VM_REJECT",
            VM_ACCEPT => "VM_ACCEPT",
            VM_FALLBACK => "VM_FALLBACK",
            VM_TRAP => "VM_TRAP",
            VM_OOF => "VM_OOF",
            _ => "VM_UNKNOWN",
        }
    }

    pub fn trap_name(trap: u32) -> &'static str {
        match trap {
            TRAP_NONE => "TRAP_NONE",
            TRAP_PC => "TRAP_PC",
            TRAP_BAD_OP => "TRAP_BAD_OP",
            TRAP_BAD_FIELD => "TRAP_BAD_FIELD",
            TRAP_MEM_OOB => "TRAP_MEM_OOB",
            TRAP_RO_WRITE => "TRAP_RO_WRITE",
            TRAP_DIV_ZERO => "TRAP_DIV_ZERO",
            _ => "TRAP_UNKNOWN",
        }
    }
}

/// Reusable ChkISA execution buffer (avoids reallocating 8 MiB per benchmark case).
pub struct ChkVmBuf {
    mem: Vec<u8>,
    dirty_hi: usize,
}

impl Default for ChkVmBuf {
    fn default() -> Self {
        Self::new()
    }
}

impl ChkVmBuf {
    pub fn new() -> Self {
        Self {
            mem: vec![0u8; VM_MEM_BYTES],
            dirty_hi: 0,
        }
    }

    /// Pack `(claim_pkg, cert)` into the Lock 1 §2.3 ChkISA memory layout and run `code`.
    /// Layout: `[0..128) = zero/hash header placeholder`, `[128..132) = claim_len`,
    /// `[132..136) = cert_len`, `[136..136+claim_len) = claim_pkg`,
    /// `[136+claim_len..ro_end) = cert`.
    pub fn run_case(
        &mut self,
        code: &[u8],
        claim_pkg: &[u8],
        cert: &[u8],
        fuel: u64,
    ) -> ChkVmOut {
        if !code.len().is_multiple_of(4) || code.is_empty() {
            return ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_PC,
                pc: 0,
                fuel_used: 0,
            };
        }
        let ro_end_usize = CHK_HEADER_BYTES
            .saturating_add(claim_pkg.len())
            .saturating_add(cert.len());
        if ro_end_usize > MAX_CHK_ENV as usize {
            return ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_MEM_OOB,
                pc: 0,
                fuel_used: 0,
            };
        }
        let clear_len = self.dirty_hi.max(ro_end_usize).min(VM_MEM_BYTES);
        self.mem[..clear_len].fill(0);

        self.mem[128..132].copy_from_slice(&(claim_pkg.len() as u32).to_le_bytes());
        self.mem[132..136].copy_from_slice(&(cert.len() as u32).to_le_bytes());
        let cert_off = CHK_HEADER_BYTES + claim_pkg.len();
        self.mem[CHK_HEADER_BYTES..cert_off].copy_from_slice(claim_pkg);
        self.mem[cert_off..ro_end_usize].copy_from_slice(cert);

        let mut mem_hi = ro_end_usize as u32;
        let out = run_chkisa_raw(code, &mut self.mem, ro_end_usize as u32, fuel, &mut mem_hi);
        self.dirty_hi = (mem_hi as usize).min(VM_MEM_BYTES);
        out
    }
}

/// Exact Lock 1 §2 ChkISA interpreter matching `core/seed/vm.c`.
pub fn run_chkisa_raw(
    code: &[u8],
    mem: &mut [u8],
    ro_end: u32,
    fuel: u64,
    mem_hi: &mut u32,
) -> ChkVmOut {
    let n_instrs = (code.len() / 4) as u32;
    if ro_end > MAX_CHK_ENV || mem.len() < VM_MEM_BYTES {
        return ChkVmOut {
            status: VM_TRAP,
            trap: TRAP_MEM_OOB,
            pc: 0,
            fuel_used: 0,
        };
    }

    let mut regs = [0u64; 16];
    let mut fl = fuel;
    let mut used = 0u64;
    let mut pc = 0u32;

    loop {
        if fl == 0 {
            return ChkVmOut {
                status: VM_OOF,
                trap: TRAP_NONE,
                pc,
                fuel_used: used,
            };
        }
        if pc >= n_instrs {
            return ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_PC,
                pc,
                fuel_used: used,
            };
        }
        fl -= 1;
        used += 1;

        let base = (pc as usize) * 4;
        let op = code[base];
        let dst = code[base + 1];
        let a = code[base + 2];
        let b = code[base + 3];
        let imm16 = (a as u32) | ((b as u32) << 8);

        if op >= 23 {
            return ChkVmOut {
                status: VM_TRAP,
                trap: TRAP_BAD_OP,
                pc,
                fuel_used: used,
            };
        }
        if op == 0 {
            let reg = (dst & 15) as usize;
            let sh = (((dst >> 4) & 3) as u32) * 16;
            let v = (imm16 as u64) << sh;
            if (dst & 0x80) != 0 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            regs[reg] = if (dst & 0x40) != 0 {
                (regs[reg] & !(0xFFFFu64 << sh)) | v
            } else {
                v
            };
            pc += 1;
        } else if op == 1 {
            if dst >= 16 || a >= 16 || b != 0 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            regs[dst as usize] = regs[a as usize];
            pc += 1;
        } else if op <= 13 {
            if dst >= 16 || a >= 16 || b >= 16 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            let x = regs[a as usize];
            let y = regs[b as usize];
            regs[dst as usize] = match op {
                2 => x.wrapping_add(y),
                3 => x.wrapping_sub(y),
                4 => x.wrapping_mul(y),
                5 => {
                    if y == 0 {
                        return ChkVmOut {
                            status: VM_TRAP,
                            trap: TRAP_DIV_ZERO,
                            pc,
                            fuel_used: used,
                        };
                    }
                    x / y
                }
                6 => {
                    if y == 0 {
                        return ChkVmOut {
                            status: VM_TRAP,
                            trap: TRAP_DIV_ZERO,
                            pc,
                            fuel_used: used,
                        };
                    }
                    x % y
                }
                7 => x & y,
                8 => x | y,
                9 => x ^ y,
                10 => x.wrapping_shl((y & 63) as u32),
                11 => x.wrapping_shr((y & 63) as u32),
                12 => u64::from(x == y),
                _ => u64::from(x < y),
            };
            pc += 1;
        } else if op <= 19 {
            let w: u32 = if op == 14 || op == 17 {
                1
            } else if op == 15 || op == 18 {
                4
            } else {
                8
            };
            if dst >= 16 || a >= 16 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            let limit = (VM_MEM_BYTES as u64)
                .saturating_sub(w as u64)
                .saturating_sub(b as u64);
            if regs[a as usize] > limit {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_MEM_OOB,
                    pc,
                    fuel_used: used,
                };
            }
            let ea = (regs[a as usize] as u32) + (b as u32);
            if op >= 17 && ea < ro_end {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_RO_WRITE,
                    pc,
                    fuel_used: used,
                };
            }
            let ea_u = ea as usize;
            match op {
                14 => regs[dst as usize] = mem[ea_u] as u64,
                15 => {
                    regs[dst as usize] = u32::from_le_bytes([
                        mem[ea_u],
                        mem[ea_u + 1],
                        mem[ea_u + 2],
                        mem[ea_u + 3],
                    ]) as u64
                }
                16 => {
                    regs[dst as usize] = u64::from_le_bytes([
                        mem[ea_u],
                        mem[ea_u + 1],
                        mem[ea_u + 2],
                        mem[ea_u + 3],
                        mem[ea_u + 4],
                        mem[ea_u + 5],
                        mem[ea_u + 6],
                        mem[ea_u + 7],
                    ])
                }
                17 => {
                    mem[ea_u] = regs[dst as usize] as u8;
                    if ea + w > *mem_hi {
                        *mem_hi = ea + w;
                    }
                }
                18 => {
                    mem[ea_u..ea_u + 4].copy_from_slice(&(regs[dst as usize] as u32).to_le_bytes());
                    if ea + w > *mem_hi {
                        *mem_hi = ea + w;
                    }
                }
                _ => {
                    mem[ea_u..ea_u + 8].copy_from_slice(&regs[dst as usize].to_le_bytes());
                    if ea + w > *mem_hi {
                        *mem_hi = ea + w;
                    }
                }
            }
            pc += 1;
        } else if op == 20 {
            if dst >= 16 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            pc = if regs[dst as usize] == 0 {
                imm16
            } else {
                pc + 1
            };
        } else if op == 21 {
            if dst != 0 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            pc = imm16;
        } else {
            if dst > 2 || a != 0 || b != 0 {
                return ChkVmOut {
                    status: VM_TRAP,
                    trap: TRAP_BAD_FIELD,
                    pc,
                    fuel_used: used,
                };
            }
            return ChkVmOut {
                status: dst as u32,
                trap: TRAP_NONE,
                pc,
                fuel_used: used,
            };
        }
    }
}

/// Encode a single 4-byte ChkISA instruction.
pub const fn chk_instr(op: u8, dst: u8, a: u8, b: u8) -> [u8; 4] {
    [op, dst, a, b]
}

/// Encode `MOVI` (`op = 0`, 16-bit immediate).
pub const fn chk_movi(reg: u8, imm16: u16) -> [u8; 4] {
    [0, reg & 15, (imm16 & 0xff) as u8, (imm16 >> 8) as u8]
}

/// Encode `HALT` (`op = 22`, `status ∈ {0, 1, 2}`).
pub const fn chk_halt(status: u8) -> [u8; 4] {
    [22, status, 0, 0]
}
