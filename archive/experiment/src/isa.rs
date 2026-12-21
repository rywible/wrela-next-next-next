use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use holw_sdk::{CheckerCase, WasmBuilder};

pub const PROG_FUEL: u64 = 128;
pub const POLICY_FUEL: u64 = 128;
pub const CHECKER_FUEL: u64 = 320;

pub type TruthTable = [u32; 16];

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Op4 {
    Inc = 0,
    Dec = 1,
    Not = 2,
    Neg = 3,
    Xor1 = 4,
    Xor8 = 5,
    Rol = 6,
    Ror = 7,
    Dbl = 8,
    Shr = 9,
    Lo = 10,
    Hi = 11,
    Odd = 12,
    Even = 13,
    Mul3 = 14,
    Mul5 = 15,
}

impl Op4 {
    pub const ALL: [Self; 16] = [
        Self::Inc,
        Self::Dec,
        Self::Not,
        Self::Neg,
        Self::Xor1,
        Self::Xor8,
        Self::Rol,
        Self::Ror,
        Self::Dbl,
        Self::Shr,
        Self::Lo,
        Self::Hi,
        Self::Odd,
        Self::Even,
        Self::Mul3,
        Self::Mul5,
    ];

    pub const fn from_u8(v: u8) -> Option<Self> {
        if (v as usize) < 16 {
            Some(Self::ALL[v as usize])
        } else {
            None
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Inc => "inc",
            Self::Dec => "dec",
            Self::Not => "not",
            Self::Neg => "neg",
            Self::Xor1 => "xor1",
            Self::Xor8 => "xor8",
            Self::Rol => "rol",
            Self::Ror => "ror",
            Self::Dbl => "dbl",
            Self::Shr => "shr",
            Self::Lo => "lo",
            Self::Hi => "hi",
            Self::Odd => "odd",
            Self::Even => "even",
            Self::Mul3 => "mul3",
            Self::Mul5 => "mul5",
        }
    }

    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|op| op.name() == name)
    }

    pub const fn eval(self, x: u32) -> u32 {
        let v = x & 15;
        match self {
            Self::Inc => (v + 1) & 15,
            Self::Dec => v.wrapping_sub(1) & 15,
            Self::Not => v ^ 15,
            Self::Neg => (16 - v) & 15,
            Self::Xor1 => v ^ 1,
            Self::Xor8 => v ^ 8,
            Self::Rol => ((v << 1) | (v >> 3)) & 15,
            Self::Ror => ((v >> 1) | (v << 3)) & 15,
            Self::Dbl => (v << 1) & 15,
            Self::Shr => v >> 1,
            Self::Lo => v & 3,
            Self::Hi => v & 12,
            Self::Odd => v | 1,
            Self::Even => v & 14,
            Self::Mul3 => (v * 3) & 15,
            Self::Mul5 => (v * 5) & 15,
        }
    }

    pub fn emit_wasm(self, wb: &mut WasmBuilder, scratch_local: u32) {
        match self {
            Self::Inc => {
                wb.i32_const(1).i32_add().i32_const(15).i32_and();
            }
            Self::Dec => {
                wb.i32_const(1).i32_sub().i32_const(15).i32_and();
            }
            Self::Not => {
                wb.i32_const(15).i32_xor();
            }
            Self::Neg => {
                wb.i32_const(15)
                    .i32_xor()
                    .i32_const(1)
                    .i32_add()
                    .i32_const(15)
                    .i32_and();
            }
            Self::Xor1 => {
                wb.i32_const(1).i32_xor();
            }
            Self::Xor8 => {
                wb.i32_const(8).i32_xor();
            }
            Self::Rol => {
                wb.local_tee(scratch_local)
                    .i32_const(1)
                    .i32_shl()
                    .local_get(scratch_local)
                    .i32_const(3)
                    .i32_shr_u()
                    .i32_or()
                    .i32_const(15)
                    .i32_and();
            }
            Self::Ror => {
                wb.local_tee(scratch_local)
                    .i32_const(1)
                    .i32_shr_u()
                    .local_get(scratch_local)
                    .i32_const(3)
                    .i32_shl()
                    .i32_or()
                    .i32_const(15)
                    .i32_and();
            }
            Self::Dbl => {
                wb.i32_const(1).i32_shl().i32_const(15).i32_and();
            }
            Self::Shr => {
                wb.i32_const(1).i32_shr_u();
            }
            Self::Lo => {
                wb.i32_const(3).i32_and();
            }
            Self::Hi => {
                wb.i32_const(12).i32_and();
            }
            Self::Odd => {
                wb.i32_const(1).i32_or();
            }
            Self::Even => {
                wb.i32_const(14).i32_and();
            }
            Self::Mul3 => {
                wb.i32_const(3).i32_mul().i32_const(15).i32_and();
            }
            Self::Mul5 => {
                wb.i32_const(5).i32_mul().i32_const(15).i32_and();
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Program(pub Vec<Op4>);

impl Program {
    pub fn identity() -> Self {
        Self(Vec::new())
    }

    pub fn parse(src: &str) -> Result<Self, String> {
        let trimmed = src.trim();
        if trimmed == "id" || trimmed.is_empty() {
            return Ok(Self::identity());
        }
        let mut ops = Vec::new();
        for tok in trimmed.split_whitespace() {
            let op = Op4::parse(tok).ok_or_else(|| format!("unknown opcode: {tok}"))?;
            ops.push(op);
        }
        Ok(Self(ops))
    }

    pub fn display(&self) -> String {
        if self.0.is_empty() {
            return "id".to_owned();
        }
        self.0
            .iter()
            .map(|op| op.name())
            .collect::<Vec<_>>()
            .join(" ")
    }

    pub fn eval_ref(&self, x: u32) -> u32 {
        self.0.iter().fold(x & 15, |acc, &op| op.eval(acc))
    }

    pub fn table_ref(&self) -> TruthTable {
        std::array::from_fn(|x| self.eval_ref(x as u32))
    }

    pub fn compile_wasm(&self) -> Vec<u8> {
        let mut wb = WasmBuilder::new();
        wb.local_get(0).i32_const(15).i32_and();
        for &op in &self.0 {
            op.emit_wasm(&mut wb, 0);
        }
        wb.finish_verified()
            .expect("compiled 4-bit program is valid DetWasm")
    }

    pub fn compile_policy_wasm(&self) -> Vec<u8> {
        let mut wb = WasmBuilder::new();
        wb.local_get(0)
            .i32_const(16)
            .i32_ge_u()
            .if_void()
            .unreachable()
            .end()
            .local_get(0);
        for &op in &self.0 {
            op.emit_wasm(&mut wb, 0);
        }
        wb.finish_verified()
            .expect("compiled 4-bit policy is valid DetWasm")
    }
}

pub fn format_table_hex(table: &TruthTable) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(16);
    for &v in table {
        s.push(HEX[(v & 15) as usize] as char);
    }
    s
}

pub fn pack_checker_input(x: u32, expected_y: u32, ops: &[Op4]) -> u32 {
    assert!(x < 16 && expected_y < 16 && ops.len() <= 4);
    let mut word = (x & 15) | ((expected_y & 15) << 4) | (((ops.len() as u32) & 7) << 8);
    for (i, &op) in ops.iter().enumerate() {
        word |= ((op as u32) & 15) << (11 + 4 * i);
    }
    word
}

fn emit_op_dispatch_tree(
    wb: &mut WasmBuilder,
    acc_local: u32,
    op_local: u32,
    scratch_local: u32,
    lo: usize,
    hi: usize,
) {
    if lo + 1 == hi {
        wb.local_get(acc_local);
        Op4::ALL[lo].emit_wasm(wb, scratch_local);
        return;
    }
    let mid = (lo + hi) / 2;
    wb.local_get(op_local)
        .i32_const(mid as i32)
        .i32_lt_u()
        .if_i32();
    emit_op_dispatch_tree(wb, acc_local, op_local, scratch_local, lo, mid);
    wb.else_();
    emit_op_dispatch_tree(wb, acc_local, op_local, scratch_local, mid, hi);
    wb.end();
}

pub fn compile_checker_wasm() -> Vec<u8> {
    const LOCAL_PACKED: u32 = 0;
    const LOCAL_ACC: u32 = 1;
    const LOCAL_EXPECTED: u32 = 2;
    const LOCAL_LEN: u32 = 3;
    const LOCAL_IDX: u32 = 4;
    const LOCAL_OP: u32 = 5;
    const LOCAL_SCRATCH: u32 = 6;

    let mut wb = WasmBuilder::new();
    wb.local_i32s(6);

    wb.local_get(LOCAL_PACKED)
        .i32_const(27)
        .i32_shr_u()
        .if_void()
        .i32_const(0)
        .ret()
        .end();

    wb.local_get(LOCAL_PACKED)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(7)
        .i32_and()
        .local_tee(LOCAL_LEN)
        .i32_const(4)
        .i32_gt_u()
        .if_void()
        .i32_const(0)
        .ret()
        .end();

    wb.local_get(LOCAL_PACKED)
        .i32_const(15)
        .i32_and()
        .local_set(LOCAL_ACC);

    wb.local_get(LOCAL_PACKED)
        .i32_const(4)
        .i32_shr_u()
        .i32_const(15)
        .i32_and()
        .local_set(LOCAL_EXPECTED);

    wb.block_void()
        .loop_void()
        .local_get(LOCAL_IDX)
        .local_get(LOCAL_LEN)
        .i32_ge_u()
        .br_if(1)
        .local_get(LOCAL_PACKED)
        .local_get(LOCAL_IDX)
        .i32_const(2)
        .i32_shl()
        .i32_const(11)
        .i32_add()
        .i32_shr_u()
        .i32_const(15)
        .i32_and()
        .local_set(LOCAL_OP);

    emit_op_dispatch_tree(&mut wb, LOCAL_ACC, LOCAL_OP, LOCAL_SCRATCH, 0, 16);

    wb.local_set(LOCAL_ACC)
        .local_get(LOCAL_IDX)
        .i32_const(1)
        .i32_add()
        .local_set(LOCAL_IDX)
        .br(0)
        .end()
        .end();

    wb.local_get(LOCAL_ACC).local_get(LOCAL_EXPECTED).i32_eq();
    wb.finish_verified()
        .expect("compiled 4-bit equational checker is valid DetWasm")
}

pub fn compile_reject_all_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::new();
    wb.i32_const(0);
    wb.finish_verified()
        .expect("compiled reject-all checker is valid DetWasm")
}

pub fn checker_agreement_cases() -> Vec<CheckerCase> {
    let mut cases = Vec::with_capacity(16 * 16 + 16 + 16 + 16 + 2);
    for op in Op4::ALL {
        for x in 0..16u32 {
            let y = op.eval(x);
            cases.push(CheckerCase {
                input_bytes: pack_checker_input(x, y, &[op]).to_le_bytes(),
                expected_return: 1,
            });
        }
    }
    for x in 0..16u32 {
        cases.push(CheckerCase {
            input_bytes: pack_checker_input(x, x, &[]).to_le_bytes(),
            expected_return: 1,
        });
    }
    for x in 0..16u32 {
        let op = Op4::ALL[x as usize];
        let bad_y = op.eval(x) ^ 1;
        cases.push(CheckerCase {
            input_bytes: pack_checker_input(x, bad_y, &[op]).to_le_bytes(),
            expected_return: 0,
        });
    }
    for x in 0..16u32 {
        cases.push(CheckerCase {
            input_bytes: pack_checker_input(x, x ^ 1, &[]).to_le_bytes(),
            expected_return: 0,
        });
    }
    let invalid_len = 5u32 << 8;
    let invalid_reserved_bit = 1u32 << 27;
    cases.push(CheckerCase {
        input_bytes: invalid_len.to_le_bytes(),
        expected_return: 0,
    });
    cases.push(CheckerCase {
        input_bytes: invalid_reserved_bit.to_le_bytes(),
        expected_return: 0,
    });
    cases
}

pub fn eval_program_in_vm(wasm_bytes: &[u8], fuel_per_input: u64) -> Result<(TruthTable, u64), String> {
    let module = parse_det_wasm(wasm_bytes).map_err(|e| format!("wasm parse: {e:?}"))?;
    let mut table = [0u32; 16];
    let mut fuel_used = 0u64;
    for (x, slot) in table.iter_mut().enumerate() {
        let run = eval_module_bytes(&module, &(x as u32).to_le_bytes(), fuel_per_input);
        fuel_used = fuel_used.saturating_add(run.fuel_used);
        match run.outcome {
            VmOutcome::Ok(Some(Val::I32(y))) if y < 16 => *slot = y,
            other => return Err(format!("program outcome mismatch on x={x}: {other:?}")),
        }
    }
    Ok((table, fuel_used))
}

pub fn eval_policy_in_vm(wasm_bytes: &[u8], fuel_per_slot: u64) -> Result<([Op4; 16], u64), String> {
    let module = parse_det_wasm(wasm_bytes).map_err(|e| format!("policy parse: {e:?}"))?;
    let mut order = [Op4::Inc; 16];
    let mut fuel_used = 0u64;
    for (slot, dst) in order.iter_mut().enumerate() {
        let run = eval_module_bytes(&module, &(slot as u32).to_le_bytes(), fuel_per_slot);
        fuel_used = fuel_used.saturating_add(run.fuel_used);
        match run.outcome {
            VmOutcome::Ok(Some(Val::I32(op))) if op < 16 => {
                *dst = Op4::from_u8(op as u8).expect("op < 16");
            }
            other => return Err(format!("policy outcome mismatch on slot={slot}: {other:?}")),
        }
    }
    Ok((order, fuel_used))
}

pub fn policy_preimages(order: &[Op4; 16]) -> Option<[u32; 16]> {
    let mut pre = [None::<u32>; 16];
    for (slot, &op) in order.iter().enumerate() {
        let idx = op as usize;
        if pre[idx].is_none() {
            pre[idx] = Some(slot as u32);
        }
    }
    let mut out = [0u32; 16];
    for (op, slot) in pre.into_iter().enumerate() {
        out[op] = slot?;
    }
    Some(out)
}

pub fn check_program_in_vm(
    checker_wasm: &[u8],
    prog: &Program,
    spec: &TruthTable,
    fuel_per_input: u64,
) -> Result<(bool, u64), String> {
    if prog.0.len() > 4 {
        return Ok((false, 0));
    }
    let module = parse_det_wasm(checker_wasm).map_err(|e| format!("checker parse: {e:?}"))?;
    let mut fuel_used = 0u64;
    for (x, &expected_y) in spec.iter().enumerate() {
        let packed = pack_checker_input(x as u32, expected_y, &prog.0);
        let run = eval_module_bytes(&module, &packed.to_le_bytes(), fuel_per_input);
        fuel_used = fuel_used.saturating_add(run.fuel_used);
        match run.outcome {
            VmOutcome::Ok(Some(Val::I32(1))) => {}
            VmOutcome::Ok(Some(Val::I32(0))) => return Ok((false, fuel_used)),
            other => return Err(format!("checker unexpected outcome on x={x}: {other:?}")),
        }
    }
    Ok((true, fuel_used))
}
