use std::collections::BTreeSet;

use holw_sdk::WasmBuilder;

pub use crate::obligation::ProofScope as ObligationScope;

pub const CHECKER_FUEL: u64 = 4096;

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Op4 {
    Id = 0,
    Inc = 1,
    Dec = 2,
    Not = 3,
    Neg = 4,
    Xor1 = 5,
    Xor8 = 6,
    Xor3 = 7,
    Xor12 = 8,
    Rol = 9,
    Ror = 10,
    Swap2 = 11,
    Dbl = 12,
    Shr = 13,
    Lo = 14,
    Hi = 15,
}

impl Op4 {
    pub const ALL: [Self; 16] = [
        Self::Id,
        Self::Inc,
        Self::Dec,
        Self::Not,
        Self::Neg,
        Self::Xor1,
        Self::Xor8,
        Self::Xor3,
        Self::Xor12,
        Self::Rol,
        Self::Ror,
        Self::Swap2,
        Self::Dbl,
        Self::Shr,
        Self::Lo,
        Self::Hi,
    ];

    pub const fn eval(self, x: u32) -> u32 {
        let v = x & 15;
        match self {
            Self::Id => v,
            Self::Inc => (v + 1) & 15,
            Self::Dec => (v + 15) & 15,
            Self::Not => v ^ 15,
            Self::Neg => ((v ^ 15) + 1) & 15,
            Self::Xor1 => v ^ 1,
            Self::Xor8 => v ^ 8,
            Self::Xor3 => v ^ 3,
            Self::Xor12 => v ^ 12,
            Self::Rol => ((v << 1) | (v >> 3)) & 15,
            Self::Ror => ((v >> 1) | (v << 3)) & 15,
            Self::Swap2 => ((v << 2) | (v >> 2)) & 15,
            Self::Dbl => (v << 1) & 15,
            Self::Shr => v >> 1,
            Self::Lo => v & 3,
            Self::Hi => v & 12,
        }
    }

    pub fn emit_wasm(self, wb: &mut WasmBuilder, scratch_local: u32) {
        match self {
            Self::Id => {}
            Self::Inc => {
                wb.i32_const(1).i32_add().i32_const(15).i32_and();
            }
            Self::Dec => {
                wb.i32_const(15).i32_add().i32_const(15).i32_and();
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
            Self::Xor3 => {
                wb.i32_const(3).i32_xor();
            }
            Self::Xor12 => {
                wb.i32_const(12).i32_xor();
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
            Self::Swap2 => {
                wb.local_tee(scratch_local)
                    .i32_const(2)
                    .i32_shl()
                    .local_get(scratch_local)
                    .i32_const(2)
                    .i32_shr_u()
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
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Prog2 {
    pub op0: Op4,
    pub op1: Op4,
}

impl Prog2 {
    pub const fn new(op0: Op4, op1: Op4) -> Self {
        Self { op0, op1 }
    }

    pub const fn eval(self, x: u32) -> u32 {
        self.op1.eval(self.op0.eval(x & 15))
    }

    pub fn truth_table(self) -> [u32; 16] {
        std::array::from_fn(|x| self.eval(x as u32))
    }

    pub fn is_equiv(self, other: Self) -> bool {
        self.truth_table() == other.truth_table()
    }

    pub fn first_diff_input(self, other: Self) -> Option<u32> {
        (0..16u32).find(|&x| self.eval(x) != other.eval(x))
    }

    pub fn compile_wasm(self) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        wb.local_i32s(1);
        wb.local_get(0)
            .i32_const(16)
            .i32_shr_u()
            .i32_const(15)
            .i32_and();
        self.op0.emit_wasm(&mut wb, 1);
        self.op1.emit_wasm(&mut wb, 1);
        wb.finish_narrow_verified()
            .expect("compiled 2-op 4-bit program is valid narrow DetWasm")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairTask {
    pub name: String,
    pub lhs: Prog2,
    pub rhs: Prog2,
    pub expected_equiv: bool,
}

impl PairTask {
    pub fn new(name: &str, lhs: Prog2, rhs: Prog2) -> Self {
        let expected_equiv = lhs.is_equiv(rhs);
        Self {
            name: name.to_owned(),
            lhs,
            rhs,
            expected_equiv,
        }
    }

    pub const fn packed16(&self) -> u32 {
        (self.lhs.op0 as u32)
            | ((self.lhs.op1 as u32) << 4)
            | ((self.rhs.op0 as u32) << 8)
            | ((self.rhs.op1 as u32) << 12)
    }

    pub const fn input_word(&self, x: u32) -> u32 {
        self.packed16() | ((x & 15) << 16)
    }

    pub fn canonical_unordered_pair(&self) -> (Prog2, Prog2) {
        if self.lhs <= self.rhs {
            (self.lhs, self.rhs)
        } else {
            (self.rhs, self.lhs)
        }
    }
}

pub fn training_pairs() -> Vec<PairTask> {
    use Op4::*;
    let pairs = vec![
        PairTask::new("train_eq_syntactic_inc_rol", Prog2::new(Inc, Rol), Prog2::new(Inc, Rol)),
        PairTask::new("train_eq_syntactic_dbl_xor3", Prog2::new(Dbl, Xor3), Prog2::new(Dbl, Xor3)),
        PairTask::new("train_eq_id_comm_inc", Prog2::new(Id, Inc), Prog2::new(Inc, Id)),
        PairTask::new("train_eq_inv_not_not", Prog2::new(Not, Not), Prog2::new(Id, Id)),
        PairTask::new("train_eq_inv_xor8_xor8", Prog2::new(Xor8, Xor8), Prog2::new(Id, Id)),
        PairTask::new("train_eq_inv_inc_dec", Prog2::new(Dec, Inc), Prog2::new(Id, Id)),
        PairTask::new("train_eq_inv_rol_ror", Prog2::new(Ror, Rol), Prog2::new(Id, Id)),
        PairTask::new("train_eq_comm_not_xor1", Prog2::new(Not, Xor1), Prog2::new(Xor1, Not)),
        PairTask::new("train_eq_comm_xor3_xor8", Prog2::new(Xor3, Xor8), Prog2::new(Xor8, Xor3)),
        PairTask::new("train_eq_idem_lo", Prog2::new(Lo, Lo), Prog2::new(Id, Lo)),
        PairTask::new("train_eq_nontriv_not_inc_neg", Prog2::new(Not, Inc), Prog2::new(Id, Neg)),
        PairTask::new("train_eq_nontriv_xor3_xor12_not", Prog2::new(Xor3, Xor12), Prog2::new(Id, Not)),
        PairTask::new("train_neq_inc_dec", Prog2::new(Id, Inc), Prog2::new(Id, Dec)),
        PairTask::new("train_neq_not_neg", Prog2::new(Id, Not), Prog2::new(Id, Neg)),
        PairTask::new("train_neq_inc_xor1", Prog2::new(Id, Inc), Prog2::new(Id, Xor1)),
        PairTask::new("train_neq_id_lo", Prog2::new(Id, Id), Prog2::new(Id, Lo)),
        PairTask::new("train_neq_rol_ror", Prog2::new(Id, Rol), Prog2::new(Id, Ror)),
        PairTask::new("train_neq_dbl_rol", Prog2::new(Id, Dbl), Prog2::new(Id, Rol)),
        PairTask::new("train_neq_shr_ror", Prog2::new(Id, Shr), Prog2::new(Id, Ror)),
        PairTask::new("train_neq_inc_not_order", Prog2::new(Inc, Not), Prog2::new(Not, Inc)),
        PairTask::new("train_neq_rol_inc_order", Prog2::new(Rol, Inc), Prog2::new(Inc, Rol)),
        PairTask::new("train_neq_dbl_xor1_order", Prog2::new(Dbl, Xor1), Prog2::new(Xor1, Dbl)),
        PairTask::new("train_neq_lo_hi", Prog2::new(Id, Lo), Prog2::new(Id, Hi)),
        PairTask::new("train_neq_neg_xor8", Prog2::new(Id, Neg), Prog2::new(Id, Xor8)),
    ];
    debug_assert_eq!(pairs.iter().filter(|p| p.expected_equiv).count(), 12);
    debug_assert_eq!(pairs.iter().filter(|p| !p.expected_equiv).count(), 12);
    pairs
}

pub fn held_out_pairs() -> Vec<PairTask> {
    use Op4::*;
    let pairs = vec![
        PairTask::new("held_eq_syntactic_neg_swap2", Prog2::new(Neg, Swap2), Prog2::new(Neg, Swap2)),
        PairTask::new("held_eq_syntactic_shr_hi", Prog2::new(Shr, Hi), Prog2::new(Shr, Hi)),
        PairTask::new("held_eq_id_comm_not", Prog2::new(Id, Not), Prog2::new(Not, Id)),
        PairTask::new("held_eq_inv_neg_neg", Prog2::new(Neg, Neg), Prog2::new(Id, Id)),
        PairTask::new("held_eq_inv_xor1_xor1", Prog2::new(Xor1, Xor1), Prog2::new(Id, Id)),
        PairTask::new("held_eq_inv_dec_inc", Prog2::new(Inc, Dec), Prog2::new(Id, Id)),
        PairTask::new("held_eq_inv_ror_rol", Prog2::new(Rol, Ror), Prog2::new(Id, Id)),
        PairTask::new("held_eq_inv_swap2_swap2", Prog2::new(Swap2, Swap2), Prog2::new(Id, Id)),
        PairTask::new("held_eq_comm_not_rol", Prog2::new(Not, Rol), Prog2::new(Rol, Not)),
        PairTask::new("held_eq_comm_xor1_xor12", Prog2::new(Xor1, Xor12), Prog2::new(Xor12, Xor1)),
        PairTask::new("held_eq_idem_hi", Prog2::new(Hi, Hi), Prog2::new(Id, Hi)),
        PairTask::new("held_eq_nontriv_rol_rol_swap2", Prog2::new(Rol, Rol), Prog2::new(Id, Swap2)),
        PairTask::new("held_neq_dec_xor1", Prog2::new(Id, Dec), Prog2::new(Id, Xor1)),
        PairTask::new("held_neq_not_swap2", Prog2::new(Id, Not), Prog2::new(Id, Swap2)),
        PairTask::new("held_neq_id_hi", Prog2::new(Id, Id), Prog2::new(Id, Hi)),
        PairTask::new("held_neq_xor3_xor12", Prog2::new(Id, Xor3), Prog2::new(Id, Xor12)),
        PairTask::new("held_neq_dbl_shr", Prog2::new(Id, Dbl), Prog2::new(Id, Shr)),
        PairTask::new("held_neq_inc_dbl_order", Prog2::new(Inc, Dbl), Prog2::new(Dbl, Inc)),
        PairTask::new("held_neq_dec_not_order", Prog2::new(Dec, Not), Prog2::new(Not, Dec)),
        PairTask::new("held_neq_ror_inc_order", Prog2::new(Ror, Inc), Prog2::new(Inc, Ror)),
        PairTask::new("held_neq_shr_xor8_order", Prog2::new(Shr, Xor8), Prog2::new(Xor8, Shr)),
        PairTask::new("held_neq_lo_xor8", Prog2::new(Id, Lo), Prog2::new(Id, Xor8)),
        PairTask::new("held_neq_hi_swap2", Prog2::new(Id, Hi), Prog2::new(Id, Swap2)),
        PairTask::new("held_neq_neg_inc_order", Prog2::new(Neg, Inc), Prog2::new(Inc, Neg)),
    ];
    debug_assert_eq!(pairs.iter().filter(|p| p.expected_equiv).count(), 12);
    debug_assert_eq!(pairs.iter().filter(|p| !p.expected_equiv).count(), 12);
    pairs
}

pub fn assert_disjoint_corpora(train: &[PairTask], held_out: &[PairTask]) -> Result<(), String> {
    let mut train_codes = BTreeSet::new();
    let mut train_unordered = BTreeSet::new();
    for p in train {
        if !train_codes.insert(p.packed16()) {
            return Err(format!("duplicate pair in train: {}", p.name));
        }
        if !train_unordered.insert(p.canonical_unordered_pair()) {
            return Err(format!("duplicate unordered pair in train: {}", p.name));
        }
    }
    let mut held_codes = BTreeSet::new();
    let mut held_unordered = BTreeSet::new();
    for p in held_out {
        if !held_codes.insert(p.packed16()) {
            return Err(format!("duplicate pair in held_out: {}", p.name));
        }
        if !held_unordered.insert(p.canonical_unordered_pair()) {
            return Err(format!("duplicate unordered pair in held_out: {}", p.name));
        }
        if train_codes.contains(&p.packed16())
            || train_unordered.contains(&p.canonical_unordered_pair())
        {
            return Err(format!("overlap between train and held_out on {}", p.name));
        }
    }
    Ok(())
}
