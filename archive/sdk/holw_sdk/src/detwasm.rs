//! Untrusted DetWasm parser, fuel-metered interpreter, persistent instance runner,
//! and DetVm lifting helpers relocated from `core/src/wasm.rs` ahead of PR-50.
//!
//! Zero external crate dependencies and zero imports from `holw_core`.

use std::collections::HashSet;

pub const MAX_MEM_PAGES: u32 = 4096;
pub const DEFAULT_MAX_MEM_PAGES: u32 = 64;
pub const PAGE_ALLOC_FUEL: u64 = 1024;
const PAGE_SIZE: usize = 65_536;
const DIRTY_WORDS: usize = (MAX_MEM_PAGES as usize) / 64;
const MAX_CALL_DEPTH: usize = 256;
const MAX_TABLE_ELEMS: u32 = 16_384;
const MAX_LOCALS: usize = 4096;
const MAX_WASM_BYTES: usize = 8 * 1024 * 1024;
const MAX_CTRL_DEPTH: usize = 1024;
const MAX_STACK_HEIGHT: usize = 65_536;
const MAX_LABELS: usize = 16_384;
const MAX_TYPES: usize = 16_384;
const MAX_FUNCS: usize = 16_384;
const MAX_GLOBALS: usize = 16_384;
const MAX_EXPORTS: usize = 16_384;
const MAX_TOTAL_LOCALS: usize = 1_048_576;
const MAX_TOTAL_OPS: usize = 4_194_304;
const MAX_BR_TABLE: usize = 65_536;
const MAX_DATA_SEGS: usize = 16_384;
const MAX_BRIDGE_OPS: usize = 4096;
const MAX_BRIDGE_NODES: usize = 16_384;
const MAX_BRIDGE_TREE_SIZE: u32 = 16_384;
const MAX_BRIDGE_DEPTH: u16 = 512;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValType {
    I32,
    I64,
    V128,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Val {
    I32(u32),
    I64(u64),
    V128([u8; 16]),
}

impl Val {
    #[inline(always)]
    pub fn val_type(self) -> ValType {
        match self {
            Val::I32(_) => ValType::I32,
            Val::I64(_) => ValType::I64,
            Val::V128(_) => ValType::V128,
        }
    }

    #[inline(always)]
    pub fn zero(ty: ValType) -> Val {
        match ty {
            ValType::I32 => Val::I32(0),
            ValType::I64 => Val::I64(0),
            ValType::V128 => Val::V128([0u8; 16]),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseError {
    BadHeader,
    UnexpectedEof,
    ForbiddenFloat,
    ForbiddenImport,
    ForbiddenExtension(u8),
    UnsupportedOpcode(u8),
    UnsupportedSection(u8),
    BadModule(&'static str),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Trap {
    Unreachable,
    OutOfFuel,
    StackUnderflow,
    TypeMismatch,
    BadLocal,
    BadGlobal,
    BadFunc,
    BadIndirectCall,
    OutOfBounds,
    DivByZero,
    IntOverflow,
    CallDepthExceeded,
}

impl Trap {
    /// Alias for [`Trap::OutOfBounds`] used by persistent-instance memory helpers.
    #[allow(non_upper_case_globals)]
    pub const MemoryOutOfBounds: Trap = Trap::OutOfBounds;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmOutcome {
    Ok(Option<Val>),
    Trap(Trap),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunResult {
    pub outcome: VmOutcome,
    pub fuel_used: u64,
    pub memory: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmMemoryConfig {
    pub max_mem_pages: u32,
    pub page_alloc_fuel: u64,
}

impl Default for VmMemoryConfig {
    #[inline]
    fn default() -> Self {
        Self::default_4mib()
    }
}

impl VmMemoryConfig {
    pub const LEGACY_V1: Self = Self {
        max_mem_pages: DEFAULT_MAX_MEM_PAGES,
        page_alloc_fuel: 0,
    };

    #[inline]
    pub const fn default_4mib() -> Self {
        Self {
            max_mem_pages: DEFAULT_MAX_MEM_PAGES,
            page_alloc_fuel: PAGE_ALLOC_FUEL,
        }
    }

    #[inline]
    pub const fn with_max_pages(max_pages: u32) -> Self {
        let clamped = if max_pages > MAX_MEM_PAGES {
            MAX_MEM_PAGES
        } else {
            max_pages
        };
        Self {
            max_mem_pages: clamped,
            page_alloc_fuel: PAGE_ALLOC_FUEL,
        }
    }

    #[inline]
    pub const fn legacy_v1() -> Self {
        Self::LEGACY_V1
    }
}

// ============================================================================
// Pure VM helper decisions (relocated from core/src/decisions.rs)
// ============================================================================

#[inline(always)]
fn access_ok(base: u32, offset: u32, width: u32, len: u64) -> bool {
    u64::from(base) + u64::from(offset) + u64::from(width) <= len
}

#[inline(always)]
fn clear_page(page: &mut [u8]) {
    page.fill(0);
}

#[inline(always)]
fn charge(used: u64, cost: u64, fuel: u64) -> Option<u64> {
    if used <= fuel && cost <= fuel - used {
        Some(used + cost)
    } else {
        None
    }
}

// ============================================================================
// DetWasm ALU ISA (relocated from core/src/isa.rs)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpcodeSpec {
    pub byte: u8,
    pub op: AluOp,
    pub sym_name: &'static str,
    pub arity: u8,
}

#[inline]
fn popcount(mut x: u64) -> u32 {
    x = x.wrapping_sub(x.wrapping_shr(1) & 0x5555_5555_5555_5555);
    x = (x & 0x3333_3333_3333_3333).wrapping_add(x.wrapping_shr(2) & 0x3333_3333_3333_3333);
    x = x.wrapping_add(x.wrapping_shr(4)) & 0x0f0f_0f0f_0f0f_0f0f;
    x.wrapping_mul(0x0101_0101_0101_0101).wrapping_shr(56) as u32
}

#[inline]
fn div_s32(a: u32, b: u32) -> Result<u32, Trap> {
    if b == 0 {
        return Err(Trap::DivByZero);
    }
    if a == i32::MIN as u32 && b == u32::MAX {
        return Err(Trap::IntOverflow);
    }
    match (a as i32).checked_div(b as i32) {
        Some(q) => Ok(q as u32),
        None => Err(Trap::IntOverflow),
    }
}

#[inline]
fn rem_s32(a: u32, b: u32) -> Result<u32, Trap> {
    if b == 0 {
        return Err(Trap::DivByZero);
    }
    if a == i32::MIN as u32 && b == u32::MAX {
        return Ok(0);
    }
    match (a as i32).checked_rem(b as i32) {
        Some(r) => Ok(r as u32),
        None => Ok(0),
    }
}

#[inline]
fn div_s64(a: u64, b: u64) -> Result<u64, Trap> {
    if b == 0 {
        return Err(Trap::DivByZero);
    }
    if a == i64::MIN as u64 && b == u64::MAX {
        return Err(Trap::IntOverflow);
    }
    match (a as i64).checked_div(b as i64) {
        Some(q) => Ok(q as u64),
        None => Err(Trap::IntOverflow),
    }
}

#[inline]
fn rem_s64(a: u64, b: u64) -> Result<u64, Trap> {
    if b == 0 {
        return Err(Trap::DivByZero);
    }
    if a == i64::MIN as u64 && b == u64::MAX {
        return Ok(0);
    }
    match (a as i64).checked_rem(b as i64) {
        Some(r) => Ok(r as u64),
        None => Ok(0),
    }
}

macro_rules! define_det_wasm_isa {
    (@arity u32_1) => { 1 };
    (@arity u32_2) => { 2 };
    (@arity u32_2_try) => { 2 };
    (@arity u64_to_u32) => { 1 };
    (@arity u64_2_to_u32) => { 2 };
    (@arity u64_1) => { 1 };
    (@arity u64_2) => { 2 };
    (@arity u64_2_try) => { 2 };
    (@arity u32_to_u64) => { 1 };

    (@wide u32_1) => { false };
    (@wide u32_2) => { false };
    (@wide u32_2_try) => { false };
    (@wide u32_to_u64) => { false };
    (@wide $other:ident) => { true };

    (@eval u32_1, $x:ident, $y:ident, $a:ident, $e:expr) => {{ let $a = $x as u32; Val::I32($e) }};
    (@eval u32_2, $x:ident, $y:ident, $a:ident, $b:ident, $e:expr) => {{ let ($a, $b) = ($x as u32, $y as u32); Val::I32($e) }};
    (@eval u32_2_try, $x:ident, $y:ident, $a:ident, $b:ident, $e:expr) => {{ let ($a, $b) = ($x as u32, $y as u32); Val::I32($e?) }};
    (@eval u64_to_u32, $x:ident, $y:ident, $a:ident, $e:expr) => {{ let $a = $x; Val::I32($e) }};
    (@eval u64_2_to_u32, $x:ident, $y:ident, $a:ident, $b:ident, $e:expr) => {{ let ($a, $b) = ($x, $y); Val::I32($e) }};
    (@eval u64_1, $x:ident, $y:ident, $a:ident, $e:expr) => {{ let $a = $x; Val::I64($e) }};
    (@eval u64_2, $x:ident, $y:ident, $a:ident, $b:ident, $e:expr) => {{ let ($a, $b) = ($x, $y); Val::I64($e) }};
    (@eval u64_2_try, $x:ident, $y:ident, $a:ident, $b:ident, $e:expr) => {{ let ($a, $b) = ($x, $y); Val::I64($e?) }};
    (@eval u32_to_u64, $x:ident, $y:ident, $a:ident, $e:expr) => {{ let $a = $x as u32; Val::I64($e) }};

    ($( $byte:literal => $name:ident ($sym:literal) : $sig:ident => |$a:ident $(, $b:ident)?| $body:expr ),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum AluOp { $( $name, )* }

        pub const ALU_TABLE: &[OpcodeSpec] = &[
            $( OpcodeSpec { byte: $byte, op: AluOp::$name, sym_name: $sym, arity: define_det_wasm_isa!(@arity $sig) }, )*
        ];

        #[inline]
        pub fn decode_alu(byte: u8) -> Option<AluOp> {
            match byte { $( $byte => Some(AluOp::$name), )* _ => None }
        }

        #[inline(always)]
        fn operands(op: AluOp) -> (bool, bool) {
            match op { $( AluOp::$name => (define_det_wasm_isa!(@wide $sig), define_det_wasm_isa!(@arity $sig) == 2), )* }
        }

        #[inline(always)]
        fn eval_bits(op: AluOp, x: u64, y: u64) -> Result<Val, Trap> {
            Ok(match op { $( AluOp::$name => define_det_wasm_isa!(@eval $sig, x, y, $a, $($b,)? $body), )* })
        }

        #[inline(always)]
        fn eval_alu_floor(op: AluOp, stack: &mut Vec<Val>, floor: usize) -> Result<(), Trap> {
            let (wide, binary) = operands(op);
            let y = if !binary { 0 } else if wide { pop_i64(stack, floor)? } else { pop_i32(stack, floor)? as u64 };
            let n = stack.len();
            if n <= floor { return Err(Trap::StackUnderflow); }
            let x = match (wide, stack[n - 1]) {
                (false, Val::I32(v)) => v as u64,
                (true, Val::I64(v)) => v,
                _ => return Err(Trap::TypeMismatch),
            };
            stack[n - 1] = eval_bits(op, x, y)?;
            Ok(())
        }

        #[inline(always)]
        pub fn eval_alu(op: AluOp, stack: &mut Vec<Val>) -> Result<(), Trap> {
            eval_alu_floor(op, stack, 0)
        }
    };
}

define_det_wasm_isa! {
    0x45 => I32Eqz("i32.eqz") : u32_1 => |a| u32::from(a == 0),
    0x46 => I32Eq("i32.eq") : u32_2 => |a, b| u32::from(a == b),
    0x47 => I32Ne("i32.ne") : u32_2 => |a, b| u32::from(a != b),
    0x48 => I32LtS("i32.lt_s") : u32_2 => |a, b| u32::from((a as i32) < (b as i32)),
    0x49 => I32LtU("i32.lt_u") : u32_2 => |a, b| u32::from(a < b),
    0x4a => I32GtS("i32.gt_s") : u32_2 => |a, b| u32::from((a as i32) > (b as i32)),
    0x4b => I32GtU("i32.gt_u") : u32_2 => |a, b| u32::from(a > b),
    0x4c => I32LeS("i32.le_s") : u32_2 => |a, b| u32::from((a as i32) <= (b as i32)),
    0x4d => I32LeU("i32.le_u") : u32_2 => |a, b| u32::from(a <= b),
    0x4e => I32GeS("i32.ge_s") : u32_2 => |a, b| u32::from((a as i32) >= (b as i32)),
    0x4f => I32GeU("i32.ge_u") : u32_2 => |a, b| u32::from(a >= b),

    0x50 => I64Eqz("i64.eqz") : u64_to_u32 => |a| u32::from(a == 0),
    0x51 => I64Eq("i64.eq") : u64_2_to_u32 => |a, b| u32::from(a == b),
    0x52 => I64Ne("i64.ne") : u64_2_to_u32 => |a, b| u32::from(a != b),
    0x53 => I64LtS("i64.lt_s") : u64_2_to_u32 => |a, b| u32::from((a as i64) < (b as i64)),
    0x54 => I64LtU("i64.lt_u") : u64_2_to_u32 => |a, b| u32::from(a < b),
    0x55 => I64GtS("i64.gt_s") : u64_2_to_u32 => |a, b| u32::from((a as i64) > (b as i64)),
    0x56 => I64GtU("i64.gt_u") : u64_2_to_u32 => |a, b| u32::from(a > b),
    0x57 => I64LeS("i64.le_s") : u64_2_to_u32 => |a, b| u32::from((a as i64) <= (b as i64)),
    0x58 => I64LeU("i64.le_u") : u64_2_to_u32 => |a, b| u32::from(a <= b),
    0x59 => I64GeS("i64.ge_s") : u64_2_to_u32 => |a, b| u32::from((a as i64) >= (b as i64)),
    0x5a => I64GeU("i64.ge_u") : u64_2_to_u32 => |a, b| u32::from(a >= b),

    0x67 => I32Clz("i32.clz") : u32_1 => |a| a.leading_zeros(),
    0x68 => I32Ctz("i32.ctz") : u32_1 => |a| 32u32.wrapping_sub((a & 0u32.wrapping_sub(a)).wrapping_sub(1).leading_zeros()),
    0x69 => I32Popcnt("i32.popcnt") : u32_1 => |a| popcount(a as u64),
    0x6a => I32Add("i32.add") : u32_2 => |a, b| a.wrapping_add(b),
    0x6b => I32Sub("i32.sub") : u32_2 => |a, b| a.wrapping_sub(b),
    0x6c => I32Mul("i32.mul") : u32_2 => |a, b| a.wrapping_mul(b),
    0x6d => I32DivS("i32.div_s") : u32_2_try => |a, b| div_s32(a, b),
    0x6e => I32DivU("i32.div_u") : u32_2_try => |a, b| a.checked_div(b).ok_or(Trap::DivByZero),
    0x6f => I32RemS("i32.rem_s") : u32_2_try => |a, b| rem_s32(a, b),
    0x70 => I32RemU("i32.rem_u") : u32_2_try => |a, b| a.checked_rem(b).ok_or(Trap::DivByZero),
    0x71 => I32And("i32.and") : u32_2 => |a, b| a & b,
    0x72 => I32Or("i32.or") : u32_2 => |a, b| a | b,
    0x73 => I32Xor("i32.xor") : u32_2 => |a, b| a ^ b,
    0x74 => I32Shl("i32.shl") : u32_2 => |a, b| a.wrapping_shl(b),
    0x75 => I32ShrS("i32.shr_s") : u32_2 => |a, b| ((a as i32).wrapping_shr(b)) as u32,
    0x76 => I32ShrU("i32.shr_u") : u32_2 => |a, b| a.wrapping_shr(b),
    0x77 => I32Rotl("i32.rotl") : u32_2 => |a, b| a.rotate_left(b),
    0x78 => I32Rotr("i32.rotr") : u32_2 => |a, b| a.rotate_right(b),

    0x79 => I64Clz("i64.clz") : u64_1 => |a| a.leading_zeros() as u64,
    0x7a => I64Ctz("i64.ctz") : u64_1 => |a| 64u32.wrapping_sub((a & 0u64.wrapping_sub(a)).wrapping_sub(1).leading_zeros()) as u64,
    0x7b => I64Popcnt("i64.popcnt") : u64_1 => |a| popcount(a) as u64,
    0x7c => I64Add("i64.add") : u64_2 => |a, b| a.wrapping_add(b),
    0x7d => I64Sub("i64.sub") : u64_2 => |a, b| a.wrapping_sub(b),
    0x7e => I64Mul("i64.mul") : u64_2 => |a, b| a.wrapping_mul(b),
    0x7f => I64DivS("i64.div_s") : u64_2_try => |a, b| div_s64(a, b),
    0x80 => I64DivU("i64.div_u") : u64_2_try => |a, b| a.checked_div(b).ok_or(Trap::DivByZero),
    0x81 => I64RemS("i64.rem_s") : u64_2_try => |a, b| rem_s64(a, b),
    0x82 => I64RemU("i64.rem_u") : u64_2_try => |a, b| a.checked_rem(b).ok_or(Trap::DivByZero),
    0x83 => I64And("i64.and") : u64_2 => |a, b| a & b,
    0x84 => I64Or("i64.or") : u64_2 => |a, b| a | b,
    0x85 => I64Xor("i64.xor") : u64_2 => |a, b| a ^ b,
    0x86 => I64Shl("i64.shl") : u64_2 => |a, b| a.wrapping_shl(b as u32),
    0x87 => I64ShrS("i64.shr_s") : u64_2 => |a, b| ((a as i64).wrapping_shr(b as u32)) as u64,
    0x88 => I64ShrU("i64.shr_u") : u64_2 => |a, b| a.wrapping_shr(b as u32),
    0x89 => I64Rotl("i64.rotl") : u64_2 => |a, b| a.rotate_left(b as u32),
    0x8a => I64Rotr("i64.rotr") : u64_2 => |a, b| a.rotate_right(b as u32),

    0xa7 => I32WrapI64("i32.wrap_i64") : u64_to_u32 => |a| a as u32,
    0xac => I64ExtendI32S("i64.extend_i32_s") : u32_to_u64 => |a| (a as i32 as i64) as u64,
    0xad => I64ExtendI32U("i64.extend_i32_u") : u32_to_u64 => |a| a as u64,
    0xc0 => I32Extend8S("i32.extend8_s") : u32_1 => |a| (a as i8 as i32) as u32,
    0xc1 => I32Extend16S("i32.extend16_s") : u32_1 => |a| (a as i16 as i32) as u32,
    0xc2 => I64Extend8S("i64.extend8_s") : u64_1 => |a| (a as i8 as i64) as u64,
    0xc3 => I64Extend16S("i64.extend16_s") : u64_1 => |a| (a as i16 as i64) as u64,
    0xc4 => I64Extend32S("i64.extend32_s") : u64_1 => |a| (a as i32 as i64) as u64,
}

// ============================================================================
// Lift ALU enums (relocated from core/src/wasm_axioms.rs)
// ============================================================================

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BlockAluOp {
    I32Eqz = 0,
    I32Eq = 1,
    I32Ne = 2,
    I32LtS = 3,
    I32LtU = 4,
    I32GtU = 5,
    I32LeS = 6,
    I32LeU = 7,
    I32GeU = 8,
    I32Add = 9,
    I32Sub = 10,
    I32Mul = 11,
    I32And = 12,
    I32Or = 13,
    I32Xor = 14,
    I32Shl = 15,
    I32ShrU = 16,
}

impl BlockAluOp {
    #[inline]
    pub const fn from_alu_op(op: AluOp) -> Option<Self> {
        match op {
            AluOp::I32Eqz => Some(Self::I32Eqz),
            AluOp::I32Eq => Some(Self::I32Eq),
            AluOp::I32Ne => Some(Self::I32Ne),
            AluOp::I32LtS => Some(Self::I32LtS),
            AluOp::I32LtU => Some(Self::I32LtU),
            AluOp::I32GtU => Some(Self::I32GtU),
            AluOp::I32LeS => Some(Self::I32LeS),
            AluOp::I32LeU => Some(Self::I32LeU),
            AluOp::I32GeU => Some(Self::I32GeU),
            AluOp::I32Add => Some(Self::I32Add),
            AluOp::I32Sub => Some(Self::I32Sub),
            AluOp::I32Mul => Some(Self::I32Mul),
            AluOp::I32And => Some(Self::I32And),
            AluOp::I32Or => Some(Self::I32Or),
            AluOp::I32Xor => Some(Self::I32Xor),
            AluOp::I32Shl => Some(Self::I32Shl),
            AluOp::I32ShrU => Some(Self::I32ShrU),
            _ => None,
        }
    }

    #[inline]
    pub const fn from_opcode_byte(b: u8) -> Option<Self> {
        match b {
            0x45 => Some(Self::I32Eqz),
            0x46 => Some(Self::I32Eq),
            0x47 => Some(Self::I32Ne),
            0x48 => Some(Self::I32LtS),
            0x49 => Some(Self::I32LtU),
            0x4b => Some(Self::I32GtU),
            0x4c => Some(Self::I32LeS),
            0x4d => Some(Self::I32LeU),
            0x4f => Some(Self::I32GeU),
            0x6a => Some(Self::I32Add),
            0x6b => Some(Self::I32Sub),
            0x6c => Some(Self::I32Mul),
            0x71 => Some(Self::I32And),
            0x72 => Some(Self::I32Or),
            0x73 => Some(Self::I32Xor),
            0x74 => Some(Self::I32Shl),
            0x76 => Some(Self::I32ShrU),
            _ => None,
        }
    }

    #[inline]
    pub const fn opcode_byte(self) -> u8 {
        match self {
            Self::I32Eqz => 0x45,
            Self::I32Eq => 0x46,
            Self::I32Ne => 0x47,
            Self::I32LtS => 0x48,
            Self::I32LtU => 0x49,
            Self::I32GtU => 0x4b,
            Self::I32LeS => 0x4c,
            Self::I32LeU => 0x4d,
            Self::I32GeU => 0x4f,
            Self::I32Add => 0x6a,
            Self::I32Sub => 0x6b,
            Self::I32Mul => 0x6c,
            Self::I32And => 0x71,
            Self::I32Or => 0x72,
            Self::I32Xor => 0x73,
            Self::I32Shl => 0x74,
            Self::I32ShrU => 0x76,
        }
    }

    #[inline]
    pub const fn is_unary(self) -> bool {
        matches!(self, Self::I32Eqz)
    }

    #[inline]
    pub const fn eval(self, a: u32, b: u32) -> u32 {
        match self {
            Self::I32Eqz => (a == 0) as u32,
            Self::I32Eq => (a == b) as u32,
            Self::I32Ne => (a != b) as u32,
            Self::I32LtS => ((a as i32) < (b as i32)) as u32,
            Self::I32LtU => (a < b) as u32,
            Self::I32GtU => (a > b) as u32,
            Self::I32LeS => ((a as i32) <= (b as i32)) as u32,
            Self::I32LeU => (a <= b) as u32,
            Self::I32GeU => (a >= b) as u32,
            Self::I32Add => a.wrapping_add(b),
            Self::I32Sub => a.wrapping_sub(b),
            Self::I32Mul => a.wrapping_mul(b),
            Self::I32And => a & b,
            Self::I32Or => a | b,
            Self::I32Xor => a ^ b,
            Self::I32Shl => a.wrapping_shl(b),
            Self::I32ShrU => a.wrapping_shr(b),
        }
    }
}

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolicAluOp {
    I32Add = 0,
    I32Sub = 1,
    I32Mul = 2,
    I32Xor = 3,
    I32And = 4,
    I32Or = 5,
    I32Shl = 6,
    I32ShrU = 7,
    I32Eq = 8,
    I32Ne = 9,
    I32LtU = 10,
    I32LeS = 11,
    I32GeU = 12,
    I32Eqz = 13,
}

const SYMBOLIC_TO_ALU: [AluOp; 14] = [
    AluOp::I32Add,
    AluOp::I32Sub,
    AluOp::I32Mul,
    AluOp::I32Xor,
    AluOp::I32And,
    AluOp::I32Or,
    AluOp::I32Shl,
    AluOp::I32ShrU,
    AluOp::I32Eq,
    AluOp::I32Ne,
    AluOp::I32LtU,
    AluOp::I32LeS,
    AluOp::I32GeU,
    AluOp::I32Eqz,
];

impl SymbolicAluOp {
    pub const ALL: [Self; 14] = [
        Self::I32Add,
        Self::I32Sub,
        Self::I32Mul,
        Self::I32Xor,
        Self::I32And,
        Self::I32Or,
        Self::I32Shl,
        Self::I32ShrU,
        Self::I32Eq,
        Self::I32Ne,
        Self::I32LtU,
        Self::I32LeS,
        Self::I32GeU,
        Self::I32Eqz,
    ];

    #[inline]
    pub const fn to_alu_op(self) -> AluOp {
        SYMBOLIC_TO_ALU[self as usize]
    }

    #[inline]
    pub const fn to_tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub fn from_tag(tag: u8) -> Option<Self> {
        Self::ALL.get(tag as usize).copied()
    }

    #[inline]
    pub const fn is_unary(self) -> bool {
        matches!(self, Self::I32Eqz)
    }

    #[inline]
    pub const fn from_alu_op(op: AluOp) -> Option<Self> {
        match op {
            AluOp::I32Add => Some(Self::I32Add),
            AluOp::I32Sub => Some(Self::I32Sub),
            AluOp::I32Mul => Some(Self::I32Mul),
            AluOp::I32Xor => Some(Self::I32Xor),
            AluOp::I32And => Some(Self::I32And),
            AluOp::I32Or => Some(Self::I32Or),
            AluOp::I32Shl => Some(Self::I32Shl),
            AluOp::I32ShrU => Some(Self::I32ShrU),
            AluOp::I32Eq => Some(Self::I32Eq),
            AluOp::I32Ne => Some(Self::I32Ne),
            AluOp::I32LtU => Some(Self::I32LtU),
            AluOp::I32LeS => Some(Self::I32LeS),
            AluOp::I32GeU => Some(Self::I32GeU),
            AluOp::I32Eqz => Some(Self::I32Eqz),
            _ => None,
        }
    }

    #[inline]
    pub const fn opcode_byte(self) -> u8 {
        match self {
            Self::I32Eqz => 0x45,
            Self::I32Eq => 0x46,
            Self::I32Ne => 0x47,
            Self::I32LtU => 0x49,
            Self::I32LeS => 0x4c,
            Self::I32GeU => 0x4f,
            Self::I32Add => 0x6a,
            Self::I32Sub => 0x6b,
            Self::I32Mul => 0x6c,
            Self::I32And => 0x71,
            Self::I32Or => 0x72,
            Self::I32Xor => 0x73,
            Self::I32Shl => 0x74,
            Self::I32ShrU => 0x76,
        }
    }

    #[inline]
    pub const fn eval(self, a: u32, b: u32) -> u32 {
        match self {
            Self::I32Add => a.wrapping_add(b),
            Self::I32Sub => a.wrapping_sub(b),
            Self::I32Mul => a.wrapping_mul(b),
            Self::I32Xor => a ^ b,
            Self::I32And => a & b,
            Self::I32Or => a | b,
            Self::I32Shl => a.wrapping_shl(b),
            Self::I32ShrU => a.wrapping_shr(b),
            Self::I32Eq => (a == b) as u32,
            Self::I32Ne => (a != b) as u32,
            Self::I32LtU => (a < b) as u32,
            Self::I32LeS => ((a as i32) <= (b as i32)) as u32,
            Self::I32GeU => (a >= b) as u32,
            Self::I32Eqz => (a == 0) as u32,
        }
    }
}

// ============================================================================
// Reusable ephemeral scratch state
// ============================================================================

pub struct VmScratch {
    mem: Vec<u8>,
    dirty: [u64; DIRTY_WORDS],
    active_pages: u32,
    globals: Vec<Val>,
    stack: Vec<Val>,
    locals: Vec<Val>,
    frames: Vec<Frame>,
    labels: Vec<Label>,
}

impl Default for VmScratch {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl VmScratch {
    pub fn new() -> Self {
        Self {
            mem: Vec::new(),
            dirty: [0u64; DIRTY_WORDS],
            active_pages: 0,
            globals: Vec::new(),
            stack: Vec::new(),
            locals: Vec::new(),
            frames: Vec::new(),
            labels: Vec::new(),
        }
    }

    #[inline]
    pub fn capacity_bytes(&self) -> usize {
        self.mem.capacity()
    }

    #[inline]
    pub fn allocated_bytes(&self) -> usize {
        self.mem.len()
    }

    #[inline]
    pub fn active_pages(&self) -> u32 {
        self.active_pages
    }

    #[inline]
    pub fn active_memory(&self) -> &[u8] {
        let len = (self.active_pages as usize)
            .saturating_mul(PAGE_SIZE)
            .min(self.mem.len());
        &self.mem[..len]
    }

    #[inline]
    pub fn dirty_page_count(&self) -> u32 {
        let mut count = 0u32;
        for &w in &self.dirty {
            count += w.count_ones();
        }
        count
    }

    #[inline]
    pub fn is_page_dirty(&self, page: u32) -> bool {
        let p = page as usize;
        self.dirty
            .get(p >> 6)
            .is_some_and(|&w| (w & (1u64 << (p & 63))) != 0)
    }

    pub fn reset_dirty_pages(&mut self) {
        reset_dirty_pages_raw(&mut self.mem, &mut self.dirty);
    }

    fn prepare_memory(&mut self, min_pages: u32) {
        reset_dirty_pages_raw(&mut self.mem, &mut self.dirty);
        let needed = (min_pages as usize) * PAGE_SIZE;
        if needed > self.mem.len() {
            self.mem.resize(needed, 0);
        }
        self.active_pages = min_pages;
    }
}

#[inline(always)]
fn mark_page_dirty(dirty: &mut [u64; DIRTY_WORDS], page: usize) {
    if let Some(slot) = dirty.get_mut(page >> 6) {
        *slot |= 1u64 << (page & 63);
    }
}

#[inline(always)]
fn mark_range_dirty(dirty: &mut [u64; DIRTY_WORDS], start: usize, len: usize) {
    if len == 0 {
        return;
    }
    let first = start / PAGE_SIZE;
    let last = start.saturating_add(len - 1) / PAGE_SIZE;
    if first == last {
        mark_page_dirty(dirty, first);
    } else {
        let mut p = first;
        while p <= last {
            mark_page_dirty(dirty, p);
            p += 1;
        }
    }
}

fn reset_dirty_pages_raw(mem: &mut [u8], dirty: &mut [u64; DIRTY_WORDS]) {
    let mut word_idx = 0;
    while word_idx < DIRTY_WORDS {
        let mut bits = dirty[word_idx];
        dirty[word_idx] = 0;
        while bits != 0 {
            let bit = 63 - bits.leading_zeros();
            let page = (word_idx << 6) + bit as usize;
            let start = page * PAGE_SIZE;
            let end = start + PAGE_SIZE;
            if let Some(slice) = mem.get_mut(start..end) {
                clear_page(slice);
            }
            bits ^= 1u64 << bit;
        }
        word_idx += 1;
    }
}

// ============================================================================
// Module IR & parser
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct FuncType {
    params_start: u32,
    params_len: u16,
    result: Option<ValType>,
}

#[derive(Debug, Clone, Copy)]
struct GlobalDef {
    mutable: bool,
    init: Val,
}

#[derive(Debug, Clone)]
struct DataSegment {
    offset: usize,
    bytes: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExportKind {
    Func,
    Table,
    Memory,
    Global,
}

#[derive(Debug, Clone)]
struct Export {
    name: String,
    kind: ExportKind,
    index: u32,
}

#[derive(Debug, Clone, Copy)]
enum LoadKind {
    I32,
    I64,
    I32S8,
    I32U8,
    I32S16,
    I32U16,
    I64S8,
    I64U8,
    I64S16,
    I64U16,
    I64S32,
    I64U32,
    V128,
}

#[derive(Debug, Clone, Copy)]
enum StoreKind {
    I32,
    I64,
    I32_8,
    I32_16,
    I64_8,
    I64_16,
    I64_32,
    V128,
}

#[derive(Debug, Clone, Copy)]
enum SimdOp {
    I32x4Splat,
    I32x4ExtractLane(u8),
    I32x4ReplaceLane(u8),
    I32x4Eq,
    I32x4Ne,
    I32x4LtS,
    I32x4LtU,
    V128Not,
    V128And,
    V128Or,
    V128Xor,
    V128Bitselect,
    I32x4Shl,
    I32x4ShrS,
    I32x4ShrU,
    I32x4Add,
    I32x4Sub,
    I32x4Mul,
}

#[derive(Debug, Clone, Copy)]
enum Op {
    Unreachable,
    Nop,
    Block { end_pc: u32, result: Option<ValType> },
    Loop { result: Option<ValType> },
    If { else_pc: u32, end_pc: u32, result: Option<ValType> },
    Else { end_pc: u32 },
    End,
    Br(u32),
    BrIf(u32),
    BrTable { start: u32, len: u32, default: u32 },
    Return,
    Call(u32),
    CallIndirect(u32),
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    Load(LoadKind, u32),
    Store(StoreKind, u32),
    MemSize,
    MemGrow,
    MemCopy,
    MemFill,
    I32Const(u32),
    I64Const(u64),
    V128Const(u32),
    Alu(AluOp),
    Simd(SimdOp),
}

#[derive(Debug, Clone, Copy)]
struct CompiledFunc {
    type_idx: u32,
    ops_start: u32,
    ops_len: u32,
    locals_start: u32,
    locals_len: u16,
}

#[derive(Debug, Clone)]
pub struct DetModule {
    types: Vec<FuncType>,
    type_params: Vec<ValType>,
    funcs: Vec<CompiledFunc>,
    func_locals: Vec<ValType>,
    ops: Vec<Op>,
    br_tables: Vec<u32>,
    v128_consts: Vec<[u8; 16]>,
    globals: Vec<GlobalDef>,
    exports: Vec<Export>,
    table: Vec<Option<u32>>,
    has_memory: bool,
    mem_min: u32,
    mem_max: u32,
    data_segments: Vec<DataSegment>,
}

impl DetModule {
    #[inline]
    pub fn func_count(&self) -> usize {
        self.funcs.len()
    }

    #[inline]
    pub fn func_op_count(&self, func_idx: usize) -> Option<usize> {
        self.funcs.get(func_idx).map(|f| f.ops_len as usize)
    }

    #[inline(always)]
    fn params_of(&self, ft: FuncType) -> &[ValType] {
        let s = ft.params_start as usize;
        &self.type_params[s..s + ft.params_len as usize]
    }

    #[inline(always)]
    fn ops_of(&self, f: CompiledFunc) -> &[Op] {
        let s = f.ops_start as usize;
        &self.ops[s..s + f.ops_len as usize]
    }

    #[inline(always)]
    fn locals_of(&self, f: CompiledFunc) -> &[ValType] {
        let s = f.locals_start as usize;
        &self.func_locals[s..s + f.locals_len as usize]
    }

    #[inline]
    fn types_equal(&self, a: usize, b: usize) -> bool {
        let (ta, tb) = (self.types[a], self.types[b]);
        ta.result == tb.result && self.params_of(ta) == self.params_of(tb)
    }
}

#[inline(always)]
fn ensure(cond: bool, msg: &'static str) -> Result<(), ParseError> {
    if cond {
        Ok(())
    } else {
        Err(ParseError::BadModule(msg))
    }
}

#[inline(always)]
fn ensure_trap(cond: bool, trap: Trap) -> Result<(), Trap> {
    if cond {
        Ok(())
    } else {
        Err(trap)
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    #[inline(always)]
    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }
    #[inline(always)]
    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    #[inline(always)]
    fn read_u8(&mut self) -> Result<u8, ParseError> {
        let b = *self.bytes.get(self.pos).ok_or(ParseError::UnexpectedEof)?;
        self.pos += 1;
        Ok(b)
    }

    #[inline(always)]
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ParseError> {
        let end = self.pos.checked_add(len).ok_or(ParseError::UnexpectedEof)?;
        if end > self.bytes.len() {
            return Err(ParseError::UnexpectedEof);
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    #[inline]
    fn read_u32(&mut self) -> Result<u32, ParseError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            return Ok(u32::from(b0));
        }
        let (mut res, mut shift) = (u32::from(b0 & 0x7f), 7u32);
        for _ in 1..5 {
            let b = self.read_u8()?;
            ensure(!(shift == 28 && b > 0x0f), "u32 leb128 overflow")?;
            res |= u32::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err(ParseError::BadModule("u32 leb128 too long"))
    }

    #[inline]
    fn read_signed(&mut self, bits: u32) -> Result<i64, ParseError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            let mut v = u64::from(b0 & 0x7f);
            if b0 & 0x40 != 0 {
                v |= !0u64 << 7;
            }
            return Ok(v as i64);
        }
        let max_bytes = bits.div_ceil(7);
        let (mut res, mut shift) = (u64::from(b0 & 0x7f), 7u32);
        for idx in 1..max_bytes {
            let b = self.read_u8()?;
            if idx + 1 == max_bytes {
                let rem = bits - shift;
                let sign_mask = 1u8 << (rem - 1);
                let unused = 0x7fu8 & !((1u8 << rem) - 1);
                let (sign, upper) = (b & sign_mask, b & unused);
                ensure(
                    (b & 0x80) == 0 && ((sign == 0 && upper == 0) || (sign != 0 && upper == unused)),
                    "signed leb128 overflow",
                )?;
            }
            res |= u64::from(b & 0x7f) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0u64 << shift;
                }
                return Ok(res as i64);
            }
        }
        Err(ParseError::BadModule("signed leb128 too long"))
    }

    fn read_val_type(&mut self) -> Result<ValType, ParseError> {
        match self.read_u8()? {
            0x7f => Ok(ValType::I32),
            0x7e => Ok(ValType::I64),
            0x7b => Ok(ValType::V128),
            0x7d | 0x7c => Err(ParseError::ForbiddenFloat),
            _ => Err(ParseError::BadModule("unsupported value type")),
        }
    }

    fn read_limits(&mut self) -> Result<(u32, Option<u32>), ParseError> {
        match self.read_u8()? {
            0x00 => Ok((self.read_u32()?, None)),
            0x01 => {
                let (min, max) = (self.read_u32()?, self.read_u32()?);
                ensure(max >= min, "limits max < min")?;
                Ok((min, Some(max)))
            }
            0x02 | 0x03 => Err(ParseError::ForbiddenExtension(0xfe)),
            _ => Err(ParseError::BadModule("invalid limits flags")),
        }
    }

    fn read_memarg(&mut self, max_align: u32) -> Result<u32, ParseError> {
        let (align, offset) = (self.read_u32()?, self.read_u32()?);
        ensure(align <= max_align, "memarg alignment exceeds width")?;
        Ok(offset)
    }

    fn read_name(&mut self) -> Result<String, ParseError> {
        let len = self.read_u32()? as usize;
        std::str::from_utf8(self.read_slice(len)?)
            .map(str::to_owned)
            .map_err(|_| ParseError::BadModule("invalid utf8 name"))
    }
}

fn eval_const_expr(
    r: &mut Reader<'_>,
    globals: &[GlobalDef],
    expected: ValType,
) -> Result<Val, ParseError> {
    let val = match r.read_u8()? {
        0x41 => Val::I32(r.read_signed(32)? as u32),
        0x42 => Val::I64(r.read_signed(64)? as u64),
        0x23 => {
            let g = globals
                .get(r.read_u32()? as usize)
                .ok_or(ParseError::BadModule("const global out of range"))?;
            ensure(!g.mutable, "const expr references mutable global")?;
            g.init
        }
        0x43 | 0x44 => return Err(ParseError::ForbiddenFloat),
        0xfd => {
            let sub = r.read_u32()?;
            if is_forbidden_float_simd_op(sub) {
                return Err(ParseError::ForbiddenFloat);
            }
            ensure(sub == 12, "unsupported v128 const expr")?;
            let mut bytes = [0u8; 16];
            bytes.copy_from_slice(r.read_slice(16)?);
            Val::V128(bytes)
        }
        _ => return Err(ParseError::BadModule("unsupported const expr opcode")),
    };
    ensure(r.read_u8()? == 0x0b, "const expr missing end")?;
    ensure(val.val_type() == expected, "const expr type mismatch")?;
    Ok(val)
}

#[inline(always)]
fn is_forbidden_float_op(op: u8) -> bool {
    matches!(
        op,
        0x2a | 0x2b | 0x38 | 0x39 | 0x43 | 0x44 | 0x5b..=0x66 | 0x8b..=0xa6 | 0xa8..=0xab | 0xae..=0xbf
    )
}

#[inline(always)]
fn is_forbidden_float_simd_op(sub: u32) -> bool {
    matches!(
        sub,
        0x13
            | 0x14
            | 0x1f..=0x22
            | 0x41..=0x4c
            | 0x5e
            | 0x5f
            | 0x67..=0x6a
            | 0x74
            | 0x75
            | 0x7a
            | 0x94
            | 0xe0..=0xff
            | 0x101..=0x108
            | 0x10d..=0x110
    )
}

#[derive(Clone, Copy)]
enum CtrlKind {
    Func,
    Block,
    Loop,
    If,
}

#[derive(Clone, Copy)]
struct CtrlFrame {
    kind: CtrlKind,
    op_idx: usize,
    else_idx: Option<usize>,
    result: Option<ValType>,
}

fn read_block_type(r: &mut Reader<'_>, types: &[FuncType]) -> Result<Option<ValType>, ParseError> {
    match r.read_u8()? {
        0x40 => Ok(None),
        0x7f => Ok(Some(ValType::I32)),
        0x7e => Ok(Some(ValType::I64)),
        0x7b => Ok(Some(ValType::V128)),
        0x7d | 0x7c => Err(ParseError::ForbiddenFloat),
        _ => {
            r.pos -= 1;
            let idx = r.read_signed(33)?;
            ensure(idx >= 0, "invalid block type")?;
            let ft = types
                .get(idx as usize)
                .ok_or(ParseError::BadModule("block type out of range"))?;
            ensure(ft.params_len == 0, "block parameters unsupported")?;
            Ok(ft.result)
        }
    }
}

struct ParsePools {
    ops: Vec<Op>,
    func_locals: Vec<ValType>,
    br_tables: Vec<u32>,
    v128_consts: Vec<[u8; 16]>,
    ctrl: Vec<CtrlFrame>,
}

struct ParseCtx<'a> {
    types: &'a [FuncType],
    func_count: usize,
    globals: &'a [GlobalDef],
    has_table: bool,
    has_memory: bool,
}

fn parse_func_body(
    body: &[u8],
    type_idx: u32,
    ctx: &ParseCtx<'_>,
    pools: &mut ParsePools,
) -> Result<CompiledFunc, ParseError> {
    let mut r = Reader::new(body);
    let func_type = ctx.types[type_idx as usize];
    let locals_start = u32::try_from(pools.func_locals.len())
        .map_err(|_| ParseError::BadModule("locals pool overflow"))?;
    let mut local_cnt = 0usize;
    for _ in 0..r.read_u32()? {
        let repeat = r.read_u32()? as usize;
        let ty = r.read_val_type()?;
        ensure(
            (func_type.params_len as usize)
                .saturating_add(local_cnt)
                .saturating_add(repeat)
                <= MAX_LOCALS,
            "too many locals",
        )?;
        ensure(
            pools.func_locals.len().saturating_add(repeat) <= MAX_TOTAL_LOCALS,
            "too many total locals",
        )?;
        pools.func_locals.resize(pools.func_locals.len() + repeat, ty);
        local_cnt += repeat;
    }
    let total_locals = func_type.params_len as u32 + local_cnt as u32;
    let ops_start = pools.ops.len();
    let ops_start_u32 =
        u32::try_from(ops_start).map_err(|_| ParseError::BadModule("ops pool overflow"))?;
    pools.ctrl.clear();
    pools.ctrl.push(CtrlFrame {
        kind: CtrlKind::Func,
        op_idx: 0,
        else_idx: None,
        result: func_type.result,
    });

    while !pools.ctrl.is_empty() {
        let byte = r.read_u8()?;
        if is_forbidden_float_op(byte) {
            return Err(ParseError::ForbiddenFloat);
        }
        match byte {
            0x00 => pools.ops.push(Op::Unreachable),
            0x01 => pools.ops.push(Op::Nop),
            0x02..=0x04 => {
                ensure(pools.ctrl.len() < MAX_CTRL_DEPTH, "control nesting too deep")?;
                let result = read_block_type(&mut r, ctx.types)?;
                let op_idx = pools.ops.len() - ops_start;
                let (kind, op) = match byte {
                    0x02 => (CtrlKind::Block, Op::Block { end_pc: 0, result }),
                    0x03 => (CtrlKind::Loop, Op::Loop { result }),
                    _ => (
                        CtrlKind::If,
                        Op::If {
                            else_pc: 0,
                            end_pc: 0,
                            result,
                        },
                    ),
                };
                pools.ops.push(op);
                pools.ctrl.push(CtrlFrame {
                    kind,
                    op_idx,
                    else_idx: None,
                    result,
                });
            }
            0x05 => {
                let top = pools
                    .ctrl
                    .last_mut()
                    .ok_or(ParseError::BadModule("unexpected else"))?;
                ensure(
                    matches!(top.kind, CtrlKind::If) && top.else_idx.is_none(),
                    "unexpected else",
                )?;
                top.else_idx = Some(pools.ops.len() - ops_start);
                pools.ops.push(Op::Else { end_pc: 0 });
            }
            0x0b => {
                let frame = pools
                    .ctrl
                    .pop()
                    .ok_or(ParseError::BadModule("unexpected end"))?;
                let end_pc = u32::try_from(pools.ops.len() - ops_start)
                    .map_err(|_| ParseError::BadModule("func too large"))?;
                match frame.kind {
                    CtrlKind::Block => {
                        pools.ops[ops_start + frame.op_idx] = Op::Block {
                            end_pc,
                            result: frame.result,
                        }
                    }
                    CtrlKind::If => {
                        ensure(
                            frame.else_idx.is_some() || frame.result.is_none(),
                            "if without else cannot return value",
                        )?;
                        pools.ops[ops_start + frame.op_idx] = Op::If {
                            else_pc: frame.else_idx.unwrap_or(0) as u32,
                            end_pc,
                            result: frame.result,
                        };
                        if let Some(ep) = frame.else_idx {
                            pools.ops[ops_start + ep] = Op::Else { end_pc };
                        }
                    }
                    CtrlKind::Loop | CtrlKind::Func => {}
                }
                pools.ops.push(Op::End);
            }
            0x0c | 0x0d => {
                let depth = r.read_u32()?;
                ensure((depth as usize) < pools.ctrl.len(), "invalid branch depth")?;
                pools.ops.push(if byte == 0x0c {
                    Op::Br(depth)
                } else {
                    Op::BrIf(depth)
                });
            }
            0x0e => {
                let count = r.read_u32()? as usize;
                if count > r.remaining() {
                    return Err(ParseError::UnexpectedEof);
                }
                ensure(
                    pools.br_tables.len().saturating_add(count) <= MAX_BR_TABLE,
                    "br_table too large",
                )?;
                let start = u32::try_from(pools.br_tables.len())
                    .map_err(|_| ParseError::BadModule("br_table overflow"))?;
                for _ in 0..count {
                    let d = r.read_u32()?;
                    ensure((d as usize) < pools.ctrl.len(), "invalid br_table depth")?;
                    pools.br_tables.push(d);
                }
                let default = r.read_u32()?;
                ensure(
                    (default as usize) < pools.ctrl.len(),
                    "invalid br_table default depth",
                )?;
                pools.ops.push(Op::BrTable {
                    start,
                    len: count as u32,
                    default,
                });
            }
            0x0f => pools.ops.push(Op::Return),
            0x10 => {
                let idx = r.read_u32()?;
                ensure((idx as usize) < ctx.func_count, "call index out of range")?;
                pools.ops.push(Op::Call(idx));
            }
            0x11 => {
                let (tidx, table_idx) = (r.read_u32()?, r.read_u32()?);
                ensure(
                    ctx.has_table && table_idx == 0 && (tidx as usize) < ctx.types.len(),
                    "invalid call_indirect",
                )?;
                pools.ops.push(Op::CallIndirect(tidx));
            }
            0x1a => pools.ops.push(Op::Drop),
            0x1b => pools.ops.push(Op::Select),
            0x20..=0x22 => {
                let idx = r.read_u32()?;
                ensure(idx < total_locals, "local index out of range")?;
                pools.ops.push(match byte {
                    0x20 => Op::LocalGet(idx),
                    0x21 => Op::LocalSet(idx),
                    _ => Op::LocalTee(idx),
                });
            }
            0x23 | 0x24 => {
                let idx = r.read_u32()?;
                let g = ctx
                    .globals
                    .get(idx as usize)
                    .ok_or(ParseError::BadModule("global index out of range"))?;
                ensure(byte == 0x23 || g.mutable, "cannot set immutable global")?;
                pools.ops.push(if byte == 0x23 {
                    Op::GlobalGet(idx)
                } else {
                    Op::GlobalSet(idx)
                });
            }
            0x28 | 0x29 | 0x2c..=0x35 => {
                ensure(ctx.has_memory, "memory load without memory")?;
                let (kind, align) = match byte {
                    0x28 => (LoadKind::I32, 2),
                    0x29 => (LoadKind::I64, 3),
                    0x2c => (LoadKind::I32S8, 0),
                    0x2d => (LoadKind::I32U8, 0),
                    0x2e => (LoadKind::I32S16, 1),
                    0x2f => (LoadKind::I32U16, 1),
                    0x30 => (LoadKind::I64S8, 0),
                    0x31 => (LoadKind::I64U8, 0),
                    0x32 => (LoadKind::I64S16, 1),
                    0x33 => (LoadKind::I64U16, 1),
                    0x34 => (LoadKind::I64S32, 2),
                    _ => (LoadKind::I64U32, 2),
                };
                pools.ops.push(Op::Load(kind, r.read_memarg(align)?));
            }
            0x36 | 0x37 | 0x3a..=0x3e => {
                ensure(ctx.has_memory, "memory store without memory")?;
                let (kind, align) = match byte {
                    0x36 => (StoreKind::I32, 2),
                    0x37 => (StoreKind::I64, 3),
                    0x3a => (StoreKind::I32_8, 0),
                    0x3b => (StoreKind::I32_16, 1),
                    0x3c => (StoreKind::I64_8, 0),
                    0x3d => (StoreKind::I64_16, 1),
                    _ => (StoreKind::I64_32, 2),
                };
                pools.ops.push(Op::Store(kind, r.read_memarg(align)?));
            }
            0x3f | 0x40 => {
                ensure(ctx.has_memory && r.read_u8()? == 0x00, "invalid memory.size/grow")?;
                pools.ops.push(if byte == 0x3f {
                    Op::MemSize
                } else {
                    Op::MemGrow
                });
            }
            0x41 => pools.ops.push(Op::I32Const(r.read_signed(32)? as u32)),
            0x42 => pools.ops.push(Op::I64Const(r.read_signed(64)? as u64)),
            0xfc => match r.read_u32()? {
                0x00..=0x07 => return Err(ParseError::ForbiddenFloat),
                0x0a => {
                    ensure(
                        ctx.has_memory && r.read_u8()? == 0x00 && r.read_u8()? == 0x00,
                        "invalid memory.copy",
                    )?;
                    pools.ops.push(Op::MemCopy);
                }
                0x0b => {
                    ensure(ctx.has_memory && r.read_u8()? == 0x00, "invalid memory.fill")?;
                    pools.ops.push(Op::MemFill);
                }
                _ => return Err(ParseError::ForbiddenExtension(0xfc)),
            },
            0xfd => {
                let sub = r.read_u32()?;
                if is_forbidden_float_simd_op(sub) {
                    return Err(ParseError::ForbiddenFloat);
                }
                match sub {
                    0 => {
                        ensure(ctx.has_memory, "memory load without memory")?;
                        pools.ops.push(Op::Load(LoadKind::V128, r.read_memarg(4)?));
                    }
                    11 => {
                        ensure(ctx.has_memory, "memory store without memory")?;
                        pools.ops.push(Op::Store(StoreKind::V128, r.read_memarg(4)?));
                    }
                    12 => {
                        let mut bytes = [0u8; 16];
                        bytes.copy_from_slice(r.read_slice(16)?);
                        let idx = u32::try_from(pools.v128_consts.len())
                            .map_err(|_| ParseError::BadModule("v128 pool overflow"))?;
                        pools.v128_consts.push(bytes);
                        pools.ops.push(Op::V128Const(idx));
                    }
                    17 => pools.ops.push(Op::Simd(SimdOp::I32x4Splat)),
                    27 => {
                        let lane = r.read_u8()?;
                        ensure(lane < 4, "invalid v128 lane index")?;
                        pools.ops.push(Op::Simd(SimdOp::I32x4ExtractLane(lane)));
                    }
                    28 => {
                        let lane = r.read_u8()?;
                        ensure(lane < 4, "invalid v128 lane index")?;
                        pools.ops.push(Op::Simd(SimdOp::I32x4ReplaceLane(lane)));
                    }
                    55 => pools.ops.push(Op::Simd(SimdOp::I32x4Eq)),
                    56 => pools.ops.push(Op::Simd(SimdOp::I32x4Ne)),
                    57 => pools.ops.push(Op::Simd(SimdOp::I32x4LtS)),
                    58 => pools.ops.push(Op::Simd(SimdOp::I32x4LtU)),
                    77 => pools.ops.push(Op::Simd(SimdOp::V128Not)),
                    78 => pools.ops.push(Op::Simd(SimdOp::V128And)),
                    80 => pools.ops.push(Op::Simd(SimdOp::V128Or)),
                    81 => pools.ops.push(Op::Simd(SimdOp::V128Xor)),
                    82 => pools.ops.push(Op::Simd(SimdOp::V128Bitselect)),
                    171 => pools.ops.push(Op::Simd(SimdOp::I32x4Shl)),
                    172 => pools.ops.push(Op::Simd(SimdOp::I32x4ShrS)),
                    173 => pools.ops.push(Op::Simd(SimdOp::I32x4ShrU)),
                    174 => pools.ops.push(Op::Simd(SimdOp::I32x4Add)),
                    177 => pools.ops.push(Op::Simd(SimdOp::I32x4Sub)),
                    181 => pools.ops.push(Op::Simd(SimdOp::I32x4Mul)),
                    _ => return Err(ParseError::ForbiddenExtension(0xfd)),
                }
            }
            0xfe => return Err(ParseError::ForbiddenExtension(0xfe)),
            other => pools
                .ops
                .push(Op::Alu(decode_alu(other).ok_or(ParseError::UnsupportedOpcode(other))?)),
        }
    }

    ensure(r.is_eof(), "trailing bytes in function body")?;
    ensure(pools.ops.len() <= MAX_TOTAL_OPS, "too many ops")?;
    let ops_len = u32::try_from(pools.ops.len() - ops_start)
        .map_err(|_| ParseError::BadModule("func too large"))?;
    Ok(CompiledFunc {
        type_idx,
        ops_start: ops_start_u32,
        ops_len,
        locals_start,
        locals_len: local_cnt as u16,
    })
}

pub fn parse_det_wasm(bytes: &[u8]) -> Result<DetModule, ParseError> {
    ensure(bytes.len() <= MAX_WASM_BYTES, "wasm module too large")?;
    if bytes.len() < 8 || &bytes[..8] != b"\0asm\x01\0\0\0" {
        return Err(ParseError::BadHeader);
    }
    let mut r = Reader::new(&bytes[8..]);
    let (mut types, mut type_params, mut func_types, mut funcs) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut globals, mut exports, mut table, mut data_segments) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut pools = ParsePools {
        ops: Vec::new(),
        func_locals: Vec::new(),
        br_tables: Vec::new(),
        v128_consts: Vec::new(),
        ctrl: Vec::new(),
    };
    let (mut has_table, mut has_memory, mut mem_min, mut mem_max, mut last_section) =
        (false, false, 0u32, 0u32, 0u8);

    while !r.is_eof() {
        let sec_id = r.read_u8()?;
        let sec_len = r.read_u32()? as usize;
        let payload = r.read_slice(sec_len)?;
        if sec_id == 0 {
            continue;
        }
        if sec_id == 2 {
            return Err(ParseError::ForbiddenImport);
        }
        ensure(sec_id > last_section, "out-of-order or duplicate section")?;
        last_section = sec_id;
        let mut sr = Reader::new(payload);

        match sec_id {
            1 => {
                let count = sr.read_u32()? as usize;
                ensure(count <= MAX_TYPES, "too many types")?;
                types.reserve(count.min(sr.remaining()).min(4096));
                for _ in 0..count {
                    ensure(sr.read_u8()? == 0x60, "expected func type 0x60")?;
                    let p_cnt = sr.read_u32()? as usize;
                    ensure(p_cnt <= MAX_LOCALS, "too many params")?;
                    ensure(
                        type_params.len().saturating_add(p_cnt) <= MAX_TOTAL_LOCALS,
                        "too many total params",
                    )?;
                    let params_start = u32::try_from(type_params.len())
                        .map_err(|_| ParseError::BadModule("params pool overflow"))?;
                    for _ in 0..p_cnt {
                        type_params.push(sr.read_val_type()?);
                    }
                    let r_cnt = sr.read_u32()? as usize;
                    ensure(r_cnt <= 1, "multi-value return unsupported")?;
                    let result = if r_cnt == 1 {
                        Some(sr.read_val_type()?)
                    } else {
                        None
                    };
                    types.push(FuncType {
                        params_start,
                        params_len: p_cnt as u16,
                        result,
                    });
                }
            }
            3 => {
                let count = sr.read_u32()? as usize;
                ensure(count <= MAX_FUNCS, "too many functions")?;
                func_types.reserve(count.min(sr.remaining()).min(4096));
                for _ in 0..count {
                    let tidx = sr.read_u32()?;
                    ensure((tidx as usize) < types.len(), "function type index out of range")?;
                    func_types.push(tidx);
                }
            }
            4 => {
                let count = sr.read_u32()?;
                ensure(count <= 1, "multiple tables unsupported")?;
                if count == 1 {
                    ensure(sr.read_u8()? == 0x70, "table elemtype must be funcref")?;
                    let (min, _) = sr.read_limits()?;
                    ensure(min <= MAX_TABLE_ELEMS, "table exceeds limit")?;
                    table = vec![None; min as usize];
                    has_table = true;
                }
            }
            5 => {
                let count = sr.read_u32()?;
                ensure(count <= 1, "multiple memories unsupported")?;
                if count == 1 {
                    let (min, max) = sr.read_limits()?;
                    ensure(min <= MAX_MEM_PAGES, "memory min exceeds MAX_MEM_PAGES")?;
                    has_memory = true;
                    mem_min = min;
                    mem_max = max.map_or(MAX_MEM_PAGES, |m| m.min(MAX_MEM_PAGES));
                }
            }
            6 => {
                let count = sr.read_u32()? as usize;
                ensure(count <= MAX_GLOBALS, "too many globals")?;
                globals.reserve(count.min(sr.remaining()).min(4096));
                for _ in 0..count {
                    let ty = sr.read_val_type()?;
                    let mutable = match sr.read_u8()? {
                        0x00 => false,
                        0x01 => true,
                        _ => return Err(ParseError::BadModule("invalid global mutability")),
                    };
                    let init = eval_const_expr(&mut sr, &globals, ty)?;
                    globals.push(GlobalDef { mutable, init });
                }
            }
            7 => {
                let count = sr.read_u32()? as usize;
                ensure(count <= MAX_EXPORTS, "too many exports")?;
                exports.reserve(count.min(sr.remaining()).min(4096));
                let mut seen: Option<HashSet<String>> = None;
                for _ in 0..count {
                    let name = sr.read_name()?;
                    if let Some(set) = seen.as_mut() {
                        ensure(set.insert(name.clone()), "duplicate export name")?;
                    } else if exports.iter().any(|e: &Export| e.name == name) {
                        return Err(ParseError::BadModule("duplicate export name"));
                    } else if exports.len() == 32 {
                        let mut set: HashSet<String> =
                            exports.iter().map(|e| e.name.clone()).collect();
                        set.insert(name.clone());
                        seen = Some(set);
                    }
                    let kind = match sr.read_u8()? {
                        0x00 => ExportKind::Func,
                        0x01 => ExportKind::Table,
                        0x02 => ExportKind::Memory,
                        0x03 => ExportKind::Global,
                        _ => return Err(ParseError::BadModule("invalid export kind")),
                    };
                    exports.push(Export {
                        name,
                        kind,
                        index: sr.read_u32()?,
                    });
                }
            }
            9 => {
                for _ in 0..sr.read_u32()? {
                    ensure(has_table && sr.read_u32()? == 0, "invalid element segment")?;
                    let Val::I32(off) = eval_const_expr(&mut sr, &globals, ValType::I32)? else {
                        return Err(ParseError::BadModule("element offset must be i32"));
                    };
                    let n = sr.read_u32()? as usize;
                    let end = (off as usize)
                        .checked_add(n)
                        .ok_or(ParseError::BadModule("element overflow"))?;
                    ensure(end <= table.len(), "element segment out of bounds")?;
                    for i in 0..n {
                        let fidx = sr.read_u32()?;
                        ensure(
                            (fidx as usize) < func_types.len(),
                            "element func index out of range",
                        )?;
                        table[off as usize + i] = Some(fidx);
                    }
                }
            }
            10 => {
                let count = sr.read_u32()? as usize;
                ensure(count == func_types.len(), "code count mismatch")?;
                funcs.reserve(count.min(4096));
                pools.ops.reserve(sr.remaining().min(4096));
                pools.ctrl.reserve(8);
                let ctx = ParseCtx {
                    types: &types,
                    func_count: func_types.len(),
                    globals: &globals,
                    has_table,
                    has_memory,
                };
                for &tidx in &func_types {
                    let body_len = sr.read_u32()? as usize;
                    let body = sr.read_slice(body_len)?;
                    funcs.push(parse_func_body(body, tidx, &ctx, &mut pools)?);
                }
            }
            11 => {
                let count = sr.read_u32()? as usize;
                ensure(count <= MAX_DATA_SEGS, "too many data segments")?;
                data_segments.reserve(count.min(sr.remaining()).min(4096));
                let mem_bytes = (mem_min as usize) * PAGE_SIZE;
                for _ in 0..count {
                    ensure(has_memory && sr.read_u32()? == 0, "invalid data segment")?;
                    let Val::I32(off) = eval_const_expr(&mut sr, &globals, ValType::I32)? else {
                        return Err(ParseError::BadModule("data offset must be i32"));
                    };
                    let len = sr.read_u32()? as usize;
                    let raw = sr.read_slice(len)?;
                    let end = (off as usize)
                        .checked_add(len)
                        .ok_or(ParseError::BadModule("data overflow"))?;
                    ensure(end <= mem_bytes, "data segment out of bounds")?;
                    data_segments.push(DataSegment {
                        offset: off as usize,
                        bytes: raw.to_vec(),
                    });
                }
            }
            other => return Err(ParseError::UnsupportedSection(other)),
        }
        ensure(sr.is_eof(), "trailing bytes in section")?;
    }

    ensure(funcs.len() == func_types.len(), "missing code section")?;
    for exp in &exports {
        let valid = match exp.kind {
            ExportKind::Func => (exp.index as usize) < funcs.len(),
            ExportKind::Table => has_table && exp.index == 0,
            ExportKind::Memory => has_memory && exp.index == 0,
            ExportKind::Global => (exp.index as usize) < globals.len(),
        };
        ensure(valid, "export index out of range")?;
    }
    Ok(DetModule {
        types,
        type_params,
        funcs,
        func_locals: pools.func_locals,
        ops: pools.ops,
        br_tables: pools.br_tables,
        v128_consts: pools.v128_consts,
        globals,
        exports,
        table,
        has_memory,
        mem_min,
        mem_max,
        data_segments,
    })
}

// ============================================================================
// Interpreter execution engine
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct Label {
    target_pc: u32,
    stack_height: u32,
    br_type: Option<ValType>,
    result_type: Option<ValType>,
    is_loop: bool,
}

impl Label {
    #[inline(always)]
    fn block(target_pc: u32, stack_height: usize, result: Option<ValType>) -> Self {
        Self {
            target_pc,
            stack_height: stack_height as u32,
            br_type: result,
            result_type: result,
            is_loop: false,
        }
    }

    #[inline(always)]
    fn loop_label(target_pc: u32, stack_height: usize, result: Option<ValType>) -> Self {
        Self {
            target_pc,
            stack_height: stack_height as u32,
            br_type: None,
            result_type: result,
            is_loop: true,
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct Frame {
    func_idx: u32,
    pc: u32,
    locals_base: u32,
    label_base: u32,
    stack_base: u32,
}

#[inline(always)]
fn push_val(stack: &mut Vec<Val>, v: Val) -> Result<(), Trap> {
    if stack.len() >= MAX_STACK_HEIGHT {
        return Err(Trap::CallDepthExceeded);
    }
    stack.push(v);
    Ok(())
}

#[inline(always)]
fn pop_val(stack: &mut Vec<Val>, floor: usize) -> Result<Val, Trap> {
    let n = stack.len();
    if n <= floor {
        return Err(Trap::StackUnderflow);
    }
    let v = stack[n - 1];
    stack.resize(n - 1, v);
    Ok(v)
}

#[inline(always)]
fn pop_i32(stack: &mut Vec<Val>, floor: usize) -> Result<u32, Trap> {
    if let Val::I32(v) = pop_val(stack, floor)? {
        Ok(v)
    } else {
        Err(Trap::TypeMismatch)
    }
}

#[inline(always)]
fn pop_i64(stack: &mut Vec<Val>, floor: usize) -> Result<u64, Trap> {
    if let Val::I64(v) = pop_val(stack, floor)? {
        Ok(v)
    } else {
        Err(Trap::TypeMismatch)
    }
}

#[inline(always)]
fn pop_v128(stack: &mut Vec<Val>, floor: usize) -> Result<[u8; 16], Trap> {
    if let Val::V128(v) = pop_val(stack, floor)? {
        Ok(v)
    } else {
        Err(Trap::TypeMismatch)
    }
}

#[inline(always)]
fn v128_to_i32x4(v: [u8; 16]) -> [u32; 4] {
    [
        u32::from_le_bytes([v[0], v[1], v[2], v[3]]),
        u32::from_le_bytes([v[4], v[5], v[6], v[7]]),
        u32::from_le_bytes([v[8], v[9], v[10], v[11]]),
        u32::from_le_bytes([v[12], v[13], v[14], v[15]]),
    ]
}

#[inline(always)]
fn i32x4_to_v128(lanes: [u32; 4]) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0..4].copy_from_slice(&lanes[0].to_le_bytes());
    out[4..8].copy_from_slice(&lanes[1].to_le_bytes());
    out[8..12].copy_from_slice(&lanes[2].to_le_bytes());
    out[12..16].copy_from_slice(&lanes[3].to_le_bytes());
    out
}

#[inline]
fn eval_simd(op: SimdOp, stack: &mut Vec<Val>, floor: usize) -> Result<(), Trap> {
    match op {
        SimdOp::I32x4Splat => {
            let x = pop_i32(stack, floor)?;
            stack.push(Val::V128(i32x4_to_v128([x, x, x, x])));
        }
        SimdOp::I32x4ExtractLane(lane) => {
            let v = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::I32(v[lane as usize]));
        }
        SimdOp::I32x4ReplaceLane(lane) => {
            let x = pop_i32(stack, floor)?;
            let mut v = v128_to_i32x4(pop_v128(stack, floor)?);
            v[lane as usize] = x;
            stack.push(Val::V128(i32x4_to_v128(v)));
        }
        SimdOp::I32x4Eq => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                if a[0] == b[0] { u32::MAX } else { 0 },
                if a[1] == b[1] { u32::MAX } else { 0 },
                if a[2] == b[2] { u32::MAX } else { 0 },
                if a[3] == b[3] { u32::MAX } else { 0 },
            ])));
        }
        SimdOp::I32x4Ne => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                if a[0] != b[0] { u32::MAX } else { 0 },
                if a[1] != b[1] { u32::MAX } else { 0 },
                if a[2] != b[2] { u32::MAX } else { 0 },
                if a[3] != b[3] { u32::MAX } else { 0 },
            ])));
        }
        SimdOp::I32x4LtS => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                if (a[0] as i32) < (b[0] as i32) { u32::MAX } else { 0 },
                if (a[1] as i32) < (b[1] as i32) { u32::MAX } else { 0 },
                if (a[2] as i32) < (b[2] as i32) { u32::MAX } else { 0 },
                if (a[3] as i32) < (b[3] as i32) { u32::MAX } else { 0 },
            ])));
        }
        SimdOp::I32x4LtU => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                if a[0] < b[0] { u32::MAX } else { 0 },
                if a[1] < b[1] { u32::MAX } else { 0 },
                if a[2] < b[2] { u32::MAX } else { 0 },
                if a[3] < b[3] { u32::MAX } else { 0 },
            ])));
        }
        SimdOp::V128Not => {
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for (o, &x) in out.iter_mut().zip(a.iter()) {
                *o = !x;
            }
            stack.push(Val::V128(out));
        }
        SimdOp::V128And => {
            let b = pop_v128(stack, floor)?;
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for ((o, &x), &y) in out.iter_mut().zip(a.iter()).zip(b.iter()) {
                *o = x & y;
            }
            stack.push(Val::V128(out));
        }
        SimdOp::V128Or => {
            let b = pop_v128(stack, floor)?;
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for ((o, &x), &y) in out.iter_mut().zip(a.iter()).zip(b.iter()) {
                *o = x | y;
            }
            stack.push(Val::V128(out));
        }
        SimdOp::V128Xor => {
            let b = pop_v128(stack, floor)?;
            let a = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for ((o, &x), &y) in out.iter_mut().zip(a.iter()).zip(b.iter()) {
                *o = x ^ y;
            }
            stack.push(Val::V128(out));
        }
        SimdOp::V128Bitselect => {
            let c = pop_v128(stack, floor)?;
            let v2 = pop_v128(stack, floor)?;
            let v1 = pop_v128(stack, floor)?;
            let mut out = [0u8; 16];
            for (((o, &x1), &x2), &m) in out
                .iter_mut()
                .zip(v1.iter())
                .zip(v2.iter())
                .zip(c.iter())
            {
                *o = (x1 & m) | (x2 & !m);
            }
            stack.push(Val::V128(out));
        }
        SimdOp::I32x4Shl => {
            let s = pop_i32(stack, floor)? & 31;
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                a[0].wrapping_shl(s),
                a[1].wrapping_shl(s),
                a[2].wrapping_shl(s),
                a[3].wrapping_shl(s),
            ])));
        }
        SimdOp::I32x4ShrS => {
            let s = pop_i32(stack, floor)? & 31;
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                ((a[0] as i32).wrapping_shr(s)) as u32,
                ((a[1] as i32).wrapping_shr(s)) as u32,
                ((a[2] as i32).wrapping_shr(s)) as u32,
                ((a[3] as i32).wrapping_shr(s)) as u32,
            ])));
        }
        SimdOp::I32x4ShrU => {
            let s = pop_i32(stack, floor)? & 31;
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                a[0].wrapping_shr(s),
                a[1].wrapping_shr(s),
                a[2].wrapping_shr(s),
                a[3].wrapping_shr(s),
            ])));
        }
        SimdOp::I32x4Add => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                a[0].wrapping_add(b[0]),
                a[1].wrapping_add(b[1]),
                a[2].wrapping_add(b[2]),
                a[3].wrapping_add(b[3]),
            ])));
        }
        SimdOp::I32x4Sub => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                a[0].wrapping_sub(b[0]),
                a[1].wrapping_sub(b[1]),
                a[2].wrapping_sub(b[2]),
                a[3].wrapping_sub(b[3]),
            ])));
        }
        SimdOp::I32x4Mul => {
            let b = v128_to_i32x4(pop_v128(stack, floor)?);
            let a = v128_to_i32x4(pop_v128(stack, floor)?);
            stack.push(Val::V128(i32x4_to_v128([
                a[0].wrapping_mul(b[0]),
                a[1].wrapping_mul(b[1]),
                a[2].wrapping_mul(b[2]),
                a[3].wrapping_mul(b[3]),
            ])));
        }
    }
    Ok(())
}

#[inline(always)]
fn read_bytes<const N: usize>(mem: &[u8], base: u32, offset: u32) -> Result<[u8; N], Trap> {
    let ea = u64::from(base) + u64::from(offset);
    if N > u32::MAX as usize {
        return Err(Trap::OutOfBounds);
    }
    ensure_trap(access_ok(base, offset, N as u32, mem.len() as u64), Trap::OutOfBounds)?;
    let mut out = [0u8; N];
    out.copy_from_slice(&mem[ea as usize..ea as usize + N]);
    Ok(out)
}

#[inline(always)]
fn write_bytes<const N: usize>(
    mem: &mut [u8],
    dirty: Option<&mut [u64; DIRTY_WORDS]>,
    base: u32,
    offset: u32,
    bytes: [u8; N],
) -> Result<(), Trap> {
    let ea = u64::from(base) + u64::from(offset);
    if N > u32::MAX as usize {
        return Err(Trap::OutOfBounds);
    }
    ensure_trap(access_ok(base, offset, N as u32, mem.len() as u64), Trap::OutOfBounds)?;
    let start = ea as usize;
    mem[start..start + N].copy_from_slice(&bytes);
    if let Some(d) = dirty {
        mark_range_dirty(d, start, N);
    }
    Ok(())
}

#[inline]
fn exec_load(
    kind: LoadKind,
    offset: u32,
    stack: &mut Vec<Val>,
    floor: usize,
    mem: &[u8],
) -> Result<(), Trap> {
    let b = pop_i32(stack, floor)?;
    let val = match kind {
        LoadKind::I32 => Val::I32(u32::from_le_bytes(read_bytes(mem, b, offset)?)),
        LoadKind::I64 => Val::I64(u64::from_le_bytes(read_bytes(mem, b, offset)?)),
        LoadKind::I32S8 => Val::I32((read_bytes::<1>(mem, b, offset)?[0] as i8 as i32) as u32),
        LoadKind::I32U8 => Val::I32(u32::from(read_bytes::<1>(mem, b, offset)?[0])),
        LoadKind::I32S16 => Val::I32((i16::from_le_bytes(read_bytes(mem, b, offset)?) as i32) as u32),
        LoadKind::I32U16 => Val::I32(u32::from(u16::from_le_bytes(read_bytes(mem, b, offset)?))),
        LoadKind::I64S8 => Val::I64((read_bytes::<1>(mem, b, offset)?[0] as i8 as i64) as u64),
        LoadKind::I64U8 => Val::I64(u64::from(read_bytes::<1>(mem, b, offset)?[0])),
        LoadKind::I64S16 => Val::I64((i16::from_le_bytes(read_bytes(mem, b, offset)?) as i64) as u64),
        LoadKind::I64U16 => Val::I64(u64::from(u16::from_le_bytes(read_bytes(mem, b, offset)?))),
        LoadKind::I64S32 => Val::I64((i32::from_le_bytes(read_bytes(mem, b, offset)?) as i64) as u64),
        LoadKind::I64U32 => Val::I64(u64::from(u32::from_le_bytes(read_bytes(mem, b, offset)?))),
        LoadKind::V128 => Val::V128(read_bytes(mem, b, offset)?),
    };
    stack.push(val);
    Ok(())
}

#[inline]
fn exec_store(
    kind: StoreKind,
    offset: u32,
    stack: &mut Vec<Val>,
    floor: usize,
    mem: &mut [u8],
    dirty: Option<&mut [u64; DIRTY_WORDS]>,
) -> Result<(), Trap> {
    match kind {
        StoreKind::I32 => {
            let v = pop_i32(stack, floor)?;
            write_bytes(mem, dirty, pop_i32(stack, floor)?, offset, v.to_le_bytes())
        }
        StoreKind::I64 => {
            let v = pop_i64(stack, floor)?;
            write_bytes(mem, dirty, pop_i32(stack, floor)?, offset, v.to_le_bytes())
        }
        StoreKind::I32_8 => {
            let v = pop_i32(stack, floor)?;
            write_bytes(mem, dirty, pop_i32(stack, floor)?, offset, [v as u8])
        }
        StoreKind::I32_16 => {
            let v = pop_i32(stack, floor)?;
            write_bytes(
                mem,
                dirty,
                pop_i32(stack, floor)?,
                offset,
                (v as u16).to_le_bytes(),
            )
        }
        StoreKind::I64_8 => {
            let v = pop_i64(stack, floor)?;
            write_bytes(mem, dirty, pop_i32(stack, floor)?, offset, [v as u8])
        }
        StoreKind::I64_16 => {
            let v = pop_i64(stack, floor)?;
            write_bytes(
                mem,
                dirty,
                pop_i32(stack, floor)?,
                offset,
                (v as u16).to_le_bytes(),
            )
        }
        StoreKind::I64_32 => {
            let v = pop_i64(stack, floor)?;
            write_bytes(
                mem,
                dirty,
                pop_i32(stack, floor)?,
                offset,
                (v as u32).to_le_bytes(),
            )
        }
        StoreKind::V128 => {
            let v = pop_v128(stack, floor)?;
            write_bytes(mem, dirty, pop_i32(stack, floor)?, offset, v)
        }
    }
}

#[inline(always)]
fn check_block_end(stack: &[Val], label: Label) -> Result<(), Trap> {
    let base = label.stack_height as usize;
    match label.result_type {
        Some(_) if stack.len() < base + 1 => Err(Trap::StackUnderflow),
        Some(ty) if stack.len() != base + 1 || stack[base].val_type() != ty => {
            Err(Trap::TypeMismatch)
        }
        None if stack.len() != base => Err(Trap::TypeMismatch),
        _ => Ok(()),
    }
}

#[inline(always)]
fn write_slot(slots: &mut [Val], idx: usize, v: Val, missing: Trap) -> Result<(), Trap> {
    let Some(slot) = slots.get_mut(idx) else {
        return Err(missing);
    };
    ensure_trap(v.val_type() == slot.val_type(), Trap::TypeMismatch)?;
    *slot = v;
    Ok(())
}

#[inline]
fn charge_bulk_fuel(used: &mut u64, fuel: u64, n: u32) -> Result<u64, Trap> {
    let n64 = u64::from(n);
    let Some(next) = charge(*used, n64, fuel) else {
        *used = fuel;
        return Err(Trap::OutOfFuel);
    };
    *used = next;
    Ok(n64)
}

#[inline(always)]
fn charge_step(used: u64, fuel: u64) -> Result<u64, Trap> {
    if used < fuel {
        Ok(used + 1)
    } else {
        Err(Trap::OutOfFuel)
    }
}

#[inline]
fn charge_pages(used: u64, fuel: u64, pages: u32, rate: u64) -> Result<u64, Trap> {
    let Some(cost) = (pages as u64).checked_mul(rate) else {
        return Err(Trap::OutOfFuel);
    };
    charge(used, cost, fuel).ok_or(Trap::OutOfFuel)
}

#[inline]
fn initial_memory(min: u32, cfg: VmMemoryConfig, fuel: u64) -> Result<u64, Trap> {
    if min > cfg.max_mem_pages || min > MAX_MEM_PAGES {
        return Err(Trap::OutOfBounds);
    }
    charge_pages(0, fuel, min, cfg.page_alloc_fuel)
}

struct VmExecState<'a> {
    mem: &'a mut Vec<u8>,
    dirty: Option<&'a mut [u64; DIRTY_WORDS]>,
    active_pages: &'a mut u32,
    globals: &'a mut [Val],
    table: &'a [Option<u32>],
    stack: &'a mut Vec<Val>,
    locals: &'a mut Vec<Val>,
    frames: &'a mut Vec<Frame>,
    labels: &'a mut Vec<Label>,
}

fn exec_entry_func(
    state: VmExecState<'_>,
    module: &DetModule,
    entry_func: usize,
    args: &[Val],
    fuel: u64,
    cfg: VmMemoryConfig,
    used: &mut u64,
) -> Result<Option<Val>, Trap> {
    let VmExecState {
        mem,
        mut dirty,
        active_pages,
        globals,
        table,
        stack,
        locals,
        frames,
        labels,
    } = state;

    let eff_max_pages = cfg.max_mem_pages.min(MAX_MEM_PAGES);
    let eff_max = module.mem_max.min(eff_max_pages);
    let mut active_len = (*active_pages as usize) * PAGE_SIZE;

    let func = *module.funcs.get(entry_func).ok_or(Trap::BadFunc)?;
    let entry_type = module.types[func.type_idx as usize];
    let entry_params = module.params_of(entry_type);
    ensure_trap(
        args.len() == entry_params.len()
            && args
                .iter()
                .zip(entry_params)
                .all(|(v, &ty)| v.val_type() == ty),
        Trap::TypeMismatch,
    )?;

    stack.clear();
    locals.clear();
    locals.extend_from_slice(args);
    for &ty in module.locals_of(func) {
        locals.push(Val::zero(ty));
    }

    frames.clear();
    labels.clear();
    let (mut cur_func, mut pc, mut locals_base, mut label_base, mut stack_base, mut stack_floor) =
        (entry_func, 0, 0, 0, 0, 0);
    let mut ops = module.ops_of(func);
    labels.push(Label::block(ops.len() as u32, 0, entry_type.result));

    macro_rules! finish_frame {
        () => {
            locals.truncate(locals_base);
            labels.truncate(label_base);
            if let Some(c) = frames.pop() {
                cur_func = c.func_idx as usize;
                ops = module.ops_of(module.funcs[cur_func]);
                pc = c.pc as usize;
                locals_base = c.locals_base as usize;
                label_base = c.label_base as usize;
                stack_base = c.stack_base as usize;
                stack_floor = labels.last().map_or(stack_base, |l| l.stack_height as usize);
            } else {
                return Ok(if entry_type.result.is_some() {
                    stack.pop()
                } else {
                    None
                });
            }
        };
    }

    macro_rules! do_branch {
        ($depth:expr) => {{
            let label_idx = labels
                .len()
                .checked_sub(1 + $depth as usize)
                .ok_or(Trap::Unreachable)?;
            ensure_trap(label_idx >= label_base, Trap::Unreachable)?;
            let target = labels[label_idx];
            let sh = target.stack_height as usize;
            if let Some(ty) = target.br_type {
                ensure_trap(stack.len() > stack_floor && stack.len() > sh, Trap::StackUnderflow)?;
                let val = stack.pop().ok_or(Trap::StackUnderflow)?;
                ensure_trap(val.val_type() == ty, Trap::TypeMismatch)?;
                stack.truncate(sh);
                stack.push(val);
            } else {
                ensure_trap(stack.len() >= sh, Trap::StackUnderflow)?;
                stack.truncate(sh);
            }
            if target.is_loop {
                labels.truncate(label_idx + 1);
                stack_floor = sh;
                pc = target.target_pc as usize;
            } else {
                labels.truncate(label_idx);
                if label_idx == label_base {
                    finish_frame!();
                } else {
                    stack_floor = labels.last().map_or(stack_base, |l| l.stack_height as usize);
                    pc = target.target_pc as usize;
                }
            }
        }};
    }

    macro_rules! do_call {
        ($callee_idx:expr) => {{
            ensure_trap(
                frames.len() + 1 < MAX_CALL_DEPTH && labels.len() < MAX_LABELS,
                Trap::CallDepthExceeded,
            )?;
            let callee = *module.funcs.get($callee_idx).ok_or(Trap::BadFunc)?;
            let ct = module.types[callee.type_idx as usize];
            let cparams = module.params_of(ct);
            let p_cnt = cparams.len();
            ensure_trap(stack.len() >= stack_floor + p_cnt, Trap::StackUnderflow)?;
            let arg_start = stack.len() - p_cnt;
            ensure_trap(
                stack[arg_start..]
                    .iter()
                    .zip(cparams)
                    .all(|(v, &ty)| v.val_type() == ty),
                Trap::TypeMismatch,
            )?;
            let new_locals_base = locals.len();
            locals.extend_from_slice(&stack[arg_start..]);
            stack.truncate(arg_start);
            for &ty in module.locals_of(callee) {
                locals.push(Val::zero(ty));
            }
            frames.push(Frame {
                func_idx: cur_func as u32,
                pc: pc as u32,
                locals_base: locals_base as u32,
                label_base: label_base as u32,
                stack_base: stack_base as u32,
            });
            cur_func = $callee_idx;
            ops = module.ops_of(callee);
            pc = 0;
            locals_base = new_locals_base;
            label_base = labels.len();
            stack_base = stack.len();
            stack_floor = stack_base;
            labels.push(Label::block(ops.len() as u32, stack_base, ct.result));
        }};
    }

    loop {
        *used = charge_step(*used, fuel)?;
        let op = ops[pc];
        pc += 1;

        match op {
            Op::Unreachable => return Err(Trap::Unreachable),
            Op::Nop => {}
            Op::Block { end_pc, result } => {
                ensure_trap(labels.len() < MAX_LABELS, Trap::CallDepthExceeded)?;
                stack_floor = stack.len();
                labels.push(Label::block(end_pc + 1, stack_floor, result));
            }
            Op::Loop { result } => {
                ensure_trap(labels.len() < MAX_LABELS, Trap::CallDepthExceeded)?;
                stack_floor = stack.len();
                labels.push(Label::loop_label(pc as u32, stack_floor, result));
            }
            Op::If {
                else_pc,
                end_pc,
                result,
            } => {
                let cond = pop_i32(stack, stack_floor)?;
                if cond != 0 || else_pc != 0 {
                    ensure_trap(labels.len() < MAX_LABELS, Trap::CallDepthExceeded)?;
                    stack_floor = stack.len();
                    labels.push(Label::block(end_pc + 1, stack_floor, result));
                    if cond == 0 {
                        pc = (else_pc as usize) + 1;
                    }
                } else {
                    pc = (end_pc as usize) + 1;
                }
            }
            Op::Else { end_pc } => {
                let label = labels.pop().ok_or(Trap::Unreachable)?;
                check_block_end(stack, label)?;
                stack_floor = labels.last().map_or(stack_base, |l| l.stack_height as usize);
                pc = (end_pc as usize) + 1;
            }
            Op::End => {
                let label = labels.pop().ok_or(Trap::Unreachable)?;
                check_block_end(stack, label)?;
                if labels.len() == label_base {
                    finish_frame!();
                } else {
                    stack_floor = labels.last().map_or(stack_base, |l| l.stack_height as usize);
                }
            }
            Op::Br(depth) => do_branch!(depth),
            Op::BrIf(depth) => {
                if pop_i32(stack, stack_floor)? != 0 {
                    do_branch!(depth);
                }
            }
            Op::BrTable {
                start,
                len,
                default,
            } => {
                let idx = pop_i32(stack, stack_floor)?;
                let depth = if idx < len {
                    module.br_tables[start as usize + idx as usize]
                } else {
                    default
                };
                do_branch!(depth);
            }
            Op::Return => do_branch!((labels.len() - 1 - label_base) as u32),
            Op::Call(idx) => do_call!(idx as usize),
            Op::CallIndirect(type_idx) => {
                let elem_idx = pop_i32(stack, stack_floor)? as usize;
                let fidx = table
                    .get(elem_idx)
                    .copied()
                    .flatten()
                    .ok_or(Trap::BadIndirectCall)?;
                ensure_trap(
                    module.types_equal(module.funcs[fidx as usize].type_idx as usize, type_idx as usize),
                    Trap::BadIndirectCall,
                )?;
                do_call!(fidx as usize);
            }
            Op::Drop => {
                pop_val(stack, stack_floor)?;
            }
            Op::Select => {
                let cond = pop_i32(stack, stack_floor)?;
                let (v2, v1) = (pop_val(stack, stack_floor)?, pop_val(stack, stack_floor)?);
                ensure_trap(v1.val_type() == v2.val_type(), Trap::TypeMismatch)?;
                stack.push(if cond != 0 { v1 } else { v2 });
            }
            Op::LocalGet(idx) => push_val(
                stack,
                *locals
                    .get(locals_base + idx as usize)
                    .ok_or(Trap::BadLocal)?,
            )?,
            Op::LocalSet(idx) => {
                let v = pop_val(stack, stack_floor)?;
                write_slot(locals, locals_base + idx as usize, v, Trap::BadLocal)?;
            }
            Op::LocalTee(idx) => {
                ensure_trap(stack.len() > stack_floor, Trap::StackUnderflow)?;
                let &v = stack.last().ok_or(Trap::StackUnderflow)?;
                write_slot(locals, locals_base + idx as usize, v, Trap::BadLocal)?;
            }
            Op::GlobalGet(idx) => {
                push_val(stack, *globals.get(idx as usize).ok_or(Trap::BadGlobal)?)?
            }
            Op::GlobalSet(idx) => {
                let v = pop_val(stack, stack_floor)?;
                ensure_trap(
                    module.globals.get(idx as usize).is_some_and(|g| g.mutable),
                    Trap::BadGlobal,
                )?;
                write_slot(globals, idx as usize, v, Trap::BadGlobal)?;
            }
            Op::Load(kind, offset) => {
                exec_load(kind, offset, stack, stack_floor, &mem[..active_len])?
            }
            Op::Store(kind, offset) => exec_store(
                kind,
                offset,
                stack,
                stack_floor,
                &mut mem[..active_len],
                dirty.as_deref_mut(),
            )?,
            Op::MemSize => push_val(stack, Val::I32(*active_pages))?,
            Op::MemGrow => {
                let delta = pop_i32(stack, stack_floor)?;
                let cur = *active_pages;
                match cur.checked_add(delta) {
                    Some(new_p) if new_p <= eff_max => {
                        if delta > 0 && cfg.page_alloc_fuel > 0 {
                            let Ok(next) = charge_pages(*used, fuel, delta, cfg.page_alloc_fuel)
                            else {
                                *used = fuel;
                                return Err(Trap::OutOfFuel);
                            };
                            *used = next;
                        }
                        let needed = (new_p as usize) * PAGE_SIZE;
                        if needed > mem.len() {
                            mem.resize(needed, 0);
                        }
                        *active_pages = new_p;
                        active_len = needed;
                        stack.push(Val::I32(cur));
                    }
                    _ => stack.push(Val::I32(u32::MAX)),
                }
            }
            Op::MemCopy => {
                let (n, src, dst) = (
                    pop_i32(stack, stack_floor)?,
                    pop_i32(stack, stack_floor)?,
                    pop_i32(stack, stack_floor)?,
                );
                let n64 = charge_bulk_fuel(used, fuel, n)?;
                let ml = active_len as u64;
                ensure_trap(
                    u64::from(src) + n64 <= ml && u64::from(dst) + n64 <= ml,
                    Trap::OutOfBounds,
                )?;
                if n > 0 {
                    let (s, d, len) = (src as usize, dst as usize, n as usize);
                    mem[..active_len].copy_within(s..s + len, d);
                    if let Some(dirty_map) = dirty.as_deref_mut() {
                        mark_range_dirty(dirty_map, d, len);
                    }
                }
            }
            Op::MemFill => {
                let (n, val, dst) = (
                    pop_i32(stack, stack_floor)?,
                    pop_i32(stack, stack_floor)?,
                    pop_i32(stack, stack_floor)?,
                );
                let n64 = charge_bulk_fuel(used, fuel, n)?;
                ensure_trap(u64::from(dst) + n64 <= active_len as u64, Trap::OutOfBounds)?;
                if n > 0 {
                    let (d, len) = (dst as usize, n as usize);
                    mem[d..d + len].fill(val as u8);
                    if let Some(dirty_map) = dirty.as_deref_mut() {
                        mark_range_dirty(dirty_map, d, len);
                    }
                }
            }
            Op::I32Const(v) => push_val(stack, Val::I32(v))?,
            Op::I64Const(v) => push_val(stack, Val::I64(v))?,
            Op::V128Const(idx) => push_val(stack, Val::V128(module.v128_consts[idx as usize]))?,
            Op::Alu(alu) => eval_alu_floor(alu, stack, stack_floor)?,
            Op::Simd(simd) => eval_simd(simd, stack, stack_floor)?,
        }
    }
}

fn run_vm(
    scratch: &mut VmScratch,
    module: &DetModule,
    entry_func: usize,
    args: &[Val],
    init_mem: Option<&[u8]>,
    fuel: u64,
    cfg: VmMemoryConfig,
) -> (Result<Option<Val>, Trap>, u64) {
    let mut used = 0u64;
    let res: Result<Option<Val>, Trap> = (|| {
        if module.has_memory {
            match initial_memory(module.mem_min, cfg, fuel) {
                Ok(cost) => used = cost,
                Err(trap) => {
                    scratch.active_pages = 0;
                    if trap == Trap::OutOfFuel {
                        used = fuel;
                    }
                    return Err(trap);
                }
            }
            scratch.prepare_memory(module.mem_min);
        } else {
            scratch.active_pages = 0;
        }

        let VmScratch {
            mem,
            dirty,
            active_pages,
            globals,
            stack,
            locals,
            frames,
            labels,
        } = scratch;
        let active_len = (*active_pages as usize) * PAGE_SIZE;

        for seg in &module.data_segments {
            let end = seg
                .offset
                .checked_add(seg.bytes.len())
                .ok_or(Trap::OutOfBounds)?;
            ensure_trap(end <= active_len, Trap::OutOfBounds)?;
            if !seg.bytes.is_empty() {
                mem[seg.offset..end].copy_from_slice(&seg.bytes);
                mark_range_dirty(dirty, seg.offset, seg.bytes.len());
            }
        }
        if let Some(input) = init_mem {
            if !input.is_empty() {
                ensure_trap(module.has_memory && input.len() <= active_len, Trap::OutOfBounds)?;
                mem[..input.len()].copy_from_slice(input);
                mark_range_dirty(dirty, 0, input.len());
            }
        }

        globals.clear();
        if !module.globals.is_empty() {
            globals.extend(module.globals.iter().map(|g| g.init));
        }

        exec_entry_func(
            VmExecState {
                mem,
                dirty: Some(dirty),
                active_pages,
                globals,
                table: &module.table,
                stack,
                locals,
                frames,
                labels,
            },
            module,
            entry_func,
            args,
            fuel,
            cfg,
            &mut used,
        )
    })();
    (res, used)
}

fn eval_func_into_scratch(
    scratch: &mut VmScratch,
    module: &DetModule,
    entry_func: usize,
    args: &[Val],
    init_mem: Option<&[u8]>,
    fuel: u64,
    cfg: VmMemoryConfig,
) -> RunResult {
    let (res, fuel_used) = run_vm(scratch, module, entry_func, args, init_mem, fuel, cfg);
    let outcome = match res {
        Ok(v) => VmOutcome::Ok(v),
        Err(t) => VmOutcome::Trap(t),
    };
    RunResult {
        outcome,
        fuel_used,
        memory: Vec::new(),
    }
}

pub fn eval_export_into_scratch(
    scratch: &mut VmScratch,
    module: &DetModule,
    export_name: &str,
    args: &[Val],
    init_mem: Option<&[u8]>,
    fuel: u64,
    cfg: VmMemoryConfig,
) -> RunResult {
    let Some(exp) = module
        .exports
        .iter()
        .find(|e| e.kind == ExportKind::Func && e.name == export_name)
    else {
        scratch.active_pages = 0;
        return RunResult {
            outcome: VmOutcome::Trap(Trap::BadFunc),
            fuel_used: 0,
            memory: Vec::new(),
        };
    };
    eval_func_into_scratch(scratch, module, exp.index as usize, args, init_mem, fuel, cfg)
}

pub fn eval_into_scratch(
    scratch: &mut VmScratch,
    module: &DetModule,
    input_bytes: &[u8],
    fuel: u64,
    cfg: VmMemoryConfig,
) -> RunResult {
    let find = |n: &str| {
        module
            .exports
            .iter()
            .find(|e| e.kind == ExportKind::Func && e.name == n)
    };
    let target = find("check")
        .or_else(|| find("run"))
        .or_else(|| find("search"))
        .or_else(|| module.exports.iter().find(|e| e.kind == ExportKind::Func));
    let Some(exp) = target else {
        scratch.active_pages = 0;
        return RunResult {
            outcome: VmOutcome::Trap(Trap::BadFunc),
            fuel_used: 0,
            memory: Vec::new(),
        };
    };
    let fidx = exp.index as usize;
    let params = module.params_of(module.types[module.funcs[fidx].type_idx as usize]);

    if module.has_memory {
        let len = Val::I32(input_bytes.len() as u32);
        match params {
            [] => eval_func_into_scratch(scratch, module, fidx, &[], Some(input_bytes), fuel, cfg),
            [ValType::I32, ValType::I32] => eval_func_into_scratch(
                scratch,
                module,
                fidx,
                &[Val::I32(0), len],
                Some(input_bytes),
                fuel,
                cfg,
            ),
            _ => eval_func_into_scratch(scratch, module, fidx, &[len], Some(input_bytes), fuel, cfg),
        }
    } else if params == [ValType::V128] && input_bytes.len() == 16 {
        let mut arr = [0u8; 16];
        arr.copy_from_slice(input_bytes);
        eval_func_into_scratch(scratch, module, fidx, &[Val::V128(arr)], None, fuel, cfg)
    } else if input_bytes.len() == 4 {
        let v = u32::from_le_bytes([
            input_bytes[0],
            input_bytes[1],
            input_bytes[2],
            input_bytes[3],
        ]);
        eval_func_into_scratch(scratch, module, fidx, &[Val::I32(v)], None, fuel, cfg)
    } else {
        eval_func_into_scratch(scratch, module, fidx, &[], None, fuel, cfg)
    }
}

pub fn eval_export_with_config(
    module: &DetModule,
    export_name: &str,
    args: &[Val],
    init_mem: Option<&[u8]>,
    fuel: u64,
    cfg: VmMemoryConfig,
) -> RunResult {
    let mut scratch = VmScratch::new();
    let mut res =
        eval_export_into_scratch(&mut scratch, module, export_name, args, init_mem, fuel, cfg);
    scratch.mem.truncate((scratch.active_pages as usize) * PAGE_SIZE);
    res.memory = scratch.mem;
    res
}

pub fn eval_export(
    module: &DetModule,
    export_name: &str,
    args: &[Val],
    init_mem: Option<&[u8]>,
    fuel: u64,
) -> RunResult {
    eval_export_with_config(
        module,
        export_name,
        args,
        init_mem,
        fuel,
        VmMemoryConfig::default_4mib(),
    )
}

pub fn eval_module_bytes_with_config(
    module: &DetModule,
    input_bytes: &[u8],
    fuel: u64,
    cfg: VmMemoryConfig,
) -> RunResult {
    let mut scratch = VmScratch::new();
    let mut res = eval_into_scratch(&mut scratch, module, input_bytes, fuel, cfg);
    scratch.mem.truncate((scratch.active_pages as usize) * PAGE_SIZE);
    res.memory = scratch.mem;
    res
}

pub fn eval_module_bytes(module: &DetModule, input_bytes: &[u8], fuel: u64) -> RunResult {
    eval_module_bytes_with_config(module, input_bytes, fuel, VmMemoryConfig::default_4mib())
}

// ============================================================================
// Persistent DetWasm instance (Stage 5 §4.1–§4.2 step-trampoline runner)
// ============================================================================

/// A deterministic, persistent DetWasm instance whose linear memory, globals,
/// and function table survive across repeated [`DetWasmInstance::call_export`]
/// invocations.
#[derive(Debug, Clone)]
pub struct DetWasmInstance {
    module: DetModule,
    config: VmMemoryConfig,
    mem: Vec<u8>,
    active_pages: u32,
    globals: Vec<Val>,
    table: Vec<Option<u32>>,
    stack: Vec<Val>,
    locals: Vec<Val>,
    frames: Vec<Frame>,
    labels: Vec<Label>,
    total_fuel_consumed: u64,
}

impl DetWasmInstance {
    /// Instantiate a parsed [`DetModule`], allocating initial linear memory up to
    /// `config.max_mem_pages`, applying active data segments, and initializing globals
    /// and the function table.
    pub fn instantiate(module: DetModule, config: VmMemoryConfig) -> Result<Self, Trap> {
        let eff_max_pages = config.max_mem_pages.min(MAX_MEM_PAGES);
        let (mut mem, active_pages) = if module.has_memory {
            if module.mem_min > eff_max_pages || module.mem_min > MAX_MEM_PAGES {
                return Err(Trap::OutOfBounds);
            }
            let len = (module.mem_min as usize) * PAGE_SIZE;
            (vec![0u8; len], module.mem_min)
        } else {
            (Vec::new(), 0)
        };

        for seg in &module.data_segments {
            let end = seg
                .offset
                .checked_add(seg.bytes.len())
                .ok_or(Trap::OutOfBounds)?;
            ensure_trap(module.has_memory && end <= mem.len(), Trap::OutOfBounds)?;
            if !seg.bytes.is_empty() {
                mem[seg.offset..end].copy_from_slice(&seg.bytes);
            }
        }

        let globals = module.globals.iter().map(|g| g.init).collect();
        let table = module.table.clone();

        Ok(Self {
            module,
            config,
            mem,
            active_pages,
            globals,
            table,
            stack: Vec::new(),
            locals: Vec::new(),
            frames: Vec::new(),
            labels: Vec::new(),
            total_fuel_consumed: 0,
        })
    }

    /// Parse a zero-import DetWasm binary and instantiate it under `config`.
    /// Modules containing an import section are rejected by [`parse_det_wasm`].
    pub fn from_bytes(wasm_bytes: &[u8], config: VmMemoryConfig) -> Result<Self, String> {
        let module =
            parse_det_wasm(wasm_bytes).map_err(|e| format!("parse_det_wasm failed: {e:?}"))?;
        Self::instantiate(module, config).map_err(|t| format!("instantiate failed: {t:?}"))
    }

    /// Execute an exported function against this instance's persistent linear memory,
    /// globals, and table.
    ///
    /// Mutations to linear memory (including `memory.grow`) and mutable globals persist
    /// into subsequent calls. Transient call stacks, locals, frames, and labels are
    /// always cleared before returning (including on trap) so internal VM invariants
    /// remain intact. `RunResult.memory` is left empty to avoid copying persistent
    /// linear memory on every step; inspect memory via [`Self::memory_slice`].
    pub fn call_export(&mut self, export_name: &str, args: &[Val], fuel: u64) -> RunResult {
        let Some(exp) = self
            .module
            .exports
            .iter()
            .find(|e| e.kind == ExportKind::Func && e.name == export_name)
        else {
            return RunResult {
                outcome: VmOutcome::Trap(Trap::BadFunc),
                fuel_used: 0,
                memory: Vec::new(),
            };
        };

        let entry_func = exp.index as usize;
        let mut used = 0u64;
        let res = exec_entry_func(
            VmExecState {
                mem: &mut self.mem,
                dirty: None,
                active_pages: &mut self.active_pages,
                globals: &mut self.globals,
                table: &self.table,
                stack: &mut self.stack,
                locals: &mut self.locals,
                frames: &mut self.frames,
                labels: &mut self.labels,
            },
            &self.module,
            entry_func,
            args,
            fuel,
            self.config,
            &mut used,
        );

        self.stack.clear();
        self.locals.clear();
        self.frames.clear();
        self.labels.clear();
        debug_assert_eq!(self.mem.len(), (self.active_pages as usize) * PAGE_SIZE);

        self.total_fuel_consumed = self.total_fuel_consumed.saturating_add(used);
        let outcome = match res {
            Ok(v) => VmOutcome::Ok(v),
            Err(t) => VmOutcome::Trap(t),
        };
        RunResult {
            outcome,
            fuel_used: used,
            memory: Vec::new(),
        }
    }

    #[inline]
    fn expect_i32(res: RunResult) -> Result<i32, Trap> {
        match res.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => Ok(v as i32),
            VmOutcome::Ok(_) => Err(Trap::TypeMismatch),
            VmOutcome::Trap(t) => Err(t),
        }
    }

    /// Invoke an exported `() -> i32` function (e.g. `wrela_abi_version`).
    pub fn call_i32_0(&mut self, export_name: &str, fuel: u64) -> Result<i32, Trap> {
        Self::expect_i32(self.call_export(export_name, &[], fuel))
    }

    /// Invoke an exported `(i32) -> i32` function (e.g. `wrela_alloc`).
    pub fn call_i32_1(&mut self, export_name: &str, a0: i32, fuel: u64) -> Result<i32, Trap> {
        Self::expect_i32(self.call_export(export_name, &[Val::I32(a0 as u32)], fuel))
    }

    /// Invoke an exported `(i32, i32, i32, i32) -> i32` function (e.g. `wrela_step`).
    pub fn call_i32_4(
        &mut self,
        export_name: &str,
        a0: i32,
        a1: i32,
        a2: i32,
        a3: i32,
        fuel: u64,
    ) -> Result<i32, Trap> {
        Self::expect_i32(self.call_export(
            export_name,
            &[
                Val::I32(a0 as u32),
                Val::I32(a1 as u32),
                Val::I32(a2 as u32),
                Val::I32(a3 as u32),
            ],
            fuel,
        ))
    }

    /// Current byte length of persistent linear memory.
    #[inline]
    pub fn memory_len(&self) -> usize {
        self.mem.len()
    }

    /// Current page count (64 KiB pages) of persistent linear memory.
    #[inline]
    pub fn memory_pages(&self) -> u32 {
        self.active_pages
    }

    /// Checked read-only slice into persistent linear memory.
    pub fn memory_slice(&self, ptr: u32, len: u32) -> Result<&[u8], Trap> {
        let start = u64::from(ptr);
        let end = start
            .checked_add(u64::from(len))
            .ok_or(Trap::MemoryOutOfBounds)?;
        if end > self.mem.len() as u64 {
            return Err(Trap::MemoryOutOfBounds);
        }
        Ok(&self.mem[start as usize..end as usize])
    }

    /// Checked write into persistent linear memory.
    pub fn memory_write(&mut self, ptr: u32, data: &[u8]) -> Result<(), Trap> {
        let start = u64::from(ptr);
        let len = u64::try_from(data.len()).map_err(|_| Trap::MemoryOutOfBounds)?;
        let end = start.checked_add(len).ok_or(Trap::MemoryOutOfBounds)?;
        if end > self.mem.len() as u64 {
            return Err(Trap::MemoryOutOfBounds);
        }
        self.mem[start as usize..end as usize].copy_from_slice(data);
        Ok(())
    }

    /// Cumulative fuel consumed across all calls on this instance.
    #[inline]
    pub fn total_fuel_consumed(&self) -> u64 {
        self.total_fuel_consumed
    }

    /// Underlying parsed [`DetModule`].
    #[inline]
    pub fn module(&self) -> &DetModule {
        &self.module
    }
}

// ============================================================================
// Straight-line i32 lifter
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BridgeNode {
    Param,
    Const(u32),
    Alu {
        op: SymbolicAluOp,
        lhs: usize,
        rhs: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StraightLineLift {
    pub nodes: Vec<BridgeNode>,
    pub root: usize,
    pub required_fuel: u64,
}

impl StraightLineLift {
    pub fn eval(&self, x: u32) -> Option<u32> {
        let mut vals = Vec::with_capacity(self.nodes.len());
        for &node in &self.nodes {
            let v = match node {
                BridgeNode::Param => x,
                BridgeNode::Const(c) => c,
                BridgeNode::Alu { op, lhs, rhs } => op.eval(*vals.get(lhs)?, *vals.get(rhs)?),
            };
            vals.push(v);
        }
        vals.get(self.root).copied()
    }
}

pub fn lift_straight_line_i32(
    module: &DetModule,
    cfg: VmMemoryConfig,
) -> Result<StraightLineLift, &'static str> {
    let eff_max_pages = cfg.max_mem_pages.min(MAX_MEM_PAGES);
    if module.mem_min > eff_max_pages {
        return Err("wasm bridge: memory exceeds config limit");
    }
    if module.has_memory || !module.data_segments.is_empty() {
        return Err("wasm bridge: module uses memory");
    }
    let find = |n: &str| {
        module
            .exports
            .iter()
            .find(|e| e.kind == ExportKind::Func && e.name == n)
    };
    let exp = find("check")
        .or_else(|| find("run"))
        .or_else(|| find("search"))
        .or_else(|| module.exports.iter().find(|e| e.kind == ExportKind::Func))
        .ok_or("wasm bridge: no exported function")?;
    let func = *module
        .funcs
        .get(exp.index as usize)
        .ok_or("wasm bridge: bad entry func")?;
    let ft = *module
        .types
        .get(func.type_idx as usize)
        .ok_or("wasm bridge: bad func type")?;
    if module.params_of(ft) != [ValType::I32] || ft.result != Some(ValType::I32) {
        return Err("wasm bridge: entry must have signature (i32) -> (i32)");
    }
    let extra_locals = module.locals_of(func);
    if !extra_locals.iter().all(|&ty| ty == ValType::I32) {
        return Err("wasm bridge: non-i32 local unsupported");
    }
    let ops = module.ops_of(func);
    let (&last_op, body) = ops.split_last().ok_or("wasm bridge: empty function")?;
    if !matches!(last_op, Op::End) {
        return Err("wasm bridge: function must end with end");
    }
    if ops.len() > MAX_BRIDGE_OPS {
        return Err("wasm bridge: function exceeds op limit");
    }

    let mut nodes = vec![BridgeNode::Param];
    let mut depths = vec![1u16];
    let mut sizes = vec![1u32];
    let mut locals = Vec::with_capacity(1 + extra_locals.len());
    locals.push(0usize);
    if !extra_locals.is_empty() {
        nodes.push(BridgeNode::Const(0));
        depths.push(1);
        sizes.push(1);
        locals.resize(1 + extra_locals.len(), 1usize);
    }

    let mut stack: Vec<usize> = Vec::with_capacity(16);
    for &op in body {
        match op {
            Op::Nop => {}
            Op::Drop => {
                stack.pop().ok_or("wasm bridge: stack underflow")?;
            }
            Op::I32Const(v) => {
                if stack.len() >= MAX_STACK_HEIGHT {
                    return Err("wasm bridge: stack overflow");
                }
                let id = push_bridge_node(
                    &mut nodes,
                    &mut depths,
                    &mut sizes,
                    BridgeNode::Const(v),
                    1,
                    1,
                )?;
                stack.push(id);
            }
            Op::LocalGet(idx) => {
                if stack.len() >= MAX_STACK_HEIGHT {
                    return Err("wasm bridge: stack overflow");
                }
                let &id = locals.get(idx as usize).ok_or("wasm bridge: bad local")?;
                stack.push(id);
            }
            Op::LocalSet(idx) => {
                let id = stack.pop().ok_or("wasm bridge: stack underflow")?;
                let slot = locals.get_mut(idx as usize).ok_or("wasm bridge: bad local")?;
                *slot = id;
            }
            Op::LocalTee(idx) => {
                let &id = stack.last().ok_or("wasm bridge: stack underflow")?;
                let slot = locals.get_mut(idx as usize).ok_or("wasm bridge: bad local")?;
                *slot = id;
            }
            Op::Alu(alu_op) => {
                let sym =
                    SymbolicAluOp::from_alu_op(alu_op).ok_or("wasm bridge: unsupported alu op")?;
                let (lhs, rhs) = if sym.is_unary() {
                    let a = stack.pop().ok_or("wasm bridge: stack underflow")?;
                    let z = push_bridge_node(
                        &mut nodes,
                        &mut depths,
                        &mut sizes,
                        BridgeNode::Const(0),
                        1,
                        1,
                    )?;
                    (a, z)
                } else {
                    let b = stack.pop().ok_or("wasm bridge: stack underflow")?;
                    let a = stack.pop().ok_or("wasm bridge: stack underflow")?;
                    (a, b)
                };
                let dl = *depths.get(lhs).ok_or("wasm bridge: invalid node")?;
                let dr = *depths.get(rhs).ok_or("wasm bridge: invalid node")?;
                let sl = *sizes.get(lhs).ok_or("wasm bridge: invalid node")?;
                let sr = *sizes.get(rhs).ok_or("wasm bridge: invalid node")?;
                let d = dl.max(dr).saturating_add(1);
                let sz = sl.saturating_add(sr).saturating_add(1);
                let id = push_bridge_node(
                    &mut nodes,
                    &mut depths,
                    &mut sizes,
                    BridgeNode::Alu { op: sym, lhs, rhs },
                    d,
                    sz,
                )?;
                stack.push(id);
            }
            _ => return Err("wasm bridge: unsupported opcode"),
        }
    }

    let &[root] = stack.as_slice() else {
        return Err("wasm bridge: expected single i32 result on stack");
    };
    let required_fuel = u64::from(module.mem_min)
        .checked_mul(cfg.page_alloc_fuel)
        .and_then(|n| n.checked_add(ops.len() as u64))
        .ok_or("wasm bridge: required fuel exceeds u64")?;
    Ok(StraightLineLift {
        nodes,
        root,
        required_fuel,
    })
}

#[inline]
fn push_bridge_node(
    nodes: &mut Vec<BridgeNode>,
    depths: &mut Vec<u16>,
    sizes: &mut Vec<u32>,
    node: BridgeNode,
    d: u16,
    sz: u32,
) -> Result<usize, &'static str> {
    if nodes.len() >= MAX_BRIDGE_NODES || d > MAX_BRIDGE_DEPTH || sz > MAX_BRIDGE_TREE_SIZE {
        return Err("wasm bridge: symbolic expression exceeds complexity bound");
    }
    let id = nodes.len();
    nodes.push(node);
    depths.push(d);
    sizes.push(sz);
    Ok(id)
}

// ============================================================================
// PR-25 Option B: Stateful + Looping + Linear-Memory DetVm Basic-Block Lifter
// ============================================================================

const MAX_REFL_CTRL_DEPTH: usize = 32;
const MAX_REFL_STACK_DEPTH: usize = 64;
const MAX_REFL_LOCALS: usize = 64;
const MAX_REFL_GLOBALS: usize = 64;
const MAX_REFL_FUNCS: usize = 256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmExprNode {
    Const(u32),
    Local(u32),
    Global(u32),
    Mem8 { base: usize, offset: u32 },
    Mem32 { base: usize, offset: u32 },
    Alu { op: BlockAluOp, lhs: usize, rhs: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmBoundsGuard {
    pub base: usize,
    pub limit: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmMemWrite {
    pub base: usize,
    pub offset: u32,
    pub val: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallPost {
    LocalSet { dst: u32, next_pc: u32 },
    Return,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VmBlockTerm {
    Jump {
        target_pc: u32,
    },
    Branch {
        cond: usize,
        taken_pc: u32,
        fallthrough_pc: u32,
    },
    Return {
        val: usize,
    },
    Call {
        callee_idx: u32,
        callee_extra_locals: u32,
        args: Vec<usize>,
        post: CallPost,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DetVmInitLift {
    pub entry_func: u32,
    pub mem_len: u32,
    pub alloc_fuel: u64,
    pub total_locals: u32,
    pub global_inits: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DetVmBlockLift {
    pub func_idx: u32,
    pub start_pc: u32,
    pub end_pc: u32,
    pub mem_len: u32,
    pub cost: u64,
    pub num_locals: u32,
    pub num_globals: u32,
    pub nodes: Vec<VmExprNode>,
    pub guards: Vec<VmBoundsGuard>,
    pub locals: Vec<usize>,
    pub globals: Vec<usize>,
    pub mem_write: Option<VmMemWrite>,
    pub term: VmBlockTerm,
}

#[derive(Clone, Copy)]
enum ReflCtrl {
    Func,
    Block { target_pc: u32 },
    Loop { target_pc: u32 },
    If { target_pc: u32 },
}

struct ValidatedFuncCfg {
    entry_ok: Vec<bool>,
    br_targets: Vec<Option<u32>>,
    num_locals: u32,
}

fn find_entry_export(module: &DetModule) -> Result<usize, &'static str> {
    let find = |n: &str| {
        module
            .exports
            .iter()
            .find(|e| e.kind == ExportKind::Func && e.name == n)
    };
    let exp = find("check")
        .or_else(|| find("run"))
        .or_else(|| find("search"))
        .or_else(|| module.exports.iter().find(|e| e.kind == ExportKind::Func))
        .ok_or("wasm step refl: no exported function")?;
    Ok(exp.index as usize)
}

fn validate_func_cfg(module: &DetModule, func_idx: usize) -> Result<ValidatedFuncCfg, &'static str> {
    let func = *module
        .funcs
        .get(func_idx)
        .ok_or("wasm step refl: bad func index")?;
    let ft = *module
        .types
        .get(func.type_idx as usize)
        .ok_or("wasm step refl: bad func type")?;
    let params = module.params_of(ft);
    let extra_locals = module.locals_of(func);
    if !params.iter().all(|&t| t == ValType::I32)
        || !extra_locals.iter().all(|&t| t == ValType::I32)
        || ft.result != Some(ValType::I32)
    {
        return Err("wasm step refl: only pure-i32 functions returning i32 supported");
    }
    let total_locals = params.len().saturating_add(extra_locals.len());
    if total_locals > MAX_REFL_LOCALS {
        return Err("wasm step refl: too many locals");
    }
    let ops = module.ops_of(func);
    if ops.is_empty() || ops.len() > MAX_BRIDGE_OPS || !matches!(ops.last(), Some(Op::End)) {
        return Err("wasm step refl: invalid function body");
    }

    let mut entry_ok = vec![false; ops.len()];
    let mut br_targets: Vec<Option<u32>> = vec![None; ops.len()];
    let mut ctrl: Vec<ReflCtrl> = Vec::with_capacity(16);
    ctrl.push(ReflCtrl::Func);
    let mut stack_h = 0usize;
    let mut unreachable = false;

    for (pc, &op) in ops.iter().enumerate() {
        if !unreachable && stack_h == 0 {
            entry_ok[pc] = true;
        }
        match op {
            Op::Nop => {}
            Op::Block { end_pc, result } => {
                if result.is_some() || ctrl.len() >= MAX_REFL_CTRL_DEPTH {
                    return Err("wasm step refl: non-void or over-nested block");
                }
                if !unreachable && stack_h != 0 {
                    return Err("wasm step refl: non-empty stack at block");
                }
                ctrl.push(ReflCtrl::Block {
                    target_pc: end_pc.saturating_add(1),
                });
            }
            Op::Loop { result } => {
                if result.is_some() || ctrl.len() >= MAX_REFL_CTRL_DEPTH {
                    return Err("wasm step refl: non-void or over-nested loop");
                }
                if !unreachable && stack_h != 0 {
                    return Err("wasm step refl: non-empty stack at loop");
                }
                ctrl.push(ReflCtrl::Loop {
                    target_pc: (pc as u32).saturating_add(1),
                });
            }
            Op::If { end_pc, result, .. } => {
                if result.is_some() || ctrl.len() >= MAX_REFL_CTRL_DEPTH {
                    return Err("wasm step refl: non-void or over-nested if");
                }
                if !unreachable {
                    if stack_h != 1 {
                        return Err("wasm step refl: stack height must be 1 at if");
                    }
                    stack_h = 0;
                }
                ctrl.push(ReflCtrl::If {
                    target_pc: end_pc.saturating_add(1),
                });
            }
            Op::Else { .. } => {
                if !matches!(ctrl.last(), Some(ReflCtrl::If { .. })) {
                    return Err("wasm step refl: misplaced else");
                }
                if !unreachable && stack_h != 0 {
                    return Err("wasm step refl: non-empty stack at else");
                }
                stack_h = 0;
                unreachable = false;
            }
            Op::End => {
                let Some(top) = ctrl.pop() else {
                    return Err("wasm step refl: ctrl underflow");
                };
                match top {
                    ReflCtrl::Func => {
                        if !unreachable && stack_h != 1 {
                            return Err("wasm step refl: function end stack mismatch");
                        }
                        if pc + 1 != ops.len() {
                            return Err("wasm step refl: trailing ops after func end");
                        }
                    }
                    ReflCtrl::Block { .. } | ReflCtrl::Loop { .. } | ReflCtrl::If { .. } => {
                        if !unreachable && stack_h != 0 {
                            return Err("wasm step refl: non-empty stack at block end");
                        }
                        stack_h = 0;
                        unreachable = false;
                    }
                }
            }
            Op::Br(depth) => {
                let d = depth as usize;
                let Some(idx) = ctrl.len().checked_sub(1 + d) else {
                    return Err("wasm step refl: invalid br depth");
                };
                match ctrl[idx] {
                    ReflCtrl::Func => {
                        if !unreachable && stack_h != 1 {
                            return Err("wasm step refl: br to func needs 1 i32");
                        }
                        br_targets[pc] = None;
                    }
                    ReflCtrl::Block { target_pc }
                    | ReflCtrl::Loop { target_pc }
                    | ReflCtrl::If { target_pc } => {
                        if !unreachable && stack_h != 0 {
                            return Err("wasm step refl: br to block needs empty stack");
                        }
                        br_targets[pc] = Some(target_pc);
                    }
                }
                stack_h = 0;
                unreachable = true;
            }
            Op::BrIf(depth) => {
                let d = depth as usize;
                let Some(idx) = ctrl.len().checked_sub(1 + d) else {
                    return Err("wasm step refl: invalid br_if depth");
                };
                let target_pc = match ctrl[idx] {
                    ReflCtrl::Func => return Err("wasm step refl: br_if to func unsupported"),
                    ReflCtrl::Block { target_pc }
                    | ReflCtrl::Loop { target_pc }
                    | ReflCtrl::If { target_pc } => target_pc,
                };
                if !unreachable {
                    if stack_h != 1 {
                        return Err("wasm step refl: stack height must be 1 at br_if");
                    }
                    stack_h = 0;
                }
                br_targets[pc] = Some(target_pc);
            }
            Op::Return => {
                if !unreachable && stack_h != 1 {
                    return Err("wasm step refl: return needs 1 i32");
                }
                stack_h = 0;
                unreachable = true;
            }
            Op::Call(callee) => {
                let cf = *module
                    .funcs
                    .get(callee as usize)
                    .ok_or("wasm step refl: bad call index")?;
                let cft = *module
                    .types
                    .get(cf.type_idx as usize)
                    .ok_or("wasm step refl: bad callee type")?;
                let cp = module.params_of(cft);
                if !cp.iter().all(|&t| t == ValType::I32) || cft.result != Some(ValType::I32) {
                    return Err("wasm step refl: non-i32 callee unsupported");
                }
                if !unreachable {
                    if stack_h < cp.len() {
                        return Err("wasm step refl: call stack underflow");
                    }
                    stack_h = stack_h - cp.len() + 1;
                    if stack_h > MAX_REFL_STACK_DEPTH {
                        return Err("wasm step refl: stack depth exceeded");
                    }
                }
            }
            Op::Drop => {
                if !unreachable {
                    stack_h = stack_h
                        .checked_sub(1)
                        .ok_or("wasm step refl: stack underflow")?;
                }
            }
            Op::I32Const(_) => {
                if !unreachable {
                    stack_h += 1;
                    if stack_h > MAX_REFL_STACK_DEPTH {
                        return Err("wasm step refl: stack depth exceeded");
                    }
                }
            }
            Op::LocalGet(idx) => {
                if (idx as usize) >= total_locals {
                    return Err("wasm step refl: bad local");
                }
                if !unreachable {
                    stack_h += 1;
                    if stack_h > MAX_REFL_STACK_DEPTH {
                        return Err("wasm step refl: stack depth exceeded");
                    }
                }
            }
            Op::LocalSet(idx) => {
                if (idx as usize) >= total_locals {
                    return Err("wasm step refl: bad local");
                }
                if !unreachable {
                    stack_h = stack_h
                        .checked_sub(1)
                        .ok_or("wasm step refl: stack underflow")?;
                }
            }
            Op::LocalTee(idx) => {
                if (idx as usize) >= total_locals {
                    return Err("wasm step refl: bad local");
                }
                if !unreachable && stack_h == 0 {
                    return Err("wasm step refl: stack underflow");
                }
            }
            Op::GlobalGet(idx) => {
                if (idx as usize) >= module.globals.len() {
                    return Err("wasm step refl: bad global");
                }
                if !unreachable {
                    stack_h += 1;
                    if stack_h > MAX_REFL_STACK_DEPTH {
                        return Err("wasm step refl: stack depth exceeded");
                    }
                }
            }
            Op::GlobalSet(idx) => {
                let g = module
                    .globals
                    .get(idx as usize)
                    .ok_or("wasm step refl: bad global")?;
                if !g.mutable {
                    return Err("wasm step refl: immutable global set");
                }
                if !unreachable {
                    stack_h = stack_h
                        .checked_sub(1)
                        .ok_or("wasm step refl: stack underflow")?;
                }
            }
            Op::Load(LoadKind::I32 | LoadKind::I32U8, _) => {
                if !module.has_memory {
                    return Err("wasm step refl: load without memory");
                }
                if !unreachable && stack_h == 0 {
                    return Err("wasm step refl: stack underflow");
                }
            }
            Op::Store(StoreKind::I32, _) => {
                if !module.has_memory {
                    return Err("wasm step refl: store without memory");
                }
                if !unreachable {
                    stack_h = stack_h
                        .checked_sub(2)
                        .ok_or("wasm step refl: stack underflow")?;
                }
            }
            Op::Alu(alu) => {
                let Some(bop) = BlockAluOp::from_alu_op(alu) else {
                    return Err("wasm step refl: unsupported alu op");
                };
                if !unreachable {
                    if bop.is_unary() {
                        if stack_h == 0 {
                            return Err("wasm step refl: stack underflow");
                        }
                    } else {
                        if stack_h < 2 {
                            return Err("wasm step refl: stack underflow");
                        }
                        stack_h -= 1;
                    }
                }
            }
            _ => return Err("wasm step refl: unsupported opcode"),
        }
    }
    if !ctrl.is_empty() {
        return Err("wasm step refl: unclosed control frame");
    }
    Ok(ValidatedFuncCfg {
        entry_ok,
        br_targets,
        num_locals: total_locals as u32,
    })
}

fn validate_module_for_refl(
    module: &DetModule,
    cfg: VmMemoryConfig,
) -> Result<(u32, u32, u64, Vec<u32>), &'static str> {
    let eff_max_pages = cfg.max_mem_pages.min(MAX_MEM_PAGES);
    if !module.has_memory || module.mem_min == 0 || module.mem_min > eff_max_pages {
        return Err("wasm step refl: module must have valid non-zero linear memory");
    }
    if !module.data_segments.is_empty() {
        return Err("wasm step refl: data segments unsupported");
    }
    if module.funcs.is_empty() || module.funcs.len() > MAX_REFL_FUNCS {
        return Err("wasm step refl: invalid function count");
    }
    if module.globals.len() > MAX_REFL_GLOBALS {
        return Err("wasm step refl: too many globals");
    }
    let mut global_inits = Vec::with_capacity(module.globals.len());
    for g in &module.globals {
        match g.init {
            Val::I32(v) => global_inits.push(v),
            _ => return Err("wasm step refl: non-i32 global unsupported"),
        }
    }
    for fidx in 0..module.funcs.len() {
        let _ = validate_func_cfg(module, fidx)?;
    }
    let entry_func = find_entry_export(module)?;
    let ef = *module
        .funcs
        .get(entry_func)
        .ok_or("wasm step refl: bad entry func")?;
    let eft = *module
        .types
        .get(ef.type_idx as usize)
        .ok_or("wasm step refl: bad entry type")?;
    if module.params_of(eft) != [ValType::I32] || eft.result != Some(ValType::I32) {
        return Err("wasm step refl: entry must have signature (i32) -> (i32)");
    }
    let mem_len = module
        .mem_min
        .checked_mul(PAGE_SIZE as u32)
        .ok_or("wasm step refl: mem_len overflow")?;
    let alloc_fuel = u64::from(module.mem_min)
        .checked_mul(cfg.page_alloc_fuel)
        .ok_or("wasm step refl: allocation fuel exceeds u64")?;
    Ok((entry_func as u32, mem_len, alloc_fuel, global_inits))
}

pub fn lift_detvm_init(
    module: &DetModule,
    cfg: VmMemoryConfig,
) -> Result<DetVmInitLift, &'static str> {
    let (entry_func, mem_len, alloc_fuel, global_inits) = validate_module_for_refl(module, cfg)?;
    let ef = *module
        .funcs
        .get(entry_func as usize)
        .ok_or("wasm step refl: bad entry func")?;
    let total_locals = 1u32.saturating_add(module.locals_of(ef).len() as u32);
    Ok(DetVmInitLift {
        entry_func,
        mem_len,
        alloc_fuel,
        total_locals,
        global_inits,
    })
}

#[inline]
fn push_vm_node(
    nodes: &mut Vec<VmExprNode>,
    depths: &mut Vec<u16>,
    sizes: &mut Vec<u32>,
    node: VmExprNode,
    d: u16,
    sz: u32,
) -> Result<usize, &'static str> {
    if nodes.len() >= MAX_BRIDGE_NODES || d > MAX_BRIDGE_DEPTH || sz > MAX_BRIDGE_TREE_SIZE {
        return Err("wasm step refl: expression exceeds complexity bound");
    }
    let id = nodes.len();
    nodes.push(node);
    depths.push(d);
    sizes.push(sz);
    Ok(id)
}

pub fn lift_detvm_block(
    module: &DetModule,
    func_idx: u32,
    start_pc: u32,
    end_pc: u32,
    cfg: VmMemoryConfig,
) -> Result<DetVmBlockLift, &'static str> {
    let (_, mem_len, _, _) = validate_module_for_refl(module, cfg)?;
    let fidx = func_idx as usize;
    let validated = validate_func_cfg(module, fidx)?;
    let func = *module
        .funcs
        .get(fidx)
        .ok_or("wasm step refl: bad func index")?;
    let ops = module.ops_of(func);
    let spc = start_pc as usize;
    let epc = end_pc as usize;
    if spc >= epc || epc > ops.len() {
        return Err("wasm step refl: invalid pc range");
    }
    if !validated.entry_ok.get(spc).copied().unwrap_or(false) {
        return Err("wasm step refl: start_pc is not a valid stack-empty CFG entry");
    }

    let num_locals = validated.num_locals;
    let num_globals = module.globals.len() as u32;
    let mut nodes: Vec<VmExprNode> = Vec::with_capacity(64);
    let mut depths: Vec<u16> = Vec::with_capacity(64);
    let mut sizes: Vec<u32> = Vec::with_capacity(64);
    let mut locals: Vec<usize> = Vec::with_capacity(num_locals as usize);
    for i in 0..num_locals {
        locals.push(push_vm_node(
            &mut nodes,
            &mut depths,
            &mut sizes,
            VmExprNode::Local(i),
            1,
            1,
        )?);
    }
    let mut globals: Vec<usize> = Vec::with_capacity(num_globals as usize);
    for g in 0..num_globals {
        globals.push(push_vm_node(
            &mut nodes,
            &mut depths,
            &mut sizes,
            VmExprNode::Global(g),
            1,
            1,
        )?);
    }
    let mut guards: Vec<VmBoundsGuard> = Vec::new();
    let mut mem_write: Option<VmMemWrite> = None;
    let mut stack: Vec<usize> = Vec::with_capacity(16);

    let mut pc = spc;
    let mut term: Option<VmBlockTerm> = None;
    let mut cost: u64 = (epc - spc) as u64;

    while pc < epc {
        let op = ops[pc];
        let is_last = pc + 1 == epc;
        match op {
            Op::Nop | Op::Block { .. } | Op::Loop { .. } => {}
            Op::End => {
                if pc + 1 == ops.len() {
                    if !is_last {
                        return Err("wasm step refl: func end before end_pc");
                    }
                    let &[val] = stack.as_slice() else {
                        return Err("wasm step refl: func end needs single i32 result");
                    };
                    term = Some(VmBlockTerm::Return { val });
                } else if !stack.is_empty() {
                    return Err("wasm step refl: non-empty stack at inner end");
                }
            }
            Op::Else { end_pc: else_end } => {
                if !is_last || !stack.is_empty() {
                    return Err("wasm step refl: else must terminate block with empty stack");
                }
                term = Some(VmBlockTerm::Jump {
                    target_pc: else_end.saturating_add(1),
                });
            }
            Op::If {
                else_pc,
                end_pc: if_end,
                ..
            } => {
                if !is_last {
                    return Err("wasm step refl: if must terminate block");
                }
                let &[cond] = stack.as_slice() else {
                    return Err("wasm step refl: if needs single cond on stack");
                };
                let taken_pc = (pc as u32).saturating_add(1);
                let fallthrough_pc = if else_pc != 0 {
                    else_pc.saturating_add(1)
                } else {
                    if_end.saturating_add(1)
                };
                term = Some(VmBlockTerm::Branch {
                    cond,
                    taken_pc,
                    fallthrough_pc,
                });
            }
            Op::Br(_) => {
                if !is_last {
                    return Err("wasm step refl: br must terminate block");
                }
                match validated.br_targets[pc] {
                    Some(target_pc) => {
                        if !stack.is_empty() {
                            return Err("wasm step refl: br target needs empty stack");
                        }
                        term = Some(VmBlockTerm::Jump { target_pc });
                    }
                    None => {
                        let &[val] = stack.as_slice() else {
                            return Err("wasm step refl: br to func needs single i32");
                        };
                        term = Some(VmBlockTerm::Return { val });
                    }
                }
            }
            Op::BrIf(_) => {
                if !is_last {
                    return Err("wasm step refl: br_if must terminate block");
                }
                let Some(taken_pc) = validated.br_targets[pc] else {
                    return Err("wasm step refl: br_if to func unsupported");
                };
                let &[cond] = stack.as_slice() else {
                    return Err("wasm step refl: br_if needs single cond");
                };
                term = Some(VmBlockTerm::Branch {
                    cond,
                    taken_pc,
                    fallthrough_pc: (pc as u32).saturating_add(1),
                });
            }
            Op::Return => {
                if !is_last {
                    return Err("wasm step refl: return must terminate block");
                }
                let &[val] = stack.as_slice() else {
                    return Err("wasm step refl: return needs single i32");
                };
                term = Some(VmBlockTerm::Return { val });
            }
            Op::Call(callee) => {
                if pc + 2 != epc {
                    return Err(
                        "wasm step refl: call must be at end_pc - 2 followed by local.set/return/end",
                    );
                }
                if mem_write.is_some() {
                    return Err("wasm step refl: split block between store and call");
                }
                let cf = *module
                    .funcs
                    .get(callee as usize)
                    .ok_or("wasm step refl: bad callee")?;
                let cft = *module
                    .types
                    .get(cf.type_idx as usize)
                    .ok_or("wasm step refl: bad callee type")?;
                let p_cnt = module.params_of(cft).len();
                if stack.len() != p_cnt {
                    return Err("wasm step refl: call must consume entire operand stack");
                }
                let args = std::mem::take(&mut stack);
                let post_op = ops[pc + 1];
                let post = match post_op {
                    Op::LocalSet(dst) => {
                        if (dst as usize) >= (num_locals as usize) {
                            return Err("wasm step refl: bad post-call local.set");
                        }
                        if epc >= ops.len() || !validated.entry_ok.get(epc).copied().unwrap_or(false)
                        {
                            return Err("wasm step refl: post-call next_pc invalid");
                        }
                        CallPost::LocalSet {
                            dst,
                            next_pc: epc as u32,
                        }
                    }
                    Op::Return => CallPost::Return,
                    Op::End if pc + 2 == ops.len() => CallPost::Return,
                    _ => {
                        return Err(
                            "wasm step refl: call must be followed by local.set, return, or func end",
                        )
                    }
                };
                cost = (pc + 1 - spc) as u64;
                term = Some(VmBlockTerm::Call {
                    callee_idx: callee,
                    callee_extra_locals: module.locals_of(cf).len() as u32,
                    args,
                    post,
                });
                break;
            }
            Op::Drop => {
                stack.pop().ok_or("wasm step refl: stack underflow")?;
            }
            Op::I32Const(v) => {
                let id = push_vm_node(
                    &mut nodes,
                    &mut depths,
                    &mut sizes,
                    VmExprNode::Const(v),
                    1,
                    1,
                )?;
                stack.push(id);
            }
            Op::LocalGet(idx) => {
                let &id = locals
                    .get(idx as usize)
                    .ok_or("wasm step refl: bad local")?;
                stack.push(id);
            }
            Op::LocalSet(idx) => {
                let id = stack.pop().ok_or("wasm step refl: stack underflow")?;
                let slot = locals
                    .get_mut(idx as usize)
                    .ok_or("wasm step refl: bad local")?;
                *slot = id;
            }
            Op::LocalTee(idx) => {
                let &id = stack.last().ok_or("wasm step refl: stack underflow")?;
                let slot = locals
                    .get_mut(idx as usize)
                    .ok_or("wasm step refl: bad local")?;
                *slot = id;
            }
            Op::GlobalGet(idx) => {
                let &id = globals
                    .get(idx as usize)
                    .ok_or("wasm step refl: bad global")?;
                stack.push(id);
            }
            Op::GlobalSet(idx) => {
                let id = stack.pop().ok_or("wasm step refl: stack underflow")?;
                let slot = globals
                    .get_mut(idx as usize)
                    .ok_or("wasm step refl: bad global")?;
                *slot = id;
            }
            Op::Load(kind, off) => {
                if mem_write.is_some() {
                    return Err("wasm step refl: load after store in same block; split block");
                }
                let base = stack.pop().ok_or("wasm step refl: stack underflow")?;
                let width: u64 = match kind {
                    LoadKind::I32U8 => 1,
                    LoadKind::I32 => 4,
                    _ => return Err("wasm step refl: unsupported load kind"),
                };
                let needed = u64::from(off).saturating_add(width);
                if needed > u64::from(mem_len) {
                    return Err("wasm step refl: load offset exceeds memory length");
                }
                let limit = (u64::from(mem_len) - needed) as u32;
                guards.push(VmBoundsGuard { base, limit });
                let bd = *depths.get(base).ok_or("wasm step refl: invalid node")?;
                let bs = *sizes.get(base).ok_or("wasm step refl: invalid node")?;
                let node = match kind {
                    LoadKind::I32U8 => VmExprNode::Mem8 { base, offset: off },
                    LoadKind::I32 => VmExprNode::Mem32 { base, offset: off },
                    _ => return Err("wasm step refl: unsupported load kind"),
                };
                let id = push_vm_node(
                    &mut nodes,
                    &mut depths,
                    &mut sizes,
                    node,
                    bd.saturating_add(2),
                    bs.saturating_add(3),
                )?;
                stack.push(id);
            }
            Op::Store(StoreKind::I32, off) => {
                if mem_write.is_some() {
                    return Err("wasm step refl: at most one store per lifted block; split block");
                }
                let val = stack.pop().ok_or("wasm step refl: stack underflow")?;
                let base = stack.pop().ok_or("wasm step refl: stack underflow")?;
                let needed = u64::from(off).saturating_add(4);
                if needed > u64::from(mem_len) {
                    return Err("wasm step refl: store offset exceeds memory length");
                }
                let limit = (u64::from(mem_len) - needed) as u32;
                guards.push(VmBoundsGuard { base, limit });
                mem_write = Some(VmMemWrite {
                    base,
                    offset: off,
                    val,
                });
            }
            Op::Alu(alu_op) => {
                let bop = BlockAluOp::from_alu_op(alu_op).ok_or("wasm step refl: unsupported alu")?;
                let (lhs, rhs) = if bop.is_unary() {
                    let a = stack.pop().ok_or("wasm step refl: stack underflow")?;
                    let z = push_vm_node(
                        &mut nodes,
                        &mut depths,
                        &mut sizes,
                        VmExprNode::Const(0),
                        1,
                        1,
                    )?;
                    (a, z)
                } else {
                    let b = stack.pop().ok_or("wasm step refl: stack underflow")?;
                    let a = stack.pop().ok_or("wasm step refl: stack underflow")?;
                    (a, b)
                };
                let dl = *depths.get(lhs).ok_or("wasm step refl: invalid node")?;
                let dr = *depths.get(rhs).ok_or("wasm step refl: invalid node")?;
                let sl = *sizes.get(lhs).ok_or("wasm step refl: invalid node")?;
                let sr = *sizes.get(rhs).ok_or("wasm step refl: invalid node")?;
                let id = push_vm_node(
                    &mut nodes,
                    &mut depths,
                    &mut sizes,
                    VmExprNode::Alu { op: bop, lhs, rhs },
                    dl.max(dr).saturating_add(1),
                    sl.saturating_add(sr).saturating_add(1),
                )?;
                stack.push(id);
            }
            _ => return Err("wasm step refl: unsupported opcode"),
        }
        pc += 1;
    }

    let term = match term {
        Some(t) => t,
        None => {
            if !stack.is_empty() {
                return Err("wasm step refl: fallthrough block must end with empty stack");
            }
            if epc >= ops.len() || !validated.entry_ok.get(epc).copied().unwrap_or(false) {
                return Err("wasm step refl: fallthrough end_pc is not a valid CFG entry");
            }
            VmBlockTerm::Jump { target_pc: end_pc }
        }
    };

    Ok(DetVmBlockLift {
        func_idx,
        start_pc,
        end_pc,
        mem_len,
        cost,
        num_locals,
        num_globals,
        nodes,
        guards,
        locals,
        globals,
        mem_write,
        term,
    })
}
