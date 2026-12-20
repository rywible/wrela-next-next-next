use crate::wasm::{pop_i32, pop_i64, Trap, Val};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpcodeSpec {
    pub byte: u8,
    pub op: AluOp,
    pub sym_name: &'static str,
    pub arity: u8,
}

// Count the low zero bits as the bit width of (low_bit - 1), including
// the all-zero case. The parallel sums below count bits in 2, 4, then 8-bit
// lanes before summing the lanes in the high byte of the product.
#[inline]
fn popcount(mut x: u64) -> u32 {
    x = x.wrapping_sub(x.wrapping_shr(1) & 0x5555_5555_5555_5555);
    x = (x & 0x3333_3333_3333_3333).wrapping_add(x.wrapping_shr(2) & 0x3333_3333_3333_3333);
    x = x.wrapping_add(x.wrapping_shr(4)) & 0x0f0f_0f0f_0f0f_0f0f;
    x.wrapping_mul(0x0101_0101_0101_0101).wrapping_shr(56) as u32
}

#[inline]
fn div_s32(a: u32, b: u32) -> Result<u32, Trap> {
    if b == 0 { return Err(Trap::DivByZero); }
    if a == i32::MIN as u32 && b == u32::MAX { return Err(Trap::IntOverflow); }
    match (a as i32).checked_div(b as i32) {
        Some(q) => Ok(q as u32),
        None => Err(Trap::IntOverflow),
    }
}

#[inline]
fn rem_s32(a: u32, b: u32) -> Result<u32, Trap> {
    if b == 0 { return Err(Trap::DivByZero); }
    if a == i32::MIN as u32 && b == u32::MAX { return Ok(0); }
    match (a as i32).checked_rem(b as i32) {
        Some(r) => Ok(r as u32),
        None => Ok(0), // MIN % -1
    }
}

#[inline]
fn div_s64(a: u64, b: u64) -> Result<u64, Trap> {
    if b == 0 { return Err(Trap::DivByZero); }
    if a == i64::MIN as u64 && b == u64::MAX { return Err(Trap::IntOverflow); }
    match (a as i64).checked_div(b as i64) {
        Some(q) => Ok(q as u64),
        None => Err(Trap::IntOverflow),
    }
}

#[inline]
fn rem_s64(a: u64, b: u64) -> Result<u64, Trap> {
    if b == 0 { return Err(Trap::DivByZero); }
    if a == i64::MIN as u64 && b == u64::MAX { return Ok(0); }
    match (a as i64).checked_rem(b as i64) {
        Some(r) => Ok(r as u64),
        None => Ok(0), // MIN % -1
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
        pub(crate) fn eval_alu_floor(op: AluOp, stack: &mut Vec<Val>, floor: usize) -> Result<(), Trap> {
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
