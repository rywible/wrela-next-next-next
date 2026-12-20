use holw_sdk::WasmBuilder;
use wrela_ir::{IrType, MachineIr};

use crate::abi::{LowerError, SeatsPlanKind};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledPlan {
    pub name: String,
    pub plan_kind: SeatsPlanKind,
    pub wasm: Vec<u8>,
    pub code_size: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledMigration {
    pub name: String,
    pub wasm: Vec<u8>,
    pub code_size: usize,
}

#[derive(Debug, Clone, Copy)]
struct SeatsProfile {
    seat_count: i32,
    all_mask: i32,
    booked_tag: i32,
    busy_tag: i32,
    released_tag: i32,
}

fn extract_seats_profile(ir: &MachineIr) -> Result<SeatsProfile, LowerError> {
    if ir.state_fields.len() != 1 || ir.state_fields[0].name != "taken" {
        return Err(LowerError::new(
            "Seats lowering expects single state field `taken`",
        ));
    }
    let seat_count = match &ir.state_fields[0].ty {
        IrType::Set(inner) => match inner.as_ref() {
            IrType::Range { start: 0, end: 3 } => 4i32,
            other => {
                return Err(LowerError::new(format!(
                    "Seats narrow lowering requires `Set<0..3>`, got `Set<{other}>`"
                )));
            }
        },
        other => {
            return Err(LowerError::new(format!(
                "Seats state `taken` must be `Set<0..3>`, got `{other}`"
            )));
        }
    };
    if !ir.views.iter().any(|v| v.name == "free" && v.params.is_empty()) {
        return Err(LowerError::new("Seats lowering requires nullary view `free`"));
    }
    if !ir.events.iter().any(|e| e.name == "reserve" && e.params.len() == 1)
        || !ir.events.iter().any(|e| e.name == "release" && e.params.len() == 1)
    {
        return Err(LowerError::new(
            "Seats lowering requires `reserve(s)` and `release(s)` events",
        ));
    }
    let booked_tag = ir
        .reply_tag("Booked")
        .ok_or_else(|| LowerError::new("missing `Booked` reply tag"))? as i32;
    let busy_tag = ir
        .reply_tag("Busy")
        .ok_or_else(|| LowerError::new("missing `Busy` reply tag"))? as i32;
    let released_tag = ir
        .reply_tag("Released")
        .ok_or_else(|| LowerError::new("missing `Released` reply tag"))? as i32;

    Ok(SeatsProfile {
        seat_count,
        all_mask: (1 << seat_count) - 1,
        booked_tag,
        busy_tag,
        released_tag,
    })
}

/// Reference plan (`Rep_ref`): 4-nibble unpacked slot array with linear scans over `i = 0..4`.
pub fn lower_seats_reference(ir: &MachineIr) -> Result<CompiledPlan, LowerError> {
    let prof = extract_seats_profile(ir)?;
    let mut b = WasmBuilder::with_export("check");
    // Locals:
    // 0: input word w
    // 1: state (16-bit 4-nibble array)
    // 2: ev (0 = reserve, 1 = release)
    // 3: seat (0..3)
    // 4: i (loop index)
    // 5: found_taken (0 or 1)
    // 6: next_state (16-bit 4-nibble array)
    // 7: reply_tag
    // 8: free_mask (4-bit view)
    // 9: slot_val (temp)
    b.local_i32s(9);

    // Unpack state, ev, seat
    b.local_get(0).i32_const(0xFFFF).i32_and().local_set(1);
    b.local_get(0)
        .i32_const(16)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .local_set(2);
    b.local_get(0)
        .i32_const(17)
        .i32_shr_u()
        .i32_const(3)
        .i32_and()
        .local_set(3);

    // Scan 1: linear scan i = 0..4 to check if `seat` is currently taken.
    b.i32_const(0).local_set(4);
    b.i32_const(0).local_set(5);
    b.block_void().loop_void();
    b.local_get(4).i32_const(prof.seat_count).i32_ge_u().br_if(1);
    // slot_val = (state >> (i << 2)) & 1
    b.local_get(1)
        .local_get(4)
        .i32_const(2)
        .i32_shl()
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .local_set(9);
    // if i == seat { if slot_val != 0 { found_taken = 1 } }
    b.local_get(4).local_get(3).i32_eq().if_void();
    b.local_get(9).if_void();
    b.i32_const(1).local_set(5);
    b.end();
    b.end();
    b.local_get(4).i32_const(1).i32_add().local_set(4);
    b.br(0);
    b.end().end();

    // Dispatch on ev: 0 = reserve, 1 = release
    b.local_get(2).i32_eqz().if_void();
    {
        // reserve(seat)
        b.local_get(5).if_void();
        {
            // Busy: keep state unchanged
            b.local_get(1).local_set(6);
            b.i32_const(prof.busy_tag).local_set(7);
        }
        b.else_();
        {
            // Booked: scan i = 0..4 rebuilding 4-nibble array with slot[seat] = 1
            b.i32_const(0).local_set(4);
            b.i32_const(0).local_set(6);
            b.block_void().loop_void();
            b.local_get(4).i32_const(prof.seat_count).i32_ge_u().br_if(1);
            b.local_get(1)
                .local_get(4)
                .i32_const(2)
                .i32_shl()
                .i32_shr_u()
                .i32_const(1)
                .i32_and()
                .local_set(9);
            b.local_get(4).local_get(3).i32_eq().if_void();
            b.i32_const(1).local_set(9);
            b.end();
            b.local_get(6)
                .local_get(9)
                .local_get(4)
                .i32_const(2)
                .i32_shl()
                .i32_shl()
                .i32_or()
                .local_set(6);
            b.local_get(4).i32_const(1).i32_add().local_set(4);
            b.br(0);
            b.end().end();
            b.i32_const(prof.booked_tag).local_set(7);
        }
        b.end();
    }
    b.else_();
    {
        // release(seat): scan i = 0..4 rebuilding 4-nibble array with slot[seat] = 0
        b.i32_const(0).local_set(4);
        b.i32_const(0).local_set(6);
        b.block_void().loop_void();
        b.local_get(4).i32_const(prof.seat_count).i32_ge_u().br_if(1);
        b.local_get(1)
            .local_get(4)
            .i32_const(2)
            .i32_shl()
            .i32_shr_u()
            .i32_const(1)
            .i32_and()
            .local_set(9);
        b.local_get(4).local_get(3).i32_eq().if_void();
        b.i32_const(0).local_set(9);
        b.end();
        b.local_get(6)
            .local_get(9)
            .local_get(4)
            .i32_const(2)
            .i32_shl()
            .i32_shl()
            .i32_or()
            .local_set(6);
        b.local_get(4).i32_const(1).i32_add().local_set(4);
        b.br(0);
        b.end().end();
        b.i32_const(prof.released_tag).local_set(7);
    }
    b.end();

    // Scan 3: linear scan i = 0..4 computing observable `free` view mask.
    b.i32_const(0).local_set(4);
    b.i32_const(0).local_set(8);
    b.block_void().loop_void();
    b.local_get(4).i32_const(prof.seat_count).i32_ge_u().br_if(1);
    b.local_get(6)
        .local_get(4)
        .i32_const(2)
        .i32_shl()
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_eqz()
        .if_void();
    b.local_get(8)
        .i32_const(1)
        .local_get(4)
        .i32_shl()
        .i32_or()
        .local_set(8);
    b.end();
    b.local_get(4).i32_const(1).i32_add().local_set(4);
    b.br(0);
    b.end().end();

    // Pack output: next_state | (reply_tag << 16) | (free_mask << 20)
    b.local_get(6)
        .local_get(7)
        .i32_const(16)
        .i32_shl()
        .i32_or()
        .local_get(8)
        .i32_const(20)
        .i32_shl()
        .i32_or();

    let wasm = b
        .finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("reference wasm verification failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledPlan {
        name: "seats_reference".to_owned(),
        plan_kind: SeatsPlanKind::Reference,
        wasm,
        code_size,
    })
}

/// Bitset data-refinement plan (`Rep_bitset`): O(1) bit-test, bit-set, bit-clear, and XOR view.
pub fn lower_seats_bitset(ir: &MachineIr) -> Result<CompiledPlan, LowerError> {
    let prof = extract_seats_profile(ir)?;
    let mut b = WasmBuilder::with_export("check");
    // Locals:
    // 0: input word w
    // 1: taken (4-bit mask)
    // 2: bit (1 << seat)
    // 3: next_taken
    // 4: reply_tag
    b.local_i32s(4);

    // taken = w & 15
    b.local_get(0).i32_const(prof.all_mask).i32_and().local_set(1);
    // bit = 1 << ((w >> 17) & 3)
    b.i32_const(1)
        .local_get(0)
        .i32_const(17)
        .i32_shr_u()
        .i32_const(3)
        .i32_and()
        .i32_shl()
        .local_set(2);

    // if ((w >> 16) & 1) != 0 -> release else -> reserve
    b.local_get(0)
        .i32_const(16)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .if_void();
    {
        // release: next_taken = taken & (15 ^ bit), reply = Released
        b.local_get(1)
            .i32_const(prof.all_mask)
            .local_get(2)
            .i32_xor()
            .i32_and()
            .local_set(3);
        b.i32_const(prof.released_tag).local_set(4);
    }
    b.else_();
    {
        // reserve: if (taken & bit) != 0 -> Busy else -> Booked
        b.local_get(1).local_get(2).i32_and().if_void();
        {
            b.local_get(1).local_set(3);
            b.i32_const(prof.busy_tag).local_set(4);
        }
        b.else_();
        {
            b.local_get(1).local_get(2).i32_or().local_set(3);
            b.i32_const(prof.booked_tag).local_set(4);
        }
        b.end();
    }
    b.end();

    // return next_taken | (reply << 16) | ((15 ^ next_taken) << 20)
    b.local_get(3)
        .local_get(4)
        .i32_const(16)
        .i32_shl()
        .i32_or()
        .i32_const(prof.all_mask)
        .local_get(3)
        .i32_xor()
        .i32_const(20)
        .i32_shl()
        .i32_or();

    let wasm = b
        .finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("bitset wasm verification failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledPlan {
        name: "seats_bitset".to_owned(),
        plan_kind: SeatsPlanKind::Bitset,
        wasm,
        code_size,
    })
}

/// Live state migration: `migrate : Rep_ref -> Rep_bitset`.
pub fn lower_seats_migrate_ref_to_bitset() -> Result<CompiledMigration, LowerError> {
    let mut b = WasmBuilder::with_export("check");
    // (r & 1) | (((r >> 4) & 1) << 1) | (((r >> 8) & 1) << 2) | (((r >> 12) & 1) << 3)
    b.local_get(0).i32_const(1).i32_and();
    b.local_get(0)
        .i32_const(4)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(1)
        .i32_shl()
        .i32_or();
    b.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(2)
        .i32_shl()
        .i32_or();
    b.local_get(0)
        .i32_const(12)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(3)
        .i32_shl()
        .i32_or();

    let wasm = b
        .finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("migrate ref->bitset wasm failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledMigration {
        name: "seats_migrate_ref_to_bitset".to_owned(),
        wasm,
        code_size,
    })
}

/// Reverse live state migration: `migrate_back : Rep_bitset -> Rep_ref`.
pub fn lower_seats_migrate_bitset_to_ref() -> Result<CompiledMigration, LowerError> {
    let mut b = WasmBuilder::with_export("check");
    // (m & 1) | (((m >> 1) & 1) << 4) | (((m >> 2) & 1) << 8) | (((m >> 3) & 1) << 12)
    b.local_get(0).i32_const(1).i32_and();
    b.local_get(0)
        .i32_const(1)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(4)
        .i32_shl()
        .i32_or();
    b.local_get(0)
        .i32_const(2)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(8)
        .i32_shl()
        .i32_or();
    b.local_get(0)
        .i32_const(3)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(12)
        .i32_shl()
        .i32_or();

    let wasm = b
        .finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("migrate bitset->ref wasm failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledMigration {
        name: "seats_migrate_bitset_to_ref".to_owned(),
        wasm,
        code_size,
    })
}

/// Negative control: accepts `reserve(s)` even when `s` is already taken (returns `Booked` instead of `Busy`).
pub fn emit_buggy_double_booking_seats() -> Result<Vec<u8>, LowerError> {
    let mut b = WasmBuilder::with_export("check");
    b.local_i32s(4);

    b.local_get(0).i32_const(15).i32_and().local_set(1);
    b.i32_const(1)
        .local_get(0)
        .i32_const(17)
        .i32_shr_u()
        .i32_const(3)
        .i32_and()
        .i32_shl()
        .local_set(2);

    b.local_get(0)
        .i32_const(16)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .if_void();
    {
        b.local_get(1)
            .i32_const(15)
            .local_get(2)
            .i32_xor()
            .i32_and()
            .local_set(3);
        b.i32_const(2).local_set(4);
    }
    b.else_();
    {
        // Bug: omits guard check `s in free` and always replies Booked (0).
        b.local_get(1).local_get(2).i32_or().local_set(3);
        b.i32_const(0).local_set(4);
    }
    b.end();

    b.local_get(3)
        .local_get(4)
        .i32_const(16)
        .i32_shl()
        .i32_or()
        .i32_const(15)
        .local_get(3)
        .i32_xor()
        .i32_const(20)
        .i32_shl()
        .i32_or();

    b.finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("buggy double-booking wasm failed: {e:?}")))
}

/// Negative control: drops seat 3 when migrating `Rep_ref -> Rep_bitset`.
pub fn emit_buggy_state_dropping_migration() -> Result<Vec<u8>, LowerError> {
    let mut b = WasmBuilder::with_export("check");
    b.local_get(0).i32_const(1).i32_and();
    b.local_get(0)
        .i32_const(4)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(1)
        .i32_shl()
        .i32_or();
    b.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_const(2)
        .i32_shl()
        .i32_or();
    // Bug: omits `(((r >> 12) & 1) << 3)`, silently dropping seat 3!

    b.finish_narrow_verified()
        .map_err(|e| LowerError::new(format!("buggy migration wasm failed: {e:?}")))
}
