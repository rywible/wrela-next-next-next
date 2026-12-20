use archive_policy::{
    emit_swar3_wasm, evaluate_checker_on_corpus, held_out_pairs, swar3_op0_table, training_pairs,
    verify_checker_exhaustive_65536, CHECKER_FUEL,
};
use holw_sdk::WasmBuilder;

fn emit_u32_table_lookup(wb: &mut WasmBuilder, idx_local: u32, table: &[u32]) {
    fn rec(wb: &mut WasmBuilder, idx_local: u32, table: &[u32], lo: usize, hi: usize) {
        if lo + 1 >= hi {
            wb.i32_const(table[lo] as i32);
            return;
        }
        let mid = lo + (hi - lo) / 2;
        wb.local_get(idx_local)
            .i32_const(mid as i32)
            .i32_lt_u()
            .if_i32();
        rec(wb, idx_local, table, lo, mid);
        wb.else_();
        rec(wb, idx_local, table, mid, hi);
        wb.end();
    }
    rec(wb, idx_local, table, 0, table.len());
}

fn emit_swar3_op_dispatch(wb: &mut WasmBuilder, op_local: u32, val_local: u32) {
    fn rec(wb: &mut WasmBuilder, op_local: u32, val_local: u32, lo: usize, hi: usize) {
        if lo + 1 == hi {
            wb.local_get(val_local);
            match lo {
                0 => {}
                1 => {
                    wb.i32_const(0x0001_0101)
                        .i32_add()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                2 => {
                    wb.i32_const(0x000f_0f0f)
                        .i32_add()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                3 => {
                    wb.i32_const(0x000f_0f0f).i32_xor();
                }
                4 => {
                    wb.i32_const(0x000f_0f0f)
                        .i32_xor()
                        .i32_const(0x0001_0101)
                        .i32_add()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                5 => {
                    wb.i32_const(0x0001_0101).i32_xor();
                }
                6 => {
                    wb.i32_const(0x0008_0808).i32_xor();
                }
                7 => {
                    wb.i32_const(0x0003_0303).i32_xor();
                }
                8 => {
                    wb.i32_const(0x000c_0c0c).i32_xor();
                }
                9 => {
                    wb.i32_const(1)
                        .i32_shl()
                        .local_get(val_local)
                        .i32_const(3)
                        .i32_shr_u()
                        .i32_or()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                10 => {
                    wb.i32_const(1)
                        .i32_shr_u()
                        .local_get(val_local)
                        .i32_const(3)
                        .i32_shl()
                        .i32_or()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                11 => {
                    wb.i32_const(2)
                        .i32_shl()
                        .local_get(val_local)
                        .i32_const(2)
                        .i32_shr_u()
                        .i32_or()
                        .i32_const(0x000f_0f0f)
                        .i32_and();
                }
                12 => {
                    wb.i32_const(1).i32_shl().i32_const(0x000f_0f0f).i32_and();
                }
                13 => {
                    wb.i32_const(1).i32_shr_u().i32_const(0x0007_0707).i32_and();
                }
                14 => {
                    wb.i32_const(0x0003_0303).i32_and();
                }
                _ => {
                    wb.i32_const(0x000c_0c0c).i32_and();
                }
            }
            return;
        }
        let mid = lo + (hi - lo) / 2;
        wb.local_get(op_local)
            .i32_const(mid as i32)
            .i32_lt_u()
            .if_i32();
        rec(wb, op_local, val_local, lo, mid);
        wb.else_();
        rec(wb, op_local, val_local, mid, hi);
        wb.end();
    }
    rec(wb, op_local, val_local, 0, 16);
}

/// Push `is_id_pair(a, b) ? 1 : 0` onto stack using pure branchless narrow ALU ops.
/// `is_id_pair(a, b)` holds iff:
///   (a == b && a ∈ {0, 3, 4, 5, 6, 7, 8, 11}) ||
///   (a == 1 && b == 2) || (a == 2 && b == 1) ||
///   (a == 9 && b == 10) || (a == 10 && b == 9).
fn emit_is_id_pair(wb: &mut WasmBuilder, a: u32, b: u32) {
    // (a == b) & ((0x09f9 >> a) & 1)
    wb.local_get(a)
        .local_get(b)
        .i32_eq()
        .i32_const(0x09f9)
        .local_get(a)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_and();
    // | ((a == 1) & (b == 2))
    wb.local_get(a)
        .i32_const(1)
        .i32_eq()
        .local_get(b)
        .i32_const(2)
        .i32_eq()
        .i32_and()
        .i32_or();
    // | ((a == 2) & (b == 1))
    wb.local_get(a)
        .i32_const(2)
        .i32_eq()
        .local_get(b)
        .i32_const(1)
        .i32_eq()
        .i32_and()
        .i32_or();
    // | ((a == 9) & (b == 10))
    wb.local_get(a)
        .i32_const(9)
        .i32_eq()
        .local_get(b)
        .i32_const(10)
        .i32_eq()
        .i32_and()
        .i32_or();
    // | ((a == 10) & (b == 9))
    wb.local_get(a)
        .i32_const(10)
        .i32_eq()
        .local_get(b)
        .i32_const(9)
        .i32_eq()
        .i32_and()
        .i32_or();
}

/// Push `collapse_idem(a, b)` in 0..=16 onto stack:
///   if a == b && (a == 14 || a == 15) { a }
///   else if a == 0 { b }
///   else if b == 0 { a }
///   else { 16 }
fn emit_collapse_idem(wb: &mut WasmBuilder, a: u32, b: u32) {
    wb.local_get(a)
        .local_get(b)
        .i32_eq()
        .local_get(a)
        .i32_const(14)
        .i32_ge_u()
        .i32_and()
        .if_i32()
        .local_get(a)
        .else_()
        .local_get(a)
        .i32_eqz()
        .if_i32()
        .local_get(b)
        .else_()
        .local_get(b)
        .i32_eqz()
        .if_i32()
        .local_get(a)
        .else_()
        .i32_const(16)
        .end()
        .end()
        .end();
}

/// Emit narrow-DetWasm checker combining all 5 algebraic rules from `archive/policy/src/search.rs`
/// with a compact-loop 3-lane SWAR (0, 7, 9) fallback + lane-0 early-exit probe.
pub fn emit_algebraic_5rule_swar3_wasm() -> Result<Vec<u8>, String> {
    let op0_table = swar3_op0_table([0, 7, 9]);
    let mut wb = WasmBuilder::with_export("check");
    // Locals:
    // 0: packed
    // 1: l (8-bit), 2: r (8-bit)
    // 3: l0, 4: l1, 5: r0, 6: r1
    // 7: tmp / swar_cur_val, 8: swar_lhs_val, 9: loop_phase
    wb.local_i32s(9);

    // Extract l, r
    wb.local_get(0).i32_const(255).i32_and().local_set(1);
    wb.local_get(0)
        .i32_const(8)
        .i32_shr_u()
        .i32_const(255)
        .i32_and()
        .local_set(2);

    // Rule 1a: syntactic equality (l == r)
    wb.local_get(1)
        .local_get(2)
        .i32_eq()
        .if_void()
        .i32_const(1)
        .ret()
        .end();

    // Unpack l0, l1, r0, r1
    wb.local_get(1).i32_const(15).i32_and().local_set(3);
    wb.local_get(1).i32_const(4).i32_shr_u().local_set(4);
    wb.local_get(2).i32_const(15).i32_and().local_set(5);
    wb.local_get(2).i32_const(4).i32_shr_u().local_set(6);

    // Rule 1b: Id commutativity: (l0 == 0 && r1 == 0 && l1 == r0) || (l1 == 0 && r0 == 0 && l0 == r1)
    wb.local_get(3)
        .i32_eqz()
        .local_get(6)
        .i32_eqz()
        .i32_and()
        .local_get(4)
        .local_get(5)
        .i32_eq()
        .i32_and()
        .local_get(4)
        .i32_eqz()
        .local_get(5)
        .i32_eqz()
        .i32_and()
        .local_get(3)
        .local_get(6)
        .i32_eq()
        .i32_and()
        .i32_or()
        .if_void()
        .i32_const(1)
        .ret()
        .end();

    // Rule 2: involution_cancel: is_id_pair(l0, l1) && is_id_pair(r0, r1)
    emit_is_id_pair(&mut wb, 3, 4);
    wb.if_void();
    emit_is_id_pair(&mut wb, 5, 6);
    wb.if_void().i32_const(1).ret().end();
    wb.end();

    // Rule 3: commutative_abelian: l0 == r1 && l1 == r0 && commutes(l0, l1)
    // is_xor_family mask: bits {3,5,6,7,8} = 0x01e8 = 488
    // rot family mask: bits {9,10,11} = 0x0e00 = 3584
    wb.local_get(3)
        .local_get(6)
        .i32_eq()
        .local_get(4)
        .local_get(5)
        .i32_eq()
        .i32_and()
        .if_void();
    wb.i32_const(488)
        .local_get(3)
        .i32_shr_u()
        .i32_const(488)
        .local_get(4)
        .i32_shr_u()
        .i32_and()
        .i32_const(1)
        .i32_and();
    wb.local_get(3)
        .i32_const(3)
        .i32_eq()
        .i32_const(3584)
        .local_get(4)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_and()
        .i32_or();
    wb.local_get(4)
        .i32_const(3)
        .i32_eq()
        .i32_const(3584)
        .local_get(3)
        .i32_shr_u()
        .i32_const(1)
        .i32_and()
        .i32_and()
        .i32_or();
    wb.if_void().i32_const(1).ret().end();
    wb.end();

    // Rule 4: idempotent_mask: cl = collapse_idem(l0, l1); if cl < 16 && cl == collapse_idem(r0, r1) { return 1; }
    emit_collapse_idem(&mut wb, 3, 4);
    wb.local_tee(7).i32_const(16).i32_lt_u().if_void();
    emit_collapse_idem(&mut wb, 5, 6);
    wb.local_get(7).i32_eq().if_void().i32_const(1).ret().end();
    wb.end();

    // Rule 5: early_exit_probe + compact-loop 3-lane SWAR on separating basis (0, 7, 9)
    // phase (local 9) = 0: evaluate (local 3, local 4) = (l0, l1), save to local 8, swap in (r0, r1), set phase=1, loop
    // phase (local 9) = 1: evaluate (local 3, local 4) = (r0, r1), early-exit on lane 0 (x=0), then check all 3 lanes
    wb.i32_const(0).local_set(9);
    wb.block_void().loop_void();
    emit_u32_table_lookup(&mut wb, 3, &op0_table);
    wb.local_set(7);
    emit_swar3_op_dispatch(&mut wb, 4, 7);
    wb.local_set(7);
    wb.local_get(9).if_void();
    // Early-exit probe on x = 0 (lane 0: low 4 bits)
    wb.local_get(7)
        .local_get(8)
        .i32_xor()
        .i32_const(15)
        .i32_and()
        .if_void()
        .i32_const(0)
        .ret()
        .end();
    // Full 3-lane separating check (0, 7, 9)
    wb.local_get(7).local_get(8).i32_eq().ret();
    wb.else_();
    wb.local_get(7).local_set(8);
    wb.local_get(5).local_set(3);
    wb.local_get(6).local_set(4);
    wb.i32_const(1).local_set(9);
    wb.br(1);
    wb.end();
    wb.end().end();
    wb.i32_const(0);

    wb.finish_narrow_verified()
        .map_err(|e| format!("algebraic5Rule narrow verify: {e:?}"))
}

fn extract_lean_byte_array(lean_src: &str, def_name: &str) -> Vec<u8> {
    let needle = format!("def {def_name} : ByteArray := ByteArray.mk #[");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in EqCheckerSpec.lean"))
        + needle.len();
    let rest = &lean_src[start..];
    let end = rest
        .find(']')
        .unwrap_or_else(|| panic!("unterminated byte array for `{def_name}`"));
    let body = &rest[..end];
    body.split(',')
        .map(str::trim)
        .filter(|tok| !tok.is_empty())
        .map(|tok| {
            let hex = tok.strip_prefix("0x").unwrap_or_else(|| {
                panic!("expected 0xNN byte literal in `{def_name}`, got `{tok}`")
            });
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{tok}` in `{def_name}`: {e}"))
        })
        .collect()
}

fn read_eq_checker_spec_lean() -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../metatheory/Metatheory/EqCheckerSpec.lean");
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()))
}

#[test]
fn pr10_swar3_fast_0_7_9_bytes_match_lean() {
    let expected = emit_swar3_wasm([0, 7, 9], true, false).expect("emit_swar3_wasm");
    let lean_src = read_eq_checker_spec_lean();
    let lean_bytes = extract_lean_byte_array(&lean_src, "swar3Fast079Wasm");
    assert_eq!(
        lean_bytes, expected,
        "swar3Fast079Wasm in EqCheckerSpec.lean must match emit_swar3_wasm([0, 7, 9], true, false) byte-for-byte"
    );

    let train = evaluate_checker_on_corpus(&lean_bytes, &training_pairs(), CHECKER_FUEL).unwrap();
    let held = evaluate_checker_on_corpus(&lean_bytes, &held_out_pairs(), CHECKER_FUEL).unwrap();
    assert!(train.is_perfect());
    assert!(held.is_perfect());
    let stats = verify_checker_exhaustive_65536(&lean_bytes, CHECKER_FUEL).expect("65536");
    assert!(stats.peak_pair_fuel <= CHECKER_FUEL);
}

#[test]
fn pr10_algebraic_5rule_bytes_match_lean() {
    let expected = emit_algebraic_5rule_swar3_wasm().expect("emit_algebraic_5rule_swar3_wasm");
    let lean_src = read_eq_checker_spec_lean();
    let lean_bytes = extract_lean_byte_array(&lean_src, "algebraic5RuleWasm");
    assert_eq!(
        lean_bytes, expected,
        "algebraic5RuleWasm in EqCheckerSpec.lean must match emit_algebraic_5rule_swar3_wasm() byte-for-byte"
    );

    let train = evaluate_checker_on_corpus(&lean_bytes, &training_pairs(), CHECKER_FUEL).unwrap();
    let held = evaluate_checker_on_corpus(&lean_bytes, &held_out_pairs(), CHECKER_FUEL).unwrap();
    assert!(train.is_perfect());
    assert!(held.is_perfect());
    let stats = verify_checker_exhaustive_65536(&lean_bytes, CHECKER_FUEL).expect("65536");
    assert!(stats.peak_pair_fuel <= CHECKER_FUEL);
}
