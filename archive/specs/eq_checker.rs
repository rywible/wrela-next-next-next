#![no_std]

#[spec_type]
enum CheckVerdict {
    Reject,
    Accept,
}

#[spec_type]
struct PairInput {
    lhs: Hash,
    rhs: Hash,
}

#[spec_fn]
fn verdict_accepts(v: CheckVerdict) -> bool {
    v == CheckVerdict::Accept
}

#[spec_fn]
fn outcome_ok_one(o: Outcome) -> bool {
    o == ok_i32(1)
}

#[spec_fn]
fn same_eval(lhs: Hash, rhs: Hash, inp: Bytes, fuel: u64) -> bool {
    eval_wasm(lhs, inp, fuel) == eval_wasm(rhs, inp, fuel)
}

#[spec_fn]
fn pair_same_eval(pair: PairInput, inp: Bytes, fuel: u64) -> bool {
    same_eval(pair.lhs, pair.rhs, inp, fuel)
}

#[spec_fn]
fn eq_checker_accepts_equiv(checker: Hash, lhs: Hash, rhs: Hash, inp: Bytes, fuel: u64) -> bool {
    implies(
        outcome_ok_one(eval_wasm(checker, inp, fuel)),
        same_eval(lhs, rhs, inp, fuel),
    )
}

#[spec_fn]
fn eq_checker_sound_all(checker: Hash) -> bool {
    forall(|lhs: Hash, rhs: Hash, inp: Bytes, fuel: u64| {
        eq_checker_accepts_equiv(checker, lhs, rhs, inp, fuel)
    })
}

#[intent]
fn eq_checker_spec(checker: Hash, lhs: Hash, rhs: Hash, inp: Bytes, fuel: u64) -> bool {
    requires!(eval_wasm(checker, inp, fuel) == ok_i32(1));
    ensures!(eval_wasm(lhs, inp, fuel) == eval_wasm(rhs, inp, fuel));
}
