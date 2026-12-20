use holw_core::hol::{HolArena, HolError, TermId, TypeId};

#[test]
fn scratch_self_reference_never_enters_type_recursion() {
    let mut a = HolArena::new();
    let next = TypeId(a.types.len() as u32);
    let cycle = a.ty_fun(next, a.ty_bool());
    assert_eq!(cycle, next);
    assert!(matches!(a.validate_type(cycle), Err(HolError::InvalidHolb(_))));
}

#[test]
fn scratch_term_backedge_never_enters_eager_typecheck() {
    let mut a = HolArena::new();
    let first = TermId(a.terms.len() as u32);
    let second = TermId(first.0 + 1);
    assert_eq!(a.mk_abs(a.ty_bool(), second), first);
    assert_eq!(a.mk_abs(a.ty_bool(), first), second);
    for t in [first, second] {
        assert!(matches!(a.type_of_mut(t), Err(HolError::InvalidHolb(_))));
        assert!(matches!(a.type_of(t), Err(HolError::InvalidHolb(_))));
    }
}
