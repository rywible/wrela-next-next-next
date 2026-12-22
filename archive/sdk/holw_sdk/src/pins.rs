//! Strictly untrusted Category 3a SDK module: Legacy Layer-1 reflection pin helpers.
//!
//! Zero TCB and zero logical authority — migrated from legacy Rust Layer-1
//! (`core/src/pins.rs`) for PR-50 preparation. All Layer-0 logical admission
//! goes strictly through `holw_core::seed::SeedCore` (`kernel/c99/holw-seed`).

//! Content pins for the two archive interfaces trusted at checker registration.
//! The roots are not names for arbitrary predicates. Each digest commits to the
//! entire graph below them, independent of interning and admission order.
use crate::hol::{FxSet, Kernel, TermKind, TypeKind, CONST_U64_ADD, TY_VM_STATE};
use crate::holb::hash_thm_concl;
use crate::sha256::{sha256, to_hex, Hash};
use std::collections::BTreeMap;

pub(crate) const PROV: u32 = 0x300b_0031;
pub(crate) const ROLLOUT: u32 = 0x3003_0031;
pub(crate) const ZERO: u32 = 0x3003_0016;
pub(crate) const BIT0: u32 = 0x3003_0022;
pub(crate) const BIT1: u32 = 0x3003_0023;

// Include the witnessed rule-tag type even though HolDeriv is a function
// (List Bool -> Pair Nat Bytes), not a separate type constructor. Include
// numeral constructors explicitly: they occur in instances, not the schema.
pub(crate) fn prov(k: &Kernel) -> bool {
    let got = closure(k, &[PROV], &[0x300b_0000]);
    got.is_some_and(|h| to_hex(&h) == "95eef4517e687a50c5d25ce06c52c2ab89f1e741468c39140af28f20eada5081")
}

pub(crate) fn rollout(k: &Kernel) -> bool {
    let got = closure(k, &[ROLLOUT, BIT0, BIT1], &[0x3003_0013]);
    got.is_some_and(|h| to_hex(&h) == "8bfa555e16b43c544602e8c3eaf694bb6d51cb537d98b70722ebda6816d9183c")
}

fn closure(k: &Kernel, roots: &[u32], type_roots: &[u32]) -> Option<Hash> {
    let a = k.arena();
    let mut constants = roots.to_vec();
    let mut constructors = type_roots.to_vec();
    let (mut terms, mut types) = (Vec::new(), Vec::new());
    let (mut seen_terms, mut seen_types) = (FxSet::default(), FxSet::default());
    let mut records = BTreeMap::new();
    // Stop early on a foreign graph; no recursion along definition edges.
    for _ in 0..100_000 {
        if let Some(c) = constants.pop() {
            if c <= CONST_U64_ADD || records.contains_key(&(0, c)) { continue; }
            let sig = a.const_sig(c)?;
            types.push(sig.ty);
            let mut rec = sig.ty_arity.to_le_bytes().to_vec();
            if let Some(rhs) = k.const_def(c) {
                rec.push(1);
                rec.extend_from_slice(&hash_thm_concl(a, rhs).ok()?);
                if sig.ty_arity != 0 {
                    rec.extend_from_slice(&hash_thm_concl(a, k.defining_equation(c)?).ok()?);
                }
                terms.push(rhs);
            } else {
                // Abs/Rep symbols: their signatures lead to the DefType record,
                // whose kernel-minted rep_abs equation binds both symbol IDs.
                rec.push(0);
            }
            records.insert((0, c), rec);
        } else if let Some(id) = constructors.pop() {
            if id <= TY_VM_STATE || records.contains_key(&(1, id)) { continue; }
            let th = k.rep_abs_thm(id)?;
            let mut rec = a.type_arity(id)?.to_le_bytes().to_vec();
            rec.extend_from_slice(&hash_thm_concl(a, th.concl).ok()?);
            records.insert((1, id), rec);
            terms.push(th.concl);
        } else if let Some(t) = terms.pop() {
            if !seen_terms.insert(t) { continue; }
            match a.terms.get(t).ok()? {
                TermKind::Const(id, args) => { constants.push(*id); types.extend_from_slice(args); }
                TermKind::App(f, x) => terms.extend_from_slice(&[*f, *x]),
                TermKind::Abs(ty, b) => { types.push(*ty); terms.push(*b); }
                TermKind::BVar(_, ty) | TermKind::FVar(_, ty) => types.push(*ty),
                _ => {}
            }
        } else if let Some(ty) = types.pop() {
            if !seen_types.insert(ty) { continue; }
            if let TypeKind::App(id, args) = a.types.get(ty).ok()? {
                constructors.push(*id);
                types.extend_from_slice(args);
            }
        } else {
            let mut preimage = b"HOLW-DEFINITIONS-V1\0".to_vec();
            for ((kind, id), rec) in records {
                preimage.push(kind);
                preimage.extend_from_slice(&id.to_le_bytes());
                preimage.extend_from_slice(&rec);
            }
            return Some(sha256(&preimage));
        }
    }
    None
}
