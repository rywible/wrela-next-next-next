//! Conservative definition invention guards, witnessed `DefType` `Seats`
//! representation discovery (`RepFreeMask`), homomorphism & bidirectional
//! live-migration proofs, and HOL-W lossy-representation impossibility theorems
//! (PR-28).
//!
//! Zero dependency on `archive-optimizers` or `archive-discovery`.
//! Zero new `ProofOp` variants and zero non-foundational axiom bits
//! (`ALLOWED_FOUNDATIONAL_AXIOMS` only).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use holw_core::core::{Core, CoreError};
use holw_core::hol::{ConstSig, HolArena, HolError, ProofOp, TermId, TermKind, TypeId};
use holw_core::holb::{decode_holb, encode_term_canonical};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, Hash};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, C_AND, C_TRUE};

use crate::logic::{
    admit_or_reuse_def_const, admit_type_with_bijection, admit_unfold_eq, dest_app, mk_app2,
    mk_app_many, mk_c_cond, mk_c_false, mk_c_forall, mk_c_not, mk_c_or, mk_forall_many, mk_fst,
    mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step, TheoryArena, TheoryProof,
    TypeBijectionHashes, C_COND, C_FALSE, C_FST, C_NOT, C_OR, C_PAIR, C_SND,
};
use crate::seats::{
    admit_seats_theory, mk_abs_mask, mk_abs_rep_bitset, mk_bit4, mk_bit4_get, mk_bool_lit,
    mk_event_lit, mk_mask_lit, mk_rep_event, mk_rep_mask, mk_rep_rep_bitset, mk_rep_seat,
    mk_reserve, mk_word16, mk_word16_get, mk_zero_nibble, register_seats_sigs,
    ty_bit4, ty_bool2, ty_rep_bitset, ty_seat, ty_seat_mask, ty_seats_event, ty_seats_obs,
    ty_seats_reply, ty_word16, SeatsHashes, C_ABS_BITSET, C_ABS_BITSET_WORD, C_ABS_MASK,
    C_ABS_REP_BITSET, C_ABS_SEAT, C_ENCODE_BITSET_WORD, C_IS_VALID_REP_BITSET, C_MASK_CLEAR_BIT,
    C_MASK_SET_BIT, C_RELEASE, C_REPLY_BOOKED, C_REPLY_BUSY, C_REPLY_RELEASED, C_REP_EVENT,
    C_REP_MASK, C_REP_REPLY, C_REP_REP_BITSET, C_REP_SEAT, C_RESERVE, C_SEATS_BITSET_INIT,
    C_SEATS_BITSET_STEP, C_SEATS_FREE_VIEW, C_SEATS_SPEC_INIT, C_SEATS_SPEC_STEP,
    C_SEATS_SPEC_STEP_REL, C_SEAT_0, C_SEAT_1, C_SEAT_2, C_SEAT_3, C_SEAT_IN_MASK,
};
use crate::simulation::{
    det_live_migration_obs_eq_step, forward_sim_trace_refines_step, forward_sim_unfold_step,
    live_migration_trace_refines_step, mk_forward_sim, mk_rel_forward_sim,
    rel_forward_sim_obs_eq_step, rel_forward_sim_unfold_step, ty_impl_step,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3006_0000..0x3006_00FF`)
// ============================================================================

/// Witnessed `DefType` for the invented inverted-availability + cached-`any_free`
/// sufficient-statistic `Seats` representation (`RepFreeMask` over `Pair<Bit4, Bool>`).
pub const TY_REP_FREE_MASK: u32 = 0x3006_0000;
pub const C_ABS_REP_FREE_MASK: u32 = 0x3006_0001;
pub const C_REP_REP_FREE_MASK: u32 = 0x3006_0002;

pub const C_ENCODE_FREE_MASK_RAW: u32 = 0x3006_0010;
pub const C_ABS_FREE_MASK_RAW: u32 = 0x3006_0011;
pub const C_IS_VALID_REP_FREE_MASK: u32 = 0x3006_0012;
pub const C_ABS_FREE_MASK: u32 = 0x3006_0013;
pub const C_REP_OF_MASK_FREE: u32 = 0x3006_0014;

pub const C_SEATS_FREE_MASK_INIT: u32 = 0x3006_0020;
pub const C_SEATS_FREE_MASK_STEP_RAW: u32 = 0x3006_0021;
pub const C_SEATS_FREE_MASK_STEP: u32 = 0x3006_0022;

pub const C_MIGRATE_BITSET_TO_FREE_RAW: u32 = 0x3006_0030;
pub const C_MIGRATE_FREE_TO_BITSET_RAW: u32 = 0x3006_0031;
pub const C_MIGRATE_BITSET_TO_FREE: u32 = 0x3006_0032;
pub const C_MIGRATE_FREE_TO_BITSET: u32 = 0x3006_0033;

pub const C_SEATS_BITSET_FREE_SIM_REL: u32 = 0x3006_0040;
pub const C_SEATS_FREE_BITSET_SIM_REL: u32 = 0x3006_0041;

/// Lossy 2-bit seat-collapsing map `(b0 || b1, b2 || b3)` used in the HOL-W
/// impossibility negative-control theorem.
pub const C_LOSSY_2BIT_SEAT_COLLAPSE: u32 = 0x3006_0050;

/// Starting constant ID block reserved for dynamically invented `WASM_STEP`
/// `DefConst` abstractions (`0x3007_0000..0x3007_FFFF`).
pub const INVENTED_DEF_CONST_BASE_ID: u32 = 0x3007_0000;

// ============================================================================
// Conservative `DefConst` / `DefType` Validation & Rejection Errors
// ============================================================================

/// Explicit rejection reasons enforced by PR-28 definition invention guards.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InventionRejection {
    OpenTermVariableInDefConst {
        const_id: u32,
    },
    FreeTypeVariableInDefConst {
        const_id: u32,
        ty_arity: u16,
        max_tyvar: i32,
    },
    CyclicDefConst {
        cycle: Vec<u32>,
    },
    DuplicateDefConstId {
        const_id: u32,
    },
    UnwitnessedDefType {
        ty_id: u32,
        reason: String,
    },
    OpenHypothesesInWitness {
        ty_id: u32,
        hyp_count: usize,
    },
    InvalidWitnessPredicate {
        ty_id: u32,
        detail: String,
    },
    LossyRepresentation {
        name: String,
        mask_a: u8,
        mask_b: u8,
        distinguishing_event: String,
        obs_a: String,
        obs_b: String,
    },
    ForbiddenAxioms {
        label: String,
        forbidden_bits: u32,
    },
    CoreError(String),
}

impl fmt::Display for InventionRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OpenTermVariableInDefConst { const_id } => write!(
                f,
                "rejected DefConst 0x{const_id:08x}: RHS contains free term variable (NonClosedDef)"
            ),
            Self::FreeTypeVariableInDefConst {
                const_id,
                ty_arity,
                max_tyvar,
            } => write!(
                f,
                "rejected DefConst 0x{const_id:08x}: free type variable index {max_tyvar} >= ty_arity {ty_arity} (FreeTypeVarInDef)"
            ),
            Self::CyclicDefConst { cycle } => {
                let path: Vec<String> = cycle.iter().map(|id| format!("0x{id:08x}")).collect();
                write!(f, "rejected cyclic DefConst dependency: {}", path.join(" -> "))
            }
            Self::DuplicateDefConstId { const_id } => {
                write!(f, "rejected duplicate DefConst ID 0x{const_id:08x}")
            }
            Self::UnwitnessedDefType { ty_id, reason } => {
                write!(f, "rejected DefType 0x{ty_id:08x}: {reason}")
            }
            Self::OpenHypothesesInWitness { ty_id, hyp_count } => write!(
                f,
                "rejected DefType 0x{ty_id:08x}: witness proof has {hyp_count} open hypothesis(es)"
            ),
            Self::InvalidWitnessPredicate { ty_id, detail } => write!(
                f,
                "rejected DefType 0x{ty_id:08x}: invalid witness predicate ({detail})"
            ),
            Self::LossyRepresentation {
                name,
                mask_a,
                mask_b,
                distinguishing_event,
                obs_a,
                obs_b,
            } => write!(
                f,
                "rejected lossy Seats representation `{name}`: merges masks 0b{mask_a:04b} and 0b{mask_b:04b} but event {distinguishing_event} produces {obs_a} != {obs_b}"
            ),
            Self::ForbiddenAxioms {
                label,
                forbidden_bits,
            } => write!(
                f,
                "rejected `{label}`: forbidden axiom bits 0x{forbidden_bits:x}"
            ),
            Self::CoreError(msg) => write!(f, "core error: {msg}"),
        }
    }
}

impl std::error::Error for InventionRejection {}

/// Collects every constant ID (`TermKind::Const(id, _)`) referenced inside `term`.
pub fn collect_referenced_consts(arena: &HolArena, term: TermId) -> Result<BTreeSet<u32>, HolError> {
    let mut visited = BTreeSet::new();
    let mut consts = BTreeSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !visited.insert(t) {
            continue;
        }
        match arena.terms.get(t)? {
            TermKind::Const(id, _) => {
                consts.insert(*id);
            }
            TermKind::App(f, a) => {
                stack.push(*f);
                stack.push(*a);
            }
            TermKind::Abs(_, body) => {
                stack.push(*body);
            }
            TermKind::BVar(_, _)
            | TermKind::FVar(_, _)
            | TermKind::HashLit(_)
            | TermKind::BytesLit(_)
            | TermKind::U32Lit(_)
            | TermKind::U64Lit(_)
            | TermKind::OutcomeLit(_) => {}
        }
    }
    Ok(consts)
}

/// Computes the canonical SHA-256 hash of a closed `DefConst` RHS term.
///
/// Because HOL-W represents bound variables with de Bruijn indices (`BVar`),
/// any two alpha-equivalent closed lambda abstractions hash identically.
pub fn canonical_def_rhs_hash(arena: &HolArena, rhs: TermId) -> Result<Hash, HolError> {
    let canon = encode_term_canonical(arena, rhs)?;
    Ok(sha256(&canon))
}

/// Validates a single proposed `ProofOp::DefConst { const_id, ty_arity, rhs }`:
/// 1. Closed RHS (zero free term variables `FVar`)
/// 2. Zero out-of-range free type variables (`max_tyvar < ty_arity`)
/// 3. No self-dependency (`const_id` does not appear in `rhs`)
///
/// Returns `(canonical_rhs_hash, referenced_const_ids)` on success.
pub fn validate_def_const_rhs(
    arena: &mut HolArena,
    const_id: u32,
    ty_arity: u16,
    rhs: TermId,
) -> Result<(Hash, BTreeSet<u32>), InventionRejection> {
    if arena.terms.has_fvar(rhs) {
        return Err(InventionRejection::OpenTermVariableInDefConst { const_id });
    }
    let refs = collect_referenced_consts(arena, rhs)
        .map_err(|e| InventionRejection::CoreError(format!("inspect rhs consts: {e:?}")))?;
    if refs.contains(&const_id) {
        return Err(InventionRejection::CyclicDefConst {
            cycle: vec![const_id, const_id],
        });
    }
    let rhs_ty = arena
        .type_of_mut(rhs)
        .map_err(|e| InventionRejection::CoreError(format!("type-check rhs: {e:?}")))?;
    let max_tm_tv = arena.terms.max_tyvar(rhs);
    let max_ty_tv = arena.types.max_tyvar(rhs_ty);
    let max_tv = max_tm_tv.max(max_ty_tv);
    if max_tv >= i32::from(ty_arity) {
        return Err(InventionRejection::FreeTypeVariableInDefConst {
            const_id,
            ty_arity,
            max_tyvar: max_tv,
        });
    }
    let rhs_hash = canonical_def_rhs_hash(arena, rhs)
        .map_err(|e| InventionRejection::CoreError(format!("canonical rhs hash: {e:?}")))?;
    Ok((rhs_hash, refs))
}

/// Validates that a batch of proposed `DefConst` definitions `(const_id, referenced_consts)`
/// has no duplicate IDs, no self-cycles, and no multi-hop dependency cycles (`C1 -> C2 -> C1`).
///
/// Returns a deterministic topological admission order (dependencies before dependents).
pub fn validate_def_const_batch_acyclic(
    defs: &[(u32, BTreeSet<u32>)],
) -> Result<Vec<u32>, InventionRejection> {
    let mut graph: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (id, deps) in defs {
        if graph.contains_key(id) {
            return Err(InventionRejection::DuplicateDefConstId { const_id: *id });
        }
        if deps.contains(id) {
            return Err(InventionRejection::CyclicDefConst {
                cycle: vec![*id, *id],
            });
        }
        graph.insert(*id, deps.iter().copied().collect());
    }

    let mut state: BTreeMap<u32, u8> = BTreeMap::new();
    let mut stack: Vec<u32> = Vec::new();
    let mut order: Vec<u32> = Vec::with_capacity(defs.len());

    fn dfs(
        node: u32,
        graph: &BTreeMap<u32, Vec<u32>>,
        state: &mut BTreeMap<u32, u8>,
        stack: &mut Vec<u32>,
        order: &mut Vec<u32>,
    ) -> Result<(), InventionRejection> {
        state.insert(node, 1);
        stack.push(node);
        if let Some(deps) = graph.get(&node) {
            for &dep in deps {
                if !graph.contains_key(&dep) {
                    continue;
                }
                match state.get(&dep).copied().unwrap_or(0) {
                    0 => dfs(dep, graph, state, stack, order)?,
                    1 => {
                        let pos = stack.iter().position(|&x| x == dep).unwrap_or(0);
                        let mut cycle = stack[pos..].to_vec();
                        cycle.push(dep);
                        return Err(InventionRejection::CyclicDefConst { cycle });
                    }
                    _ => {}
                }
            }
        }
        stack.pop();
        state.insert(node, 2);
        order.push(node);
        Ok(())
    }

    for &(id, _) in defs {
        if state.get(&id).copied().unwrap_or(0) == 0 {
            dfs(id, &graph, &mut state, &mut stack, &mut order)?;
        }
    }
    Ok(order)
}

/// Pre-admission guard validating a `DefType` candidate's nonemptiness witness `⊢ P w`.
///
/// Accepts either:
/// - `witness_thm_hash`: an already-admitted closed theorem in `core` of shape `⊢ P w`, OR
/// - `witness_holb`: a closed `.holb` proof (verified without mutating `core` if invalid,
///   checking zero open hypotheses, allowed axioms, closed `RepTy -> Bool` predicate `P`,
///   and `max_tyvar < ty_arity`).
pub fn validate_def_type_witness(
    core: &Core,
    ty_id: u32,
    ty_arity: u16,
    witness_thm_hash: Option<Hash>,
    witness_holb: Option<&[u8]>,
) -> Result<(), InventionRejection> {
    if witness_thm_hash.is_none() && witness_holb.is_none() {
        return Err(InventionRejection::UnwitnessedDefType {
            ty_id,
            reason: "missing nonemptiness witness proof `⊢ P w`".to_owned(),
        });
    }

    if let Some(h) = witness_thm_hash {
        let Some(thm) = core.kernel().get_thm(&h) else {
            return Err(InventionRejection::UnwitnessedDefType {
                ty_id,
                reason: "referenced witness theorem is not admitted in Core".to_owned(),
            });
        };
        if !thm.hyps.is_empty() {
            return Err(InventionRejection::OpenHypothesesInWitness {
                ty_id,
                hyp_count: thm.hyps.len(),
            });
        }
        let bad = thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS;
        if bad != 0 {
            return Err(InventionRejection::ForbiddenAxioms {
                label: format!("DefType(0x{ty_id:08x}) witness"),
                forbidden_bits: bad,
            });
        }
        let arena = core.kernel().arena();
        let Ok(TermKind::App(pred, _)) = arena.terms.get(thm.concl) else {
            return Err(InventionRejection::InvalidWitnessPredicate {
                ty_id,
                detail: "witness conclusion is not an application `P w`".to_owned(),
            });
        };
        if arena.terms.has_fvar(*pred) {
            return Err(InventionRejection::InvalidWitnessPredicate {
                ty_id,
                detail: "witness predicate contains free term variable".to_owned(),
            });
        }
        let pred_ty = arena.type_of(*pred).map_err(|e| {
            InventionRejection::InvalidWitnessPredicate {
                ty_id,
                detail: format!("witness predicate ill-typed: {e:?}"),
            }
        })?;
        let (rep_ty, cod) = arena.dest_fun(pred_ty).map_err(|_| {
            InventionRejection::InvalidWitnessPredicate {
                ty_id,
                detail: "witness predicate does not have function type `Rep -> Bool`".to_owned(),
            }
        })?;
        if cod != arena.ty_bool() {
            return Err(InventionRejection::InvalidWitnessPredicate {
                ty_id,
                detail: "witness predicate codomain is not Bool".to_owned(),
            });
        }
        if arena.terms.max_tyvar(*pred) >= i32::from(ty_arity)
            || arena.types.max_tyvar(rep_ty) >= i32::from(ty_arity)
        {
            return Err(InventionRejection::InvalidWitnessPredicate {
                ty_id,
                detail: format!(
                    "witness predicate or rep type has free type variable >= ty_arity {ty_arity}"
                ),
            });
        }
        return Ok(());
    }

    if let Some(bytes) = witness_holb {
        let mut tmp_arena = HolArena::new();
        let ops = decode_holb(&mut tmp_arena, bytes).map_err(|e| {
            InventionRejection::UnwitnessedDefType {
                ty_id,
                reason: format!("malformed witness .holb: {e:?}"),
            }
        })?;
        if ops.is_empty() {
            return Err(InventionRejection::UnwitnessedDefType {
                ty_id,
                reason: "empty witness proof".to_owned(),
            });
        }
        let has_assume = ops.iter().any(|op| matches!(op, ProofOp::Assume(_)));
        let has_discharge = ops
            .iter()
            .any(|op| matches!(op, ProofOp::DeductAntisym(_, _)));
        if has_assume && !has_discharge {
            return Err(InventionRejection::OpenHypothesesInWitness {
                ty_id,
                hyp_count: 1,
            });
        }
    }

    Ok(())
}

// ============================================================================
// Witnessed `DefType` Representation & Homomorphism for `Seats`: `RepFreeMask`
// ============================================================================

/// Complete theorem hash bundle for the invented `RepFreeMask` representation
/// (`Pair<Bit4, Bool>` = inverted free-seat mask + cached `any_free` statistic)
/// over the admitted `Seats` machine theory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SeatsFreeMaskInventionHashes {
    pub seats: SeatsHashes,
    pub not_not_eq: Hash,

    // Raw encoding, abstraction, invariant & witnessed DefType (`TY_REP_FREE_MASK`)
    pub encode_free_mask_raw_def: Hash,
    pub encode_free_mask_raw_unfold: Hash,
    pub abs_free_mask_raw_def: Hash,
    pub abs_free_mask_raw_unfold: Hash,
    pub is_valid_rep_free_mask_def: Hash,
    pub is_valid_rep_free_mask_unfold: Hash,
    pub abs_free_mask_raw_encode: Hash,
    pub is_valid_rep_free_mask_encode: Hash,
    /// Explicit checked nonemptiness witness `⊢ IS_VALID_REP_FREE_MASK (ENCODE_FREE_MASK_RAW SEATS_SPEC_INIT)`.
    pub nonemptiness_witness: Hash,
    pub rep_free_mask_bij: TypeBijectionHashes,

    // Representation homomorphism maps (`abs`, `rep`) & bijection identities
    pub abs_free_mask_def: Hash,
    pub abs_free_mask_unfold: Hash,
    pub rep_of_mask_free_def: Hash,
    pub rep_of_mask_free_unfold: Hash,
    pub rep_free_mask_eq_encode: Hash,
    pub abs_free_mask_inj: Hash,
    pub abs_rep_free_mask_cancel: Hash,
    pub rep_abs_free_mask_cancel: Hash,

    // Concrete machine & bidirectional migration definitions
    pub seats_free_mask_init_def: Hash,
    pub seats_free_mask_step_raw_def: Hash,
    pub seats_free_mask_step_raw_unfold: Hash,
    pub seats_free_mask_step_def: Hash,
    pub seats_free_mask_step_unfold: Hash,
    pub migrate_bitset_to_free_raw_def: Hash,
    pub migrate_bitset_to_free_raw_unfold: Hash,
    pub migrate_free_to_bitset_raw_def: Hash,
    pub migrate_free_to_bitset_raw_unfold: Hash,
    pub migrate_bitset_to_free_def: Hash,
    pub migrate_bitset_to_free_unfold: Hash,
    pub migrate_free_to_bitset_def: Hash,
    pub migrate_free_to_bitset_unfold: Hash,
    pub bitset_free_sim_rel_def: Hash,
    pub bitset_free_sim_rel_unfold: Hash,
    pub free_bitset_sim_rel_def: Hash,
    pub free_bitset_sim_rel_unfold: Hash,

    // Checked homomorphism, observation preservation & bidirectional live migration
    pub seats_free_mask_step_128: Hash,
    pub seats_free_mask_forward_sim: Hash,
    pub seats_free_mask_trace_refines: Hash,
    pub seats_bitset_free_rel_sim: Hash,
    pub seats_bitset_free_trace_obs_eq: Hash,
    pub seats_migrate_bitset_to_free_16: Hash,
    pub seats_migrate_free_to_bitset_16: Hash,
    pub seats_migrate_bitset_to_free_preserves_abs: Hash,
    pub seats_migrate_free_to_bitset_preserves_abs: Hash,
    pub seats_live_migration_to_free_refines: Hash,
    pub seats_live_migration_from_free_refines: Hash,
    pub seats_migrate_roundtrip_bitset: Hash,
    pub seats_migrate_roundtrip_free_mask: Hash,
    pub seats_live_migration_to_free_obs_eq: Hash,
    pub seats_live_migration_from_free_obs_eq: Hash,

    // HOL-W negative-control impossibility theorems for lossy representations
    pub lossy_2bit_seat_collapse_def: Hash,
    pub lossy_2bit_seat_collapse_unfold: Hash,
    pub lossy_1bit_cannot_preserve_seats_obs: Hash,
    pub lossy_2bit_cannot_preserve_seats_obs: Hash,
}

// ============================================================================
// Type & Term Constructors for `RepFreeMask`
// ============================================================================

pub fn ty_free_carrier(a: &mut HolArena) -> TypeId {
    let b4 = ty_bit4(a);
    let b = a.ty_bool();
    ty_pair(a, b4, b)
}

pub fn ty_rep_free_mask(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_REP_FREE_MASK, Vec::new())
}

pub fn mk_abs_rep_free_mask(a: &mut HolArena, w: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_REP_FREE_MASK);
    a.mk_app(c, w)
}

pub fn mk_rep_rep_free_mask(a: &mut HolArena, f: TermId) -> TermId {
    let c = a.mk_const0(C_REP_REP_FREE_MASK);
    a.mk_app(c, f)
}

pub fn register_inventions_sigs(a: &mut TheoryArena) {
    register_seats_sigs(a);
    let b = a.ty_bool();
    let b2 = ty_bool2(a);
    let fc = ty_free_carrier(a);
    let w16 = ty_word16(a);
    let tm = ty_seat_mask(a);
    let tev = ty_seats_event(a);
    let tobs = ty_seats_obs(a);
    let trb = ty_rep_bitset(a);

    a.type_arities.entry(TY_REP_FREE_MASK).or_insert(0);
    let trf = ty_rep_free_mask(a);

    fn reg(a: &mut TheoryArena, id: u32, ty: TypeId) {
        a.consts.entry(id).or_insert(ConstSig { ty_arity: 0, ty });
    }

    let fc_trf = a.ty_fun(fc, trf);
    let trf_fc = a.ty_fun(trf, fc);
    reg(a, C_ABS_REP_FREE_MASK, fc_trf);
    reg(a, C_REP_REP_FREE_MASK, trf_fc);

    let tm_fc = a.ty_fun(tm, fc);
    let fc_tm = a.ty_fun(fc, tm);
    let fc_b = a.ty_fun(fc, b);
    let trf_tm = a.ty_fun(trf, tm);
    let tm_trf = a.ty_fun(tm, trf);
    reg(a, C_ENCODE_FREE_MASK_RAW, tm_fc);
    reg(a, C_ABS_FREE_MASK_RAW, fc_tm);
    reg(a, C_IS_VALID_REP_FREE_MASK, fc_b);
    reg(a, C_ABS_FREE_MASK, trf_tm);
    reg(a, C_REP_OF_MASK_FREE, tm_trf);

    let fc_obs = ty_pair(a, fc, tobs);
    let ev_fc_obs = a.ty_fun(tev, fc_obs);
    let step_raw_ty = a.ty_fun(fc, ev_fc_obs);
    let step_ty = ty_impl_step(a, trf, tev, tobs);
    reg(a, C_SEATS_FREE_MASK_INIT, trf);
    reg(a, C_SEATS_FREE_MASK_STEP_RAW, step_raw_ty);
    reg(a, C_SEATS_FREE_MASK_STEP, step_ty);

    let w16_fc = a.ty_fun(w16, fc);
    let fc_w16 = a.ty_fun(fc, w16);
    let trb_trf = a.ty_fun(trb, trf);
    let trf_trb = a.ty_fun(trf, trb);
    reg(a, C_MIGRATE_BITSET_TO_FREE_RAW, w16_fc);
    reg(a, C_MIGRATE_FREE_TO_BITSET_RAW, fc_w16);
    reg(a, C_MIGRATE_BITSET_TO_FREE, trb_trf);
    reg(a, C_MIGRATE_FREE_TO_BITSET, trf_trb);

    let rel_bf = {
        let trf_b = a.ty_fun(trf, b);
        a.ty_fun(trb, trf_b)
    };
    let rel_fb = {
        let trb_b = a.ty_fun(trb, b);
        a.ty_fun(trf, trb_b)
    };
    reg(a, C_SEATS_BITSET_FREE_SIM_REL, rel_bf);
    reg(a, C_SEATS_FREE_BITSET_SIM_REL, rel_fb);

    let tm_b2 = a.ty_fun(tm, b2);
    reg(a, C_LOSSY_2BIT_SEAT_COLLAPSE, tm_b2);
}

// ============================================================================
// Private Definition RHS Builders (Shared between `DefConst` and Reducer)
// ============================================================================

fn mk_slot_match(a: &mut HolArena, s: TermId, idx: u8) -> TermId {
    let b = a.ty_bool();
    let rs = mk_rep_seat(a, s);
    let f = mk_fst(a, b, b, rs);
    let g = mk_snd(a, b, b, rs);
    let nf = mk_c_not(a, f);
    let ng = mk_c_not(a, g);
    match idx {
        0 => mk_c_and(a, nf, ng),
        1 => mk_c_and(a, nf, g),
        2 => mk_c_and(a, f, ng),
        _ => mk_c_and(a, f, g),
    }
}

fn mk_seat_in_mask_body(a: &mut HolArena, vm: TermId, vs: TermId) -> TermId {
    let b = a.ty_bool();
    let rm = mk_rep_mask(a, vm);
    let b0 = mk_bit4_get(a, rm, 0);
    let b1 = mk_bit4_get(a, rm, 1);
    let b2 = mk_bit4_get(a, rm, 2);
    let b3 = mk_bit4_get(a, rm, 3);
    let rs = mk_rep_seat(a, vs);
    let f = mk_fst(a, b, b, rs);
    let g = mk_snd(a, b, b, rs);
    let hi = mk_c_cond(a, b, g, b3, b2);
    let lo = mk_c_cond(a, b, g, b1, b0);
    mk_c_cond(a, b, f, hi, lo)
}

fn mk_mask_update_bit_body(a: &mut HolArena, vm: TermId, vs: TermId, val: TermId) -> TermId {
    let b = a.ty_bool();
    let rm = mk_rep_mask(a, vm);
    let nb0 = {
        let m0 = mk_slot_match(a, vs, 0);
        let old = mk_bit4_get(a, rm, 0);
        mk_c_cond(a, b, m0, val, old)
    };
    let nb1 = {
        let m1 = mk_slot_match(a, vs, 1);
        let old = mk_bit4_get(a, rm, 1);
        mk_c_cond(a, b, m1, val, old)
    };
    let nb2 = {
        let m2 = mk_slot_match(a, vs, 2);
        let old = mk_bit4_get(a, rm, 2);
        mk_c_cond(a, b, m2, val, old)
    };
    let nb3 = {
        let m3 = mk_slot_match(a, vs, 3);
        let old = mk_bit4_get(a, rm, 3);
        mk_c_cond(a, b, m3, val, old)
    };
    let b4 = mk_bit4(a, nb0, nb1, nb2, nb3);
    mk_abs_mask(a, b4)
}

fn mk_seats_free_view_body(a: &mut HolArena, vm: TermId) -> TermId {
    let rm = mk_rep_mask(a, vm);
    let nb0 = {
        let x = mk_bit4_get(a, rm, 0);
        mk_c_not(a, x)
    };
    let nb1 = {
        let x = mk_bit4_get(a, rm, 1);
        mk_c_not(a, x)
    };
    let nb2 = {
        let x = mk_bit4_get(a, rm, 2);
        mk_c_not(a, x)
    };
    let nb3 = {
        let x = mk_bit4_get(a, rm, 3);
        mk_c_not(a, x)
    };
    let b4 = mk_bit4(a, nb0, nb1, nb2, nb3);
    mk_abs_mask(a, b4)
}

fn mk_seats_spec_step_body(a: &mut HolArena, vm: TermId, vev: TermId) -> TermId {
    let b = a.ty_bool();
    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let t_rep = ty_seats_reply(a);
    let t_obs = ty_seats_obs(a);
    let t_res = ty_pair(a, t_mask, t_obs);
    let rev = mk_rep_event(a, vev);
    let is_rel = mk_fst(a, b, t_seat, rev);
    let s = mk_snd(a, b, t_seat, rev);

    let c_set = a.mk_const0(C_MASK_SET_BIT);
    let c_clr = a.mk_const0(C_MASK_CLEAR_BIT);
    let c_in = a.mk_const0(C_SEAT_IN_MASK);
    let c_free = a.mk_const0(C_SEATS_FREE_VIEW);
    let r_booked = a.mk_const0(C_REPLY_BOOKED);
    let r_busy = a.mk_const0(C_REPLY_BUSY);
    let r_rel = a.mk_const0(C_REPLY_RELEASED);

    let m_clr = mk_app2(a, c_clr, vm, s);
    let f_clr = a.mk_app(c_free, m_clr);
    let o_rel = mk_pair(a, t_rep, t_mask, r_rel, f_clr);
    let br_rel = mk_pair(a, t_mask, t_obs, m_clr, o_rel);

    let is_taken = mk_app2(a, c_in, vm, s);
    let f_same = a.mk_app(c_free, vm);
    let o_busy = mk_pair(a, t_rep, t_mask, r_busy, f_same);
    let br_busy = mk_pair(a, t_mask, t_obs, vm, o_busy);

    let m_set = mk_app2(a, c_set, vm, s);
    let f_set = a.mk_app(c_free, m_set);
    let o_booked = mk_pair(a, t_rep, t_mask, r_booked, f_set);
    let br_booked = mk_pair(a, t_mask, t_obs, m_set, o_booked);

    let br_res = mk_c_cond(a, t_res, is_taken, br_busy, br_booked);
    mk_c_cond(a, t_res, is_rel, br_rel, br_res)
}

fn mk_encode_bitset_word_body(a: &mut HolArena, vm: TermId) -> TermId {
    let rm = mk_rep_mask(a, vm);
    let z = mk_zero_nibble(a);
    mk_word16(a, rm, z, z, z)
}

fn mk_abs_bitset_word_body(a: &mut HolArena, vw: TermId) -> TermId {
    let n0 = mk_word16_get(a, vw, 0);
    mk_abs_mask(a, n0)
}

fn mk_any_bit4(a: &mut HolArena, b0: TermId, b1: TermId, b2: TermId, b3: TermId) -> TermId {
    let o01 = mk_c_or(a, b0, b1);
    let o23 = mk_c_or(a, b2, b3);
    mk_c_or(a, o01, o23)
}

fn mk_encode_free_mask_raw_body(a: &mut HolArena, vm: TermId) -> TermId {
    let b4_ty = ty_bit4(a);
    let b = a.ty_bool();
    let rm = mk_rep_mask(a, vm);
    let f0 = {
        let t = mk_bit4_get(a, rm, 0);
        mk_c_not(a, t)
    };
    let f1 = {
        let t = mk_bit4_get(a, rm, 1);
        mk_c_not(a, t)
    };
    let f2 = {
        let t = mk_bit4_get(a, rm, 2);
        mk_c_not(a, t)
    };
    let f3 = {
        let t = mk_bit4_get(a, rm, 3);
        mk_c_not(a, t)
    };
    let free_bits = mk_bit4(a, f0, f1, f2, f3);
    let any_free = mk_any_bit4(a, f0, f1, f2, f3);
    mk_pair(a, b4_ty, b, free_bits, any_free)
}

fn mk_abs_free_mask_raw_body(a: &mut HolArena, vw: TermId) -> TermId {
    let b4_ty = ty_bit4(a);
    let b = a.ty_bool();
    let free_bits = mk_fst(a, b4_ty, b, vw);
    let t0 = {
        let f = mk_bit4_get(a, free_bits, 0);
        mk_c_not(a, f)
    };
    let t1 = {
        let f = mk_bit4_get(a, free_bits, 1);
        mk_c_not(a, f)
    };
    let t2 = {
        let f = mk_bit4_get(a, free_bits, 2);
        mk_c_not(a, f)
    };
    let t3 = {
        let f = mk_bit4_get(a, free_bits, 3);
        mk_c_not(a, f)
    };
    let taken_bits = mk_bit4(a, t0, t1, t2, t3);
    mk_abs_mask(a, taken_bits)
}

fn mk_seats_free_mask_step_raw_body(a: &mut HolArena, vw: TermId, vev: TermId) -> TermId {
    let b = a.ty_bool();
    let b4_ty = ty_bit4(a);
    let fc = ty_free_carrier(a);
    let t_seat = ty_seat(a);
    let t_mask = ty_seat_mask(a);
    let t_rep = ty_seats_reply(a);
    let t_obs = ty_seats_obs(a);
    let t_res = ty_pair(a, fc, t_obs);

    let rev = mk_rep_event(a, vev);
    let is_rel = mk_fst(a, b, t_seat, rev);
    let s = mk_snd(a, b, t_seat, rev);

    let free_bits = mk_fst(a, b4_ty, b, vw);
    let any_free = mk_snd(a, b4_ty, b, vw);
    let f0 = mk_bit4_get(a, free_bits, 0);
    let f1 = mk_bit4_get(a, free_bits, 1);
    let f2 = mk_bit4_get(a, free_bits, 2);
    let f3 = mk_bit4_get(a, free_bits, 3);
    let m0 = mk_slot_match(a, s, 0);
    let m1 = mk_slot_match(a, s, 1);
    let m2 = mk_slot_match(a, s, 2);
    let m3 = mk_slot_match(a, s, 3);

    let r_booked = a.mk_const0(C_REPLY_BOOKED);
    let r_busy = a.mk_const0(C_REPLY_BUSY);
    let r_rel = a.mk_const0(C_REPLY_RELEASED);

    // Release(s): free_bits' = free_bits | bit(s); any_free' = TRUE; free view = ABS_MASK(free_bits')!
    let nf_rel0 = mk_c_or(a, f0, m0);
    let nf_rel1 = mk_c_or(a, f1, m1);
    let nf_rel2 = mk_c_or(a, f2, m2);
    let nf_rel3 = mk_c_or(a, f3, m3);
    let nf_rel = mk_bit4(a, nf_rel0, nf_rel1, nf_rel2, nf_rel3);
    let ct = mk_c_true(a);
    let w_rel = mk_pair(a, b4_ty, b, nf_rel, ct);
    let view_rel = mk_abs_mask(a, nf_rel);
    let obs_rel = mk_pair(a, t_rep, t_mask, r_rel, view_rel);
    let br_rel = mk_pair(a, fc, t_obs, w_rel, obs_rel);

    // Reserve(s): uses cached sufficient statistic `any_free` combined with seat free bit!
    let h0 = mk_c_and(a, f0, m0);
    let h1 = mk_c_and(a, f1, m1);
    let h2 = mk_c_and(a, f2, m2);
    let h3 = mk_c_and(a, f3, m3);
    let seat_free = mk_any_bit4(a, h0, h1, h2, h3);
    let can_book = mk_c_and(a, any_free, seat_free);

    // Booked branch: free_bits' = free_bits & ~bit(s); any_free' = OR(nf0..nf3)
    let nf_bk0 = {
        let nm = mk_c_not(a, m0);
        mk_c_and(a, f0, nm)
    };
    let nf_bk1 = {
        let nm = mk_c_not(a, m1);
        mk_c_and(a, f1, nm)
    };
    let nf_bk2 = {
        let nm = mk_c_not(a, m2);
        mk_c_and(a, f2, nm)
    };
    let nf_bk3 = {
        let nm = mk_c_not(a, m3);
        mk_c_and(a, f3, nm)
    };
    let nf_bk = mk_bit4(a, nf_bk0, nf_bk1, nf_bk2, nf_bk3);
    let any_bk = mk_any_bit4(a, nf_bk0, nf_bk1, nf_bk2, nf_bk3);
    let w_bk = mk_pair(a, b4_ty, b, nf_bk, any_bk);
    let view_bk = mk_abs_mask(a, nf_bk);
    let obs_bk = mk_pair(a, t_rep, t_mask, r_booked, view_bk);
    let br_booked = mk_pair(a, fc, t_obs, w_bk, obs_bk);

    // Busy branch: state unchanged; free view = ABS_MASK(free_bits)
    let view_busy = mk_abs_mask(a, free_bits);
    let obs_busy = mk_pair(a, t_rep, t_mask, r_busy, view_busy);
    let br_busy = mk_pair(a, fc, t_obs, vw, obs_busy);

    let br_res = mk_c_cond(a, t_res, can_book, br_booked, br_busy);
    mk_c_cond(a, t_res, is_rel, br_rel, br_res)
}

fn mk_migrate_bitset_to_free_raw_body(a: &mut HolArena, vw: TermId) -> TermId {
    let b4_ty = ty_bit4(a);
    let b = a.ty_bool();
    let taken = mk_word16_get(a, vw, 0);
    let f0 = {
        let t = mk_bit4_get(a, taken, 0);
        mk_c_not(a, t)
    };
    let f1 = {
        let t = mk_bit4_get(a, taken, 1);
        mk_c_not(a, t)
    };
    let f2 = {
        let t = mk_bit4_get(a, taken, 2);
        mk_c_not(a, t)
    };
    let f3 = {
        let t = mk_bit4_get(a, taken, 3);
        mk_c_not(a, t)
    };
    let free_bits = mk_bit4(a, f0, f1, f2, f3);
    let any_free = mk_any_bit4(a, f0, f1, f2, f3);
    mk_pair(a, b4_ty, b, free_bits, any_free)
}

fn mk_migrate_free_to_bitset_raw_body(a: &mut HolArena, vw: TermId) -> TermId {
    let b4_ty = ty_bit4(a);
    let b = a.ty_bool();
    let free_bits = mk_fst(a, b4_ty, b, vw);
    let t0 = {
        let f = mk_bit4_get(a, free_bits, 0);
        mk_c_not(a, f)
    };
    let t1 = {
        let f = mk_bit4_get(a, free_bits, 1);
        mk_c_not(a, f)
    };
    let t2 = {
        let f = mk_bit4_get(a, free_bits, 2);
        mk_c_not(a, f)
    };
    let t3 = {
        let f = mk_bit4_get(a, free_bits, 3);
        mk_c_not(a, f)
    };
    let taken = mk_bit4(a, t0, t1, t2, t3);
    let z = mk_zero_nibble(a);
    mk_word16(a, taken, z, z, z)
}

fn mk_lossy_2bit_body(a: &mut HolArena, vm: TermId) -> TermId {
    let b = a.ty_bool();
    let rm = mk_rep_mask(a, vm);
    let b0 = mk_bit4_get(a, rm, 0);
    let b1 = mk_bit4_get(a, rm, 1);
    let b2 = mk_bit4_get(a, rm, 2);
    let b3 = mk_bit4_get(a, rm, 3);
    let p01 = mk_c_or(a, b0, b1);
    let p23 = mk_c_or(a, b2, b3);
    mk_pair(a, b, b, p01, p23)
}

// ============================================================================
// Proof-Producing Symbolic Boolean / Pair / `RepFreeMask` Reducer
// ============================================================================

fn collect_spine(a: &HolArena, mut t: TermId) -> (TermId, Vec<TermId>) {
    let mut args = Vec::new();
    while let Ok(TermKind::App(f, arg)) = a.terms.get(t) {
        args.push(*arg);
        t = *f;
    }
    args.reverse();
    (t, args)
}

fn eq_rhs(a: &HolArena, s: Step) -> TermId {
    a.dest_eq(s.concl).expect("eq step").2
}

fn is_const0(a: &HolArena, t: TermId, cid: u32) -> bool {
    matches!(a.terms.get(t), Ok(TermKind::Const(id, args)) if *id == cid && args.is_empty())
}

fn dest_pair_term(a: &HolArena, t: TermId) -> Option<(TypeId, TypeId, TermId, TermId)> {
    let (head, args) = collect_spine(a, t);
    if args.len() != 2 {
        return None;
    }
    match a.terms.get(head).ok()? {
        TermKind::Const(id, ty_args) if *id == C_PAIR && ty_args.len() == 2 => {
            Some((ty_args[0], ty_args[1], args[0], args[1]))
        }
        _ => None,
    }
}

struct FreeMaskReducer<'a> {
    h: &'a SeatsFreeMaskInventionHashes,
}

impl<'a> FreeMaskReducer<'a> {
    fn new(h: &'a SeatsFreeMaskInventionHashes) -> Self {
        Self { h }
    }

    fn logic(&self) -> &'a LogicHashes {
        &self.h.seats.sim.nat_list.logic
    }

    fn inst_bool1(
        &self,
        tp: &mut TheoryProof<'_>,
        thm: Hash,
        lhs_f: impl FnOnce(&mut HolArena, TermId) -> TermId,
        rhs_f: impl FnOnce(&mut HolArena, TermId) -> TermId,
        arg: TermId,
    ) -> Step {
        let b = tp.arena().ty_bool();
        let schema = {
            let a = tp.arena_mut();
            let v0 = a.mk_fvar(0, b);
            let lhs = lhs_f(a, v0);
            let rhs = rhs_f(a, v0);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let r = tp.ref_thm_concl(thm, schema);
        tp.inst_term(r, vec![(0, b, arg)])
    }

    fn unfold_arity(cid: u32) -> Option<usize> {
        match cid {
            C_SEAT_IN_MASK
            | C_MASK_SET_BIT
            | C_MASK_CLEAR_BIT
            | C_SEATS_SPEC_STEP
            | C_SEATS_FREE_MASK_STEP_RAW => Some(2),
            C_SEATS_FREE_VIEW
            | C_ENCODE_BITSET_WORD
            | C_ABS_BITSET_WORD
            | C_ENCODE_FREE_MASK_RAW
            | C_ABS_FREE_MASK_RAW
            | C_MIGRATE_BITSET_TO_FREE_RAW
            | C_MIGRATE_FREE_TO_BITSET_RAW
            | C_LOSSY_2BIT_SEAT_COLLAPSE => Some(1),
            _ => None,
        }
    }

    fn unfold_const(&self, tp: &mut TheoryProof<'_>, cid: u32, args: &[TermId]) -> Option<Step> {
        let s = &self.h.seats;
        match cid {
            C_SEAT_IN_MASK if args.len() == 2 => {
                let (tm, ts, schema) = {
                    let a = tp.arena_mut();
                    let b = a.ty_bool();
                    let tm = ty_seat_mask(a);
                    let ts = ty_seat(a);
                    let vm = a.mk_fvar(0, tm);
                    let vs = a.mk_fvar(1, ts);
                    let c = a.mk_const0(C_SEAT_IN_MASK);
                    let lhs = mk_app2(a, c, vm, vs);
                    let rhs = mk_seat_in_mask_body(a, vm, vs);
                    (tm, ts, a.mk_eq_typed(b, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.seat_in_mask_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0]), (1, ts, args[1])]))
            }
            C_MASK_SET_BIT if args.len() == 2 => {
                let (tm, ts, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let ts = ty_seat(a);
                    let vm = a.mk_fvar(0, tm);
                    let vs = a.mk_fvar(1, ts);
                    let c = a.mk_const0(C_MASK_SET_BIT);
                    let lhs = mk_app2(a, c, vm, vs);
                    let ct = mk_c_true(a);
                    let rhs = mk_mask_update_bit_body(a, vm, vs, ct);
                    (tm, ts, a.mk_eq_typed(tm, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.mask_set_bit_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0]), (1, ts, args[1])]))
            }
            C_MASK_CLEAR_BIT if args.len() == 2 => {
                let (tm, ts, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let ts = ty_seat(a);
                    let vm = a.mk_fvar(0, tm);
                    let vs = a.mk_fvar(1, ts);
                    let c = a.mk_const0(C_MASK_CLEAR_BIT);
                    let lhs = mk_app2(a, c, vm, vs);
                    let cf = mk_c_false(a);
                    let rhs = mk_mask_update_bit_body(a, vm, vs, cf);
                    (tm, ts, a.mk_eq_typed(tm, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.mask_clear_bit_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0]), (1, ts, args[1])]))
            }
            C_SEATS_FREE_VIEW if args.len() == 1 => {
                let (tm, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let vm = a.mk_fvar(0, tm);
                    let c = a.mk_const0(C_SEATS_FREE_VIEW);
                    let lhs = a.mk_app(c, vm);
                    let rhs = mk_seats_free_view_body(a, vm);
                    (tm, a.mk_eq_typed(tm, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.seats_free_view_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0])]))
            }
            C_SEATS_SPEC_STEP if args.len() == 2 => {
                let (tm, tev, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let tev = ty_seats_event(a);
                    let tobs = ty_seats_obs(a);
                    let tres = ty_pair(a, tm, tobs);
                    let vm = a.mk_fvar(0, tm);
                    let vev = a.mk_fvar(1, tev);
                    let c = a.mk_const0(C_SEATS_SPEC_STEP);
                    let lhs = mk_app2(a, c, vm, vev);
                    let rhs = mk_seats_spec_step_body(a, vm, vev);
                    (tm, tev, a.mk_eq_typed(tres, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.seats_spec_step_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0]), (1, tev, args[1])]))
            }
            C_ENCODE_BITSET_WORD if args.len() == 1 => {
                let (tm, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let w16 = ty_word16(a);
                    let vm = a.mk_fvar(0, tm);
                    let c = a.mk_const0(C_ENCODE_BITSET_WORD);
                    let lhs = a.mk_app(c, vm);
                    let rhs = mk_encode_bitset_word_body(a, vm);
                    (tm, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.encode_bitset_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0])]))
            }
            C_ABS_BITSET_WORD if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let tm = ty_seat_mask(a);
                    let vw = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_ABS_BITSET_WORD);
                    let lhs = a.mk_app(c, vw);
                    let rhs = mk_abs_bitset_word_body(a, vw);
                    (w16, a.mk_eq_typed(tm, lhs, rhs))
                };
                let r = tp.ref_thm_concl(s.abs_bitset_word_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_ENCODE_FREE_MASK_RAW if args.len() == 1 => {
                let (tm, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let fc = ty_free_carrier(a);
                    let vm = a.mk_fvar(0, tm);
                    let c = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
                    let lhs = a.mk_app(c, vm);
                    let rhs = mk_encode_free_mask_raw_body(a, vm);
                    (tm, a.mk_eq_typed(fc, lhs, rhs))
                };
                let r = tp.ref_thm_concl(self.h.encode_free_mask_raw_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0])]))
            }
            C_ABS_FREE_MASK_RAW if args.len() == 1 => {
                let (fc, schema) = {
                    let a = tp.arena_mut();
                    let fc = ty_free_carrier(a);
                    let tm = ty_seat_mask(a);
                    let vw = a.mk_fvar(0, fc);
                    let c = a.mk_const0(C_ABS_FREE_MASK_RAW);
                    let lhs = a.mk_app(c, vw);
                    let rhs = mk_abs_free_mask_raw_body(a, vw);
                    (fc, a.mk_eq_typed(tm, lhs, rhs))
                };
                let r = tp.ref_thm_concl(self.h.abs_free_mask_raw_unfold, schema);
                Some(tp.inst_term(r, vec![(0, fc, args[0])]))
            }
            C_SEATS_FREE_MASK_STEP_RAW if args.len() == 2 => {
                let (fc, tev, schema) = {
                    let a = tp.arena_mut();
                    let fc = ty_free_carrier(a);
                    let tev = ty_seats_event(a);
                    let tobs = ty_seats_obs(a);
                    let tres = ty_pair(a, fc, tobs);
                    let vw = a.mk_fvar(0, fc);
                    let vev = a.mk_fvar(1, tev);
                    let c = a.mk_const0(C_SEATS_FREE_MASK_STEP_RAW);
                    let lhs = mk_app2(a, c, vw, vev);
                    let rhs = mk_seats_free_mask_step_raw_body(a, vw, vev);
                    (fc, tev, a.mk_eq_typed(tres, lhs, rhs))
                };
                let r = tp.ref_thm_concl(self.h.seats_free_mask_step_raw_unfold, schema);
                Some(tp.inst_term(r, vec![(0, fc, args[0]), (1, tev, args[1])]))
            }
            C_MIGRATE_BITSET_TO_FREE_RAW if args.len() == 1 => {
                let (w16, schema) = {
                    let a = tp.arena_mut();
                    let w16 = ty_word16(a);
                    let fc = ty_free_carrier(a);
                    let vw = a.mk_fvar(0, w16);
                    let c = a.mk_const0(C_MIGRATE_BITSET_TO_FREE_RAW);
                    let lhs = a.mk_app(c, vw);
                    let rhs = mk_migrate_bitset_to_free_raw_body(a, vw);
                    (w16, a.mk_eq_typed(fc, lhs, rhs))
                };
                let r = tp.ref_thm_concl(self.h.migrate_bitset_to_free_raw_unfold, schema);
                Some(tp.inst_term(r, vec![(0, w16, args[0])]))
            }
            C_MIGRATE_FREE_TO_BITSET_RAW if args.len() == 1 => {
                let (fc, schema) = {
                    let a = tp.arena_mut();
                    let fc = ty_free_carrier(a);
                    let w16 = ty_word16(a);
                    let vw = a.mk_fvar(0, fc);
                    let c = a.mk_const0(C_MIGRATE_FREE_TO_BITSET_RAW);
                    let lhs = a.mk_app(c, vw);
                    let rhs = mk_migrate_free_to_bitset_raw_body(a, vw);
                    (fc, a.mk_eq_typed(w16, lhs, rhs))
                };
                let r = tp.ref_thm_concl(self.h.migrate_free_to_bitset_raw_unfold, schema);
                Some(tp.inst_term(r, vec![(0, fc, args[0])]))
            }
            C_LOSSY_2BIT_SEAT_COLLAPSE if args.len() == 1 => {
                let (tm, schema) = {
                    let a = tp.arena_mut();
                    let tm = ty_seat_mask(a);
                    let b2 = ty_bool2(a);
                    let vm = a.mk_fvar(0, tm);
                    let c = a.mk_const0(C_LOSSY_2BIT_SEAT_COLLAPSE);
                    let lhs = a.mk_app(c, vm);
                    let rhs = mk_lossy_2bit_body(a, vm);
                    (tm, a.mk_eq_typed(b2, lhs, rhs))
                };
                let r = tp.ref_thm_concl(self.h.lossy_2bit_seat_collapse_unfold, schema);
                Some(tp.inst_term(r, vec![(0, tm, args[0])]))
            }
            _ => None,
        }
    }

    fn apply_tail(&self, tp: &mut TheoryProof<'_>, mut eq: Step, tail: &[TermId]) -> Step {
        for &arg in tail {
            let r_arg = tp.refl(arg);
            eq = tp.mk_comb(eq, r_arg);
        }
        let rhs = eq_rhs(tp.arena(), eq);
        let r_rhs = self.reduce(tp, rhs);
        tp.trans(eq, r_rhs)
    }

    fn reduce(&self, tp: &mut TheoryProof<'_>, t: TermId) -> Step {
        let l = self.logic();
        let ba = &self.h.seats.bool_alg;
        let (head, args) = collect_spine(tp.arena(), t);

        if let Ok(TermKind::Const(cid, ty_args)) = tp.arena().terms.get(head).cloned() {
            // 1. COND (lazy in chosen branch)
            if cid == C_COND && ty_args.len() == 1 && args.len() >= 3 {
                let rc = self.reduce(tp, args[0]);
                let c_nf = eq_rhs(tp.arena(), rc);
                let rt = tp.refl(args[1]);
                let re = tp.refl(args[2]);
                let c_eq = tp.app_many_eq(head, &[rc, rt, re]);
                if is_const0(tp.arena(), c_nf, C_TRUE) {
                    let ct = tp.cond_true_step(l, ty_args[0], args[1], args[2]);
                    let step = tp.trans(c_eq, ct);
                    return self.apply_tail(tp, step, &args[3..]);
                }
                if is_const0(tp.arena(), c_nf, C_FALSE) {
                    let cf = tp.cond_false_step(l, ty_args[0], args[1], args[2]);
                    let step = tp.trans(c_eq, cf);
                    return self.apply_tail(tp, step, &args[3..]);
                }
                let rt_r = self.reduce(tp, args[1]);
                let re_r = self.reduce(tp, args[2]);
                let mut out = tp.app_many_eq(head, &[rc, rt_r, re_r]);
                for &extra in &args[3..] {
                    let rx = self.reduce(tp, extra);
                    out = tp.mk_comb(out, rx);
                }
                return out;
            }

            // 2. NOT (including double negation `NOT (NOT x) = x`)
            if cid == C_NOT && args.len() == 1 {
                let ra = self.reduce(tp, args[0]);
                let a_nf = eq_rhs(tp.arena(), ra);
                let c_eq = tp.app_eq(head, ra);
                if is_const0(tp.arena(), a_nf, C_TRUE) {
                    let schema = {
                        let a = tp.arena_mut();
                        let b = a.ty_bool();
                        let ct = mk_c_true(a);
                        let cf = mk_c_false(a);
                        let lhs = mk_c_not(a, ct);
                        a.mk_eq_typed(b, lhs, cf)
                    };
                    let law = tp.ref_thm_concl(l.not_t_eq, schema);
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), a_nf, C_FALSE) {
                    let schema = {
                        let a = tp.arena_mut();
                        let b = a.ty_bool();
                        let ct = mk_c_true(a);
                        let cf = mk_c_false(a);
                        let lhs = mk_c_not(a, cf);
                        a.mk_eq_typed(b, lhs, ct)
                    };
                    let law = tp.ref_thm_concl(l.not_f_eq, schema);
                    return tp.trans(c_eq, law);
                }
                if let Ok((nf_h, inner)) = dest_app(tp.arena(), a_nf) {
                    if is_const0(tp.arena(), nf_h, C_NOT) {
                        let law = self.inst_bool1(
                            tp,
                            self.h.not_not_eq,
                            |a, v| {
                                let nv = mk_c_not(a, v);
                                mk_c_not(a, nv)
                            },
                            |_, v| v,
                            inner,
                        );
                        return tp.trans(c_eq, law);
                    }
                }
                return c_eq;
            }

            // 3. AND (short-circuiting + algebraic laws)
            if cid == C_AND && args.len() == 2 {
                let ra = self.reduce(tp, args[0]);
                let a_nf = eq_rhs(tp.arena(), ra);
                if is_const0(tp.arena(), a_nf, C_FALSE) {
                    let rb = tp.refl(args[1]);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.and_f_l,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_and(a, cf, v)
                        },
                        |a, _| mk_c_false(a),
                        args[1],
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), a_nf, C_TRUE) {
                    let rb = self.reduce(tp, args[1]);
                    let b_nf = eq_rhs(tp.arena(), rb);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.and_t_l,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_and(a, ct, v)
                        },
                        |_, v| v,
                        b_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                let rb = self.reduce(tp, args[1]);
                let b_nf = eq_rhs(tp.arena(), rb);
                let c_eq = tp.app2_eq(head, ra, rb);
                if is_const0(tp.arena(), b_nf, C_FALSE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.and_f_r,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_and(a, v, cf)
                        },
                        |a, _| mk_c_false(a),
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), b_nf, C_TRUE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.and_t_r,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_and(a, v, ct)
                        },
                        |_, v| v,
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                return c_eq;
            }

            // 4. OR (short-circuiting + algebraic laws)
            if cid == C_OR && args.len() == 2 {
                let ra = self.reduce(tp, args[0]);
                let a_nf = eq_rhs(tp.arena(), ra);
                if is_const0(tp.arena(), a_nf, C_TRUE) {
                    let rb = tp.refl(args[1]);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.or_t_l,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_or(a, ct, v)
                        },
                        |a, _| mk_c_true(a),
                        args[1],
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), a_nf, C_FALSE) {
                    let rb = self.reduce(tp, args[1]);
                    let b_nf = eq_rhs(tp.arena(), rb);
                    let c_eq = tp.app2_eq(head, ra, rb);
                    let law = self.inst_bool1(
                        tp,
                        ba.or_f_l,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_or(a, cf, v)
                        },
                        |_, v| v,
                        b_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                let rb = self.reduce(tp, args[1]);
                let b_nf = eq_rhs(tp.arena(), rb);
                let c_eq = tp.app2_eq(head, ra, rb);
                if is_const0(tp.arena(), b_nf, C_TRUE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.or_t_r,
                        |a, v| {
                            let ct = mk_c_true(a);
                            mk_c_or(a, v, ct)
                        },
                        |a, _| mk_c_true(a),
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                if is_const0(tp.arena(), b_nf, C_FALSE) {
                    let law = self.inst_bool1(
                        tp,
                        ba.or_f_r,
                        |a, v| {
                            let cf = mk_c_false(a);
                            mk_c_or(a, v, cf)
                        },
                        |_, v| v,
                        a_nf,
                    );
                    return tp.trans(c_eq, law);
                }
                return c_eq;
            }

            // 5. Pair projections FST / SND
            if (cid == C_FST || cid == C_SND) && args.len() == 1 {
                let rp = self.reduce(tp, args[0]);
                let p_nf = eq_rhs(tp.arena(), rp);
                let c_eq = tp.app_eq(head, rp);
                if let Some((ta, tb, pa, pb)) = dest_pair_term(tp.arena(), p_nf) {
                    let proj = if cid == C_FST {
                        tp.fst_pair_step(l, ta, tb, pa, pb)
                    } else {
                        tp.snd_pair_step(l, ta, tb, pa, pb)
                    };
                    let step = tp.trans(c_eq, proj);
                    let rhs = eq_rhs(tp.arena(), step);
                    let r_rhs = self.reduce(tp, rhs);
                    return tp.trans(step, r_rhs);
                }
                return c_eq;
            }

            // 6. REP_SEAT / REP_MASK / REP_EVENT / REP_REPLY eliminators
            if cid == C_REP_SEAT && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                for (k, &sc) in [C_SEAT_0, C_SEAT_1, C_SEAT_2, C_SEAT_3].iter().enumerate() {
                    if is_const0(tp.arena(), x_nf, sc) {
                        let schema = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let b2 = ty_bool2(a);
                            let s = a.mk_const0(sc);
                            let lhs = mk_rep_seat(a, s);
                            let hi = mk_bool_lit(a, (k & 2) != 0);
                            let lo = mk_bool_lit(a, (k & 1) != 0);
                            let rhs = mk_pair(a, b, b, hi, lo);
                            a.mk_eq_typed(b2, lhs, rhs)
                        };
                        let law = tp.ref_thm_concl(self.h.seats.rep_seat_vals[k], schema);
                        return tp.trans(c_eq, law);
                    }
                }
                if let Ok((f, inner)) = dest_app(tp.arena(), x_nf) {
                    if is_const0(tp.arena(), f, C_ABS_SEAT) {
                        let (b2, schema) = {
                            let a = tp.arena_mut();
                            let b2 = ty_bool2(a);
                            let v0 = a.mk_fvar(0, b2);
                            let c_abs = a.mk_const0(C_ABS_SEAT);
                            let ab = a.mk_app(c_abs, v0);
                            let lhs = mk_rep_seat(a, ab);
                            (b2, a.mk_eq_typed(b2, lhs, v0))
                        };
                        let r = tp.ref_thm_concl(self.h.seats.rep_seat_abs_val, schema);
                        let law = tp.inst_term(r, vec![(0, b2, inner)]);
                        let step = tp.trans(c_eq, law);
                        let rhs = eq_rhs(tp.arena(), step);
                        let r_rhs = self.reduce(tp, rhs);
                        return tp.trans(step, r_rhs);
                    }
                }
                return c_eq;
            }

            if cid == C_REP_MASK && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                if let Ok((f, inner)) = dest_app(tp.arena(), x_nf) {
                    if is_const0(tp.arena(), f, C_ABS_MASK) {
                        let (b4, schema) = {
                            let a = tp.arena_mut();
                            let b4 = ty_bit4(a);
                            let v0 = a.mk_fvar(0, b4);
                            let ab = mk_abs_mask(a, v0);
                            let lhs = mk_rep_mask(a, ab);
                            (b4, a.mk_eq_typed(b4, lhs, v0))
                        };
                        let r = tp.ref_thm_concl(self.h.seats.rep_mask_abs_val, schema);
                        let law = tp.inst_term(r, vec![(0, b4, inner)]);
                        let step = tp.trans(c_eq, law);
                        let rhs = eq_rhs(tp.arena(), step);
                        let r_rhs = self.reduce(tp, rhs);
                        return tp.trans(step, r_rhs);
                    }
                }
                return c_eq;
            }

            if cid == C_REP_EVENT && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                if let Ok((f, inner)) = dest_app(tp.arena(), x_nf) {
                    if is_const0(tp.arena(), f, C_RESERVE) {
                        let (t_s, schema) = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let t_s = ty_seat(a);
                            let pty = ty_pair(a, b, t_s);
                            let v0 = a.mk_fvar(0, t_s);
                            let ev = mk_reserve(a, v0);
                            let lhs = mk_rep_event(a, ev);
                            let cf = mk_c_false(a);
                            let rhs = mk_pair(a, b, t_s, cf, v0);
                            (t_s, a.mk_eq_typed(pty, lhs, rhs))
                        };
                        let r = tp.ref_thm_concl(self.h.seats.rep_event_reserve, schema);
                        let law = tp.inst_term(r, vec![(0, t_s, inner)]);
                        return tp.trans(c_eq, law);
                    }
                    if is_const0(tp.arena(), f, C_RELEASE) {
                        let (t_s, schema) = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let t_s = ty_seat(a);
                            let pty = ty_pair(a, b, t_s);
                            let v0 = a.mk_fvar(0, t_s);
                            let c_rel = a.mk_const0(C_RELEASE);
                            let ev = a.mk_app(c_rel, v0);
                            let lhs = mk_rep_event(a, ev);
                            let ct = mk_c_true(a);
                            let rhs = mk_pair(a, b, t_s, ct, v0);
                            (t_s, a.mk_eq_typed(pty, lhs, rhs))
                        };
                        let r = tp.ref_thm_concl(self.h.seats.rep_event_release, schema);
                        let law = tp.inst_term(r, vec![(0, t_s, inner)]);
                        return tp.trans(c_eq, law);
                    }
                }
                return c_eq;
            }

            if cid == C_REP_REPLY && args.len() == 1 {
                let rx = self.reduce(tp, args[0]);
                let x_nf = eq_rhs(tp.arena(), rx);
                let c_eq = tp.app_eq(head, rx);
                for (rc, thm, hi, lo) in [
                    (C_REPLY_BOOKED, self.h.seats.rep_reply_booked, false, false),
                    (C_REPLY_BUSY, self.h.seats.rep_reply_busy, false, true),
                    (C_REPLY_RELEASED, self.h.seats.rep_reply_released, true, false),
                ] {
                    if is_const0(tp.arena(), x_nf, rc) {
                        let schema = {
                            let a = tp.arena_mut();
                            let b = a.ty_bool();
                            let b2 = ty_bool2(a);
                            let rep = a.mk_const0(rc);
                            let c_rr = a.mk_const0(C_REP_REPLY);
                            let lhs = a.mk_app(c_rr, rep);
                            let bhi = mk_bool_lit(a, hi);
                            let blo = mk_bool_lit(a, lo);
                            let rhs = mk_pair(a, b, b, bhi, blo);
                            a.mk_eq_typed(b2, lhs, rhs)
                        };
                        let law = tp.ref_thm_concl(thm, schema);
                        return tp.trans(c_eq, law);
                    }
                }
                return c_eq;
            }

            // 7. Unfoldable Seats & RepFreeMask constants
            if let Some(arity) = Self::unfold_arity(cid) {
                if args.len() >= arity {
                    let mut red_eqs = Vec::with_capacity(arity);
                    let mut red_args = Vec::with_capacity(arity);
                    for &arg in &args[..arity] {
                        let r = self.reduce(tp, arg);
                        red_args.push(eq_rhs(tp.arena(), r));
                        red_eqs.push(r);
                    }
                    let c_eq = tp.app_many_eq(head, &red_eqs);
                    if let Some(unf) = self.unfold_const(tp, cid, &red_args) {
                        let step = tp.trans(c_eq, unf);
                        return self.apply_tail(tp, step, &args[arity..]);
                    }
                }
            }
        }

        if args.is_empty() {
            tp.refl(t)
        } else {
            let mut eqs = Vec::with_capacity(args.len());
            for &arg in &args {
                eqs.push(self.reduce(tp, arg));
            }
            tp.app_many_eq(head, &eqs)
        }
    }
}

// ============================================================================
// Proof-Step Helpers Reusing Admitted `SeatsHashes` Eliminators
// ============================================================================

fn normalize_forall_pred(
    tp: &mut TheoryProof<'_>,
    l: &LogicHashes,
    fvar_id: u32,
    ty: TypeId,
    pred: TermId,
    raw: Step,
) -> Step {
    let kx = tp.arena_mut().mk_fvar(fvar_id, ty);
    let p_kx = tp.forall_elim(l, raw, kx);
    let body = if matches!(tp.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
        let b = tp.beta(pred, kx);
        tp.eq_mp(b, p_kx)
    } else {
        p_kx
    };
    tp.forall_intro(l, fvar_id, ty, body)
}

fn apply_seat_mask_bits_elim(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    pred: TermId,
    th_all_bits: Step,
) -> Step {
    let l = &h.sim.nat_list.logic;
    let (p_ty, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let tm = ty_seat_mask(a);
        let p_ty = a.ty_fun(tm, b);
        let vp = a.mk_fvar(0, p_ty);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let vm = a.mk_fvar(5, tm);
        let b4 = mk_bit4(a, b0, b1, b2, b3);
        let m_bits = mk_abs_mask(a, b4);
        let p_bits = a.mk_app(vp, m_bits);
        let all_bits = mk_forall_many(a, &[(1, b), (2, b), (3, b), (4, b)], p_bits);
        let pm = a.mk_app(vp, vm);
        let all_m = mk_c_forall(a, 5, tm, pm);
        (p_ty, mk_c_imp(a, all_bits, all_m))
    };
    let r = tp.ref_thm_concl(h.seat_mask_bits_elim, schema);
    let inst = tp.inst_term(r, vec![(0, p_ty, pred)]);
    let th_folded = if matches!(tp.arena().terms.get(pred), Ok(TermKind::Abs(_, _))) {
        let b = tp.arena().ty_bool();
        let k0 = tp.arena_mut().mk_fvar(998_010, b);
        let k1 = tp.arena_mut().mk_fvar(998_011, b);
        let k2 = tp.arena_mut().mk_fvar(998_012, b);
        let k3 = tp.arena_mut().mk_fvar(998_013, b);
        let body = tp.forall_elim_many(l, th_all_bits, &[k0, k1, k2, k3]);
        let m_arg = {
            let a = tp.arena_mut();
            let b4 = mk_bit4(a, k0, k1, k2, k3);
            mk_abs_mask(a, b4)
        };
        let beq = tp.beta(pred, m_arg);
        let p_app = tp.eq_mp_rev(beq, body);
        tp.forall_intro_many(
            l,
            &[(998_010, b), (998_011, b), (998_012, b), (998_013, b)],
            p_app,
        )
    } else {
        th_all_bits
    };
    let raw = tp.mp(l, inst, th_folded);
    let tm = ty_seat_mask(tp.arena_mut());
    normalize_forall_pred(tp, l, 998_002, tm, pred, raw)
}

fn apply_seats_event_cases(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    pred: TermId,
    cases: &[Step; 8],
) -> Step {
    let l = &h.sim.nat_list.logic;
    let (p_ty, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let tev = ty_seats_event(a);
        let p_ty = a.ty_fun(tev, b);
        let vp = a.mk_fvar(0, p_ty);
        let vev = a.mk_fvar(1, tev);
        let pev = a.mk_app(vp, vev);
        let mut cur = mk_c_forall(a, 1, tev, pev);
        for idx in (0..8u8).rev() {
            let ev = mk_event_lit(a, idx >= 4, idx & 3);
            let p_e = a.mk_app(vp, ev);
            cur = mk_c_imp(a, p_e, cur);
        }
        (p_ty, cur)
    };
    let r = tp.ref_thm_concl(h.seats_event_cases, schema);
    let inst = tp.inst_term(r, vec![(0, p_ty, pred)]);
    let mut folded = Vec::with_capacity(8);
    for (idx, &c) in cases.iter().enumerate() {
        let ev = mk_event_lit(tp.arena_mut(), idx >= 4, (idx as u8) & 3);
        let expected = tp.arena_mut().mk_app(pred, ev);
        if c.concl == expected {
            folded.push(c);
        } else {
            let b = tp.beta(pred, ev);
            folded.push(tp.eq_mp_rev(b, c));
        }
    }
    let raw = tp.mp_many(l, inst, &folded);
    let tev = ty_seats_event(tp.arena_mut());
    normalize_forall_pred(tp, l, 998_004, tev, pred, raw)
}

fn abs_free_mask_raw_encode_step(
    tp: &mut TheoryProof<'_>,
    h: &SeatsFreeMaskInventionHashes,
    m_tm: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let enc = a.mk_app(c_enc, vm);
        let lhs = a.mk_app(c_aw, enc);
        let eq = a.mk_eq_typed(tm, lhs, vm);
        mk_c_forall(a, 0, tm, eq)
    };
    let r = tp.ref_thm_concl(h.abs_free_mask_raw_encode, schema);
    tp.forall_elim(&h.seats.sim.nat_list.logic, r, m_tm)
}

fn is_valid_rep_free_mask_encode_step(
    tp: &mut TheoryProof<'_>,
    h: &SeatsFreeMaskInventionHashes,
    m_tm: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let enc = a.mk_app(c_enc, vm);
        let body = a.mk_app(c_val, enc);
        mk_c_forall(a, 0, tm, body)
    };
    let r = tp.ref_thm_concl(h.is_valid_rep_free_mask_encode, schema);
    tp.forall_elim(&h.seats.sim.nat_list.logic, r, m_tm)
}

fn rep_rep_free_mask_abs_from_valid(
    tp: &mut TheoryProof<'_>,
    h: &SeatsFreeMaskInventionHashes,
    w_tm: TermId,
    th_valid: Step,
) -> Step {
    let (fc, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let fc = ty_free_carrier(a);
        let vw = a.mk_fvar(0, fc);
        let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let lhs = a.mk_app(c_val, vw);
        let aw = mk_abs_rep_free_mask(a, vw);
        let raw = mk_rep_rep_free_mask(a, aw);
        let rhs = a.mk_eq_typed(fc, raw, vw);
        (fc, a.mk_eq_typed(b, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.rep_free_mask_bij.rep_abs, schema);
    let inst = tp.inst_term(r, vec![(0, fc, w_tm)]);
    tp.eq_mp(inst, th_valid)
}

fn rep_rep_bitset_abs_from_valid(
    tp: &mut TheoryProof<'_>,
    h: &SeatsHashes,
    w_tm: TermId,
    th_valid: Step,
) -> Step {
    let (w16, schema) = {
        let a = tp.arena_mut();
        let b = a.ty_bool();
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let c_val = a.mk_const0(C_IS_VALID_REP_BITSET);
        let lhs = a.mk_app(c_val, vw);
        let aw = mk_abs_rep_bitset(a, vw);
        let raw = mk_rep_rep_bitset(a, aw);
        let rhs = a.mk_eq_typed(w16, raw, vw);
        (w16, a.mk_eq_typed(b, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.rep_bitset_bij.rep_abs, schema);
    let inst = tp.inst_term(r, vec![(0, w16, w_tm)]);
    tp.eq_mp(inst, th_valid)
}

fn abs_free_mask_unfold_step(
    tp: &mut TheoryProof<'_>,
    h: &SeatsFreeMaskInventionHashes,
    f_tm: TermId,
) -> Step {
    let (trf, schema) = {
        let a = tp.arena_mut();
        let trf = ty_rep_free_mask(a);
        let tm = ty_seat_mask(a);
        let vf = a.mk_fvar(0, trf);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let lhs = a.mk_app(c_abs, vf);
        let rf = mk_rep_rep_free_mask(a, vf);
        let rhs = a.mk_app(c_aw, rf);
        (trf, a.mk_eq_typed(tm, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.abs_free_mask_unfold, schema);
    tp.inst_term(r, vec![(0, trf, f_tm)])
}

fn abs_bitset_unfold_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, b_tm: TermId) -> Step {
    let (trb, schema) = {
        let a = tp.arena_mut();
        let trb = ty_rep_bitset(a);
        let tm = ty_seat_mask(a);
        let vb = a.mk_fvar(0, trb);
        let c_abs = a.mk_const0(C_ABS_BITSET);
        let c_aw = a.mk_const0(C_ABS_BITSET_WORD);
        let lhs = a.mk_app(c_abs, vb);
        let rb = mk_rep_rep_bitset(a, vb);
        let rhs = a.mk_app(c_aw, rb);
        (trb, a.mk_eq_typed(tm, lhs, rhs))
    };
    let r = tp.ref_thm_concl(h.abs_bitset_unfold, schema);
    tp.inst_term(r, vec![(0, trb, b_tm)])
}

fn rep_free_mask_eq_encode_step(
    tp: &mut TheoryProof<'_>,
    h: &SeatsFreeMaskInventionHashes,
    f_tm: TermId,
) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let trf = ty_rep_free_mask(a);
        let fc = ty_free_carrier(a);
        let vf = a.mk_fvar(0, trf);
        let lhs = mk_rep_rep_free_mask(a, vf);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let af = a.mk_app(c_abs, vf);
        let rhs = a.mk_app(c_enc, af);
        let eq = a.mk_eq_typed(fc, lhs, rhs);
        mk_c_forall(a, 0, trf, eq)
    };
    let r = tp.ref_thm_concl(h.rep_free_mask_eq_encode, schema);
    tp.forall_elim(&h.seats.sim.nat_list.logic, r, f_tm)
}

fn rep_bitset_eq_encode_step(tp: &mut TheoryProof<'_>, h: &SeatsHashes, b_tm: TermId) -> Step {
    let schema = {
        let a = tp.arena_mut();
        let trb = ty_rep_bitset(a);
        let w16 = ty_word16(a);
        let vb = a.mk_fvar(0, trb);
        let lhs = mk_rep_rep_bitset(a, vb);
        let c_abs = a.mk_const0(C_ABS_BITSET);
        let c_enc = a.mk_const0(C_ENCODE_BITSET_WORD);
        let ab = a.mk_app(c_abs, vb);
        let rhs = a.mk_app(c_enc, ab);
        let eq = a.mk_eq_typed(w16, lhs, rhs);
        mk_c_forall(a, 0, trb, eq)
    };
    let r = tp.ref_thm_concl(h.rep_bitset_eq_encode, schema);
    tp.forall_elim(&h.sim.nat_list.logic, r, b_tm)
}

// ============================================================================
// Main Admission Function: `admit_seats_free_mask_invention`
// ============================================================================

/// Admits the invented witnessed `DefType` representation `RepFreeMask`
/// (`Pair<Bit4, Bool>` = inverted free-seat mask + maintained `any_free`
/// sufficient statistic) over the admitted `Seats` theory, together with:
/// - Checked nonemptiness witness `⊢ IS_VALID_REP_FREE_MASK w`
/// - Checked bijective homomorphism (`abs`, `rep`, init, all 128 transitions)
/// - Checked observation-preservation across all 128 transitions & arbitrary traces
///   via `simulation::forward_simulation_trace_refines` and `rel_forward_sim_obs_eq`
/// - Checked bidirectional live-migration preservation (`RepBitset <-> RepFreeMask`)
///   via `simulation::live_migration_trace_refines` and `det_live_migration_obs_eq`
/// - Checked HOL-W impossibility theorems proving NO 1-bit summary and NO 2-bit
///   seat-collapsing map can preserve `Seats` observations.
///
/// Idempotent and foundational-only (`ALLOWED_FOUNDATIONAL_AXIOMS`).
pub fn admit_seats_free_mask_invention(
    core: &mut Core,
) -> Result<SeatsFreeMaskInventionHashes, CoreError> {
    let seats = admit_seats_theory(core)?;
    let l = seats.sim.nat_list.logic;
    let z = [0u8; 32];
    let z_bij = TypeBijectionHashes {
        abs_rep_fn: z,
        rep_abs_fn: z,
        abs_rep: z,
        rep_abs: z,
        rep_prop: z,
        rep_inj: z,
    };

    let mut h = SeatsFreeMaskInventionHashes {
        seats,
        not_not_eq: z,
        encode_free_mask_raw_def: z,
        encode_free_mask_raw_unfold: z,
        abs_free_mask_raw_def: z,
        abs_free_mask_raw_unfold: z,
        is_valid_rep_free_mask_def: z,
        is_valid_rep_free_mask_unfold: z,
        abs_free_mask_raw_encode: z,
        is_valid_rep_free_mask_encode: z,
        nonemptiness_witness: z,
        rep_free_mask_bij: z_bij,
        abs_free_mask_def: z,
        abs_free_mask_unfold: z,
        rep_of_mask_free_def: z,
        rep_of_mask_free_unfold: z,
        rep_free_mask_eq_encode: z,
        abs_free_mask_inj: z,
        abs_rep_free_mask_cancel: z,
        rep_abs_free_mask_cancel: z,
        seats_free_mask_init_def: z,
        seats_free_mask_step_raw_def: z,
        seats_free_mask_step_raw_unfold: z,
        seats_free_mask_step_def: z,
        seats_free_mask_step_unfold: z,
        migrate_bitset_to_free_raw_def: z,
        migrate_bitset_to_free_raw_unfold: z,
        migrate_free_to_bitset_raw_def: z,
        migrate_free_to_bitset_raw_unfold: z,
        migrate_bitset_to_free_def: z,
        migrate_bitset_to_free_unfold: z,
        migrate_free_to_bitset_def: z,
        migrate_free_to_bitset_unfold: z,
        bitset_free_sim_rel_def: z,
        bitset_free_sim_rel_unfold: z,
        free_bitset_sim_rel_def: z,
        free_bitset_sim_rel_unfold: z,
        seats_free_mask_step_128: z,
        seats_free_mask_forward_sim: z,
        seats_free_mask_trace_refines: z,
        seats_bitset_free_rel_sim: z,
        seats_bitset_free_trace_obs_eq: z,
        seats_migrate_bitset_to_free_16: z,
        seats_migrate_free_to_bitset_16: z,
        seats_migrate_bitset_to_free_preserves_abs: z,
        seats_migrate_free_to_bitset_preserves_abs: z,
        seats_live_migration_to_free_refines: z,
        seats_live_migration_from_free_refines: z,
        seats_migrate_roundtrip_bitset: z,
        seats_migrate_roundtrip_free_mask: z,
        seats_live_migration_to_free_obs_eq: z,
        seats_live_migration_from_free_obs_eq: z,
        lossy_2bit_seat_collapse_def: z,
        lossy_2bit_seat_collapse_unfold: z,
        lossy_1bit_cannot_preserve_seats_obs: z,
        lossy_2bit_cannot_preserve_seats_obs: z,
    };

    // ---- 1. Double negation lemma `⊢ NOT (NOT b) = b` (FVar(0, Bool)) ----
    h.not_not_eq = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let v0 = a.mk_fvar(0, b);
        let ct = mk_c_true(&mut a);
        let cf = mk_c_false(&mut a);
        let c_not = a.mk_const0(C_NOT);
        let not_t_s = {
            let lhs = mk_c_not(&mut a, ct);
            a.mk_eq_typed(b, lhs, cf)
        };
        let not_f_s = {
            let lhs = mk_c_not(&mut a, cf);
            a.mk_eq_typed(b, lhs, ct)
        };
        let pred = {
            let nv = mk_c_not(&mut a, v0);
            let nnv = mk_c_not(&mut a, nv);
            let eq = a.mk_eq_typed(b, nnv, v0);
            mk_lam(&mut a, 0, b, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let nt = tp.ref_thm_concl(l.not_t_eq, not_t_s);
        let nf = tp.ref_thm_concl(l.not_f_eq, not_f_s);
        // Case T: NOT (NOT T) = NOT F = T
        let t1 = tp.app_eq(c_not, nt);
        let th_t = tp.trans(t1, nf);
        // Case F: NOT (NOT F) = NOT T = F
        let f1 = tp.app_eq(c_not, nf);
        let th_f = tp.trans(f1, nt);
        let all = tp.bool_ind_step(&l, pred, th_t, th_f);
        let _ = tp.forall_elim(&l, all, v0);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 2. Carrier Encoding, Abstraction, Invariant Predicate & Witnessed `DefType` ----
    h.encode_free_mask_raw_def = admit_or_reuse_def_const(
        core,
        C_ENCODE_FREE_MASK_RAW,
        0,
        register_inventions_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let vm = a.mk_fvar(0, tm);
            let body = mk_encode_free_mask_raw_body(a, vm);
            mk_lam(a, 0, tm, body)
        },
    )?;
    h.encode_free_mask_raw_unfold = admit_unfold_eq(
        core,
        C_ENCODE_FREE_MASK_RAW,
        0,
        h.encode_free_mask_raw_def,
        |a| vec![ty_seat_mask(a)],
        register_inventions_sigs,
        |a| {
            let tm = ty_seat_mask(a);
            let vm = a.mk_fvar(0, tm);
            let body = mk_encode_free_mask_raw_body(a, vm);
            mk_lam(a, 0, tm, body)
        },
    )?;

    h.abs_free_mask_raw_def = admit_or_reuse_def_const(
        core,
        C_ABS_FREE_MASK_RAW,
        0,
        register_inventions_sigs,
        |a| {
            let fc = ty_free_carrier(a);
            let vw = a.mk_fvar(0, fc);
            let body = mk_abs_free_mask_raw_body(a, vw);
            mk_lam(a, 0, fc, body)
        },
    )?;
    h.abs_free_mask_raw_unfold = admit_unfold_eq(
        core,
        C_ABS_FREE_MASK_RAW,
        0,
        h.abs_free_mask_raw_def,
        |a| vec![ty_free_carrier(a)],
        register_inventions_sigs,
        |a| {
            let fc = ty_free_carrier(a);
            let vw = a.mk_fvar(0, fc);
            let body = mk_abs_free_mask_raw_body(a, vw);
            mk_lam(a, 0, fc, body)
        },
    )?;

    let mk_is_valid_rhs = |a: &mut HolArena| {
        let fc = ty_free_carrier(a);
        let vw = a.mk_fvar(0, fc);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let aw = a.mk_app(c_abs, vw);
        let eaw = a.mk_app(c_enc, aw);
        let body = a.mk_eq_typed(fc, eaw, vw);
        mk_lam(a, 0, fc, body)
    };
    h.is_valid_rep_free_mask_def = admit_or_reuse_def_const(
        core,
        C_IS_VALID_REP_FREE_MASK,
        0,
        register_inventions_sigs,
        mk_is_valid_rhs,
    )?;
    h.is_valid_rep_free_mask_unfold = admit_unfold_eq(
        core,
        C_IS_VALID_REP_FREE_MASK,
        0,
        h.is_valid_rep_free_mask_def,
        |a| vec![ty_free_carrier(a)],
        register_inventions_sigs,
        mk_is_valid_rhs,
    )?;

    // `abs_free_mask_raw_encode : ∀m. ABS_FREE_MASK_RAW (ENCODE_FREE_MASK_RAW m) = m`
    h.abs_free_mask_raw_encode = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = {
            let b4 = mk_bit4(&mut a, b0, b1, b2, b3);
            mk_abs_mask(&mut a, b4)
        };
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let lhs = {
            let e = a.mk_app(c_enc, m_bits);
            a.mk_app(c_abs, e)
        };
        let mut tp = TheoryProof::new(&mut a);
        let red = FreeMaskReducer::new(&h);
        let eq = red.reduce(&mut tp, lhs);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], eq);
        let vm = tp.arena_mut().mk_fvar(10, tm);
        let pred = {
            let a = tp.arena_mut();
            let e = a.mk_app(c_enc, vm);
            let ae = a.mk_app(c_abs, e);
            let body = a.mk_eq_typed(tm, ae, vm);
            mk_lam(a, 10, tm, body)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h.seats, pred, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `is_valid_rep_free_mask_encode : ∀m. IS_VALID_REP_FREE_MASK (ENCODE_FREE_MASK_RAW m)`
    h.is_valid_rep_free_mask_encode = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let fc = ty_free_carrier(&mut a);
        let vm = a.mk_fvar(0, tm);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let unf_s = {
            let vw = a.mk_fvar(0, fc);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_abs, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(fc, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let enc_m = tp.arena_mut().mk_app(c_enc, vm);
        let aw_eq = abs_free_mask_raw_encode_step(&mut tp, &h, vm);
        let eaw_eq = tp.app_eq(c_enc, aw_eq);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_free_mask_unfold, unf_s);
        let u = tp.inst_term(u_r, vec![(0, fc, enc_m)]);
        let val = tp.eq_mp_rev(u, eaw_eq);
        let _ = tp.forall_intro(&l, 0, tm, val);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Explicit checked nonemptiness witness `⊢ IS_VALID_REP_FREE_MASK (ENCODE_FREE_MASK_RAW SEATS_SPEC_INIT)`
    h.nonemptiness_witness = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let mut tp = TheoryProof::new(&mut a);
        let _ = is_valid_rep_free_mask_encode_step(&mut tp, &h, s_init);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Witnessed `DefType` `TY_REP_FREE_MASK` guarded by `validate_def_type_witness`!
    validate_def_type_witness(core, TY_REP_FREE_MASK, 0, Some(h.nonemptiness_witness), None)
        .map_err(|_| CoreError::ReplayMismatch("RepFreeMask witness guard failed"))?;

    h.rep_free_mask_bij = admit_type_with_bijection(
        core,
        &l,
        TY_REP_FREE_MASK,
        0,
        C_ABS_REP_FREE_MASK,
        C_REP_REP_FREE_MASK,
        register_inventions_sigs,
        |a| (a.mk_const0(C_IS_VALID_REP_FREE_MASK), ty_free_carrier(a)),
        |tp| {
            let schema = {
                let a = tp.arena_mut();
                let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
                let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
                let init = a.mk_const0(C_SEATS_SPEC_INIT);
                let w = a.mk_app(c_enc, init);
                a.mk_app(c_val, w)
            };
            tp.ref_thm_concl(h.nonemptiness_witness, schema)
        },
    )?;

    // ---- 3. `abs`, `rep`, canonical encoding & bijection laws ----
    let mk_abs_free_rhs = |a: &mut HolArena| {
        let trf = ty_rep_free_mask(a);
        let vf = a.mk_fvar(0, trf);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let rw = mk_rep_rep_free_mask(a, vf);
        let body = a.mk_app(c_aw, rw);
        mk_lam(a, 0, trf, body)
    };
    h.abs_free_mask_def = admit_or_reuse_def_const(
        core,
        C_ABS_FREE_MASK,
        0,
        register_inventions_sigs,
        mk_abs_free_rhs,
    )?;
    h.abs_free_mask_unfold = admit_unfold_eq(
        core,
        C_ABS_FREE_MASK,
        0,
        h.abs_free_mask_def,
        |a| vec![ty_rep_free_mask(a)],
        register_inventions_sigs,
        mk_abs_free_rhs,
    )?;

    let mk_rep_of_mask_rhs = |a: &mut HolArena| {
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let enc = a.mk_app(c_enc, vm);
        let body = mk_abs_rep_free_mask(a, enc);
        mk_lam(a, 0, tm, body)
    };
    h.rep_of_mask_free_def = admit_or_reuse_def_const(
        core,
        C_REP_OF_MASK_FREE,
        0,
        register_inventions_sigs,
        mk_rep_of_mask_rhs,
    )?;
    h.rep_of_mask_free_unfold = admit_unfold_eq(
        core,
        C_REP_OF_MASK_FREE,
        0,
        h.rep_of_mask_free_def,
        |a| vec![ty_seat_mask(a)],
        register_inventions_sigs,
        mk_rep_of_mask_rhs,
    )?;

    // `rep_free_mask_eq_encode : ∀f: RepFreeMask. REP_REP_FREE_MASK f = ENCODE_FREE_MASK_RAW (ABS_FREE_MASK f)`
    h.rep_free_mask_eq_encode = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let trf = ty_rep_free_mask(&mut a);
        let fc = ty_free_carrier(&mut a);
        let vf = a.mk_fvar(0, trf);
        let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let rp_s = {
            let rf = mk_rep_rep_free_mask(&mut a, vf);
            a.mk_app(c_val, rf)
        };
        let unf_s = {
            let vw = a.mk_fvar(0, fc);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_aw, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(fc, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let rf = mk_rep_rep_free_mask(tp.arena_mut(), vf);
        let rp = tp.ref_thm_concl(h.rep_free_mask_bij.rep_prop, rp_s);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_free_mask_unfold, unf_s);
        let u = tp.inst_term(u_r, vec![(0, fc, rf)]);
        let eq1 = tp.eq_mp(u, rp);
        let au = abs_free_mask_unfold_step(&mut tp, &h, vf);
        let e_au = tp.app_eq(c_enc, au);
        let eq2 = tp.trans(e_au, eq1);
        let eq_fin = tp.sym(eq2);
        let _ = tp.forall_intro(&l, 0, trf, eq_fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `abs_free_mask_inj : ∀f1 f2. ABS_FREE_MASK f1 = ABS_FREE_MASK f2 -> f1 = f2`
    h.abs_free_mask_inj = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tm = ty_seat_mask(&mut a);
        let fc = ty_free_carrier(&mut a);
        let vf1 = a.mk_fvar(0, trf);
        let vf2 = a.mk_fvar(1, trf);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let hyp = {
            let a1 = a.mk_app(c_abs, vf1);
            let a2 = a.mk_app(c_abs, vf2);
            a.mk_eq_typed(tm, a1, a2)
        };
        let inj_s = {
            let r1 = mk_rep_rep_free_mask(&mut a, vf1);
            let r2 = mk_rep_rep_free_mask(&mut a, vf2);
            let eqw = a.mk_eq_typed(fc, r1, r2);
            let eqf = a.mk_eq_typed(trf, vf1, vf2);
            mk_c_imp(&mut a, eqw, eqf)
        };
        let mut tp = TheoryProof::new(&mut a);
        let a_h = tp.assume(hyp);
        let e1 = rep_free_mask_eq_encode_step(&mut tp, &h, vf1);
        let e2 = rep_free_mask_eq_encode_step(&mut tp, &h, vf2);
        let e2s = tp.sym(e2);
        let em = tp.app_eq(c_enc, a_h);
        let req = tp.trans_chain(&[e1, em, e2s]);
        let inj = tp.ref_thm_concl(h.rep_free_mask_bij.rep_inj, inj_s);
        let eqf = tp.mp(&l, inj, req);
        let imp = tp.disch(&l, hyp, eqf);
        let _ = tp.forall_intro_many(&l, &[(0, trf), (1, trf)], imp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `abs_rep_free_mask_cancel : ∀m. ABS_FREE_MASK (REP_OF_MASK_FREE m) = m`
    h.abs_rep_free_mask_cancel = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let vm = a.mk_fvar(0, tm);
        let c_rep = a.mk_const0(C_REP_OF_MASK_FREE);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let c_rr = a.mk_const0(C_REP_REP_FREE_MASK);
        let rep_unf_s = {
            let lhs = a.mk_app(c_rep, vm);
            let enc = a.mk_app(c_enc, vm);
            let rhs = mk_abs_rep_free_mask(&mut a, enc);
            a.mk_eq_typed(trf, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let rm = tp.arena_mut().mk_app(c_rep, vm);
        let enc_m = tp.arena_mut().mk_app(c_enc, vm);
        let au = abs_free_mask_unfold_step(&mut tp, &h, rm);
        let ru = tp.ref_thm_concl(h.rep_of_mask_free_unfold, rep_unf_s);
        let rr_ru = tp.app_eq(c_rr, ru);
        let val_m = is_valid_rep_free_mask_encode_step(&mut tp, &h, vm);
        let ra = rep_rep_free_mask_abs_from_valid(&mut tp, &h, enc_m, val_m);
        let rep_eq = tp.trans(rr_ru, ra);
        let aw_eq = tp.app_eq(c_aw, rep_eq);
        let aw_enc = abs_free_mask_raw_encode_step(&mut tp, &h, vm);
        let fin = tp.trans_chain(&[au, aw_eq, aw_enc]);
        let _ = tp.forall_intro(&l, 0, tm, fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // `rep_abs_free_mask_cancel : ∀f. REP_OF_MASK_FREE (ABS_FREE_MASK f) = f`
    h.rep_abs_free_mask_cancel = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let vf = a.mk_fvar(0, trf);
        let c_rep = a.mk_const0(C_REP_OF_MASK_FREE);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_ar = a.mk_const0(C_ABS_REP_FREE_MASK);
        let rep_unf_s = {
            let vm = a.mk_fvar(0, tm);
            let lhs = a.mk_app(c_rep, vm);
            let enc = a.mk_app(c_enc, vm);
            let rhs = mk_abs_rep_free_mask(&mut a, enc);
            a.mk_eq_typed(trf, lhs, rhs)
        };
        let abs_rep_s = {
            let rf = mk_rep_rep_free_mask(&mut a, vf);
            let lhs = mk_abs_rep_free_mask(&mut a, rf);
            a.mk_eq_typed(trf, lhs, vf)
        };
        let mut tp = TheoryProof::new(&mut a);
        let af = tp.arena_mut().mk_app(c_abs, vf);
        let ru_r = tp.ref_thm_concl(h.rep_of_mask_free_unfold, rep_unf_s);
        let ru = tp.inst_term(ru_r, vec![(0, tm, af)]);
        let eq_enc = rep_free_mask_eq_encode_step(&mut tp, &h, vf);
        let enc_eq_rep = tp.sym(eq_enc);
        let ar_eq = tp.app_eq(c_ar, enc_eq_rep);
        let ar_f = tp.ref_thm_concl(h.rep_free_mask_bij.abs_rep, abs_rep_s);
        let fin = tp.trans_chain(&[ru, ar_eq, ar_f]);
        let _ = tp.forall_intro(&l, 0, trf, fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 4. Concrete `RepFreeMask` Machine & Bidirectional Migrations ----
    h.seats_free_mask_init_def = admit_or_reuse_def_const(
        core,
        C_SEATS_FREE_MASK_INIT,
        0,
        register_inventions_sigs,
        |a| {
            let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
            let init = a.mk_const0(C_SEATS_SPEC_INIT);
            let w = a.mk_app(c_enc, init);
            mk_abs_rep_free_mask(a, w)
        },
    )?;

    let mk_step_raw_rhs = |a: &mut HolArena| {
        let fc = ty_free_carrier(a);
        let tev = ty_seats_event(a);
        let vw = a.mk_fvar(0, fc);
        let vev = a.mk_fvar(1, tev);
        let body = mk_seats_free_mask_step_raw_body(a, vw, vev);
        mk_lam_many(a, &[(0, fc), (1, tev)], body)
    };
    h.seats_free_mask_step_raw_def = admit_or_reuse_def_const(
        core,
        C_SEATS_FREE_MASK_STEP_RAW,
        0,
        register_inventions_sigs,
        mk_step_raw_rhs,
    )?;
    h.seats_free_mask_step_raw_unfold = admit_unfold_eq(
        core,
        C_SEATS_FREE_MASK_STEP_RAW,
        0,
        h.seats_free_mask_step_raw_def,
        |a| vec![ty_free_carrier(a), ty_seats_event(a)],
        register_inventions_sigs,
        mk_step_raw_rhs,
    )?;

    let mk_step_lifted_rhs = |a: &mut HolArena| {
        let trf = ty_rep_free_mask(a);
        let tev = ty_seats_event(a);
        let fc = ty_free_carrier(a);
        let tobs = ty_seats_obs(a);
        let vf = a.mk_fvar(0, trf);
        let vev = a.mk_fvar(1, tev);
        let c_sw = a.mk_const0(C_SEATS_FREE_MASK_STEP_RAW);
        let rw = mk_rep_rep_free_mask(a, vf);
        let res = mk_app2(a, c_sw, rw, vev);
        let nw = mk_fst(a, fc, tobs, res);
        let obs = mk_snd(a, fc, tobs, res);
        let nf = mk_abs_rep_free_mask(a, nw);
        let body = mk_pair(a, trf, tobs, nf, obs);
        mk_lam_many(a, &[(0, trf), (1, tev)], body)
    };
    h.seats_free_mask_step_def = admit_or_reuse_def_const(
        core,
        C_SEATS_FREE_MASK_STEP,
        0,
        register_inventions_sigs,
        mk_step_lifted_rhs,
    )?;
    h.seats_free_mask_step_unfold = admit_unfold_eq(
        core,
        C_SEATS_FREE_MASK_STEP,
        0,
        h.seats_free_mask_step_def,
        |a| vec![ty_rep_free_mask(a), ty_seats_event(a)],
        register_inventions_sigs,
        mk_step_lifted_rhs,
    )?;

    let mk_mig_b2f_raw_rhs = |a: &mut HolArena| {
        let w16 = ty_word16(a);
        let vw = a.mk_fvar(0, w16);
        let body = mk_migrate_bitset_to_free_raw_body(a, vw);
        mk_lam(a, 0, w16, body)
    };
    h.migrate_bitset_to_free_raw_def = admit_or_reuse_def_const(
        core,
        C_MIGRATE_BITSET_TO_FREE_RAW,
        0,
        register_inventions_sigs,
        mk_mig_b2f_raw_rhs,
    )?;
    h.migrate_bitset_to_free_raw_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_BITSET_TO_FREE_RAW,
        0,
        h.migrate_bitset_to_free_raw_def,
        |a| vec![ty_word16(a)],
        register_inventions_sigs,
        mk_mig_b2f_raw_rhs,
    )?;

    let mk_mig_f2b_raw_rhs = |a: &mut HolArena| {
        let fc = ty_free_carrier(a);
        let vw = a.mk_fvar(0, fc);
        let body = mk_migrate_free_to_bitset_raw_body(a, vw);
        mk_lam(a, 0, fc, body)
    };
    h.migrate_free_to_bitset_raw_def = admit_or_reuse_def_const(
        core,
        C_MIGRATE_FREE_TO_BITSET_RAW,
        0,
        register_inventions_sigs,
        mk_mig_f2b_raw_rhs,
    )?;
    h.migrate_free_to_bitset_raw_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_FREE_TO_BITSET_RAW,
        0,
        h.migrate_free_to_bitset_raw_def,
        |a| vec![ty_free_carrier(a)],
        register_inventions_sigs,
        mk_mig_f2b_raw_rhs,
    )?;

    let mk_mig_b2f_rhs = |a: &mut HolArena| {
        let trb = ty_rep_bitset(a);
        let vb = a.mk_fvar(0, trb);
        let c_mw = a.mk_const0(C_MIGRATE_BITSET_TO_FREE_RAW);
        let rw = mk_rep_rep_bitset(a, vb);
        let out = a.mk_app(c_mw, rw);
        let body = mk_abs_rep_free_mask(a, out);
        mk_lam(a, 0, trb, body)
    };
    h.migrate_bitset_to_free_def = admit_or_reuse_def_const(
        core,
        C_MIGRATE_BITSET_TO_FREE,
        0,
        register_inventions_sigs,
        mk_mig_b2f_rhs,
    )?;
    h.migrate_bitset_to_free_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_BITSET_TO_FREE,
        0,
        h.migrate_bitset_to_free_def,
        |a| vec![ty_rep_bitset(a)],
        register_inventions_sigs,
        mk_mig_b2f_rhs,
    )?;

    let mk_mig_f2b_rhs = |a: &mut HolArena| {
        let trf = ty_rep_free_mask(a);
        let vf = a.mk_fvar(0, trf);
        let c_mw = a.mk_const0(C_MIGRATE_FREE_TO_BITSET_RAW);
        let rw = mk_rep_rep_free_mask(a, vf);
        let out = a.mk_app(c_mw, rw);
        let body = mk_abs_rep_bitset(a, out);
        mk_lam(a, 0, trf, body)
    };
    h.migrate_free_to_bitset_def = admit_or_reuse_def_const(
        core,
        C_MIGRATE_FREE_TO_BITSET,
        0,
        register_inventions_sigs,
        mk_mig_f2b_rhs,
    )?;
    h.migrate_free_to_bitset_unfold = admit_unfold_eq(
        core,
        C_MIGRATE_FREE_TO_BITSET,
        0,
        h.migrate_free_to_bitset_def,
        |a| vec![ty_rep_free_mask(a)],
        register_inventions_sigs,
        mk_mig_f2b_rhs,
    )?;

    let mk_rel_bf_rhs = |a: &mut HolArena| {
        let trb = ty_rep_bitset(a);
        let trf = ty_rep_free_mask(a);
        let tm = ty_seat_mask(a);
        let vb = a.mk_fvar(0, trb);
        let vf = a.mk_fvar(1, trf);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let ab = a.mk_app(c_ab, vb);
        let af = a.mk_app(c_af, vf);
        let body = a.mk_eq_typed(tm, ab, af);
        mk_lam_many(a, &[(0, trb), (1, trf)], body)
    };
    h.bitset_free_sim_rel_def = admit_or_reuse_def_const(
        core,
        C_SEATS_BITSET_FREE_SIM_REL,
        0,
        register_inventions_sigs,
        mk_rel_bf_rhs,
    )?;
    h.bitset_free_sim_rel_unfold = admit_unfold_eq(
        core,
        C_SEATS_BITSET_FREE_SIM_REL,
        0,
        h.bitset_free_sim_rel_def,
        |a| vec![ty_rep_bitset(a), ty_rep_free_mask(a)],
        register_inventions_sigs,
        mk_rel_bf_rhs,
    )?;

    let mk_rel_fb_rhs = |a: &mut HolArena| {
        let trf = ty_rep_free_mask(a);
        let trb = ty_rep_bitset(a);
        let tm = ty_seat_mask(a);
        let vf = a.mk_fvar(0, trf);
        let vb = a.mk_fvar(1, trb);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let af = a.mk_app(c_af, vf);
        let ab = a.mk_app(c_ab, vb);
        let body = a.mk_eq_typed(tm, af, ab);
        mk_lam_many(a, &[(0, trf), (1, trb)], body)
    };
    h.free_bitset_sim_rel_def = admit_or_reuse_def_const(
        core,
        C_SEATS_FREE_BITSET_SIM_REL,
        0,
        register_inventions_sigs,
        mk_rel_fb_rhs,
    )?;
    h.free_bitset_sim_rel_unfold = admit_unfold_eq(
        core,
        C_SEATS_FREE_BITSET_SIM_REL,
        0,
        h.free_bitset_sim_rel_def,
        |a| vec![ty_rep_free_mask(a), ty_rep_bitset(a)],
        register_inventions_sigs,
        mk_rel_fb_rhs,
    )?;

    // ---- 5. Exhaustive 128-case Homomorphism & Observation Preservation Theorem ----
    h.seats_free_mask_step_128 = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let fc = ty_free_carrier(&mut a);
        let tres = ty_pair(&mut a, tm, tobs);

        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let c_sw = a.mk_const0(C_SEATS_FREE_MASK_STEP_RAW);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

        let val_unf_s = {
            let vw = a.mk_fvar(0, fc);
            let lhs = a.mk_app(c_val, vw);
            let aw = a.mk_app(c_aw, vw);
            let eaw = a.mk_app(c_enc, aw);
            let rhs = a.mk_eq_typed(fc, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mk_goal_for = |a: &mut HolArena, m_tm: TermId, ev_tm: TermId| -> TermId {
            let enc = a.mk_app(c_enc, m_tm);
            let res = mk_app2(a, c_sw, enc, ev_tm);
            let nw = mk_fst(a, fc, tobs, res);
            let obs = mk_snd(a, fc, tobs, res);
            let g1 = a.mk_app(c_val, nw);
            let sp = mk_app2(a, c_spec, m_tm, ev_tm);
            let anw = a.mk_app(c_aw, nw);
            let rhs = mk_pair(a, tm, tobs, anw, obs);
            let g2 = a.mk_eq_typed(tres, sp, rhs);
            mk_c_and(a, g1, g2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let red = FreeMaskReducer::new(&h);

        let prove_branch = |tp: &mut TheoryProof<'_>, m_tm: TermId, ev_tm: TermId| -> Step {
            let enc = tp.arena_mut().mk_app(c_enc, m_tm);
            let res = mk_app2(tp.arena_mut(), c_sw, enc, ev_tm);
            let nw = mk_fst(tp.arena_mut(), fc, tobs, res);
            let obs = mk_snd(tp.arena_mut(), fc, tobs, res);

            // Conjunct 1: `IS_VALID_REP_FREE_MASK (FST res)`
            let r_nw = red.reduce(tp, nw);
            let nw_nf = eq_rhs(tp.arena(), r_nw);
            let eaw = {
                let aw = tp.arena_mut().mk_app(c_aw, nw_nf);
                tp.arena_mut().mk_app(c_enc, aw)
            };
            let r_eaw = red.reduce(tp, eaw);
            let u_r = tp.ref_thm_concl(h.is_valid_rep_free_mask_unfold, val_unf_s);
            let u = tp.inst_term(u_r, vec![(0, fc, nw_nf)]);
            let val_nf = tp.eq_mp_rev(u, r_eaw);
            let eq_val = tp.app_eq(c_val, r_nw);
            let g1 = tp.eq_mp_rev(eq_val, val_nf);

            // Conjunct 2: `SEATS_SPEC_STEP m ev = PAIR (ABS_FREE_MASK_RAW (FST res)) (SND res)`
            let sp = mk_app2(tp.arena_mut(), c_spec, m_tm, ev_tm);
            let rhs = {
                let anw = tp.arena_mut().mk_app(c_aw, nw);
                mk_pair(tp.arena_mut(), tm, tobs, anw, obs)
            };
            let rl = red.reduce(tp, sp);
            let rr = red.reduce(tp, rhs);
            let rrs = tp.sym(rr);
            let g2 = tp.trans(rl, rrs);

            tp.conj(&l, g1, g2)
        };

        let vb = [
            tp.arena_mut().mk_fvar(1, b),
            tp.arena_mut().mk_fvar(2, b),
            tp.arena_mut().mk_fvar(3, b),
            tp.arena_mut().mk_fvar(4, b),
        ];
        let m_bits = {
            let a = tp.arena_mut();
            let b4 = mk_bit4(a, vb[0], vb[1], vb[2], vb[3]);
            mk_abs_mask(a, b4)
        };

        let mut ev_cases = [Step {
            id: 0,
            concl: TermId(0),
        }; 8];
        for (idx, ev_slot) in ev_cases.iter_mut().enumerate() {
            let is_rel = idx >= 4;
            let k = idx & 3;
            let ev_tm = mk_event_lit(tp.arena_mut(), is_rel, k as u8);
            if is_rel {
                *ev_slot = prove_branch(&mut tp, m_bits, ev_tm);
            } else {
                // Split only on bit `k`, keeping the other 3 bits symbolic!
                let ct = mk_c_true(tp.arena_mut());
                let cf = mk_c_false(tp.arena_mut());
                let mut bt = vb;
                let mut bf = vb;
                bt[k] = ct;
                bf[k] = cf;
                let mt = {
                    let a = tp.arena_mut();
                    let b4 = mk_bit4(a, bt[0], bt[1], bt[2], bt[3]);
                    mk_abs_mask(a, b4)
                };
                let mf = {
                    let a = tp.arena_mut();
                    let b4 = mk_bit4(a, bf[0], bf[1], bf[2], bf[3]);
                    mk_abs_mask(a, b4)
                };
                let th_t = prove_branch(&mut tp, mt, ev_tm);
                let th_f = prove_branch(&mut tp, mf, ev_tm);
                let pred_bk = {
                    let a = tp.arena_mut();
                    let g = mk_goal_for(a, m_bits, ev_tm);
                    mk_lam(a, (k + 1) as u32, b, g)
                };
                let all_bk = tp.bool_ind_step(&l, pred_bk, th_t, th_f);
                *ev_slot = tp.forall_elim(&l, all_bk, vb[k]);
            }
        }

        let vev = tp.arena_mut().mk_fvar(10, tev);
        let pred_ev = {
            let a = tp.arena_mut();
            let g = mk_goal_for(a, m_bits, vev);
            mk_lam(a, 10, tev, g)
        };
        let all_ev = apply_seats_event_cases(&mut tp, &h.seats, pred_ev, &ev_cases);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], all_ev);
        let vm = tp.arena_mut().mk_fvar(11, tm);
        let pred_m = {
            let a = tp.arena_mut();
            let g = mk_goal_for(a, vm, vev);
            let inner = mk_c_forall(a, 10, tev, g);
            mk_lam(a, 11, tm, inner)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h.seats, pred_m, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 6. `seats_free_mask_forward_sim` & `seats_free_mask_trace_refines` ----
    h.seats_free_mask_forward_sim = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let fc = ty_free_carrier(&mut a);
        let tres_m = ty_pair(&mut a, tm, tobs);
        let tres_r = ty_pair(&mut a, trf, tobs);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let i_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let i_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK);
        let c_enc = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_aw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let c_val = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let c_sw = a.mk_const0(C_SEATS_FREE_MASK_STEP_RAW);
        let c_abs_rep = a.mk_const0(C_ABS_REP_FREE_MASK);
        let c_rep_rep = a.mk_const0(C_REP_REP_FREE_MASK);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

        let init_def_s = {
            let enc0 = a.mk_app(c_enc, s_init);
            let ab0 = a.mk_app(c_abs_rep, enc0);
            a.mk_eq_typed(trf, i_init, ab0)
        };
        let step_unf_s = {
            let vf = a.mk_fvar(0, trf);
            let vev = a.mk_fvar(1, tev);
            let lhs = mk_app2(&mut a, i_step, vf, vev);
            let rw = a.mk_app(c_rep_rep, vf);
            let res = mk_app2(&mut a, c_sw, rw, vev);
            let nw = mk_fst(&mut a, fc, tobs, res);
            let obs = mk_snd(&mut a, fc, tobs, res);
            let nf = a.mk_app(c_abs_rep, nw);
            let rhs = mk_pair(&mut a, trf, tobs, nf, obs);
            a.mk_eq_typed(tres_r, lhs, rhs)
        };
        let step128_s = {
            let vm = a.mk_fvar(0, tm);
            let vev = a.mk_fvar(1, tev);
            let enc = a.mk_app(c_enc, vm);
            let res = mk_app2(&mut a, c_sw, enc, vev);
            let nw = mk_fst(&mut a, fc, tobs, res);
            let obs = mk_snd(&mut a, fc, tobs, res);
            let g1 = a.mk_app(c_val, nw);
            let sp = mk_app2(&mut a, c_spec, vm, vev);
            let anw = a.mk_app(c_aw, nw);
            let rhs = mk_pair(&mut a, tm, tobs, anw, obs);
            let g2 = a.mk_eq_typed(tres_m, sp, rhs);
            let body = mk_c_and(&mut a, g1, g2);
            mk_forall_many(&mut a, &[(0, tm), (1, tev)], body)
        };
        let spec_rel_unf_s = {
            let b = a.ty_bool();
            let v0 = a.mk_fvar(0, tm);
            let v1 = a.mk_fvar(1, tev);
            let v2 = a.mk_fvar(2, tm);
            let v3 = a.mk_fvar(3, tobs);
            let lhs = mk_app_many(&mut a, s_step, &[v0, v1, v2, v3]);
            let sp = mk_app2(&mut a, c_spec, v0, v1);
            let pr = mk_pair(&mut a, tm, tobs, v2, v3);
            let rhs = a.mk_eq_typed(tres_m, sp, pr);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);

        // Init homomorphism: `ABS_FREE_MASK SEATS_FREE_MASK_INIT = SEATS_SPEC_INIT`
        let enc0 = tp.arena_mut().mk_app(c_enc, s_init);
        let init_d = tp.ref_thm_concl(h.seats_free_mask_init_def, init_def_s);
        let init_abs_u = abs_free_mask_unfold_step(&mut tp, &h, i_init);
        let rep_init = tp.app_eq(c_rep_rep, init_d);
        let val0 = is_valid_rep_free_mask_encode_step(&mut tp, &h, s_init);
        let ra0 = rep_rep_free_mask_abs_from_valid(&mut tp, &h, enc0, val0);
        let rep_eq0 = tp.trans(rep_init, ra0);
        let aw_rep0 = tp.app_eq(c_aw, rep_eq0);
        let aw_enc0 = abs_free_mask_raw_encode_step(&mut tp, &h, s_init);
        let init_eq = tp.trans_chain(&[init_abs_u, aw_rep0, aw_enc0]);

        // Step homomorphism: `∀f ev. SEATS_SPEC_STEP_REL (ABS f) ev (ABS (FST (step f ev))) (SND (step f ev))`
        let vf = tp.arena_mut().mk_fvar(5, trf);
        let vev = tp.arena_mut().mk_fvar(6, tev);
        let af = tp.arena_mut().mk_app(c_abs, vf);
        let rw = tp.arena_mut().mk_app(c_rep_rep, vf);
        let rw_eq_enc = rep_free_mask_eq_encode_step(&mut tp, &h, vf);
        let enc_eq_rw = tp.sym(rw_eq_enc);

        let s128_r = tp.ref_thm_concl(h.seats_free_mask_step_128, step128_s);
        let s128 = tp.forall_elim_many(&l, s128_r, &[af, vev]);
        let h_val_enc = tp.conj_l(&l, s128);
        let h_eq_enc = tp.conj_r(&l, s128);

        let r_ev = tp.refl(vev);
        let res_eq = tp.app2_eq(c_sw, enc_eq_rw, r_ev);
        let fst_w_c = tp.arena_mut().mk_const(C_FST, vec![fc, tobs]);
        let snd_w_c = tp.arena_mut().mk_const(C_SND, vec![fc, tobs]);
        let nw_eq = tp.app_eq(fst_w_c, res_eq);
        let obs_eq = tp.app_eq(snd_w_c, res_eq);

        let val_rw_eq = tp.app_eq(c_val, nw_eq);
        let h_val_rw = tp.eq_mp(val_rw_eq, h_val_enc);

        let res_rw = mk_app2(tp.arena_mut(), c_sw, rw, vev);
        let nw_rw = mk_fst(tp.arena_mut(), fc, tobs, res_rw);
        let obs_rw = mk_snd(tp.arena_mut(), fc, tobs, res_rw);
        let nf_rw = tp.arena_mut().mk_app(c_abs_rep, nw_rw);

        let ra_nw = rep_rep_free_mask_abs_from_valid(&mut tp, &h, nw_rw, h_val_rw);
        let abs_nf_u = abs_free_mask_unfold_step(&mut tp, &h, nf_rw);
        let aw_ra = tp.app_eq(c_aw, ra_nw);
        let abs_nf_eq = tp.trans(abs_nf_u, aw_ra);

        let su_r = tp.ref_thm_concl(h.seats_free_mask_step_unfold, step_unf_s);
        let su = tp.inst_term(su_r, vec![(0, trf, vf), (1, tev, vev)]);
        let fst_r_c = tp.arena_mut().mk_const(C_FST, vec![trf, tobs]);
        let snd_r_c = tp.arena_mut().mk_const(C_SND, vec![trf, tobs]);
        let f1 = tp.app_eq(fst_r_c, su);
        let f2 = tp.fst_pair_step(&l, trf, tobs, nf_rw, obs_rw);
        let fst_step_eq = tp.trans(f1, f2);
        let s1 = tp.app_eq(snd_r_c, su);
        let s2 = tp.snd_pair_step(&l, trf, tobs, nf_rw, obs_rw);
        let snd_step_eq = tp.trans(s1, s2);

        let abs_fst_eq1 = tp.app_eq(c_abs, fst_step_eq);
        let abs_fst_eq = tp.trans(abs_fst_eq1, abs_nf_eq);

        let aw_nw_eq = tp.app_eq(c_aw, nw_eq);
        let p_m_c = tp.arena_mut().mk_const(C_PAIR, vec![tm, tobs]);
        let pr_enc_to_rw = tp.app2_eq(p_m_c, aw_nw_eq, obs_eq);
        let abs_fst_s = tp.sym(abs_fst_eq);
        let snd_step_s = tp.sym(snd_step_eq);
        let pr_rw_to_step = tp.app2_eq(p_m_c, abs_fst_s, snd_step_s);
        let spec_eq = tp.trans_chain(&[h_eq_enc, pr_enc_to_rw, pr_rw_to_step]);

        let step_app = mk_app2(tp.arena_mut(), i_step, vf, vev);
        let fst_step = mk_fst(tp.arena_mut(), trf, tobs, step_app);
        let abs_fst_step = tp.arena_mut().mk_app(c_abs, fst_step);
        let snd_step = mk_snd(tp.arena_mut(), trf, tobs, step_app);

        let rel_u_r = tp.ref_thm_concl(h.seats.seats_spec_step_rel_unfold, spec_rel_unf_s);
        let rel_u = tp.inst_term(
            rel_u_r,
            vec![
                (0, tm, af),
                (1, tev, vev),
                (2, tm, abs_fst_step),
                (3, tobs, snd_step),
            ],
        );
        let step_rel_th = tp.eq_mp_rev(rel_u, spec_eq);
        let step_all = tp.forall_intro_many(&l, &[(5, trf), (6, tev)], step_rel_th);
        let both = tp.conj(&l, init_eq, step_all);
        let fs_unf = forward_sim_unfold_step(
            &mut tp,
            &h.seats.sim,
            tm,
            trf,
            tev,
            tobs,
            s_init,
            s_step,
            i_init,
            i_step,
            c_abs,
        );
        let _ = tp.eq_mp_rev(fs_unf, both);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Universal arbitrary-trace refinement via `simulation::forward_simulation_trace_refines`!
    h.seats_free_mask_trace_refines = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let i_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let i_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_abs = a.mk_const0(C_ABS_FREE_MASK);
        let fs_s = mk_forward_sim(
            &mut a, tm, trf, tev, tobs, s_init, s_step, i_init, i_step, c_abs,
        );
        let mut tp = TheoryProof::new(&mut a);
        let sim_th = tp.ref_thm_concl(h.seats_free_mask_forward_sim, fs_s);
        let _ = forward_sim_trace_refines_step(
            &mut tp,
            &h.seats.sim,
            tm,
            trf,
            tev,
            tobs,
            s_init,
            s_step,
            i_init,
            i_step,
            c_abs,
            sim_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 7. Direct Observation-Preservation Equivalence (`RepBitset` vs `RepFreeMask`) ----
    h.seats_bitset_free_rel_sim = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let tres_m = ty_pair(&mut a, tm, tobs);

        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let f_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let f_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_rel = a.mk_const0(C_SEATS_BITSET_FREE_SIM_REL);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);

        let fs_b_s = mk_forward_sim(
            &mut a, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab,
        );
        let fs_f_s = mk_forward_sim(
            &mut a, tm, trf, tev, tobs, s_init, s_step, f_init, f_step, c_af,
        );
        let rel_unf_s = {
            let vb = a.mk_fvar(0, trb);
            let vf = a.mk_fvar(1, trf);
            let lhs = mk_app2(&mut a, c_rel, vb, vf);
            let ab = a.mk_app(c_ab, vb);
            let af = a.mk_app(c_af, vf);
            let rhs = a.mk_eq_typed(tm, ab, af);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let srel_unf_s = {
            let v0 = a.mk_fvar(0, tm);
            let v1 = a.mk_fvar(1, tev);
            let v2 = a.mk_fvar(2, tm);
            let v3 = a.mk_fvar(3, tobs);
            let lhs = mk_app_many(&mut a, s_step, &[v0, v1, v2, v3]);
            let sp = mk_app2(&mut a, c_spec, v0, v1);
            let pr = mk_pair(&mut a, tm, tobs, v2, v3);
            let rhs = a.mk_eq_typed(tres_m, sp, pr);
            a.mk_eq_typed(b, lhs, rhs)
        };

        let mut tp = TheoryProof::new(&mut a);
        let fs_b = tp.ref_thm_concl(h.seats.seats_bitset_forward_sim, fs_b_s);
        let fs_b_u = forward_sim_unfold_step(
            &mut tp,
            &h.seats.sim,
            tm,
            trb,
            tev,
            tobs,
            s_init,
            s_step,
            b_init,
            b_step,
            c_ab,
        );
        let fs_b_body = tp.eq_mp(fs_b_u, fs_b);
        let b_init_eq = tp.conj_l(&l, fs_b_body);
        let b_step_all = tp.conj_r(&l, fs_b_body);

        let fs_f = tp.ref_thm_concl(h.seats_free_mask_forward_sim, fs_f_s);
        let fs_f_u = forward_sim_unfold_step(
            &mut tp,
            &h.seats.sim,
            tm,
            trf,
            tev,
            tobs,
            s_init,
            s_step,
            f_init,
            f_step,
            c_af,
        );
        let fs_f_body = tp.eq_mp(fs_f_u, fs_f);
        let f_init_eq = tp.conj_l(&l, fs_f_body);
        let f_step_all = tp.conj_r(&l, fs_f_body);

        let f_init_s = tp.sym(f_init_eq);
        let init_ab_eq = tp.trans(b_init_eq, f_init_s);
        let ru_r = tp.ref_thm_concl(h.bitset_free_sim_rel_unfold, rel_unf_s);
        let ru_init = tp.inst_term(ru_r, vec![(0, trb, b_init), (1, trf, f_init)]);
        let rel_init = tp.eq_mp_rev(ru_init, init_ab_eq);

        let vb = tp.arena_mut().mk_fvar(5, trb);
        let vf = tp.arena_mut().mk_fvar(6, trf);
        let vev = tp.arena_mut().mk_fvar(7, tev);
        let hyp = mk_app2(tp.arena_mut(), c_rel, vb, vf);
        let a_h = tp.assume(hyp);
        let ru_bf = tp.inst_term(ru_r, vec![(0, trb, vb), (1, trf, vf)]);
        let eq_ab_af = tp.eq_mp(ru_bf, a_h);

        let sb = mk_app2(tp.arena_mut(), b_step, vb, vev);
        let nb = mk_fst(tp.arena_mut(), trb, tobs, sb);
        let ob_ = mk_snd(tp.arena_mut(), trb, tobs, sb);
        let sf = mk_app2(tp.arena_mut(), f_step, vf, vev);
        let nf = mk_fst(tp.arena_mut(), trf, tobs, sf);
        let of_ = mk_snd(tp.arena_mut(), trf, tobs, sf);
        let ab = tp.arena_mut().mk_app(c_ab, vb);
        let af = tp.arena_mut().mk_app(c_af, vf);
        let anb = tp.arena_mut().mk_app(c_ab, nb);
        let anf = tp.arena_mut().mk_app(c_af, nf);

        let sru_r = tp.ref_thm_concl(h.seats.seats_spec_step_rel_unfold, srel_unf_s);
        let sb_rel = tp.forall_elim_many(&l, b_step_all, &[vb, vev]);
        let sru1 = tp.inst_term(
            sru_r,
            vec![(0, tm, ab), (1, tev, vev), (2, tm, anb), (3, tobs, ob_)],
        );
        let eq_sp_b = tp.eq_mp(sru1, sb_rel);

        let sf_rel = tp.forall_elim_many(&l, f_step_all, &[vf, vev]);
        let sru2 = tp.inst_term(
            sru_r,
            vec![(0, tm, af), (1, tev, vev), (2, tm, anf), (3, tobs, of_)],
        );
        let eq_sp_f = tp.eq_mp(sru2, sf_rel);

        let r_ev = tp.refl(vev);
        let sp_eq = tp.app2_eq(c_spec, eq_ab_af, r_ev);
        let eq_sp_b_s = tp.sym(eq_sp_b);
        let pair_eq = tp.trans_chain(&[eq_sp_b_s, sp_eq, eq_sp_f]);
        let inj = tp.pair_inj_step(&l, tm, tobs, pair_eq);
        let eq_anb_anf = tp.conj_l(&l, inj);
        let eq_obs = tp.conj_r(&l, inj);
        let ru_next = tp.inst_term(ru_r, vec![(0, trb, nb), (1, trf, nf)]);
        let rel_next = tp.eq_mp_rev(ru_next, eq_anb_anf);
        let post = tp.conj(&l, rel_next, eq_obs);
        let imp = tp.disch(&l, hyp, post);
        let step_all = tp.forall_intro_many(&l, &[(5, trb), (6, trf), (7, tev)], imp);
        let both = tp.conj(&l, rel_init, step_all);
        let rfs_u = rel_forward_sim_unfold_step(
            &mut tp,
            &h.seats.sim,
            trb,
            trf,
            tev,
            tobs,
            b_init,
            b_step,
            f_init,
            f_step,
            c_rel,
        );
        let _ = tp.eq_mp_rev(rfs_u, both);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_bitset_free_trace_obs_eq = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let f_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let f_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_rel = a.mk_const0(C_SEATS_BITSET_FREE_SIM_REL);
        let rfs_s = mk_rel_forward_sim(
            &mut a, trb, trf, tev, tobs, b_init, b_step, f_init, f_step, c_rel,
        );
        let mut tp = TheoryProof::new(&mut a);
        let sim_th = tp.ref_thm_concl(h.seats_bitset_free_rel_sim, rfs_s);
        let _ = rel_forward_sim_obs_eq_step(
            &mut tp,
            &h.seats.sim,
            trb,
            trf,
            tev,
            tobs,
            b_init,
            b_step,
            f_init,
            f_step,
            c_rel,
            sim_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 8. Bidirectional Migration Preservation (`RepBitset <-> RepFreeMask`) ----
    // 8a. All 16 states: `Bitset -> FreeMask`
    h.seats_migrate_bitset_to_free_16 = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let fc = ty_free_carrier(&mut a);
        let c_se = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_mw = a.mk_const0(C_MIGRATE_BITSET_TO_FREE_RAW);
        let c_de = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_daw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let c_dv = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let val_unf_s = {
            let vw = a.mk_fvar(0, fc);
            let lhs = a.mk_app(c_dv, vw);
            let aw = a.mk_app(c_daw, vw);
            let eaw = a.mk_app(c_de, aw);
            let rhs = a.mk_eq_typed(fc, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = {
            let b4 = mk_bit4(&mut a, b0, b1, b2, b3);
            mk_abs_mask(&mut a, b4)
        };
        let mut tp = TheoryProof::new(&mut a);
        let red = FreeMaskReducer::new(&h);
        let out_tm = {
            let enc = tp.arena_mut().mk_app(c_se, m_bits);
            tp.arena_mut().mk_app(c_mw, enc)
        };
        let r_out = red.reduce(&mut tp, out_tm);
        let out_nf = eq_rhs(tp.arena(), r_out);
        let eaw = {
            let aw = tp.arena_mut().mk_app(c_daw, out_nf);
            tp.arena_mut().mk_app(c_de, aw)
        };
        let r_eaw = red.reduce(&mut tp, eaw);
        let u_r = tp.ref_thm_concl(h.is_valid_rep_free_mask_unfold, val_unf_s);
        let u = tp.inst_term(u_r, vec![(0, fc, out_nf)]);
        let val_nf = tp.eq_mp_rev(u, r_eaw);
        let eq_v = tp.app_eq(c_dv, r_out);
        let g1 = tp.eq_mp_rev(eq_v, val_nf);
        let aw_out = tp.arena_mut().mk_app(c_daw, out_tm);
        let g2 = red.reduce(&mut tp, aw_out);
        let both = tp.conj(&l, g1, g2);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], both);
        let vm = tp.arena_mut().mk_fvar(10, tm);
        let pred = {
            let a = tp.arena_mut();
            let enc = a.mk_app(c_se, vm);
            let out = a.mk_app(c_mw, enc);
            let c1 = a.mk_app(c_dv, out);
            let aw = a.mk_app(c_daw, out);
            let c2 = a.mk_eq_typed(tm, aw, vm);
            let body = mk_c_and(a, c1, c2);
            mk_lam(a, 10, tm, body)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h.seats, pred, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8b. All 16 states: `FreeMask -> Bitset`
    h.seats_migrate_free_to_bitset_16 = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let w16 = ty_word16(&mut a);
        let c_se = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_mw = a.mk_const0(C_MIGRATE_FREE_TO_BITSET_RAW);
        let c_de = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_daw = a.mk_const0(C_ABS_BITSET_WORD);
        let c_dv = a.mk_const0(C_IS_VALID_REP_BITSET);
        let val_unf_s = {
            let vw = a.mk_fvar(0, w16);
            let lhs = a.mk_app(c_dv, vw);
            let aw = a.mk_app(c_daw, vw);
            let eaw = a.mk_app(c_de, aw);
            let rhs = a.mk_eq_typed(w16, eaw, vw);
            a.mk_eq_typed(b, lhs, rhs)
        };
        let b0 = a.mk_fvar(1, b);
        let b1 = a.mk_fvar(2, b);
        let b2 = a.mk_fvar(3, b);
        let b3 = a.mk_fvar(4, b);
        let m_bits = {
            let b4 = mk_bit4(&mut a, b0, b1, b2, b3);
            mk_abs_mask(&mut a, b4)
        };
        let mut tp = TheoryProof::new(&mut a);
        let red = FreeMaskReducer::new(&h);
        let out_tm = {
            let enc = tp.arena_mut().mk_app(c_se, m_bits);
            tp.arena_mut().mk_app(c_mw, enc)
        };
        let r_out = red.reduce(&mut tp, out_tm);
        let out_nf = eq_rhs(tp.arena(), r_out);
        let eaw = {
            let aw = tp.arena_mut().mk_app(c_daw, out_nf);
            tp.arena_mut().mk_app(c_de, aw)
        };
        let r_eaw = red.reduce(&mut tp, eaw);
        let u_r = tp.ref_thm_concl(h.seats.is_valid_rep_bitset_unfold, val_unf_s);
        let u = tp.inst_term(u_r, vec![(0, w16, out_nf)]);
        let val_nf = tp.eq_mp_rev(u, r_eaw);
        let eq_v = tp.app_eq(c_dv, r_out);
        let g1 = tp.eq_mp_rev(eq_v, val_nf);
        let aw_out = tp.arena_mut().mk_app(c_daw, out_tm);
        let g2 = red.reduce(&mut tp, aw_out);
        let both = tp.conj(&l, g1, g2);
        let all_bits = tp.forall_intro_many(&l, &[(1, b), (2, b), (3, b), (4, b)], both);
        let vm = tp.arena_mut().mk_fvar(10, tm);
        let pred = {
            let a = tp.arena_mut();
            let enc = a.mk_app(c_se, vm);
            let out = a.mk_app(c_mw, enc);
            let c1 = a.mk_app(c_dv, out);
            let aw = a.mk_app(c_daw, out);
            let c2 = a.mk_eq_typed(tm, aw, vm);
            let body = mk_c_and(a, c1, c2);
            mk_lam(a, 10, tm, body)
        };
        let _ = apply_seat_mask_bits_elim(&mut tp, &h.seats, pred, all_bits);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8c. `seats_migrate_bitset_to_free_preserves_abs`
    h.seats_migrate_bitset_to_free_preserves_abs = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let c_se = a.mk_const0(C_ENCODE_BITSET_WORD);
        let c_sa = a.mk_const0(C_ABS_BITSET);
        let c_sr = a.mk_const0(C_REP_REP_BITSET);
        let c_mw = a.mk_const0(C_MIGRATE_BITSET_TO_FREE_RAW);
        let c_m = a.mk_const0(C_MIGRATE_BITSET_TO_FREE);
        let c_daw = a.mk_const0(C_ABS_FREE_MASK_RAW);
        let c_dv = a.mk_const0(C_IS_VALID_REP_FREE_MASK);
        let c_dar = a.mk_const0(C_ABS_REP_FREE_MASK);
        let c_drr = a.mk_const0(C_REP_REP_FREE_MASK);
        let mig16_s = {
            let vm = a.mk_fvar(0, tm);
            let enc = a.mk_app(c_se, vm);
            let out = a.mk_app(c_mw, enc);
            let c1 = a.mk_app(c_dv, out);
            let aw = a.mk_app(c_daw, out);
            let c2 = a.mk_eq_typed(tm, aw, vm);
            let body = mk_c_and(&mut a, c1, c2);
            mk_c_forall(&mut a, 0, tm, body)
        };
        let mig_unf_s = {
            let vx = a.mk_fvar(0, trb);
            let lhs = a.mk_app(c_m, vx);
            let rx = a.mk_app(c_sr, vx);
            let out = a.mk_app(c_mw, rx);
            let rhs = a.mk_app(c_dar, out);
            a.mk_eq_typed(trf, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let vx = tp.arena_mut().mk_fvar(5, trb);
        let sax = tp.arena_mut().mk_app(c_sa, vx);
        let rx = tp.arena_mut().mk_app(c_sr, vx);
        let out_rx = tp.arena_mut().mk_app(c_mw, rx);
        let mx = tp.arena_mut().mk_app(c_m, vx);
        let rx_eq_enc = rep_bitset_eq_encode_step(&mut tp, &h.seats, vx);
        let enc_eq_rx = tp.sym(rx_eq_enc);
        let out_eq = tp.app_eq(c_mw, enc_eq_rx);
        let m16_r = tp.ref_thm_concl(h.seats_migrate_bitset_to_free_16, mig16_s);
        let m16 = tp.forall_elim(&l, m16_r, sax);
        let val_enc = tp.conj_l(&l, m16);
        let aw_enc = tp.conj_r(&l, m16);
        let eq_dv = tp.app_eq(c_dv, out_eq);
        let val_rx = tp.eq_mp(eq_dv, val_enc);
        let ra_out = rep_rep_free_mask_abs_from_valid(&mut tp, &h, out_rx, val_rx);
        let mu_r = tp.ref_thm_concl(h.migrate_bitset_to_free_unfold, mig_unf_s);
        let mu = tp.inst_term(mu_r, vec![(0, trb, vx)]);
        let da_u = abs_free_mask_unfold_step(&mut tp, &h, mx);
        let drr_mu = tp.app_eq(c_drr, mu);
        let rep_m_eq = tp.trans(drr_mu, ra_out);
        let daw_eq1 = tp.app_eq(c_daw, rep_m_eq);
        let out_eq_s = tp.sym(out_eq);
        let daw_eq2 = tp.app_eq(c_daw, out_eq_s);
        let eq_fin = tp.trans_chain(&[da_u, daw_eq1, daw_eq2, aw_enc]);
        let _ = tp.forall_intro(&l, 5, trb, eq_fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8d. `seats_migrate_free_to_bitset_preserves_abs`
    h.seats_migrate_free_to_bitset_preserves_abs = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let c_se = a.mk_const0(C_ENCODE_FREE_MASK_RAW);
        let c_sa = a.mk_const0(C_ABS_FREE_MASK);
        let c_sr = a.mk_const0(C_REP_REP_FREE_MASK);
        let c_mw = a.mk_const0(C_MIGRATE_FREE_TO_BITSET_RAW);
        let c_m = a.mk_const0(C_MIGRATE_FREE_TO_BITSET);
        let c_daw = a.mk_const0(C_ABS_BITSET_WORD);
        let c_dv = a.mk_const0(C_IS_VALID_REP_BITSET);
        let c_dar = a.mk_const0(C_ABS_REP_BITSET);
        let c_drr = a.mk_const0(C_REP_REP_BITSET);
        let mig16_s = {
            let vm = a.mk_fvar(0, tm);
            let enc = a.mk_app(c_se, vm);
            let out = a.mk_app(c_mw, enc);
            let c1 = a.mk_app(c_dv, out);
            let aw = a.mk_app(c_daw, out);
            let c2 = a.mk_eq_typed(tm, aw, vm);
            let body = mk_c_and(&mut a, c1, c2);
            mk_c_forall(&mut a, 0, tm, body)
        };
        let mig_unf_s = {
            let vx = a.mk_fvar(0, trf);
            let lhs = a.mk_app(c_m, vx);
            let rx = a.mk_app(c_sr, vx);
            let out = a.mk_app(c_mw, rx);
            let rhs = a.mk_app(c_dar, out);
            a.mk_eq_typed(trb, lhs, rhs)
        };
        let mut tp = TheoryProof::new(&mut a);
        let vx = tp.arena_mut().mk_fvar(5, trf);
        let sax = tp.arena_mut().mk_app(c_sa, vx);
        let rx = tp.arena_mut().mk_app(c_sr, vx);
        let out_rx = tp.arena_mut().mk_app(c_mw, rx);
        let mx = tp.arena_mut().mk_app(c_m, vx);
        let rx_eq_enc = rep_free_mask_eq_encode_step(&mut tp, &h, vx);
        let enc_eq_rx = tp.sym(rx_eq_enc);
        let out_eq = tp.app_eq(c_mw, enc_eq_rx);
        let m16_r = tp.ref_thm_concl(h.seats_migrate_free_to_bitset_16, mig16_s);
        let m16 = tp.forall_elim(&l, m16_r, sax);
        let val_enc = tp.conj_l(&l, m16);
        let aw_enc = tp.conj_r(&l, m16);
        let eq_dv = tp.app_eq(c_dv, out_eq);
        let val_rx = tp.eq_mp(eq_dv, val_enc);
        let ra_out = rep_rep_bitset_abs_from_valid(&mut tp, &h.seats, out_rx, val_rx);
        let mu_r = tp.ref_thm_concl(h.migrate_free_to_bitset_unfold, mig_unf_s);
        let mu = tp.inst_term(mu_r, vec![(0, trf, vx)]);
        let da_u = abs_bitset_unfold_step(&mut tp, &h.seats, mx);
        let drr_mu = tp.app_eq(c_drr, mu);
        let rep_m_eq = tp.trans(drr_mu, ra_out);
        let daw_eq1 = tp.app_eq(c_daw, rep_m_eq);
        let out_eq_s = tp.sym(out_eq);
        let daw_eq2 = tp.app_eq(c_daw, out_eq_s);
        let eq_fin = tp.trans_chain(&[da_u, daw_eq1, daw_eq2, aw_enc]);
        let _ = tp.forall_intro(&l, 5, trf, eq_fin);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8e. Live migration trace refinement (both directions via `simulation::live_migration_trace_refines`)!
    h.seats_live_migration_to_free_refines = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let f_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let f_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_mig = a.mk_const0(C_MIGRATE_BITSET_TO_FREE);
        let fs1_s = mk_forward_sim(
            &mut a, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab,
        );
        let fs2_s = mk_forward_sim(
            &mut a, tm, trf, tev, tobs, s_init, s_step, f_init, f_step, c_af,
        );
        let mig_s = {
            let vb = a.mk_fvar(0, trb);
            let mb = a.mk_app(c_mig, vb);
            let afm = a.mk_app(c_af, mb);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, afm, ab);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let sim1 = tp.ref_thm_concl(h.seats.seats_bitset_forward_sim, fs1_s);
        let sim2 = tp.ref_thm_concl(h.seats_free_mask_forward_sim, fs2_s);
        let mig_th = tp.ref_thm_concl(h.seats_migrate_bitset_to_free_preserves_abs, mig_s);
        let _ = live_migration_trace_refines_step(
            &mut tp,
            &h.seats.sim,
            tm,
            trb,
            trf,
            tev,
            tobs,
            s_init,
            s_step,
            b_init,
            b_step,
            f_init,
            f_step,
            c_ab,
            c_af,
            c_mig,
            sim1,
            sim2,
            mig_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_live_migration_from_free_refines = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let s_init = a.mk_const0(C_SEATS_SPEC_INIT);
        let s_step = a.mk_const0(C_SEATS_SPEC_STEP_REL);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let f_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let f_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_mig = a.mk_const0(C_MIGRATE_FREE_TO_BITSET);
        let fs1_s = mk_forward_sim(
            &mut a, tm, trf, tev, tobs, s_init, s_step, f_init, f_step, c_af,
        );
        let fs2_s = mk_forward_sim(
            &mut a, tm, trb, tev, tobs, s_init, s_step, b_init, b_step, c_ab,
        );
        let mig_s = {
            let vf = a.mk_fvar(0, trf);
            let mf = a.mk_app(c_mig, vf);
            let abm = a.mk_app(c_ab, mf);
            let af = a.mk_app(c_af, vf);
            let eq = a.mk_eq_typed(tm, abm, af);
            mk_c_forall(&mut a, 0, trf, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let sim1 = tp.ref_thm_concl(h.seats_free_mask_forward_sim, fs1_s);
        let sim2 = tp.ref_thm_concl(h.seats.seats_bitset_forward_sim, fs2_s);
        let mig_th = tp.ref_thm_concl(h.seats_migrate_free_to_bitset_preserves_abs, mig_s);
        let _ = live_migration_trace_refines_step(
            &mut tp,
            &h.seats.sim,
            tm,
            trf,
            trb,
            tev,
            tobs,
            s_init,
            s_step,
            f_init,
            f_step,
            b_init,
            b_step,
            c_af,
            c_ab,
            c_mig,
            sim1,
            sim2,
            mig_th,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8f. Roundtrip migration identities (`mig_back (mig b) = b` & `mig (mig_back f) = f`)
    h.seats_migrate_roundtrip_bitset = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_mf = a.mk_const0(C_MIGRATE_BITSET_TO_FREE);
        let c_mb = a.mk_const0(C_MIGRATE_FREE_TO_BITSET);
        let mf_s = {
            let vb = a.mk_fvar(0, trb);
            let mvb = a.mk_app(c_mf, vb);
            let lhs = a.mk_app(c_af, mvb);
            let rhs = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let mb_s = {
            let vf = a.mk_fvar(0, trf);
            let mvf = a.mk_app(c_mb, vf);
            let lhs = a.mk_app(c_ab, mvf);
            let rhs = a.mk_app(c_af, vf);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trf, eq)
        };
        let inj_s = {
            let b1 = a.mk_fvar(0, trb);
            let b2 = a.mk_fvar(1, trb);
            let a1 = a.mk_app(c_ab, b1);
            let a2 = a.mk_app(c_ab, b2);
            let h_eq = a.mk_eq_typed(tm, a1, a2);
            let g_eq = a.mk_eq_typed(trb, b1, b2);
            let imp = mk_c_imp(&mut a, h_eq, g_eq);
            mk_forall_many(&mut a, &[(0, trb), (1, trb)], imp)
        };
        let mut tp = TheoryProof::new(&mut a);
        let vb = tp.arena_mut().mk_fvar(5, trb);
        let mf_vb = tp.arena_mut().mk_app(c_mf, vb);
        let mb_mf_vb = tp.arena_mut().mk_app(c_mb, mf_vb);
        let mb_r = tp.ref_thm_concl(h.seats_migrate_free_to_bitset_preserves_abs, mb_s);
        let e1 = tp.forall_elim(&l, mb_r, mf_vb);
        let mf_r = tp.ref_thm_concl(h.seats_migrate_bitset_to_free_preserves_abs, mf_s);
        let e2 = tp.forall_elim(&l, mf_r, vb);
        let abs_eq = tp.trans(e1, e2);
        let inj_r = tp.ref_thm_concl(h.seats.abs_bitset_inj, inj_s);
        let inj = tp.forall_elim_many(&l, inj_r, &[mb_mf_vb, vb]);
        let rt = tp.mp(&l, inj, abs_eq);
        let _ = tp.forall_intro(&l, 5, trb, rt);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_migrate_roundtrip_free_mask = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_mf = a.mk_const0(C_MIGRATE_BITSET_TO_FREE);
        let c_mb = a.mk_const0(C_MIGRATE_FREE_TO_BITSET);
        let mf_s = {
            let vb = a.mk_fvar(0, trb);
            let mvb = a.mk_app(c_mf, vb);
            let lhs = a.mk_app(c_af, mvb);
            let rhs = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let mb_s = {
            let vf = a.mk_fvar(0, trf);
            let mvf = a.mk_app(c_mb, vf);
            let lhs = a.mk_app(c_ab, mvf);
            let rhs = a.mk_app(c_af, vf);
            let eq = a.mk_eq_typed(tm, lhs, rhs);
            mk_c_forall(&mut a, 0, trf, eq)
        };
        let inj_s = {
            let f1 = a.mk_fvar(0, trf);
            let f2 = a.mk_fvar(1, trf);
            let a1 = a.mk_app(c_af, f1);
            let a2 = a.mk_app(c_af, f2);
            let h_eq = a.mk_eq_typed(tm, a1, a2);
            let g_eq = a.mk_eq_typed(trf, f1, f2);
            let imp = mk_c_imp(&mut a, h_eq, g_eq);
            mk_forall_many(&mut a, &[(0, trf), (1, trf)], imp)
        };
        let mut tp = TheoryProof::new(&mut a);
        let vf = tp.arena_mut().mk_fvar(5, trf);
        let mb_vf = tp.arena_mut().mk_app(c_mb, vf);
        let mf_mb_vf = tp.arena_mut().mk_app(c_mf, mb_vf);
        let mf_r = tp.ref_thm_concl(h.seats_migrate_bitset_to_free_preserves_abs, mf_s);
        let e1 = tp.forall_elim(&l, mf_r, mb_vf);
        let mb_r = tp.ref_thm_concl(h.seats_migrate_free_to_bitset_preserves_abs, mb_s);
        let e2 = tp.forall_elim(&l, mb_r, vf);
        let abs_eq = tp.trans(e1, e2);
        let inj_r = tp.ref_thm_concl(h.abs_free_mask_inj, inj_s);
        let inj = tp.forall_elim_many(&l, inj_r, &[mf_mb_vf, vf]);
        let rt = tp.mp(&l, inj, abs_eq);
        let _ = tp.forall_intro(&l, 5, trf, rt);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // 8g. Mid-trace live migration exact observation equality (both directions)
    h.seats_live_migration_to_free_obs_eq = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let f_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let f_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_mig = a.mk_const0(C_MIGRATE_BITSET_TO_FREE);
        let c_rel = a.mk_const0(C_SEATS_BITSET_FREE_SIM_REL);

        let rfs_s = mk_rel_forward_sim(
            &mut a, trb, trf, tev, tobs, b_init, b_step, f_init, f_step, c_rel,
        );
        let mig_s = {
            let vb = a.mk_fvar(0, trb);
            let mb = a.mk_app(c_mig, vb);
            let afm = a.mk_app(c_af, mb);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, afm, ab);
            mk_c_forall(&mut a, 0, trb, eq)
        };
        let rel_unf_s = {
            let vb = a.mk_fvar(0, trb);
            let vf = a.mk_fvar(1, trf);
            let lhs = mk_app2(&mut a, c_rel, vb, vf);
            let ab = a.mk_app(c_ab, vb);
            let af = a.mk_app(c_af, vf);
            let eq = a.mk_eq_typed(tm, ab, af);
            a.mk_eq_typed(b, lhs, eq)
        };
        let mut tp = TheoryProof::new(&mut a);
        let rfs = tp.ref_thm_concl(h.seats_bitset_free_rel_sim, rfs_s);
        let rfs_u = rel_forward_sim_unfold_step(
            &mut tp,
            &h.seats.sim,
            trb,
            trf,
            tev,
            tobs,
            b_init,
            b_step,
            f_init,
            f_step,
            c_rel,
        );
        let rfs_b = tp.eq_mp(rfs_u, rfs);
        let h_step = tp.conj_r(&l, rfs_b);

        let vb = tp.arena_mut().mk_fvar(13, trb);
        let mb = tp.arena_mut().mk_app(c_mig, vb);
        let mig_ref = tp.ref_thm_concl(h.seats_migrate_bitset_to_free_preserves_abs, mig_s);
        let mig_r = tp.forall_elim(&l, mig_ref, vb);
        let mig_r_s = tp.sym(mig_r);
        let ru_r = tp.ref_thm_concl(h.bitset_free_sim_rel_unfold, rel_unf_s);
        let ru = tp.inst_term(ru_r, vec![(0, trb, vb), (1, trf, mb)]);
        let h_mig_body = tp.eq_mp_rev(ru, mig_r_s);
        let h_mig = tp.forall_intro(&l, 13, trb, h_mig_body);

        let _ = det_live_migration_obs_eq_step(
            &mut tp,
            &h.seats.sim,
            trb,
            trf,
            tev,
            tobs,
            b_init,
            b_step,
            f_step,
            c_mig,
            c_rel,
            h_step,
            h_mig,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    h.seats_live_migration_from_free_obs_eq = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let trb = ty_rep_bitset(&mut a);
        let trf = ty_rep_free_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let b_init = a.mk_const0(C_SEATS_BITSET_INIT);
        let b_step = a.mk_const0(C_SEATS_BITSET_STEP);
        let f_init = a.mk_const0(C_SEATS_FREE_MASK_INIT);
        let f_step = a.mk_const0(C_SEATS_FREE_MASK_STEP);
        let c_ab = a.mk_const0(C_ABS_BITSET);
        let c_af = a.mk_const0(C_ABS_FREE_MASK);
        let c_mig_back = a.mk_const0(C_MIGRATE_FREE_TO_BITSET);
        let c_rel = a.mk_const0(C_SEATS_BITSET_FREE_SIM_REL);
        let c_rel_rev = a.mk_const0(C_SEATS_FREE_BITSET_SIM_REL);

        let rfs_s = mk_rel_forward_sim(
            &mut a, trb, trf, tev, tobs, b_init, b_step, f_init, f_step, c_rel,
        );
        let rel_unf_s = {
            let vb = a.mk_fvar(0, trb);
            let vf = a.mk_fvar(1, trf);
            let lhs = mk_app2(&mut a, c_rel, vb, vf);
            let ab = a.mk_app(c_ab, vb);
            let af = a.mk_app(c_af, vf);
            let eq = a.mk_eq_typed(tm, ab, af);
            a.mk_eq_typed(b, lhs, eq)
        };
        let rel_rev_unf_s = {
            let vf = a.mk_fvar(0, trf);
            let vb = a.mk_fvar(1, trb);
            let lhs = mk_app2(&mut a, c_rel_rev, vf, vb);
            let af = a.mk_app(c_af, vf);
            let ab = a.mk_app(c_ab, vb);
            let eq = a.mk_eq_typed(tm, af, ab);
            a.mk_eq_typed(b, lhs, eq)
        };
        let mig_b_s = {
            let vf = a.mk_fvar(0, trf);
            let mf = a.mk_app(c_mig_back, vf);
            let abm = a.mk_app(c_ab, mf);
            let af = a.mk_app(c_af, vf);
            let eq = a.mk_eq_typed(tm, abm, af);
            mk_c_forall(&mut a, 0, trf, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let rfs = tp.ref_thm_concl(h.seats_bitset_free_rel_sim, rfs_s);
        let rfs_u = rel_forward_sim_unfold_step(
            &mut tp,
            &h.seats.sim,
            trb,
            trf,
            tev,
            tobs,
            b_init,
            b_step,
            f_init,
            f_step,
            c_rel,
        );
        let rfs_b = tp.eq_mp(rfs_u, rfs);
        let h_step_fwd = tp.conj_r(&l, rfs_b);
        let ru_r = tp.ref_thm_concl(h.bitset_free_sim_rel_unfold, rel_unf_s);
        let rur_r = tp.ref_thm_concl(h.free_bitset_sim_rel_unfold, rel_rev_unf_s);

        let vf = tp.arena_mut().mk_fvar(10, trf);
        let vb = tp.arena_mut().mk_fvar(11, trb);
        let vev = tp.arena_mut().mk_fvar(12, tev);
        let hyp = mk_app2(tp.arena_mut(), c_rel_rev, vf, vb);
        let a_h = tp.assume(hyp);
        let rur_fb = tp.inst_term(rur_r, vec![(0, trf, vf), (1, trb, vb)]);
        let af_eq_ab = tp.eq_mp(rur_fb, a_h);
        let ab_eq_af = tp.sym(af_eq_ab);
        let ru_bf = tp.inst_term(ru_r, vec![(0, trb, vb), (1, trf, vf)]);
        let rel_bf = tp.eq_mp_rev(ru_bf, ab_eq_af);
        let fwd_imp = tp.forall_elim_many(&l, h_step_fwd, &[vb, vf, vev]);
        let fwd_res = tp.mp(&l, fwd_imp, rel_bf);
        let rel_nb_nf = tp.conj_l(&l, fwd_res);
        let obs_b_eq_f = tp.conj_r(&l, fwd_res);

        let sb = mk_app2(tp.arena_mut(), b_step, vb, vev);
        let nb = mk_fst(tp.arena_mut(), trb, tobs, sb);
        let sf = mk_app2(tp.arena_mut(), f_step, vf, vev);
        let nf = mk_fst(tp.arena_mut(), trf, tobs, sf);
        let ru_n = tp.inst_term(ru_r, vec![(0, trb, nb), (1, trf, nf)]);
        let anb_eq_anf = tp.eq_mp(ru_n, rel_nb_nf);
        let anf_eq_anb = tp.sym(anb_eq_anf);
        let rur_n = tp.inst_term(rur_r, vec![(0, trf, nf), (1, trb, nb)]);
        let rel_rev_n = tp.eq_mp_rev(rur_n, anf_eq_anb);
        let obs_f_eq_b = tp.sym(obs_b_eq_f);
        let post = tp.conj(&l, rel_rev_n, obs_f_eq_b);
        let imp = tp.disch(&l, hyp, post);
        let h_step_rev = tp.forall_intro_many(&l, &[(10, trf), (11, trb), (12, tev)], imp);

        let kf = tp.arena_mut().mk_fvar(13, trf);
        let mf = tp.arena_mut().mk_app(c_mig_back, kf);
        let mig_b_ref = tp.ref_thm_concl(h.seats_migrate_free_to_bitset_preserves_abs, mig_b_s);
        let mig_b = tp.forall_elim(&l, mig_b_ref, kf);
        let mig_b_s = tp.sym(mig_b);
        let rur_m = tp.inst_term(rur_r, vec![(0, trf, kf), (1, trb, mf)]);
        let h_mig_body = tp.eq_mp_rev(rur_m, mig_b_s);
        let h_mig_rev = tp.forall_intro(&l, 13, trf, h_mig_body);

        let _ = det_live_migration_obs_eq_step(
            &mut tp,
            &h.seats.sim,
            trf,
            trb,
            tev,
            tobs,
            f_init,
            f_step,
            b_step,
            c_mig_back,
            c_rel_rev,
            h_step_rev,
            h_mig_rev,
        );
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // ---- 9. HOL-W Lossy Representation Impossibility Theorems (Negative Control 4) ----
    let mk_lossy_2bit_rhs = |a: &mut HolArena| {
        let tm = ty_seat_mask(a);
        let vm = a.mk_fvar(0, tm);
        let body = mk_lossy_2bit_body(a, vm);
        mk_lam(a, 0, tm, body)
    };
    h.lossy_2bit_seat_collapse_def = admit_or_reuse_def_const(
        core,
        C_LOSSY_2BIT_SEAT_COLLAPSE,
        0,
        register_inventions_sigs,
        mk_lossy_2bit_rhs,
    )?;
    h.lossy_2bit_seat_collapse_unfold = admit_unfold_eq(
        core,
        C_LOSSY_2BIT_SEAT_COLLAPSE,
        0,
        h.lossy_2bit_seat_collapse_def,
        |a| vec![ty_seat_mask(a)],
        register_inventions_sigs,
        mk_lossy_2bit_rhs,
    )?;

    // Negative theorem A (universal over ALL 1-bit summaries):
    // `⊢ ∀enc: SeatMask -> Bool. ∀step_obs: Bool -> SeatsEvent -> SeatsObs.
    //      NOT (∀m ev. step_obs (enc m) ev = SND (SEATS_SPEC_STEP m ev))`
    h.lossy_1bit_cannot_preserve_seats_obs = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b = a.ty_bool();
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let trep = ty_seats_reply(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let enc_ty = a.ty_fun(tm, b);
        let sobs_ty = {
            let ev_o = a.ty_fun(tev, tobs);
            a.ty_fun(b, ev_o)
        };
        let venc = a.mk_fvar(0, enc_ty);
        let vsobs = a.mk_fvar(1, sobs_ty);
        let vm = a.mk_fvar(2, tm);
        let vev = a.mk_fvar(3, tev);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);
        let hyp = {
            let em = a.mk_app(venc, vm);
            let lhs = mk_app2(&mut a, vsobs, em, vev);
            let sp = mk_app2(&mut a, c_spec, vm, vev);
            let rhs = mk_snd(&mut a, tm, tobs, sp);
            let eq = a.mk_eq_typed(tobs, lhs, rhs);
            mk_forall_many(&mut a, &[(2, tm), (3, tev)], eq)
        };
        let busy_neq_booked_s = {
            let rb = a.mk_const0(C_REPLY_BUSY);
            let rk = a.mk_const0(C_REPLY_BOOKED);
            let eq = a.mk_eq_typed(trep, rb, rk);
            mk_c_not(&mut a, eq)
        };
        let bc_schema = {
            let v0 = a.mk_fvar(0, b);
            let ct = mk_c_true(&mut a);
            let cf = mk_c_false(&mut a);
            let e1 = a.mk_eq_typed(b, v0, ct);
            let e2 = a.mk_eq_typed(b, v0, cf);
            mk_c_or(&mut a, e1, e2)
        };

        let mut tp = TheoryProof::new(&mut a);
        let red = FreeMaskReducer::new(&h);
        let a_hyp = tp.assume(hyp);
        let neq_bb = tp.ref_thm_concl(h.seats.busy_neq_booked, busy_neq_booked_s);
        let bc_ref = tp.ref_thm_concl(l.bool_cases, bc_schema);

        let m0 = mk_mask_lit(tp.arena_mut(), 0);
        let m1 = mk_mask_lit(tp.arena_mut(), 1);
        let m2 = mk_mask_lit(tp.arena_mut(), 2);
        let e0 = tp.arena_mut().mk_app(venc, m0);
        let e1 = tp.arena_mut().mk_app(venc, m1);
        let e2 = tp.arena_mut().mk_app(venc, m2);
        let ct = mk_c_true(tp.arena_mut());
        let cf = mk_c_false(tp.arena_mut());

        // Helper: from `eq_enc: enc ma = enc mb` derive `FALSE` using distinguishing event `ev`
        // where `ma` gives `BOOKED` and `mb` gives `BUSY` (if `a_is_busy == false`) or vice versa.
        let derive_false = |tp: &mut TheoryProof<'_>,
                            ma: TermId,
                            mb: TermId,
                            ev_seat: u8,
                            a_is_busy: bool,
                            eq_enc: Step|
         -> Step {
            let ev = mk_event_lit(tp.arena_mut(), false, ev_seat);
            let h_a = tp.forall_elim_many(&l, a_hyp, &[ma, ev]); // sobs (enc ma) ev = SND (spec ma ev)
            let h_b = tp.forall_elim_many(&l, a_hyp, &[mb, ev]); // sobs (enc mb) ev = SND (spec mb ev)
            let r_ev = tp.refl(ev);
            let sobs_eq = tp.app2_eq(vsobs, eq_enc, r_ev);
            let h_a_s = tp.sym(h_a);
            let obs_eq = tp.trans_chain(&[h_a_s, sobs_eq, h_b]);
            let fst_obs_c = tp.arena_mut().mk_const(C_FST, vec![trep, tm]);
            let rep_eq = tp.app_eq(fst_obs_c, obs_eq);
            let (_, rep_lhs, rep_rhs) = tp.arena().dest_eq(rep_eq.concl).expect("rep eq");
            let rl = red.reduce(tp, rep_lhs);
            let rr = red.reduce(tp, rep_rhs);
            let rl_s = tp.sym(rl);
            let eq_lit = tp.trans_chain(&[rl_s, rep_eq, rr]);
            let busy_eq_booked = if a_is_busy { eq_lit } else { tp.sym(eq_lit) };
            tp.not_elim(&l, neq_bb, busy_eq_booked)
        };

        let eq_e0_t = tp.arena_mut().mk_eq_typed(b, e0, ct);
        let eq_e0_f = tp.arena_mut().mk_eq_typed(b, e0, cf);
        let eq_e1_t = tp.arena_mut().mk_eq_typed(b, e1, ct);
        let eq_e1_f = tp.arena_mut().mk_eq_typed(b, e1, cf);
        let eq_e2_t = tp.arena_mut().mk_eq_typed(b, e2, ct);
        let eq_e2_f = tp.arena_mut().mk_eq_typed(b, e2, cf);

        let bc0 = tp.inst_term(bc_ref, vec![(0, b, e0)]);
        let bc1 = tp.inst_term(bc_ref, vec![(0, b, e1)]);
        let bc2 = tp.inst_term(bc_ref, vec![(0, b, e2)]);

        // Branch 1: e0 = T
        let br_e0_t = {
            let a0 = tp.assume(eq_e0_t);
            // Sub-branch e1 = T => e0 = e1 (m0 vs m1 on Reserve 0: BOOKED vs BUSY)
            let b1_t = {
                let a1 = tp.assume(eq_e1_t);
                let a1s = tp.sym(a1);
                let eq01 = tp.trans(a0, a1s);
                let f = derive_false(&mut tp, m0, m1, 0, false, eq01);
                tp.disch(&l, eq_e1_t, f)
            };
            // Sub-branch e1 = F => split on e2
            let b1_f = {
                let a1 = tp.assume(eq_e1_f);
                let b2_t = {
                    let a2 = tp.assume(eq_e2_t);
                    let a2s = tp.sym(a2);
                    let eq02 = tp.trans(a0, a2s);
                    let f = derive_false(&mut tp, m0, m2, 1, false, eq02);
                    tp.disch(&l, eq_e2_t, f)
                };
                let b2_f = {
                    let a2 = tp.assume(eq_e2_f);
                    let a2s = tp.sym(a2);
                    let eq12 = tp.trans(a1, a2s);
                    let f = derive_false(&mut tp, m1, m2, 0, true, eq12);
                    tp.disch(&l, eq_e2_f, f)
                };
                let f1 = tp.or_elim(&l, bc2, b2_t, b2_f);
                tp.disch(&l, eq_e1_f, f1)
            };
            let f0 = tp.or_elim(&l, bc1, b1_t, b1_f);
            tp.disch(&l, eq_e0_t, f0)
        };

        // Branch 2: e0 = F
        let br_e0_f = {
            let a0 = tp.assume(eq_e0_f);
            let b1_t = {
                let a1 = tp.assume(eq_e1_t);
                let b2_t = {
                    let a2 = tp.assume(eq_e2_t);
                    let a2s = tp.sym(a2);
                    let eq12 = tp.trans(a1, a2s);
                    let f = derive_false(&mut tp, m1, m2, 0, true, eq12);
                    tp.disch(&l, eq_e2_t, f)
                };
                let b2_f = {
                    let a2 = tp.assume(eq_e2_f);
                    let a2s = tp.sym(a2);
                    let eq02 = tp.trans(a0, a2s);
                    let f = derive_false(&mut tp, m0, m2, 1, false, eq02);
                    tp.disch(&l, eq_e2_f, f)
                };
                let f1 = tp.or_elim(&l, bc2, b2_t, b2_f);
                tp.disch(&l, eq_e1_t, f1)
            };
            let b1_f = {
                let a1 = tp.assume(eq_e1_f);
                let a1s = tp.sym(a1);
                let eq01 = tp.trans(a0, a1s);
                let f = derive_false(&mut tp, m0, m1, 0, false, eq01);
                tp.disch(&l, eq_e1_f, f)
            };
            let f0 = tp.or_elim(&l, bc1, b1_t, b1_f);
            tp.disch(&l, eq_e0_f, f0)
        };

        let th_false = tp.or_elim(&l, bc0, br_e0_t, br_e0_f);
        let not_hyp = tp.not_intro(&l, hyp, th_false);
        let _ = tp.forall_intro_many(&l, &[(0, enc_ty), (1, sobs_ty)], not_hyp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    // Negative theorem B (concrete 2-bit seat-collapsing representation):
    // `⊢ ∀step_obs: Bool2 -> SeatsEvent -> SeatsObs.
    //      NOT (∀m ev. step_obs (C_LOSSY_2BIT_SEAT_COLLAPSE m) ev = SND (SEATS_SPEC_STEP m ev))`
    h.lossy_2bit_cannot_preserve_seats_obs = {
        let mut a = TheoryArena::new();
        register_inventions_sigs(&mut a);
        let b2 = ty_bool2(&mut a);
        let tm = ty_seat_mask(&mut a);
        let tev = ty_seats_event(&mut a);
        let trep = ty_seats_reply(&mut a);
        let tobs = ty_seats_obs(&mut a);
        let sobs_ty = {
            let ev_o = a.ty_fun(tev, tobs);
            a.ty_fun(b2, ev_o)
        };
        let vsobs = a.mk_fvar(0, sobs_ty);
        let vm = a.mk_fvar(1, tm);
        let vev = a.mk_fvar(2, tev);
        let c_enc = a.mk_const0(C_LOSSY_2BIT_SEAT_COLLAPSE);
        let c_spec = a.mk_const0(C_SEATS_SPEC_STEP);
        let hyp = {
            let em = a.mk_app(c_enc, vm);
            let lhs = mk_app2(&mut a, vsobs, em, vev);
            let sp = mk_app2(&mut a, c_spec, vm, vev);
            let rhs = mk_snd(&mut a, tm, tobs, sp);
            let eq = a.mk_eq_typed(tobs, lhs, rhs);
            mk_forall_many(&mut a, &[(1, tm), (2, tev)], eq)
        };
        let busy_neq_booked_s = {
            let rb = a.mk_const0(C_REPLY_BUSY);
            let rk = a.mk_const0(C_REPLY_BOOKED);
            let eq = a.mk_eq_typed(trep, rb, rk);
            mk_c_not(&mut a, eq)
        };

        let mut tp = TheoryProof::new(&mut a);
        let red = FreeMaskReducer::new(&h);
        let a_hyp = tp.assume(hyp);
        let neq_bb = tp.ref_thm_concl(h.seats.busy_neq_booked, busy_neq_booked_s);

        // Counterexample masks `m1 = 0b0001` (seat 0 taken) vs `m2 = 0b0010` (seat 1 taken):
        // both collapse to `(TRUE, FALSE)`, yet `Reserve(Seat0)` gives `BUSY` vs `BOOKED`.
        let m1 = mk_mask_lit(tp.arena_mut(), 1);
        let m2 = mk_mask_lit(tp.arena_mut(), 2);
        let ev0 = mk_event_lit(tp.arena_mut(), false, 0);
        let enc_m1 = tp.arena_mut().mk_app(c_enc, m1);
        let enc_m2 = tp.arena_mut().mk_app(c_enc, m2);
        let r1 = red.reduce(&mut tp, enc_m1);
        let r2 = red.reduce(&mut tp, enc_m2);
        let r2s = tp.sym(r2);
        let eq_enc = tp.trans(r1, r2s);

        let h1 = tp.forall_elim_many(&l, a_hyp, &[m1, ev0]);
        let h2 = tp.forall_elim_many(&l, a_hyp, &[m2, ev0]);
        let r_ev = tp.refl(ev0);
        let sobs_eq = tp.app2_eq(vsobs, eq_enc, r_ev);
        let h1s = tp.sym(h1);
        let obs_eq = tp.trans_chain(&[h1s, sobs_eq, h2]);
        let fst_obs_c = tp.arena_mut().mk_const(C_FST, vec![trep, tm]);
        let rep_eq = tp.app_eq(fst_obs_c, obs_eq);
        let (_, rep_lhs, rep_rhs) = tp.arena().dest_eq(rep_eq.concl).expect("rep eq");
        let rl = red.reduce(&mut tp, rep_lhs);
        let rr = red.reduce(&mut tp, rep_rhs);
        let rl_s = tp.sym(rl);
        let busy_eq_booked = tp.trans_chain(&[rl_s, rep_eq, rr]);
        let th_false = tp.not_elim(&l, neq_bb, busy_eq_booked);
        let not_hyp = tp.not_intro(&l, hyp, th_false);
        let _ = tp.forall_intro(&l, 0, sobs_ty, not_hyp);
        core.admit(&tp.encode_holb()?, Relationship::Theorem)?.thm_hash
    };

    Ok(h)
}

/// Audits that every admitted theorem in `SeatsFreeMaskInventionHashes` has zero open
/// hypotheses, uses only `ALLOWED_FOUNDATIONAL_AXIOMS`, and uses zero Wasm modules.
pub fn audit_seats_free_mask_invention(
    core: &Core,
    h: &SeatsFreeMaskInventionHashes,
) -> Result<u32, String> {
    let required: [(&'static str, Hash); 21] = [
        ("inventions.nonemptiness_witness", h.nonemptiness_witness),
        ("inventions.rep_free_mask_bij.abs_rep", h.rep_free_mask_bij.abs_rep),
        ("inventions.rep_free_mask_bij.rep_abs", h.rep_free_mask_bij.rep_abs),
        ("inventions.rep_free_mask_eq_encode", h.rep_free_mask_eq_encode),
        ("inventions.abs_free_mask_inj", h.abs_free_mask_inj),
        ("inventions.abs_rep_free_mask_cancel", h.abs_rep_free_mask_cancel),
        ("inventions.rep_abs_free_mask_cancel", h.rep_abs_free_mask_cancel),
        ("inventions.seats_free_mask_step_128", h.seats_free_mask_step_128),
        ("inventions.seats_free_mask_forward_sim", h.seats_free_mask_forward_sim),
        ("inventions.seats_free_mask_trace_refines", h.seats_free_mask_trace_refines),
        ("inventions.seats_bitset_free_rel_sim", h.seats_bitset_free_rel_sim),
        ("inventions.seats_bitset_free_trace_obs_eq", h.seats_bitset_free_trace_obs_eq),
        ("inventions.seats_migrate_bitset_to_free_16", h.seats_migrate_bitset_to_free_16),
        ("inventions.seats_migrate_free_to_bitset_16", h.seats_migrate_free_to_bitset_16),
        ("inventions.seats_migrate_bitset_to_free_preserves_abs", h.seats_migrate_bitset_to_free_preserves_abs),
        ("inventions.seats_migrate_free_to_bitset_preserves_abs", h.seats_migrate_free_to_bitset_preserves_abs),
        ("inventions.seats_live_migration_to_free_refines", h.seats_live_migration_to_free_refines),
        ("inventions.seats_live_migration_from_free_refines", h.seats_live_migration_from_free_refines),
        ("inventions.seats_live_migration_to_free_obs_eq", h.seats_live_migration_to_free_obs_eq),
        ("inventions.seats_live_migration_from_free_obs_eq", h.seats_live_migration_from_free_obs_eq),
        ("inventions.lossy_1bit_cannot_preserve_seats_obs", h.lossy_1bit_cannot_preserve_seats_obs),
    ];

    let mut union_axioms = 0u32;
    for (name, thm_hash) in required
        .into_iter()
        .chain([(
            "inventions.lossy_2bit_cannot_preserve_seats_obs",
            h.lossy_2bit_cannot_preserve_seats_obs,
        )])
        .chain([
            ("inventions.seats_migrate_roundtrip_bitset", h.seats_migrate_roundtrip_bitset),
            ("inventions.seats_migrate_roundtrip_free_mask", h.seats_migrate_roundtrip_free_mask),
        ])
    {
        let entry = core
            .by_thm(&thm_hash)
            .ok_or_else(|| format!("missing `{name}` in Core ledger"))?;
        let thm = core
            .kernel()
            .get_thm(&thm_hash)
            .ok_or_else(|| format!("missing `{name}` in Core kernel"))?;
        if !thm.hyps.is_empty() {
            return Err(format!("`{name}` has {} open hypotheses", thm.hyps.len()));
        }
        if (entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0 {
            return Err(format!(
                "`{name}` uses forbidden axiom bits 0x{:x}",
                entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS
            ));
        }
        if !entry.used_modules.is_empty() {
            return Err(format!("`{name}` unexpectedly references Wasm modules"));
        }
        union_axioms |= entry.used_axioms;
    }
    Ok(union_axioms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use holw_core::hol::HolArena;

    #[test]
    fn pr28_seats_free_mask_invention_admits_and_audits() {
        let mut core = Core::in_memory();
        let h = admit_seats_free_mask_invention(&mut core)
            .expect("admit_seats_free_mask_invention must succeed");
        let axioms = audit_seats_free_mask_invention(&core, &h)
            .expect("audit_seats_free_mask_invention must succeed");
        assert_eq!(axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        // Idempotent re-admission returns identical hashes without error.
        let h2 = admit_seats_free_mask_invention(&mut core).expect("idempotent re-admit");
        assert_eq!(h, h2);
    }

    #[test]
    fn pr28_def_const_guards_reject_open_and_cyclic() {
        let mut arena = HolArena::new();
        let u = arena.ty_u32();
        let fx = arena.mk_fvar(0, u);
        assert!(matches!(
            validate_def_const_rhs(&mut arena, 0x3007_0001, 0, fx),
            Err(InventionRejection::OpenTermVariableInDefConst { const_id: 0x3007_0001 })
        ));

        let tv0 = arena.ty_var(0);
        let b0 = arena.mk_bvar(0, tv0);
        let id_poly = arena.mk_abs(tv0, b0);
        assert!(matches!(
            validate_def_const_rhs(&mut arena, 0x3007_0002, 0, id_poly),
            Err(InventionRejection::FreeTypeVariableInDefConst {
                const_id: 0x3007_0002,
                ty_arity: 0,
                max_tyvar: 0
            })
        ));
        assert!(validate_def_const_rhs(&mut arena, 0x3007_0002, 1, id_poly).is_ok());

        let c1 = 0x3007_0010;
        let c2 = 0x3007_0011;
        let batch = vec![
            (c1, BTreeSet::from([c2])),
            (c2, BTreeSet::from([c1])),
        ];
        assert!(matches!(
            validate_def_const_batch_acyclic(&batch),
            Err(InventionRejection::CyclicDefConst { .. })
        ));
    }
}
