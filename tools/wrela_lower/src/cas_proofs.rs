use std::fmt;

use archive_prelude::admit_prelude;
use archive_provers::{
    expected_io_table_spec_thm_hash, expected_or_def_thm_hash, expected_seats_shared_spec_thm_hash,
    prove_io_table_spec_def, prove_or_def, prove_seats_shared_spec_def, ConstDefProof,
};
use holw_core::core::{Core, CoreError};
use holw_core::hol::HolError;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::Hash;
use wrela_ir::{DeploySpec, MachineIr};

pub use archive_provers::{
    prove_io_table_implements, prove_io_table_resource_bound, prove_seats_refines,
    prove_shared_seats_spec, SeatsSpecHashes, C_SEATS_BITSET_SPEC, C_SEATS_MIGRATE_BACK_SPEC,
    C_SEATS_MIGRATE_SPEC, C_SEATS_REF_SPEC, C_SEATS_SPEC, C_WRELA_OR,
};

use crate::abi::{all_128_cases, all_16_migration_cases, SeatsPlanKind};
use crate::seats_wasm::{
    lower_seats_bitset, lower_seats_migrate_bitset_to_ref, lower_seats_migrate_ref_to_bitset,
    lower_seats_reference, CompiledMigration, CompiledPlan,
};
use crate::verify::{
    check_deploy_limits, verify_seats_migration_exhaustive, verify_seats_plan_exhaustive,
    MigrationVerificationReport, StepVerificationReport, VerifyError, DEFAULT_MIGRATE_FUEL,
    DEFAULT_STEP_FUEL,
};

#[derive(Debug)]
pub enum AdmitError {
    Verify(VerifyError),
    Core(CoreError),
    Hol(HolError),
    ForbiddenAxioms(u32),
}

impl fmt::Display for AdmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verify(e) => write!(f, "verification failed: {e}"),
            Self::Core(e) => write!(f, "core error: {e}"),
            Self::Hol(e) => write!(f, "hol error: {e:?}"),
            Self::ForbiddenAxioms(mask) => write!(f, "forbidden axiom bits: 0x{mask:x}"),
        }
    }
}

impl std::error::Error for AdmitError {}

impl From<VerifyError> for AdmitError {
    fn from(e: VerifyError) -> Self {
        Self::Verify(e)
    }
}

impl From<CoreError> for AdmitError {
    fn from(e: CoreError) -> Self {
        Self::Core(e)
    }
}

impl From<HolError> for AdmitError {
    fn from(e: HolError) -> Self {
        Self::Hol(e)
    }
}

#[derive(Debug, Clone)]
pub struct SeatsAdmissionReport {
    pub specs: SeatsSpecHashes,
    pub ref_plan: CompiledPlan,
    pub bitset_plan: CompiledPlan,
    pub migrate_ref_to_bitset: CompiledMigration,
    pub migrate_bitset_to_ref: CompiledMigration,
    pub ref_hash: Hash,
    pub bitset_hash: Hash,
    pub migrate_hash: Hash,
    pub migrate_back_hash: Hash,
    pub ref_verify: StepVerificationReport,
    pub bitset_verify: StepVerificationReport,
    pub migrate_verify: MigrationVerificationReport,
    pub migrate_back_verify: MigrationVerificationReport,
    pub ref_implements_thm: Hash,
    pub bitset_implements_thm: Hash,
    pub refines_thm: Hash,
    pub migrate_implements_thm: Hash,
    pub migrate_back_implements_thm: Hash,
    pub ref_resource_bound_thm: Hash,
    pub bitset_resource_bound_thm: Hash,
    pub migrate_resource_bound_thm: Hash,
    pub non_foundational_axioms: u32,
}

#[derive(Debug, Clone)]
pub struct SeatsBaselineAdmissionReport {
    pub specs: SeatsSpecHashes,
    pub ref_plan: CompiledPlan,
    pub ref_hash: Hash,
    pub ref_verify: StepVerificationReport,
    pub ref_implements_thm: Hash,
    pub ref_resource_bound_thm: Hash,
    pub non_foundational_axioms: u32,
}

fn admit_or_reuse_const_def(
    core: &mut Core,
    const_id: u32,
    expected_hash: impl FnOnce() -> Result<Hash, HolError>,
    build_proof: impl FnOnce() -> Result<ConstDefProof, HolError>,
) -> Result<Hash, AdmitError> {
    if core.kernel().arena().consts.contains_key(&const_id) {
        let expected = expected_hash()?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let def = build_proof()?;
    let entry = core.admit(&def.holb, Relationship::Theorem)?;
    Ok(entry.thm_hash)
}

pub fn admit_seats_specs(core: &mut Core, ir: &MachineIr) -> Result<SeatsSpecHashes, AdmitError> {
    let prelude = admit_prelude(core)?;
    let or_def = admit_or_reuse_const_def(
        core,
        C_WRELA_OR,
        expected_or_def_thm_hash,
        prove_or_def,
    )?;

    let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let bitset_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Bitset)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();
    let mig_back_cases: Vec<(u32, u32)> = all_16_migration_cases(false)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();

    let ref_spec = admit_or_reuse_const_def(
        core,
        C_SEATS_REF_SPEC,
        || expected_io_table_spec_thm_hash(C_SEATS_REF_SPEC, &ref_cases),
        || prove_io_table_spec_def(C_SEATS_REF_SPEC, &ref_cases),
    )?;
    let bitset_spec = admit_or_reuse_const_def(
        core,
        C_SEATS_BITSET_SPEC,
        || expected_io_table_spec_thm_hash(C_SEATS_BITSET_SPEC, &bitset_cases),
        || prove_io_table_spec_def(C_SEATS_BITSET_SPEC, &bitset_cases),
    )?;
    let shared_spec = admit_or_reuse_const_def(
        core,
        C_SEATS_SPEC,
        expected_seats_shared_spec_thm_hash,
        prove_seats_shared_spec_def,
    )?;
    let migrate_spec = admit_or_reuse_const_def(
        core,
        C_SEATS_MIGRATE_SPEC,
        || expected_io_table_spec_thm_hash(C_SEATS_MIGRATE_SPEC, &mig_cases),
        || prove_io_table_spec_def(C_SEATS_MIGRATE_SPEC, &mig_cases),
    )?;
    let migrate_back_spec = admit_or_reuse_const_def(
        core,
        C_SEATS_MIGRATE_BACK_SPEC,
        || expected_io_table_spec_thm_hash(C_SEATS_MIGRATE_BACK_SPEC, &mig_back_cases),
        || prove_io_table_spec_def(C_SEATS_MIGRATE_BACK_SPEC, &mig_back_cases),
    )?;

    Ok(SeatsSpecHashes {
        prelude,
        or_def,
        ref_spec,
        bitset_spec,
        shared_spec,
        migrate_spec,
        migrate_back_spec,
    })
}

/// Host admission path for baseline-only Seats deployment (e.g. when e-graph optimizer is disabled).
pub fn admit_seats_reference_baseline(
    core: &mut Core,
    ir: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<SeatsBaselineAdmissionReport, AdmitError> {
    let ref_plan = lower_seats_reference(ir).map_err(VerifyError::from)?;
    if let Some(d) = deploy {
        check_deploy_limits(d, ref_plan.code_size)?;
    }

    let ref_verify =
        verify_seats_plan_exhaustive(ir, SeatsPlanKind::Reference, &ref_plan.wasm, DEFAULT_STEP_FUEL)?;
    let specs = admit_seats_specs(core, ir)?;
    let ref_hash = core.put_wasm(&ref_plan.wasm)?;

    let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let ref_fuel = ref_verify.max_fuel;

    let ref_plan_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_REF_SPEC,
        specs.ref_spec,
        ref_hash,
        &ref_cases,
        ref_fuel,
    )?;
    let ref_plan_thm = core
        .admit(
            &ref_plan_holb,
            Relationship::Implements {
                spec_hash: specs.ref_spec,
                module_hash: ref_hash,
            },
        )?
        .thm_hash;

    let ref_shared_holb =
        prove_shared_seats_spec(&specs, ref_hash, ref_fuel, ref_plan_thm, true)?;
    let ref_implements_thm = core
        .admit(
            &ref_shared_holb,
            Relationship::Implements {
                spec_hash: specs.shared_spec,
                module_hash: ref_hash,
            },
        )?
        .thm_hash;

    let ref_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, ref_hash, &ref_cases, ref_fuel)?;
    let ref_resource_bound_thm = core
        .admit(
            &ref_rb_holb,
            Relationship::ResourceBound {
                module_hash: ref_hash,
                max_fuel: ref_fuel,
            },
        )?
        .thm_hash;

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }
    if bad_axioms != 0 {
        return Err(AdmitError::ForbiddenAxioms(bad_axioms));
    }

    Ok(SeatsBaselineAdmissionReport {
        specs,
        ref_plan,
        ref_hash,
        ref_verify,
        ref_implements_thm,
        ref_resource_bound_thm,
        non_foundational_axioms: bad_axioms,
    })
}

pub fn admit_seats_refinement_and_migration(
    core: &mut Core,
    ir: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<SeatsAdmissionReport, AdmitError> {
    let ref_plan = lower_seats_reference(ir).map_err(VerifyError::from)?;
    let bitset_plan = lower_seats_bitset(ir).map_err(VerifyError::from)?;
    let migrate_ref_to_bitset = lower_seats_migrate_ref_to_bitset().map_err(VerifyError::from)?;
    let migrate_bitset_to_ref = lower_seats_migrate_bitset_to_ref().map_err(VerifyError::from)?;

    if let Some(d) = deploy {
        check_deploy_limits(d, ref_plan.code_size)?;
        check_deploy_limits(d, bitset_plan.code_size)?;
        check_deploy_limits(d, migrate_ref_to_bitset.code_size)?;
    }

    let ref_verify =
        verify_seats_plan_exhaustive(ir, SeatsPlanKind::Reference, &ref_plan.wasm, DEFAULT_STEP_FUEL)?;
    let bitset_verify =
        verify_seats_plan_exhaustive(ir, SeatsPlanKind::Bitset, &bitset_plan.wasm, DEFAULT_STEP_FUEL)?;
    let migrate_verify =
        verify_seats_migration_exhaustive(&migrate_ref_to_bitset.wasm, true, DEFAULT_MIGRATE_FUEL)?;
    let migrate_back_verify =
        verify_seats_migration_exhaustive(&migrate_bitset_to_ref.wasm, false, DEFAULT_MIGRATE_FUEL)?;

    let specs = admit_seats_specs(core, ir)?;

    let ref_hash = core.put_wasm(&ref_plan.wasm)?;
    let bitset_hash = core.put_wasm(&bitset_plan.wasm)?;
    let migrate_hash = core.put_wasm(&migrate_ref_to_bitset.wasm)?;
    let migrate_back_hash = core.put_wasm(&migrate_bitset_to_ref.wasm)?;

    let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let bitset_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Bitset)
        .map_err(VerifyError::from)?
        .into_iter()
        .map(|c| (c.input_word, c.expected_output_word))
        .collect();
    let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();
    let mig_back_cases: Vec<(u32, u32)> = all_16_migration_cases(false)
        .into_iter()
        .map(|c| (c.input_rep, c.expected_output_rep))
        .collect();

    let ref_fuel = ref_verify.max_fuel;
    let bitset_fuel = bitset_verify.max_fuel;
    let mig_fuel = migrate_verify.max_fuel;
    let mig_back_fuel = migrate_back_verify.max_fuel;

    // 1. Plan-specific Implements proofs (128 cases each), produced by archive-provers.
    let ref_plan_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_REF_SPEC,
        specs.ref_spec,
        ref_hash,
        &ref_cases,
        ref_fuel,
    )?;
    let ref_plan_thm = core
        .admit(
            &ref_plan_holb,
            Relationship::Implements {
                spec_hash: specs.ref_spec,
                module_hash: ref_hash,
            },
        )?
        .thm_hash;

    let bitset_plan_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_BITSET_SPEC,
        specs.bitset_spec,
        bitset_hash,
        &bitset_cases,
        bitset_fuel,
    )?;
    let bitset_plan_thm = core
        .admit(
            &bitset_plan_holb,
            Relationship::Implements {
                spec_hash: specs.bitset_spec,
                module_hash: bitset_hash,
            },
        )?
        .thm_hash;

    // 2. Shared Seats Implements proofs + Refines proof (reference -> bitset).
    let ref_shared_holb =
        prove_shared_seats_spec(&specs, ref_hash, ref_fuel, ref_plan_thm, true)?;
    let ref_implements_thm = core
        .admit(
            &ref_shared_holb,
            Relationship::Implements {
                spec_hash: specs.shared_spec,
                module_hash: ref_hash,
            },
        )?
        .thm_hash;

    let bitset_shared_holb =
        prove_shared_seats_spec(&specs, bitset_hash, bitset_fuel, bitset_plan_thm, false)?;
    let bitset_implements_thm = core
        .admit(
            &bitset_shared_holb,
            Relationship::Implements {
                spec_hash: specs.shared_spec,
                module_hash: bitset_hash,
            },
        )?
        .thm_hash;

    let refines_holb = prove_seats_refines(
        &specs.prelude.refs,
        ref_implements_thm,
        ref_hash,
        ref_fuel,
        bitset_implements_thm,
        bitset_hash,
        bitset_fuel,
    )?;
    let refines_thm = core
        .admit(
            &refines_holb,
            Relationship::Refines {
                old_module_hash: ref_hash,
                new_module_hash: bitset_hash,
                spec_hash: specs.shared_spec,
            },
        )?
        .thm_hash;

    // 3. Migration Implements proofs (16 states each).
    let mig_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_MIGRATE_SPEC,
        specs.migrate_spec,
        migrate_hash,
        &mig_cases,
        mig_fuel,
    )?;
    let migrate_implements_thm = core
        .admit(
            &mig_holb,
            Relationship::Implements {
                spec_hash: specs.migrate_spec,
                module_hash: migrate_hash,
            },
        )?
        .thm_hash;

    let mig_back_holb = prove_io_table_implements(
        &specs.prelude.refs,
        C_SEATS_MIGRATE_BACK_SPEC,
        specs.migrate_back_spec,
        migrate_back_hash,
        &mig_back_cases,
        mig_back_fuel,
    )?;
    let migrate_back_implements_thm = core
        .admit(
            &mig_back_holb,
            Relationship::Implements {
                spec_hash: specs.migrate_back_spec,
                module_hash: migrate_back_hash,
            },
        )?
        .thm_hash;

    // 4. Tight ResourceBound proofs for reference, bitset, and migration modules.
    let ref_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, ref_hash, &ref_cases, ref_fuel)?;
    let ref_resource_bound_thm = core
        .admit(
            &ref_rb_holb,
            Relationship::ResourceBound {
                module_hash: ref_hash,
                max_fuel: ref_fuel,
            },
        )?
        .thm_hash;

    let bitset_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, bitset_hash, &bitset_cases, bitset_fuel)?;
    let bitset_resource_bound_thm = core
        .admit(
            &bitset_rb_holb,
            Relationship::ResourceBound {
                module_hash: bitset_hash,
                max_fuel: bitset_fuel,
            },
        )?
        .thm_hash;

    let mig_rb_holb =
        prove_io_table_resource_bound(&specs.prelude.refs, migrate_hash, &mig_cases, mig_fuel)?;
    let migrate_resource_bound_thm = core
        .admit(
            &mig_rb_holb,
            Relationship::ResourceBound {
                module_hash: migrate_hash,
                max_fuel: mig_fuel,
            },
        )?
        .thm_hash;

    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }
    if bad_axioms != 0 {
        return Err(AdmitError::ForbiddenAxioms(bad_axioms));
    }

    Ok(SeatsAdmissionReport {
        specs,
        ref_plan,
        bitset_plan,
        migrate_ref_to_bitset,
        migrate_bitset_to_ref,
        ref_hash,
        bitset_hash,
        migrate_hash,
        migrate_back_hash,
        ref_verify,
        bitset_verify,
        migrate_verify,
        migrate_back_verify,
        ref_implements_thm,
        bitset_implements_thm,
        refines_thm,
        migrate_implements_thm,
        migrate_back_implements_thm,
        ref_resource_bound_thm,
        bitset_resource_bound_thm,
        migrate_resource_bound_thm,
        non_foundational_axioms: bad_axioms,
    })
}
