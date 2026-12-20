use archive_policy::{
    expected_encoded_trace_spec_def_hash, expected_named_spec_implements_thm_hash,
    EncodedTraceObligationSpec, Obligation, ObligationError, WasmAbi,
};
use archive_prelude::{admit_prelude, PreludeHashes};
use archive_provers::{
    expected_trace_spec_thm_hash, prove_trace_implements, prove_trace_refines,
    prove_trace_resource_bound, prove_trace_spec_def,
};
use holw_core::core::Core;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{to_hex, Hash};

pub use archive_provers::{C_STORE_TRACE_SPEC, C_UNIVERSE_TRACE_SPEC};

#[derive(Debug, Clone)]
pub struct TracePairAdmission {
    pub prelude: PreludeHashes,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub ref_hash: Hash,
    pub opt_hash: Hash,
    pub ref_implements_thm: Hash,
    pub opt_implements_thm: Hash,
    pub ref_resource_bound_thm: Hash,
    pub opt_resource_bound_thm: Hash,
    pub refines_holb: Vec<u8>,
    pub ref_fuel: u64,
    pub opt_fuel: u64,
}

#[derive(Debug, Clone)]
pub struct TraceSingleAdmission {
    pub prelude: PreludeHashes,
    pub spec_const_id: u32,
    pub spec_hash: Hash,
    pub module_hash: Hash,
    pub implements_thm: Hash,
    pub resource_bound_thm: Hash,
    pub fuel: u64,
}

fn admit_or_reuse_trace_spec(
    core: &mut Core,
    const_id: u32,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<Hash, String> {
    if core.kernel().arena().consts.contains_key(&const_id) {
        let expected = expected_trace_spec_thm_hash(const_id, input_bytes, expected_digest)
            .map_err(|e| format!("hash spec: {e:?}"))?;
        if core.kernel().get_thm(&expected).is_some() {
            return Ok(expected);
        }
    }
    let def = prove_trace_spec_def(const_id, input_bytes, expected_digest)
        .map_err(|e| format!("encode spec def: {e:?}"))?;
    let entry = core
        .admit(&def.holb, Relationship::Theorem)
        .map_err(|e| format!("admit spec def: {e}"))?;
    Ok(entry.thm_hash)
}

/// Host admission path for a single baseline trace implementation (e.g. e-graph disabled).
pub fn admit_trace_single_proof(
    core: &mut Core,
    spec_const_id: u32,
    wasm: &[u8],
    fuel: u64,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<TraceSingleAdmission, String> {
    let prelude = admit_prelude(core).map_err(|e| format!("admit prelude: {e}"))?;
    let spec_hash =
        admit_or_reuse_trace_spec(core, spec_const_id, input_bytes, expected_digest)?;
    let module_hash = core
        .put_wasm(wasm)
        .map_err(|e| format!("put baseline wasm: {e}"))?;

    let impl_holb = prove_trace_implements(
        spec_const_id,
        spec_hash,
        module_hash,
        input_bytes,
        expected_digest,
        fuel,
    )
    .map_err(|e| format!("prove baseline implements: {e:?}"))?;
    let implements_thm = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash,
            },
        )
        .map_err(|e| format!("admit baseline implements: {e}"))?
        .thm_hash;

    let rb_holb = prove_trace_resource_bound(module_hash, input_bytes, fuel)
        .map_err(|e| format!("prove baseline resource bound: {e:?}"))?;
    let resource_bound_thm = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash,
                max_fuel: fuel,
            },
        )
        .map_err(|e| format!("admit baseline resource bound: {e}"))?
        .thm_hash;

    for entry in core.entries() {
        let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        if bad != 0 {
            return Err(format!("forbidden axiom bits admitted: 0x{bad:x}"));
        }
    }

    let expected_spec =
        expected_encoded_trace_spec_def_hash(spec_const_id, input_bytes, expected_digest)
            .map_err(|e| format!("reconstruct trace spec hash: {e}"))?;
    if spec_hash != expected_spec {
        return Err(format!(
            "admitted trace spec {} does not match expected {}",
            to_hex(&spec_hash),
            to_hex(&expected_spec)
        ));
    }

    let expected_impl = expected_named_spec_implements_thm_hash(spec_const_id, module_hash, fuel)
        .map_err(|e| format!("reconstruct baseline implements hash: {e}"))?;
    if implements_thm != expected_impl {
        return Err(format!(
            "admitted baseline implements {} != expected {}",
            to_hex(&implements_thm),
            to_hex(&expected_impl)
        ));
    }

    Ok(TraceSingleAdmission {
        prelude,
        spec_const_id,
        spec_hash,
        module_hash,
        implements_thm,
        resource_bound_thm,
        fuel,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn admit_trace_pair_proofs(
    core: &mut Core,
    spec_const_id: u32,
    ref_wasm: &[u8],
    ref_fuel: u64,
    opt_wasm: &[u8],
    opt_fuel: u64,
    input_bytes: &[u8],
    expected_digest: u32,
) -> Result<TracePairAdmission, String> {
    let prelude = admit_prelude(core).map_err(|e| format!("admit prelude: {e}"))?;
    let spec_hash =
        admit_or_reuse_trace_spec(core, spec_const_id, input_bytes, expected_digest)?;

    let ref_hash = core
        .put_wasm(ref_wasm)
        .map_err(|e| format!("put ref wasm: {e}"))?;
    let opt_hash = core
        .put_wasm(opt_wasm)
        .map_err(|e| format!("put opt wasm: {e}"))?;

    let ref_impl_holb = prove_trace_implements(
        spec_const_id,
        spec_hash,
        ref_hash,
        input_bytes,
        expected_digest,
        ref_fuel,
    )
    .map_err(|e| format!("prove ref implements: {e:?}"))?;
    let ref_implements_thm = core
        .admit(
            &ref_impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: ref_hash,
            },
        )
        .map_err(|e| format!("admit ref implements: {e}"))?
        .thm_hash;

    let opt_impl_holb = prove_trace_implements(
        spec_const_id,
        spec_hash,
        opt_hash,
        input_bytes,
        expected_digest,
        opt_fuel,
    )
    .map_err(|e| format!("prove opt implements: {e:?}"))?;
    let opt_implements_thm = core
        .admit(
            &opt_impl_holb,
            Relationship::Implements {
                spec_hash,
                module_hash: opt_hash,
            },
        )
        .map_err(|e| format!("admit opt implements: {e}"))?
        .thm_hash;

    let ref_rb_holb = prove_trace_resource_bound(ref_hash, input_bytes, ref_fuel)
        .map_err(|e| format!("prove ref resource bound: {e:?}"))?;
    let ref_resource_bound_thm = core
        .admit(
            &ref_rb_holb,
            Relationship::ResourceBound {
                module_hash: ref_hash,
                max_fuel: ref_fuel,
            },
        )
        .map_err(|e| format!("admit ref resource bound: {e}"))?
        .thm_hash;

    let opt_rb_holb = prove_trace_resource_bound(opt_hash, input_bytes, opt_fuel)
        .map_err(|e| format!("prove opt resource bound: {e:?}"))?;
    let opt_resource_bound_thm = core
        .admit(
            &opt_rb_holb,
            Relationship::ResourceBound {
                module_hash: opt_hash,
                max_fuel: opt_fuel,
            },
        )
        .map_err(|e| format!("admit opt resource bound: {e}"))?
        .thm_hash;

    let refines_holb = prove_trace_refines(
        &prelude.refs,
        spec_const_id,
        ref_implements_thm,
        ref_hash,
        ref_fuel,
        opt_implements_thm,
        opt_hash,
        opt_fuel,
    )
    .map_err(|e| format!("prove refines: {e:?}"))?;

    for entry in core.entries() {
        let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        if bad != 0 {
            return Err(format!("forbidden axiom bits admitted: 0x{bad:x}"));
        }
    }

    let expected_spec =
        expected_encoded_trace_spec_def_hash(spec_const_id, input_bytes, expected_digest)
            .map_err(|e| format!("reconstruct trace spec hash: {e}"))?;
    if spec_hash != expected_spec {
        return Err(format!(
            "admitted trace spec {} does not match expected {}",
            to_hex(&spec_hash),
            to_hex(&expected_spec)
        ));
    }

    let expected_ref_impl =
        expected_named_spec_implements_thm_hash(spec_const_id, ref_hash, ref_fuel)
            .map_err(|e| format!("reconstruct ref implements hash: {e}"))?;
    if ref_implements_thm != expected_ref_impl {
        return Err(format!(
            "admitted ref implements {} != expected {}",
            to_hex(&ref_implements_thm),
            to_hex(&expected_ref_impl)
        ));
    }

    let expected_opt_impl =
        expected_named_spec_implements_thm_hash(spec_const_id, opt_hash, opt_fuel)
            .map_err(|e| format!("reconstruct opt implements hash: {e}"))?;
    if opt_implements_thm != expected_opt_impl {
        return Err(format!(
            "admitted opt implements {} != expected {}",
            to_hex(&opt_implements_thm),
            to_hex(&expected_opt_impl)
        ));
    }

    Ok(TracePairAdmission {
        prelude,
        spec_const_id,
        spec_hash,
        ref_hash,
        opt_hash,
        ref_implements_thm,
        opt_implements_thm,
        ref_resource_bound_thm,
        opt_resource_bound_thm,
        refines_holb,
        ref_fuel,
        opt_fuel,
    })
}

pub fn build_trace_single_obligation(
    contract_id: &str,
    abi: WasmAbi,
    adm: &TraceSingleAdmission,
    input_bytes: &[u8],
    expected_digest: u32,
    fuel_cap: u64,
    trace_only_declared: bool,
) -> Result<Obligation, ObligationError> {
    Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: contract_id.to_owned(),
        abi,
        spec_const_id: adm.spec_const_id,
        input_bytes,
        expected_digest,
        trace_only_declared,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: adm.module_hash,
        candidate_fuel: adm.fuel,
        fuel_cap,
    })
}

pub fn build_trace_pair_obligations(
    contract_id: &str,
    abi: WasmAbi,
    adm: &TracePairAdmission,
    input_bytes: &[u8],
    expected_digest: u32,
    fuel_cap: u64,
    trace_only_declared: bool,
) -> Result<(Obligation, Obligation, Obligation), ObligationError> {
    let ref_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: contract_id.to_owned(),
        abi,
        spec_const_id: adm.spec_const_id,
        input_bytes,
        expected_digest,
        trace_only_declared,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: adm.ref_hash,
        candidate_fuel: adm.ref_fuel,
        fuel_cap,
    })?;
    let opt_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: contract_id.to_owned(),
        abi,
        spec_const_id: adm.spec_const_id,
        input_bytes,
        expected_digest,
        trace_only_declared,
        old_module_hash: None,
        old_fuel: None,
        candidate_module_hash: adm.opt_hash,
        candidate_fuel: adm.opt_fuel,
        fuel_cap,
    })?;
    let upgrade_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
        contract_id: contract_id.to_owned(),
        abi,
        spec_const_id: adm.spec_const_id,
        input_bytes,
        expected_digest,
        trace_only_declared,
        old_module_hash: Some(adm.ref_hash),
        old_fuel: Some(adm.ref_fuel),
        candidate_module_hash: adm.opt_hash,
        candidate_fuel: adm.opt_fuel,
        fuel_cap,
    })?;
    Ok((ref_ob, opt_ob, upgrade_ob))
}
