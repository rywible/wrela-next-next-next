use std::collections::BTreeMap;
use std::fmt;

use archive_policy::CostModel;
use holw_core::core::Core;
use holw_core::relation::ScoreRecord;
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use holw_sdk::WasmBuilder;
use wrela_ir::MachineIr;

pub const DEFAULT_STRATEGY_FUEL: u64 = 10_000;
pub const RECIPE_SEMVER: &str = "0.1.0";
pub const CANDIDATE_RECIPE_SPLIT: &str = "archive_candidate_recipe";

/// Fixed catalog of optimizer recipes selectable by a CAS-hosted metered Wasm strategy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u32)]
pub enum RecipeId {
    /// Baseline reference lowerer only (no e-graph optimizer). Always the safe fallback.
    BaselineReference = 0,
    /// Reference lowerer competing alongside exact e-graph saturation & extraction.
    EGraphExact = 1,
    /// Reference lowerer competing alongside contract-gated approximate Q16 e-graph saturation.
    EGraphApproxContract = 2,
}

impl RecipeId {
    pub const CATALOG: [Self; 3] = [
        Self::BaselineReference,
        Self::EGraphExact,
        Self::EGraphApproxContract,
    ];

    pub const fn as_u32(self) -> u32 {
        self as u32
    }

    pub const fn from_raw(raw: u32) -> Option<Self> {
        match raw {
            0 => Some(Self::BaselineReference),
            1 => Some(Self::EGraphExact),
            2 => Some(Self::EGraphApproxContract),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BaselineReference => "baseline_reference",
            Self::EGraphExact => "egraph_exact",
            Self::EGraphApproxContract => "egraph_approx_contract",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "baseline_reference" | "0" => Ok(Self::BaselineReference),
            "egraph_exact" | "1" => Ok(Self::EGraphExact),
            "egraph_approx_contract" | "2" => Ok(Self::EGraphApproxContract),
            other => Err(format!("unknown recipe id `{other}`")),
        }
    }

    pub const fn allow_approx_contract(self) -> bool {
        matches!(self, Self::EGraphApproxContract)
    }

    pub const fn uses_egraph(self) -> bool {
        !matches!(self, Self::BaselineReference)
    }
}

impl fmt::Display for RecipeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Reproducible recipe version persisted alongside candidate bytes and proof hashes in CAS.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RecipeVersion {
    pub recipe_id: RecipeId,
    pub producer_name: String,
    pub semver: String,
    pub strategy_module_hash: Option<Hash>,
}

impl RecipeVersion {
    pub fn baseline(strategy_module_hash: Option<Hash>) -> Self {
        Self {
            recipe_id: RecipeId::BaselineReference,
            producer_name: "reference_lowerer".to_owned(),
            semver: RECIPE_SEMVER.to_owned(),
            strategy_module_hash,
        }
    }

    pub fn egraph_exact(strategy_module_hash: Option<Hash>) -> Self {
        Self {
            recipe_id: RecipeId::EGraphExact,
            producer_name: "egraph_optimizer".to_owned(),
            semver: RECIPE_SEMVER.to_owned(),
            strategy_module_hash,
        }
    }

    pub fn egraph_approx_contract(strategy_module_hash: Option<Hash>) -> Self {
        Self {
            recipe_id: RecipeId::EGraphApproxContract,
            producer_name: "egraph_optimizer".to_owned(),
            semver: RECIPE_SEMVER.to_owned(),
            strategy_module_hash,
        }
    }

    pub fn noop(strategy_module_hash: Option<Hash>) -> Self {
        Self {
            recipe_id: RecipeId::BaselineReference,
            producer_name: "noop_optimizer".to_owned(),
            semver: RECIPE_SEMVER.to_owned(),
            strategy_module_hash,
        }
    }

    pub fn with_strategy_hash(mut self, strategy_module_hash: Option<Hash>) -> Self {
        self.strategy_module_hash = strategy_module_hash;
        self
    }

    pub fn version_tag(&self) -> String {
        format!("{}@{}", self.recipe_id, self.semver)
    }
}

/// Deterministic 32-bit packed context passed to a metered Wasm strategy module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StrategyInput {
    pub machine_tag: u8,
    pub cost_model_tag: u8,
    pub allow_approx_contract: bool,
    pub has_contracts: bool,
    pub disable_egraph: bool,
}

impl StrategyInput {
    pub fn for_machine(
        machine: &MachineIr,
        cost_model: &CostModel,
        allow_approx_contract: bool,
        disable_egraph: bool,
    ) -> Self {
        let machine_tag = match machine.name.as_str() {
            "Seats" => 1,
            "Store" => 2,
            "Universe" => 3,
            _ => 0,
        };
        let cost_model_tag = match cost_model.name.as_str() {
            "unit_fuel" => 0,
            "throughput_x86" => 1,
            "locality_cache_aware" => 2,
            "simd_v128_vector" => 3,
            "compact_code_size" => 4,
            _ => 255,
        };
        Self {
            machine_tag,
            cost_model_tag,
            allow_approx_contract,
            has_contracts: !machine.contracts.is_empty(),
            disable_egraph,
        }
    }

    pub const fn pack_u32(self) -> u32 {
        (self.machine_tag as u32)
            | ((self.cost_model_tag as u32) << 8)
            | ((self.allow_approx_contract as u32) << 16)
            | ((self.has_contracts as u32) << 17)
            | ((self.disable_egraph as u32) << 18)
    }

    pub const fn to_le_bytes(self) -> [u8; 4] {
        self.pack_u32().to_le_bytes()
    }
}

/// Reason why evaluating a metered Wasm strategy fell back to `RecipeId::BaselineReference`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrategyFallbackReason {
    MissingFromCas(Hash),
    InvalidWasm(String),
    VmTrap(Trap),
    UnexpectedReturnType,
    MalformedRecipeId(u32),
}

impl fmt::Display for StrategyFallbackReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingFromCas(h) => write!(f, "strategy module {} missing from CAS", to_hex(h)),
            Self::InvalidWasm(msg) => write!(f, "invalid strategy wasm: {msg}"),
            Self::VmTrap(trap) => write!(f, "strategy wasm trapped: {trap:?}"),
            Self::UnexpectedReturnType => write!(f, "strategy wasm did not return i32 recipe id"),
            Self::MalformedRecipeId(raw) => write!(f, "malformed recipe id {raw} outside catalog"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StrategySelection {
    pub recipe_id: RecipeId,
    pub strategy_hash: Hash,
    pub fuel_budget: u64,
    pub fuel_used: u64,
    pub fell_back_to_baseline: bool,
    pub fallback_reason: Option<StrategyFallbackReason>,
}

/// Emit the default archive metered Wasm strategy selecting from the fixed recipe catalog.
///
/// - If bit 18 (`disable_egraph`) is set -> `RecipeId::BaselineReference` (0)
/// - Else if bits 16 and 17 (`allow_approx_contract && has_contracts`) are both set
///   -> `RecipeId::EGraphApproxContract` (2)
/// - Else -> `RecipeId::EGraphExact` (1)
pub fn emit_default_egraph_strategy_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("search");
    wb.local_get(0)
        .i32_const(1 << 18)
        .i32_and()
        .if_i32()
        .i32_const(RecipeId::BaselineReference.as_u32() as i32)
        .else_()
        .local_get(0)
        .i32_const((1 << 16) | (1 << 17))
        .i32_and()
        .i32_const((1 << 16) | (1 << 17))
        .i32_eq()
        .if_i32()
        .i32_const(RecipeId::EGraphApproxContract.as_u32() as i32)
        .else_()
        .i32_const(RecipeId::EGraphExact.as_u32() as i32)
        .end()
        .end();
    wb.finish_narrow_verified()
        .expect("default e-graph strategy wasm is valid DetWasm")
}

/// Emit a metered Wasm strategy that always selects the baseline reference recipe (`0`).
pub fn emit_baseline_only_strategy_wasm() -> Vec<u8> {
    emit_constant_recipe_strategy_wasm(RecipeId::BaselineReference.as_u32())
}

/// Emit a narrow DetWasm strategy returning a constant `raw_recipe_id`.
pub fn emit_constant_recipe_strategy_wasm(raw_recipe_id: u32) -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("search");
    wb.i32_const(raw_recipe_id as i32);
    wb.finish_narrow_verified()
        .expect("constant recipe strategy wasm is valid DetWasm")
}

/// Execute a metered Wasm strategy module under `fuel_budget`.
///
/// Never panics: invalid Wasm bytes, VM traps (`Unreachable`, `OutOfFuel`, `DivByZero`, etc.),
/// non-`i32` returns, and malformed recipe IDs outside `RecipeId::CATALOG` all fall back
/// deterministically to `RecipeId::BaselineReference`.
pub fn evaluate_strategy_wasm(
    wasm_bytes: &[u8],
    input: StrategyInput,
    fuel_budget: u64,
) -> StrategySelection {
    let strategy_hash = sha256(wasm_bytes);
    let module = match parse_det_wasm(wasm_bytes) {
        Ok(m) => m,
        Err(err) => {
            return StrategySelection {
                recipe_id: RecipeId::BaselineReference,
                strategy_hash,
                fuel_budget,
                fuel_used: 0,
                fell_back_to_baseline: true,
                fallback_reason: Some(StrategyFallbackReason::InvalidWasm(format!("{err:?}"))),
            };
        }
    };

    let run = eval_module_bytes(&module, &input.to_le_bytes(), fuel_budget);
    match run.outcome {
        VmOutcome::Ok(Some(Val::I32(raw))) => match RecipeId::from_raw(raw) {
            Some(recipe_id) => StrategySelection {
                recipe_id,
                strategy_hash,
                fuel_budget,
                fuel_used: run.fuel_used,
                fell_back_to_baseline: false,
                fallback_reason: None,
            },
            None => StrategySelection {
                recipe_id: RecipeId::BaselineReference,
                strategy_hash,
                fuel_budget,
                fuel_used: run.fuel_used,
                fell_back_to_baseline: true,
                fallback_reason: Some(StrategyFallbackReason::MalformedRecipeId(raw)),
            },
        },
        VmOutcome::Ok(_) => StrategySelection {
            recipe_id: RecipeId::BaselineReference,
            strategy_hash,
            fuel_budget,
            fuel_used: run.fuel_used,
            fell_back_to_baseline: true,
            fallback_reason: Some(StrategyFallbackReason::UnexpectedReturnType),
        },
        VmOutcome::Trap(trap) => StrategySelection {
            recipe_id: RecipeId::BaselineReference,
            strategy_hash,
            fuel_budget,
            fuel_used: run.fuel_used,
            fell_back_to_baseline: true,
            fallback_reason: Some(StrategyFallbackReason::VmTrap(trap)),
        },
    }
}

/// Read-only evaluation of a strategy module already registered in CAS (`Core::put_wasm`).
///
/// Falls back cleanly to `RecipeId::BaselineReference` if the module hash is absent,
/// invalid, traps, or returns a malformed recipe ID.
pub fn evaluate_cas_strategy(
    core: &Core,
    strategy_hash: &Hash,
    input: StrategyInput,
    fuel_budget: u64,
) -> StrategySelection {
    match core.get_wasm(strategy_hash) {
        Ok(bytes) => evaluate_strategy_wasm(&bytes, input, fuel_budget),
        Err(_) => StrategySelection {
            recipe_id: RecipeId::BaselineReference,
            strategy_hash: *strategy_hash,
            fuel_budget,
            fuel_used: 0,
            fell_back_to_baseline: true,
            fallback_reason: Some(StrategyFallbackReason::MissingFromCas(*strategy_hash)),
        },
    }
}

/// Structured CAS metadata linking candidate Wasm bytes, reproducible recipe versions,
/// and admitted proof references. Never stores live e-graph structures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateRecipeRecord {
    pub machine_name: String,
    pub candidate_id: String,
    pub module_hash: Hash,
    pub recipe: RecipeVersion,
    pub cost_model_name: String,
    pub total_cost: u64,
    pub unit_fuel: u64,
    pub code_size: usize,
    pub strategy_fuel_used: u64,
    pub implements_thm_hash: Option<Hash>,
    pub resource_bound_thm_hash: Option<Hash>,
    pub refines_thm_hash: Option<Hash>,
}

fn sanitize_note_value(s: &str) -> String {
    s.replace([';', '='], "_")
}

impl CandidateRecipeRecord {
    pub fn to_score_record(&self) -> ScoreRecord {
        let strategy = self
            .recipe
            .strategy_module_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        let impl_thm = self
            .implements_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        let rb_thm = self
            .resource_bound_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        let refines_thm = self
            .refines_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        let note = format!(
            "schema=candidate_recipe.v1;machine={};cand={};recipe_id={};producer={};semver={};strategy={};cost_model={};size={};impl_thm={};rb_thm={};refines_thm={}",
            sanitize_note_value(&self.machine_name),
            sanitize_note_value(&self.candidate_id),
            self.recipe.recipe_id.as_str(),
            sanitize_note_value(&self.recipe.producer_name),
            sanitize_note_value(&self.recipe.semver),
            strategy,
            sanitize_note_value(&self.cost_model_name),
            self.code_size,
            impl_thm,
            rb_thm,
            refines_thm,
        );
        ScoreRecord {
            module_hash: self.module_hash,
            split: CANDIDATE_RECIPE_SPLIT.to_owned(),
            solved: self.total_cost,
            total: self.unit_fuel,
            search_fuel: self.strategy_fuel_used,
            cert_prod_fuel: 0,
            check_fuel: 0,
            archive_fuel: 0,
            install_fuel: 0,
            wall_ns: 0,
            note,
        }
    }

    pub fn from_score_record(score: &ScoreRecord) -> Result<Self, String> {
        if score.split != CANDIDATE_RECIPE_SPLIT {
            return Err(format!("unexpected score split `{}`", score.split));
        }
        let mut fields: BTreeMap<&str, &str> = BTreeMap::new();
        for part in score.note.split(';') {
            let (k, v) = part
                .split_once('=')
                .ok_or_else(|| format!("malformed candidate recipe field `{part}`"))?;
            fields.insert(k, v);
        }
        let req = |k: &str| -> Result<&str, String> {
            fields
                .get(k)
                .copied()
                .ok_or_else(|| format!("missing candidate recipe field `{k}`"))
        };
        let opt_hash = |k: &str| -> Result<Option<Hash>, String> {
            let s = req(k)?;
            if s == "none" {
                Ok(None)
            } else {
                from_hex(s)
                    .map(Some)
                    .ok_or_else(|| format!("invalid hex hash in `{k}`: `{s}`"))
            }
        };
        let schema = req("schema")?;
        if schema != "candidate_recipe.v1" {
            return Err(format!("unsupported candidate recipe schema `{schema}`"));
        }
        let recipe_id = RecipeId::parse(req("recipe_id")?)?;
        let code_size = req("size")?
            .parse::<usize>()
            .map_err(|_| "invalid code size in candidate recipe record".to_owned())?;
        Ok(Self {
            machine_name: req("machine")?.to_owned(),
            candidate_id: req("cand")?.to_owned(),
            module_hash: score.module_hash,
            recipe: RecipeVersion {
                recipe_id,
                producer_name: req("producer")?.to_owned(),
                semver: req("semver")?.to_owned(),
                strategy_module_hash: opt_hash("strategy")?,
            },
            cost_model_name: req("cost_model")?.to_owned(),
            total_cost: score.solved,
            unit_fuel: score.total,
            code_size,
            strategy_fuel_used: score.search_fuel,
            implements_thm_hash: opt_hash("impl_thm")?,
            resource_bound_thm_hash: opt_hash("rb_thm")?,
            refines_thm_hash: opt_hash("refines_thm")?,
        })
    }
}

/// Read all `CandidateRecipeRecord` entries persisted in CAS `scores.jsonl`.
pub fn read_candidate_recipe_records(core: &Core) -> Result<Vec<CandidateRecipeRecord>, String> {
    let scores = core.scores().map_err(|e| format!("read cas scores: {e}"))?;
    let mut out = Vec::new();
    for score in &scores {
        if score.split == CANDIDATE_RECIPE_SPLIT {
            out.push(CandidateRecipeRecord::from_score_record(score)?);
        }
    }
    Ok(out)
}
