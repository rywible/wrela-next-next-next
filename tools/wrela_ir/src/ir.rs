use std::collections::BTreeMap;
use std::fmt;

use crate::ast::{CmpOp, OptDirection};
use crate::lexer::Span;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum IrType {
    Bool,
    U32,
    Q16,
    Range { start: u32, end: u32 },
    Set(Box<IrType>),
    Map { key: Box<IrType>, value: Box<IrType> },
    History(Box<IrType>),
    Enum { name: String, variants: Vec<String> },
    Record { name: String, fields: BTreeMap<String, IrType> },
    Opaque(String),
    Unit,
}

impl IrType {
    pub fn finite_cardinality(&self) -> Option<u64> {
        match self {
            Self::Bool => Some(2),
            Self::Range { start, end } => Some(u64::from(*end - *start) + 1),
            Self::Set(elem) => {
                let card = elem.finite_cardinality()?;
                if card <= 30 {
                    Some(1u64 << card)
                } else {
                    None
                }
            }
            Self::Enum { variants, .. } => Some(variants.len() as u64),
            Self::Unit => Some(1),
            Self::U32 | Self::Q16 | Self::Map { .. } | Self::History(_) | Self::Record { .. } | Self::Opaque(_) => None,
        }
    }

    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::U32 | Self::Q16 | Self::Range { .. })
    }
}

impl fmt::Display for IrType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool => write!(f, "Bool"),
            Self::U32 => write!(f, "U32"),
            Self::Q16 => write!(f, "Q16"),
            Self::Range { start, end } => write!(f, "{start}..{end}"),
            Self::Set(inner) => write!(f, "Set<{inner}>"),
            Self::Map { key, value } => write!(f, "Map<{key}, {value}>"),
            Self::History(inner) => write!(f, "History<{inner}>"),
            Self::Enum { name, variants } => {
                write!(f, "Enum {name}({})", variants.join(" | "))
            }
            Self::Record { name, .. } => write!(f, "{name}"),
            Self::Opaque(name) => write!(f, "{name}"),
            Self::Unit => write!(f, "Unit"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IrUnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IrBinaryOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    SetUnion,
    SetDiff,
    SetSubsetEq,
    SetIn,
    SetNotIn,
    MapIn,
    MapNotIn,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrExpr {
    pub kind: IrExprKind,
    pub ty: IrType,
}

impl IrExpr {
    pub fn new(kind: IrExprKind, ty: IrType) -> Self {
        Self { kind, ty }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrExprKind {
    BoolLit(bool),
    IntLit(i64),
    EmptySet(IrType),
    EmptyMap {
        key_ty: IrType,
        val_ty: IrType,
    },
    DomainAll(IrType),
    SetLit(Vec<IrExpr>),
    RecordLit(BTreeMap<String, IrExpr>),
    SetComp {
        elem: Box<IrExpr>,
        binders: Vec<(String, IrType)>,
        source: Box<IrExpr>,
        filter: Option<Box<IrExpr>>,
    },
    StateVar(String),
    ParamVar(String),
    LocalVar(String),
    ViewCall {
        name: String,
        args: Vec<IrExpr>,
    },
    PartViewCall {
        part: String,
        view: String,
        args: Vec<IrExpr>,
    },
    PartStateRef {
        part: String,
        field: String,
    },
    ReplyVariant(String),
    FieldAccess {
        base: Box<IrExpr>,
        field: String,
    },
    MapGet {
        map: Box<IrExpr>,
        key: Box<IrExpr>,
    },
    MapWithout {
        map: Box<IrExpr>,
        key: Box<IrExpr>,
    },
    BuiltinCall {
        name: String,
        args: Vec<IrExpr>,
    },
    Unary {
        op: IrUnaryOp,
        expr: Box<IrExpr>,
    },
    Binary {
        op: IrBinaryOp,
        lhs: Box<IrExpr>,
        rhs: Box<IrExpr>,
    },
    If {
        cond: Box<IrExpr>,
        then_branch: Box<IrExpr>,
        else_branch: Box<IrExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateField {
    pub name: String,
    pub ty: IrType,
    pub init: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViewDecl {
    pub name: String,
    pub params: Vec<(String, IrType)>,
    pub ret_ty: IrType,
    pub body: IrExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Guard {
    pub cond: IrExpr,
    pub fail_reply: IrExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChoiceDomain {
    SetExpr(IrExpr),
    FiniteType(IrType),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnderspecChoice {
    pub var: String,
    pub ty: IrType,
    pub domain: ChoiceDomain,
    pub filter: Option<IrExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransitionUpdate {
    Assign(IrExpr),
    MapPut { key: IrExpr, value: IrExpr },
    PartFieldAssign { part: String, field: String, value: IrExpr },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Transition {
    pub field: String,
    pub update: TransitionUpdate,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartEventCall {
    pub part: String,
    pub event: String,
    pub args: Vec<IrExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectDecl {
    pub name: String,
    pub params: Vec<(String, IrType)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitStmt {
    pub effect: String,
    pub args: Vec<IrExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BufferElemType {
    Bytes,
    U32,
    U64,
}

impl BufferElemType {
    pub const fn byte_width(self) -> u64 {
        match self {
            Self::Bytes => 1,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

impl fmt::Display for BufferElemType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bytes => write!(f, "Bytes"),
            Self::U32 => write!(f, "U32"),
            Self::U64 => write!(f, "U64"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferDecl {
    pub name: String,
    pub elem_ty: BufferElemType,
    pub elem_count: u64,
    pub size_bytes: u64,
    pub min_wasm_pages: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EffectEquivContract {
    #[default]
    Exact,
    DurableBeforeReply {
        max_batch_ticks: u32,
    },
    DirtyRect {
        pixel_tolerance: u32,
    },
}

impl fmt::Display for EffectEquivContract {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exact => write!(f, "exact"),
            Self::DurableBeforeReply { max_batch_ticks } => {
                write!(f, "durable_before_reply(max_batch_ticks={max_batch_ticks})")
            }
            Self::DirtyRect { pixel_tolerance } => {
                write!(f, "dirty_rect(pixel_tolerance={pixel_tolerance})")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventDecl {
    pub name: String,
    pub params: Vec<(String, IrType)>,
    pub choices: Vec<UnderspecChoice>,
    pub guards: Vec<Guard>,
    pub part_calls: Vec<PartEventCall>,
    pub transitions: Vec<Transition>,
    pub emits: Vec<EmitStmt>,
    pub reply: IrExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invariant {
    pub name: String,
    pub expr: IrExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccuracyContract {
    pub name: String,
    pub clauses: Vec<IrExpr>,
    pub effect_equiv: Option<EffectEquivContract>,
    pub effect_equiv_span: Option<Span>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartDecl {
    pub name: String,
    pub machine: String,
    pub type_args: Vec<IrType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeployTarget {
    WasmNarrow,
    WasmMem,
    WasmSimd,
    Custom(String),
}

impl fmt::Display for DeployTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WasmNarrow => write!(f, "wasm.narrow"),
            Self::WasmMem => write!(f, "wasm.mem"),
            Self::WasmSimd => write!(f, "wasm.simd"),
            Self::Custom(s) => write!(f, "{s}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResourceLimit {
    pub metric: String,
    pub op: CmpOp,
    pub normalized_value: u64,
    pub raw_value: u64,
    pub unit: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployObjective {
    pub direction: OptDirection,
    pub metric: String,
    pub workload: String,
    pub budget_fuel: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeploySpec {
    pub machine: String,
    pub target: DeployTarget,
    pub limits: Vec<ResourceLimit>,
    pub objective: Option<DeployObjective>,
    pub effect_equiv: Option<EffectEquivContract>,
    pub effect_equiv_span: Option<Span>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofObligation {
    InitInvariant,
    StepRefinement {
        finite_cases: Option<u64>,
    },
    ViewSoundness {
        view_name: String,
        finite_states: Option<u64>,
    },
    InvariantPreservation {
        invariant_name: String,
        finite_cases: Option<u64>,
    },
    LiveMigration {
        finite_states: Option<u64>,
    },
    AccuracyContract {
        contract_name: String,
    },
    EffectTraceRefinement {
        contract: EffectEquivContract,
    },
    BufferBounds {
        buffer_name: String,
        size_bytes: u64,
        min_wasm_pages: u32,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineIr {
    pub name: String,
    pub types: BTreeMap<String, IrType>,
    pub reply_variants: Vec<String>,
    pub state_fields: Vec<StateField>,
    pub effects: Vec<EffectDecl>,
    pub buffers: Vec<BufferDecl>,
    pub effect_equiv: EffectEquivContract,
    pub views: Vec<ViewDecl>,
    pub invariants: Vec<Invariant>,
    pub parts: Vec<PartDecl>,
    pub contracts: Vec<AccuracyContract>,
    pub events: Vec<EventDecl>,
    pub proof_obligations: Vec<ProofObligation>,
    pub span: Span,
}

impl MachineIr {
    pub fn reply_type(&self) -> IrType {
        if self.reply_variants.is_empty() {
            IrType::Unit
        } else {
            IrType::Enum {
                name: format!("{}Reply", self.name),
                variants: self.reply_variants.clone(),
            }
        }
    }

    pub fn reply_tag(&self, variant: &str) -> Option<u32> {
        self.reply_variants
            .iter()
            .position(|v| v == variant)
            .map(|idx| idx as u32)
    }

    pub fn finite_state_count(&self) -> Option<u64> {
        let mut total = 1u64;
        for f in &self.state_fields {
            total = total.checked_mul(f.ty.finite_cardinality()?)?;
        }
        Some(total)
    }

    pub fn finite_event_count(&self) -> Option<u64> {
        let mut total = 0u64;
        for ev in &self.events {
            let mut ev_card = 1u64;
            for (_, ty) in &ev.params {
                ev_card = ev_card.checked_mul(ty.finite_cardinality()?)?;
            }
            total = total.checked_add(ev_card)?;
        }
        Some(total)
    }

    pub fn finite_transition_count(&self) -> Option<u64> {
        self.finite_state_count()?
            .checked_mul(self.finite_event_count()?)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramIr {
    pub machines: BTreeMap<String, MachineIr>,
    pub deploys: Vec<DeploySpec>,
}

impl ProgramIr {
    /// Returns the active effect-equivalence policy for `machine`, honoring an
    /// explicit opt-in in either the machine's `contract` or its `deploy` block,
    /// and strictly defaulting to `EffectEquivContract::Exact`.
    pub fn effective_effect_equiv(&self, machine: &str) -> EffectEquivContract {
        if let Some(m) = self.machines.get(machine) {
            if let Some(c_eq) = m.contracts.iter().find_map(|c| c.effect_equiv) {
                return c_eq;
            }
        }
        if let Some(d_eq) = self
            .deploys
            .iter()
            .find(|d| d.machine == machine)
            .and_then(|d| d.effect_equiv)
        {
            return d_eq;
        }
        EffectEquivContract::Exact
    }
}
