use crate::lexer::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramAst {
    pub machines: Vec<MachineAst>,
    pub deploys: Vec<DeployAst>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineAst {
    pub name: String,
    pub items: Vec<MachineItemAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachineItemAst {
    TypeDecl {
        name: String,
        def: Option<TypeDefAst>,
        span: Span,
    },
    StateDecl {
        name: String,
        ty: TypeExprAst,
        init: ExprAst,
        span: Span,
    },
    ViewDecl {
        name: String,
        params: Vec<ParamAst>,
        ret_ty: Option<TypeExprAst>,
        body: ExprAst,
        span: Span,
    },
    InvariantDecl {
        name: Option<String>,
        expr: ExprAst,
        span: Span,
    },
    PartDecl {
        name: String,
        machine: String,
        type_args: Vec<TypeExprAst>,
        span: Span,
    },
    EffectDecl {
        name: String,
        params: Vec<ParamAst>,
        span: Span,
    },
    BufferDecl {
        name: String,
        elem_ty: BufferElemAst,
        count: u64,
        span: Span,
    },
    ContractDecl {
        name: Option<String>,
        clauses: Vec<ExprAst>,
        effect_equiv: Option<EffectEquivAst>,
        effect_equiv_span: Option<Span>,
        span: Span,
    },
    EventDecl {
        name: String,
        params: Vec<ParamAst>,
        stmts: Vec<EventStmtAst>,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BufferElemAst {
    Bytes,
    U32,
    U64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EffectEquivAst {
    Exact,
    DurableBeforeReply { max_batch_ticks: u32 },
    DirtyRect { pixel_tolerance: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamAst {
    pub name: String,
    pub ty: TypeExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeDefAst {
    Alias(TypeExprAst),
    Range { start: i64, end: i64 },
    Enum(Vec<String>),
    Record(Vec<(String, TypeExprAst)>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExprAst {
    Named {
        name: String,
        args: Vec<TypeExprAst>,
    },
    Range {
        start: i64,
        end: i64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EventStmtAst {
    Require {
        cond: ExprAst,
        else_reply: Option<ExprAst>,
        span: Span,
    },
    Choose {
        var: String,
        domain: ChooseDomainAst,
        filter: Option<ExprAst>,
        span: Span,
    },
    Next {
        target: NextTargetAst,
        value: ExprAst,
        span: Span,
    },
    Emit {
        effect: String,
        args: Vec<ExprAst>,
        span: Span,
    },
    Reply {
        value: ExprAst,
        span: Span,
    },
    PartCall {
        part: String,
        event: String,
        args: Vec<ExprAst>,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChooseDomainAst {
    InExpr(ExprAst),
    OfType(TypeExprAst),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NextTargetAst {
    Field(String),
    Index { field: String, key: ExprAst },
    PartField { part: String, field: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprAst {
    Int(i64),
    Bool(bool),
    Ident(String),
    EmptyBraces,
    SetLit(Vec<ExprAst>),
    RecordLit(Vec<(String, ExprAst)>),
    SetComp {
        elem: Box<ExprAst>,
        binders: Vec<String>,
        source: Box<ExprAst>,
        filter: Option<Box<ExprAst>>,
    },
    Field {
        base: Box<ExprAst>,
        field: String,
    },
    Index {
        base: Box<ExprAst>,
        key: Box<ExprAst>,
    },
    Call {
        callee: Box<ExprAst>,
        args: Vec<ExprAst>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<ExprAst>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<ExprAst>,
        rhs: Box<ExprAst>,
    },
    If {
        cond: Box<ExprAst>,
        then_branch: Box<ExprAst>,
        else_branch: Box<ExprAst>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Le,
    Lt,
    Ge,
    Gt,
    Eq,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptDirection {
    Maximize,
    Minimize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeployAst {
    pub machine: String,
    pub target: String,
    pub clauses: Vec<DeployClauseAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DeployClauseAst {
    Require {
        metric: String,
        op: CmpOp,
        limit: u64,
        unit: Option<String>,
        span: Span,
    },
    Objective {
        direction: OptDirection,
        metric: String,
        workload: String,
        budget: Option<(u64, String)>,
        span: Span,
    },
    EffectEquiv {
        policy: EffectEquivAst,
        span: Span,
    },
}
