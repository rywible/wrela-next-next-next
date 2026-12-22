//! Full Stage 4 + Stage 5 `.wrela` lexer and recursive-descent parser (`no_std` + `alloc`).
//!
//! - Forbids backtick (`0x60`) everywhere (`E_FORBIDDEN_BACKTICK`).
//! - Validates identifier rules (`[A-Za-z_][A-Za-z0-9_]*`, 1..=64 bytes) and `reason` strings
//!   (printable ASCII `0x20..=0x7E`, escapes `\"` and `\\` only, `<= 256` bytes).
//! - Parses all Stage 4 contracts unchanged + all Stage 5 §1.1 & §6.7 additions.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use super::hash_v2::hex_to_bytes;
use super::mir2::{
    is_valid_ident, is_valid_reason, BufferElem, CmpOp, ErrorSpan, EvictPolicy, OptDirection,
    RelaxationKind, ScenarioKind, Strength,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokKind {
    Ident(String),
    Int(u64),
    Str(String),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    Semi,
    Comma,
    Dot,
    DotDot,
    Hash,
    Pipe,
    Eq,
    EqEq,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eof,
}

#[derive(Debug, Clone)]
struct Tok {
    kind: TokKind,
    pos: Pos,
}

fn lex(src: &str) -> Result<Vec<Tok>, ErrorSpan> {
    let bytes = src.as_bytes();
    let mut line = 1u32;
    let mut col = 1u32;
    let mut i = 0usize;

    // Lock 2 §1.1 rule 3: backtick (0x60) is forbidden everywhere in .wrela.
    for &b in bytes {
        if b == b'`' {
            return Err(ErrorSpan::new(
                "E_FORBIDDEN_BACKTICK",
                line,
                col,
                "backtick (0x60) is forbidden everywhere in .wrela source",
            ));
        }
        if b == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }

    line = 1;
    col = 1;
    let mut toks = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if b == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            col += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start = Pos { line, col };
            i += 2;
            col += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                i += 1;
            }
            if !closed {
                return Err(ErrorSpan::new(
                    "E_LEX",
                    start.line,
                    start.col,
                    "unterminated block comment",
                ));
            }
            continue;
        }

        let pos = Pos { line, col };
        if b == b'"' {
            i += 1;
            col += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < bytes.len() {
                let c = bytes[i];
                if c == b'"' {
                    i += 1;
                    col += 1;
                    closed = true;
                    break;
                }
                if c == b'\\' {
                    i += 1;
                    col += 1;
                    if i >= bytes.len() {
                        return Err(ErrorSpan::new("E_LEX", pos.line, pos.col, "unterminated string escape"));
                    }
                    let esc = bytes[i];
                    match esc {
                        b'"' => s.push('"'),
                        b'\\' => s.push('\\'),
                        b'n' => s.push('\n'),
                        b't' => s.push('\t'),
                        _ => {
                            return Err(ErrorSpan::new(
                                "E_LEX_ESCAPE",
                                line,
                                col,
                                format!("unsupported string escape `\\{}`", esc as char),
                            ));
                        }
                    }
                    i += 1;
                    col += 1;
                } else if c == b'\n' {
                    return Err(ErrorSpan::new("E_LEX", pos.line, pos.col, "newline inside string literal"));
                } else {
                    s.push(c as char);
                    i += 1;
                    col += 1;
                }
            }
            if !closed {
                return Err(ErrorSpan::new("E_LEX", pos.line, pos.col, "unterminated string literal"));
            }
            toks.push(Tok {
                kind: TokKind::Str(s),
                pos,
            });
            continue;
        }

        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            let ident = &src[start..i];
            if !is_valid_ident(ident) {
                return Err(ErrorSpan::new(
                    "E_IDENT_TOO_LONG",
                    pos.line,
                    pos.col,
                    format!("identifier `{ident}` exceeds 64 bytes"),
                ));
            }
            toks.push(Tok {
                kind: TokKind::Ident(ident.to_string()),
                pos,
            });
            continue;
        }

        if b.is_ascii_digit() {
            let mut val = 0u64;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                if bytes[i] != b'_' {
                    let d = u64::from(bytes[i] - b'0');
                    val = val
                        .checked_mul(10)
                        .and_then(|v| v.checked_add(d))
                        .ok_or_else(|| ErrorSpan::new("E_INT_OVERFLOW", pos.line, pos.col, "integer literal overflow"))?;
                }
                i += 1;
                col += 1;
            }
            toks.push(Tok {
                kind: TokKind::Int(val),
                pos,
            });
            continue;
        }

        let next = bytes.get(i + 1).copied();
        let (kind, adv) = match (b, next) {
            (b'.', Some(b'.')) => (TokKind::DotDot, 2),
            (b'=', Some(b'=')) => (TokKind::EqEq, 2),
            (b'!', Some(b'=')) => (TokKind::BangEq, 2),
            (b'<', Some(b'=')) => (TokKind::Le, 2),
            (b'>', Some(b'=')) => (TokKind::Ge, 2),
            (b'{', _) => (TokKind::LBrace, 1),
            (b'}', _) => (TokKind::RBrace, 1),
            (b'(', _) => (TokKind::LParen, 1),
            (b')', _) => (TokKind::RParen, 1),
            (b'[', _) => (TokKind::LBracket, 1),
            (b']', _) => (TokKind::RBracket, 1),
            (b':', _) => (TokKind::Colon, 1),
            (b';', _) => (TokKind::Semi, 1),
            (b',', _) => (TokKind::Comma, 1),
            (b'.', _) => (TokKind::Dot, 1),
            (b'#', _) => (TokKind::Hash, 1),
            (b'|', _) => (TokKind::Pipe, 1),
            (b'=', _) => (TokKind::Eq, 1),
            (b'<', _) => (TokKind::Lt, 1),
            (b'>', _) => (TokKind::Gt, 1),
            (b'+', _) => (TokKind::Plus, 1),
            (b'-', _) => (TokKind::Minus, 1),
            (b'*', _) => (TokKind::Star, 1),
            (b'/', _) => (TokKind::Slash, 1),
            (b'%', _) => (TokKind::Percent, 1),
            _ => {
                return Err(ErrorSpan::new(
                    "E_LEX",
                    pos.line,
                    pos.col,
                    format!("unexpected character `{}` (0x{b:02x})", b as char),
                ));
            }
        };
        i += adv;
        col += adv as u32;
        toks.push(Tok { kind, pos });
    }
    toks.push(Tok {
        kind: TokKind::Eof,
        pos: Pos { line, col },
    });
    Ok(toks)
}

// ============================================================================
// AST
// ============================================================================

#[derive(Debug, Clone)]
pub struct ProgramAst {
    pub uses: Vec<UseDeclAst>,
    pub project_defaults: Vec<ProjectDefaultsAst>,
    pub machines: Vec<MachineAst>,
    pub deploys: Vec<DeployAst>,
}

#[derive(Debug, Clone)]
pub struct UseDeclAst {
    pub domain: String,
    pub name: String,
    pub alias: String,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct ProjectDefaultsAst {
    pub name: String,
    pub requires: Vec<(String, String, Pos)>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct MachineAst {
    pub name: String,
    pub strength: Option<Strength>,
    pub defaults_name: Option<String>,
    pub items: Vec<MachineItemAst>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub enum MachineItemAst {
    TypeDecl {
        name: String,
        def: Option<TypeDefAst>,
        pos: Pos,
    },
    StateDecl {
        name: String,
        ty: TypeExprAst,
        is_secret: bool,
        is_durable: bool,
        cap: Option<u64>,
        evict: EvictPolicy,
        init: ExprAst,
        pos: Pos,
    },
    BufferDecl {
        name: String,
        elem: BufferElem,
        count: u64,
        pos: Pos,
    },
    PartDecl {
        name: String,
        machine: String,
        type_args: Vec<TypeExprAst>,
        strength: Option<Strength>,
        allowed_effects: Vec<String>,
        pos: Pos,
    },
    EffectDecl {
        name: String,
        params: Vec<ParamAst>,
        pos: Pos,
    },
    ViewDecl {
        name: String,
        params: Vec<ParamAst>,
        ret_ty: Option<TypeExprAst>,
        body: ExprAst,
        pos: Pos,
    },
    InvariantDecl {
        name: Option<String>,
        expr: ExprAst,
        pos: Pos,
    },
    ContractDecl {
        name: Option<String>,
        clauses: Vec<ExprAst>,
        effect_equiv: Option<OverrideSpecAst>,
        pos: Pos,
    },
    OverrideDecl {
        law_name: String,
        spec: OverrideSpecAst,
        reason: String,
        pos: Pos,
    },
    RelaxationDecl {
        kind: RelaxationKind,
        name: String,
        condition: ExprAst,
        reason: String,
        pos: Pos,
    },
    EventDecl {
        name: String,
        auth: AuthAst,
        fuel_bound: u64,
        alloc_bound: u64,
        params: Vec<ParamAst>,
        stmts: Vec<EventStmtAst>,
        pos: Pos,
    },
    ScenarioDecl {
        kind: ScenarioKind,
        name: String,
        steps: Vec<(String, Vec<ExprAst>)>,
        assertion: ExprAst,
        pos: Pos,
    },
}

#[derive(Debug, Clone)]
pub enum AuthAst {
    Internal,
    Public,
    Guarded { pred: ExprAst, fail_reply: String },
    ImplicitStage4,
}

#[derive(Debug, Clone)]
pub struct ParamAst {
    pub name: String,
    pub ty: TypeExprAst,
    pub is_secret: bool,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub enum TypeDefAst {
    Alias(TypeExprAst),
    Range { lo: u64, hi: u64 },
    Enum(Vec<String>),
    Record(Vec<(String, TypeExprAst)>),
}

#[derive(Debug, Clone)]
pub enum TypeExprAst {
    Named { name: String, args: Vec<TypeExprAst> },
    Range { lo: u64, hi: u64 },
}

#[derive(Debug, Clone)]
pub enum OverrideSpecAst {
    WrappingMod(u32),
    AbsErr(ExprAst, ExprAst, u64),
    RelErr(ExprAst, ExprAst, u64, u64),
    DurableBeforeReply(u32),
    DirtyRect(u32),
    EphemeralCache,
    BrowserLocalOnly,
    SilentEviction,
    RedactedExport { domain: String, name: String },
    TotalDiv(i64),
}

#[derive(Debug, Clone)]
pub enum EventStmtAst {
    Choose {
        var: String,
        domain: ChooseDomAst,
        filter: Option<ExprAst>,
        pos: Pos,
    },
    Require {
        cond: ExprAst,
        else_reply: Option<ExprAst>,
        pos: Pos,
    },
    PartCall {
        part: String,
        event: String,
        args: Vec<ExprAst>,
        pos: Pos,
    },
    Next {
        target: NextTargetAst,
        value: ExprAst,
        pos: Pos,
    },
    Emit {
        effect: String,
        args: Vec<ExprAst>,
        pos: Pos,
    },
    Reply {
        value: ExprAst,
        pos: Pos,
    },
}

#[derive(Debug, Clone)]
pub enum ChooseDomAst {
    SetExpr(ExprAst),
    FiniteType(TypeExprAst),
}

#[derive(Debug, Clone)]
pub enum NextTargetAst {
    Field(String),
    Index { field: String, key: ExprAst },
    PartField { part: String, field: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AstUnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AstBinaryOp {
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
    InKeys,
    NotInKeys,
    SubsetEq,
    Add,
    Sub,
    Union,
    Diff,
    Mul,
    Div,
    Rem,
}

#[derive(Debug, Clone)]
pub enum ExprAst {
    Bool(bool),
    Int(i64),
    Bytes(Vec<u8>),
    Ident(String),
    ReplyHash(String),
    EmptyBraces,
    TypedEmptySet(TypeExprAst),
    TypedEmptyMap(TypeExprAst, TypeExprAst),
    TypedDomainAll(TypeExprAst),
    TypedEmptySeq(TypeExprAst),
    SetLit(Vec<ExprAst>),
    RecordLit(Vec<(String, ExprAst)>),
    SetComp {
        elem: Box<ExprAst>,
        binders: Vec<(String, Option<TypeExprAst>)>,
        src: Box<ExprAst>,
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
        op: AstUnaryOp,
        expr: Box<ExprAst>,
    },
    Binary {
        op: AstBinaryOp,
        lhs: Box<ExprAst>,
        rhs: Box<ExprAst>,
    },
    If {
        cond: Box<ExprAst>,
        then_branch: Box<ExprAst>,
        else_branch: Box<ExprAst>,
    },
}

#[derive(Debug, Clone)]
pub struct DeployAst {
    pub machine: String,
    pub target: String,
    pub limits: Vec<DeployLimitAst>,
    pub objective: Option<DeployObjectiveAst>,
    pub effect_equiv: Option<OverrideSpecAst>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct DeployLimitAst {
    pub metric: String,
    pub op: CmpOp,
    pub normalized_value: u64,
    pub raw_value: u64,
    pub unit: Option<String>,
    pub pos: Pos,
}

#[derive(Debug, Clone)]
pub struct DeployObjectiveAst {
    pub dir: OptDirection,
    pub metric: String,
    pub workload: String,
    pub budget_fuel: Option<u64>,
}

// ============================================================================
// Parser
// ============================================================================

pub fn parse_wrela(src: &str) -> Result<ProgramAst, ErrorSpan> {
    let toks = lex(src)?;
    let mut p = Parser { toks, idx: 0 };
    p.parse_program()
}

struct Parser {
    toks: Vec<Tok>,
    idx: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.toks[self.idx.min(self.toks.len() - 1)]
    }

    fn peek_n(&self, n: usize) -> &Tok {
        &self.toks[(self.idx + n).min(self.toks.len() - 1)]
    }

    fn bump(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.idx + 1 < self.toks.len() {
            self.idx += 1;
        }
        t
    }

    fn pos(&self) -> Pos {
        self.peek().pos
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokKind::Ident(s) if s == kw)
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.is_kw(kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(), ErrorSpan> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            let p = self.pos();
            Err(ErrorSpan::new(
                "E_PARSE",
                p.line,
                p.col,
                format!("expected keyword `{kw}`, found {:?}", self.peek().kind),
            ))
        }
    }

    fn expect_tok(&mut self, kind: TokKind) -> Result<(), ErrorSpan> {
        if self.peek().kind == kind {
            self.bump();
            Ok(())
        } else {
            let p = self.pos();
            Err(ErrorSpan::new(
                "E_PARSE",
                p.line,
                p.col,
                format!("expected {:?}, found {:?}", kind, self.peek().kind),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<String, ErrorSpan> {
        let t = self.bump();
        match t.kind {
            TokKind::Ident(s) => Ok(s),
            other => Err(ErrorSpan::new(
                "E_PARSE",
                t.pos.line,
                t.pos.col,
                format!("expected identifier, found {other:?}"),
            )),
        }
    }

    fn expect_int(&mut self) -> Result<u64, ErrorSpan> {
        let t = self.bump();
        match t.kind {
            TokKind::Int(v) => Ok(v),
            other => Err(ErrorSpan::new(
                "E_PARSE",
                t.pos.line,
                t.pos.col,
                format!("expected integer, found {other:?}"),
            )),
        }
    }

    fn expect_signed_int(&mut self) -> Result<i64, ErrorSpan> {
        let neg = if self.peek().kind == TokKind::Minus {
            self.bump();
            true
        } else {
            false
        };
        let p = self.pos();
        let v = self.expect_int()?;
        if neg {
            if v == (i64::MAX as u64) + 1 {
                Ok(i64::MIN)
            } else if v <= i64::MAX as u64 {
                Ok(-(v as i64))
            } else {
                Err(ErrorSpan::new("E_INT_OVERFLOW", p.line, p.col, "i64 underflow"))
            }
        } else if v <= i64::MAX as u64 {
            Ok(v as i64)
        } else {
            Err(ErrorSpan::new("E_INT_OVERFLOW", p.line, p.col, "i64 overflow"))
        }
    }

    fn expect_reason(&mut self) -> Result<String, ErrorSpan> {
        let t = self.bump();
        match t.kind {
            TokKind::Str(s) => {
                if !is_valid_reason(&s) {
                    return Err(ErrorSpan::new(
                        "E_INVALID_REASON",
                        t.pos.line,
                        t.pos.col,
                        "reason must be printable ASCII without backticks and <= 256 bytes",
                    ));
                }
                Ok(s)
            }
            other => Err(ErrorSpan::new(
                "E_PARSE",
                t.pos.line,
                t.pos.col,
                format!("expected reason string literal, found {other:?}"),
            )),
        }
    }

    fn parse_program(&mut self) -> Result<ProgramAst, ErrorSpan> {
        let mut uses = Vec::new();
        let mut project_defaults = Vec::new();
        let mut machines = Vec::new();
        let mut deploys = Vec::new();
        while self.peek().kind != TokKind::Eof {
            if self.is_kw("use") {
                uses.push(self.parse_use()?);
            } else if self.is_kw("project_defaults") {
                project_defaults.push(self.parse_project_defaults()?);
            } else if self.is_kw("machine") {
                machines.push(self.parse_machine()?);
            } else if self.is_kw("deploy") {
                deploys.push(self.parse_deploy()?);
            } else {
                let p = self.pos();
                return Err(ErrorSpan::new(
                    "E_PARSE",
                    p.line,
                    p.col,
                    format!("unexpected top-level token {:?}", self.peek().kind),
                ));
            }
        }
        Ok(ProgramAst {
            uses,
            project_defaults,
            machines,
            deploys,
        })
    }

    fn parse_use(&mut self) -> Result<UseDeclAst, ErrorSpan> {
        let pos = self.pos();
        self.expect_kw("use")?;
        let domain = self.expect_ident()?;
        self.expect_tok(TokKind::Dot)?;
        let name = self.expect_ident()?;
        let alias = if self.eat_kw("as") {
            self.expect_ident()?
        } else {
            name.clone()
        };
        Ok(UseDeclAst {
            domain,
            name,
            alias,
            pos,
        })
    }

    fn parse_project_defaults(&mut self) -> Result<ProjectDefaultsAst, ErrorSpan> {
        let pos = self.pos();
        self.expect_kw("project_defaults")?;
        let name = self.expect_ident()?;
        self.expect_kw("extends")?;
        let base = self.expect_ident()?;
        if base != "SafeDefaultsV1" {
            return Err(ErrorSpan::new(
                "E_DEFAULTS_WEAKENED",
                pos.line,
                pos.col,
                format!("project_defaults must extend SafeDefaultsV1, got `{base}`"),
            ));
        }
        self.expect_tok(TokKind::LBrace)?;
        let mut requires = Vec::new();
        while self.peek().kind != TokKind::RBrace {
            let rpos = self.pos();
            if self.is_kw("override") {
                return Err(ErrorSpan::new(
                    "E_DEFAULTS_WEAKENED",
                    rpos.line,
                    rpos.col,
                    "project_defaults cannot contain override declarations",
                ));
            }
            self.expect_kw("require")?;
            let dom = self.expect_ident()?;
            if self.peek().kind != TokKind::Dot {
                return Err(ErrorSpan::new(
                    "E_UNPINNED_DOMAIN_MATH",
                    rpos.line,
                    rpos.col,
                    "project_defaults require must reference a pinned `domain.name` predicate",
                ));
            }
            self.bump();
            let pred = self.expect_ident()?;
            requires.push((dom, pred, rpos));
        }
        self.expect_tok(TokKind::RBrace)?;
        Ok(ProjectDefaultsAst {
            name,
            requires,
            pos,
        })
    }

    fn parse_strength(&mut self) -> Result<Strength, ErrorSpan> {
        let p = self.pos();
        let s = self.expect_ident()?;
        Strength::from_str_name(&s).ok_or_else(|| {
            ErrorSpan::new(
                "E_PARSE",
                p.line,
                p.col,
                format!("unknown strength `{s}`"),
            )
        })
    }

    fn parse_machine(&mut self) -> Result<MachineAst, ErrorSpan> {
        let pos = self.pos();
        self.expect_kw("machine")?;
        let name = self.expect_ident()?;
        let mut strength = None;
        let mut defaults_name = None;
        loop {
            if self.eat_kw("strength") {
                strength = Some(self.parse_strength()?);
            } else if self.eat_kw("defaults") {
                defaults_name = Some(self.expect_ident()?);
            } else {
                break;
            }
        }
        self.expect_tok(TokKind::LBrace)?;
        let mut items = Vec::new();
        while self.peek().kind != TokKind::RBrace {
            items.push(self.parse_machine_item()?);
        }
        self.expect_tok(TokKind::RBrace)?;
        Ok(MachineAst {
            name,
            strength,
            defaults_name,
            items,
            pos,
        })
    }

    fn parse_machine_item(&mut self) -> Result<MachineItemAst, ErrorSpan> {
        let pos = self.pos();
        if self.is_kw("type") {
            self.bump();
            let name = self.expect_ident()?;
            let def = if self.peek().kind == TokKind::Eq {
                self.bump();
                Some(self.parse_type_def()?)
            } else {
                None
            };
            return Ok(MachineItemAst::TypeDecl { name, def, pos });
        }
        if self.is_kw("secret") || self.is_kw("durable") || self.is_kw("state") {
            let is_secret = self.eat_kw("secret");
            let is_durable = self.eat_kw("durable");
            let is_secret = is_secret || self.eat_kw("secret");
            self.expect_kw("state")?;
            let name = self.expect_ident()?;
            self.expect_tok(TokKind::Colon)?;
            let ty = self.parse_type_expr()?;
            let mut cap = None;
            let mut evict = EvictPolicy::Reject;
            if self.eat_kw("cap") {
                cap = Some(self.expect_int()?);
                if self.eat_kw("evict") {
                    let ep = self.pos();
                    let ev_s = self.expect_ident()?;
                    evict = EvictPolicy::from_str_name(&ev_s).ok_or_else(|| {
                        ErrorSpan::new("E_PARSE", ep.line, ep.col, format!("unknown evict policy `{ev_s}`"))
                    })?;
                }
            }
            self.expect_tok(TokKind::Eq)?;
            let init = self.parse_expr()?;
            return Ok(MachineItemAst::StateDecl {
                name,
                ty,
                is_secret,
                is_durable,
                cap,
                evict,
                init,
                pos,
            });
        }
        if self.is_kw("buffer") {
            self.bump();
            let name = self.expect_ident()?;
            self.expect_tok(TokKind::Colon)?;
            let ep = self.pos();
            let elem_s = self.expect_ident()?;
            let elem = BufferElem::from_str_name(&elem_s).ok_or_else(|| {
                ErrorSpan::new("E_PARSE", ep.line, ep.col, format!("invalid buffer elem `{elem_s}`"))
            })?;
            self.expect_tok(TokKind::LBracket)?;
            let count = self.expect_int()?;
            self.expect_tok(TokKind::RBracket)?;
            return Ok(MachineItemAst::BufferDecl {
                name,
                elem,
                count,
                pos,
            });
        }
        if self.is_kw("part") {
            self.bump();
            let name = self.expect_ident()?;
            self.expect_tok(TokKind::Colon)?;
            let machine = self.expect_ident()?;
            let mut type_args = Vec::new();
            if self.peek().kind == TokKind::Lt {
                self.bump();
                while self.peek().kind != TokKind::Gt {
                    type_args.push(self.parse_type_expr()?);
                    if self.peek().kind == TokKind::Comma {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_tok(TokKind::Gt)?;
            }
            let strength = if self.eat_kw("strength") {
                Some(self.parse_strength()?)
            } else {
                None
            };
            let mut allowed_effects = Vec::new();
            if self.eat_kw("allows") {
                self.expect_tok(TokKind::LBracket)?;
                while self.peek().kind != TokKind::RBracket {
                    allowed_effects.push(self.expect_ident()?);
                    if self.peek().kind == TokKind::Comma {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_tok(TokKind::RBracket)?;
            }
            return Ok(MachineItemAst::PartDecl {
                name,
                machine,
                type_args,
                strength,
                allowed_effects,
                pos,
            });
        }
        if self.is_kw("effect") {
            self.bump();
            let name = self.expect_ident()?;
            let params = self.parse_param_list()?;
            return Ok(MachineItemAst::EffectDecl { name, params, pos });
        }
        if self.is_kw("view") {
            self.bump();
            let name = self.expect_ident()?;
            let params = if self.peek().kind == TokKind::LParen {
                self.parse_param_list()?
            } else {
                Vec::new()
            };
            let ret_ty = if self.peek().kind == TokKind::Colon {
                self.bump();
                Some(self.parse_type_expr()?)
            } else {
                None
            };
            self.expect_tok(TokKind::Eq)?;
            let body = self.parse_expr()?;
            return Ok(MachineItemAst::ViewDecl {
                name,
                params,
                ret_ty,
                body,
                pos,
            });
        }
        if self.is_kw("invariant") {
            self.bump();
            let name = if matches!(self.peek().kind, TokKind::Ident(_))
                && self.peek_n(1).kind == TokKind::Colon
            {
                let n = self.expect_ident()?;
                self.bump();
                Some(n)
            } else {
                None
            };
            let expr = self.parse_expr()?;
            return Ok(MachineItemAst::InvariantDecl { name, expr, pos });
        }
        if self.is_kw("contract") {
            self.bump();
            let name = if matches!(self.peek().kind, TokKind::Ident(_)) {
                Some(self.expect_ident()?)
            } else {
                None
            };
            self.expect_tok(TokKind::LBrace)?;
            let mut clauses = Vec::new();
            let mut effect_equiv = None;
            while self.peek().kind != TokKind::RBrace {
                if self.eat_kw("effect_equiv") {
                    effect_equiv = Some(self.parse_legacy_effect_equiv()?);
                } else {
                    self.expect_kw("require")?;
                    clauses.push(self.parse_expr()?);
                }
            }
            self.expect_tok(TokKind::RBrace)?;
            return Ok(MachineItemAst::ContractDecl {
                name,
                clauses,
                effect_equiv,
                pos,
            });
        }
        if self.is_kw("override") {
            self.bump();
            let law_name = self.expect_ident()?;
            self.expect_kw("with")?;
            let spec = self.parse_override_spec()?;
            if !self.eat_kw("reason") {
                self.expect_kw("because")?;
            }
            let reason = self.expect_reason()?;
            return Ok(MachineItemAst::OverrideDecl {
                law_name,
                spec,
                reason,
                pos,
            });
        }
        if self.is_kw("relax")
            || self.is_kw("choose")
            || self.is_kw("approx")
            || self.is_kw("terminal")
            || self.is_kw("allow_behavior")
        {
            let _ = self.eat_kw("relax");
            let kp = self.pos();
            let ks = self.expect_ident()?;
            let kind = RelaxationKind::from_str_name(&ks).ok_or_else(|| {
                ErrorSpan::new("E_PARSE", kp.line, kp.col, format!("unknown relaxation kind `{ks}`"))
            })?;
            let name = self.expect_ident()?;
            self.expect_kw("when")?;
            let condition = self.parse_expr()?;
            if !self.eat_kw("because") {
                self.expect_kw("reason")?;
            }
            let reason = self.expect_reason()?;
            return Ok(MachineItemAst::RelaxationDecl {
                kind,
                name,
                condition,
                reason,
                pos,
            });
        }
        if self.is_kw("witness") || self.is_kw("forbid") {
            let kind = if self.eat_kw("witness") {
                ScenarioKind::Witness
            } else {
                self.expect_kw("forbid")?;
                ScenarioKind::Forbid
            };
            let name = self.expect_ident()?;
            self.expect_tok(TokKind::LBrace)?;
            let mut steps = Vec::new();
            let mut assertion = None;
            while self.peek().kind != TokKind::RBrace {
                if kind == ScenarioKind::Witness && self.eat_kw("expect") {
                    assertion = Some(self.parse_expr()?);
                    break;
                }
                if kind == ScenarioKind::Forbid && self.eat_kw("forbid") {
                    assertion = Some(self.parse_expr()?);
                    break;
                }
                let ev = self.expect_ident()?;
                let args = self.parse_arg_list()?;
                steps.push((ev, args));
            }
            self.expect_tok(TokKind::RBrace)?;
            let assertion = assertion.ok_or_else(|| {
                ErrorSpan::new(
                    "E_PARSE",
                    pos.line,
                    pos.col,
                    "scenario missing trailing `expect` or `forbid` assertion",
                )
            })?;
            return Ok(MachineItemAst::ScenarioDecl {
                kind,
                name,
                steps,
                assertion,
                pos,
            });
        }
        if self.is_kw("internal") || self.is_kw("on") {
            let is_internal = self.eat_kw("internal");
            self.expect_kw("on")?;
            let name = self.expect_ident()?;
            let params = self.parse_param_list()?;
            let auth = if is_internal {
                AuthAst::Internal
            } else if self.eat_kw("auth") {
                if self.eat_kw("public") {
                    AuthAst::Public
                } else {
                    let pred = self.parse_expr()?;
                    self.expect_kw("else")?;
                    let fail_reply = self.expect_ident()?;
                    AuthAst::Guarded { pred, fail_reply }
                }
            } else {
                AuthAst::ImplicitStage4
            };
            let (fuel_bound, alloc_bound) = if self.eat_kw("within") {
                let f = self.expect_int()?;
                self.expect_kw("fuel")?;
                self.expect_kw("and")?;
                let a = self.expect_int()?;
                self.expect_kw("bytes")?;
                (f, a)
            } else {
                (0, 0)
            };
            self.expect_tok(TokKind::LBrace)?;
            let mut stmts = Vec::new();
            while self.peek().kind != TokKind::RBrace {
                stmts.push(self.parse_event_stmt()?);
            }
            self.expect_tok(TokKind::RBrace)?;
            return Ok(MachineItemAst::EventDecl {
                name,
                auth,
                fuel_bound,
                alloc_bound,
                params,
                stmts,
                pos,
            });
        }
        Err(ErrorSpan::new(
            "E_PARSE",
            pos.line,
            pos.col,
            format!("unexpected machine item {:?}", self.peek().kind),
        ))
    }

    fn parse_legacy_effect_equiv(&mut self) -> Result<OverrideSpecAst, ErrorSpan> {
        let p = self.pos();
        let kw = self.expect_ident()?;
        match kw.as_str() {
            "durable_before_reply" => {
                self.expect_tok(TokKind::LParen)?;
                self.expect_kw("max_batch_ticks")?;
                self.expect_tok(TokKind::Eq)?;
                let ticks = self.expect_int()? as u32;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::DurableBeforeReply(ticks))
            }
            "dirty_rect" => {
                self.expect_tok(TokKind::LParen)?;
                self.expect_kw("pixel_tolerance")?;
                self.expect_tok(TokKind::Eq)?;
                let tol = self.expect_int()? as u32;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::DirtyRect(tol))
            }
            _ => Err(ErrorSpan::new(
                "E_PARSE",
                p.line,
                p.col,
                format!("unknown effect_equiv spec `{kw}`"),
            )),
        }
    }

    fn parse_override_spec(&mut self) -> Result<OverrideSpecAst, ErrorSpan> {
        let p = self.pos();
        let kw = self.expect_ident()?;
        match kw.as_str() {
            "wrapping_mod" => {
                self.expect_tok(TokKind::LParen)?;
                let bits = self.expect_int()? as u32;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::WrappingMod(bits))
            }
            "abs_err" => {
                self.expect_tok(TokKind::LParen)?;
                let a = self.parse_expr()?;
                self.expect_tok(TokKind::Comma)?;
                let b = self.parse_expr()?;
                self.expect_tok(TokKind::Comma)?;
                let bound = self.expect_int()?;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::AbsErr(a, b, bound))
            }
            "rel_err" => {
                self.expect_tok(TokKind::LParen)?;
                let a = self.parse_expr()?;
                self.expect_tok(TokKind::Comma)?;
                let b = self.parse_expr()?;
                self.expect_tok(TokKind::Comma)?;
                let num = self.expect_int()?;
                self.expect_tok(TokKind::Comma)?;
                let den = self.expect_int()?;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::RelErr(a, b, num, den))
            }
            "durable_before_reply" => {
                self.expect_tok(TokKind::LParen)?;
                self.expect_kw("max_batch_ticks")?;
                self.expect_tok(TokKind::Eq)?;
                let ticks = self.expect_int()? as u32;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::DurableBeforeReply(ticks))
            }
            "dirty_rect" => {
                self.expect_tok(TokKind::LParen)?;
                self.expect_kw("pixel_tolerance")?;
                self.expect_tok(TokKind::Eq)?;
                let tol = self.expect_int()? as u32;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::DirtyRect(tol))
            }
            "ephemeral_cache" => Ok(OverrideSpecAst::EphemeralCache),
            "browser_local_only" => Ok(OverrideSpecAst::BrowserLocalOnly),
            "silent_eviction" => Ok(OverrideSpecAst::SilentEviction),
            "redacted_export" => {
                self.expect_tok(TokKind::LParen)?;
                self.expect_kw("via")?;
                self.expect_tok(TokKind::Eq)?;
                let domain = self.expect_ident()?;
                self.expect_tok(TokKind::Dot)?;
                let name = self.expect_ident()?;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::RedactedExport { domain, name })
            }
            "total_div" => {
                self.expect_tok(TokKind::LParen)?;
                self.expect_kw("div_zero")?;
                self.expect_tok(TokKind::Eq)?;
                let dz = self.expect_signed_int()?;
                self.expect_tok(TokKind::RParen)?;
                Ok(OverrideSpecAst::TotalDiv(dz))
            }
            _ => Err(ErrorSpan::new(
                "E_PARSE",
                p.line,
                p.col,
                format!("unknown override spec `{kw}`"),
            )),
        }
    }

    fn parse_param_list(&mut self) -> Result<Vec<ParamAst>, ErrorSpan> {
        self.expect_tok(TokKind::LParen)?;
        let mut params = Vec::new();
        while self.peek().kind != TokKind::RParen {
            let pos = self.pos();
            let name = self.expect_ident()?;
            self.expect_tok(TokKind::Colon)?;
            let is_secret = self.eat_kw("secret");
            let ty = self.parse_type_expr()?;
            params.push(ParamAst {
                name,
                ty,
                is_secret,
                pos,
            });
            if self.peek().kind == TokKind::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect_tok(TokKind::RParen)?;
        Ok(params)
    }

    fn parse_arg_list(&mut self) -> Result<Vec<ExprAst>, ErrorSpan> {
        self.expect_tok(TokKind::LParen)?;
        let mut args = Vec::new();
        while self.peek().kind != TokKind::RParen {
            args.push(self.parse_expr()?);
            if self.peek().kind == TokKind::Comma {
                self.bump();
            } else {
                break;
            }
        }
        self.expect_tok(TokKind::RParen)?;
        Ok(args)
    }

    fn parse_type_def(&mut self) -> Result<TypeDefAst, ErrorSpan> {
        if self.peek().kind == TokKind::LBrace {
            self.bump();
            let mut fields = Vec::new();
            while self.peek().kind != TokKind::RBrace {
                let fn_ = self.expect_ident()?;
                self.expect_tok(TokKind::Colon)?;
                let ft = self.parse_type_expr()?;
                fields.push((fn_, ft));
                if self.peek().kind == TokKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect_tok(TokKind::RBrace)?;
            return Ok(TypeDefAst::Record(fields));
        }
        if matches!(self.peek().kind, TokKind::Int(_)) {
            let lo = self.expect_int()?;
            self.expect_tok(TokKind::DotDot)?;
            let hi = self.expect_int()?;
            return Ok(TypeDefAst::Range { lo, hi });
        }
        if self.is_kw("enum") {
            self.bump();
            self.expect_tok(TokKind::LBrace)?;
            let mut vs = Vec::new();
            while self.peek().kind != TokKind::RBrace {
                vs.push(self.expect_ident()?);
                if self.peek().kind == TokKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect_tok(TokKind::RBrace)?;
            return Ok(TypeDefAst::Enum(vs));
        }
        if matches!(self.peek().kind, TokKind::Ident(_)) && self.peek_n(1).kind == TokKind::Pipe {
            let mut vs = vec![self.expect_ident()?];
            while self.peek().kind == TokKind::Pipe {
                self.bump();
                vs.push(self.expect_ident()?);
            }
            return Ok(TypeDefAst::Enum(vs));
        }
        Ok(TypeDefAst::Alias(self.parse_type_expr()?))
    }

    fn parse_type_expr(&mut self) -> Result<TypeExprAst, ErrorSpan> {
        if matches!(self.peek().kind, TokKind::Int(_)) {
            let lo = self.expect_int()?;
            self.expect_tok(TokKind::DotDot)?;
            let hi = self.expect_int()?;
            return Ok(TypeExprAst::Range { lo, hi });
        }
        let name = self.expect_ident()?;
        let mut args = Vec::new();
        if self.peek().kind == TokKind::Lt {
            self.bump();
            while self.peek().kind != TokKind::Gt {
                args.push(self.parse_type_expr()?);
                if self.peek().kind == TokKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect_tok(TokKind::Gt)?;
        }
        Ok(TypeExprAst::Named { name, args })
    }

    fn parse_event_stmt(&mut self) -> Result<EventStmtAst, ErrorSpan> {
        let pos = self.pos();
        if self.eat_kw("choose") {
            let var = self.expect_ident()?;
            let domain = if self.eat_kw("in") {
                ChooseDomAst::SetExpr(self.parse_expr()?)
            } else {
                self.expect_tok(TokKind::Colon)?;
                ChooseDomAst::FiniteType(self.parse_type_expr()?)
            };
            let filter = if self.eat_kw("where") || self.eat_kw("if") {
                Some(self.parse_expr()?)
            } else {
                None
            };
            return Ok(EventStmtAst::Choose {
                var,
                domain,
                filter,
                pos,
            });
        }
        if self.eat_kw("require") {
            let cond = self.parse_expr()?;
            let else_reply = if self.eat_kw("else") {
                Some(self.parse_expr()?)
            } else {
                None
            };
            return Ok(EventStmtAst::Require {
                cond,
                else_reply,
                pos,
            });
        }
        if self.eat_kw("next") {
            let field = self.expect_ident()?;
            let target = if self.peek().kind == TokKind::LBracket {
                self.bump();
                let key = self.parse_expr()?;
                self.expect_tok(TokKind::RBracket)?;
                NextTargetAst::Index { field, key }
            } else if self.peek().kind == TokKind::Dot {
                self.bump();
                let pfield = self.expect_ident()?;
                NextTargetAst::PartField {
                    part: field,
                    field: pfield,
                }
            } else {
                NextTargetAst::Field(field)
            };
            self.expect_tok(TokKind::Eq)?;
            let value = self.parse_expr()?;
            return Ok(EventStmtAst::Next { target, value, pos });
        }
        if self.eat_kw("emit") {
            let effect = self.expect_ident()?;
            let args = self.parse_arg_list()?;
            return Ok(EventStmtAst::Emit { effect, args, pos });
        }
        if self.eat_kw("reply") {
            let value = self.parse_expr()?;
            return Ok(EventStmtAst::Reply { value, pos });
        }
        // Part call: `part.event(args)`
        if matches!(self.peek().kind, TokKind::Ident(_)) && self.peek_n(1).kind == TokKind::Dot {
            let part = self.expect_ident()?;
            self.bump();
            let event = self.expect_ident()?;
            let args = self.parse_arg_list()?;
            return Ok(EventStmtAst::PartCall {
                part,
                event,
                args,
                pos,
            });
        }
        Err(ErrorSpan::new(
            "E_PARSE",
            pos.line,
            pos.col,
            format!("unexpected event statement {:?}", self.peek().kind),
        ))
    }

    fn parse_deploy(&mut self) -> Result<DeployAst, ErrorSpan> {
        let pos = self.pos();
        self.expect_kw("deploy")?;
        let machine = self.expect_ident()?;
        self.expect_kw("on")?;
        let mut target = self.expect_ident()?;
        while self.peek().kind == TokKind::Dot {
            self.bump();
            target.push('.');
            target.push_str(&self.expect_ident()?);
        }
        self.expect_tok(TokKind::LBrace)?;
        let mut limits = Vec::new();
        let mut objective = None;
        let mut effect_equiv = None;
        while self.peek().kind != TokKind::RBrace {
            let cpos = self.pos();
            if self.eat_kw("require") {
                let metric = self.expect_ident()?;
                let op = match self.bump().kind {
                    TokKind::Le => CmpOp::Le,
                    TokKind::Lt => CmpOp::Lt,
                    TokKind::Ge => CmpOp::Ge,
                    TokKind::Gt => CmpOp::Gt,
                    TokKind::EqEq => CmpOp::Eq,
                    other => {
                        return Err(ErrorSpan::new(
                            "E_PARSE",
                            cpos.line,
                            cpos.col,
                            format!("expected comparison op, found {other:?}"),
                        ));
                    }
                };
                let raw_value = self.expect_int()?;
                let (normalized_value, unit) = match &self.peek().kind {
                    TokKind::Ident(u)
                        if matches!(
                            u.as_str(),
                            "B" | "bytes" | "KiB" | "MiB" | "GiB" | "fuel" | "ms"
                        ) =>
                    {
                        let u = self.expect_ident()?;
                        let mult = match u.as_str() {
                            "KiB" => 1024u64,
                            "MiB" => 1024 * 1024,
                            "GiB" => 1024 * 1024 * 1024,
                            _ => 1,
                        };
                        (raw_value.saturating_mul(mult), Some(u))
                    }
                    _ => (raw_value, None),
                };
                limits.push(DeployLimitAst {
                    metric,
                    op,
                    normalized_value,
                    raw_value,
                    unit,
                    pos: cpos,
                });
            } else if self.eat_kw("effect_equiv") {
                effect_equiv = Some(self.parse_legacy_effect_equiv()?);
            } else if self.is_kw("maximize") || self.is_kw("minimize") {
                let dir = if self.eat_kw("maximize") {
                    OptDirection::Maximize
                } else {
                    self.expect_kw("minimize")?;
                    OptDirection::Minimize
                };
                let metric = self.expect_ident()?;
                self.expect_kw("over")?;
                let workload = self.expect_ident()?;
                let budget_fuel = if self.eat_kw("within") {
                    let b = self.expect_int()?;
                    self.expect_kw("fuel")?;
                    Some(b)
                } else {
                    None
                };
                objective = Some(DeployObjectiveAst {
                    dir,
                    metric,
                    workload,
                    budget_fuel,
                });
            } else {
                return Err(ErrorSpan::new(
                    "E_PARSE",
                    cpos.line,
                    cpos.col,
                    format!("unexpected deploy clause {:?}", self.peek().kind),
                ));
            }
        }
        self.expect_tok(TokKind::RBrace)?;
        Ok(DeployAst {
            machine,
            target,
            limits,
            objective,
            effect_equiv,
            pos,
        })
    }

    // ------------------------------------------------------------------------
    // Expressions (precedence levels 0..=7 matching Lock 2 §2.3)
    // ------------------------------------------------------------------------

    fn parse_expr(&mut self) -> Result<ExprAst, ErrorSpan> {
        if self.eat_kw("if") {
            let cond = self.parse_expr()?;
            self.expect_kw("then")?;
            let then_b = self.parse_expr()?;
            self.expect_kw("else")?;
            let else_b = self.parse_expr()?;
            return Ok(ExprAst::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_b),
                else_branch: Box::new(else_b),
            });
        }
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<ExprAst, ErrorSpan> {
        let mut lhs = self.parse_and()?;
        while self.eat_kw("or") {
            let rhs = self.parse_and()?;
            lhs = ExprAst::Binary {
                op: AstBinaryOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<ExprAst, ErrorSpan> {
        let mut lhs = self.parse_not()?;
        while self.eat_kw("and") {
            let rhs = self.parse_not()?;
            lhs = ExprAst::Binary {
                op: AstBinaryOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_not(&mut self) -> Result<ExprAst, ErrorSpan> {
        if self.eat_kw("not") {
            let inner = self.parse_not()?;
            return Ok(ExprAst::Unary {
                op: AstUnaryOp::Not,
                expr: Box::new(inner),
            });
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<ExprAst, ErrorSpan> {
        let lhs = self.parse_add()?;
        let op = match &self.peek().kind {
            TokKind::EqEq => Some(AstBinaryOp::Eq),
            TokKind::BangEq => Some(AstBinaryOp::Ne),
            TokKind::Lt => Some(AstBinaryOp::Lt),
            TokKind::Le => Some(AstBinaryOp::Le),
            TokKind::Gt => Some(AstBinaryOp::Gt),
            TokKind::Ge => Some(AstBinaryOp::Ge),
            TokKind::Ident(s) => match s.as_str() {
                "in" => Some(AstBinaryOp::In),
                "not_in" => Some(AstBinaryOp::NotIn),
                "in_keys" => Some(AstBinaryOp::InKeys),
                "not_in_keys" => Some(AstBinaryOp::NotInKeys),
                "subseteq" => Some(AstBinaryOp::SubsetEq),
                "not" if matches!(&self.peek_n(1).kind, TokKind::Ident(s2) if s2 == "in") => {
                    self.bump();
                    Some(AstBinaryOp::NotIn)
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(op) = op {
            self.bump();
            let rhs = self.parse_add()?;
            Ok(ExprAst::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            })
        } else {
            Ok(lhs)
        }
    }

    fn parse_add(&mut self) -> Result<ExprAst, ErrorSpan> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match &self.peek().kind {
                TokKind::Plus => Some(AstBinaryOp::Add),
                TokKind::Minus => Some(AstBinaryOp::Sub),
                TokKind::Ident(s) if s == "union" => Some(AstBinaryOp::Union),
                TokKind::Ident(s) if s == "diff" => Some(AstBinaryOp::Diff),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_mul()?;
                lhs = ExprAst::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<ExprAst, ErrorSpan> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokKind::Star => Some(AstBinaryOp::Mul),
                TokKind::Slash => Some(AstBinaryOp::Div),
                TokKind::Percent => Some(AstBinaryOp::Rem),
                _ => None,
            };
            if let Some(op) = op {
                self.bump();
                let rhs = self.parse_unary()?;
                lhs = ExprAst::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                };
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<ExprAst, ErrorSpan> {
        if self.peek().kind == TokKind::Minus {
            self.bump();
            let inner = self.parse_unary()?;
            return Ok(ExprAst::Unary {
                op: AstUnaryOp::Neg,
                expr: Box::new(inner),
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<ExprAst, ErrorSpan> {
        let mut expr = self.parse_atom()?;
        loop {
            match self.peek().kind {
                TokKind::Dot => {
                    self.bump();
                    let field = self.expect_ident()?;
                    expr = ExprAst::Field {
                        base: Box::new(expr),
                        field,
                    };
                }
                TokKind::LParen => {
                    let args = self.parse_arg_list()?;
                    expr = ExprAst::Call {
                        callee: Box::new(expr),
                        args,
                    };
                }
                TokKind::LBracket => {
                    self.bump();
                    let key = self.parse_expr()?;
                    self.expect_tok(TokKind::RBracket)?;
                    expr = ExprAst::Index {
                        base: Box::new(expr),
                        key: Box::new(key),
                    };
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_atom(&mut self) -> Result<ExprAst, ErrorSpan> {
        let p = self.pos();
        match self.peek().kind.clone() {
            TokKind::Int(v) => {
                self.bump();
                Ok(ExprAst::Int(v as i64))
            }
            TokKind::Str(s) => {
                self.bump();
                Ok(ExprAst::Bytes(s.into_bytes()))
            }
            TokKind::Hash => {
                self.bump();
                let v = self.expect_ident()?;
                Ok(ExprAst::ReplyHash(v))
            }
            TokKind::LParen => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect_tok(TokKind::RParen)?;
                Ok(e)
            }
            TokKind::LBrace => self.parse_brace_expr(),
            TokKind::Ident(ref s) => match s.as_str() {
                "true" => {
                    self.bump();
                    Ok(ExprAst::Bool(true))
                }
                "false" => {
                    self.bump();
                    Ok(ExprAst::Bool(false))
                }
                "bytes_hex" if self.peek_n(1).kind == TokKind::LParen => {
                    self.bump();
                    self.bump();
                    let sp = self.pos();
                    let t = self.bump();
                    let hex = match t.kind {
                        TokKind::Str(h) => h,
                        other => {
                            return Err(ErrorSpan::new(
                                "E_PARSE",
                                sp.line,
                                sp.col,
                                format!("bytes_hex expects string literal, found {other:?}"),
                            ));
                        }
                    };
                    self.expect_tok(TokKind::RParen)?;
                    let raw = hex_to_bytes(&hex).ok_or_else(|| {
                        ErrorSpan::new("E_PARSE", sp.line, sp.col, "invalid hex in bytes_hex")
                    })?;
                    Ok(ExprAst::Bytes(raw))
                }
                "empty_set" if self.peek_n(1).kind == TokKind::Lt => {
                    self.bump();
                    self.bump();
                    let t = self.parse_type_expr()?;
                    self.expect_tok(TokKind::Gt)?;
                    Ok(ExprAst::TypedEmptySet(t))
                }
                "empty_map" if self.peek_n(1).kind == TokKind::Lt => {
                    self.bump();
                    self.bump();
                    let k = self.parse_type_expr()?;
                    self.expect_tok(TokKind::Comma)?;
                    let v = self.parse_type_expr()?;
                    self.expect_tok(TokKind::Gt)?;
                    Ok(ExprAst::TypedEmptyMap(k, v))
                }
                "all" if self.peek_n(1).kind == TokKind::Lt => {
                    self.bump();
                    self.bump();
                    let t = self.parse_type_expr()?;
                    self.expect_tok(TokKind::Gt)?;
                    Ok(ExprAst::TypedDomainAll(t))
                }
                "empty_seq" if self.peek_n(1).kind == TokKind::Lt => {
                    self.bump();
                    self.bump();
                    let t = self.parse_type_expr()?;
                    self.expect_tok(TokKind::Gt)?;
                    Ok(ExprAst::TypedEmptySeq(t))
                }
                _ => {
                    let id = self.expect_ident()?;
                    Ok(ExprAst::Ident(id))
                }
            },
            other => Err(ErrorSpan::new(
                "E_PARSE",
                p.line,
                p.col,
                format!("unexpected expression token {other:?}"),
            )),
        }
    }

    fn parse_brace_expr(&mut self) -> Result<ExprAst, ErrorSpan> {
        self.expect_tok(TokKind::LBrace)?;
        if self.peek().kind == TokKind::RBrace {
            self.bump();
            return Ok(ExprAst::EmptyBraces);
        }
        // Record literal: `{ field: expr, ... }`
        if matches!(self.peek().kind, TokKind::Ident(_)) && self.peek_n(1).kind == TokKind::Colon {
            let mut fields = Vec::new();
            while self.peek().kind != TokKind::RBrace {
                let k = self.expect_ident()?;
                self.expect_tok(TokKind::Colon)?;
                let v = self.parse_expr()?;
                fields.push((k, v));
                if self.peek().kind == TokKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect_tok(TokKind::RBrace)?;
            return Ok(ExprAst::RecordLit(fields));
        }
        let first = self.parse_expr()?;
        // Stage 4 SetComp: `{ elem for (a, b) in src [if filter] }`
        if self.eat_kw("for") {
            let mut binders = Vec::new();
            if self.peek().kind == TokKind::LParen {
                self.bump();
                while self.peek().kind != TokKind::RParen {
                    let bn = self.expect_ident()?;
                    binders.push((bn, None));
                    if self.peek().kind == TokKind::Comma {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_tok(TokKind::RParen)?;
            } else {
                let bn = self.expect_ident()?;
                binders.push((bn, None));
            }
            self.expect_kw("in")?;
            let src = self.parse_expr()?;
            let filter = if self.eat_kw("if") || self.eat_kw("where") {
                Some(Box::new(self.parse_expr()?))
            } else {
                None
            };
            self.expect_tok(TokKind::RBrace)?;
            return Ok(ExprAst::SetComp {
                elem: Box::new(first),
                binders,
                src: Box::new(src),
                filter,
            });
        }
        // Stage 5 CNL-style SetComp: `{ elem | a: T, b: U in src [where filter] }`
        if self.peek().kind == TokKind::Pipe {
            self.bump();
            let mut binders = Vec::new();
            loop {
                let bn = self.expect_ident()?;
                let bt = if self.peek().kind == TokKind::Colon {
                    self.bump();
                    Some(self.parse_type_expr()?)
                } else {
                    None
                };
                binders.push((bn, bt));
                if self.peek().kind == TokKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect_kw("in")?;
            let src = self.parse_expr()?;
            let filter = if self.eat_kw("where") || self.eat_kw("if") {
                Some(Box::new(self.parse_expr()?))
            } else {
                None
            };
            self.expect_tok(TokKind::RBrace)?;
            return Ok(ExprAst::SetComp {
                elem: Box::new(first),
                binders,
                src: Box::new(src),
                filter,
            });
        }
        // Set literal: `{ e1, e2, ... }`
        let mut elems = vec![first];
        while self.peek().kind == TokKind::Comma {
            self.bump();
            if self.peek().kind == TokKind::RBrace {
                break;
            }
            elems.push(self.parse_expr()?);
        }
        self.expect_tok(TokKind::RBrace)?;
        Ok(ExprAst::SetLit(elems))
    }
}
