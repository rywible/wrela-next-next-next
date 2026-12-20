use std::fmt;

use crate::ast::{
    BinaryOp, BufferElemAst, ChooseDomainAst, CmpOp, DeployAst, DeployClauseAst, EffectEquivAst,
    EventStmtAst, ExprAst, MachineAst, MachineItemAst, NextTargetAst, OptDirection, ParamAst,
    ProgramAst, TypeDefAst, TypeExprAst, UnaryOp,
};
use crate::lexer::{lex, LexError, Span, Token, TokenKind};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "parse error at {}:{}: {}", self.line, self.col, self.message)
    }
}

impl std::error::Error for ParseError {}

impl From<LexError> for ParseError {
    fn from(e: LexError) -> Self {
        Self {
            message: e.message,
            line: e.line,
            col: e.col,
        }
    }
}

pub fn parse_program(source: &str) -> Result<ProgramAst, ParseError> {
    let tokens = lex(source)?;
    let mut parser = Parser { tokens, pos: 0 };
    parser.parse_program()
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_at(&self, offset: usize) -> &Token {
        let idx = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[idx]
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn prev_span(&self) -> Span {
        if self.pos == 0 {
            self.tokens[0].span
        } else {
            self.tokens[(self.pos - 1).min(self.tokens.len() - 1)].span
        }
    }

    fn span_to_prev(&self, start: Span) -> Span {
        let end = self.prev_span().end.max(start.end);
        Span {
            start: start.start,
            end,
            line: start.line,
            col: start.col,
        }
    }

    fn err_here(&self, msg: impl Into<String>) -> ParseError {
        let sp = self.peek().span;
        ParseError {
            message: msg.into(),
            line: sp.line,
            col: sp.col,
        }
    }

    fn eat(&mut self, expected: &TokenKind) -> bool {
        if &self.peek().kind == expected {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Result<Span, ParseError> {
        if &self.peek().kind == expected {
            Ok(self.bump().span)
        } else {
            Err(self.err_here(format!("expected {label}, found {:?}", self.peek().kind)))
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, Span), ParseError> {
        match &self.peek().kind {
            TokenKind::Ident(_) => {
                let tok = self.bump();
                if let TokenKind::Ident(s) = tok.kind {
                    Ok((s, tok.span))
                } else {
                    unreachable!()
                }
            }
            _ => Err(self.err_here(format!("expected {label}, found {:?}", self.peek().kind))),
        }
    }

    fn expect_int(&mut self, label: &str) -> Result<(i64, Span), ParseError> {
        match self.peek().kind {
            TokenKind::Int(v) => {
                let sp = self.bump().span;
                Ok((v, sp))
            }
            _ => Err(self.err_here(format!("expected {label}, found {:?}", self.peek().kind))),
        }
    }

    fn eat_contextual(&mut self, word: &str) -> bool {
        match &self.peek().kind {
            TokenKind::Ident(s) if s == word => {
                self.bump();
                true
            }
            _ => false,
        }
    }

    fn skip_semis(&mut self) {
        while self.eat(&TokenKind::Semi) {}
    }

    fn parse_program(&mut self) -> Result<ProgramAst, ParseError> {
        let mut machines = Vec::new();
        let mut deploys = Vec::new();
        self.skip_semis();
        while self.peek().kind != TokenKind::Eof {
            match self.peek().kind {
                TokenKind::Machine => machines.push(self.parse_machine()?),
                TokenKind::Deploy => deploys.push(self.parse_deploy()?),
                _ => {
                    return Err(self.err_here(format!(
                        "expected `machine` or `deploy`, found {:?}",
                        self.peek().kind
                    )));
                }
            }
            self.skip_semis();
        }
        Ok(ProgramAst { machines, deploys })
    }

    fn parse_machine(&mut self) -> Result<MachineAst, ParseError> {
        let start = self.expect(&TokenKind::Machine, "`machine`")?;
        let (name, _) = self.expect_ident("machine name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut items = Vec::new();
        self.skip_semis();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            items.push(self.parse_machine_item()?);
            self.skip_semis();
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        let span = self.span_to_prev(start);
        Ok(MachineAst { name, items, span })
    }

    fn parse_machine_item(&mut self) -> Result<MachineItemAst, ParseError> {
        match self.peek().kind {
            TokenKind::Type => self.parse_type_decl(),
            TokenKind::State => self.parse_state_decl(),
            TokenKind::View => self.parse_view_decl(),
            TokenKind::Invariant => self.parse_invariant_decl(),
            TokenKind::Part => self.parse_part_decl(),
            TokenKind::Effect => self.parse_effect_decl(),
            TokenKind::Buffer => self.parse_buffer_decl(),
            TokenKind::Contract => self.parse_contract_decl(),
            TokenKind::On => self.parse_event_decl(),
            _ => Err(self.err_here(format!(
                "unexpected token {:?} in machine body",
                self.peek().kind
            ))),
        }
    }

    fn parse_type_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let span = self.expect(&TokenKind::Type, "`type`")?;
        let (name, _) = self.expect_ident("type name")?;
        let def = if self.eat(&TokenKind::Eq) {
            Some(self.parse_type_def()?)
        } else {
            None
        };
        Ok(MachineItemAst::TypeDecl { name, def, span })
    }

    fn parse_type_def(&mut self) -> Result<TypeDefAst, ParseError> {
        if matches!(self.peek().kind, TokenKind::Int(_))
            && self.peek_at(1).kind == TokenKind::DotDot
        {
            let (start, _) = self.expect_int("range start")?;
            self.expect(&TokenKind::DotDot, "`..`")?;
            let (end, _) = self.expect_int("range end")?;
            return Ok(TypeDefAst::Range { start, end });
        }
        if self.eat(&TokenKind::LBrace) {
            let mut fields = Vec::new();
            while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
                let (fname, _) = self.expect_ident("field name")?;
                self.expect(&TokenKind::Colon, "`:`")?;
                let fty = self.parse_type_expr()?;
                fields.push((fname, fty));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBrace, "`}`")?;
            return Ok(TypeDefAst::Record(fields));
        }
        if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Pipe
        {
            let mut variants = Vec::new();
            let (first, _) = self.expect_ident("enum variant")?;
            variants.push(first);
            while self.eat(&TokenKind::Pipe) {
                let (v, _) = self.expect_ident("enum variant")?;
                variants.push(v);
            }
            return Ok(TypeDefAst::Enum(variants));
        }
        Ok(TypeDefAst::Alias(self.parse_type_expr()?))
    }

    fn parse_type_expr(&mut self) -> Result<TypeExprAst, ParseError> {
        if matches!(self.peek().kind, TokenKind::Int(_))
            && self.peek_at(1).kind == TokenKind::DotDot
        {
            let (start, _) = self.expect_int("range start")?;
            self.expect(&TokenKind::DotDot, "`..`")?;
            let (end, _) = self.expect_int("range end")?;
            return Ok(TypeExprAst::Range { start, end });
        }
        let (name, _) = self.expect_ident("type name")?;
        let mut args = Vec::new();
        if self.eat(&TokenKind::Lt) {
            loop {
                args.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::Gt, "`>`")?;
        }
        Ok(TypeExprAst::Named { name, args })
    }

    fn parse_state_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let span = self.expect(&TokenKind::State, "`state`")?;
        let (name, _) = self.expect_ident("state field name")?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let ty = self.parse_type_expr()?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let init = self.parse_expr()?;
        Ok(MachineItemAst::StateDecl {
            name,
            ty,
            init,
            span,
        })
    }

    fn parse_params(&mut self) -> Result<Vec<ParamAst>, ParseError> {
        let mut params = Vec::new();
        self.expect(&TokenKind::LParen, "`(`")?;
        while self.peek().kind != TokenKind::RParen && self.peek().kind != TokenKind::Eof {
            let (name, span) = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let ty = self.parse_type_expr()?;
            params.push(ParamAst { name, ty, span });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        Ok(params)
    }

    fn parse_view_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let span = self.expect(&TokenKind::View, "`view`")?;
        let (name, _) = self.expect_ident("view name")?;
        let params = if self.peek().kind == TokenKind::LParen {
            self.parse_params()?
        } else {
            Vec::new()
        };
        let ret_ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type_expr()?)
        } else {
            None
        };
        self.expect(&TokenKind::Eq, "`=`")?;
        let body = self.parse_expr()?;
        Ok(MachineItemAst::ViewDecl {
            name,
            params,
            ret_ty,
            body,
            span,
        })
    }

    fn parse_invariant_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let start = self.expect(&TokenKind::Invariant, "`invariant`")?;
        let name = if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Colon
        {
            let (n, _) = self.expect_ident("invariant name")?;
            self.bump();
            Some(n)
        } else {
            None
        };
        let expr = self.parse_expr()?;
        let span = self.span_to_prev(start);
        Ok(MachineItemAst::InvariantDecl { name, expr, span })
    }

    fn parse_part_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let span = self.expect(&TokenKind::Part, "`part`")?;
        let (name, _) = self.expect_ident("part name")?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let (machine, _) = self.expect_ident("part machine name")?;
        let mut type_args = Vec::new();
        if self.eat(&TokenKind::Lt) {
            loop {
                type_args.push(self.parse_type_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::Gt, "`>`")?;
        }
        Ok(MachineItemAst::PartDecl {
            name,
            machine,
            type_args,
            span,
        })
    }

    fn parse_effect_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let start = self.expect(&TokenKind::Effect, "`effect`")?;
        let (name, _) = self.expect_ident("effect name")?;
        let params = if self.peek().kind == TokenKind::LParen {
            self.parse_params()?
        } else {
            Vec::new()
        };
        let span = self.span_to_prev(start);
        Ok(MachineItemAst::EffectDecl { name, params, span })
    }

    fn parse_buffer_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let start = self.expect(&TokenKind::Buffer, "`buffer`")?;
        let (name, _) = self.expect_ident("buffer name")?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let (elem_name, _) = self.expect_ident("buffer element type (`Bytes`, `U32`, or `U64`)")?;
        let elem_ty = match elem_name.as_str() {
            "Bytes" | "U8" => BufferElemAst::Bytes,
            "U32" => BufferElemAst::U32,
            "U64" => BufferElemAst::U64,
            other => {
                return Err(self.err_here(format!(
                    "unsupported buffer element type `{other}` (expected `Bytes`, `U32`, or `U64`)"
                )));
            }
        };
        self.expect(&TokenKind::LBracket, "`[`")?;
        let (raw_count, _) = self.expect_int("buffer element count")?;
        if raw_count <= 0 {
            return Err(self.err_here("buffer element count must be positive"));
        }
        self.expect(&TokenKind::RBracket, "`]`")?;
        let span = self.span_to_prev(start);
        Ok(MachineItemAst::BufferDecl {
            name,
            elem_ty,
            count: raw_count as u64,
            span,
        })
    }

    fn parse_effect_equiv(&mut self) -> Result<EffectEquivAst, ParseError> {
        let (kind, _) = self.expect_ident("effect equivalence policy")?;
        match kind.as_str() {
            "exact" => Ok(EffectEquivAst::Exact),
            "durable_before_reply" => {
                self.expect(&TokenKind::LParen, "`(`")?;
                let val = if matches!(self.peek().kind, TokenKind::Ident(ref s) if s == "max_batch_ticks")
                    && matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon)
                {
                    self.bump();
                    self.bump();
                    self.expect_int("max_batch_ticks")?.0
                } else {
                    self.expect_int("max_batch_ticks")?.0
                };
                self.expect(&TokenKind::RParen, "`)`")?;
                if val <= 0 || val > i64::from(u32::MAX) {
                    return Err(self.err_here("`max_batch_ticks` must be a positive u32"));
                }
                Ok(EffectEquivAst::DurableBeforeReply {
                    max_batch_ticks: val as u32,
                })
            }
            "dirty_rect" => {
                let tol = if self.eat(&TokenKind::LParen) {
                    let v = if self.peek().kind == TokenKind::RParen {
                        0i64
                    } else if matches!(self.peek().kind, TokenKind::Ident(ref s) if s == "pixel_tolerance")
                        && matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon)
                    {
                        self.bump();
                        self.bump();
                        self.expect_int("pixel_tolerance")?.0
                    } else {
                        self.expect_int("pixel_tolerance")?.0
                    };
                    self.expect(&TokenKind::RParen, "`)`")?;
                    v
                } else {
                    0
                };
                if !(0..=255).contains(&tol) {
                    return Err(self.err_here("`pixel_tolerance` must be in 0..=255"));
                }
                Ok(EffectEquivAst::DirtyRect {
                    pixel_tolerance: tol as u32,
                })
            }
            other => Err(self.err_here(format!(
                "unknown effect_equiv policy `{other}` (expected `exact`, `durable_before_reply(...)`, or `dirty_rect(...)`)"
            ))),
        }
    }

    fn parse_contract_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let start = self.expect(&TokenKind::Contract, "`contract`")?;
        if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::LBrace
        {
            let (name, _) = self.expect_ident("contract name")?;
            self.bump();
            let mut clauses = Vec::new();
            let mut effect_equiv = None;
            let mut effect_equiv_span = None;
            self.skip_semis();
            while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
                let kw_span = self.peek().span;
                if self.eat_contextual("effect_equiv") {
                    if effect_equiv.is_some() {
                        return Err(
                            self.err_here("duplicate `effect_equiv` clause in contract block")
                        );
                    }
                    effect_equiv = Some(self.parse_effect_equiv()?);
                    effect_equiv_span = Some(self.span_to_prev(kw_span));
                } else {
                    let _ = self.eat(&TokenKind::Require);
                    clauses.push(self.parse_expr()?);
                }
                self.skip_semis();
            }
            self.expect(&TokenKind::RBrace, "`}`")?;
            let span = self.span_to_prev(start);
            return Ok(MachineItemAst::ContractDecl {
                name: Some(name),
                clauses,
                effect_equiv,
                effect_equiv_span,
                span,
            });
        }
        let name = if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Colon
        {
            let (n, _) = self.expect_ident("contract name")?;
            self.bump();
            Some(n)
        } else {
            None
        };
        let kw_span = self.peek().span;
        if self.eat_contextual("effect_equiv") {
            let eq = self.parse_effect_equiv()?;
            let eq_span = self.span_to_prev(kw_span);
            let span = self.span_to_prev(start);
            return Ok(MachineItemAst::ContractDecl {
                name,
                clauses: Vec::new(),
                effect_equiv: Some(eq),
                effect_equiv_span: Some(eq_span),
                span,
            });
        }
        let expr = self.parse_expr()?;
        let span = self.span_to_prev(start);
        Ok(MachineItemAst::ContractDecl {
            name,
            clauses: vec![expr],
            effect_equiv: None,
            effect_equiv_span: None,
            span,
        })
    }

    fn parse_event_decl(&mut self) -> Result<MachineItemAst, ParseError> {
        let start = self.expect(&TokenKind::On, "`on`")?;
        let (name, _) = self.expect_ident("event name")?;
        let params = if self.peek().kind == TokenKind::LParen {
            self.parse_params()?
        } else {
            Vec::new()
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut stmts = Vec::new();
        self.skip_semis();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            stmts.push(self.parse_event_stmt()?);
            self.skip_semis();
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        let span = self.span_to_prev(start);
        Ok(MachineItemAst::EventDecl {
            name,
            params,
            stmts,
            span,
        })
    }

    fn parse_event_stmt(&mut self) -> Result<EventStmtAst, ParseError> {
        match self.peek().kind {
            TokenKind::Require => {
                let start = self.bump().span;
                let cond = self.parse_expr()?;
                let else_reply = if self.eat(&TokenKind::Else) {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let span = self.span_to_prev(start);
                Ok(EventStmtAst::Require {
                    cond,
                    else_reply,
                    span,
                })
            }
            TokenKind::Choose => {
                let start = self.bump().span;
                let (var, _) = self.expect_ident("choice variable")?;
                let domain = if self.eat(&TokenKind::In) {
                    if matches!(self.peek().kind, TokenKind::Int(_))
                        && self.peek_at(1).kind == TokenKind::DotDot
                    {
                        ChooseDomainAst::OfType(self.parse_type_expr()?)
                    } else {
                        ChooseDomainAst::InExpr(self.parse_expr()?)
                    }
                } else if self.eat(&TokenKind::Colon) {
                    ChooseDomainAst::OfType(self.parse_type_expr()?)
                } else {
                    return Err(self.err_here("expected `in` or `:` after `choose <var>`"));
                };
                let filter = if self.eat_contextual("where") || self.eat(&TokenKind::If) {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                let span = self.span_to_prev(start);
                Ok(EventStmtAst::Choose {
                    var,
                    domain,
                    filter,
                    span,
                })
            }
            TokenKind::Next => {
                let start = self.bump().span;
                let (field, _) = self.expect_ident("state field name")?;
                let target = if self.eat(&TokenKind::Dot) {
                    let (sub_field, _) = self.expect_ident("part state field name")?;
                    NextTargetAst::PartField {
                        part: field,
                        field: sub_field,
                    }
                } else if self.eat(&TokenKind::LBracket) {
                    let key = self.parse_expr()?;
                    self.expect(&TokenKind::RBracket, "`]`")?;
                    NextTargetAst::Index { field, key }
                } else {
                    NextTargetAst::Field(field)
                };
                self.expect(&TokenKind::Eq, "`=`")?;
                let value = self.parse_expr()?;
                let span = self.span_to_prev(start);
                Ok(EventStmtAst::Next {
                    target,
                    value,
                    span,
                })
            }
            TokenKind::Emit => {
                let start = self.bump().span;
                let (effect, _) = self.expect_ident("effect name")?;
                let mut args = Vec::new();
                if self.eat(&TokenKind::LParen) {
                    while self.peek().kind != TokenKind::RParen
                        && self.peek().kind != TokenKind::Eof
                    {
                        args.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "`)`")?;
                }
                let span = self.span_to_prev(start);
                Ok(EventStmtAst::Emit { effect, args, span })
            }
            TokenKind::Reply => {
                let start = self.bump().span;
                let value = self.parse_expr()?;
                let span = self.span_to_prev(start);
                Ok(EventStmtAst::Reply { value, span })
            }
            TokenKind::Ident(_) if self.peek_at(1).kind == TokenKind::Dot => {
                let (part, start) = self.expect_ident("part name")?;
                self.expect(&TokenKind::Dot, "`.`")?;
                let (event, _) = self.expect_ident("part event name")?;
                self.expect(&TokenKind::LParen, "`(`")?;
                let mut args = Vec::new();
                while self.peek().kind != TokenKind::RParen && self.peek().kind != TokenKind::Eof {
                    args.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "`)`")?;
                let span = self.span_to_prev(start);
                Ok(EventStmtAst::PartCall {
                    part,
                    event,
                    args,
                    span,
                })
            }
            _ => Err(self.err_here(format!(
                "expected `require`, `choose`, `next`, or `reply`, found {:?}",
                self.peek().kind
            ))),
        }
    }

    fn parse_deploy(&mut self) -> Result<DeployAst, ParseError> {
        let start = self.expect(&TokenKind::Deploy, "`deploy`")?;
        let (machine, _) = self.expect_ident("machine name")?;
        self.expect(&TokenKind::On, "`on`")?;
        let (mut target, _) = self.expect_ident("target profile")?;
        while self.eat(&TokenKind::Dot) {
            let (seg, _) = self.expect_ident("target segment")?;
            target.push('.');
            target.push_str(&seg);
        }
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut clauses = Vec::new();
        self.skip_semis();
        while self.peek().kind != TokenKind::RBrace && self.peek().kind != TokenKind::Eof {
            clauses.push(self.parse_deploy_clause()?);
            self.skip_semis();
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        let span = self.span_to_prev(start);
        Ok(DeployAst {
            machine,
            target,
            clauses,
            span,
        })
    }

    fn parse_deploy_clause(&mut self) -> Result<DeployClauseAst, ParseError> {
        let start = self.peek().span;
        if self.eat_contextual("effect_equiv") {
            let policy = self.parse_effect_equiv()?;
            let span = self.span_to_prev(start);
            return Ok(DeployClauseAst::EffectEquiv { policy, span });
        }
        if self.eat(&TokenKind::Require) {
            let (metric, _) = self.expect_ident("metric name")?;
            let op = match self.peek().kind {
                TokenKind::Le => {
                    self.bump();
                    CmpOp::Le
                }
                TokenKind::Lt => {
                    self.bump();
                    CmpOp::Lt
                }
                TokenKind::Ge => {
                    self.bump();
                    CmpOp::Ge
                }
                TokenKind::Gt => {
                    self.bump();
                    CmpOp::Gt
                }
                TokenKind::EqEq => {
                    self.bump();
                    CmpOp::Eq
                }
                _ => return Err(self.err_here("expected comparison operator in `deploy` require")),
            };
            let (raw_limit, _) = self.expect_int("resource limit")?;
            if raw_limit < 0 {
                return Err(self.err_here("resource limit must be non-negative"));
            }
            let unit = if let TokenKind::Ident(s) = &self.peek().kind {
                if matches!(s.as_str(), "B" | "KiB" | "MiB" | "fuel" | "ms" | "us") {
                    let (u, _) = self.expect_ident("unit")?;
                    Some(u)
                } else {
                    None
                }
            } else {
                None
            };
            let span = self.span_to_prev(start);
            return Ok(DeployClauseAst::Require {
                metric,
                op,
                limit: raw_limit as u64,
                unit,
                span,
            });
        }
        let direction = if self.eat_contextual("maximize") {
            OptDirection::Maximize
        } else if self.eat_contextual("minimize") {
            OptDirection::Minimize
        } else {
            return Err(self.err_here(format!(
                "expected `require`, `maximize`, or `minimize` in `deploy`, found {:?}",
                self.peek().kind
            )));
        };
        let (metric, _) = self.expect_ident("objective metric")?;
        if !self.eat_contextual("over") {
            return Err(self.err_here("expected `over` in deploy objective"));
        }
        let (workload, _) = self.expect_ident("workload trace name")?;
        let budget = if self.eat_contextual("within") {
            let (val, _) = self.expect_int("budget value")?;
            if val < 0 {
                return Err(self.err_here("budget must be non-negative"));
            }
            let (unit, _) = self.expect_ident("budget unit")?;
            Some((val as u64, unit))
        } else {
            None
        };
        let span = self.span_to_prev(start);
        Ok(DeployClauseAst::Objective {
            direction,
            metric,
            workload,
            budget,
            span,
        })
    }

    fn parse_expr(&mut self) -> Result<ExprAst, ParseError> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<ExprAst, ParseError> {
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::Or) {
            let rhs = self.parse_and()?;
            lhs = ExprAst::Binary {
                op: BinaryOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<ExprAst, ParseError> {
        let mut lhs = self.parse_cmp()?;
        while self.eat(&TokenKind::And) {
            let rhs = self.parse_cmp()?;
            lhs = ExprAst::Binary {
                op: BinaryOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<ExprAst, ParseError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::EqEq => {
                    self.bump();
                    BinaryOp::Eq
                }
                TokenKind::BangEq => {
                    self.bump();
                    BinaryOp::Ne
                }
                TokenKind::Lt => {
                    self.bump();
                    BinaryOp::Lt
                }
                TokenKind::Le => {
                    self.bump();
                    BinaryOp::Le
                }
                TokenKind::Gt => {
                    self.bump();
                    BinaryOp::Gt
                }
                TokenKind::Ge => {
                    self.bump();
                    BinaryOp::Ge
                }
                TokenKind::In => {
                    self.bump();
                    BinaryOp::In
                }
                TokenKind::Not if self.peek_at(1).kind == TokenKind::In => {
                    self.bump();
                    self.bump();
                    BinaryOp::NotIn
                }
                _ => break,
            };
            let rhs = self.parse_add()?;
            lhs = ExprAst::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<ExprAst, ParseError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => {
                    self.bump();
                    BinaryOp::Add
                }
                TokenKind::Minus => {
                    self.bump();
                    BinaryOp::Sub
                }
                _ => break,
            };
            let rhs = self.parse_mul()?;
            lhs = ExprAst::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<ExprAst, ParseError> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => {
                    self.bump();
                    BinaryOp::Mul
                }
                TokenKind::Slash => {
                    self.bump();
                    BinaryOp::Div
                }
                TokenKind::Percent => {
                    self.bump();
                    BinaryOp::Rem
                }
                _ => break,
            };
            let rhs = self.parse_unary()?;
            lhs = ExprAst::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<ExprAst, ParseError> {
        if self.eat(&TokenKind::Not) {
            let expr = self.parse_unary()?;
            return Ok(ExprAst::Unary {
                op: UnaryOp::Not,
                expr: Box::new(expr),
            });
        }
        if self.eat(&TokenKind::Minus) {
            let expr = self.parse_unary()?;
            return Ok(ExprAst::Unary {
                op: UnaryOp::Neg,
                expr: Box::new(expr),
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<ExprAst, ParseError> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::Dot) {
                let (field, _) = self.expect_ident("field or method name")?;
                expr = ExprAst::Field {
                    base: Box::new(expr),
                    field,
                };
            } else if self.eat(&TokenKind::LParen) {
                let mut args = Vec::new();
                while self.peek().kind != TokenKind::RParen && self.peek().kind != TokenKind::Eof {
                    args.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "`)`")?;
                expr = ExprAst::Call {
                    callee: Box::new(expr),
                    args,
                };
            } else if self.eat(&TokenKind::LBracket) {
                let key = self.parse_expr()?;
                self.expect(&TokenKind::RBracket, "`]`")?;
                expr = ExprAst::Index {
                    base: Box::new(expr),
                    key: Box::new(key),
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<ExprAst, ParseError> {
        match self.peek().kind.clone() {
            TokenKind::Int(v) => {
                self.bump();
                Ok(ExprAst::Int(v))
            }
            TokenKind::True => {
                self.bump();
                Ok(ExprAst::Bool(true))
            }
            TokenKind::False => {
                self.bump();
                Ok(ExprAst::Bool(false))
            }
            TokenKind::Ident(name) => {
                self.bump();
                Ok(ExprAst::Ident(name))
            }
            TokenKind::LParen => {
                self.bump();
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokenKind::LBrace => {
                self.bump();
                if self.eat(&TokenKind::RBrace) {
                    return Ok(ExprAst::EmptyBraces);
                }
                if matches!(self.peek().kind, TokenKind::Ident(_))
                    && self.peek_at(1).kind == TokenKind::Colon
                {
                    let mut fields = Vec::new();
                    while self.peek().kind != TokenKind::RBrace
                        && self.peek().kind != TokenKind::Eof
                    {
                        let (fname, _) = self.expect_ident("record field name")?;
                        self.expect(&TokenKind::Colon, "`:`")?;
                        let fval = self.parse_expr()?;
                        fields.push((fname, fval));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBrace, "`}`")?;
                    return Ok(ExprAst::RecordLit(fields));
                }
                let first = self.parse_expr()?;
                if self.eat(&TokenKind::For) {
                    let mut binders = Vec::new();
                    if self.eat(&TokenKind::LParen) {
                        loop {
                            let (b, _) = self.expect_ident("comprehension binder")?;
                            binders.push(b);
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RParen, "`)`")?;
                    } else {
                        let (b, _) = self.expect_ident("comprehension binder")?;
                        binders.push(b);
                    }
                    self.expect(&TokenKind::In, "`in`")?;
                    let source = self.parse_expr()?;
                    let filter = if self.eat(&TokenKind::If) {
                        Some(Box::new(self.parse_expr()?))
                    } else {
                        None
                    };
                    self.expect(&TokenKind::RBrace, "`}`")?;
                    return Ok(ExprAst::SetComp {
                        elem: Box::new(first),
                        binders,
                        source: Box::new(source),
                        filter,
                    });
                }
                let mut elems = vec![first];
                while self.eat(&TokenKind::Comma) {
                    if self.peek().kind == TokenKind::RBrace {
                        break;
                    }
                    elems.push(self.parse_expr()?);
                }
                self.expect(&TokenKind::RBrace, "`}`")?;
                Ok(ExprAst::SetLit(elems))
            }
            TokenKind::If => {
                self.bump();
                let cond = self.parse_expr()?;
                let then_branch = if self.eat(&TokenKind::LBrace) {
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RBrace, "`}`")?;
                    e
                } else {
                    if !self.eat_contextual("then") {
                        return Err(self.err_here("expected `then` or `{` after `if <cond>`"));
                    }
                    self.parse_expr()?
                };
                self.expect(&TokenKind::Else, "`else`")?;
                let else_branch = if self.eat(&TokenKind::LBrace) {
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RBrace, "`}`")?;
                    e
                } else {
                    self.parse_expr()?
                };
                Ok(ExprAst::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                })
            }
            _ => Err(self.err_here(format!(
                "expected expression, found {:?}",
                self.peek().kind
            ))),
        }
    }
}
