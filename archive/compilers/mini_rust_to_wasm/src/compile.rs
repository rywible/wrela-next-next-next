use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

use holw_sdk::WasmBuilder;
use syn::{
    BinOp, Block, Expr, FnArg, Item, ItemConst, ItemFn, Lit, Pat, Path as SynPath,
    PointerMutability, ReturnType, StaticMutability, Stmt, Type, UnOp, Visibility,
};

pub const MAX_LOOP_BOUND: u32 = 1024;
pub const MAX_INLINE_DEPTH: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompileError {
    Io(String),
    Parse(String),
    ForbiddenFloat(String),
    ForbiddenUnsafe(String),
    ForbiddenMutability(String),
    ForbiddenImpure(String),
    UnboundedLoop(String),
    Recursion(String),
    MissingEntrypoint,
    TypeError(String),
    Unsupported(String),
    WasmVerify(String),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(s) => write!(f, "io: {s}"),
            Self::Parse(s) => write!(f, "parse: {s}"),
            Self::ForbiddenFloat(s) => write!(f, "forbidden float: {s}"),
            Self::ForbiddenUnsafe(s) => write!(f, "forbidden unsafe: {s}"),
            Self::ForbiddenMutability(s) => write!(f, "forbidden mutability: {s}"),
            Self::ForbiddenImpure(s) => write!(f, "forbidden impure: {s}"),
            Self::UnboundedLoop(s) => write!(f, "unbounded loop: {s}"),
            Self::Recursion(s) => write!(f, "recursion: {s}"),
            Self::MissingEntrypoint => write!(f, "missing `pub fn check(packed: u32) -> u32`"),
            Self::TypeError(s) => write!(f, "type error: {s}"),
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
            Self::WasmVerify(s) => write!(f, "wasm verify: {s}"),
        }
    }
}

impl std::error::Error for CompileError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ValTy {
    U32,
    Bool,
}

#[derive(Debug, Clone, Copy)]
struct LocalVar {
    wasm_idx: u32,
    ty: ValTy,
    mutable: bool,
}

struct FnDef<'a> {
    params: Vec<(String, ValTy)>,
    ret: ValTy,
    body: &'a Block,
}

fn check_path(p: &SynPath) -> Result<(), CompileError> {
    if p.segments.first().is_some_and(|s| s.ident == "std") {
        return Err(CompileError::ForbiddenImpure("std::".into()));
    }
    for s in &p.segments {
        if s.ident == "f32" || s.ident == "f64" {
            return Err(CompileError::ForbiddenFloat(s.ident.to_string()));
        }
    }
    Ok(())
}

fn single_ident(p: &SynPath) -> Result<String, CompileError> {
    check_path(p)?;
    if p.leading_colon.is_some() || p.segments.len() != 1 || !p.segments[0].arguments.is_empty() {
        return Err(CompileError::Unsupported("qualified or generic path".into()));
    }
    Ok(p.segments[0].ident.to_string())
}

fn resolve_ty(ty: &Type) -> Result<ValTy, CompileError> {
    match ty {
        Type::Paren(p) => resolve_ty(&p.elem),
        Type::Group(g) => resolve_ty(&g.elem),
        Type::Reference(r) if r.mutability.is_some() => {
            Err(CompileError::ForbiddenMutability("&mut".into()))
        }
        Type::Reference(_) => Err(CompileError::Unsupported("reference type".into())),
        Type::Ptr(p) if p.mutability.is_some() => {
            Err(CompileError::ForbiddenMutability("*mut".into()))
        }
        Type::Ptr(_) => Err(CompileError::Unsupported("pointer type".into())),
        Type::BareFn(b) if b.unsafety.is_some() => {
            Err(CompileError::ForbiddenUnsafe("unsafe fn type".into()))
        }
        Type::BareFn(b) if b.abi.is_some() => {
            Err(CompileError::ForbiddenImpure("extern fn type".into()))
        }
        Type::Path(tp) => match single_ident(&tp.path)?.as_str() {
            "u32" => Ok(ValTy::U32),
            "bool" => Ok(ValTy::Bool),
            other => Err(CompileError::TypeError(format!("unsupported type {other}"))),
        },
        _ => Err(CompileError::Unsupported("unsupported type".into())),
    }
}

fn parse_u32_lit(li: &syn::LitInt) -> Result<u32, CompileError> {
    match li.suffix() {
        "f32" | "f64" => Err(CompileError::ForbiddenFloat(li.to_string())),
        "" | "u32" => li
            .base10_parse::<u32>()
            .map_err(|e| CompileError::TypeError(format!("invalid u32 literal: {e}"))),
        s => Err(CompileError::TypeError(format!("unsupported int suffix {s}"))),
    }
}

fn eval_const_u32(expr: &Expr, consts: &BTreeMap<String, u32>) -> Result<u32, CompileError> {
    match expr {
        Expr::Paren(p) => eval_const_u32(&p.expr, consts),
        Expr::Group(g) => eval_const_u32(&g.expr, consts),
        Expr::Lit(el) => match &el.lit {
            Lit::Float(f) => Err(CompileError::ForbiddenFloat(f.to_string())),
            Lit::Int(li) => parse_u32_lit(li),
            _ => Err(CompileError::TypeError("expected u32 constant".into())),
        },
        Expr::Path(ep) => {
            let name = single_ident(&ep.path)?;
            consts
                .get(&name)
                .copied()
                .ok_or_else(|| CompileError::TypeError(format!("unknown const {name}")))
        }
        Expr::Unary(u) => match u.op {
            UnOp::Not(_) => Ok(!eval_const_u32(&u.expr, consts)?),
            _ => Err(CompileError::Unsupported("unary op in const".into())),
        },
        Expr::Binary(b) => {
            let l = eval_const_u32(&b.left, consts)?;
            let r = eval_const_u32(&b.right, consts)?;
            match b.op {
                BinOp::Add(_) => Ok(l.wrapping_add(r)),
                BinOp::Sub(_) => Ok(l.wrapping_sub(r)),
                BinOp::Mul(_) => Ok(l.wrapping_mul(r)),
                BinOp::BitAnd(_) => Ok(l & r),
                BinOp::BitOr(_) => Ok(l | r),
                BinOp::BitXor(_) => Ok(l ^ r),
                BinOp::Shl(_) => Ok(l.wrapping_shl(r)),
                BinOp::Shr(_) => Ok(l.wrapping_shr(r)),
                _ => Err(CompileError::Unsupported("binary op in const".into())),
            }
        }
        _ => Err(CompileError::TypeError("non-constant expression".into())),
    }
}

fn pat_binding(pat: &Pat) -> Result<(Option<String>, bool), CompileError> {
    match pat {
        Pat::Ident(pi) => {
            if pi.by_ref.is_some() {
                return Err(CompileError::Unsupported("ref pattern".into()));
            }
            if pi.subpat.is_some() {
                return Err(CompileError::Unsupported("subpattern".into()));
            }
            Ok((Some(pi.ident.to_string()), pi.mutability.is_some()))
        }
        Pat::Wild(_) => Ok((None, false)),
        Pat::Reference(pr) if pr.mutability.is_some() => {
            Err(CompileError::ForbiddenMutability("&mut pattern".into()))
        }
        Pat::Paren(p) => pat_binding(&p.pat),
        _ => Err(CompileError::Unsupported("pattern".into())),
    }
}

fn expr_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Paren(p) => expr_ident(&p.expr),
        Expr::Group(g) => expr_ident(&g.expr),
        Expr::Path(ep) => single_ident(&ep.path).ok(),
        _ => None,
    }
}

fn stmt_matches_counter_inc(stmt: &Stmt, counter: &str, consts: &BTreeMap<String, u32>) -> Option<u32> {
    let expr = match stmt {
        Stmt::Expr(e, _) => e,
        _ => return None,
    };
    match expr {
        Expr::Assign(a) => {
            if expr_ident(&a.left).as_deref() != Some(counter) {
                return None;
            }
            let Expr::Binary(b) = &*a.right else {
                return None;
            };
            if !matches!(b.op, BinOp::Add(_)) {
                return None;
            }
            if expr_ident(&b.left).as_deref() == Some(counter) {
                eval_const_u32(&b.right, consts).ok()
            } else if expr_ident(&b.right).as_deref() == Some(counter) {
                eval_const_u32(&b.left, consts).ok()
            } else {
                None
            }
        }
        Expr::Binary(b) if matches!(b.op, BinOp::AddAssign(_)) => {
            if expr_ident(&b.left).as_deref() != Some(counter) {
                return None;
            }
            eval_const_u32(&b.right, consts).ok()
        }
        _ => None,
    }
}

fn expr_assigns_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Assign(a) => {
            expr_ident(&a.left).as_deref() == Some(var) || expr_assigns_var(&a.right, var)
        }
        Expr::Binary(b) => {
            let is_compound = matches!(
                b.op,
                BinOp::AddAssign(_)
                    | BinOp::SubAssign(_)
                    | BinOp::MulAssign(_)
                    | BinOp::DivAssign(_)
                    | BinOp::RemAssign(_)
                    | BinOp::BitXorAssign(_)
                    | BinOp::BitAndAssign(_)
                    | BinOp::BitOrAssign(_)
                    | BinOp::ShlAssign(_)
                    | BinOp::ShrAssign(_)
            );
            (is_compound && expr_ident(&b.left).as_deref() == Some(var))
                || expr_assigns_var(&b.left, var)
                || expr_assigns_var(&b.right, var)
        }
        Expr::Block(b) => stmts_assign_var(&b.block.stmts, var),
        Expr::If(i) => {
            expr_assigns_var(&i.cond, var)
                || stmts_assign_var(&i.then_branch.stmts, var)
                || i.else_branch
                    .as_ref()
                    .is_some_and(|(_, e)| expr_assigns_var(e, var))
        }
        Expr::While(w) => expr_assigns_var(&w.cond, var) || stmts_assign_var(&w.body.stmts, var),
        Expr::Paren(p) => expr_assigns_var(&p.expr, var),
        Expr::Group(g) => expr_assigns_var(&g.expr, var),
        Expr::Unary(u) => expr_assigns_var(&u.expr, var),
        Expr::Call(c) => c.args.iter().any(|a| expr_assigns_var(a, var)),
        Expr::Return(r) => r.expr.as_ref().is_some_and(|e| expr_assigns_var(e, var)),
        _ => false,
    }
}

fn stmts_assign_var(stmts: &[Stmt], var: &str) -> bool {
    for stmt in stmts {
        match stmt {
            Stmt::Local(l)
                if l.init
                    .as_ref()
                    .is_some_and(|init| expr_assigns_var(&init.expr, var)) =>
            {
                return true;
            }
            Stmt::Expr(e, _) if expr_assigns_var(e, var) => return true,
            _ => {}
        }
    }
    false
}

fn expr_has_return(expr: &Expr) -> bool {
    match expr {
        Expr::Return(_) => true,
        Expr::Block(b) => stmts_have_return(&b.block.stmts),
        Expr::If(i) => {
            expr_has_return(&i.cond)
                || stmts_have_return(&i.then_branch.stmts)
                || i.else_branch
                    .as_ref()
                    .is_some_and(|(_, e)| expr_has_return(e))
        }
        Expr::While(w) => expr_has_return(&w.cond) || stmts_have_return(&w.body.stmts),
        Expr::Paren(p) => expr_has_return(&p.expr),
        Expr::Group(g) => expr_has_return(&g.expr),
        Expr::Unary(u) => expr_has_return(&u.expr),
        Expr::Binary(b) => expr_has_return(&b.left) || expr_has_return(&b.right),
        Expr::Assign(a) => expr_has_return(&a.right),
        Expr::Call(c) => c.args.iter().any(expr_has_return),
        _ => false,
    }
}

fn stmts_have_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Local(l) => l.init.as_ref().is_some_and(|i| expr_has_return(&i.expr)),
        Stmt::Expr(e, _) => expr_has_return(e),
        _ => false,
    })
}

fn expr_has_effects(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) | Expr::Path(_) => false,
        Expr::Paren(p) => expr_has_effects(&p.expr),
        Expr::Group(g) => expr_has_effects(&g.expr),
        Expr::Unary(u) => expr_has_effects(&u.expr),
        Expr::Binary(b) => {
            let is_compound = matches!(
                b.op,
                BinOp::AddAssign(_)
                    | BinOp::SubAssign(_)
                    | BinOp::MulAssign(_)
                    | BinOp::DivAssign(_)
                    | BinOp::RemAssign(_)
                    | BinOp::BitXorAssign(_)
                    | BinOp::BitAndAssign(_)
                    | BinOp::BitOrAssign(_)
                    | BinOp::ShlAssign(_)
                    | BinOp::ShrAssign(_)
            );
            is_compound || expr_has_effects(&b.left) || expr_has_effects(&b.right)
        }
        Expr::Call(c) => c.args.iter().any(expr_has_effects),
        Expr::If(i) => {
            expr_has_effects(&i.cond)
                || stmts_have_effects(&i.then_branch.stmts)
                || i.else_branch
                    .as_ref()
                    .is_some_and(|(_, e)| expr_has_effects(e))
        }
        Expr::Block(b) => stmts_have_effects(&b.block.stmts),
        Expr::While(w) => expr_has_effects(&w.cond) || stmts_have_effects(&w.body.stmts),
        _ => true,
    }
}

fn stmts_have_effects(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Local(l) => l.init.as_ref().is_some_and(|i| expr_has_effects(&i.expr)),
        Stmt::Expr(e, _) => expr_has_effects(e),
        _ => true,
    })
}

fn fn_body_needs_return_block(block: &Block) -> bool {
    if block.stmts.is_empty() {
        return false;
    }
    let last_idx = block.stmts.len() - 1;
    if stmts_have_return(&block.stmts[..last_idx]) {
        return true;
    }
    match &block.stmts[last_idx] {
        Stmt::Expr(Expr::Return(r), _) => r.expr.as_ref().is_some_and(|e| expr_has_return(e)),
        Stmt::Expr(e, _) => expr_has_return(e),
        Stmt::Local(l) => l.init.as_ref().is_some_and(|i| expr_has_return(&i.expr)),
        _ => false,
    }
}

struct Compiler<'a> {
    consts: BTreeMap<String, u32>,
    helpers: BTreeMap<String, FnDef<'a>>,
    wb: WasmBuilder,
    scopes: Vec<BTreeMap<String, LocalVar>>,
    cur_locals: u32,
    max_locals: u32,
    cur_depth: u32,
    return_target_depth: Option<u32>,
    current_ret_ty: ValTy,
    inline_stack: Vec<String>,
}

impl<'a> Compiler<'a> {
    fn new(consts: BTreeMap<String, u32>, helpers: BTreeMap<String, FnDef<'a>>) -> Self {
        Self {
            consts,
            helpers,
            wb: WasmBuilder::with_export("check"),
            scopes: Vec::new(),
            cur_locals: 1,
            max_locals: 1,
            cur_depth: 0,
            return_target_depth: None,
            current_ret_ty: ValTy::U32,
            inline_stack: Vec::new(),
        }
    }

    fn alloc_local(&mut self) -> u32 {
        let idx = self.cur_locals;
        self.cur_locals += 1;
        if self.cur_locals > self.max_locals {
            self.max_locals = self.cur_locals;
        }
        idx
    }

    fn lookup_var(&self, name: &str) -> Option<LocalVar> {
        for scope in self.scopes.iter().rev() {
            if let Some(&v) = scope.get(name) {
                return Some(v);
            }
        }
        None
    }

    fn compile_fn_body(&mut self, block: &Block, expected_ret: ValTy) -> Result<(), CompileError> {
        if block.stmts.is_empty() {
            return Err(CompileError::TypeError("empty function body".into()));
        }
        let last_idx = block.stmts.len() - 1;
        for stmt in &block.stmts[..last_idx] {
            self.compile_stmt(stmt)?;
        }
        match &block.stmts[last_idx] {
            Stmt::Expr(e, None) => {
                let got = self.compile_expr(e)?;
                if got != expected_ret {
                    return Err(CompileError::TypeError("function return type mismatch".into()));
                }
                Ok(())
            }
            Stmt::Expr(Expr::Return(r), _) => {
                let Some(ret_expr) = &r.expr else {
                    return Err(CompileError::TypeError("return requires value".into()));
                };
                let got = self.compile_expr(ret_expr)?;
                if got != expected_ret {
                    return Err(CompileError::TypeError("return type mismatch".into()));
                }
                Ok(())
            }
            Stmt::Expr(Expr::If(i), _) if i.else_branch.is_some() => {
                let got = self.compile_if_expr(i)?;
                if got != expected_ret {
                    return Err(CompileError::TypeError("if return type mismatch".into()));
                }
                Ok(())
            }
            _ => Err(CompileError::TypeError(
                "function body must end with return expression".into(),
            )),
        }
    }

    fn compile_block_expr(&mut self, block: &Block) -> Result<ValTy, CompileError> {
        let saved_locals = self.cur_locals;
        self.scopes.push(BTreeMap::new());
        let res = (|| {
            if block.stmts.is_empty() {
                return Err(CompileError::TypeError("empty value block".into()));
            }
            let last_idx = block.stmts.len() - 1;
            for stmt in &block.stmts[..last_idx] {
                self.compile_stmt(stmt)?;
            }
            match &block.stmts[last_idx] {
                Stmt::Expr(e, None) => self.compile_expr(e),
                _ => Err(CompileError::TypeError(
                    "value block must end with tail expression".into(),
                )),
            }
        })();
        self.scopes.pop();
        self.cur_locals = saved_locals;
        res
    }

    fn compile_block_void(&mut self, block: &Block) -> Result<(), CompileError> {
        let saved_locals = self.cur_locals;
        self.scopes.push(BTreeMap::new());
        let res = (|| {
            for stmt in &block.stmts {
                self.compile_stmt(stmt)?;
            }
            Ok(())
        })();
        self.scopes.pop();
        self.cur_locals = saved_locals;
        res
    }

    fn compile_stmt(&mut self, stmt: &Stmt) -> Result<(), CompileError> {
        match stmt {
            Stmt::Local(l) => {
                let Some(init) = &l.init else {
                    return Err(CompileError::Unsupported("uninitialized let".into()));
                };
                if init.diverge.is_some() {
                    return Err(CompileError::Unsupported("let-else".into()));
                }
                let (name_opt, is_mut, ann_ty) = match &l.pat {
                    Pat::Type(pt) => {
                        let (n, m) = pat_binding(&pt.pat)?;
                        (n, m, Some(resolve_ty(&pt.ty)?))
                    }
                    pat => {
                        let (n, m) = pat_binding(pat)?;
                        (n, m, None)
                    }
                };
                let got_ty = self.compile_expr(&init.expr)?;
                if let Some(exp) = ann_ty {
                    if got_ty != exp {
                        return Err(CompileError::TypeError("let type mismatch".into()));
                    }
                }
                if let Some(name) = name_opt {
                    let wasm_idx = self.alloc_local();
                    self.wb.local_set(wasm_idx);
                    self.scopes.last_mut().expect("active scope").insert(
                        name,
                        LocalVar {
                            wasm_idx,
                            ty: got_ty,
                            mutable: is_mut,
                        },
                    );
                } else {
                    self.wb.drop_val();
                }
                Ok(())
            }
            Stmt::Macro(m) => {
                check_path(&m.mac.path)?;
                let name = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                Err(CompileError::ForbiddenImpure(format!("{name}!")))
            }
            Stmt::Item(it) => Err(reject_item(it)),
            Stmt::Expr(expr, _) => self.compile_void_expr(expr),
        }
    }

    fn compile_void_expr(&mut self, expr: &Expr) -> Result<(), CompileError> {
        match expr {
            Expr::Return(r) => {
                let Some(val_expr) = &r.expr else {
                    return Err(CompileError::TypeError("return requires value".into()));
                };
                let got = self.compile_expr(val_expr)?;
                if got != self.current_ret_ty {
                    return Err(CompileError::TypeError("return type mismatch".into()));
                }
                match self.return_target_depth {
                    None => {
                        self.wb.ret();
                    }
                    Some(target) => {
                        let rel = self.cur_depth - target;
                        self.wb.br(rel);
                    }
                }
                Ok(())
            }
            Expr::Assign(a) => {
                let Some(name) = expr_ident(&a.left) else {
                    return Err(CompileError::ForbiddenMutability(
                        "assignment target must be local variable".into(),
                    ));
                };
                let Some(var) = self.lookup_var(&name) else {
                    return Err(CompileError::TypeError(format!("unknown variable {name}")));
                };
                if !var.mutable {
                    return Err(CompileError::ForbiddenMutability(format!(
                        "cannot assign to immutable local {name}"
                    )));
                }
                let got = self.compile_expr(&a.right)?;
                if got != var.ty {
                    return Err(CompileError::TypeError("assignment type mismatch".into()));
                }
                self.wb.local_set(var.wasm_idx);
                Ok(())
            }
            Expr::Binary(b) if matches!(b.op, BinOp::AddAssign(_)) => {
                let Some(name) = expr_ident(&b.left) else {
                    return Err(CompileError::ForbiddenMutability(
                        "compound assign target must be local variable".into(),
                    ));
                };
                let Some(var) = self.lookup_var(&name) else {
                    return Err(CompileError::TypeError(format!("unknown variable {name}")));
                };
                if !var.mutable || var.ty != ValTy::U32 {
                    return Err(CompileError::ForbiddenMutability(format!(
                        "cannot += local {name}"
                    )));
                }
                self.wb.local_get(var.wasm_idx);
                let rhs_ty = self.compile_expr(&b.right)?;
                if rhs_ty != ValTy::U32 {
                    return Err(CompileError::TypeError("+= expects u32".into()));
                }
                self.wb.i32_add().local_set(var.wasm_idx);
                Ok(())
            }
            Expr::If(i) => self.compile_if_void(i),
            Expr::While(w) => self.compile_while(w),
            Expr::Block(b) => self.compile_block_void(&b.block),
            Expr::Loop(_) => Err(CompileError::UnboundedLoop("unbounded `loop`".into())),
            Expr::ForLoop(_) => Err(CompileError::Unsupported("`for` loop".into())),
            Expr::Unsafe(_) => Err(CompileError::ForbiddenUnsafe("unsafe block".into())),
            Expr::Break(_) | Expr::Continue(_) => Err(CompileError::UnboundedLoop(
                "break/continue forbidden in bounded loops".into(),
            )),
            Expr::Macro(m) => {
                check_path(&m.mac.path)?;
                let name = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                Err(CompileError::ForbiddenImpure(format!("{name}!")))
            }
            other => {
                let _ = self.compile_expr(other)?;
                self.wb.drop_val();
                Ok(())
            }
        }
    }

    fn compile_if_void(&mut self, i: &syn::ExprIf) -> Result<(), CompileError> {
        let cond_ty = self.compile_expr(&i.cond)?;
        if cond_ty != ValTy::Bool {
            return Err(CompileError::TypeError("if condition must be bool".into()));
        }
        self.wb.if_void();
        self.cur_depth += 1;
        self.compile_block_void(&i.then_branch)?;
        if let Some((_, else_expr)) = &i.else_branch {
            self.wb.else_();
            match &**else_expr {
                Expr::Block(b) => self.compile_block_void(&b.block)?,
                Expr::If(nested) => self.compile_if_void(nested)?,
                _ => return Err(CompileError::Unsupported("unsupported else branch".into())),
            }
        }
        self.cur_depth -= 1;
        self.wb.end();
        Ok(())
    }

    fn compile_if_expr(&mut self, i: &syn::ExprIf) -> Result<ValTy, CompileError> {
        let Some((_, else_expr)) = &i.else_branch else {
            return Err(CompileError::TypeError("value if requires else branch".into()));
        };
        let cond_ty = self.compile_expr(&i.cond)?;
        if cond_ty != ValTy::Bool {
            return Err(CompileError::TypeError("if condition must be bool".into()));
        }
        self.wb.if_i32();
        self.cur_depth += 1;
        let then_ty = self.compile_block_expr(&i.then_branch)?;
        self.wb.else_();
        let else_ty = match &**else_expr {
            Expr::Block(b) => self.compile_block_expr(&b.block)?,
            Expr::If(nested) => self.compile_if_expr(nested)?,
            _ => return Err(CompileError::Unsupported("unsupported else branch".into())),
        };
        self.cur_depth -= 1;
        self.wb.end();
        if then_ty != else_ty {
            return Err(CompileError::TypeError("if/else branch type mismatch".into()));
        }
        Ok(then_ty)
    }

    fn compile_while(&mut self, w: &syn::ExprWhile) -> Result<(), CompileError> {
        if w.label.is_some() {
            return Err(CompileError::Unsupported("labeled while loop".into()));
        }
        let Expr::Binary(cond_bin) = &*w.cond else {
            return Err(CompileError::UnboundedLoop(
                "while condition must be `var < CONST`".into(),
            ));
        };
        if !matches!(cond_bin.op, BinOp::Lt(_)) {
            return Err(CompileError::UnboundedLoop(
                "while condition must use `<` with constant bound".into(),
            ));
        }
        let Some(counter_name) = expr_ident(&cond_bin.left) else {
            return Err(CompileError::UnboundedLoop(
                "while LHS must be a loop counter local".into(),
            ));
        };
        let Some(counter_var) = self.lookup_var(&counter_name) else {
            return Err(CompileError::TypeError(format!(
                "unknown loop counter {counter_name}"
            )));
        };
        if !counter_var.mutable || counter_var.ty != ValTy::U32 {
            return Err(CompileError::UnboundedLoop(format!(
                "loop counter {counter_name} must be `mut u32`"
            )));
        }
        let bound = eval_const_u32(&cond_bin.right, &self.consts).map_err(|_| {
            CompileError::UnboundedLoop("while bound must be compile-time u32 constant".into())
        })?;
        if bound == 0 || bound > MAX_LOOP_BOUND {
            return Err(CompileError::UnboundedLoop(format!(
                "while bound {bound} out of range 1..={MAX_LOOP_BOUND}"
            )));
        }
        let Some((last_stmt, prefix)) = w.body.stmts.split_last() else {
            return Err(CompileError::UnboundedLoop("empty while body".into()));
        };
        let Some(step) = stmt_matches_counter_inc(last_stmt, &counter_name, &self.consts) else {
            return Err(CompileError::UnboundedLoop(format!(
                "while body must end with `{counter_name} = {counter_name} + K;`"
            )));
        };
        if step == 0 || step > bound {
            return Err(CompileError::UnboundedLoop(format!(
                "invalid loop step {step}"
            )));
        }
        if stmts_assign_var(prefix, &counter_name) {
            return Err(CompileError::UnboundedLoop(format!(
                "loop counter {counter_name} mutated inside body before trailing increment"
            )));
        }

        self.wb.block_void().loop_void();
        self.cur_depth += 2;
        self.wb
            .local_get(counter_var.wasm_idx)
            .i32_const(bound as i32)
            .i32_ge_u()
            .br_if(1);

        self.compile_block_void(&w.body)?;

        self.wb.br(0);
        self.cur_depth -= 2;
        self.wb.end().end();
        Ok(())
    }

    fn compile_expr(&mut self, expr: &Expr) -> Result<ValTy, CompileError> {
        match expr {
            Expr::Paren(p) => self.compile_expr(&p.expr),
            Expr::Group(g) => self.compile_expr(&g.expr),
            Expr::Block(b) => self.compile_block_expr(&b.block),
            Expr::Lit(el) => match &el.lit {
                Lit::Float(f) => Err(CompileError::ForbiddenFloat(f.to_string())),
                Lit::Bool(b) => {
                    self.wb.i32_const(if b.value { 1 } else { 0 });
                    Ok(ValTy::Bool)
                }
                Lit::Int(li) => {
                    let v = parse_u32_lit(li)?;
                    self.wb.i32_const(v as i32);
                    Ok(ValTy::U32)
                }
                _ => Err(CompileError::Unsupported("literal".into())),
            },
            Expr::Path(ep) => {
                let name = single_ident(&ep.path)?;
                if let Some(var) = self.lookup_var(&name) {
                    self.wb.local_get(var.wasm_idx);
                    Ok(var.ty)
                } else if let Some(&val) = self.consts.get(&name) {
                    self.wb.i32_const(val as i32);
                    Ok(ValTy::U32)
                } else {
                    Err(CompileError::TypeError(format!("unknown identifier {name}")))
                }
            }
            Expr::Unary(u) => match u.op {
                UnOp::Not(_) => {
                    let ty = self.compile_expr(&u.expr)?;
                    match ty {
                        ValTy::Bool => {
                            self.wb.i32_eqz();
                            Ok(ValTy::Bool)
                        }
                        ValTy::U32 => {
                            self.wb.i32_const(-1).i32_xor();
                            Ok(ValTy::U32)
                        }
                    }
                }
                _ => Err(CompileError::Unsupported("unary operator".into())),
            },
            Expr::Binary(b) => self.compile_binary(b),
            Expr::If(i) => self.compile_if_expr(i),
            Expr::Call(c) => self.compile_call(c),
            Expr::Unsafe(_) => Err(CompileError::ForbiddenUnsafe("unsafe expression".into())),
            Expr::Async(_) | Expr::Await(_) => {
                Err(CompileError::ForbiddenImpure("async/await".into()))
            }
            Expr::Reference(r) if r.mutability.is_some() => {
                Err(CompileError::ForbiddenMutability("&mut".into()))
            }
            Expr::Reference(_) => Err(CompileError::Unsupported("reference".into())),
            Expr::RawAddr(r) if matches!(r.mutability, PointerMutability::Mut(_)) => {
                Err(CompileError::ForbiddenMutability("&raw mut".into()))
            }
            Expr::RawAddr(_) => Err(CompileError::Unsupported("raw pointer".into())),
            Expr::Assign(_) => Err(CompileError::ForbiddenMutability(
                "assignment cannot be used as value expression".into(),
            )),
            Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => {
                Err(CompileError::UnboundedLoop("loop in value position".into()))
            }
            Expr::Macro(m) => {
                check_path(&m.mac.path)?;
                let name = m
                    .mac
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                Err(CompileError::ForbiddenImpure(format!("{name}!")))
            }
            Expr::Cast(c) => {
                let _ = resolve_ty(&c.ty)?;
                let _ = self.compile_expr(&c.expr)?;
                Err(CompileError::Unsupported("cast expression".into()))
            }
            Expr::Return(_) => Err(CompileError::Unsupported(
                "return in value expression position".into(),
            )),
            _ => Err(CompileError::Unsupported("expression".into())),
        }
    }

    fn compile_binary(&mut self, b: &syn::ExprBinary) -> Result<ValTy, CompileError> {
        if matches!(
            b.op,
            BinOp::AddAssign(_)
                | BinOp::SubAssign(_)
                | BinOp::MulAssign(_)
                | BinOp::DivAssign(_)
                | BinOp::RemAssign(_)
                | BinOp::BitXorAssign(_)
                | BinOp::BitAndAssign(_)
                | BinOp::BitOrAssign(_)
                | BinOp::ShlAssign(_)
                | BinOp::ShrAssign(_)
        ) {
            return Err(CompileError::ForbiddenMutability(
                "compound assignment in expression position".into(),
            ));
        }
        match b.op {
            BinOp::And(_) => {
                let lt = self.compile_expr(&b.left)?;
                if lt != ValTy::Bool {
                    return Err(CompileError::TypeError("&& requires bool".into()));
                }
                self.wb.if_i32();
                self.cur_depth += 1;
                let rt = self.compile_expr(&b.right)?;
                if rt != ValTy::Bool {
                    return Err(CompileError::TypeError("&& requires bool".into()));
                }
                self.wb.else_().i32_const(0);
                self.cur_depth -= 1;
                self.wb.end();
                Ok(ValTy::Bool)
            }
            BinOp::Or(_) => {
                let lt = self.compile_expr(&b.left)?;
                if lt != ValTy::Bool {
                    return Err(CompileError::TypeError("|| requires bool".into()));
                }
                self.wb.if_i32().i32_const(1).else_();
                self.cur_depth += 1;
                let rt = self.compile_expr(&b.right)?;
                if rt != ValTy::Bool {
                    return Err(CompileError::TypeError("|| requires bool".into()));
                }
                self.cur_depth -= 1;
                self.wb.end();
                Ok(ValTy::Bool)
            }
            BinOp::Eq(_) | BinOp::Ne(_) => {
                let lt = self.compile_expr(&b.left)?;
                let rt = self.compile_expr(&b.right)?;
                if lt != rt {
                    return Err(CompileError::TypeError("==/!= operand type mismatch".into()));
                }
                if matches!(b.op, BinOp::Eq(_)) {
                    self.wb.i32_eq();
                } else {
                    self.wb.i32_ne();
                }
                Ok(ValTy::Bool)
            }
            BinOp::Lt(_) | BinOp::Ge(_) => {
                let lt = self.compile_expr(&b.left)?;
                let rt = self.compile_expr(&b.right)?;
                if lt != ValTy::U32 || rt != ValTy::U32 {
                    return Err(CompileError::TypeError("comparison expects u32".into()));
                }
                match b.op {
                    BinOp::Lt(_) => self.wb.i32_lt_u(),
                    BinOp::Ge(_) => self.wb.i32_ge_u(),
                    _ => unreachable!(),
                };
                Ok(ValTy::Bool)
            }
            BinOp::Le(_) | BinOp::Gt(_) => {
                if !expr_has_effects(&b.left) && !expr_has_effects(&b.right) {
                    let rt = self.compile_expr(&b.right)?;
                    let lt = self.compile_expr(&b.left)?;
                    if lt != ValTy::U32 || rt != ValTy::U32 {
                        return Err(CompileError::TypeError("comparison expects u32".into()));
                    }
                } else {
                    let lt = self.compile_expr(&b.left)?;
                    if lt != ValTy::U32 {
                        return Err(CompileError::TypeError("comparison expects u32".into()));
                    }
                    let saved_locals = self.cur_locals;
                    let tmp_l = self.alloc_local();
                    self.wb.local_set(tmp_l);
                    let rt = self.compile_expr(&b.right)?;
                    if rt != ValTy::U32 {
                        return Err(CompileError::TypeError("comparison expects u32".into()));
                    }
                    self.wb.local_get(tmp_l);
                    self.cur_locals = saved_locals;
                }
                match b.op {
                    BinOp::Le(_) => self.wb.i32_ge_u(),
                    BinOp::Gt(_) => self.wb.i32_lt_u(),
                    _ => unreachable!(),
                };
                Ok(ValTy::Bool)
            }
            BinOp::Add(_)
            | BinOp::Sub(_)
            | BinOp::Mul(_)
            | BinOp::BitAnd(_)
            | BinOp::BitOr(_)
            | BinOp::BitXor(_)
            | BinOp::Shl(_)
            | BinOp::Shr(_) => {
                let lt = self.compile_expr(&b.left)?;
                let rt = self.compile_expr(&b.right)?;
                if lt != ValTy::U32 || rt != ValTy::U32 {
                    return Err(CompileError::TypeError("arithmetic/bitwise expects u32".into()));
                }
                match b.op {
                    BinOp::Add(_) => self.wb.i32_add(),
                    BinOp::Sub(_) => self.wb.i32_sub(),
                    BinOp::Mul(_) => self.wb.i32_mul(),
                    BinOp::BitAnd(_) => self.wb.i32_and(),
                    BinOp::BitOr(_) => self.wb.i32_or(),
                    BinOp::BitXor(_) => self.wb.i32_xor(),
                    BinOp::Shl(_) => self.wb.i32_shl(),
                    BinOp::Shr(_) => self.wb.i32_shr_u(),
                    _ => unreachable!(),
                };
                Ok(ValTy::U32)
            }
            _ => {
                let _ = self.compile_expr(&b.left)?;
                let _ = self.compile_expr(&b.right)?;
                Err(CompileError::Unsupported("binary operator".into()))
            }
        }
    }

    fn compile_call(&mut self, c: &syn::ExprCall) -> Result<ValTy, CompileError> {
        let Expr::Path(ep) = &*c.func else {
            return Err(CompileError::Unsupported("indirect call".into()));
        };
        let name = single_ident(&ep.path)?;
        if name == "check" || self.inline_stack.contains(&name) {
            return Err(CompileError::Recursion(format!("recursive call to {name}")));
        }
        if self.inline_stack.len() >= MAX_INLINE_DEPTH {
            return Err(CompileError::Recursion("inline depth exceeded".into()));
        }
        let Some(def) = self.helpers.get(&name) else {
            return Err(CompileError::TypeError(format!("unknown function {name}")));
        };
        let params = def.params.clone();
        let ret = def.ret;
        let body = def.body;

        if c.args.len() != params.len() {
            return Err(CompileError::TypeError(format!(
                "{name} expects {} args, got {}",
                params.len(),
                c.args.len()
            )));
        }

        let saved_locals = self.cur_locals;
        for (arg, (_, pty)) in c.args.iter().zip(&params) {
            let got = self.compile_expr(arg)?;
            if got != *pty {
                return Err(CompileError::TypeError(format!(
                    "argument type mismatch calling {name}"
                )));
            }
        }

        let mut param_indices = Vec::with_capacity(params.len());
        for _ in &params {
            param_indices.push(self.alloc_local());
        }
        for &idx in param_indices.iter().rev() {
            self.wb.local_set(idx);
        }

        let mut helper_scope = BTreeMap::new();
        for ((pname, pty), wasm_idx) in params.into_iter().zip(param_indices) {
            helper_scope.insert(
                pname,
                LocalVar {
                    wasm_idx,
                    ty: pty,
                    mutable: false,
                },
            );
        }

        let saved_scopes = std::mem::replace(&mut self.scopes, vec![helper_scope]);
        let saved_ret_depth = self.return_target_depth;
        let saved_ret_ty = self.current_ret_ty;
        self.current_ret_ty = ret;
        self.inline_stack.push(name);

        let needs_block = fn_body_needs_return_block(body);
        if needs_block {
            self.wb.block_i32();
            self.cur_depth += 1;
            self.return_target_depth = Some(self.cur_depth);
        }

        let res = self.compile_fn_body(body, ret);

        if needs_block {
            self.cur_depth -= 1;
            self.wb.end();
        }

        self.inline_stack.pop();
        self.return_target_depth = saved_ret_depth;
        self.current_ret_ty = saved_ret_ty;
        self.scopes = saved_scopes;
        self.cur_locals = saved_locals;

        res?;
        Ok(ret)
    }
}

fn reject_item(item: &Item) -> CompileError {
    match item {
        Item::Fn(f) if f.sig.unsafety.is_some() => {
            CompileError::ForbiddenUnsafe(format!("unsafe fn {}", f.sig.ident))
        }
        Item::Fn(f) if f.sig.asyncness.is_some() || f.sig.abi.is_some() => {
            CompileError::ForbiddenImpure(format!("fn {}", f.sig.ident))
        }
        Item::Static(s) if matches!(s.mutability, StaticMutability::Mut(_)) => {
            CompileError::ForbiddenMutability(format!("static mut {}", s.ident))
        }
        Item::Static(s) => CompileError::ForbiddenImpure(format!("static {}", s.ident)),
        Item::Impl(syn::ItemImpl { unsafety: Some(_), .. })
        | Item::Trait(syn::ItemTrait { unsafety: Some(_), .. }) => {
            CompileError::ForbiddenUnsafe("unsafe item".into())
        }
        Item::ForeignMod(_) | Item::ExternCrate(_) => {
            CompileError::ForbiddenImpure("extern".into())
        }
        Item::Use(u) => {
            let s = quote_use_head(&u.tree);
            if s == "std" {
                CompileError::ForbiddenImpure("use std".into())
            } else {
                CompileError::Unsupported("use item".into())
            }
        }
        _ => CompileError::Unsupported("unsupported item".into()),
    }
}

fn quote_use_head(t: &syn::UseTree) -> String {
    match t {
        syn::UseTree::Path(p) => p.ident.to_string(),
        syn::UseTree::Name(n) => n.ident.to_string(),
        syn::UseTree::Rename(r) => r.ident.to_string(),
        _ => String::new(),
    }
}

fn parse_fn_sig<'a>(f: &'a ItemFn) -> Result<(String, FnDef<'a>), CompileError> {
    if f.sig.unsafety.is_some() {
        return Err(CompileError::ForbiddenUnsafe(format!(
            "unsafe fn {}",
            f.sig.ident
        )));
    }
    if f.sig.asyncness.is_some() || f.sig.abi.is_some() {
        return Err(CompileError::ForbiddenImpure(format!("fn {}", f.sig.ident)));
    }
    if !f.sig.generics.params.is_empty() || f.sig.variadic.is_some() {
        return Err(CompileError::Unsupported("generics/variadic".into()));
    }
    let ReturnType::Type(_, rty) = &f.sig.output else {
        return Err(CompileError::TypeError(format!(
            "fn {} needs explicit return type",
            f.sig.ident
        )));
    };
    let ret = resolve_ty(rty)?;
    let mut params = Vec::with_capacity(f.sig.inputs.len());
    for arg in &f.sig.inputs {
        let FnArg::Typed(pt) = arg else {
            return Err(match arg {
                FnArg::Receiver(r) if r.mutability.is_some() => {
                    CompileError::ForbiddenMutability("mut self".into())
                }
                _ => CompileError::Unsupported("self parameter".into()),
            });
        };
        let (name_opt, is_mut) = pat_binding(&pt.pat)?;
        if is_mut {
            return Err(CompileError::ForbiddenMutability("mut parameter".into()));
        }
        let pty = resolve_ty(&pt.ty)?;
        let pname = name_opt.unwrap_or_else(|| format!("_arg{}", params.len()));
        if params.iter().any(|(existing, _)| existing == &pname) {
            return Err(CompileError::TypeError(format!("duplicate param {pname}")));
        }
        params.push((pname, pty));
    }
    Ok((
        f.sig.ident.to_string(),
        FnDef {
            params,
            ret,
            body: &f.block,
        },
    ))
}

fn parse_const(c: &ItemConst, consts: &mut BTreeMap<String, u32>) -> Result<(), CompileError> {
    let ty = resolve_ty(&c.ty)?;
    if ty != ValTy::U32 {
        return Err(CompileError::TypeError("const must be u32".into()));
    }
    let val = eval_const_u32(&c.expr, consts)?;
    let name = c.ident.to_string();
    if consts.insert(name.clone(), val).is_some() {
        return Err(CompileError::TypeError(format!("duplicate const {name}")));
    }
    Ok(())
}

pub fn compile_source_to_wasm(source: &str) -> Result<Vec<u8>, CompileError> {
    let file = syn::parse_file(source).map_err(|e| CompileError::Parse(e.to_string()))?;
    for a in &file.attrs {
        let ok = a
            .path()
            .get_ident()
            .is_some_and(|i| matches!(i.to_string().as_str(), "no_std" | "allow" | "doc"));
        if !ok {
            return Err(CompileError::Unsupported("crate attribute".into()));
        }
    }

    let mut consts = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    let mut entry: Option<FnDef<'_>> = None;

    for item in &file.items {
        match item {
            Item::Const(c) => parse_const(c, &mut consts)?,
            Item::Fn(f) => {
                let (name, def) = parse_fn_sig(f)?;
                if name == "check" {
                    if !matches!(f.vis, Visibility::Public(_)) {
                        return Err(CompileError::MissingEntrypoint);
                    }
                    if def.params.len() != 1
                        || def.params[0].1 != ValTy::U32
                        || def.ret != ValTy::U32
                    {
                        return Err(CompileError::TypeError(
                            "`pub fn check` must have signature `(packed: u32) -> u32`".into(),
                        ));
                    }
                    if entry.replace(def).is_some() {
                        return Err(CompileError::TypeError("duplicate `check`".into()));
                    }
                } else if helpers.insert(name.clone(), def).is_some() {
                    return Err(CompileError::TypeError(format!("duplicate fn {name}")));
                }
            }
            other => return Err(reject_item(other)),
        }
    }

    let entry = entry.ok_or(CompileError::MissingEntrypoint)?;
    let param_name = entry.params[0].0.clone();

    let mut compiler = Compiler::new(consts, helpers);
    let mut root_scope = BTreeMap::new();
    root_scope.insert(
        param_name,
        LocalVar {
            wasm_idx: 0,
            ty: ValTy::U32,
            mutable: false,
        },
    );
    compiler.scopes.push(root_scope);
    compiler.compile_fn_body(entry.body, ValTy::U32)?;

    let extra_locals = compiler.max_locals.saturating_sub(1);
    compiler.wb.local_i32s(extra_locals);
    compiler
        .wb
        .finish_narrow_verified()
        .map_err(|e| CompileError::WasmVerify(format!("{e:?}")))
}

pub fn compile_file_to_wasm(path: &Path) -> Result<Vec<u8>, CompileError> {
    let source =
        std::fs::read_to_string(path).map_err(|e| CompileError::Io(format!("{}: {e}", path.display())))?;
    compile_source_to_wasm(&source)
}
