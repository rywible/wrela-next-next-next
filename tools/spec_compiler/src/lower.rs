use std::collections::BTreeMap;

use holw_core::hol::{ConstSig, HolArena, ProofOp, TermId, TermKind, TypeId, CONST_EVAL_WASM, CONST_WASM_DECODE_OK, CONST_WASM_IS_OK, CONST_WASM_STEP};
use holw_sdk::detwasm::{Trap, Val, VmOutcome};
use syn::{Attribute, BinOp, Block, Expr, Fields, FnArg, Item, ItemEnum, ItemFn, ItemStruct, Lit, Member, Pat, Path, PointerMutability, ReturnType, StaticMutability, Stmt, Type, UnOp, UseTree};

use crate::{spec_const_id, SpecError as E, SPEC_CONST_BASE};

#[derive(Clone, PartialEq, Eq)]
enum SpecType { Bool, U32, U64, Hash, Bytes, Outcome, Enum(String), Struct(String) }
struct StructInfo { fields: Vec<(String, SpecType)>, ctor_id: u32, hol_ty: TypeId }
struct FnInfo { const_id: u32, params: Vec<SpecType>, ret: SpecType }
#[derive(Clone, Copy)]
enum ConstVal { U32(u32), U64(u64) }
type FieldMap = BTreeMap<String, (TermId, SpecType)>;
#[derive(Clone)]
struct TypedTerm { term: TermId, ty: SpecType, fields: Option<FieldMap> }
impl TypedTerm { fn plain(term: TermId, ty: SpecType) -> Self { Self { term, ty, fields: None } } }

pub(crate) struct LoweredDef { pub name: String, pub is_intent: bool, pub const_id: u32, pub rhs: TermId }
pub(crate) struct LoweredFile { pub arena: HolArena, pub ops: Vec<ProofOp>, pub defs: Vec<LoweredDef>, pub const_names: BTreeMap<u32, String> }

#[derive(Default)]
struct Lowerer {
    arena: HolArena, ops: Vec<ProofOp>, defs: Vec<LoweredDef>,
    enums: BTreeMap<String, Vec<(String, u32)>>, structs: BTreeMap<String, StructInfo>,
    fns: BTreeMap<String, FnInfo>, consts: BTreeMap<String, ConstVal>, const_names: BTreeMap<u32, String>,
    next_fvar: u32, allow_unpack: bool, unpacks: Vec<(TermId, Vec<(u32, TypeId)>)>,
}

fn te(s: impl ToString) -> E { E::TypeError(s.to_string()) }
fn ue(s: impl Into<String>) -> E { E::Unsupported(s.into()) }
fn req_bool(ty: &SpecType, ctx: &str) -> Result<(), E> { if *ty == SpecType::Bool { Ok(()) } else { Err(te(format!("{ctx} expects bool"))) } }

fn attr_kind(attrs: &[Attribute]) -> Result<Option<&'static str>, E> {
    let mut found = None;
    for a in attrs {
        let n = a.path().get_ident().map(ToString::to_string).unwrap_or_default();
        let k = match n.as_str() { "spec_type" => Some("spec_type"), "spec_fn" => Some("spec_fn"), "intent" => Some("intent"), "doc" | "allow" => None, _ => return Err(ue(format!("#[{n}]"))) };
        if k.is_some() && found.replace(k.unwrap()).is_some() { return Err(ue("multiple spec attrs")); }
    }
    Ok(found)
}

fn check_use(t: &UseTree) -> Result<(), E> {
    match t {
        UseTree::Path(p) if p.ident == "std" => Err(E::ForbiddenImpure("std::".into())),
        UseTree::Path(p) => check_use(&p.tree),
        UseTree::Name(syn::UseName { ident: id }) | UseTree::Rename(syn::UseRename { ident: id, .. }) if id == "std" => Err(E::ForbiddenImpure("std".into())),
        UseTree::Group(g) => g.items.iter().try_for_each(check_use), _ => Ok(()),
    }
}

fn check_path(p: &Path) -> Result<(), E> {
    if p.segments.first().is_some_and(|s| s.ident == "std") { return Err(E::ForbiddenImpure("std::".into())); }
    for s in &p.segments { if s.ident == "f32" || s.ident == "f64" { return Err(E::ForbiddenFloat(s.ident.to_string())); } }
    Ok(())
}

fn ident(p: &Path) -> Result<String, E> {
    if p.leading_colon.is_some() || p.segments.len() != 1 || !p.segments[0].arguments.is_empty() { return Err(te("expected identifier")); }
    Ok(p.segments[0].ident.to_string())
}

fn pat_ident(pat: &Pat) -> Result<Option<String>, E> {
    match pat {
        Pat::Ident(pi) if pi.mutability.is_some() => Err(E::ForbiddenMutability(format!("mut {}", pi.ident))),
        Pat::Ident(pi) => Ok(Some(pi.ident.to_string())), Pat::Wild(_) => Ok(None),
        Pat::Reference(pr) if pr.mutability.is_some() => Err(E::ForbiddenMutability("&mut".into())),
        Pat::Paren(p) => pat_ident(&p.pat), _ => Err(ue("pattern")),
    }
}

fn reject_item(item: &Item) -> E {
    match item {
        Item::Fn(f) if f.sig.unsafety.is_some() => E::ForbiddenUnsafe(format!("unsafe fn {}", f.sig.ident)),
        Item::Fn(f) if f.sig.asyncness.is_some() || f.sig.abi.is_some() => E::ForbiddenImpure(format!("fn {}", f.sig.ident)),
        Item::Static(s) if matches!(s.mutability, StaticMutability::Mut(_)) => E::ForbiddenMutability(format!("static mut {}", s.ident)),
        Item::Static(s) => E::ForbiddenImpure(format!("static {}", s.ident)),
        Item::Impl(syn::ItemImpl { unsafety: Some(_), .. }) | Item::Trait(syn::ItemTrait { unsafety: Some(_), .. }) => E::ForbiddenUnsafe("unsafe item".into()),
        Item::ForeignMod(_) | Item::ExternCrate(_) => E::ForbiddenImpure("extern".into()),
        _ => E::UnannotatedItem("unannotated item".into()),
    }
}

fn macro_err(m: &syn::Macro) -> E { check_path(&m.path).err().unwrap_or_else(|| E::ForbiddenImpure(format!("{}!", m.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default()))) }
fn is_unsuffixed_int(e: &Expr) -> bool { match e { Expr::Paren(p) => is_unsuffixed_int(&p.expr), Expr::Lit(el) => matches!(&el.lit, Lit::Int(li) if li.suffix().is_empty()), _ => false } }

pub(crate) fn lower_file(file: &syn::File) -> Result<LoweredFile, E> {
    for a in &file.attrs { if !a.path().get_ident().is_some_and(|i| matches!(i.to_string().as_str(), "no_std" | "allow" | "doc")) { return Err(ue("crate attr")); } }
    let (mut l, mut types, mut spec_fns, mut intents) = (Lowerer::default(), Vec::new(), Vec::new(), Vec::new());
    for item in &file.items {
        match item {
            Item::Use(u) => check_use(&u.tree)?,
            Item::Const(c) => l.register_const(c)?,
            Item::Struct(s) if attr_kind(&s.attrs)? == Some("spec_type") => types.push(item),
            Item::Enum(e) if attr_kind(&e.attrs)? == Some("spec_type") => types.push(item),
            Item::Fn(f) if f.sig.unsafety.is_none() && f.sig.asyncness.is_none() && f.sig.abi.is_none() => match attr_kind(&f.attrs)? {
                Some("spec_fn") => spec_fns.push(f), Some("intent") => intents.push(f), _ => return Err(reject_item(item)),
            },
            _ => return Err(reject_item(item)),
        }
    }
    for it in types { match it { Item::Enum(e) => l.lower_enum(e)?, Item::Struct(s) => l.lower_struct(s)?, _ => unreachable!() } }
    for f in spec_fns { l.lower_fn(f, false)?; }
    for f in intents { l.lower_fn(f, true)?; }
    if !l.defs.iter().any(|d| d.is_intent) { return Err(te("missing #[intent]")); }
    Ok(LoweredFile { arena: l.arena, ops: l.ops, defs: l.defs, const_names: l.const_names })
}

impl Lowerer {
    fn fresh(&mut self) -> u32 { let id = self.next_fvar; self.next_fvar += 1; id }
    fn abs(&mut self, body: TermId, fv: u32, ty: TypeId) -> TermId { let ab = self.arena.abstract_fvar(body, fv, ty, 0); self.arena.mk_abs(ty, ab) }
    fn mk_or(&mut self, a: TermId, b: TermId) -> TermId { let (na, nb) = (self.arena.mk_not(a), self.arena.mk_not(b)); let x = self.arena.mk_and(na, nb); self.arena.mk_not(x) }
    fn conjoin(&mut self, ts: &[TermId]) -> TermId { ts[1..].iter().fold(ts[0], |a, &t| self.arena.mk_and(a, t)) }
    fn apply_all(&mut self, mut f: TermId, args: &[TermId]) -> TermId { for &a in args { f = self.arena.mk_app(f, a); } f }
    fn mk_exists_all(&mut self, vars: &[(u32, TypeId)], mut t: TermId) -> TermId { for &(v, ty) in vars.iter().rev() { let q = self.fresh(); t = self.arena.mk_exists(v, ty, t, q); } t }

    fn emit_def(&mut self, name: String, is_intent: bool, rhs: TermId) -> Result<u32, E> {
        let mut id = spec_const_id(&name);
        while let Some(ex) = self.const_names.get(&id) { if ex == &name { return Err(te(format!("duplicate {name}"))); } id = SPEC_CONST_BASE | (id.wrapping_add(1) & 0x6FFF_FFFF); }
        let ty = self.arena.type_of_mut(rhs).map_err(|e| E::Kernel(format!("{e:?}")))?;
        self.const_names.insert(id, name.clone());
        self.arena.declare_scratch_const(id, ConstSig { ty_arity: 0, ty }).map_err(|e| E::Kernel(format!("{e:?}")))?;
        self.ops.push(ProofOp::DefConst { id, ty_arity: 0, rhs }); self.defs.push(LoweredDef { name, is_intent, const_id: id, rhs });
        Ok(id)
    }

    fn hol_ty(&self, ty: &SpecType) -> TypeId {
        match ty { SpecType::Bool => self.arena.ty_bool(), SpecType::U32 | SpecType::Enum(_) => self.arena.ty_u32(), SpecType::U64 => self.arena.ty_u64(), SpecType::Hash => self.arena.ty_hash(), SpecType::Bytes => self.arena.ty_bytes(), SpecType::Outcome => self.arena.ty_outcome(), SpecType::Struct(n) => self.structs[n].hol_ty }
    }

    fn resolve_ty(&self, ty: &Type) -> Result<SpecType, E> {
        match ty {
            Type::Paren(p) => self.resolve_ty(&p.elem), Type::Group(g) => self.resolve_ty(&g.elem),
            Type::Reference(r) if r.mutability.is_some() => Err(E::ForbiddenMutability("&mut".into())),
            Type::Reference(r) => if matches!(&*r.elem, Type::Slice(s) if matches!(&*s.elem, Type::Path(tp) if ident(&tp.path).ok().as_deref() == Some("u8"))) { Ok(SpecType::Bytes) } else { Err(te("only &[u8] supported")) },
            Type::Ptr(p) if p.mutability.is_some() => Err(E::ForbiddenMutability("*mut".into())),
            Type::BareFn(b) if b.unsafety.is_some() => Err(E::ForbiddenUnsafe("unsafe fn type".into())),
            Type::BareFn(b) if b.abi.is_some() => Err(E::ForbiddenImpure("extern fn type".into())),
            Type::Path(tp) => {
                check_path(&tp.path)?;
                match ident(&tp.path)?.as_str() {
                    "bool" => Ok(SpecType::Bool), "u32" => Ok(SpecType::U32), "u64" => Ok(SpecType::U64),
                    "Hash" => Ok(SpecType::Hash), "Bytes" => Ok(SpecType::Bytes), "Outcome" => Ok(SpecType::Outcome),
                    n if self.enums.contains_key(n) => Ok(SpecType::Enum(n.into())),
                    n if self.structs.contains_key(n) => Ok(SpecType::Struct(n.into())),
                    n => Err(te(format!("unknown type {n}"))),
                }
            }
            _ => Err(te("unsupported type")),
        }
    }

    fn eval_int(&mut self, expr: &Expr, ty: SpecType) -> Result<u64, E> {
        let v = self.lower_expr(expr, &BTreeMap::new(), Some(&ty))?;
        if v.ty != ty { return Err(te("int const mismatch")); }
        match self.arena.terms.get(v.term) { Ok(TermKind::U32Lit(n)) => Ok(u64::from(*n)), Ok(TermKind::U64Lit(n)) => Ok(*n), _ => Err(te("expected int const")) }
    }

    fn register_const(&mut self, c: &syn::ItemConst) -> Result<(), E> {
        let name = c.ident.to_string();
        if self.consts.contains_key(&name) { return Err(te(format!("dup const {name}"))); }
        let val = match self.resolve_ty(&c.ty)? {
            SpecType::U32 => ConstVal::U32(self.eval_int(&c.expr, SpecType::U32)? as u32),
            SpecType::U64 => ConstVal::U64(self.eval_int(&c.expr, SpecType::U64)?),
            _ => return Err(te("const must be u32/u64")),
        };
        self.consts.insert(name, val); Ok(())
    }

    fn lower_enum(&mut self, e: &ItemEnum) -> Result<(), E> {
        let en = e.ident.to_string();
        if !e.generics.params.is_empty() || self.enums.contains_key(&en) || self.structs.contains_key(&en) || e.variants.is_empty() { return Err(te(format!("invalid enum {en}"))); }
        let mut vs = Vec::with_capacity(e.variants.len());
        for (i, v) in e.variants.iter().enumerate() {
            if !matches!(v.fields, Fields::Unit) { return Err(ue("payload variant")); }
            let tag = match &v.discriminant { Some((_, ex)) => self.eval_int(ex, SpecType::U32)? as u32, None => i as u32 };
            let rhs = self.arena.intern_term(TermKind::U32Lit(tag));
            vs.push((v.ident.to_string(), self.emit_def(format!("{en}::{}", v.ident), false, rhs)?));
        }
        self.enums.insert(en, vs); Ok(())
    }

    fn lower_struct(&mut self, s: &ItemStruct) -> Result<(), E> {
        let sn = s.ident.to_string();
        let Fields::Named(named) = &s.fields else { return Err(ue("named fields required")); };
        if !s.generics.params.is_empty() || self.enums.contains_key(&sn) || self.structs.contains_key(&sn) || named.named.is_empty() { return Err(te(format!("invalid struct {sn}"))); }
        let mut parsed = Vec::with_capacity(named.named.len());
        for f in &named.named { let ty = self.resolve_ty(&f.ty)?; parsed.push((f.ident.as_ref().expect("named").to_string(), ty.clone(), self.hol_ty(&ty))); }
        let hol_ty = parsed.iter().rev().fold(self.arena.ty_bool(), |acc, &(_, _, h)| self.arena.ty_fun(h, acc));
        let (av, xv): (Vec<_>, Vec<_>) = (parsed.iter().map(|&(_, _, h)| (self.fresh(), h)).collect(), parsed.iter().map(|&(_, _, h)| (self.fresh(), h)).collect());
        let eqs: Vec<_> = av.iter().zip(&xv).map(|(&(a, h), &(x, _))| { let (ta, tx) = (self.arena.mk_fvar(a, h), self.arena.mk_fvar(x, h)); self.arena.mk_eq_typed(h, tx, ta) }).collect();
        let ctor = xv.iter().rev().chain(av.iter().rev()).fold(self.conjoin(&eqs), |t, &(v, h)| self.abs(t, v, h));
        let ctor_id = self.emit_def(format!("{sn}::new"), false, ctor)?;
        for (k, (fname, _, hk)) in parsed.iter().enumerate() {
            let (fp, fv, mut ex) = (self.fresh(), self.fresh(), Vec::new());
            let (p_tm, v_tm) = (self.arena.mk_fvar(fp, hol_ty), self.arena.mk_fvar(fv, *hk));
            let args: Vec<_> = parsed.iter().enumerate().map(|(j, &(_, _, hj))| if j == k { v_tm } else { let fx = self.fresh(); ex.push((fx, hj)); self.arena.mk_fvar(fx, hj) }).collect();
            let t = self.apply_all(p_tm, &args); let t = self.mk_exists_all(&ex, t);
            let t = self.abs(t, fv, *hk); let t = self.abs(t, fp, hol_ty);
            self.emit_def(format!("{sn}::{fname}"), false, t)?;
        }
        self.structs.insert(sn, StructInfo { fields: parsed.into_iter().map(|(n, ty, _)| (n, ty)).collect(), ctor_id, hol_ty }); Ok(())
    }

    fn lower_fn(&mut self, f: &ItemFn, is_intent: bool) -> Result<(), E> {
        if !f.sig.generics.params.is_empty() || f.sig.variadic.is_some() { return Err(ue("generics/variadic")); }
        let name = f.sig.ident.to_string();
        let ReturnType::Type(_, rty) = &f.sig.output else { return Err(te(format!("{name} needs return type"))); };
        let ret_ty = self.resolve_ty(rty)?;
        if is_intent && ret_ty != SpecType::Bool { return Err(te("#[intent] must return bool")); }
        let (mut params, mut ptys, mut locals) = (Vec::new(), Vec::new(), BTreeMap::new());
        for arg in &f.sig.inputs {
            let FnArg::Typed(pt) = arg else { return Err(match arg { FnArg::Receiver(r) if r.mutability.is_some() => E::ForbiddenMutability("mut self".into()), _ => ue("self") }); };
            let (Some(pn), pty) = (pat_ident(&pt.pat)?, self.resolve_ty(&pt.ty)?) else { return Err(ue("wildcard param")); };
            let (hty, fid) = (self.hol_ty(&pty), self.fresh());
            if locals.insert(pn.clone(), TypedTerm::plain(self.arena.mk_fvar(fid, hty), pty.clone())).is_some() { return Err(te(format!("dup param {pn}"))); }
            params.push((fid, hty)); ptys.push(pty);
        }
        self.unpacks.clear(); self.allow_unpack = ret_ty == SpecType::Bool;
        let mut body = self.lower_block(&f.block, &mut locals, Some(&ret_ty), is_intent)?;
        if body.ty != ret_ty { return Err(te(format!("{name} return mismatch"))); }
        for (st, fvars) in std::mem::take(&mut self.unpacks).into_iter().rev() {
            let args: Vec<_> = fvars.iter().map(|&(fid, hty)| self.arena.mk_fvar(fid, hty)).collect();
            let pred = self.apply_all(st, &args); let conj = self.arena.mk_and(pred, body.term);
            body.term = self.mk_exists_all(&fvars, conj);
        }
        let rhs = params.iter().rev().fold(body.term, |t, &(fid, hty)| self.abs(t, fid, hty));
        let const_id = self.emit_def(name.clone(), is_intent, rhs)?;
        self.fns.insert(name, FnInfo { const_id, params: ptys, ret: ret_ty }); Ok(())
    }

    fn lower_block(&mut self, block: &Block, locals: &mut BTreeMap<String, TypedTerm>, exp: Option<&SpecType>, is_intent: bool) -> Result<TypedTerm, E> {
        let (mut reqs, mut enss, len) = (Vec::new(), Vec::new(), block.stmts.len());
        for (i, stmt) in block.stmts.iter().enumerate() {
            match stmt {
                Stmt::Local(l) => {
                    let Some(init) = &l.init else { return Err(ue("uninitialized let")); };
                    let (n, ann) = match &l.pat { Pat::Type(pt) => (pat_ident(&pt.pat)?, Some(self.resolve_ty(&pt.ty)?)), p => (pat_ident(p)?, None) };
                    let v = self.lower_expr(&init.expr, locals, ann.as_ref())?;
                    if ann.is_some_and(|a| a != v.ty) { return Err(te("let type mismatch")); }
                    if let Some(n) = n { locals.insert(n, v); }
                }
                Stmt::Macro(syn::StmtMacro { mac: m, .. }) | Stmt::Expr(Expr::Macro(syn::ExprMacro { mac: m, .. }), _) if is_intent => {
                    check_path(&m.path)?; let name = ident(&m.path)?;
                    if !matches!(name.as_str(), "requires" | "ensures") { return Err(E::ForbiddenImpure(format!("{name}!"))); }
                    let ex: Expr = syn::parse2(m.tokens.clone()).map_err(|e| E::Parse(e.to_string()))?;
                    let v = self.lower_expr(&ex, locals, Some(&SpecType::Bool))?; req_bool(&v.ty, &name)?;
                    if name == "requires" { reqs.push(v.term); } else { enss.push(v.term); }
                }
                Stmt::Macro(m) => return Err(macro_err(&m.mac)), Stmt::Item(it) => return Err(reject_item(it)),
                Stmt::Expr(e, None) if i + 1 == len => {
                    let v = self.lower_expr(e, locals, if is_intent { Some(&SpecType::Bool) } else { exp })?;
                    if !is_intent { return Ok(v); }
                    req_bool(&v.ty, "intent")?; enss.push(v.term);
                }
                Stmt::Expr(e, _) => { self.lower_expr(e, locals, None)?; return Err(ue("effect stmt")); }
            }
        }
        if !is_intent || enss.is_empty() { return Err(te("missing block value / ensures!")); }
        let ens = self.conjoin(&enss);
        Ok(TypedTerm::plain(if reqs.is_empty() { ens } else { let r = self.conjoin(&reqs); self.arena.mk_imp(r, ens) }, SpecType::Bool))
    }

    fn lower_expr(&mut self, expr: &Expr, locals: &BTreeMap<String, TypedTerm>, exp: Option<&SpecType>) -> Result<TypedTerm, E> {
        match expr {
            Expr::Paren(p) => self.lower_expr(&p.expr, locals, exp), Expr::Group(g) => self.lower_expr(&g.expr, locals, exp),
            Expr::Block(b) => self.lower_block(&b.block, &mut locals.clone(), exp, false),
            Expr::Lit(el) => match &el.lit {
                Lit::Float(f) => Err(E::ForbiddenFloat(f.to_string())),
                Lit::Bool(b) => Ok(TypedTerm::plain(if b.value { self.arena.mk_true() } else { self.arena.mk_false() }, SpecType::Bool)),
                Lit::ByteStr(bs) => Ok(TypedTerm::plain(self.arena.intern_bytes(&bs.value()), SpecType::Bytes)),
                Lit::Int(li) => match li.suffix() {
                    "f32" | "f64" => Err(E::ForbiddenFloat(li.to_string())),
                    s if s == "u64" || (s.is_empty() && exp == Some(&SpecType::U64)) => Ok(TypedTerm::plain(self.arena.intern_term(TermKind::U64Lit(li.base10_parse().map_err(te)?)), SpecType::U64)),
                    "" | "u32" => Ok(TypedTerm::plain(self.arena.intern_term(TermKind::U32Lit(li.base10_parse().map_err(te)?)), SpecType::U32)),
                    s => Err(te(format!("bad suffix {s}"))),
                },
                _ => Err(ue("literal")),
            },
            Expr::Path(ep) => {
                check_path(&ep.path)?;
                let segs: Vec<_> = ep.path.segments.iter().map(|s| s.ident.to_string()).collect();
                match segs.as_slice() {
                    [n] => locals.get(n).cloned().or_else(|| self.consts.get(n).map(|&c| match c {
                        ConstVal::U32(v) => TypedTerm::plain(self.arena.intern_term(TermKind::U32Lit(v)), SpecType::U32),
                        ConstVal::U64(v) => TypedTerm::plain(self.arena.intern_term(TermKind::U64Lit(v)), SpecType::U64),
                    })).ok_or_else(|| te(format!("unknown {n}"))),
                    [en, vn] => {
                        let &(_, cid) = self.enums.get(en).ok_or_else(|| te(format!("unknown enum {en}")))?.iter().find(|(n, _)| n == vn).ok_or_else(|| te(format!("unknown {en}::{vn}")))?;
                        Ok(TypedTerm::plain(self.arena.mk_const0(cid), SpecType::Enum(en.clone())))
                    }
                    _ => Err(te("unsupported path")),
                }
            }
            Expr::Unsafe(_) => Err(E::ForbiddenUnsafe("unsafe".into())),
            Expr::Async(_) | Expr::Await(_) | Expr::Loop(_) | Expr::While(_) | Expr::ForLoop(_) => Err(E::ForbiddenImpure("impure flow".into())),
            Expr::Assign(_) => Err(E::ForbiddenMutability("assignment".into())),
            Expr::Reference(r) if r.mutability.is_some() => Err(E::ForbiddenMutability("&mut".into())),
            Expr::RawAddr(r) if matches!(r.mutability, PointerMutability::Mut(_)) => Err(E::ForbiddenMutability("&raw mut".into())),
            Expr::Macro(m) => Err(macro_err(&m.mac)),
            Expr::Cast(c) => { self.resolve_ty(&c.ty)?; self.lower_expr(&c.expr, locals, None)?; Err(ue("cast")) }
            Expr::Unary(u) => { let v = self.lower_expr(&u.expr, locals, matches!(u.op, UnOp::Not(_)).then_some(&SpecType::Bool))?; if matches!(u.op, UnOp::Not(_)) { req_bool(&v.ty, "!")?; Ok(TypedTerm::plain(self.arena.mk_not(v.term), SpecType::Bool)) } else { Err(ue("unary op")) } }
            Expr::Binary(b) => self.lower_binary(b, locals),
            Expr::If(i) => {
                let Some((_, el)) = &i.else_branch else { return Err(te("if needs else")); };
                let (c, t, e) = (self.lower_expr(&i.cond, locals, Some(&SpecType::Bool))?, self.lower_block(&i.then_branch, &mut locals.clone(), Some(&SpecType::Bool), false)?, self.lower_expr(el, locals, Some(&SpecType::Bool))?);
                req_bool(&c.ty, "if")?; req_bool(&t.ty, "then")?; req_bool(&e.ty, "else")?;
                let (nc, b1) = (self.arena.mk_not(c.term), self.arena.mk_imp(c.term, t.term)); let b2 = self.arena.mk_imp(nc, e.term);
                Ok(TypedTerm::plain(self.arena.mk_and(b1, b2), SpecType::Bool))
            }
            Expr::Call(c) => self.lower_call(c, locals), Expr::Struct(s) => self.lower_struct_lit(s, locals), Expr::Field(f) => self.lower_field(f, locals),
            _ => Err(ue("expression")),
        }
    }

    fn lower_binary(&mut self, b: &syn::ExprBinary, locals: &BTreeMap<String, TypedTerm>) -> Result<TypedTerm, E> {
        if matches!(b.op, BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_) | BinOp::DivAssign(_) | BinOp::RemAssign(_) | BinOp::BitXorAssign(_) | BinOp::BitAndAssign(_) | BinOp::BitOrAssign(_) | BinOp::ShlAssign(_) | BinOp::ShrAssign(_)) { return Err(E::ForbiddenMutability("compound assign".into())); }
        match b.op {
            BinOp::And(_) | BinOp::Or(_) => {
                let (l, r) = (self.lower_expr(&b.left, locals, Some(&SpecType::Bool))?, self.lower_expr(&b.right, locals, Some(&SpecType::Bool))?);
                req_bool(&l.ty, "bool op")?; req_bool(&r.ty, "bool op")?;
                Ok(TypedTerm::plain(if matches!(b.op, BinOp::And(_)) { self.arena.mk_and(l.term, r.term) } else { self.mk_or(l.term, r.term) }, SpecType::Bool))
            }
            BinOp::Eq(_) | BinOp::Ne(_) => {
                let (l, r) = if is_unsuffixed_int(&b.left) && !is_unsuffixed_int(&b.right) { let r = self.lower_expr(&b.right, locals, None)?; (self.lower_expr(&b.left, locals, Some(&r.ty))?, r) } else { let l = self.lower_expr(&b.left, locals, None)?; let r = self.lower_expr(&b.right, locals, Some(&l.ty))?; (l, r) };
                if l.ty != r.ty { return Err(te("eq type mismatch")); }
                let eq = self.arena.mk_eq_typed(self.hol_ty(&l.ty), l.term, r.term);
                Ok(TypedTerm::plain(if matches!(b.op, BinOp::Eq(_)) { eq } else { self.arena.mk_not(eq) }, SpecType::Bool))
            }
            _ => { self.lower_expr(&b.left, locals, None)?; self.lower_expr(&b.right, locals, None)?; Err(ue("binary op")) }
        }
    }

    fn lower_struct_lit(&mut self, s: &syn::ExprStruct, locals: &BTreeMap<String, TypedTerm>) -> Result<TypedTerm, E> {
        if s.rest.is_some() { return Err(ue("struct update")); }
        check_path(&s.path)?; let sn = ident(&s.path)?;
        let (cid, fspecs) = self.structs.get(&sn).map(|i| (i.ctor_id, i.fields.clone())).ok_or_else(|| te(format!("unknown struct {sn}")))?;
        let mut prov = BTreeMap::new();
        for fv in &s.fields { let Member::Named(id) = &fv.member else { return Err(ue("tuple field")); }; if prov.insert(id.to_string(), &fv.expr).is_some() { return Err(te(format!("dup field {id}"))); } }
        if prov.len() != fspecs.len() { return Err(te(format!("field count on {sn}"))); }
        let (mut vals, mut fvals) = (Vec::with_capacity(fspecs.len()), BTreeMap::new());
        for (fname, fty) in fspecs {
            let v = self.lower_expr(prov.remove(&fname).ok_or_else(|| te(format!("missing {fname}")))?, locals, Some(&fty))?;
            if v.ty != fty { return Err(te(format!("field {sn}.{fname} mismatch"))); }
            vals.push(v.term); fvals.insert(fname, (v.term, fty));
        }
        let head = self.arena.mk_const0(cid);
        Ok(TypedTerm { term: self.apply_all(head, &vals), ty: SpecType::Struct(sn), fields: Some(fvals) })
    }

    fn lower_field(&mut self, f: &syn::ExprField, locals: &BTreeMap<String, TypedTerm>) -> Result<TypedTerm, E> {
        let Member::Named(id) = &f.member else { return Err(ue("tuple field")); };
        let (fname, base) = (id.to_string(), self.lower_expr(&f.base, locals, None)?);
        let SpecType::Struct(sn) = &base.ty else { return Err(te("field on non-struct")); };
        if let Some(m) = &base.fields { let (t, ty) = m.get(&fname).ok_or_else(|| te(format!("unknown {sn}.{fname}")))?; return Ok(TypedTerm::plain(*t, ty.clone())); }
        let flist = self.structs[sn].fields.clone();
        let idx = flist.iter().position(|(n, _)| n == &fname).ok_or_else(|| te(format!("unknown {sn}.{fname}")))?;
        if !self.allow_unpack { return Err(te(format!("projection {sn}.{fname} requires bool return"))); }
        let pos = self.unpacks.iter().position(|(t, _)| *t == base.term).unwrap_or_else(|| { let vs = flist.iter().map(|(_, ty)| (self.fresh(), self.hol_ty(ty))).collect(); self.unpacks.push((base.term, vs)); self.unpacks.len() - 1 });
        let (fid, hty) = self.unpacks[pos].1[idx];
        Ok(TypedTerm::plain(self.arena.mk_fvar(fid, hty), flist[idx].1.clone()))
    }

    fn lower_call(&mut self, c: &syn::ExprCall, locals: &BTreeMap<String, TypedTerm>) -> Result<TypedTerm, E> {
        let Expr::Path(ep) = &*c.func else { return Err(ue("indirect call")); };
        check_path(&ep.path)?;
        let (name, args): (String, Vec<&Expr>) = (ident(&ep.path)?, c.args.iter().collect());
        let (cid, params, ret) = match name.as_str() {
            "forall" | "exists" => return self.lower_quant(name == "forall", &args, locals),
            "implies" => { let [a, b] = args.as_slice() else { return Err(te("implies takes 2 args")); }; let (la, lb) = (self.lower_expr(a, locals, Some(&SpecType::Bool))?, self.lower_expr(b, locals, Some(&SpecType::Bool))?); req_bool(&la.ty, "implies")?; req_bool(&lb.ty, "implies")?; return Ok(TypedTerm::plain(self.arena.mk_imp(la.term, lb.term), SpecType::Bool)); }
            "ok_i32" => { let [a] = args.as_slice() else { return Err(te("ok_i32 takes 1 arg")); }; let v = self.eval_int(a, SpecType::U32)? as u32; return Ok(TypedTerm::plain(holw_sdk::intern_outcome_lit(&mut self.arena, VmOutcome::Ok(Some(Val::I32(v)))), SpecType::Outcome)); }
            "trap_out_of_fuel" => return if args.is_empty() { Ok(TypedTerm::plain(holw_sdk::intern_outcome_lit(&mut self.arena, VmOutcome::Trap(Trap::OutOfFuel)), SpecType::Outcome)) } else { Err(te("trap_out_of_fuel takes 0 args")) },
            "eval_wasm" => (CONST_EVAL_WASM, vec![SpecType::Hash, SpecType::Bytes, SpecType::U64], SpecType::Outcome),
            "wasm_step" => (CONST_WASM_STEP, vec![SpecType::U32, SpecType::U32, SpecType::U32], SpecType::U32),
            "wasm_is_ok" => (CONST_WASM_IS_OK, vec![SpecType::Outcome], SpecType::Bool),
            "wasm_decode_ok" => (CONST_WASM_DECODE_OK, vec![SpecType::Hash], SpecType::Bool),
            _ => self.fns.get(&name).map(|i| (i.const_id, i.params.clone(), i.ret.clone())).ok_or_else(|| te(format!("unknown fn {name}")))?,
        };
        if args.len() != params.len() { return Err(te(format!("expected {} args, got {}", params.len(), args.len()))); }
        let mut vals = Vec::with_capacity(args.len());
        for (&arg, pty) in args.iter().zip(&params) { let v = self.lower_expr(arg, locals, Some(pty))?; if &v.ty != pty { return Err(te("arg mismatch")); } vals.push(v.term); }
        let head = self.arena.mk_const0(cid);
        Ok(TypedTerm::plain(self.apply_all(head, &vals), ret))
    }

    fn lower_quant(&mut self, is_all: bool, args: &[&Expr], locals: &BTreeMap<String, TypedTerm>) -> Result<TypedTerm, E> {
        let [Expr::Closure(cl)] = args else { return Err(te("quantifier needs closure")); };
        if cl.asyncness.is_some() { return Err(E::ForbiddenImpure("async closure".into())); }
        if cl.inputs.is_empty() || cl.capture.is_some() { return Err(ue("quantifier closure")); }
        let (mut child, mut binders) = (locals.clone(), Vec::new());
        for inp in &cl.inputs {
            let Pat::Type(pt) = inp else { return Err(te("quantifier param needs type")); };
            let (Some(name), ty) = (pat_ident(&pt.pat)?, self.resolve_ty(&pt.ty)?) else { return Err(ue("wildcard")); };
            match &ty {
                SpecType::Enum(en) => {
                    let (fid, u32_ty, vs) = (self.fresh(), self.arena.ty_u32(), self.enums[en].clone());
                    let (v, c0) = (self.arena.mk_fvar(fid, u32_ty), self.arena.mk_const0(vs[0].1));
                    let g = vs[1..].iter().fold(self.arena.mk_eq_typed(u32_ty, v, c0), |acc, &(_, cid)| { let c = self.arena.mk_const0(cid); let eq = self.arena.mk_eq_typed(u32_ty, v, c); self.mk_or(acc, eq) });
                    child.insert(name, TypedTerm::plain(v, ty)); binders.push((vec![(fid, u32_ty)], Some(g)));
                }
                SpecType::Struct(sn) => {
                    let (cid, fspecs) = (self.structs[sn].ctor_id, self.structs[sn].fields.clone());
                    let (mut vals, mut fvars, mut fmap) = (Vec::new(), Vec::new(), BTreeMap::new());
                    for (fname, fty) in fspecs { let (hty, fid) = (self.hol_ty(&fty), self.fresh()); let fv = self.arena.mk_fvar(fid, hty); vals.push(fv); fvars.push((fid, hty)); fmap.insert(fname, (fv, fty)); }
                    let head = self.arena.mk_const0(cid);
                    child.insert(name, TypedTerm { term: self.apply_all(head, &vals), ty, fields: Some(fmap) }); binders.push((fvars, None));
                }
                _ => { let (hty, fid) = (self.hol_ty(&ty), self.fresh()); child.insert(name, TypedTerm::plain(self.arena.mk_fvar(fid, hty), ty)); binders.push((vec![(fid, hty)], None)); }
            }
        }
        let body = self.lower_expr(&cl.body, &child, Some(&SpecType::Bool))?; req_bool(&body.ty, "quantifier")?;
        let mut term = body.term;
        for (vars, guard) in binders.into_iter().rev() {
            if let Some(g) = guard { term = if is_all { self.arena.mk_imp(g, term) } else { self.arena.mk_and(g, term) }; }
            term = if is_all { vars.iter().rev().fold(term, |t, &(v, h)| self.arena.mk_forall(v, h, t)) } else { self.mk_exists_all(&vars, term) };
        }
        Ok(TypedTerm::plain(term, SpecType::Bool))
    }
}
