use std::{collections::BTreeMap, fmt::Write as _};

use holw_core::hol::{
    HolArena, TermId, TermKind, TypeId, TypeKind, CONST_EQ, CONST_EVAL_WASM, CONST_WASM_DECODE_OK,
    CONST_WASM_IS_OK, CONST_WASM_STEP, TY_BOOL, TY_BYTES, TY_FUN, TY_HASH, TY_OUTCOME, TY_U32, TY_U64,
};
use holw_core::sha256::to_hex;
use holw_sdk::detwasm::{Val, VmOutcome};
use holw_sdk::outcome_lit_from_kind;

pub(crate) fn format_type(a: &HolArena, ty: TypeId) -> String { let mut s = String::new(); fmt_ty(a, ty, &mut s); s }

fn fmt_ty(a: &HolArena, ty: TypeId, out: &mut String) {
    match a.types.get(ty) {
        Ok(TypeKind::Var(v)) => { let _ = write!(out, "'a{v}"); }
        Ok(TypeKind::App(TY_FUN, xs)) if xs.len() == 2 => {
            let w = matches!(a.types.get(xs[0]), Ok(TypeKind::App(TY_FUN, _)));
            if w { out.push('('); } fmt_ty(a, xs[0], out); if w { out.push(')'); }
            out.push_str(" -> "); fmt_ty(a, xs[1], out);
        }
        Ok(TypeKind::App(c, _)) => out.push_str(match *c {
            TY_BOOL => "bool", TY_U32 => "u32", TY_U64 => "u64", TY_HASH => "Hash", TY_BYTES => "Bytes", TY_OUTCOME => "Outcome",
            _ => { let _ = write!(out, "ty#{c}"); return; }
        }),
        Err(_) => out.push('?'),
    }
}

pub(crate) fn format_term(a: &mut HolArena, names: &BTreeMap<u32, String>, term: TermId) -> String {
    let (tr, fl) = (a.mk_true(), a.mk_false());
    let mut f = Fmt { a, names, tr, fl, out: String::new() };
    f.tm(term, 0); f.out
}

struct Fmt<'a> { a: &'a HolArena, names: &'a BTreeMap<u32, String>, tr: TermId, fl: TermId, out: String }

impl Fmt<'_> {
    fn eq_shift(&self, l: TermId, r: TermId, min: u32) -> bool {
        match (self.a.terms.get(l), self.a.terms.get(r)) {
            (Ok(TermKind::BVar(i, ta)), Ok(TermKind::BVar(j, tb))) => ta == tb && *i == if *j >= min { j + 1 } else { *j },
            (Ok(TermKind::App(fa, aa)), Ok(TermKind::App(fb, ab))) => self.eq_shift(*fa, *fb, min) && self.eq_shift(*aa, *ab, min),
            (Ok(TermKind::Abs(ta, ba)), Ok(TermKind::Abs(tb, bb))) => ta == tb && self.eq_shift(*ba, *bb, min + 1),
            _ => l == r,
        }
    }

    fn dest_and(&self, t: TermId) -> Option<(TermId, TermId)> {
        let (_, l, r) = self.a.dest_eq(t).ok()?;
        let (TermKind::Abs(t1, b1), TermKind::Abs(t2, b2)) = (self.a.terms.get(l).ok()?, self.a.terms.get(r).ok()?) else { return None };
        let (TermKind::App(fp, q), TermKind::App(ft, r2)) = (self.a.terms.get(*b1).ok()?, self.a.terms.get(*b2).ok()?) else { return None };
        let (TermKind::App(f1, p), TermKind::App(f2, r1)) = (self.a.terms.get(*fp).ok()?, self.a.terms.get(*ft).ok()?) else { return None };
        (t1 == t2 && *r1 == self.tr && *r2 == self.tr && f1 == f2 && matches!(self.a.terms.get(*f1), Ok(TermKind::BVar(0, ty)) if ty == t1)).then_some((*p, *q))
    }

    fn bin(&mut self, op: &str, l: TermId, r: TermId, d: u32) { let _ = write!(self.out, "({op} "); self.tm(l, d); self.out.push(' '); self.tm(r, d); self.out.push(')'); }
    fn binder(&mut self, kw: &str, ty: TypeId, body: TermId, d: u32) { let _ = write!(self.out, "({kw} x{d}:"); fmt_ty(self.a, ty, &mut self.out); self.out.push_str(". "); self.tm(body, d + 1); self.out.push(')'); }

    fn tm(&mut self, t: TermId, d: u32) {
        if t == self.tr { self.out.push_str("true"); return; }
        if t == self.fl { self.out.push_str("false"); return; }
        if let Ok((ty, l, r)) = self.a.dest_eq(t) {
            if let Some((p, q)) = (ty == self.a.ty_bool()).then(|| self.dest_and(l)).flatten().filter(|(p, _)| self.eq_shift(*p, r, 0)) {
                if q == self.fl { self.out.push_str("(not "); self.tm(p, d + 1); self.out.push(')'); } else { self.bin("==>", p, q, d + 1); }
                return;
            }
            if let Some((p, q)) = self.dest_and(t) { self.bin("and", p, q, d + 1); return; }
            if let (Ok(TermKind::Abs(t1, b1)), Ok(TermKind::Abs(t2, b2))) = (self.a.terms.get(l), self.a.terms.get(r)) {
                if t1 == t2 && *b2 == self.tr { self.binder("forall", *t1, *b1, d); return; }
            }
            self.bin("=", l, r, d); return;
        }
        match self.a.terms.get(t) {
            Ok(TermKind::BVar(i, _)) => { let _ = write!(self.out, "x{}", d.saturating_sub(1 + *i)); }
            Ok(TermKind::FVar(id, _)) => { let _ = write!(self.out, "f{id}"); }
            Ok(TermKind::Const(id, _)) => self.out.push_str(match *id {
                CONST_EQ => "=", CONST_EVAL_WASM => "eval_wasm", CONST_WASM_STEP => "wasm_step",
                CONST_WASM_IS_OK => "wasm_is_ok", CONST_WASM_DECODE_OK => "wasm_decode_ok",
                c => match self.names.get(&c) { Some(n) => n, None => { let _ = write!(self.out, "const#0x{c:08x}"); return; } },
            }),
            Ok(TermKind::Abs(ty, b)) => self.binder("lam", *ty, *b, d),
            Ok(TermKind::App(_, _)) => {
                let (mut cur, mut args) = (t, Vec::new());
                while let Ok(TermKind::App(f, arg)) = self.a.terms.get(cur) { args.push(*arg); cur = *f; }
                self.out.push('('); self.tm(cur, d);
                for arg in args.into_iter().rev() { self.out.push(' '); self.tm(arg, d); }
                self.out.push(')');
            }
            Ok(TermKind::U32Lit(v)) => { let _ = write!(self.out, "{v}u32"); }
            Ok(TermKind::U64Lit(v)) => { let _ = write!(self.out, "{v}u64"); }
            Ok(TermKind::HashLit(h)) => { let _ = write!(self.out, "hash#{}", to_hex(h)); }
            Ok(TermKind::BytesLit(b)) => {
                self.out.push_str("b\"");
                for &c in b { if c.is_ascii_graphic() || c == b' ' { if matches!(c, b'"' | b'\\') { self.out.push('\\'); } self.out.push(c as char); } else { let _ = write!(self.out, "\\x{c:02x}"); } }
                self.out.push('"');
            }
            Ok(k @ TermKind::OutcomeLit(_)) => match outcome_lit_from_kind(k) {
                Some(VmOutcome::Ok(None)) => self.out.push_str("Ok(())"),
                Some(VmOutcome::Ok(Some(Val::I32(v)))) => { let _ = write!(self.out, "Ok(I32({v}))"); }
                Some(VmOutcome::Ok(Some(Val::I64(v)))) => { let _ = write!(self.out, "Ok(I64({v}))"); }
                Some(VmOutcome::Ok(Some(Val::V128(v)))) => { let _ = write!(self.out, "Ok(V128({v:02x?}))"); }
                Some(VmOutcome::Trap(tr)) => { let _ = write!(self.out, "Trap({tr:?})"); }
                None => self.out.push('?'),
            },
            Err(_) => self.out.push('?'),
        }
    }
}
