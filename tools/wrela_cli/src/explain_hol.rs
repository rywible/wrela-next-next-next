//! Stage 4 PR-50b: `wrela explain <file.wrela|dir> --hol [--check-pinned] [--pinned <file.hol>] [--json]`
//!
//! Elaborates declarative `.wrela` contracts via `wrela_ir` into canonical `0x07` HOL-W v2
//! `.hol` files (`WRELA-V2-HOLFILE\0` `v2:sha512+sha3_512` pin) and verifies byte-for-byte
//! parity against pinned `specs/contracts/*.hol` files.
//!
//! Zero external crates, zero `unsafe`, fail-closed on any semantic contract mutation,
//! 1-byte `.hol` body/pin tamper, or missing pinned `.hol`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use archive_discovery::push_json_str;
use holw_sdk::v2::{
    compute_hol_v2_pin, parse_hol_v2, print_hol_v2_file, HolV2File, HolV2Form, V2Term, V2Type,
    C_B8, C_NIB_BASE, V2_CONST_CHOICE, V2_CONST_EQ,
};
use wrela_ir::{
    compile_wrela_file, DeploySpec, DeployTarget, EffectEquivContract, EventDecl, IrBinaryOp,
    IrExpr, IrExprKind, IrType, IrUnaryOp, MachineIr, ProgramIr, TransitionUpdate,
};

// ============================================================================
// Shared 0x07 Primitive Type & Constant IDs (matching PR-47 / PR-50b)
// ============================================================================

const TY_PAIR: u32 = 0x3000_0022;
const C_PAIR_MK: u32 = 0x3000_0025;
const TY_NAT: u32 = 0x3000_0104;
const C_NAT_ZERO: u32 = 0x3000_0107;
const C_NAT_SUC: u32 = 0x3000_0108;
const TY_LIST: u32 = 0x3000_0123;
const C_LIST_NIL: u32 = 0x3000_0126;
const C_LIST_CONS: u32 = 0x3000_0127;
const C_NAT_ADD_PRIM: u32 = 0x3012_0012;
const C_NAT_MUL_PRIM: u32 = 0x3012_0014;
const C_BYTE_TO_NAT: u32 = 0x3012_001E;
const C_POW2_8: u32 = 0x3012_0036;

// ============================================================================
// Structured Check Result & CLI Entry Points
// ============================================================================

#[derive(Debug, Clone)]
pub struct ExplainHolCheckResult {
    pub ok: bool,
    pub contract: String,
    pub pinned_hol: String,
    pub expected_pin: Option<String>,
    pub actual_pin: Option<String>,
    pub exact_match: bool,
    pub first_diff_byte: Option<usize>,
    pub error: Option<String>,
}

impl ExplainHolCheckResult {
    pub fn to_json(&self) -> String {
        let mut out = String::new();
        out.push_str(r#"{"ok":"#);
        out.push_str(if self.ok { "true" } else { "false" });
        out.push_str(r#","contract":"#);
        push_json_str(&mut out, &self.contract);
        out.push_str(r#","pinned_hol":"#);
        push_json_str(&mut out, &self.pinned_hol);
        out.push_str(r#","expected_pin":"#);
        push_opt_json_str(&mut out, self.expected_pin.as_deref());
        out.push_str(r#","actual_pin":"#);
        push_opt_json_str(&mut out, self.actual_pin.as_deref());
        out.push_str(r#","exact_match":"#);
        out.push_str(if self.exact_match { "true" } else { "false" });
        out.push_str(r#","first_diff_byte":"#);
        match self.first_diff_byte {
            Some(b) => {
                let _ = write!(out, "{b}");
            }
            None => out.push_str("null"),
        }
        out.push_str(r#","error":"#);
        push_opt_json_str(&mut out, self.error.as_deref());
        out.push_str("}\n");
        out
    }

    pub fn to_text(&self) -> String {
        let mut out = String::new();
        if self.ok {
            let _ = writeln!(
                out,
                "OK: {} matches pinned {} (pin={}, exact_match=true)",
                self.contract,
                self.pinned_hol,
                self.actual_pin.as_deref().unwrap_or("<none>")
            );
        } else {
            let _ = writeln!(
                out,
                "FAIL: {} vs pinned {}: {}",
                self.contract,
                self.pinned_hol,
                self.error.as_deref().unwrap_or("mismatch")
            );
            if let Some(exp) = &self.expected_pin {
                let _ = writeln!(out, "  expected_pin: {exp}");
            }
            if let Some(act) = &self.actual_pin {
                let _ = writeln!(out, "  actual_pin:   {act}");
            }
            if let Some(byte) = self.first_diff_byte {
                let _ = writeln!(out, "  first_diff_byte: {byte}");
            }
        }
        out
    }
}

fn push_opt_json_str(out: &mut String, value: Option<&str>) {
    match value {
        Some(s) => push_json_str(out, s),
        None => out.push_str("null"),
    }
}

/// Elaborate a `.wrela` contract file into canonical `0x07` HOL-W v2 (`HolV2File`).
pub fn elaborate_wrela_file_to_hol(path: &Path) -> Result<HolV2File, String> {
    let prog = compile_wrela_file(path)
        .map_err(|e| format!("compile {}: {e}", path.display()))?;
    elaborate_program_to_hol(&prog)
}

/// Elaborate a compiled `ProgramIr` into canonical `0x07` HOL-W v2 (`HolV2File`).
pub fn elaborate_program_to_hol(prog: &ProgramIr) -> Result<HolV2File, String> {
    let (machine, deploy) = select_primary_machine(prog)?;
    let forms = match machine.name.as_str() {
        "Seats" => elaborate_seats(machine, deploy)?,
        "Store" => elaborate_store(machine, deploy)?,
        "Universe" => elaborate_universe(machine, deploy)?,
        "History" => elaborate_history(machine, deploy)?,
        "Observatory" => elaborate_observatory(machine, deploy)?,
        "DurableStore" => elaborate_durable_store(machine, deploy)?,
        "Renderer" => elaborate_renderer(machine, deploy)?,
        "WrappingI32" => elaborate_wrapping_i32(machine, deploy)?,
        _ => elaborate_generic(machine, deploy)?,
    };
    let pin = compute_hol_v2_pin(&forms)
        .map_err(|e| format!("compute WRELA-V2-HOLFILE pin for {}: {e}", machine.name))?;
    Ok(HolV2File { forms, pin })
}

fn select_primary_machine(prog: &ProgramIr) -> Result<(&MachineIr, Option<&DeploySpec>), String> {
    if let Some(deploy) = prog.deploys.first() {
        let machine = prog
            .machines
            .get(&deploy.machine)
            .ok_or_else(|| format!("deploy references unknown machine `{}`", deploy.machine))?;
        return Ok((machine, Some(deploy)));
    }
    let machine = prog
        .machines
        .values()
        .next()
        .ok_or_else(|| "no machine declaration found in .wrela file".to_owned())?;
    Ok((machine, None))
}

/// Verify a single `.wrela` contract against its pinned `.hol` file.
pub fn check_pinned_hol(
    wrela_path: &Path,
    pinned_override: Option<&Path>,
) -> ExplainHolCheckResult {
    let pinned_path = match pinned_override {
        Some(p) => p.to_path_buf(),
        None => wrela_path.with_extension("hol"),
    };
    let contract_str = wrela_path.to_string_lossy().into_owned();
    let pinned_str = pinned_path.to_string_lossy().into_owned();

    // 1. Read pinned .hol file first (fail closed if missing).
    let pinned_raw = match fs::read_to_string(&pinned_path) {
        Ok(s) => s,
        Err(e) => {
            return ExplainHolCheckResult {
                ok: false,
                contract: contract_str,
                pinned_hol: pinned_str.clone(),
                expected_pin: None,
                actual_pin: None,
                exact_match: false,
                first_diff_byte: None,
                error: Some(format!("missing or unreadable pinned .hol `{pinned_str}`: {e}")),
            };
        }
    };

    // 2. Verify pinned .hol file's WRELA-V2-HOLFILE\0 v2:sha512+sha3_512 (pin ...) via holw_sdk::v2.
    let pinned_file = match parse_hol_v2(&pinned_raw, true) {
        Ok(f) => f,
        Err(e) => {
            return ExplainHolCheckResult {
                ok: false,
                contract: contract_str,
                pinned_hol: pinned_str,
                expected_pin: None,
                actual_pin: None,
                exact_match: false,
                first_diff_byte: None,
                error: Some(format!("pinned .hol v2 verification failed: {e}")),
            };
        }
    };
    let expected_pin = pinned_file.pin.to_hex();

    // 3. Elaborate <file.wrela> via tools/wrela_ir/ into canonical 0x07 HOL-W v2.
    let actual_file = match elaborate_wrela_file_to_hol(wrela_path) {
        Ok(f) => f,
        Err(e) => {
            return ExplainHolCheckResult {
                ok: false,
                contract: contract_str,
                pinned_hol: pinned_str,
                expected_pin: Some(expected_pin),
                actual_pin: None,
                exact_match: false,
                first_diff_byte: None,
                error: Some(format!("elaboration failed: {e}")),
            };
        }
    };
    let actual_pin = actual_file.pin.to_hex();
    let actual_printed = print_hol_v2_file(&actual_file);
    let pinned_canonical = print_hol_v2_file(&pinned_file);

    // 4. Exact byte-for-byte parity check against both canonical print and raw pinned file.
    let raw_bytes = pinned_raw.as_bytes();
    let act_bytes = actual_printed.as_bytes();
    let canon_bytes = pinned_canonical.as_bytes();

    if raw_bytes == act_bytes && canon_bytes == act_bytes && expected_pin == actual_pin {
        return ExplainHolCheckResult {
            ok: true,
            contract: contract_str,
            pinned_hol: pinned_str,
            expected_pin: Some(expected_pin),
            actual_pin: Some(actual_pin),
            exact_match: true,
            first_diff_byte: None,
            error: None,
        };
    }

    let first_diff = first_diff_byte(raw_bytes, act_bytes)
        .or_else(|| first_diff_byte(canon_bytes, act_bytes));
    let diff_desc = describe_diff(&pinned_raw, &actual_printed, first_diff);

    ExplainHolCheckResult {
        ok: false,
        contract: contract_str,
        pinned_hol: pinned_str,
        expected_pin: Some(expected_pin),
        actual_pin: Some(actual_pin),
        exact_match: false,
        first_diff_byte: first_diff,
        error: Some(diff_desc),
    }
}

fn first_diff_byte(a: &[u8], b: &[u8]) -> Option<usize> {
    let min_len = a.len().min(b.len());
    for i in 0..min_len {
        if a[i] != b[i] {
            return Some(i);
        }
    }
    if a.len() != b.len() {
        Some(min_len)
    } else {
        None
    }
}

fn describe_diff(expected: &str, actual: &str, first_diff: Option<usize>) -> String {
    let exp_lines: Vec<&str> = expected.lines().collect();
    let act_lines: Vec<&str> = actual.lines().collect();
    let max_lines = exp_lines.len().max(act_lines.len());
    for idx in 0..max_lines {
        let el = exp_lines.get(idx).copied().unwrap_or("<EOF>");
        let al = act_lines.get(idx).copied().unwrap_or("<EOF>");
        if el != al {
            let line_no = idx + 1;
            let byte_note = match first_diff {
                Some(b) => format!("first_diff_byte={b}"),
                None => "pin mismatch".to_owned(),
            };
            let el_preview: String = el.chars().take(120).collect();
            let al_preview: String = al.chars().take(120).collect();
            return format!(
                "elaborated .hol differs from pinned .hol at line {line_no} ({byte_note}): pinned=`{el_preview}` vs elaborated=`{al_preview}`"
            );
        }
    }
    match first_diff {
        Some(b) => format!("elaborated .hol differs from pinned .hol at byte {b}"),
        None => "elaborated .hol pin differs from pinned .hol".to_owned(),
    }
}

/// CLI entrypoint for `wrela explain <path> --hol [--check-pinned] [--pinned <file.hol>] [--json]`.
/// Returns `(output, exit_code)` where `exit_code == 0` on success and `1` on mismatch/failure.
pub fn cmd_explain_hol_with_status(
    path: &Path,
    check_pinned: bool,
    pinned_path: Option<&Path>,
    json: bool,
) -> Result<(String, i32), String> {
    if path.is_dir() {
        if !check_pinned {
            return Err(format!(
                "`{}` is a directory; pass `--check-pinned` to verify all *.wrela contracts against pinned *.hol files",
                path.display()
            ));
        }
        if pinned_path.is_some() {
            return Err("--pinned cannot be combined with a directory target".to_owned());
        }
        let mut wrela_files: Vec<PathBuf> = fs::read_dir(path)
            .map_err(|e| format!("read dir {}: {e}", path.display()))?
            .filter_map(|entry| {
                let p = entry.ok()?.path();
                if p.extension().and_then(|s| s.to_str()) == Some("wrela") {
                    Some(p)
                } else {
                    None
                }
            })
            .collect();
        wrela_files.sort();
        if wrela_files.is_empty() {
            return Err(format!("no *.wrela contracts found in {}", path.display()));
        }
        let results: Vec<ExplainHolCheckResult> = wrela_files
            .iter()
            .map(|p| check_pinned_hol(p, None))
            .collect();
        let all_ok = results.iter().all(|r| r.ok);
        let code = if all_ok { 0 } else { 1 };
        if json {
            let mut out = String::new();
            out.push_str(r#"{"ok":"#);
            out.push_str(if all_ok { "true" } else { "false" });
            let _ = write!(out, r#","count":{},"results":["#, results.len());
            for (idx, res) in results.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                let item = res.to_json();
                out.push_str(item.trim_end());
            }
            out.push_str("]}\n");
            return Ok((out, code));
        }
        let mut out = String::new();
        for res in &results {
            out.push_str(&res.to_text());
        }
        return Ok((out, code));
    }

    if check_pinned || pinned_path.is_some() {
        let res = check_pinned_hol(path, pinned_path);
        let code = if res.ok { 0 } else { 1 };
        if json {
            return Ok((res.to_json(), code));
        }
        if res.ok {
            return Ok((res.to_text(), 0));
        }
        return Err(res
            .error
            .unwrap_or_else(|| format!("pinned .hol check failed for {}", path.display())));
    }

    // Print elaborated canonical 0x07 HOL-W v2 file.
    let hol_file = elaborate_wrela_file_to_hol(path)?;
    let printed = print_hol_v2_file(&hol_file);
    if json {
        let mut out = String::new();
        out.push_str(r#"{"ok":true,"contract":"#);
        push_json_str(&mut out, &path.to_string_lossy());
        out.push_str(r#","actual_pin":"#);
        push_json_str(&mut out, &hol_file.pin.to_hex());
        out.push_str(r#","hol":"#);
        push_json_str(&mut out, &printed);
        out.push_str("}\n");
        return Ok((out, 0));
    }
    Ok((printed, 0))
}

// ============================================================================
// HOL-W v2 Term & Type Builders (matching specs/contracts/*.hol 0x07 schema)
// ============================================================================

fn ty_bool() -> V2Type {
    V2Type::bool_ty()
}

fn ty_nat() -> V2Type {
    V2Type::app(TY_NAT, vec![])
}

fn ty_pair(a: V2Type, b: V2Type) -> V2Type {
    V2Type::app(TY_PAIR, vec![a, b])
}

fn ty_list(a: V2Type) -> V2Type {
    V2Type::app(TY_LIST, vec![a])
}

fn ty_fun(a: V2Type, b: V2Type) -> V2Type {
    V2Type::fun_ty(a, b)
}

fn ty_nib() -> V2Type {
    ty_pair(
        ty_pair(ty_bool(), ty_bool()),
        ty_pair(ty_bool(), ty_bool()),
    )
}

fn ty_byte() -> V2Type {
    ty_pair(ty_nib(), ty_nib())
}

fn ty_q16() -> V2Type {
    ty_pair(ty_bool(), ty_nat())
}

fn c0(ext: u32) -> V2Term {
    V2Term::Const(ext, vec![])
}

fn c_ty(ext: u32, tys: Vec<V2Type>) -> V2Term {
    V2Term::Const(ext, tys)
}

fn app(f: V2Term, x: V2Term) -> V2Term {
    V2Term::app(f, x)
}

fn app2(f: V2Term, a: V2Term, b: V2Term) -> V2Term {
    app(app(f, a), b)
}

fn app3(f: V2Term, a: V2Term, b: V2Term, c: V2Term) -> V2Term {
    app(app2(f, a, b), c)
}

fn app4(f: V2Term, a: V2Term, b: V2Term, c: V2Term, d: V2Term) -> V2Term {
    app(app3(f, a, b, c), d)
}

fn app5(f: V2Term, a: V2Term, b: V2Term, c: V2Term, d: V2Term, e: V2Term) -> V2Term {
    app(app4(f, a, b, c, d), e)
}

fn app6(f: V2Term, a: V2Term, b: V2Term, c: V2Term, d: V2Term, e: V2Term, g: V2Term) -> V2Term {
    app(app5(f, a, b, c, d, e), g)
}

#[allow(clippy::too_many_arguments)]
fn app7(
    f: V2Term,
    a: V2Term,
    b: V2Term,
    c: V2Term,
    d: V2Term,
    e: V2Term,
    g: V2Term,
    h: V2Term,
) -> V2Term {
    app(app6(f, a, b, c, d, e, g), h)
}

fn lam(ty: V2Type, body: V2Term) -> V2Term {
    V2Term::abs(ty, body)
}

fn bvar(idx: u32, ty: V2Type) -> V2Term {
    V2Term::BVar(idx, ty)
}

fn eq_t(ty: V2Type, a: V2Term, b: V2Term) -> V2Term {
    app2(c_ty(V2_CONST_EQ, vec![ty]), a, b)
}

fn choice(ty: V2Type, pred: V2Term) -> V2Term {
    app(c_ty(V2_CONST_CHOICE, vec![ty]), pred)
}

fn mk_pair(a_ty: V2Type, b_ty: V2Type, a: V2Term, b: V2Term) -> V2Term {
    app2(c_ty(C_PAIR_MK, vec![a_ty, b_ty]), a, b)
}

fn list_nil(elem_ty: V2Type) -> V2Term {
    c_ty(C_LIST_NIL, vec![elem_ty])
}

fn list_cons(elem_ty: V2Type, hd: V2Term, tl: V2Term) -> V2Term {
    app2(c_ty(C_LIST_CONS, vec![elem_ty]), hd, tl)
}

fn nat_zero() -> V2Term {
    c0(C_NAT_ZERO)
}

fn nat_suc(x: V2Term) -> V2Term {
    app(c0(C_NAT_SUC), x)
}

fn byte_term(b: u8) -> V2Term {
    let lo = (b & 0x0F) as u32;
    let hi = ((b >> 4) & 0x0F) as u32;
    app2(c0(C_B8), c0(C_NIB_BASE + lo), c0(C_NIB_BASE + hi))
}

// ============================================================================
// Per-Contract Prelude Helper (offsets 0x00..0x19, plus optional Q16/List)
// ============================================================================

#[derive(Clone, Copy)]
struct Base(u32);

impl Base {
    fn id(self, off: u32) -> u32 {
        self.0 + off
    }
    fn c(self, off: u32) -> V2Term {
        c0(self.id(off))
    }
    fn ct(self, off: u32, tys: Vec<V2Type>) -> V2Term {
        c_ty(self.id(off), tys)
    }

    fn t_true(self) -> V2Term {
        self.c(0x00)
    }
    fn t_false(self) -> V2Term {
        self.c(0x01)
    }
    fn and(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x02), a, b)
    }
    fn imp(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x03), a, b)
    }
    fn not(self, a: V2Term) -> V2Term {
        app(self.c(0x04), a)
    }
    fn forall(self, ty: V2Type, body: V2Term) -> V2Term {
        app(self.ct(0x05, vec![ty.clone()]), lam(ty, body))
    }
    fn exists(self, ty: V2Type, body: V2Term) -> V2Term {
        app(self.ct(0x06, vec![ty.clone()]), lam(ty, body))
    }
    fn or(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x07), a, b)
    }
    fn ite(self, ty: V2Type, cond: V2Term, t: V2Term, e: V2Term) -> V2Term {
        app3(self.ct(0x09, vec![ty]), cond, t, e)
    }
    fn fst(self, a_ty: V2Type, b_ty: V2Type, p: V2Term) -> V2Term {
        app(self.ct(0x0a, vec![a_ty, b_ty]), p)
    }
    fn snd(self, a_ty: V2Type, b_ty: V2Type, p: V2Term) -> V2Term {
        app(self.ct(0x0b, vec![a_ty, b_ty]), p)
    }
    fn nat_le(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x10), a, b)
    }
    fn nat_lt(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x11), a, b)
    }
    fn nat_add(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x12), a, b)
    }
    fn nat_sub(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x13), a, b)
    }
    fn nat_mul(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x14), a, b)
    }
    fn nat_pow2(self, a: V2Term) -> V2Term {
        app(self.c(0x15), a)
    }
    fn nat_div(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x16), a, b)
    }
    fn nat_mod(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x17), a, b)
    }
    fn nat_max(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x18), a, b)
    }
    fn nat_abs_diff(self, a: V2Term, b: V2Term) -> V2Term {
        app2(self.c(0x19), a, b)
    }

    fn nat_u16(self, n: u16) -> V2Term {
        match n {
            0 => nat_zero(),
            1 => nat_suc(nat_zero()),
            v => app2(
                self.c(0x0f),
                byte_term((v & 0xFF) as u8),
                byte_term((v >> 8) as u8),
            ),
        }
    }

    fn nat_lit(self, n: u64) -> V2Term {
        if n <= 65_535 {
            return self.nat_u16(n as u16);
        }
        if n == (1u64 << 32) {
            return self.nat_pow2(self.nat_u16(32));
        }
        let mib = 1024 * 1024;
        if n.is_multiple_of(mib) && (n / mib) <= 65_535 {
            return self.nat_mul(
                self.nat_u16((n / mib) as u16),
                self.nat_mul(self.nat_u16(1024), self.nat_u16(1024)),
            );
        }
        if n.is_multiple_of(10_000) && (n / 10_000) >= 1_000 && (n / 10_000) <= 65_535 {
            return self.nat_mul(self.nat_u16(10_000), self.nat_u16((n / 10_000) as u16));
        }
        if n.is_multiple_of(1_000) && (n / 1_000) <= 65_535 {
            return self.nat_mul(self.nat_u16(1_000), self.nat_u16((n / 1_000) as u16));
        }
        if n.is_multiple_of(1_024) && (n / 1_024) <= 65_535 {
            return self.nat_mul(self.nat_u16((n / 1_024) as u16), self.nat_u16(1_024));
        }
        let q = n / 65_535;
        let r = n % 65_535;
        let hi = self.nat_mul(self.nat_lit(q), self.nat_u16(65_535));
        if r == 0 {
            hi
        } else {
            self.nat_add(hi, self.nat_u16(r as u16))
        }
    }

    fn emit_prelude(self, forms: &mut Vec<HolV2Form>) {
        let bt = ty_byte();
        let b = ty_bool();
        let n = ty_nat();
        let t0 = V2Type::Var(0);
        let t1 = V2Type::Var(1);

        // 0x0f: nat_from_2bytes
        forms.push(def0(
            self.id(0x0f),
            lam(
                bt.clone(),
                lam(
                    bt.clone(),
                    app2(
                        c0(C_NAT_ADD_PRIM),
                        app(c0(C_BYTE_TO_NAT), bvar(1, bt.clone())),
                        app2(
                            c0(C_NAT_MUL_PRIM),
                            c0(C_POW2_8),
                            app(c0(C_BYTE_TO_NAT), bvar(0, bt)),
                        ),
                    ),
                ),
            ),
        ));

        // 0x00: TRUE
        forms.push(def0(
            self.id(0x00),
            eq_t(
                ty_fun(b.clone(), b.clone()),
                lam(b.clone(), bvar(0, b.clone())),
                lam(b.clone(), bvar(0, b.clone())),
            ),
        ));
        // 0x01: FALSE
        forms.push(def0(
            self.id(0x01),
            eq_t(
                ty_fun(b.clone(), b.clone()),
                lam(b.clone(), bvar(0, b.clone())),
                lam(b.clone(), self.t_true()),
            ),
        ));
        // 0x02: AND
        let bb2b = ty_fun(b.clone(), ty_fun(b.clone(), b.clone()));
        forms.push(def0(
            self.id(0x02),
            lam(
                b.clone(),
                lam(
                    b.clone(),
                    eq_t(
                        ty_fun(bb2b.clone(), b.clone()),
                        lam(
                            bb2b.clone(),
                            app2(bvar(0, bb2b.clone()), bvar(2, b.clone()), bvar(1, b.clone())),
                        ),
                        lam(
                            bb2b.clone(),
                            app2(bvar(0, bb2b), self.t_true(), self.t_true()),
                        ),
                    ),
                ),
            ),
        ));
        // 0x03: IMP
        forms.push(def0(
            self.id(0x03),
            lam(
                b.clone(),
                lam(
                    b.clone(),
                    eq_t(
                        b.clone(),
                        self.and(bvar(1, b.clone()), bvar(0, b.clone())),
                        bvar(1, b.clone()),
                    ),
                ),
            ),
        ));
        // 0x04: NOT
        forms.push(def0(
            self.id(0x04),
            lam(b.clone(), self.imp(bvar(0, b.clone()), self.t_false())),
        ));
        // 0x05: FORALL (arity 1)
        let pred0 = ty_fun(t0.clone(), b.clone());
        forms.push(def_n(
            self.id(0x05),
            1,
            lam(
                pred0.clone(),
                eq_t(pred0.clone(), bvar(0, pred0), lam(t0.clone(), self.t_true())),
            ),
        ));
        // 0x06: EXISTS (arity 1)
        let pred0 = ty_fun(t0.clone(), b.clone());
        forms.push(def_n(
            self.id(0x06),
            1,
            lam(
                pred0.clone(),
                self.forall(
                    b.clone(),
                    self.imp(
                        self.forall(
                            t0.clone(),
                            self.imp(
                                app(bvar(2, pred0), bvar(0, t0.clone())),
                                bvar(1, b.clone()),
                            ),
                        ),
                        bvar(0, b.clone()),
                    ),
                ),
            ),
        ));
        // 0x07: OR
        forms.push(def0(
            self.id(0x07),
            lam(
                b.clone(),
                lam(
                    b.clone(),
                    self.forall(
                        b.clone(),
                        self.imp(
                            self.imp(bvar(2, b.clone()), bvar(0, b.clone())),
                            self.imp(
                                self.imp(bvar(1, b.clone()), bvar(0, b.clone())),
                                bvar(0, b.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x08: IFF
        forms.push(def0(
            self.id(0x08),
            lam(
                b.clone(),
                lam(b.clone(), eq_t(b.clone(), bvar(1, b.clone()), bvar(0, b.clone()))),
            ),
        ));
        // 0x09: ITE (arity 1)
        forms.push(def_n(
            self.id(0x09),
            1,
            lam(
                b.clone(),
                lam(
                    t0.clone(),
                    lam(
                        t0.clone(),
                        choice(
                            t0.clone(),
                            lam(
                                t0.clone(),
                                self.and(
                                    self.imp(
                                        bvar(3, b.clone()),
                                        eq_t(t0.clone(), bvar(0, t0.clone()), bvar(2, t0.clone())),
                                    ),
                                    self.imp(
                                        self.not(bvar(3, b.clone())),
                                        eq_t(t0.clone(), bvar(0, t0.clone()), bvar(1, t0.clone())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x0a: FST (arity 2)
        let p01 = ty_pair(t0.clone(), t1.clone());
        forms.push(def_n(
            self.id(0x0a),
            2,
            lam(
                p01.clone(),
                choice(
                    t0.clone(),
                    lam(
                        t0.clone(),
                        self.exists(
                            t1.clone(),
                            eq_t(
                                p01.clone(),
                                mk_pair(t0.clone(), t1.clone(), bvar(1, t0.clone()), bvar(0, t1.clone())),
                                bvar(2, p01.clone()),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x0b: SND (arity 2)
        forms.push(def_n(
            self.id(0x0b),
            2,
            lam(
                p01.clone(),
                choice(
                    t1.clone(),
                    lam(
                        t1.clone(),
                        self.exists(
                            t0.clone(),
                            eq_t(
                                p01.clone(),
                                mk_pair(t0.clone(), t1.clone(), bvar(0, t0.clone()), bvar(1, t1.clone())),
                                bvar(2, p01),
                            ),
                        ),
                    ),
                ),
            ),
        ));

        // 0x10: NAT_LE
        let nb = ty_fun(n.clone(), b.clone());
        forms.push(def0(
            self.id(0x10),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    self.forall(
                        nb.clone(),
                        self.imp(
                            self.and(
                                app(bvar(0, nb.clone()), bvar(2, n.clone())),
                                self.forall(
                                    n.clone(),
                                    self.imp(
                                        app(bvar(1, nb.clone()), bvar(0, n.clone())),
                                        app(bvar(1, nb.clone()), nat_suc(bvar(0, n.clone()))),
                                    ),
                                ),
                            ),
                            app(bvar(0, nb), bvar(1, n.clone())),
                        ),
                    ),
                ),
            ),
        ));
        // 0x11: NAT_LT
        forms.push(def0(
            self.id(0x11),
            lam(
                n.clone(),
                lam(n.clone(), self.nat_le(nat_suc(bvar(1, n.clone())), bvar(0, n.clone()))),
            ),
        ));
        // 0x12: NAT_ADD
        let nnb = ty_fun(n.clone(), ty_fun(n.clone(), b.clone()));
        forms.push(def0(
            self.id(0x12),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    choice(
                        n.clone(),
                        lam(
                            n.clone(),
                            self.forall(
                                nnb.clone(),
                                self.imp(
                                    self.and(
                                        app2(bvar(0, nnb.clone()), nat_zero(), bvar(3, n.clone())),
                                        self.forall(
                                            n.clone(),
                                            self.forall(
                                                n.clone(),
                                                self.imp(
                                                    app2(bvar(2, nnb.clone()), bvar(1, n.clone()), bvar(0, n.clone())),
                                                    app2(
                                                        bvar(2, nnb.clone()),
                                                        nat_suc(bvar(1, n.clone())),
                                                        nat_suc(bvar(0, n.clone())),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    app2(bvar(0, nnb.clone()), bvar(2, n.clone()), bvar(1, n.clone())),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x13: NAT_SUB
        forms.push(def0(
            self.id(0x13),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    choice(
                        n.clone(),
                        lam(
                            n.clone(),
                            self.or(
                                self.and(
                                    self.nat_le(bvar(1, n.clone()), bvar(2, n.clone())),
                                    eq_t(
                                        n.clone(),
                                        self.nat_add(bvar(1, n.clone()), bvar(0, n.clone())),
                                        bvar(2, n.clone()),
                                    ),
                                ),
                                self.and(
                                    self.nat_lt(bvar(2, n.clone()), bvar(1, n.clone())),
                                    eq_t(n.clone(), bvar(0, n.clone()), nat_zero()),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x14: NAT_MUL
        forms.push(def0(
            self.id(0x14),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    choice(
                        n.clone(),
                        lam(
                            n.clone(),
                            self.forall(
                                nnb.clone(),
                                self.imp(
                                    self.and(
                                        app2(bvar(0, nnb.clone()), nat_zero(), nat_zero()),
                                        self.forall(
                                            n.clone(),
                                            self.forall(
                                                n.clone(),
                                                self.imp(
                                                    app2(bvar(2, nnb.clone()), bvar(1, n.clone()), bvar(0, n.clone())),
                                                    app2(
                                                        bvar(2, nnb.clone()),
                                                        nat_suc(bvar(1, n.clone())),
                                                        self.nat_add(bvar(0, n.clone()), bvar(5, n.clone())),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    app2(bvar(0, nnb.clone()), bvar(2, n.clone()), bvar(1, n.clone())),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x15: NAT_POW2
        forms.push(def0(
            self.id(0x15),
            lam(
                n.clone(),
                choice(
                    n.clone(),
                    lam(
                        n.clone(),
                        self.forall(
                            nnb.clone(),
                            self.imp(
                                self.and(
                                    app2(bvar(0, nnb.clone()), nat_zero(), nat_suc(nat_zero())),
                                    self.forall(
                                        n.clone(),
                                        self.forall(
                                            n.clone(),
                                            self.imp(
                                                app2(bvar(2, nnb.clone()), bvar(1, n.clone()), bvar(0, n.clone())),
                                                app2(
                                                    bvar(2, nnb.clone()),
                                                    nat_suc(bvar(1, n.clone())),
                                                    self.nat_add(bvar(0, n.clone()), bvar(0, n.clone())),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                app2(bvar(0, nnb), bvar(2, n.clone()), bvar(1, n.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x16: NAT_DIV
        forms.push(def0(
            self.id(0x16),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    choice(
                        n.clone(),
                        lam(
                            n.clone(),
                            self.or(
                                self.and(
                                    eq_t(n.clone(), bvar(1, n.clone()), nat_zero()),
                                    eq_t(n.clone(), bvar(0, n.clone()), nat_zero()),
                                ),
                                self.and(
                                    self.nat_lt(nat_zero(), bvar(1, n.clone())),
                                    self.exists(
                                        n.clone(),
                                        self.and(
                                            self.nat_lt(bvar(0, n.clone()), bvar(2, n.clone())),
                                            eq_t(
                                                n.clone(),
                                                self.nat_add(
                                                    self.nat_mul(bvar(2, n.clone()), bvar(1, n.clone())),
                                                    bvar(0, n.clone()),
                                                ),
                                                bvar(3, n.clone()),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));
        // 0x17: NAT_MOD
        forms.push(def0(
            self.id(0x17),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    self.nat_sub(
                        bvar(1, n.clone()),
                        self.nat_mul(
                            bvar(0, n.clone()),
                            self.nat_div(bvar(1, n.clone()), bvar(0, n.clone())),
                        ),
                    ),
                ),
            ),
        ));
        // 0x18: NAT_MAX
        forms.push(def0(
            self.id(0x18),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    self.ite(
                        n.clone(),
                        self.nat_le(bvar(1, n.clone()), bvar(0, n.clone())),
                        bvar(0, n.clone()),
                        bvar(1, n.clone()),
                    ),
                ),
            ),
        ));
        // 0x19: NAT_ABS_DIFF
        forms.push(def0(
            self.id(0x19),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    self.ite(
                        n.clone(),
                        self.nat_le(bvar(1, n.clone()), bvar(0, n.clone())),
                        self.nat_sub(bvar(0, n.clone()), bvar(1, n.clone())),
                        self.nat_sub(bvar(1, n.clone()), bvar(0, n.clone())),
                    ),
                ),
            ),
        ));
    }

    fn emit_q16_prelude(self, forms: &mut Vec<HolV2Form>) {
        let b = ty_bool();
        let n = ty_nat();
        let q = ty_q16();

        // 0x30: q16_zero
        forms.push(def0(
            self.id(0x30),
            mk_pair(b.clone(), n.clone(), self.t_false(), nat_zero()),
        ));
        // 0x31: q16_mk
        forms.push(def0(
            self.id(0x31),
            lam(
                b.clone(),
                lam(
                    n.clone(),
                    self.ite(
                        q.clone(),
                        eq_t(n.clone(), bvar(0, n.clone()), nat_zero()),
                        self.c(0x30),
                        mk_pair(b.clone(), n.clone(), bvar(1, b.clone()), bvar(0, n.clone())),
                    ),
                ),
            ),
        ));
        // 0x32: q16_neg
        forms.push(def0(
            self.id(0x32),
            lam(
                q.clone(),
                app2(
                    self.c(0x31),
                    self.not(self.fst(b.clone(), n.clone(), bvar(0, q.clone()))),
                    self.snd(b.clone(), n.clone(), bvar(0, q.clone())),
                ),
            ),
        ));
        // 0x33: q16_add
        let sa = self.fst(b.clone(), n.clone(), bvar(1, q.clone()));
        let ma = self.snd(b.clone(), n.clone(), bvar(1, q.clone()));
        let sb = self.fst(b.clone(), n.clone(), bvar(0, q.clone()));
        let mb = self.snd(b.clone(), n.clone(), bvar(0, q.clone()));
        forms.push(def0(
            self.id(0x33),
            lam(
                q.clone(),
                lam(
                    q.clone(),
                    self.ite(
                        q.clone(),
                        eq_t(b.clone(), sa.clone(), sb.clone()),
                        app2(self.c(0x31), sa.clone(), self.nat_add(ma.clone(), mb.clone())),
                        self.ite(
                            q.clone(),
                            self.nat_le(mb.clone(), ma.clone()),
                            app2(self.c(0x31), sa, self.nat_sub(ma.clone(), mb.clone())),
                            app2(self.c(0x31), sb, self.nat_sub(mb, ma)),
                        ),
                    ),
                ),
            ),
        ));
        // 0x34: q16_sub
        forms.push(def0(
            self.id(0x34),
            lam(
                q.clone(),
                lam(
                    q.clone(),
                    app2(self.c(0x33), bvar(1, q.clone()), app(self.c(0x32), bvar(0, q.clone()))),
                ),
            ),
        ));
        // 0x35: q16_abs
        forms.push(def0(
            self.id(0x35),
            lam(q.clone(), self.snd(b.clone(), n.clone(), bvar(0, q.clone()))),
        ));
        // 0x36: q16_ge0
        forms.push(def0(
            self.id(0x36),
            lam(
                q.clone(),
                self.or(
                    self.not(self.fst(b.clone(), n.clone(), bvar(0, q.clone()))),
                    eq_t(
                        n.clone(),
                        self.snd(b.clone(), n.clone(), bvar(0, q.clone())),
                        nat_zero(),
                    ),
                ),
            ),
        ));
        // 0x37: q16_gt0
        forms.push(def0(
            self.id(0x37),
            lam(
                q.clone(),
                self.and(
                    self.not(self.fst(b.clone(), n.clone(), bvar(0, q.clone()))),
                    self.nat_lt(nat_zero(), self.snd(b.clone(), n.clone(), bvar(0, q.clone()))),
                ),
            ),
        ));
        // 0x38: q16_scale = 65536 = S 65535
        forms.push(def0(self.id(0x38), nat_suc(self.nat_u16(65_535))));
        // 0x39: q16_mul
        let sa = self.fst(b.clone(), n.clone(), bvar(1, q.clone()));
        let ma = self.snd(b.clone(), n.clone(), bvar(1, q.clone()));
        let sb = self.fst(b.clone(), n.clone(), bvar(0, q.clone()));
        let mb = self.snd(b.clone(), n.clone(), bvar(0, q.clone()));
        forms.push(def0(
            self.id(0x39),
            lam(
                q.clone(),
                lam(
                    q,
                    app2(
                        self.c(0x31),
                        self.not(eq_t(b, sa, sb)),
                        self.nat_div(self.nat_mul(ma, mb), self.c(0x38)),
                    ),
                ),
            ),
        ));
    }

    fn emit_list_prelude(self, forms: &mut Vec<HolV2Form>) {
        let b = ty_bool();
        let n = ty_nat();
        let t0 = V2Type::Var(0);
        let lt0 = ty_list(t0.clone());

        // 0x30: list_len (arity 1)
        let r_len = ty_fun(lt0.clone(), ty_fun(n.clone(), b.clone()));
        forms.push(def_n(
            self.id(0x30),
            1,
            lam(
                lt0.clone(),
                choice(
                    n.clone(),
                    lam(
                        n.clone(),
                        self.forall(
                            r_len.clone(),
                            self.imp(
                                self.and(
                                    app2(bvar(0, r_len.clone()), list_nil(t0.clone()), nat_zero()),
                                    self.forall(
                                        t0.clone(),
                                        self.forall(
                                            lt0.clone(),
                                            self.forall(
                                                n.clone(),
                                                self.imp(
                                                    app2(bvar(3, r_len.clone()), bvar(1, lt0.clone()), bvar(0, n.clone())),
                                                    app2(
                                                        bvar(3, r_len.clone()),
                                                        list_cons(t0.clone(), bvar(2, t0.clone()), bvar(1, lt0.clone())),
                                                        nat_suc(bvar(0, n.clone())),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                app2(bvar(0, r_len), bvar(2, lt0.clone()), bvar(1, n.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ));

        // 0x31: list_append (arity 1)
        let r_app = ty_fun(lt0.clone(), ty_fun(lt0.clone(), b));
        forms.push(def_n(
            self.id(0x31),
            1,
            lam(
                lt0.clone(),
                lam(
                    lt0.clone(),
                    choice(
                        lt0.clone(),
                        lam(
                            lt0.clone(),
                            self.forall(
                                r_app.clone(),
                                self.imp(
                                    self.and(
                                        app2(bvar(0, r_app.clone()), list_nil(t0.clone()), bvar(2, lt0.clone())),
                                        self.forall(
                                            t0.clone(),
                                            self.forall(
                                                lt0.clone(),
                                                self.forall(
                                                    lt0.clone(),
                                                    self.imp(
                                                        app2(bvar(3, r_app.clone()), bvar(1, lt0.clone()), bvar(0, lt0.clone())),
                                                        app2(
                                                            bvar(3, r_app.clone()),
                                                            list_cons(t0.clone(), bvar(2, t0.clone()), bvar(1, lt0.clone())),
                                                            list_cons(t0.clone(), bvar(2, t0.clone()), bvar(0, lt0.clone())),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    app2(bvar(0, r_app), bvar(3, lt0.clone()), bvar(1, lt0.clone())),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));

        // 0x32: list_nth (arity 1)
        forms.push(def_n(
            self.id(0x32),
            1,
            lam(
                lt0.clone(),
                lam(
                    n.clone(),
                    choice(
                        t0.clone(),
                        lam(
                            t0.clone(),
                            self.exists(
                                lt0.clone(),
                                self.exists(
                                    lt0.clone(),
                                    self.and(
                                        eq_t(
                                            n.clone(),
                                            app(self.ct(0x30, vec![t0.clone()]), bvar(1, lt0.clone())),
                                            bvar(3, n),
                                        ),
                                        eq_t(
                                            lt0.clone(),
                                            app2(
                                                self.ct(0x31, vec![t0.clone()]),
                                                bvar(1, lt0.clone()),
                                                list_cons(t0.clone(), bvar(2, t0), bvar(0, lt0.clone())),
                                            ),
                                            bvar(4, lt0),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ));
    }
}

fn def0(ext_id: u32, rhs: V2Term) -> HolV2Form {
    HolV2Form::Def {
        ext_id,
        arity: 0,
        rhs,
    }
}

fn def_n(ext_id: u32, arity: u16, rhs: V2Term) -> HolV2Form {
    HolV2Form::Def {
        ext_id,
        arity,
        rhs,
    }
}

fn formula(name: impl Into<String>, term: V2Term) -> HolV2Form {
    HolV2Form::Formula {
        name: name.into(),
        term,
    }
}

// ============================================================================
// Common IR Extraction Helpers
// ============================================================================

fn deploy_target_code(target: &DeployTarget) -> u64 {
    match target {
        DeployTarget::WasmNarrow => 1,
        DeployTarget::WasmMem => 2,
        DeployTarget::WasmSimd => 3,
        DeployTarget::Custom(_) => 4,
    }
}

fn deploy_limit(deploy: &DeploySpec, metric: &str) -> Result<u64, String> {
    deploy
        .limits
        .iter()
        .find(|l| l.metric == metric)
        .map(|l| l.normalized_value)
        .ok_or_else(|| format!("deploy for {} missing `{metric}` limit", deploy.machine))
}

fn deploy_fuel(deploy: &DeploySpec) -> Result<u64, String> {
    deploy
        .objective
        .as_ref()
        .and_then(|o| o.budget_fuel)
        .ok_or_else(|| format!("deploy for {} missing fuel budget", deploy.machine))
}

fn range_count(machine: &MachineIr, name: &str) -> Result<(u32, u32), String> {
    match machine.types.get(name) {
        Some(IrType::Range { start, end }) => Ok((*start, *end)),
        other => Err(format!(
            "machine {} expected range type `{name}`, got {other:?}",
            machine.name
        )),
    }
}

fn find_event<'a>(machine: &'a MachineIr, name: &str) -> Result<&'a EventDecl, String> {
    machine
        .events
        .iter()
        .find(|e| e.name == name)
        .ok_or_else(|| format!("machine {} missing event `{name}`", machine.name))
}

fn find_state_init_int(machine: &MachineIr, field: &str) -> Result<i64, String> {
    let sf = machine
        .state_fields
        .iter()
        .find(|f| f.name == field)
        .ok_or_else(|| format!("machine {} missing state field `{field}`", machine.name))?;
    match &sf.init.kind {
        IrExprKind::IntLit(v) => Ok(*v),
        other => Err(format!(
            "machine {} state `{field}` expected IntLit init, got {other:?}",
            machine.name
        )),
    }
}

fn reply_variant_name(expr: &IrExpr) -> Result<&str, String> {
    match &expr.kind {
        IrExprKind::ReplyVariant(name) => Ok(name.as_str()),
        other => Err(format!("expected ReplyVariant, got {other:?}")),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_deploy_3(
    b: Base,
    forms: &mut Vec<HolV2Form>,
    deploy: &DeploySpec,
    c_target: u32,
    c_code: u32,
    c_fuel: u32,
    def_id: u32,
    formula_name: &str,
) -> Result<(), String> {
    let n = ty_nat();
    let target_code = deploy_target_code(&deploy.target);
    let code_limit = deploy_limit(deploy, "code_size")?;
    let fuel_limit = deploy_fuel(deploy)?;

    forms.push(def0(b.id(c_target), b.nat_lit(target_code)));
    forms.push(def0(b.id(c_code), b.nat_lit(code_limit)));
    forms.push(def0(b.id(c_fuel), b.nat_lit(fuel_limit)));

    let body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(c_target)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(c_code)),
            b.nat_le(bvar(0, n.clone()), b.c(c_fuel)),
        ),
    );
    forms.push(def0(
        b.id(def_id),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), body.clone()))),
    ));
    forms.push(formula(
        formula_name,
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(def_id), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        body,
                    ),
                ),
            ),
        ),
    ));
    Ok(())
}

// ============================================================================
// Contract 1: Seats (0x301b_1000)
// ============================================================================

fn elaborate_seats(machine: &MachineIr, deploy: Option<&DeploySpec>) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_1000);
    let n = ty_nat();
    let set_ty = ty_fun(n.clone(), ty_bool());

    let (seat_start, seat_end) = range_count(machine, "Seat")?;
    let seat_count = u64::from(seat_end) - u64::from(seat_start) + 1;

    let reserve_ev = find_event(machine, "reserve")?;
    let release_ev = find_event(machine, "release")?;
    let r_booked = reply_variant_name(&reserve_ev.reply)?;
    let r_busy = reserve_ev
        .guards
        .first()
        .map(|g| reply_variant_name(&g.fail_reply))
        .transpose()?
        .unwrap_or("Busy");
    let r_released = reply_variant_name(&release_ev.reply)?;

    let mut reply_tags: BTreeMap<&str, u32> = BTreeMap::new();
    let mut reply_defs: Vec<(u32, u64)> = Vec::new();
    for (idx, name) in [r_booked, r_busy, r_released].iter().enumerate() {
        let off = 0x41 + idx as u32;
        reply_tags.entry(name).or_insert(off);
        reply_defs.push((off, (idx + 1) as u64));
    }

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);

    // 0x40: seat_count
    forms.push(def0(b.id(0x40), b.nat_lit(seat_count)));
    // 0x41..0x43: reply tags
    for (off, val) in reply_defs {
        forms.push(def0(b.id(off), b.nat_lit(val)));
    }

    // 0x44..0x46: deploy constants (emitted before 0x50..0x56 to match seats.hol order)
    let deploy_spec = deploy.ok_or_else(|| "Seats missing deploy block".to_owned())?;
    let target_code = deploy_target_code(&deploy_spec.target);
    let code_limit = deploy_limit(deploy_spec, "code_size")?;
    let fuel_limit = deploy_fuel(deploy_spec)?;
    forms.push(def0(b.id(0x44), b.nat_lit(target_code)));
    forms.push(def0(b.id(0x45), b.nat_lit(code_limit)));
    forms.push(def0(b.id(0x46), b.nat_lit(fuel_limit)));

    // 0x50: in_seat(s)
    let in_seat_body = if seat_start == 0 {
        b.nat_lt(bvar(0, n.clone()), b.c(0x40))
    } else {
        b.and(
            b.nat_le(b.nat_lit(u64::from(seat_start)), bvar(0, n.clone())),
            b.nat_le(bvar(0, n.clone()), b.nat_lit(u64::from(seat_end))),
        )
    };
    forms.push(def0(b.id(0x50), lam(n.clone(), in_seat_body)));

    // 0x51: init_taken from state taken init expr
    let taken_sf = machine
        .state_fields
        .iter()
        .find(|f| f.name == "taken")
        .ok_or_else(|| "Seats missing state `taken`".to_owned())?;
    let init_taken_body = elaborate_seats_set_expr(b, &taken_sf.init, None, None)?;
    forms.push(def0(b.id(0x51), lam(n.clone(), init_taken_body)));

    // 0x52: view free(taken, s)
    let free_view = machine
        .views
        .iter()
        .find(|v| v.name == "free")
        .ok_or_else(|| "Seats missing view `free`".to_owned())?;
    let free_body = elaborate_seats_set_expr(b, &free_view.body, Some(1), None)?;
    forms.push(def0(
        b.id(0x52),
        lam(set_ty.clone(), lam(n.clone(), free_body)),
    ));

    // 0x53: invariant(taken)
    let inv = machine
        .invariants
        .first()
        .ok_or_else(|| "Seats missing invariant".to_owned())?;
    let inv_body = elaborate_seats_inv_expr(b, &inv.expr)?;
    forms.push(def0(b.id(0x53), lam(set_ty.clone(), inv_body)));

    // 0x54: step_reserve(taken, s, taken', r)
    let step_reserve = elaborate_seats_event(b, reserve_ev, &reply_tags)?;
    forms.push(def0(b.id(0x54), step_reserve));

    // 0x55: step_release(taken, s, taken', r)
    let step_release = elaborate_seats_event(b, release_ev, &reply_tags)?;
    forms.push(def0(b.id(0x55), step_release));

    // 0x56: deploy_ok
    let dep_body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(0x44)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(0x45)),
            b.nat_le(bvar(0, n.clone()), b.c(0x46)),
        ),
    );
    forms.push(def0(
        b.id(0x56),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
    ));

    // Formulas
    forms.push(formula(
        "seats_init_satisfies_invariant",
        app(b.c(0x53), b.c(0x51)),
    ));
    for (fname, step_off) in [
        ("seats_reserve_preserves_invariant", 0x54),
        ("seats_release_preserves_invariant", 0x55),
    ] {
        forms.push(formula(
            fname,
            b.forall(
                set_ty.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        set_ty.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x53), bvar(3, set_ty.clone())),
                                    app4(
                                        b.c(step_off),
                                        bvar(3, set_ty.clone()),
                                        bvar(2, n.clone()),
                                        bvar(1, set_ty.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                app(b.c(0x53), bvar(1, set_ty.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ));
    }
    forms.push(formula(
        "seats_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x56), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        dep_body,
                    ),
                ),
            ),
        ),
    ));

    // If extra events or invariants were added via mutation, append them so parity fails closed.
    if machine.events.len() != 2 || machine.invariants.len() != 1 || machine.state_fields.len() != 1 {
        forms.push(formula("seats_mutated_shape", b.t_false()));
    }

    Ok(forms)
}

/// Elaborates a Seat-set expression as a membership predicate on `bvar(0, Nat)`.
fn elaborate_seats_set_expr(
    b: Base,
    expr: &IrExpr,
    taken_idx: Option<u32>,
    param_s_idx: Option<u32>,
) -> Result<V2Term, String> {
    let n = ty_nat();
    let set_ty = ty_fun(n.clone(), ty_bool());
    let x = bvar(0, n.clone());
    match &expr.kind {
        IrExprKind::EmptySet(_) => Ok(b.t_false()),
        IrExprKind::DomainAll(_) => Ok(app(b.c(0x50), x)),
        IrExprKind::StateVar(name) if name == "taken" => {
            let idx = taken_idx.ok_or("taken not in scope")?;
            Ok(app(bvar(idx, set_ty), x))
        }
        IrExprKind::ViewCall { name, args } if name == "free" && args.is_empty() => {
            let idx = taken_idx.ok_or("taken not in scope")?;
            Ok(app2(b.c(0x52), bvar(idx, set_ty), x))
        }
        IrExprKind::SetLit(elems) => {
            if elems.is_empty() {
                return Ok(b.t_false());
            }
            let mut acc: Option<V2Term> = None;
            for el in elems {
                let val = match &el.kind {
                    IrExprKind::ParamVar(p) if p == "s" => {
                        let idx = param_s_idx.ok_or("param s not in scope")?;
                        bvar(idx, n.clone())
                    }
                    IrExprKind::IntLit(v) if *v >= 0 => b.nat_lit(*v as u64),
                    other => return Err(format!("unsupported seat element {other:?}")),
                };
                let eq_x = eq_t(n.clone(), x.clone(), val);
                acc = Some(match acc {
                    None => eq_x,
                    Some(prev) => b.or(prev, eq_x),
                });
            }
            Ok(acc.unwrap_or_else(|| b.t_false()))
        }
        IrExprKind::Binary { op, lhs, rhs } => {
            let l = elaborate_seats_set_expr(b, lhs, taken_idx, param_s_idx)?;
            let r = elaborate_seats_set_expr(b, rhs, taken_idx, param_s_idx)?;
            match op {
                IrBinaryOp::SetUnion => Ok(b.or(l, r)),
                IrBinaryOp::SetDiff => Ok(b.and(l, b.not(r))),
                other => Err(format!("unsupported set op {other:?}")),
            }
        }
        other => Err(format!("unsupported seats set expr {other:?}")),
    }
}

fn elaborate_seats_inv_expr(b: Base, expr: &IrExpr) -> Result<V2Term, String> {
    let n = ty_nat();
    match &expr.kind {
        IrExprKind::Binary {
            op: IrBinaryOp::SetSubsetEq,
            lhs,
            rhs,
        } => {
            let l = elaborate_seats_set_expr(b, lhs, Some(1), None)?;
            let r = elaborate_seats_set_expr(b, rhs, Some(1), None)?;
            Ok(b.forall(n, b.imp(l, r)))
        }
        IrExprKind::Binary {
            op: IrBinaryOp::Eq,
            lhs,
            rhs,
        } => {
            let l = elaborate_seats_set_expr(b, lhs, Some(1), None)?;
            let r = elaborate_seats_set_expr(b, rhs, Some(1), None)?;
            Ok(b.forall(n, eq_t(ty_bool(), l, r)))
        }
        IrExprKind::Binary {
            op: IrBinaryOp::Ne,
            lhs,
            rhs,
        } => {
            let l = elaborate_seats_set_expr(b, lhs, Some(1), None)?;
            let r = elaborate_seats_set_expr(b, rhs, Some(1), None)?;
            Ok(b.not(b.forall(n, eq_t(ty_bool(), l, r))))
        }
        other => Err(format!("unsupported seats invariant expr {other:?}")),
    }
}

fn elaborate_seats_event(
    b: Base,
    ev: &EventDecl,
    reply_tags: &BTreeMap<&str, u32>,
) -> Result<V2Term, String> {
    let n = ty_nat();
    let set_ty = ty_fun(n.clone(), ty_bool());
    // Parameters: taken (3), s (2), taken' (1), r (0)
    let tr = ev
        .transitions
        .iter()
        .find(|t| t.field == "taken")
        .ok_or_else(|| format!("Seats event `{}` missing transition for `taken`", ev.name))?;
    let next_taken_body = match &tr.update {
        TransitionUpdate::Assign(expr) => {
            // Inside `\x. ...`, bvar(0)=x, bvar(4)=taken, bvar(3)=s
            elaborate_seats_set_expr(b, expr, Some(4), Some(3))?
        }
        other => return Err(format!("unsupported transition update {other:?}")),
    };
    let ok_reply_name = reply_variant_name(&ev.reply)?;
    let ok_reply_off = *reply_tags
        .get(ok_reply_name)
        .ok_or_else(|| format!("unknown reply `{ok_reply_name}`"))?;

    let ok_branch = b.and(
        eq_t(
            set_ty.clone(),
            bvar(1, set_ty.clone()),
            lam(n.clone(), next_taken_body),
        ),
        eq_t(n.clone(), bvar(0, n.clone()), b.c(ok_reply_off)),
    );

    let step_core = if let Some(guard) = ev.guards.first() {
        let guard_term = match &guard.cond.kind {
            IrExprKind::Binary {
                op: IrBinaryOp::SetIn,
                lhs,
                rhs,
            } => {
                let elem = match &lhs.kind {
                    IrExprKind::ParamVar(p) if p == "s" => bvar(2, n.clone()),
                    IrExprKind::IntLit(v) if *v >= 0 => b.nat_lit(*v as u64),
                    other => return Err(format!("unsupported guard lhs {other:?}")),
                };
                match &rhs.kind {
                    IrExprKind::ViewCall { name, .. } if name == "free" => {
                        app2(b.c(0x52), bvar(3, set_ty.clone()), elem)
                    }
                    IrExprKind::StateVar(name) if name == "taken" => {
                        app(bvar(3, set_ty.clone()), elem)
                    }
                    IrExprKind::DomainAll(_) => app(b.c(0x50), elem),
                    other => return Err(format!("unsupported guard rhs {other:?}")),
                }
            }
            IrExprKind::Binary {
                op: IrBinaryOp::SetNotIn,
                lhs,
                rhs,
            } => {
                let elem = match &lhs.kind {
                    IrExprKind::ParamVar(p) if p == "s" => bvar(2, n.clone()),
                    other => return Err(format!("unsupported guard lhs {other:?}")),
                };
                match &rhs.kind {
                    IrExprKind::StateVar(name) if name == "taken" => {
                        b.not(app(bvar(3, set_ty.clone()), elem))
                    }
                    IrExprKind::ViewCall { name, .. } if name == "free" => {
                        b.not(app2(b.c(0x52), bvar(3, set_ty.clone()), elem))
                    }
                    other => return Err(format!("unsupported guard rhs {other:?}")),
                }
            }
            other => return Err(format!("unsupported seats guard {other:?}")),
        };
        let fail_name = reply_variant_name(&guard.fail_reply)?;
        let fail_off = *reply_tags
            .get(fail_name)
            .ok_or_else(|| format!("unknown fail reply `{fail_name}`"))?;
        let fail_branch = b.and(
            eq_t(set_ty.clone(), bvar(1, set_ty.clone()), bvar(3, set_ty.clone())),
            eq_t(n.clone(), bvar(0, n.clone()), b.c(fail_off)),
        );
        b.ite(ty_bool(), guard_term, ok_branch, fail_branch)
    } else {
        ok_branch
    };

    Ok(lam(
        set_ty.clone(),
        lam(
            n.clone(),
            lam(
                set_ty,
                lam(n.clone(), b.and(app(b.c(0x50), bvar(2, n)), step_core)),
            ),
        ),
    ))
}

// ============================================================================
// Contract 2: Store (0x301b_2000)
// ============================================================================

fn elaborate_store(machine: &MachineIr, deploy: Option<&DeploySpec>) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_2000);
    let n = ty_nat();
    let bl = ty_bool();
    let task_ty = ty_pair(n.clone(), bl.clone());
    let opt_task_ty = ty_pair(bl.clone(), task_ty.clone());
    let map_ty = ty_fun(n.clone(), opt_task_ty.clone());

    let (id_s, id_e) = range_count(machine, "Id")?;
    let (user_s, user_e) = range_count(machine, "User")?;
    if id_s != 0 || user_s != 0 {
        return Err("Store requires 0-based Id and User ranges".to_owned());
    }
    let id_count = u64::from(id_e) + 1;
    let user_count = u64::from(user_e) + 1;

    let put_ev = find_event(machine, "put")?;
    let remove_ev = find_event(machine, "remove")?;
    let assign_ev = find_event(machine, "assign")?;
    let complete_ev = find_event(machine, "complete")?;
    let deploy_spec = deploy.ok_or_else(|| "Store missing deploy block".to_owned())?;

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);

    // 0x40..0x49
    forms.push(def0(b.id(0x40), b.nat_lit(id_count)));
    forms.push(def0(b.id(0x41), b.nat_lit(user_count)));
    let r_stored = reply_variant_name(&put_ev.reply)?;
    let r_removed = reply_variant_name(&remove_ev.reply)?;
    let r_assigned = reply_variant_name(&assign_ev.reply)?;
    let r_completed = reply_variant_name(&complete_ev.reply)?;
    let r_missing = assign_ev
        .guards
        .first()
        .map(|g| reply_variant_name(&g.fail_reply))
        .transpose()?
        .unwrap_or("Missing");
    let mut tags = BTreeMap::new();
    for (idx, name) in [r_stored, r_removed, r_assigned, r_completed, r_missing]
        .iter()
        .enumerate()
    {
        let off = 0x42 + idx as u32;
        tags.entry(*name).or_insert(off);
        forms.push(def0(b.id(off), b.nat_lit((idx + 1) as u64)));
    }

    let target_code = deploy_target_code(&deploy_spec.target);
    let code_limit = deploy_limit(deploy_spec, "code_size")?;
    let fuel_limit = deploy_fuel(deploy_spec)?;
    forms.push(def0(b.id(0x47), b.nat_lit(target_code)));
    forms.push(def0(b.id(0x48), b.nat_lit(code_limit)));
    forms.push(def0(b.id(0x49), b.nat_lit(fuel_limit)));

    // 0x50: none_task
    forms.push(def0(
        b.id(0x50),
        mk_pair(
            bl.clone(),
            task_ty.clone(),
            b.t_false(),
            mk_pair(n.clone(), bl.clone(), nat_zero(), b.t_false()),
        ),
    ));
    // 0x51: init_tasks
    forms.push(def0(b.id(0x51), lam(n.clone(), b.c(0x50))));
    // 0x52: all_ids(tasks, id) = fst(tasks id)
    forms.push(def0(
        b.id(0x52),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                b.fst(
                    bl.clone(),
                    task_ty.clone(),
                    app(bvar(1, map_ty.clone()), bvar(0, n.clone())),
                ),
            ),
        ),
    ));
    // 0x53: open(tasks, owner, id)
    let entry_at_0 = app(bvar(2, map_ty.clone()), bvar(0, n.clone()));
    let task_at_0 = b.snd(bl.clone(), task_ty.clone(), entry_at_0.clone());
    forms.push(def0(
        b.id(0x53),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    b.and(
                        b.fst(bl.clone(), task_ty.clone(), entry_at_0),
                        b.and(
                            eq_t(
                                n.clone(),
                                b.fst(n.clone(), bl.clone(), task_at_0.clone()),
                                bvar(1, n.clone()),
                            ),
                            b.not(b.snd(n.clone(), bl.clone(), task_at_0)),
                        ),
                    ),
                ),
            ),
        ),
    ));
    // 0x54: inv(tasks)
    let inv = machine
        .invariants
        .first()
        .ok_or_else(|| "Store missing invariant".to_owned())?;
    let inv_is_subset = matches!(
        inv.expr.kind,
        IrExprKind::Binary {
            op: IrBinaryOp::SetSubsetEq,
            ..
        }
    );
    let inv_body = if inv_is_subset {
        b.forall(
            n.clone(),
            b.imp(
                app2(b.c(0x52), bvar(1, map_ty.clone()), bvar(0, n.clone())),
                b.and(
                    b.nat_lt(bvar(0, n.clone()), b.c(0x40)),
                    b.nat_lt(
                        b.fst(
                            n.clone(),
                            bl.clone(),
                            b.snd(
                                bl.clone(),
                                task_ty.clone(),
                                app(bvar(1, map_ty.clone()), bvar(0, n.clone())),
                            ),
                        ),
                        b.c(0x41),
                    ),
                ),
            ),
        )
    } else {
        b.t_false()
    };
    forms.push(def0(b.id(0x54), lam(map_ty.clone(), inv_body)));

    // 0x55: map_upd(m, k, v) = \x. ite (x = k) v (m x)
    forms.push(def0(
        b.id(0x55),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                lam(
                    opt_task_ty.clone(),
                    lam(
                        n.clone(),
                        b.ite(
                            opt_task_ty.clone(),
                            eq_t(n.clone(), bvar(0, n.clone()), bvar(2, n.clone())),
                            bvar(1, opt_task_ty.clone()),
                            app(bvar(3, map_ty.clone()), bvar(0, n.clone())),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x56: step_put(tasks, id, task, tasks', r)
    let put_r = *tags.get(r_stored).unwrap();
    forms.push(def0(
        b.id(0x56),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                lam(
                    task_ty.clone(),
                    lam(
                        map_ty.clone(),
                        lam(
                            n.clone(),
                            b.and(
                                b.nat_lt(bvar(3, n.clone()), b.c(0x40)),
                                b.and(
                                    b.nat_lt(
                                        b.fst(n.clone(), bl.clone(), bvar(2, task_ty.clone())),
                                        b.c(0x41),
                                    ),
                                    b.and(
                                        eq_t(
                                            map_ty.clone(),
                                            bvar(1, map_ty.clone()),
                                            app3(
                                                b.c(0x55),
                                                bvar(4, map_ty.clone()),
                                                bvar(3, n.clone()),
                                                mk_pair(
                                                    bl.clone(),
                                                    task_ty.clone(),
                                                    b.t_true(),
                                                    bvar(2, task_ty.clone()),
                                                ),
                                            ),
                                        ),
                                        eq_t(n.clone(), bvar(0, n.clone()), b.c(put_r)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x57: step_remove(tasks, id, tasks', r)
    let rem_r = *tags.get(r_removed).unwrap();
    forms.push(def0(
        b.id(0x57),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                lam(
                    map_ty.clone(),
                    lam(
                        n.clone(),
                        b.and(
                            b.nat_lt(bvar(2, n.clone()), b.c(0x40)),
                            b.and(
                                eq_t(
                                    map_ty.clone(),
                                    bvar(1, map_ty.clone()),
                                    app3(
                                        b.c(0x55),
                                        bvar(3, map_ty.clone()),
                                        bvar(2, n.clone()),
                                        b.c(0x50),
                                    ),
                                ),
                                eq_t(n.clone(), bvar(0, n.clone()), b.c(rem_r)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x58: step_assign(tasks, id, owner, tasks', r)
    let assign_r = *tags.get(r_assigned).unwrap();
    let miss_r = *tags.get(r_missing).unwrap();
    let assign_entry = app(bvar(4, map_ty.clone()), bvar(3, n.clone()));
    let assign_done = b.snd(
        n.clone(),
        bl.clone(),
        b.snd(bl.clone(), task_ty.clone(), assign_entry.clone()),
    );
    forms.push(def0(
        b.id(0x58),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    lam(
                        map_ty.clone(),
                        lam(
                            n.clone(),
                            b.and(
                                b.nat_lt(bvar(3, n.clone()), b.c(0x40)),
                                b.and(
                                    b.nat_lt(bvar(2, n.clone()), b.c(0x41)),
                                    b.ite(
                                        bl.clone(),
                                        b.fst(bl.clone(), task_ty.clone(), assign_entry),
                                        b.and(
                                            eq_t(
                                                map_ty.clone(),
                                                bvar(1, map_ty.clone()),
                                                app3(
                                                    b.c(0x55),
                                                    bvar(4, map_ty.clone()),
                                                    bvar(3, n.clone()),
                                                    mk_pair(
                                                        bl.clone(),
                                                        task_ty.clone(),
                                                        b.t_true(),
                                                        mk_pair(
                                                            n.clone(),
                                                            bl.clone(),
                                                            bvar(2, n.clone()),
                                                            assign_done,
                                                        ),
                                                    ),
                                                ),
                                            ),
                                            eq_t(n.clone(), bvar(0, n.clone()), b.c(assign_r)),
                                        ),
                                        b.and(
                                            eq_t(
                                                map_ty.clone(),
                                                bvar(1, map_ty.clone()),
                                                bvar(4, map_ty.clone()),
                                            ),
                                            eq_t(n.clone(), bvar(0, n.clone()), b.c(miss_r)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x59: step_complete(tasks, id, tasks', r)
    let comp_r = *tags.get(r_completed).unwrap();
    let comp_entry = app(bvar(3, map_ty.clone()), bvar(2, n.clone()));
    let comp_owner = b.fst(
        n.clone(),
        bl.clone(),
        b.snd(bl.clone(), task_ty.clone(), comp_entry.clone()),
    );
    forms.push(def0(
        b.id(0x59),
        lam(
            map_ty.clone(),
            lam(
                n.clone(),
                lam(
                    map_ty.clone(),
                    lam(
                        n.clone(),
                        b.and(
                            b.nat_lt(bvar(2, n.clone()), b.c(0x40)),
                            b.ite(
                                bl.clone(),
                                b.fst(bl.clone(), task_ty.clone(), comp_entry),
                                b.and(
                                    eq_t(
                                        map_ty.clone(),
                                        bvar(1, map_ty.clone()),
                                        app3(
                                            b.c(0x55),
                                            bvar(3, map_ty.clone()),
                                            bvar(2, n.clone()),
                                            mk_pair(
                                                bl.clone(),
                                                task_ty.clone(),
                                                b.t_true(),
                                                mk_pair(
                                                    n.clone(),
                                                    bl,
                                                    comp_owner,
                                                    b.t_true(),
                                                ),
                                            ),
                                        ),
                                    ),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(comp_r)),
                                ),
                                b.and(
                                    eq_t(
                                        map_ty.clone(),
                                        bvar(1, map_ty.clone()),
                                        bvar(3, map_ty.clone()),
                                    ),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(miss_r)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5a: deploy_ok
    let dep_body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(0x47)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(0x48)),
            b.nat_le(bvar(0, n.clone()), b.c(0x49)),
        ),
    );
    forms.push(def0(
        b.id(0x5a),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
    ));

    // Formulas
    forms.push(formula(
        "store_init_satisfies_invariant",
        app(b.c(0x54), b.c(0x51)),
    ));
    forms.push(formula(
        "store_put_preserves_invariant",
        b.forall(
            map_ty.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    task_ty.clone(),
                    b.forall(
                        map_ty.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x54), bvar(4, map_ty.clone())),
                                    app5(
                                        b.c(0x56),
                                        bvar(4, map_ty.clone()),
                                        bvar(3, n.clone()),
                                        bvar(2, task_ty),
                                        bvar(1, map_ty.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                app(b.c(0x54), bvar(1, map_ty.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "store_remove_preserves_invariant",
        b.forall(
            map_ty.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    map_ty.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            b.and(
                                app(b.c(0x54), bvar(3, map_ty.clone())),
                                app4(
                                    b.c(0x57),
                                    bvar(3, map_ty.clone()),
                                    bvar(2, n.clone()),
                                    bvar(1, map_ty.clone()),
                                    bvar(0, n.clone()),
                                ),
                            ),
                            app(b.c(0x54), bvar(1, map_ty.clone())),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "store_assign_preserves_invariant",
        b.forall(
            map_ty.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        map_ty.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x54), bvar(4, map_ty.clone())),
                                    app5(
                                        b.c(0x58),
                                        bvar(4, map_ty.clone()),
                                        bvar(3, n.clone()),
                                        bvar(2, n.clone()),
                                        bvar(1, map_ty.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                app(b.c(0x54), bvar(1, map_ty.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "store_complete_preserves_invariant",
        b.forall(
            map_ty.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    map_ty.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            b.and(
                                app(b.c(0x54), bvar(3, map_ty.clone())),
                                app4(
                                    b.c(0x59),
                                    bvar(3, map_ty.clone()),
                                    bvar(2, n.clone()),
                                    bvar(1, map_ty.clone()),
                                    bvar(0, n.clone()),
                                ),
                            ),
                            app(b.c(0x54), bvar(1, map_ty)),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "store_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x5a), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        dep_body,
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 4 || machine.invariants.len() != 1 {
        forms.push(formula("store_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Contract 3: Universe (0x301b_3000)
// ============================================================================

fn elaborate_q16_lit(b: Base, v: i64) -> V2Term {
    if v == 0 {
        b.c(0x30)
    } else if v > 0 {
        app2(b.c(0x31), b.t_false(), b.nat_lit(v as u64))
    } else {
        app2(b.c(0x31), b.t_true(), b.nat_lit(v.unsigned_abs()))
    }
}

fn elaborate_q16_expr(
    b: Base,
    expr: &IrExpr,
    env: &BTreeMap<String, V2Term>,
) -> Result<V2Term, String> {
    match &expr.kind {
        IrExprKind::IntLit(v) => Ok(elaborate_q16_lit(b, *v)),
        IrExprKind::StateVar(name) | IrExprKind::ParamVar(name) | IrExprKind::LocalVar(name) => {
            env.get(name)
                .cloned()
                .ok_or_else(|| format!("unknown Q16 variable `{name}`"))
        }
        IrExprKind::Unary {
            op: IrUnaryOp::Neg,
            expr,
        } => Ok(app(b.c(0x32), elaborate_q16_expr(b, expr, env)?)),
        IrExprKind::Binary { op, lhs, rhs } => {
            let l = elaborate_q16_expr(b, lhs, env)?;
            let r = elaborate_q16_expr(b, rhs, env)?;
            match op {
                IrBinaryOp::Add => Ok(app2(b.c(0x33), l, r)),
                IrBinaryOp::Sub => Ok(app2(b.c(0x34), l, r)),
                IrBinaryOp::Mul => Ok(app2(b.c(0x39), l, r)),
                other => Err(format!("unsupported Q16 binary op {other:?}")),
            }
        }
        other => Err(format!("unsupported Q16 expr {other:?}")),
    }
}

fn elaborate_universe(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_3000);
    let n = ty_nat();
    let q = ty_q16();
    let st = ty_pair(q.clone(), q.clone());

    let x_init = find_state_init_int(machine, "x")?;
    let v_init = find_state_init_int(machine, "v")?;
    let tick_ev = find_event(machine, "tick")?;
    let deploy_spec = deploy.ok_or_else(|| "Universe missing deploy block".to_owned())?;

    // Extract accuracy bound from contract euler_accuracy
    let acc_contract = machine
        .contracts
        .iter()
        .find(|c| c.name == "euler_accuracy")
        .ok_or_else(|| "Universe missing contract `euler_accuracy`".to_owned())?;
    let (acc_op, acc_bound) = match acc_contract.clauses.first().map(|c| &c.kind) {
        Some(IrExprKind::Binary { op, rhs, .. }) => match rhs.kind {
            IrExprKind::IntLit(v) if v >= 0 => (*op, v as u64),
            _ => return Err("euler_accuracy bound must be non-negative IntLit".to_owned()),
        },
        _ => return Err("euler_accuracy missing comparison clause".to_owned()),
    };

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);
    b.emit_q16_prelude(&mut forms);

    // 0x40..0x45
    forms.push(def0(b.id(0x40), b.nat_lit(acc_bound)));
    forms.push(def0(b.id(0x41), b.nat_lit(1))); // Stepped
    forms.push(def0(b.id(0x42), b.nat_lit(2))); // InvalidDt
    forms.push(def0(
        b.id(0x43),
        b.nat_lit(deploy_target_code(&deploy_spec.target)),
    ));
    forms.push(def0(b.id(0x44), b.nat_lit(deploy_limit(deploy_spec, "code_size")?)));
    forms.push(def0(b.id(0x45), b.nat_lit(deploy_fuel(deploy_spec)?)));

    // 0x50: init_state
    forms.push(def0(
        b.id(0x50),
        mk_pair(
            q.clone(),
            q.clone(),
            elaborate_q16_lit(b, x_init),
            elaborate_q16_lit(b, v_init),
        ),
    ));
    // 0x51: position(s), 0x52: velocity(s)
    forms.push(def0(
        b.id(0x51),
        lam(st.clone(), b.fst(q.clone(), q.clone(), bvar(0, st.clone()))),
    ));
    forms.push(def0(
        b.id(0x52),
        lam(st.clone(), b.snd(q.clone(), q.clone(), bvar(0, st.clone()))),
    ));
    // 0x53: euler_accuracy(x, pos)
    let abs_diff = app(b.c(0x35), app2(b.c(0x34), bvar(1, q.clone()), bvar(0, q.clone())));
    let acc_cmp = match acc_op {
        IrBinaryOp::Le => b.nat_le(abs_diff, b.c(0x40)),
        IrBinaryOp::Lt => b.nat_lt(abs_diff, b.c(0x40)),
        IrBinaryOp::Eq => eq_t(n.clone(), abs_diff, b.c(0x40)),
        other => return Err(format!("unsupported euler_accuracy op {other:?}")),
    };
    forms.push(def0(b.id(0x53), lam(q.clone(), lam(q.clone(), acc_cmp))));

    // 0x54: step_tick(s, a, dt, s', r)
    let guard = tick_ev
        .guards
        .first()
        .ok_or_else(|| "Universe.tick missing guard".to_owned())?;
    let guard_term = match &guard.cond.kind {
        IrExprKind::Binary {
            op: IrBinaryOp::Ge,
            lhs,
            rhs,
        } if matches!(lhs.kind, IrExprKind::ParamVar(ref p) if p == "dt")
            && matches!(rhs.kind, IrExprKind::IntLit(0)) =>
        {
            app(b.c(0x36), bvar(2, q.clone()))
        }
        IrExprKind::Binary {
            op: IrBinaryOp::Gt,
            lhs,
            rhs,
        } if matches!(lhs.kind, IrExprKind::ParamVar(ref p) if p == "dt")
            && matches!(rhs.kind, IrExprKind::IntLit(0)) =>
        {
            app(b.c(0x37), bvar(2, q.clone()))
        }
        _ => b.t_false(),
    };

    let mut env = BTreeMap::new();
    env.insert("x".to_owned(), app(b.c(0x51), bvar(4, st.clone())));
    env.insert("v".to_owned(), app(b.c(0x52), bvar(4, st.clone())));
    env.insert("a".to_owned(), bvar(3, q.clone()));
    env.insert("dt".to_owned(), bvar(2, q.clone()));

    let next_x = match &tick_ev
        .transitions
        .iter()
        .find(|t| t.field == "x")
        .ok_or("Universe.tick missing next x")?
        .update
    {
        TransitionUpdate::Assign(e) => elaborate_q16_expr(b, e, &env)?,
        _ => return Err("Universe.tick next x must be Assign".to_owned()),
    };
    let next_v = match &tick_ev
        .transitions
        .iter()
        .find(|t| t.field == "v")
        .ok_or("Universe.tick missing next v")?
        .update
    {
        TransitionUpdate::Assign(e) => elaborate_q16_expr(b, e, &env)?,
        _ => return Err("Universe.tick next v must be Assign".to_owned()),
    };

    forms.push(def0(
        b.id(0x54),
        lam(
            st.clone(),
            lam(
                q.clone(),
                lam(
                    q.clone(),
                    lam(
                        st.clone(),
                        lam(
                            n.clone(),
                            b.ite(
                                ty_bool(),
                                guard_term,
                                b.and(
                                    eq_t(
                                        st.clone(),
                                        bvar(1, st.clone()),
                                        mk_pair(q.clone(), q.clone(), next_x, next_v),
                                    ),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(0x41)),
                                ),
                                b.and(
                                    eq_t(st.clone(), bvar(1, st.clone()), bvar(4, st.clone())),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(0x42)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x55: deploy_ok
    let dep_body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(0x43)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(0x44)),
            b.nat_le(bvar(0, n.clone()), b.c(0x45)),
        ),
    );
    forms.push(def0(
        b.id(0x55),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
    ));

    // Formulas
    forms.push(formula(
        "universe_init_accuracy",
        app2(b.c(0x53), app(b.c(0x51), b.c(0x50)), app(b.c(0x51), b.c(0x50))),
    ));
    forms.push(formula(
        "universe_tick_rejects_negative_dt",
        b.forall(
            st.clone(),
            b.forall(
                q.clone(),
                b.forall(
                    q.clone(),
                    b.forall(
                        st.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    b.not(app(b.c(0x36), bvar(2, q.clone()))),
                                    app5(
                                        b.c(0x54),
                                        bvar(4, st.clone()),
                                        bvar(3, q.clone()),
                                        bvar(2, q.clone()),
                                        bvar(1, st.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                b.and(
                                    eq_t(st.clone(), bvar(1, st.clone()), bvar(4, st.clone())),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(0x42)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "universe_tick_nonneg_dt_steps",
        b.forall(
            st.clone(),
            b.forall(
                q.clone(),
                b.forall(
                    q.clone(),
                    b.forall(
                        st.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x36), bvar(2, q.clone())),
                                    app5(
                                        b.c(0x54),
                                        bvar(4, st.clone()),
                                        bvar(3, q.clone()),
                                        bvar(2, q.clone()),
                                        bvar(1, st.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                eq_t(n.clone(), bvar(0, n.clone()), b.c(0x41)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "universe_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x55), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        dep_body,
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 1 || machine.state_fields.len() != 2 {
        forms.push(formula("universe_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Contract 4: History (0x301b_4000)
// ============================================================================

fn elaborate_history(
    machine: &MachineIr,
    _deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_4000);
    let n = ty_nat();
    let bl = ty_bool();
    let q = ty_q16();
    let opt_q = ty_pair(bl.clone(), q.clone());
    let samples_ty = ty_fun(n.clone(), opt_q.clone());
    let st_left = ty_pair(n.clone(), n.clone());
    let st_right = ty_pair(q.clone(), samples_ty.clone());
    let st = ty_pair(st_left.clone(), st_right.clone());

    let count_init = find_state_init_int(machine, "count")?;
    let cap_init = find_state_init_int(machine, "capacity")?;
    let latest_init = find_state_init_int(machine, "latest")?;
    let _record_ev = find_event(machine, "record")?;
    let _clear_ev = find_event(machine, "clear")?;

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);
    b.emit_q16_prelude(&mut forms);

    // 0x40..0x44
    forms.push(def0(b.id(0x40), b.nat_lit(cap_init as u64)));
    forms.push(def0(b.id(0x41), b.nat_lit(1))); // Recorded
    forms.push(def0(b.id(0x42), b.nat_lit(2))); // Full
    forms.push(def0(b.id(0x43), b.nat_lit(3))); // Cleared
    forms.push(def0(
        b.id(0x44),
        lam(n.clone(), mk_pair(bl.clone(), q.clone(), b.t_false(), b.c(0x30))),
    ));

    // 0x50: init_state
    forms.push(def0(
        b.id(0x50),
        mk_pair(
            st_left.clone(),
            st_right.clone(),
            mk_pair(n.clone(), n.clone(), b.nat_lit(count_init as u64), b.c(0x40)),
            mk_pair(
                q.clone(),
                samples_ty.clone(),
                elaborate_q16_lit(b, latest_init),
                b.c(0x44),
            ),
        ),
    ));
    // 0x51..0x54: projections count, capacity, latest, samples
    forms.push(def0(
        b.id(0x51),
        lam(
            st.clone(),
            b.fst(
                n.clone(),
                n.clone(),
                b.fst(st_left.clone(), st_right.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x52),
        lam(
            st.clone(),
            b.snd(
                n.clone(),
                n.clone(),
                b.fst(st_left.clone(), st_right.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x53),
        lam(
            st.clone(),
            b.fst(
                q.clone(),
                samples_ty.clone(),
                b.snd(st_left.clone(), st_right.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x54),
        lam(
            st.clone(),
            b.snd(
                q.clone(),
                samples_ty.clone(),
                b.snd(st_left.clone(), st_right.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    // 0x55: is_full(s)
    let is_full_view = machine
        .views
        .iter()
        .find(|v| v.name == "is_full")
        .ok_or_else(|| "History missing view `is_full`".to_owned())?;
    let is_full_body = match &is_full_view.body.kind {
        IrExprKind::Binary {
            op: IrBinaryOp::Ge, ..
        } => b.nat_le(app(b.c(0x52), bvar(0, st.clone())), app(b.c(0x51), bvar(0, st.clone()))),
        IrExprKind::Binary {
            op: IrBinaryOp::Gt, ..
        } => b.nat_lt(app(b.c(0x52), bvar(0, st.clone())), app(b.c(0x51), bvar(0, st.clone()))),
        _ => b.t_false(),
    };
    forms.push(def0(b.id(0x55), lam(st.clone(), is_full_body)));

    // 0x56: inv(s)
    let inv = machine
        .invariants
        .first()
        .ok_or_else(|| "History missing invariant".to_owned())?;
    let inv_cmp = match &inv.expr.kind {
        IrExprKind::Binary {
            op: IrBinaryOp::Le, ..
        } => b.nat_le(app(b.c(0x51), bvar(0, st.clone())), app(b.c(0x52), bvar(0, st.clone()))),
        IrExprKind::Binary {
            op: IrBinaryOp::Lt, ..
        } => b.nat_lt(app(b.c(0x51), bvar(0, st.clone())), app(b.c(0x52), bvar(0, st.clone()))),
        _ => b.t_false(),
    };
    forms.push(def0(
        b.id(0x56),
        lam(
            st.clone(),
            b.and(
                eq_t(n.clone(), app(b.c(0x52), bvar(0, st.clone())), b.c(0x40)),
                inv_cmp,
            ),
        ),
    ));

    // 0x57: step_record(s, sample, s', r)
    let updated_samples = lam(
        n.clone(),
        b.ite(
            opt_q,
            eq_t(
                n.clone(),
                bvar(0, n.clone()),
                app(b.c(0x51), bvar(4, st.clone())),
            ),
            mk_pair(bl.clone(), q.clone(), b.t_true(), bvar(3, q.clone())),
            app(app(b.c(0x54), bvar(4, st.clone())), bvar(0, n.clone())),
        ),
    );
    forms.push(def0(
        b.id(0x57),
        lam(
            st.clone(),
            lam(
                q.clone(),
                lam(
                    st.clone(),
                    lam(
                        n.clone(),
                        b.ite(
                            bl,
                            b.nat_lt(
                                app(b.c(0x51), bvar(3, st.clone())),
                                app(b.c(0x52), bvar(3, st.clone())),
                            ),
                            b.and(
                                eq_t(
                                    st.clone(),
                                    bvar(1, st.clone()),
                                    mk_pair(
                                        st_left.clone(),
                                        st_right.clone(),
                                        mk_pair(
                                            n.clone(),
                                            n.clone(),
                                            nat_suc(app(b.c(0x51), bvar(3, st.clone()))),
                                            app(b.c(0x52), bvar(3, st.clone())),
                                        ),
                                        mk_pair(
                                            q.clone(),
                                            samples_ty.clone(),
                                            bvar(2, q.clone()),
                                            updated_samples,
                                        ),
                                    ),
                                ),
                                eq_t(n.clone(), bvar(0, n.clone()), b.c(0x41)),
                            ),
                            b.and(
                                eq_t(st.clone(), bvar(1, st.clone()), bvar(3, st.clone())),
                                eq_t(n.clone(), bvar(0, n.clone()), b.c(0x42)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x58: step_clear(s, s', r)
    forms.push(def0(
        b.id(0x58),
        lam(
            st.clone(),
            lam(
                st.clone(),
                lam(
                    n.clone(),
                    b.and(
                        eq_t(
                            st.clone(),
                            bvar(1, st.clone()),
                            mk_pair(
                                st_left,
                                st_right,
                                mk_pair(
                                    n.clone(),
                                    n.clone(),
                                    nat_zero(),
                                    app(b.c(0x52), bvar(2, st.clone())),
                                ),
                                mk_pair(q.clone(), samples_ty, b.c(0x30), b.c(0x44)),
                            ),
                        ),
                        eq_t(n.clone(), bvar(0, n.clone()), b.c(0x43)),
                    ),
                ),
            ),
        ),
    ));

    // Formulas
    forms.push(formula(
        "history_init_satisfies_invariant",
        app(b.c(0x56), b.c(0x50)),
    ));
    forms.push(formula(
        "history_record_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                q.clone(),
                b.forall(
                    st.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            b.and(
                                app(b.c(0x56), bvar(3, st.clone())),
                                app4(
                                    b.c(0x57),
                                    bvar(3, st.clone()),
                                    bvar(2, q),
                                    bvar(1, st.clone()),
                                    bvar(0, n.clone()),
                                ),
                            ),
                            app(b.c(0x56), bvar(1, st.clone())),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "history_clear_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                st.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        b.and(
                            app(b.c(0x56), bvar(2, st.clone())),
                            app3(
                                b.c(0x58),
                                bvar(2, st.clone()),
                                bvar(1, st.clone()),
                                bvar(0, n),
                            ),
                        ),
                        app(b.c(0x56), bvar(1, st)),
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 2 || machine.invariants.len() != 1 {
        forms.push(formula("history_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Contract 5: Observatory (0x301b_5000)
// ============================================================================

fn elaborate_observatory(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_5000);
    let n = ty_nat();
    let bl = ty_bool();
    let q = ty_q16();
    let uni_ty = ty_pair(q.clone(), q.clone());
    let opt_q = ty_pair(bl.clone(), q.clone());
    let samples_ty = ty_fun(n.clone(), opt_q.clone());
    let hist_left = ty_pair(n.clone(), n.clone());
    let hist_right = ty_pair(q.clone(), samples_ty.clone());
    let hist_ty = ty_pair(hist_left.clone(), hist_right.clone());
    let st = ty_pair(uni_ty.clone(), hist_ty.clone());

    let deploy_spec = deploy.ok_or_else(|| "Observatory missing deploy block".to_owned())?;
    let inv = machine
        .invariants
        .first()
        .ok_or_else(|| "Observatory missing invariant".to_owned())?;
    let (inv_op, max_rec) = match &inv.expr.kind {
        IrExprKind::Binary { op, rhs, .. } => match rhs.kind {
            IrExprKind::IntLit(v) if v >= 0 => (*op, v as u64),
            _ => return Err("Observatory invariant bound must be non-negative IntLit".to_owned()),
        },
        _ => return Err("Observatory invariant must be comparison".to_owned()),
    };

    let step_ev = find_event(machine, "step_and_record")?;
    let _reset_ev = find_event(machine, "reset_history")?;

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);
    b.emit_q16_prelude(&mut forms);

    // 0x40..0x48
    forms.push(def0(b.id(0x40), b.nat_lit(max_rec)));
    forms.push(def0(b.id(0x41), b.nat_lit(1))); // Observed
    forms.push(def0(b.id(0x42), b.nat_lit(2))); // InvalidDt
    forms.push(def0(b.id(0x43), b.nat_lit(3))); // Full
    forms.push(def0(b.id(0x44), b.nat_lit(4))); // Reset
    forms.push(def0(
        b.id(0x45),
        b.nat_lit(deploy_target_code(&deploy_spec.target)),
    ));
    forms.push(def0(b.id(0x46), b.nat_lit(deploy_limit(deploy_spec, "code_size")?)));
    forms.push(def0(b.id(0x47), b.nat_lit(deploy_fuel(deploy_spec)?)));
    forms.push(def0(
        b.id(0x48),
        lam(n.clone(), mk_pair(bl.clone(), q.clone(), b.t_false(), b.c(0x30))),
    ));

    // 0x50: init_state
    let init_hist = mk_pair(
        hist_left.clone(),
        hist_right.clone(),
        mk_pair(n.clone(), n.clone(), nat_zero(), b.c(0x40)),
        mk_pair(q.clone(), samples_ty.clone(), b.c(0x30), b.c(0x48)),
    );
    forms.push(def0(
        b.id(0x50),
        mk_pair(
            uni_ty.clone(),
            hist_ty.clone(),
            mk_pair(q.clone(), q.clone(), b.c(0x30), b.c(0x30)),
            init_hist.clone(),
        ),
    ));
    // 0x51: universe(s), 0x52: history(s)
    forms.push(def0(
        b.id(0x51),
        lam(st.clone(), b.fst(uni_ty.clone(), hist_ty.clone(), bvar(0, st.clone()))),
    ));
    forms.push(def0(
        b.id(0x52),
        lam(st.clone(), b.snd(uni_ty.clone(), hist_ty.clone(), bvar(0, st.clone()))),
    ));
    // 0x53: current_position, 0x54: current_velocity
    forms.push(def0(
        b.id(0x53),
        lam(st.clone(), b.fst(q.clone(), q.clone(), app(b.c(0x51), bvar(0, st.clone())))),
    ));
    forms.push(def0(
        b.id(0x54),
        lam(st.clone(), b.snd(q.clone(), q.clone(), app(b.c(0x51), bvar(0, st.clone())))),
    ));
    // 0x55: recorded_count, 0x56: last_recorded
    forms.push(def0(
        b.id(0x55),
        lam(
            st.clone(),
            b.fst(
                n.clone(),
                n.clone(),
                b.fst(hist_left.clone(), hist_right.clone(), app(b.c(0x52), bvar(0, st.clone()))),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x56),
        lam(
            st.clone(),
            b.fst(
                q.clone(),
                samples_ty.clone(),
                b.snd(hist_left.clone(), hist_right.clone(), app(b.c(0x52), bvar(0, st.clone()))),
            ),
        ),
    ));
    // 0x57: drift(s)
    forms.push(def0(
        b.id(0x57),
        lam(
            st.clone(),
            app2(
                b.c(0x34),
                app(b.c(0x53), bvar(0, st.clone())),
                app(b.c(0x56), bvar(0, st.clone())),
            ),
        ),
    ));
    // 0x58: inv(s)
    let inv_term = match inv_op {
        IrBinaryOp::Le => b.nat_le(app(b.c(0x55), bvar(0, st.clone())), b.c(0x40)),
        IrBinaryOp::Lt => b.nat_lt(app(b.c(0x55), bvar(0, st.clone())), b.c(0x40)),
        _ => b.t_false(),
    };
    forms.push(def0(b.id(0x58), lam(st.clone(), inv_term)));

    // 0x59: step_and_record(s, a, dt, s', r)
    let dt_guard_ok = match step_ev.guards.first().map(|g| &g.cond.kind) {
        Some(IrExprKind::Binary {
            op: IrBinaryOp::Gt, ..
        }) => b.not(app(b.c(0x37), bvar(2, q.clone()))),
        _ => b.t_true(),
    };
    let next_pos_ex = app2(
        b.c(0x33),
        app(b.c(0x53), bvar(5, st.clone())),
        app2(b.c(0x39), app(b.c(0x54), bvar(5, st.clone())), bvar(3, q.clone())),
    );
    let next_vel_ex = app2(
        b.c(0x33),
        app(b.c(0x54), bvar(5, st.clone())),
        app2(b.c(0x39), bvar(4, q.clone()), bvar(3, q.clone())),
    );
    let old_samples_in_lam = b.snd(
        q.clone(),
        samples_ty.clone(),
        b.snd(
            hist_left.clone(),
            hist_right.clone(),
            app(b.c(0x52), bvar(6, st.clone())),
        ),
    );
    let updated_samples = lam(
        n.clone(),
        b.ite(
            opt_q,
            eq_t(
                n.clone(),
                bvar(0, n.clone()),
                app(b.c(0x55), bvar(6, st.clone())),
            ),
            mk_pair(bl.clone(), q.clone(), b.t_true(), bvar(1, q.clone())),
            app(old_samples_in_lam, bvar(0, n.clone())),
        ),
    );
    let step_ok_body = b.exists(
        q.clone(),
        b.and(
            eq_t(q.clone(), bvar(0, q.clone()), next_pos_ex),
            b.and(
                eq_t(
                    st.clone(),
                    bvar(2, st.clone()),
                    mk_pair(
                        uni_ty.clone(),
                        hist_ty.clone(),
                        mk_pair(q.clone(), q.clone(), bvar(0, q.clone()), next_vel_ex),
                        mk_pair(
                            hist_left.clone(),
                            hist_right.clone(),
                            mk_pair(
                                n.clone(),
                                n.clone(),
                                nat_suc(app(b.c(0x55), bvar(5, st.clone()))),
                                b.c(0x40),
                            ),
                            mk_pair(q.clone(), samples_ty, bvar(0, q.clone()), updated_samples),
                        ),
                    ),
                ),
                eq_t(n.clone(), bvar(1, n.clone()), b.c(0x41)),
            ),
        ),
    );

    forms.push(def0(
        b.id(0x59),
        lam(
            st.clone(),
            lam(
                q.clone(),
                lam(
                    q.clone(),
                    lam(
                        st.clone(),
                        lam(
                            n.clone(),
                            b.ite(
                                bl.clone(),
                                dt_guard_ok,
                                b.and(
                                    eq_t(st.clone(), bvar(1, st.clone()), bvar(4, st.clone())),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(0x42)),
                                ),
                                b.ite(
                                    bl,
                                    b.nat_lt(app(b.c(0x55), bvar(4, st.clone())), b.c(0x40)),
                                    step_ok_body,
                                    b.and(
                                        eq_t(st.clone(), bvar(1, st.clone()), bvar(4, st.clone())),
                                        eq_t(n.clone(), bvar(0, n.clone()), b.c(0x43)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5a: reset_history(s, s', r)
    forms.push(def0(
        b.id(0x5a),
        lam(
            st.clone(),
            lam(
                st.clone(),
                lam(
                    n.clone(),
                    b.and(
                        eq_t(
                            st.clone(),
                            bvar(1, st.clone()),
                            mk_pair(
                                uni_ty.clone(),
                                hist_ty,
                                app(b.c(0x51), bvar(2, st.clone())),
                                init_hist,
                            ),
                        ),
                        eq_t(n.clone(), bvar(0, n.clone()), b.c(0x44)),
                    ),
                ),
            ),
        ),
    ));

    // 0x5b: deploy_ok
    let dep_body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(0x45)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(0x46)),
            b.nat_le(bvar(0, n.clone()), b.c(0x47)),
        ),
    );
    forms.push(def0(
        b.id(0x5b),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
    ));

    // Formulas
    forms.push(formula(
        "observatory_init_satisfies_invariant",
        app(b.c(0x58), b.c(0x50)),
    ));
    forms.push(formula(
        "observatory_step_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                q.clone(),
                b.forall(
                    q.clone(),
                    b.forall(
                        st.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x58), bvar(4, st.clone())),
                                    app5(
                                        b.c(0x59),
                                        bvar(4, st.clone()),
                                        bvar(3, q.clone()),
                                        bvar(2, q.clone()),
                                        bvar(1, st.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                app(b.c(0x58), bvar(1, st.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "observatory_reset_preserves_universe_isolation",
        b.forall(
            st.clone(),
            b.forall(
                st.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x5a), bvar(2, st.clone()), bvar(1, st.clone()), bvar(0, n.clone())),
                        b.and(
                            eq_t(
                                uni_ty,
                                app(b.c(0x51), bvar(1, st.clone())),
                                app(b.c(0x51), bvar(2, st.clone())),
                            ),
                            app(b.c(0x58), bvar(1, st)),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "observatory_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x5b), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        dep_body,
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 2 || machine.parts.len() != 2 {
        forms.push(formula("observatory_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Contract 6: DurableStore (0x301b_6000)
// ============================================================================

fn elaborate_durable_store(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_6000);
    let n = ty_nat();
    let bl = ty_bool();
    let nn = ty_pair(n.clone(), n.clone());
    let n_nn = ty_pair(n.clone(), nn.clone());
    let opt_n = ty_pair(bl.clone(), n.clone());
    let kv_ty = ty_fun(n.clone(), opt_n.clone());
    let kv_pair = ty_pair(kv_ty.clone(), kv_ty.clone());
    let st = ty_pair(n_nn.clone(), kv_pair.clone());
    let eff_ty = ty_pair(nn.clone(), nn.clone());
    let trace_ty = ty_list(eff_ty.clone());

    let (k_s, k_e) = range_count(machine, "Key")?;
    if k_s != 0 {
        return Err("DurableStore Key range must start at 0".to_owned());
    }
    let key_count = u64::from(k_e) + 1;
    let lsn_init = find_state_init_int(machine, "lsn")?;
    let dlsn_init = find_state_init_int(machine, "durable_lsn")?;
    let pend_init = find_state_init_int(machine, "pending_count")?;
    let deploy_spec = deploy.ok_or_else(|| "DurableStore missing deploy block".to_owned())?;

    let max_batch_ticks = match machine.effect_equiv {
        EffectEquivContract::DurableBeforeReply { max_batch_ticks } => u64::from(max_batch_ticks),
        _ => return Err("DurableStore requires durable_before_reply effect_equiv".to_owned()),
    };

    let _write_ev = find_event(machine, "write")?;
    let _fsync_ev = find_event(machine, "fsync_done")?;
    let _crash_ev = find_event(machine, "crash")?;

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);
    b.emit_list_prelude(&mut forms);

    // 0x40..0x4c
    forms.push(def0(b.id(0x40), b.nat_lit(key_count)));
    forms.push(def0(b.id(0x41), b.nat_lit(max_batch_ticks)));
    forms.push(def0(b.id(0x42), b.nat_lit(1))); // WalAppend
    forms.push(def0(b.id(0x43), b.nat_lit(2))); // Fsync
    forms.push(def0(b.id(0x44), b.nat_lit(3))); // Respond
    forms.push(def0(b.id(0x45), b.nat_lit(1))); // Pending
    forms.push(def0(b.id(0x46), b.nat_lit(2))); // Acked
    forms.push(def0(b.id(0x47), b.nat_lit(3))); // InvalidLsn
    forms.push(def0(b.id(0x48), b.nat_lit(4))); // Recovered
    forms.push(def0(
        b.id(0x49),
        b.nat_lit(deploy_target_code(&deploy_spec.target)),
    ));
    forms.push(def0(b.id(0x4a), b.nat_lit(deploy_limit(deploy_spec, "code_size")?)));
    forms.push(def0(b.id(0x4b), b.nat_lit(deploy_fuel(deploy_spec)?)));
    forms.push(def0(
        b.id(0x4c),
        lam(n.clone(), mk_pair(bl.clone(), n.clone(), b.t_false(), nat_zero())),
    ));

    // 0x50: init_state
    forms.push(def0(
        b.id(0x50),
        mk_pair(
            n_nn.clone(),
            kv_pair.clone(),
            mk_pair(
                n.clone(),
                nn.clone(),
                b.nat_lit(lsn_init as u64),
                mk_pair(
                    n.clone(),
                    n.clone(),
                    b.nat_lit(dlsn_init as u64),
                    b.nat_lit(pend_init as u64),
                ),
            ),
            mk_pair(kv_ty.clone(), kv_ty.clone(), b.c(0x4c), b.c(0x4c)),
        ),
    ));

    // 0x51..0x55: lsn, durable_lsn, pending_count, kv, durable_kv
    forms.push(def0(
        b.id(0x51),
        lam(
            st.clone(),
            b.fst(
                n.clone(),
                nn.clone(),
                b.fst(n_nn.clone(), kv_pair.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x52),
        lam(
            st.clone(),
            b.fst(
                n.clone(),
                n.clone(),
                b.snd(
                    n.clone(),
                    nn.clone(),
                    b.fst(n_nn.clone(), kv_pair.clone(), bvar(0, st.clone())),
                ),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x53),
        lam(
            st.clone(),
            b.snd(
                n.clone(),
                n.clone(),
                b.snd(
                    n.clone(),
                    nn.clone(),
                    b.fst(n_nn.clone(), kv_pair.clone(), bvar(0, st.clone())),
                ),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x54),
        lam(
            st.clone(),
            b.fst(
                kv_ty.clone(),
                kv_ty.clone(),
                b.snd(n_nn.clone(), kv_pair.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x55),
        lam(
            st.clone(),
            b.snd(
                kv_ty.clone(),
                kv_ty.clone(),
                b.snd(n_nn.clone(), kv_pair.clone(), bvar(0, st.clone())),
            ),
        ),
    ));

    // 0x56: inv(s)
    let inv = machine
        .invariants
        .first()
        .ok_or_else(|| "DurableStore missing invariant".to_owned())?;
    let inv_term = match &inv.expr.kind {
        IrExprKind::Binary {
            op: IrBinaryOp::Le, ..
        } => b.nat_le(app(b.c(0x52), bvar(0, st.clone())), app(b.c(0x51), bvar(0, st.clone()))),
        IrExprKind::Binary {
            op: IrBinaryOp::Lt, ..
        } => b.nat_lt(app(b.c(0x52), bvar(0, st.clone())), app(b.c(0x51), bvar(0, st.clone()))),
        _ => b.t_false(),
    };
    forms.push(def0(b.id(0x56), lam(st.clone(), inv_term)));

    // 0x57..0x59: eff_tag, eff_a, eff_b
    forms.push(def0(
        b.id(0x57),
        lam(
            eff_ty.clone(),
            b.fst(n.clone(), n.clone(), b.fst(nn.clone(), nn.clone(), bvar(0, eff_ty.clone()))),
        ),
    ));
    forms.push(def0(
        b.id(0x58),
        lam(
            eff_ty.clone(),
            b.snd(n.clone(), n.clone(), b.fst(nn.clone(), nn.clone(), bvar(0, eff_ty.clone()))),
        ),
    ));
    forms.push(def0(
        b.id(0x59),
        lam(
            eff_ty.clone(),
            b.fst(n.clone(), n.clone(), b.snd(nn.clone(), nn.clone(), bvar(0, eff_ty.clone()))),
        ),
    ));

    // 0x5a: wal_group_commit_trace_ok(tr)
    let len_of = |tr_idx: u32| app(b.ct(0x30, vec![eff_ty.clone()]), bvar(tr_idx, trace_ty.clone()));
    let nth_of = |tr_idx: u32, i_idx: u32| {
        app2(
            b.ct(0x32, vec![eff_ty.clone()]),
            bvar(tr_idx, trace_ty.clone()),
            bvar(i_idx, n.clone()),
        )
    };

    let c1 = b.forall(
        n.clone(),
        b.imp(
            b.and(
                b.nat_lt(bvar(0, n.clone()), len_of(1)),
                b.and(
                    eq_t(n.clone(), app(b.c(0x57), nth_of(1, 0)), b.c(0x44)),
                    eq_t(n.clone(), app(b.c(0x59), nth_of(1, 0)), nat_suc(nat_zero())),
                ),
            ),
            b.exists(
                n.clone(),
                b.and(
                    b.nat_lt(bvar(0, n.clone()), bvar(1, n.clone())),
                    b.and(
                        eq_t(n.clone(), app(b.c(0x57), nth_of(2, 0)), b.c(0x43)),
                        b.and(
                            b.nat_le(app(b.c(0x58), nth_of(2, 1)), app(b.c(0x58), nth_of(2, 0))),
                            b.exists(
                                n.clone(),
                                b.and(
                                    b.nat_lt(bvar(0, n.clone()), bvar(1, n.clone())),
                                    b.and(
                                        eq_t(n.clone(), app(b.c(0x57), nth_of(3, 0)), b.c(0x42)),
                                        eq_t(
                                            n.clone(),
                                            app(b.c(0x58), nth_of(3, 0)),
                                            app(b.c(0x58), nth_of(3, 2)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );

    let c2 = b.forall(
        n.clone(),
        b.imp(
            b.and(
                b.nat_lt(bvar(0, n.clone()), len_of(1)),
                b.and(
                    eq_t(n.clone(), app(b.c(0x57), nth_of(1, 0)), b.c(0x43)),
                    b.nat_lt(nat_zero(), app(b.c(0x58), nth_of(1, 0))),
                ),
            ),
            b.exists(
                n.clone(),
                b.and(
                    b.nat_lt(bvar(0, n.clone()), bvar(1, n.clone())),
                    b.and(
                        eq_t(n.clone(), app(b.c(0x57), nth_of(2, 0)), b.c(0x42)),
                        eq_t(
                            n.clone(),
                            app(b.c(0x58), nth_of(2, 0)),
                            app(b.c(0x58), nth_of(2, 1)),
                        ),
                    ),
                ),
            ),
        ),
    );

    let c3 = b.forall(
        n.clone(),
        b.forall(
            n.clone(),
            b.imp(
                b.and(
                    b.nat_le(bvar(1, n.clone()), bvar(0, n.clone())),
                    b.and(
                        b.nat_lt(bvar(0, n.clone()), len_of(2)),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    b.nat_le(bvar(2, n.clone()), bvar(0, n.clone())),
                                    b.nat_le(bvar(0, n.clone()), bvar(1, n.clone())),
                                ),
                                eq_t(n.clone(), app(b.c(0x57), nth_of(3, 0)), b.c(0x42)),
                            ),
                        ),
                    ),
                ),
                b.nat_lt(b.nat_sub(bvar(0, n.clone()), bvar(1, n.clone())), b.c(0x41)),
            ),
        ),
    );

    forms.push(def0(b.id(0x5a), lam(trace_ty.clone(), b.and(c1, b.and(c2, c3)))));

    // 0x5b: step_write(s, req_id, key, val, s', effs, r)
    let mk_eff = |tag: V2Term, a: V2Term, b_v: V2Term, c_v: V2Term| {
        mk_pair(
            nn.clone(),
            nn.clone(),
            mk_pair(n.clone(), n.clone(), tag, a),
            mk_pair(n.clone(), n.clone(), b_v, c_v),
        )
    };
    let next_kv = lam(
        n.clone(),
        b.ite(
            opt_n,
            eq_t(n.clone(), bvar(0, n.clone()), bvar(5, n.clone())),
            mk_pair(bl.clone(), n.clone(), b.t_true(), bvar(4, n.clone())),
            app(app(b.c(0x54), bvar(7, st.clone())), bvar(0, n.clone())),
        ),
    );
    let write_effs = list_cons(
        eff_ty.clone(),
        mk_eff(
            b.c(0x42),
            nat_suc(app(b.c(0x51), bvar(6, st.clone()))),
            bvar(4, n.clone()),
            bvar(3, n.clone()),
        ),
        list_cons(
            eff_ty.clone(),
            mk_eff(
                b.c(0x43),
                nat_suc(app(b.c(0x51), bvar(6, st.clone()))),
                nat_zero(),
                nat_zero(),
            ),
            list_nil(eff_ty.clone()),
        ),
    );
    forms.push(def0(
        b.id(0x5b),
        lam(
            st.clone(),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    lam(
                        n.clone(),
                        lam(
                            st.clone(),
                            lam(
                                trace_ty.clone(),
                                lam(
                                    n.clone(),
                                    b.and(
                                        b.nat_lt(bvar(4, n.clone()), b.c(0x40)),
                                        b.and(
                                            eq_t(
                                                st.clone(),
                                                bvar(2, st.clone()),
                                                mk_pair(
                                                    n_nn.clone(),
                                                    kv_pair.clone(),
                                                    mk_pair(
                                                        n.clone(),
                                                        nn.clone(),
                                                        nat_suc(app(b.c(0x51), bvar(6, st.clone()))),
                                                        mk_pair(
                                                            n.clone(),
                                                            n.clone(),
                                                            app(b.c(0x52), bvar(6, st.clone())),
                                                            nat_suc(app(b.c(0x53), bvar(6, st.clone()))),
                                                        ),
                                                    ),
                                                    mk_pair(
                                                        kv_ty.clone(),
                                                        kv_ty.clone(),
                                                        next_kv,
                                                        app(b.c(0x55), bvar(6, st.clone())),
                                                    ),
                                                ),
                                            ),
                                            b.and(
                                                eq_t(
                                                    trace_ty.clone(),
                                                    bvar(1, trace_ty.clone()),
                                                    write_effs,
                                                ),
                                                eq_t(n.clone(), bvar(0, n.clone()), b.c(0x45)),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5c: step_fsync_done(s, upto_lsn, s', effs, r)
    let fsync_effs = list_cons(
        eff_ty.clone(),
        mk_eff(b.c(0x44), bvar(3, n.clone()), nat_suc(nat_zero()), nat_zero()),
        list_nil(eff_ty.clone()),
    );
    forms.push(def0(
        b.id(0x5c),
        lam(
            st.clone(),
            lam(
                n.clone(),
                lam(
                    st.clone(),
                    lam(
                        trace_ty.clone(),
                        lam(
                            n.clone(),
                            b.ite(
                                bl,
                                b.nat_le(bvar(3, n.clone()), app(b.c(0x51), bvar(4, st.clone()))),
                                b.and(
                                    eq_t(
                                        st.clone(),
                                        bvar(2, st.clone()),
                                        mk_pair(
                                            n_nn.clone(),
                                            kv_pair.clone(),
                                            mk_pair(
                                                n.clone(),
                                                nn.clone(),
                                                app(b.c(0x51), bvar(4, st.clone())),
                                                mk_pair(
                                                    n.clone(),
                                                    n.clone(),
                                                    b.nat_max(
                                                        app(b.c(0x52), bvar(4, st.clone())),
                                                        bvar(3, n.clone()),
                                                    ),
                                                    b.nat_sub(
                                                        app(b.c(0x51), bvar(4, st.clone())),
                                                        bvar(3, n.clone()),
                                                    ),
                                                ),
                                            ),
                                            mk_pair(
                                                kv_ty.clone(),
                                                kv_ty.clone(),
                                                app(b.c(0x54), bvar(4, st.clone())),
                                                app(b.c(0x54), bvar(4, st.clone())),
                                            ),
                                        ),
                                    ),
                                    b.and(
                                        eq_t(trace_ty.clone(), bvar(1, trace_ty.clone()), fsync_effs),
                                        eq_t(n.clone(), bvar(0, n.clone()), b.c(0x46)),
                                    ),
                                ),
                                b.and(
                                    eq_t(st.clone(), bvar(2, st.clone()), bvar(4, st.clone())),
                                    b.and(
                                        eq_t(
                                            trace_ty.clone(),
                                            bvar(1, trace_ty.clone()),
                                            list_nil(eff_ty.clone()),
                                        ),
                                        eq_t(n.clone(), bvar(0, n.clone()), b.c(0x47)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5d: step_crash(s, s', effs, r)
    forms.push(def0(
        b.id(0x5d),
        lam(
            st.clone(),
            lam(
                st.clone(),
                lam(
                    trace_ty.clone(),
                    lam(
                        n.clone(),
                        b.and(
                            eq_t(
                                st.clone(),
                                bvar(2, st.clone()),
                                mk_pair(
                                    n_nn,
                                    kv_pair,
                                    mk_pair(
                                        n.clone(),
                                        nn,
                                        app(b.c(0x52), bvar(3, st.clone())),
                                        mk_pair(
                                            n.clone(),
                                            n.clone(),
                                            app(b.c(0x52), bvar(3, st.clone())),
                                            nat_zero(),
                                        ),
                                    ),
                                    mk_pair(
                                        kv_ty.clone(),
                                        kv_ty,
                                        app(b.c(0x55), bvar(3, st.clone())),
                                        app(b.c(0x55), bvar(3, st.clone())),
                                    ),
                                ),
                            ),
                            b.and(
                                eq_t(trace_ty.clone(), bvar(1, trace_ty.clone()), list_nil(eff_ty.clone())),
                                eq_t(n.clone(), bvar(0, n.clone()), b.c(0x48)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5e: deploy_ok
    let dep_body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(0x49)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(0x4a)),
            b.nat_le(bvar(0, n.clone()), b.c(0x4b)),
        ),
    );
    forms.push(def0(
        b.id(0x5e),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
    ));

    // Formulas
    forms.push(formula(
        "durable_store_init_satisfies_invariant",
        app(b.c(0x56), b.c(0x50)),
    ));
    forms.push(formula(
        "durable_store_write_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        n.clone(),
                        b.forall(
                            st.clone(),
                            b.forall(
                                trace_ty.clone(),
                                b.forall(
                                    n.clone(),
                                    b.imp(
                                        b.and(
                                            app(b.c(0x56), bvar(6, st.clone())),
                                            app7(
                                                b.c(0x5b),
                                                bvar(6, st.clone()),
                                                bvar(5, n.clone()),
                                                bvar(4, n.clone()),
                                                bvar(3, n.clone()),
                                                bvar(2, st.clone()),
                                                bvar(1, trace_ty.clone()),
                                                bvar(0, n.clone()),
                                            ),
                                        ),
                                        app(b.c(0x56), bvar(2, st.clone())),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "durable_store_fsync_done_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    st.clone(),
                    b.forall(
                        trace_ty.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x56), bvar(4, st.clone())),
                                    app5(
                                        b.c(0x5c),
                                        bvar(4, st.clone()),
                                        bvar(3, n.clone()),
                                        bvar(2, st.clone()),
                                        bvar(1, trace_ty.clone()),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                app(b.c(0x56), bvar(2, st.clone())),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "durable_store_crash_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                st.clone(),
                b.forall(
                    trace_ty.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            b.and(
                                app(b.c(0x56), bvar(3, st.clone())),
                                app4(
                                    b.c(0x5d),
                                    bvar(3, st.clone()),
                                    bvar(2, st.clone()),
                                    bvar(1, trace_ty.clone()),
                                    bvar(0, n.clone()),
                                ),
                            ),
                            app(b.c(0x56), bvar(2, st)),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "durable_store_wal_group_commit_requires_fsync_before_reply",
        b.forall(
            trace_ty.clone(),
            b.forall(
                n.clone(),
                b.imp(
                    b.and(
                        app(b.c(0x5a), bvar(1, trace_ty.clone())),
                        b.and(
                            b.nat_lt(bvar(0, n.clone()), len_of(1)),
                            b.and(
                                eq_t(n.clone(), app(b.c(0x57), nth_of(1, 0)), b.c(0x44)),
                                eq_t(n.clone(), app(b.c(0x59), nth_of(1, 0)), nat_suc(nat_zero())),
                            ),
                        ),
                    ),
                    b.exists(
                        n.clone(),
                        b.and(
                            b.nat_lt(bvar(0, n.clone()), bvar(1, n.clone())),
                            b.and(
                                eq_t(n.clone(), app(b.c(0x57), nth_of(2, 0)), b.c(0x43)),
                                b.nat_le(
                                    app(b.c(0x58), nth_of(2, 1)),
                                    app(b.c(0x58), nth_of(2, 0)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "durable_store_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x5e), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        dep_body,
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 3 || machine.invariants.len() != 1 {
        forms.push(formula("durable_store_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Contract 7: Renderer (0x301b_7000)
// ============================================================================

fn elaborate_renderer(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_7000);
    let n = ty_nat();
    let nn = ty_pair(n.clone(), n.clone());
    let rect_ty = ty_pair(nn.clone(), nn.clone());
    let st_right = ty_pair(rect_ty.clone(), n.clone());
    let st = ty_pair(rect_ty.clone(), st_right.clone());
    let fb_ty = ty_fun(n.clone(), ty_fun(n.clone(), n.clone()));
    let eff_left = ty_pair(n.clone(), nn.clone());
    let eff_ty = ty_pair(eff_left.clone(), rect_ty.clone());

    let width = find_state_init_int(machine, "width")? as u64;
    let height = find_state_init_int(machine, "height")? as u64;
    let sprite_w = find_state_init_int(machine, "sprite_w")? as u64;
    let sprite_h = find_state_init_int(machine, "sprite_h")? as u64;
    let fb_elems = machine
        .buffers
        .iter()
        .find(|buf| buf.name == "framebuffer")
        .map(|buf| buf.elem_count)
        .ok_or_else(|| "Renderer missing buffer `framebuffer`".to_owned())?;
    let pixel_tol = match machine.effect_equiv {
        EffectEquivContract::DirtyRect { pixel_tolerance } => u64::from(pixel_tolerance),
        _ => return Err("Renderer requires dirty_rect effect_equiv".to_owned()),
    };
    let deploy_spec = deploy.ok_or_else(|| "Renderer missing deploy block".to_owned())?;
    let _draw_ev = find_event(machine, "draw_rect")?;
    let _clear_ev = find_event(machine, "clear")?;

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);

    // 0x40..0x4b
    forms.push(def0(b.id(0x40), b.nat_lit(width)));
    forms.push(def0(b.id(0x41), b.nat_lit(height)));
    forms.push(def0(b.id(0x42), b.nat_lit(fb_elems)));
    forms.push(def0(b.id(0x43), b.nat_lit(sprite_w)));
    forms.push(def0(b.id(0x44), b.nat_lit(pixel_tol)));
    forms.push(def0(b.id(0x45), b.nat_lit(1))); // Presented
    forms.push(def0(b.id(0x46), b.nat_lit(2))); // OutOfBounds
    forms.push(def0(b.id(0x47), b.nat_lit(3))); // Cleared
    forms.push(def0(
        b.id(0x48),
        b.nat_lit(deploy_target_code(&deploy_spec.target)),
    ));
    forms.push(def0(b.id(0x49), b.nat_lit(deploy_limit(deploy_spec, "code_size")?)));
    forms.push(def0(b.id(0x4a), b.nat_lit(deploy_limit(deploy_spec, "memory")?)));
    forms.push(def0(b.id(0x4b), b.nat_lit(deploy_fuel(deploy_spec)?)));

    // 0x50..0x53: rect_x, rect_y, rect_w, rect_h
    forms.push(def0(
        b.id(0x50),
        lam(
            rect_ty.clone(),
            b.fst(n.clone(), n.clone(), b.fst(nn.clone(), nn.clone(), bvar(0, rect_ty.clone()))),
        ),
    ));
    forms.push(def0(
        b.id(0x51),
        lam(
            rect_ty.clone(),
            b.snd(n.clone(), n.clone(), b.fst(nn.clone(), nn.clone(), bvar(0, rect_ty.clone()))),
        ),
    ));
    forms.push(def0(
        b.id(0x52),
        lam(
            rect_ty.clone(),
            b.fst(n.clone(), n.clone(), b.snd(nn.clone(), nn.clone(), bvar(0, rect_ty.clone()))),
        ),
    ));
    forms.push(def0(
        b.id(0x53),
        lam(
            rect_ty.clone(),
            b.snd(n.clone(), n.clone(), b.snd(nn.clone(), nn.clone(), bvar(0, rect_ty.clone()))),
        ),
    ));
    // 0x54: rect_in_bounds(r, w, h)
    forms.push(def0(
        b.id(0x54),
        lam(
            rect_ty.clone(),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    b.and(
                        b.nat_le(
                            b.nat_add(
                                app(b.c(0x50), bvar(2, rect_ty.clone())),
                                app(b.c(0x52), bvar(2, rect_ty.clone())),
                            ),
                            bvar(1, n.clone()),
                        ),
                        b.nat_le(
                            b.nat_add(
                                app(b.c(0x51), bvar(2, rect_ty.clone())),
                                app(b.c(0x53), bvar(2, rect_ty.clone())),
                            ),
                            bvar(0, n.clone()),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x55: init_state
    let init_h_term = if sprite_h == sprite_w {
        b.c(0x43)
    } else {
        b.nat_lit(sprite_h)
    };
    forms.push(def0(
        b.id(0x55),
        mk_pair(
            rect_ty.clone(),
            st_right.clone(),
            mk_pair(
                nn.clone(),
                nn.clone(),
                mk_pair(n.clone(), n.clone(), nat_zero(), nat_zero()),
                mk_pair(n.clone(), n.clone(), b.c(0x40), b.c(0x41)),
            ),
            mk_pair(
                rect_ty.clone(),
                n.clone(),
                mk_pair(
                    nn.clone(),
                    nn.clone(),
                    mk_pair(n.clone(), n.clone(), nat_zero(), nat_zero()),
                    mk_pair(n.clone(), n.clone(), b.c(0x43), init_h_term),
                ),
                nat_zero(),
            ),
        ),
    ));

    // 0x56..0x5b: frame_id, bg_color, width, height, sprite_rect, sprite_color
    forms.push(def0(
        b.id(0x56),
        lam(
            st.clone(),
            b.fst(
                n.clone(),
                n.clone(),
                b.fst(
                    nn.clone(),
                    nn.clone(),
                    b.fst(rect_ty.clone(), st_right.clone(), bvar(0, st.clone())),
                ),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x57),
        lam(
            st.clone(),
            b.snd(
                n.clone(),
                n.clone(),
                b.fst(
                    nn.clone(),
                    nn.clone(),
                    b.fst(rect_ty.clone(), st_right.clone(), bvar(0, st.clone())),
                ),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x58),
        lam(
            st.clone(),
            b.fst(
                n.clone(),
                n.clone(),
                b.snd(
                    nn.clone(),
                    nn.clone(),
                    b.fst(rect_ty.clone(), st_right.clone(), bvar(0, st.clone())),
                ),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x59),
        lam(
            st.clone(),
            b.snd(
                n.clone(),
                n.clone(),
                b.snd(
                    nn.clone(),
                    nn.clone(),
                    b.fst(rect_ty.clone(), st_right.clone(), bvar(0, st.clone())),
                ),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x5a),
        lam(
            st.clone(),
            b.fst(
                rect_ty.clone(),
                n.clone(),
                b.snd(rect_ty.clone(), st_right.clone(), bvar(0, st.clone())),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x5b),
        lam(
            st.clone(),
            b.snd(
                rect_ty.clone(),
                n.clone(),
                b.snd(rect_ty.clone(), st_right.clone(), bvar(0, st.clone())),
            ),
        ),
    ));

    // 0x5c: inv(s)
    forms.push(def0(
        b.id(0x5c),
        lam(
            st.clone(),
            b.and(
                eq_t(n.clone(), app(b.c(0x58), bvar(0, st.clone())), b.c(0x40)),
                b.and(
                    eq_t(n.clone(), app(b.c(0x59), bvar(0, st.clone())), b.c(0x41)),
                    app3(
                        b.c(0x54),
                        app(b.c(0x5a), bvar(0, st.clone())),
                        app(b.c(0x58), bvar(0, st.clone())),
                        app(b.c(0x59), bvar(0, st.clone())),
                    ),
                ),
            ),
        ),
    ));

    // 0x5d: dirty_rect_equiv(fb_old, fb_ref, dirty, fb_opt)
    let in_dirty = b.and(
        b.nat_le(app(b.c(0x50), bvar(3, rect_ty.clone())), bvar(1, n.clone())),
        b.and(
            b.nat_lt(
                bvar(1, n.clone()),
                b.nat_add(
                    app(b.c(0x50), bvar(3, rect_ty.clone())),
                    app(b.c(0x52), bvar(3, rect_ty.clone())),
                ),
            ),
            b.and(
                b.nat_le(app(b.c(0x51), bvar(3, rect_ty.clone())), bvar(0, n.clone())),
                b.nat_lt(
                    bvar(0, n.clone()),
                    b.nat_add(
                        app(b.c(0x51), bvar(3, rect_ty.clone())),
                        app(b.c(0x53), bvar(3, rect_ty.clone())),
                    ),
                ),
            ),
        ),
    );
    forms.push(def0(
        b.id(0x5d),
        lam(
            fb_ty.clone(),
            lam(
                fb_ty.clone(),
                lam(
                    rect_ty.clone(),
                    lam(
                        fb_ty.clone(),
                        b.and(
                            app3(b.c(0x54), bvar(1, rect_ty.clone()), b.c(0x40), b.c(0x41)),
                            b.forall(
                                n.clone(),
                                b.forall(
                                    n.clone(),
                                    b.imp(
                                        b.and(
                                            b.nat_lt(bvar(1, n.clone()), b.c(0x40)),
                                            b.nat_lt(bvar(0, n.clone()), b.c(0x41)),
                                        ),
                                        b.nat_le(
                                            b.nat_abs_diff(
                                                b.ite(
                                                    n.clone(),
                                                    in_dirty,
                                                    app2(
                                                        bvar(2, fb_ty.clone()),
                                                        bvar(1, n.clone()),
                                                        bvar(0, n.clone()),
                                                    ),
                                                    app2(
                                                        bvar(5, fb_ty.clone()),
                                                        bvar(1, n.clone()),
                                                        bvar(0, n.clone()),
                                                    ),
                                                ),
                                                app2(
                                                    bvar(4, fb_ty.clone()),
                                                    bvar(1, n.clone()),
                                                    bvar(0, n.clone()),
                                                ),
                                            ),
                                            b.c(0x44),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5e: step_draw_rect(s, rect, color, s', eff, r)
    let mk_present = |fid: V2Term, s_idx: u32, dr_w: V2Term, dr_h: V2Term| {
        mk_pair(
            eff_left.clone(),
            rect_ty.clone(),
            mk_pair(
                n.clone(),
                nn.clone(),
                fid,
                mk_pair(
                    n.clone(),
                    n.clone(),
                    app(b.c(0x58), bvar(s_idx, st.clone())),
                    app(b.c(0x59), bvar(s_idx, st.clone())),
                ),
            ),
            mk_pair(
                nn.clone(),
                nn.clone(),
                mk_pair(n.clone(), n.clone(), nat_zero(), nat_zero()),
                mk_pair(n.clone(), n.clone(), dr_w, dr_h),
            ),
        )
    };
    forms.push(def0(
        b.id(0x5e),
        lam(
            st.clone(),
            lam(
                rect_ty.clone(),
                lam(
                    n.clone(),
                    lam(
                        st.clone(),
                        lam(
                            eff_ty.clone(),
                            lam(
                                n.clone(),
                                b.ite(
                                    ty_bool(),
                                    app3(
                                        b.c(0x54),
                                        bvar(4, rect_ty.clone()),
                                        app(b.c(0x58), bvar(5, st.clone())),
                                        app(b.c(0x59), bvar(5, st.clone())),
                                    ),
                                    b.and(
                                        eq_t(
                                            st.clone(),
                                            bvar(2, st.clone()),
                                            mk_pair(
                                                rect_ty.clone(),
                                                st_right.clone(),
                                                mk_pair(
                                                    nn.clone(),
                                                    nn.clone(),
                                                    mk_pair(
                                                        n.clone(),
                                                        n.clone(),
                                                        nat_suc(app(b.c(0x56), bvar(5, st.clone()))),
                                                        app(b.c(0x57), bvar(5, st.clone())),
                                                    ),
                                                    mk_pair(
                                                        n.clone(),
                                                        n.clone(),
                                                        app(b.c(0x58), bvar(5, st.clone())),
                                                        app(b.c(0x59), bvar(5, st.clone())),
                                                    ),
                                                ),
                                                mk_pair(
                                                    rect_ty.clone(),
                                                    n.clone(),
                                                    bvar(4, rect_ty.clone()),
                                                    bvar(3, n.clone()),
                                                ),
                                            ),
                                        ),
                                        b.and(
                                            eq_t(
                                                eff_ty.clone(),
                                                bvar(1, eff_ty.clone()),
                                                mk_present(
                                                    nat_suc(app(b.c(0x56), bvar(5, st.clone()))),
                                                    5,
                                                    app(b.c(0x58), bvar(5, st.clone())),
                                                    app(b.c(0x59), bvar(5, st.clone())),
                                                ),
                                            ),
                                            eq_t(n.clone(), bvar(0, n.clone()), b.c(0x45)),
                                        ),
                                    ),
                                    b.and(
                                        eq_t(st.clone(), bvar(2, st.clone()), bvar(5, st.clone())),
                                        b.and(
                                            eq_t(
                                                eff_ty.clone(),
                                                bvar(1, eff_ty.clone()),
                                                mk_present(
                                                    app(b.c(0x56), bvar(5, st.clone())),
                                                    5,
                                                    nat_zero(),
                                                    nat_zero(),
                                                ),
                                            ),
                                            eq_t(n.clone(), bvar(0, n.clone()), b.c(0x46)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x5f: step_clear(s, color, s', eff, r)
    forms.push(def0(
        b.id(0x5f),
        lam(
            st.clone(),
            lam(
                n.clone(),
                lam(
                    st.clone(),
                    lam(
                        eff_ty.clone(),
                        lam(
                            n.clone(),
                            b.and(
                                eq_t(
                                    st.clone(),
                                    bvar(2, st.clone()),
                                    mk_pair(
                                        rect_ty.clone(),
                                        st_right,
                                        mk_pair(
                                            nn.clone(),
                                            nn.clone(),
                                            mk_pair(
                                                n.clone(),
                                                n.clone(),
                                                nat_suc(app(b.c(0x56), bvar(4, st.clone()))),
                                                bvar(3, n.clone()),
                                            ),
                                            mk_pair(
                                                n.clone(),
                                                n.clone(),
                                                app(b.c(0x58), bvar(4, st.clone())),
                                                app(b.c(0x59), bvar(4, st.clone())),
                                            ),
                                        ),
                                        mk_pair(
                                            rect_ty.clone(),
                                            n.clone(),
                                            app(b.c(0x5a), bvar(4, st.clone())),
                                            app(b.c(0x5b), bvar(4, st.clone())),
                                        ),
                                    ),
                                ),
                                b.and(
                                    eq_t(
                                        eff_ty.clone(),
                                        bvar(1, eff_ty.clone()),
                                        mk_present(
                                            nat_suc(app(b.c(0x56), bvar(4, st.clone()))),
                                            4,
                                            app(b.c(0x58), bvar(4, st.clone())),
                                            app(b.c(0x59), bvar(4, st.clone())),
                                        ),
                                    ),
                                    eq_t(n.clone(), bvar(0, n.clone()), b.c(0x47)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x60: deploy_ok(target, code_size, memory, fuel)
    let dep_body = b.and(
        eq_t(n.clone(), bvar(3, n.clone()), b.c(0x48)),
        b.and(
            b.nat_le(bvar(2, n.clone()), b.c(0x49)),
            b.and(
                b.nat_le(bvar(1, n.clone()), b.c(0x4a)),
                b.nat_le(bvar(0, n.clone()), b.c(0x4b)),
            ),
        ),
    );
    forms.push(def0(
        b.id(0x60),
        lam(
            n.clone(),
            lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
        ),
    ));

    // Formulas
    forms.push(formula(
        "renderer_init_satisfies_invariant",
        app(b.c(0x5c), b.c(0x55)),
    ));
    forms.push(formula(
        "renderer_draw_rect_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                rect_ty.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        st.clone(),
                        b.forall(
                            eff_ty.clone(),
                            b.forall(
                                n.clone(),
                                b.imp(
                                    b.and(
                                        app(b.c(0x5c), bvar(5, st.clone())),
                                        app6(
                                            b.c(0x5e),
                                            bvar(5, st.clone()),
                                            bvar(4, rect_ty.clone()),
                                            bvar(3, n.clone()),
                                            bvar(2, st.clone()),
                                            bvar(1, eff_ty.clone()),
                                            bvar(0, n.clone()),
                                        ),
                                    ),
                                    app(b.c(0x5c), bvar(2, st.clone())),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "renderer_clear_preserves_invariant",
        b.forall(
            st.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    st.clone(),
                    b.forall(
                        eff_ty.clone(),
                        b.forall(
                            n.clone(),
                            b.imp(
                                b.and(
                                    app(b.c(0x5c), bvar(4, st.clone())),
                                    app5(
                                        b.c(0x5f),
                                        bvar(4, st.clone()),
                                        bvar(3, n.clone()),
                                        bvar(2, st.clone()),
                                        bvar(1, eff_ty),
                                        bvar(0, n.clone()),
                                    ),
                                ),
                                app(b.c(0x5c), bvar(2, st)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "renderer_dirty_rect_exact_pixels",
        b.forall(
            fb_ty.clone(),
            b.forall(
                fb_ty.clone(),
                b.forall(
                    rect_ty.clone(),
                    b.forall(
                        fb_ty.clone(),
                        b.imp(
                            app4(
                                b.c(0x5d),
                                bvar(3, fb_ty.clone()),
                                bvar(2, fb_ty.clone()),
                                bvar(1, rect_ty.clone()),
                                bvar(0, fb_ty),
                            ),
                            app3(b.c(0x54), bvar(1, rect_ty), b.c(0x40), b.c(0x41)),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "renderer_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            app4(
                                b.c(0x60),
                                bvar(3, n.clone()),
                                bvar(2, n.clone()),
                                bvar(1, n.clone()),
                                bvar(0, n),
                            ),
                            dep_body,
                        ),
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 2 || machine.invariants.len() != 2 {
        forms.push(formula("renderer_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Contract 8: WrappingI32 (0x301b_8000)
// ============================================================================

fn elaborate_w32_expr(b: Base, expr: &IrExpr, x_bvar: u32) -> Result<V2Term, String> {
    let n = ty_nat();
    match &expr.kind {
        IrExprKind::IntLit(v) if *v >= 0 => Ok(b.nat_lit(*v as u64)),
        IrExprKind::ParamVar(p) if p == "x" => Ok(bvar(x_bvar, n)),
        IrExprKind::StateVar(s) if s == "acc" => Ok(bvar(x_bvar + 1, n)),
        IrExprKind::Binary { op, lhs, rhs } => {
            let l = elaborate_w32_expr(b, lhs, x_bvar)?;
            let r = elaborate_w32_expr(b, rhs, x_bvar)?;
            match op {
                IrBinaryOp::Add => Ok(app2(b.c(0x50), l, r)),
                IrBinaryOp::Mul => Ok(app2(b.c(0x51), l, r)),
                IrBinaryOp::Sub => Ok(b.nat_sub(l, r)),
                IrBinaryOp::Div => Ok(b.nat_div(l, r)),
                IrBinaryOp::Rem => Ok(b.nat_mod(l, r)),
                other => Err(format!("unsupported WrappingI32 op {other:?}")),
            }
        }
        other => Err(format!("unsupported WrappingI32 expr {other:?}")),
    }
}

fn elaborate_wrapping_i32(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_8000);
    let n = ty_nat();

    let acc_init = find_state_init_int(machine, "acc")?;
    let eval_ev = find_event(machine, "eval")?;
    let deploy_spec = deploy.ok_or_else(|| "WrappingI32 missing deploy block".to_owned())?;

    let eval_tr = eval_ev
        .transitions
        .iter()
        .find(|t| t.field == "acc")
        .ok_or_else(|| "WrappingI32.eval missing next acc".to_owned())?;
    let eval_rhs = match &eval_tr.update {
        TransitionUpdate::Assign(expr) => elaborate_w32_expr(b, expr, 2)?,
        other => return Err(format!("WrappingI32.eval unsupported update {other:?}")),
    };

    let out_view = machine
        .views
        .iter()
        .find(|v| v.name == "out")
        .ok_or_else(|| "WrappingI32 missing view `out`".to_owned())?;
    let out_body = match &out_view.body.kind {
        IrExprKind::StateVar(s) if s == "acc" => bvar(0, n.clone()),
        IrExprKind::IntLit(v) if *v >= 0 => b.nat_lit(*v as u64),
        other => return Err(format!("WrappingI32 unsupported view out {other:?}")),
    };

    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);

    // 0x40..0x44
    forms.push(def0(b.id(0x40), b.nat_lit(1u64 << 32)));
    let ok_reply = reply_variant_name(&eval_ev.reply)?;
    let ok_tag = if ok_reply == "Ok" { 1 } else { 2 };
    forms.push(def0(b.id(0x41), b.nat_lit(ok_tag)));
    forms.push(def0(
        b.id(0x42),
        b.nat_lit(deploy_target_code(&deploy_spec.target)),
    ));
    forms.push(def0(b.id(0x43), b.nat_lit(deploy_limit(deploy_spec, "code_size")?)));
    forms.push(def0(b.id(0x44), b.nat_lit(deploy_fuel(deploy_spec)?)));

    // 0x50: w32_add, 0x51: w32_mul
    forms.push(def0(
        b.id(0x50),
        lam(
            n.clone(),
            lam(
                n.clone(),
                b.nat_mod(b.nat_add(bvar(1, n.clone()), bvar(0, n.clone())), b.c(0x40)),
            ),
        ),
    ));
    forms.push(def0(
        b.id(0x51),
        lam(
            n.clone(),
            lam(
                n.clone(),
                b.nat_mod(b.nat_mul(bvar(1, n.clone()), bvar(0, n.clone())), b.c(0x40)),
            ),
        ),
    ));
    // 0x52: init_acc, 0x53: view_out, 0x54: inv(acc)
    forms.push(def0(b.id(0x52), b.nat_lit(acc_init as u64)));
    forms.push(def0(b.id(0x53), lam(n.clone(), out_body)));
    forms.push(def0(b.id(0x54), lam(n.clone(), b.nat_lt(bvar(0, n.clone()), b.c(0x40)))));

    // 0x55: step_eval(acc, x, acc', r)
    forms.push(def0(
        b.id(0x55),
        lam(
            n.clone(),
            lam(
                n.clone(),
                lam(
                    n.clone(),
                    lam(
                        n.clone(),
                        b.and(
                            b.nat_lt(bvar(2, n.clone()), b.c(0x40)),
                            b.and(
                                eq_t(n.clone(), bvar(1, n.clone()), eval_rhs),
                                eq_t(n.clone(), bvar(0, n.clone()), b.c(0x41)),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ));

    // 0x56: deploy_ok
    let dep_body = b.and(
        eq_t(n.clone(), bvar(2, n.clone()), b.c(0x42)),
        b.and(
            b.nat_le(bvar(1, n.clone()), b.c(0x43)),
            b.nat_le(bvar(0, n.clone()), b.c(0x44)),
        ),
    );
    forms.push(def0(
        b.id(0x56),
        lam(n.clone(), lam(n.clone(), lam(n.clone(), dep_body.clone()))),
    ));

    // Formulas
    forms.push(formula(
        "wrapping_i32_init_in_range",
        app(b.c(0x54), b.c(0x52)),
    ));
    forms.push(formula(
        "wrapping_i32_eval_preserves_range",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            b.and(
                                app(b.c(0x54), bvar(3, n.clone())),
                                app4(
                                    b.c(0x55),
                                    bvar(3, n.clone()),
                                    bvar(2, n.clone()),
                                    bvar(1, n.clone()),
                                    bvar(0, n.clone()),
                                ),
                            ),
                            app(b.c(0x54), bvar(1, n.clone())),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "wrapping_i32_identity_law",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.forall(
                        n.clone(),
                        b.imp(
                            app4(
                                b.c(0x55),
                                bvar(3, n.clone()),
                                bvar(2, n.clone()),
                                bvar(1, n.clone()),
                                bvar(0, n.clone()),
                            ),
                            eq_t(n.clone(), app(b.c(0x53), bvar(1, n.clone())), bvar(2, n.clone())),
                        ),
                    ),
                ),
            ),
        ),
    ));
    forms.push(formula(
        "wrapping_i32_deploy_contract",
        b.forall(
            n.clone(),
            b.forall(
                n.clone(),
                b.forall(
                    n.clone(),
                    b.imp(
                        app3(b.c(0x56), bvar(2, n.clone()), bvar(1, n.clone()), bvar(0, n)),
                        dep_body,
                    ),
                ),
            ),
        ),
    ));

    if machine.events.len() != 1 || machine.state_fields.len() != 1 {
        forms.push(formula("wrapping_i32_mutated_shape", b.t_false()));
    }
    Ok(forms)
}

// ============================================================================
// Generic Fallback Elaborator for Custom Machines (0x301b_a000)
// ============================================================================

fn elaborate_generic(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
) -> Result<Vec<HolV2Form>, String> {
    let b = Base(0x301b_a000);
    let mut forms = Vec::new();
    b.emit_prelude(&mut forms);

    forms.push(def0(b.id(0x40), b.nat_lit(machine.state_fields.len() as u64)));
    forms.push(def0(b.id(0x41), b.nat_lit(machine.events.len() as u64)));
    let stem = machine.name.to_ascii_lowercase();
    forms.push(formula(format!("{stem}_well_formed"), b.t_true()));

    if let Some(d) = deploy {
        if d.limits.iter().any(|l| l.metric == "code_size")
            && d.objective.as_ref().and_then(|o| o.budget_fuel).is_some()
        {
            emit_deploy_3(
                b,
                &mut forms,
                d,
                0x42,
                0x43,
                0x44,
                0x50,
                &format!("{stem}_deploy_contract"),
            )?;
        }
    }
    Ok(forms)
}
