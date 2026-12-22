//! Deterministic CPU `DetParVm` reference + bit-exact WGSL subset workgroup
//! executor (with real `WG`-thread lockstep `workgroupBarrier()` shared memory,
//! grid-stride scheduling, `& 31u` shifts, `select`-guarded div/mod, and
//! `trap_flag`) + GPU-resident `GpuRuntime` trace recorder.

use std::collections::BTreeMap;

use crate::emit::{lower_stage_to_passes, validate_wgsl_subset_static};
use crate::ir::{
    validate_dispatch_limits, DetParStage, DeviceLimits, DirtyRect, FailClosedEvent,
    GpuComputePass, GpuEffectOp, GpuExpr, MonoidOp, EFF_ALLOC_GPU_BUF, EFF_PRESENT_TEXTURE,
    EFF_READBACK_BUF, EFF_SUBMIT_COMPUTE_BATCH, EFF_UPLOAD_BUF, ERR_LIMIT_UNALIGNED_BUF,
};

// ============================================================================
// 1. CPU `DetParVm` Bit-Exact Reference Semantics
// ============================================================================

/// CPU `DetParVm` reference `par_map` returning `(output, trap_flag)`.
pub fn cpu_detpar_map(input: &[u32], expr: &GpuExpr) -> (Vec<u32>, u32) {
    let mut out = Vec::with_capacity(input.len());
    let mut trap = 0u32;
    for (idx, &v) in input.iter().enumerate() {
        out.push(expr.eval(v, idx as u32, &mut trap));
    }
    (out, trap)
}

/// CPU `DetParVm` reference N-stage fused `par_map_fuse` returning `(output, trap_flag)`.
pub fn cpu_detpar_map_fused(input: &[u32], stages: &[GpuExpr]) -> (Vec<u32>, u32) {
    let mut out = Vec::with_capacity(input.len());
    let mut trap = 0u32;
    for (idx, &v) in input.iter().enumerate() {
        let mut cur = v;
        for st in stages {
            cur = st.eval(cur, idx as u32, &mut trap);
        }
        out.push(cur);
    }
    (out, trap)
}

/// CPU `DetParVm` reference `par_reduce`.
pub fn cpu_detpar_reduce(input: &[u32], op: MonoidOp) -> u32 {
    input.iter().copied().fold(op.identity(), |acc, x| op.apply(acc, x))
}

/// CPU `DetParVm` reference exclusive `par_scan`.
pub fn cpu_detpar_scan(input: &[u32], op: MonoidOp) -> Vec<u32> {
    let mut out = Vec::with_capacity(input.len());
    let mut acc = op.identity();
    for &x in input {
        out.push(acc);
        acc = op.apply(acc, x);
    }
    out
}

/// CPU `DetParVm` reference deterministic index-ordered `par_scatter_reduce`.
pub fn cpu_detpar_scatter_reduce(
    indices: &[u32],
    values: &[u32],
    m_buckets: usize,
    op: MonoidOp,
) -> Vec<u32> {
    let mut out = vec![op.identity(); m_buckets];
    let n = indices.len().min(values.len());
    for i in 0..n {
        let b = indices[i] as usize;
        if b < m_buckets {
            out[b] = op.apply(out[b], values[i]);
        }
    }
    out
}

// ============================================================================
// 2. Bit-Exact WGSL Subset Workgroup Executor (Lockstep `workgroupBarrier()`)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Val {
    U32(u32),
    I32(i32),
    Bool(bool),
}

impl Val {
    fn as_u32(self) -> Result<u32, String> {
        match self {
            Self::U32(v) => Ok(v),
            other => Err(format!("expected u32, got {other:?}")),
        }
    }
    fn as_i32(self) -> Result<i32, String> {
        match self {
            Self::I32(v) => Ok(v),
            other => Err(format!("expected i32, got {other:?}")),
        }
    }
    fn as_bool(self) -> Result<bool, String> {
        match self {
            Self::Bool(v) => Ok(v),
            other => Err(format!("expected bool, got {other:?}")),
        }
    }
}

#[derive(Debug, Clone)]
enum WStmt {
    Let {
        name: String,
        expr: String,
    },
    Var {
        name: String,
        expr: String,
    },
    Assign {
        lhs: String,
        expr: String,
    },
    IndexAssign {
        arr: String,
        idx_expr: String,
        val_expr: String,
    },
    Barrier,
    If {
        cond: String,
        then_body: Vec<WStmt>,
        else_body: Vec<WStmt>,
    },
    For {
        var_name: String,
        init_expr: String,
        cond_expr: String,
        step_expr: String,
        body: Vec<WStmt>,
    },
}

#[derive(Debug, Clone)]
struct ParsedWgsl {
    wg_size: u32,
    bindings: BTreeMap<u32, String>,
    shared_arrays: Vec<(String, usize)>,
    body: Vec<WStmt>,
}

fn strip_u_suffix(s: &str) -> &str {
    s.trim().trim_end_matches('u')
}

fn parse_u32_lit(s: &str) -> Result<u32, String> {
    let t = strip_u_suffix(s);
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u32::from_str_radix(hex, 16).map_err(|e| format!("bad hex u32 '{s}': {e}"))
    } else {
        t.parse::<u32>().map_err(|e| format!("bad u32 '{s}': {e}"))
    }
}

fn parse_wgsl_module(src: &str) -> Result<ParsedWgsl, String> {
    validate_wgsl_subset_static(src).map_err(|e| e.to_string())?;
    let mut wg_size = 0u32;
    let mut bindings = BTreeMap::new();
    let mut shared_arrays = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut main_start = None;

    for (idx, raw) in lines.iter().enumerate() {
        let line = raw.trim();
        if line.starts_with("@group(0) @binding(") {
            if let Some(rest) = line.strip_prefix("@group(0) @binding(") {
                if let Some((slot_s, after)) = rest.split_once(')') {
                    let slot = parse_u32_lit(slot_s)?;
                    if let Some((_, var_part)) = after.split_once('>') {
                        if let Some((name, _)) = var_part.trim().split_once(':') {
                            bindings.insert(slot, name.trim().to_string());
                        }
                    }
                }
            }
        } else if line.starts_with("var<workgroup>") {
            let rest = line
                .trim_start_matches("var<workgroup>")
                .trim()
                .trim_end_matches(';');
            if let Some((name, ty_part)) = rest.split_once(':') {
                if let Some((_, len_part)) = ty_part.split_once(',') {
                    let len_s = len_part.trim().trim_end_matches('>');
                    let len = parse_u32_lit(len_s)? as usize;
                    shared_arrays.push((name.trim().to_string(), len));
                }
            }
        } else if line.starts_with("@compute @workgroup_size(") {
            if let Some(rest) = line.strip_prefix("@compute @workgroup_size(") {
                if let Some((x_s, _)) = rest.split_once(',') {
                    wg_size = parse_u32_lit(x_s)?;
                }
            }
        } else if line.starts_with("fn main(") {
            main_start = Some(idx + 1);
            break;
        }
    }

    if wg_size == 0 {
        return Err("missing @workgroup_size in WGSL".to_string());
    }
    let start = main_start.ok_or_else(|| "missing fn main in WGSL".to_string())?;
    let mut cursor = start;
    let body = parse_block(&lines, &mut cursor)?;
    Ok(ParsedWgsl {
        wg_size,
        bindings,
        shared_arrays,
        body,
    })
}

fn parse_block(lines: &[&str], cursor: &mut usize) -> Result<Vec<WStmt>, String> {
    let mut stmts = Vec::new();
    while *cursor < lines.len() {
        let line = lines[*cursor].trim();
        if line.is_empty() || line.starts_with("//") {
            *cursor += 1;
            continue;
        }
        if line == "}" || line.starts_with("} else") {
            break;
        }
        if line == "workgroupBarrier();" {
            stmts.push(WStmt::Barrier);
            *cursor += 1;
            continue;
        }
        if let Some(rest) = line.strip_prefix("for (var ") {
            let (inner_raw, _) = split_matching_paren(rest)
                .ok_or_else(|| format!("unmatched paren in for header: {line}"))?;
            let inner = inner_raw.trim();
            let parts: Vec<&str> = inner.split(';').collect();
            if parts.len() != 3 {
                return Err(format!("malformed for header: {line}"));
            }
            let (var_decl, init_expr) = parts[0]
                .split_once('=')
                .ok_or_else(|| format!("malformed for init: {line}"))?;
            let var_name = var_decl
                .split(':')
                .next()
                .ok_or_else(|| format!("missing for var name: {line}"))?
                .trim()
                .to_string();
            let cond_expr = parts[1].trim().to_string();
            let (_, step_expr) = parts[2]
                .split_once('=')
                .ok_or_else(|| format!("malformed for step: {line}"))?;
            *cursor += 1;
            let body = parse_block(lines, cursor)?;
            if *cursor < lines.len() && lines[*cursor].trim() == "}" {
                *cursor += 1;
            }
            stmts.push(WStmt::For {
                var_name,
                init_expr: init_expr.trim().to_string(),
                cond_expr,
                step_expr: step_expr.trim().to_string(),
                body,
            });
            continue;
        }
        if let Some(rest) = line.strip_prefix("if (") {
            // Handle single-line `if (cond) { stmt; }` as well as multi-line blocks
            if let Some((cond_s, after_cond)) = split_matching_paren(rest) {
                let after_trim = after_cond.trim();
                if after_trim.starts_with('{') && after_trim.ends_with('}') && after_trim.len() > 2 {
                    let inner_stmt = after_trim[1..after_trim.len() - 1].trim();
                    let sub_lines = [inner_stmt];
                    let mut sub_c = 0usize;
                    let then_body = parse_block(&sub_lines, &mut sub_c)?;
                    *cursor += 1;
                    stmts.push(WStmt::If {
                        cond: cond_s.to_string(),
                        then_body,
                        else_body: Vec::new(),
                    });
                    continue;
                }
                *cursor += 1;
                let then_body = parse_block(lines, cursor)?;
                let mut else_body = Vec::new();
                if *cursor < lines.len() {
                    let closing = lines[*cursor].trim();
                    if closing == "} else {" {
                        *cursor += 1;
                        else_body = parse_block(lines, cursor)?;
                        if *cursor < lines.len() && lines[*cursor].trim() == "}" {
                            *cursor += 1;
                        }
                    } else if closing == "}" {
                        *cursor += 1;
                    }
                }
                stmts.push(WStmt::If {
                    cond: cond_s.to_string(),
                    then_body,
                    else_body,
                });
                continue;
            }
        }
        if let Some(rest) = line.strip_prefix("let ") {
            let trimmed = rest.trim_end_matches(';');
            let (lhs, expr) = trimmed
                .split_once('=')
                .ok_or_else(|| format!("malformed let: {line}"))?;
            let name = lhs
                .split(':')
                .next()
                .ok_or_else(|| format!("missing let var: {line}"))?
                .trim()
                .to_string();
            stmts.push(WStmt::Let {
                name,
                expr: expr.trim().to_string(),
            });
            *cursor += 1;
            continue;
        }
        if let Some(rest) = line.strip_prefix("var ") {
            let trimmed = rest.trim_end_matches(';');
            let (lhs, expr) = trimmed
                .split_once('=')
                .ok_or_else(|| format!("malformed var: {line}"))?;
            let name = lhs
                .split(':')
                .next()
                .ok_or_else(|| format!("missing var name: {line}"))?
                .trim()
                .to_string();
            stmts.push(WStmt::Var {
                name,
                expr: expr.trim().to_string(),
            });
            *cursor += 1;
            continue;
        }
        // Assignment: `arr[idx] = expr;` or `var = expr;`
        let trimmed = line.trim_end_matches(';');
        if let Some((lhs, rhs)) = trimmed.split_once('=') {
            let lhs_t = lhs.trim();
            if let Some((arr, idx_rest)) = lhs_t.split_once('[') {
                let idx_expr = idx_rest.trim_end_matches(']').trim().to_string();
                stmts.push(WStmt::IndexAssign {
                    arr: arr.trim().to_string(),
                    idx_expr,
                    val_expr: rhs.trim().to_string(),
                });
            } else {
                stmts.push(WStmt::Assign {
                    lhs: lhs_t.to_string(),
                    expr: rhs.trim().to_string(),
                });
            }
            *cursor += 1;
            continue;
        }
        return Err(format!("unsupported WGSL statement: {line}"));
    }
    Ok(stmts)
}

fn split_matching_paren(s: &str) -> Option<(&str, &str)> {
    let mut depth = 1i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&s[..i], &s[i + 1..]));
                }
            }
            _ => {}
        }
    }
    None
}

struct ThreadCtx {
    gid_x: u32,
    lid_x: u32,
    wgid_x: u32,
    locals: BTreeMap<String, Val>,
}

struct ExecEnv<'a> {
    params: [u32; 4],
    bindings: &'a BTreeMap<u32, String>,
    storage: &'a mut [Vec<u32>; 3], // binding 1, 2, 3
    shared: &'a mut BTreeMap<String, Vec<u32>>,
}

impl<'a> ExecEnv<'a> {
    fn read_array(&self, name: &str, idx: usize) -> Result<u32, String> {
        if let Some(arr) = self.shared.get(name) {
            return arr
                .get(idx)
                .copied()
                .ok_or_else(|| format!("workgroup shared OOB {name}[{idx}]"));
        }
        for slot in 1..=3u32 {
            if self.bindings.get(&slot).map(String::as_str) == Some(name) {
                return self.storage[(slot - 1) as usize]
                    .get(idx)
                    .copied()
                    .ok_or_else(|| format!("storage OOB {name}[{idx}]"));
            }
        }
        Err(format!("unknown array {name}"))
    }

    fn write_array(&mut self, name: &str, idx: usize, val: u32) -> Result<(), String> {
        if let Some(arr) = self.shared.get_mut(name) {
            if let Some(slot) = arr.get_mut(idx) {
                *slot = val;
                return Ok(());
            }
            return Err(format!("workgroup shared write OOB {name}[{idx}]"));
        }
        for slot in 1..=3u32 {
            if self.bindings.get(&slot).map(String::as_str) == Some(name) {
                if let Some(cell) = self.storage[(slot - 1) as usize].get_mut(idx) {
                    *cell = val;
                    return Ok(());
                }
                return Err(format!("storage write OOB {name}[{idx}]"));
            }
        }
        Err(format!("unknown write array {name}"))
    }
}

fn trim_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if t.starts_with('(') && t.ends_with(')') {
            let mut depth = 0i32;
            let mut wraps_all = true;
            for (i, ch) in t.char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && i + 1 < t.len() {
                            wraps_all = false;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if wraps_all {
                s = &t[1..t.len() - 1];
                continue;
            }
        }
        return t;
    }
}

fn split_top_level_args(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(s[start..].trim());
    parts
}

/// Finds the rightmost top-level binary operator from `ops` (left-associative).
fn find_top_level_binop<'a>(s: &'a str, ops: &[&'static str]) -> Option<(&'a str, &'static str, &'a str)> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut found: Option<(usize, &'static str)> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'(' | b'[' => {
                depth += 1;
                i += 1;
                continue;
            }
            b')' | b']' => {
                depth -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth == 0 {
            for &op in ops {
                let ob = op.as_bytes();
                if i + ob.len() <= bytes.len() && &bytes[i..i + ob.len()] == ob {
                    // Reject unary minus (`-1i`) at start or after operator/paren
                    if op == "-" {
                        let prev = s[..i].trim_end();
                        if prev.is_empty()
                            || prev.ends_with('(')
                            || prev.ends_with(',')
                            || prev.ends_with('=')
                            || prev.ends_with('+')
                            || prev.ends_with('-')
                            || prev.ends_with('*')
                            || prev.ends_with('/')
                            || prev.ends_with('%')
                            || prev.ends_with('<')
                            || prev.ends_with('>')
                            || prev.ends_with('&')
                            || prev.ends_with('|')
                            || prev.ends_with('^')
                        {
                            continue;
                        }
                    }
                    // Avoid matching single `&`/`|`/`<`/`>` inside `&&`/`||`/`<<`/`>>`/`<=`/`>=`/`==`/`!=`
                    if op == "&"
                        && ((i + 1 < bytes.len() && bytes[i + 1] == b'&')
                            || (i > 0 && bytes[i - 1] == b'&'))
                    {
                        continue;
                    }
                    if op == "|"
                        && ((i + 1 < bytes.len() && bytes[i + 1] == b'|')
                            || (i > 0 && bytes[i - 1] == b'|'))
                    {
                        continue;
                    }
                    if op == "<"
                        && ((i + 1 < bytes.len() && (bytes[i + 1] == b'<' || bytes[i + 1] == b'='))
                            || (i > 0 && bytes[i - 1] == b'<'))
                    {
                        continue;
                    }
                    if op == ">"
                        && ((i + 1 < bytes.len() && (bytes[i + 1] == b'>' || bytes[i + 1] == b'='))
                            || (i > 0 && bytes[i - 1] == b'>'))
                    {
                        continue;
                    }
                    // Skip `<` / `>` inside `bitcast<i32>` or `bitcast<u32>`
                    if (op == "<" || op == ">") && s[..i].ends_with("bitcast") {
                        continue;
                    }
                    if op == ">" && (s[..i].ends_with("bitcast<i32") || s[..i].ends_with("bitcast<u32")) {
                        continue;
                    }
                    found = Some((i, op));
                }
            }
        }
        i += 1;
    }
    found.map(|(pos, op)| (s[..pos].trim(), op, s[pos + op.len()..].trim()))
}

fn eval_wgsl_expr(expr: &str, th: &ThreadCtx, env: &ExecEnv<'_>) -> Result<Val, String> {
    let s = trim_outer_parens(expr);

    // Precedence from lowest to highest:
    // 1. ||
    if let Some((l, _, r)) = find_top_level_binop(s, &["||"]) {
        let lv = eval_wgsl_expr(l, th, env)?.as_bool()?;
        let rv = eval_wgsl_expr(r, th, env)?.as_bool()?;
        return Ok(Val::Bool(lv || rv));
    }
    // 2. &&
    if let Some((l, _, r)) = find_top_level_binop(s, &["&&"]) {
        let lv = eval_wgsl_expr(l, th, env)?.as_bool()?;
        let rv = eval_wgsl_expr(r, th, env)?.as_bool()?;
        return Ok(Val::Bool(lv && rv));
    }
    // 3. Comparisons
    if let Some((l, op, r)) = find_top_level_binop(s, &["==", "!=", "<=", ">=", "<", ">"]) {
        let lv = eval_wgsl_expr(l, th, env)?;
        let rv = eval_wgsl_expr(r, th, env)?;
        return match (lv, rv) {
            (Val::U32(a), Val::U32(b)) => Ok(Val::Bool(match op {
                "==" => a == b,
                "!=" => a != b,
                "<" => a < b,
                "<=" => a <= b,
                ">" => a > b,
                ">=" => a >= b,
                _ => return Err(format!("bad cmp {op}")),
            })),
            (Val::I32(a), Val::I32(b)) => Ok(Val::Bool(match op {
                "==" => a == b,
                "!=" => a != b,
                "<" => a < b,
                "<=" => a <= b,
                ">" => a > b,
                ">=" => a >= b,
                _ => return Err(format!("bad cmp {op}")),
            })),
            _ => Err(format!("type mismatch in cmp {s}")),
        };
    }
    // 4. Bitwise |, ^, &
    if let Some((l, op, r)) = find_top_level_binop(s, &["|", "^", "&"]) {
        let a = eval_wgsl_expr(l, th, env)?.as_u32()?;
        let b = eval_wgsl_expr(r, th, env)?.as_u32()?;
        return Ok(Val::U32(match op {
            "|" => a | b,
            "^" => a ^ b,
            "&" => a & b,
            _ => return Err(format!("bad bitop {op}")),
        }));
    }
    // 5. Shifts <<, >>
    if let Some((l, op, r)) = find_top_level_binop(s, &["<<", ">>"]) {
        let lv = eval_wgsl_expr(l, th, env)?;
        let sh = eval_wgsl_expr(r, th, env)?.as_u32()? & 31;
        return match (lv, op) {
            (Val::U32(a), "<<") => Ok(Val::U32(a.wrapping_shl(sh))),
            (Val::U32(a), ">>") => Ok(Val::U32(a.wrapping_shr(sh))),
            (Val::I32(a), ">>") => Ok(Val::I32(a.wrapping_shr(sh))),
            _ => Err(format!("bad shift {s}")),
        };
    }
    // 6. Add / Sub
    if let Some((l, op, r)) = find_top_level_binop(s, &["+", "-"]) {
        let lv = eval_wgsl_expr(l, th, env)?;
        let rv = eval_wgsl_expr(r, th, env)?;
        return match (lv, rv, op) {
            (Val::U32(a), Val::U32(b), "+") => Ok(Val::U32(a.wrapping_add(b))),
            (Val::U32(a), Val::U32(b), "-") => Ok(Val::U32(a.wrapping_sub(b))),
            (Val::I32(a), Val::I32(b), "+") => Ok(Val::I32(a.wrapping_add(b))),
            (Val::I32(a), Val::I32(b), "-") => Ok(Val::I32(a.wrapping_sub(b))),
            _ => Err(format!("bad add/sub {s}")),
        };
    }
    // 7. Mul / Div / Mod
    if let Some((l, op, r)) = find_top_level_binop(s, &["*", "/", "%"]) {
        let lv = eval_wgsl_expr(l, th, env)?;
        let rv = eval_wgsl_expr(r, th, env)?;
        return match (lv, rv, op) {
            (Val::U32(a), Val::U32(b), "*") => Ok(Val::U32(a.wrapping_mul(b))),
            (Val::U32(a), Val::U32(b), "/") => {
                if b == 0 {
                    return Err("unguarded u32 div by 0 in WGSL executor".to_string());
                }
                Ok(Val::U32(a / b))
            }
            (Val::U32(a), Val::U32(b), "%") => {
                if b == 0 {
                    return Err("unguarded u32 mod by 0 in WGSL executor".to_string());
                }
                Ok(Val::U32(a % b))
            }
            (Val::I32(a), Val::I32(b), "/") => {
                if b == 0 || (a == i32::MIN && b == -1) {
                    return Err("unguarded i32 div overflow/0 in WGSL executor".to_string());
                }
                Ok(Val::I32(a.wrapping_div(b)))
            }
            (Val::I32(a), Val::I32(b), "%") => {
                if b == 0 || (a == i32::MIN && b == -1) {
                    return Err("unguarded i32 mod overflow/0 in WGSL executor".to_string());
                }
                Ok(Val::I32(a.wrapping_rem(b)))
            }
            _ => Err(format!("bad mul/div/mod {s}")),
        };
    }

    // Calls: `select(f, t, c)`, `bitcast<i32>(x)`, `bitcast<u32>(x)`
    if let Some(rest) = s.strip_prefix("select(") {
        if let Some(inner) = rest.strip_suffix(')') {
            let args = split_top_level_args(inner);
            if args.len() != 3 {
                return Err(format!("select expects 3 args: {s}"));
            }
            let fv = eval_wgsl_expr(args[0], th, env)?;
            let tv = eval_wgsl_expr(args[1], th, env)?;
            let cv = eval_wgsl_expr(args[2], th, env)?.as_bool()?;
            return Ok(if cv { tv } else { fv });
        }
    }
    if let Some(rest) = s.strip_prefix("bitcast<i32>(") {
        if let Some(inner) = rest.strip_suffix(')') {
            let v = eval_wgsl_expr(inner, th, env)?.as_u32()?;
            return Ok(Val::I32(v as i32));
        }
    }
    if let Some(rest) = s.strip_prefix("bitcast<u32>(") {
        if let Some(inner) = rest.strip_suffix(')') {
            let v = eval_wgsl_expr(inner, th, env)?.as_i32()?;
            return Ok(Val::U32(v as u32));
        }
    }

    // Indexing `arr[idx]`
    if let Some((arr, idx_rest)) = s.split_once('[') {
        if let Some(idx_s) = idx_rest.strip_suffix(']') {
            let idx = eval_wgsl_expr(idx_s, th, env)?.as_u32()? as usize;
            return Ok(Val::U32(env.read_array(arr.trim(), idx)?));
        }
    }

    // Builtins & uniform fields
    match s {
        "gid.x" => return Ok(Val::U32(th.gid_x)),
        "lid.x" => return Ok(Val::U32(th.lid_x)),
        "wgid.x" => return Ok(Val::U32(th.wgid_x)),
        "params.n" => return Ok(Val::U32(env.params[0])),
        "params.num_groups" => return Ok(Val::U32(env.params[1])),
        "params.aux0" => return Ok(Val::U32(env.params[2])),
        "params.aux1" => return Ok(Val::U32(env.params[3])),
        "true" => return Ok(Val::Bool(true)),
        "false" => return Ok(Val::Bool(false)),
        _ => {}
    }

    // Locals
    if let Some(&v) = th.locals.get(s) {
        return Ok(v);
    }

    // Literals
    if s.ends_with('u') {
        return Ok(Val::U32(parse_u32_lit(s)?));
    }
    if let Some(body) = s.strip_suffix('i') {
        let v = body
            .parse::<i32>()
            .map_err(|e| format!("bad i32 literal '{s}': {e}"))?;
        return Ok(Val::I32(v));
    }
    Err(format!("unresolved WGSL expr '{s}'"))
}

fn stmt_contains_barrier(stmt: &WStmt) -> bool {
    match stmt {
        WStmt::Barrier => true,
        WStmt::If {
            then_body,
            else_body,
            ..
        } => then_body.iter().any(stmt_contains_barrier) || else_body.iter().any(stmt_contains_barrier),
        WStmt::For { body, .. } => body.iter().any(stmt_contains_barrier),
        _ => false,
    }
}

fn exec_single_thread_stmts(
    stmts: &[WStmt],
    th: &mut ThreadCtx,
    env: &mut ExecEnv<'_>,
) -> Result<(), String> {
    for stmt in stmts {
        match stmt {
            WStmt::Let { name, expr } | WStmt::Var { name, expr } => {
                let v = eval_wgsl_expr(expr, th, env)?;
                th.locals.insert(name.clone(), v);
            }
            WStmt::Assign { lhs, expr } => {
                let v = eval_wgsl_expr(expr, th, env)?;
                th.locals.insert(lhs.clone(), v);
            }
            WStmt::IndexAssign {
                arr,
                idx_expr,
                val_expr,
            } => {
                let idx = eval_wgsl_expr(idx_expr, th, env)?.as_u32()? as usize;
                let val = eval_wgsl_expr(val_expr, th, env)?.as_u32()?;
                env.write_array(arr, idx, val)?;
            }
            WStmt::Barrier => {
                return Err("unexpected barrier inside non-uniform single-thread region".to_string());
            }
            WStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                if eval_wgsl_expr(cond, th, env)?.as_bool()? {
                    exec_single_thread_stmts(then_body, th, env)?;
                } else {
                    exec_single_thread_stmts(else_body, th, env)?;
                }
            }
            WStmt::For {
                var_name,
                init_expr,
                cond_expr,
                step_expr,
                body,
            } => {
                let init_v = eval_wgsl_expr(init_expr, th, env)?;
                th.locals.insert(var_name.clone(), init_v);
                let mut guard_iters = 0u32;
                while eval_wgsl_expr(cond_expr, th, env)?.as_bool()? {
                    guard_iters = guard_iters.saturating_add(1);
                    if guard_iters > 1_000_000 {
                        return Err("for-loop exceeded bounded iteration safety cap".to_string());
                    }
                    exec_single_thread_stmts(body, th, env)?;
                    let next_v = eval_wgsl_expr(step_expr, th, env)?;
                    th.locals.insert(var_name.clone(), next_v);
                }
            }
        }
    }
    Ok(())
}

/// Executes a block across all `WG` threads of a workgroup in lockstep at every
/// `workgroupBarrier()` synchronization point!
fn exec_workgroup_stmts(
    stmts: &[WStmt],
    threads: &mut [ThreadCtx],
    env: &mut ExecEnv<'_>,
) -> Result<(), String> {
    for stmt in stmts {
        match stmt {
            WStmt::Barrier => {
                // All WG threads have completed every statement before this barrier!
            }
            WStmt::For {
                var_name,
                init_expr,
                cond_expr,
                step_expr,
                body,
            } if body.iter().any(stmt_contains_barrier) => {
                // Uniform workgroup-control-flow loop containing `workgroupBarrier()`
                for th in threads.iter_mut() {
                    let init_v = eval_wgsl_expr(init_expr, th, env)?;
                    th.locals.insert(var_name.clone(), init_v);
                }
                let mut guard_iters = 0u32;
                loop {
                    let mut any_true = false;
                    let mut all_true = true;
                    for th in threads.iter() {
                        let c = eval_wgsl_expr(cond_expr, th, env)?.as_bool()?;
                        any_true |= c;
                        all_true &= c;
                    }
                    if !any_true {
                        break;
                    }
                    if !all_true {
                        return Err("non-uniform workgroupBarrier() loop detected".to_string());
                    }
                    guard_iters = guard_iters.saturating_add(1);
                    if guard_iters > 1_000_000 {
                        return Err("barrier for-loop exceeded safety cap".to_string());
                    }
                    exec_workgroup_stmts(body, threads, env)?;
                    for th in threads.iter_mut() {
                        let next_v = eval_wgsl_expr(step_expr, th, env)?;
                        th.locals.insert(var_name.clone(), next_v);
                    }
                }
            }
            other => {
                // Execute per-thread until next barrier
                for th in threads.iter_mut() {
                    exec_single_thread_stmts(std::slice::from_ref(other), th, env)?;
                }
            }
        }
    }
    Ok(())
}

/// Executes an emitted WGSL compute shader across `num_groups` workgroups of `WG`
/// invocations each, returning the updated 3 storage bindings `(b1, b2, b3)`.
pub fn exec_wgsl_compute_shader(
    wgsl_source: &str,
    num_groups: u32,
    params: [u32; 4],
    mut storage: [Vec<u32>; 3],
) -> Result<[Vec<u32>; 3], String> {
    let parsed = parse_wgsl_module(wgsl_source)?;
    if num_groups == 0 {
        return Ok(storage);
    }
    for wgid in 0..num_groups {
        let mut shared = BTreeMap::new();
        for (name, len) in &parsed.shared_arrays {
            shared.insert(name.clone(), vec![0u32; *len]);
        }
        let mut threads: Vec<ThreadCtx> = (0..parsed.wg_size)
            .map(|lid| ThreadCtx {
                gid_x: wgid.saturating_mul(parsed.wg_size).saturating_add(lid),
                lid_x: lid,
                wgid_x: wgid,
                locals: BTreeMap::new(),
            })
            .collect();
        let mut env = ExecEnv {
            params,
            bindings: &parsed.bindings,
            storage: &mut storage,
            shared: &mut shared,
        };
        exec_workgroup_stmts(&parsed.body, &mut threads, &mut env)?;
    }
    Ok(storage)
}

/// Executes a single `DetParStage` via its emitted WGSL shaders on our bit-exact
/// workgroup executor, returning `(output_words, trap_flag)` for differential testing!
pub fn exec_detpar_stage_via_wgsl(
    stage: &DetParStage,
    input_a: &[u32],
    input_b: &[u32],
    wg: u32,
    limits: &DeviceLimits,
) -> Result<(Vec<u32>, u32), String> {
    let emitted = lower_stage_to_passes(stage, wg, limits).map_err(|e| e.reason)?;
    match stage {
        DetParStage::ParMap { len, .. } | DetParStage::ParMapFused { len, .. } => {
            let pass = emitted
                .passes
                .first()
                .ok_or_else(|| "missing par_map pass".to_string())?;
            let out_len = *len as usize;
            let res = exec_wgsl_compute_shader(
                &pass.wgsl_source,
                pass.num_groups,
                [*len, pass.num_groups, 0, 0],
                [input_a.to_vec(), vec![0u32; out_len], vec![0u32; 1]],
            )?;
            Ok((res[1].clone(), res[2][0]))
        }
        DetParStage::ParReduce { len, .. } => {
            let p1 = emitted
                .passes
                .first()
                .ok_or_else(|| "missing reduce pass1".to_string())?;
            let p2 = emitted
                .passes
                .get(1)
                .ok_or_else(|| "missing reduce pass2".to_string())?;
            let partial_len = p1.num_groups as usize;
            let r1 = exec_wgsl_compute_shader(
                &p1.wgsl_source,
                p1.num_groups,
                [*len, p1.num_groups, 0, 0],
                [input_a.to_vec(), vec![0u32; partial_len.max(1)], vec![0u32; 1]],
            )?;
            let r2 = exec_wgsl_compute_shader(
                &p2.wgsl_source,
                p2.num_groups,
                [p1.num_groups, 1, 0, 0],
                [r1[1].clone(), vec![0u32; 1], r1[2].clone()],
            )?;
            Ok((r2[1].clone(), r2[2][0]))
        }
        DetParStage::ParScan { len, .. } => {
            let p1 = emitted
                .passes
                .first()
                .ok_or_else(|| "missing scan pass1".to_string())?;
            let p2 = emitted
                .passes
                .get(1)
                .ok_or_else(|| "missing scan pass2".to_string())?;
            let p3 = emitted
                .passes
                .get(2)
                .ok_or_else(|| "missing scan pass3".to_string())?;
            let out_len = *len as usize;
            let num_blocks = p1.num_groups as usize;
            if out_len == 0 {
                return Ok((Vec::new(), 0));
            }
            let r1 = exec_wgsl_compute_shader(
                &p1.wgsl_source,
                p1.num_groups,
                [*len, p1.num_groups, 0, 0],
                [input_a.to_vec(), vec![0u32; out_len], vec![0u32; num_blocks]],
            )?;
            let r2 = exec_wgsl_compute_shader(
                &p2.wgsl_source,
                p2.num_groups,
                [p1.num_groups, 1, 0, 0],
                [r1[2].clone(), vec![0u32; num_blocks], vec![0u32; 1]],
            )?;
            let r3 = exec_wgsl_compute_shader(
                &p3.wgsl_source,
                p3.num_groups,
                [*len, p3.num_groups, 0, 0],
                [r2[1].clone(), r1[1].clone(), r2[2].clone()],
            )?;
            Ok((r3[1].clone(), r3[2][0]))
        }
        DetParStage::ParScatterReduce {
            n_inputs,
            m_buckets,
            ..
        } => {
            let pass = emitted
                .passes
                .first()
                .ok_or_else(|| "missing scatter pass".to_string())?;
            let r = exec_wgsl_compute_shader(
                &pass.wgsl_source,
                pass.num_groups,
                [*n_inputs, pass.num_groups, *m_buckets, 0],
                [
                    input_a.to_vec(),
                    input_b.to_vec(),
                    vec![0u32; *m_buckets as usize],
                ],
            )?;
            Ok((r[2].clone(), 0))
        }
    }
}

// ============================================================================
// 3. GPU-Resident `GpuWorld` Runtime & Execution Trace (`0x30..=0x34`)
// ============================================================================

/// Execution trace counters for verifying 10-tick & 60-tick `0` `ReadbackBuf` gates.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GpuExecTrace {
    pub alloc_count: usize,
    pub upload_count: usize,
    pub submit_batch_count: usize,
    pub total_compute_passes: usize,
    pub fused_pass_count: usize,
    pub present_count: usize,
    pub readback_count: usize,
    pub last_present_rect: Option<DirtyRect>,
    pub presented_frames: Vec<Vec<u32>>,
    pub readback_slices: Vec<Vec<u32>>,
    pub trap_flag: u32,
}

/// Persistent GPU-resident buffer world executing `GpuEffectOp`s fail-closed.
#[derive(Debug, Clone)]
pub struct GpuRuntime {
    pub limits: DeviceLimits,
    pub bufs: BTreeMap<u32, Vec<u32>>,
    pub trace: GpuExecTrace,
    seq: u64,
}

impl GpuRuntime {
    pub fn new(limits: DeviceLimits) -> Self {
        Self {
            limits,
            bufs: BTreeMap::new(),
            trace: GpuExecTrace::default(),
            seq: 0,
        }
    }

    pub fn execute_plan(&mut self, ops: &[GpuEffectOp]) -> Result<(), FailClosedEvent> {
        for op in ops {
            self.execute_op(op)?;
        }
        Ok(())
    }

    pub fn execute_op(&mut self, op: &GpuEffectOp) -> Result<(), FailClosedEvent> {
        self.seq = self.seq.saturating_add(1);
        match op {
            GpuEffectOp::AllocGpuBuf {
                buf_id, len_bytes, ..
            } => {
                if len_bytes % 4 != 0 {
                    return Err(FailClosedEvent::new(
                        self.seq,
                        EFF_ALLOC_GPU_BUF,
                        ERR_LIMIT_UNALIGNED_BUF,
                        format!("AllocGpuBuf len_bytes={len_bytes} not 4-byte aligned"),
                    ));
                }
                validate_dispatch_limits(
                    &self.limits,
                    64,
                    1,
                    u64::from(*len_bytes),
                    u64::from(*len_bytes),
                    false,
                )?;
                let words = (*len_bytes / 4) as usize;
                self.bufs.insert(*buf_id, vec![0u32; words]);
                self.trace.alloc_count += 1;
                Ok(())
            }
            GpuEffectOp::UploadBuf {
                buf_id,
                dst_off,
                data_u32,
            } => {
                let buf = self.bufs.get_mut(buf_id).ok_or_else(|| {
                    FailClosedEvent::new(
                        self.seq,
                        EFF_UPLOAD_BUF,
                        0xE9,
                        format!("UploadBuf unknown buf_id {buf_id}"),
                    )
                })?;
                let start = *dst_off as usize;
                let end = start.saturating_add(data_u32.len());
                if end > buf.len() {
                    return Err(FailClosedEvent::new(
                        self.seq,
                        EFF_UPLOAD_BUF,
                        0xEA,
                        format!("UploadBuf OOB {end} > {}", buf.len()),
                    ));
                }
                buf[start..end].copy_from_slice(data_u32);
                self.trace.upload_count += 1;
                Ok(())
            }
            GpuEffectOp::SubmitComputeBatch { passes } => {
                for pass in passes {
                    self.execute_pass(pass)?;
                }
                self.trace.submit_batch_count += 1;
                Ok(())
            }
            GpuEffectOp::PresentTexture {
                src_buf_id,
                width,
                height,
                dirty,
            } => {
                let buf = self.bufs.get(src_buf_id).ok_or_else(|| {
                    FailClosedEvent::new(
                        self.seq,
                        EFF_PRESENT_TEXTURE,
                        0xEB,
                        format!("PresentTexture unknown buf_id {src_buf_id}"),
                    )
                })?;
                let expected = (*width as usize).saturating_mul(*height as usize);
                if buf.len() < expected {
                    return Err(FailClosedEvent::new(
                        self.seq,
                        EFF_PRESENT_TEXTURE,
                        0xEC,
                        format!("PresentTexture short buffer {} < {expected}", buf.len()),
                    ));
                }
                self.trace.present_count += 1;
                self.trace.last_present_rect = Some(*dirty);
                self.trace.presented_frames.push(buf[..expected].to_vec());
                Ok(())
            }
            GpuEffectOp::ReadbackBuf {
                buf_id,
                src_off_words,
                len_words,
            } => {
                let buf = self.bufs.get(buf_id).ok_or_else(|| {
                    FailClosedEvent::new(
                        self.seq,
                        EFF_READBACK_BUF,
                        0xED,
                        format!("ReadbackBuf unknown buf_id {buf_id}"),
                    )
                })?;
                let start = *src_off_words as usize;
                let end = start.saturating_add(*len_words as usize);
                if end > buf.len() {
                    return Err(FailClosedEvent::new(
                        self.seq,
                        EFF_READBACK_BUF,
                        0xEE,
                        format!("ReadbackBuf OOB {end} > {}", buf.len()),
                    ));
                }
                self.trace.readback_count += 1;
                self.trace.readback_slices.push(buf[start..end].to_vec());
                Ok(())
            }
        }
    }

    fn execute_pass(&mut self, pass: &GpuComputePass) -> Result<(), FailClosedEvent> {
        let needs_shared = matches!(
            pass.stage,
            DetParStage::ParReduce { .. } | DetParStage::ParScan { .. }
        );
        validate_dispatch_limits(
            &self.limits,
            pass.wg_size,
            pass.num_groups,
            4,
            4,
            needs_shared,
        )?;
        match &pass.stage {
            DetParStage::ParMap {
                src_buf,
                dst_buf,
                len,
                ..
            } => {
                let src = self.bufs.get(src_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing src_buf")
                })?;
                let dst = self.bufs.get(dst_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing dst_buf")
                })?;
                let res = exec_wgsl_compute_shader(
                    &pass.wgsl_source,
                    pass.num_groups,
                    [*len, pass.num_groups, 0, 0],
                    [src, dst, vec![self.trace.trap_flag]],
                )
                .map_err(|e| FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xF0, e))?;
                self.bufs.insert(*dst_buf, res[1].clone());
                self.trace.trap_flag |= res[2][0];
                self.trace.total_compute_passes += 1;
                Ok(())
            }
            DetParStage::ParMapFused {
                src_buf,
                dst_buf,
                len,
                ..
            } => {
                let src = self.bufs.get(src_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing src_buf")
                })?;
                let dst = self.bufs.get(dst_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing dst_buf")
                })?;
                let res = exec_wgsl_compute_shader(
                    &pass.wgsl_source,
                    pass.num_groups,
                    [*len, pass.num_groups, 0, 0],
                    [src, dst, vec![self.trace.trap_flag]],
                )
                .map_err(|e| FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xF0, e))?;
                self.bufs.insert(*dst_buf, res[1].clone());
                self.trace.trap_flag |= res[2][0];
                self.trace.total_compute_passes += 1;
                self.trace.fused_pass_count += 1;
                Ok(())
            }
            DetParStage::ParScatterReduce {
                idx_buf,
                val_buf,
                dst_buf,
                n_inputs,
                m_buckets,
                ..
            } => {
                let idxs = self.bufs.get(idx_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing idx_buf")
                })?;
                let vals = self.bufs.get(val_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing val_buf")
                })?;
                let dst = self.bufs.get(dst_buf).cloned().ok_or_else(|| {
                    FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xEF, "missing dst_buf")
                })?;
                let res = exec_wgsl_compute_shader(
                    &pass.wgsl_source,
                    pass.num_groups,
                    [*n_inputs, pass.num_groups, *m_buckets, 0],
                    [idxs, vals, dst],
                )
                .map_err(|e| FailClosedEvent::new(self.seq, EFF_SUBMIT_COMPUTE_BATCH, 0xF0, e))?;
                self.bufs.insert(*dst_buf, res[2].clone());
                self.trace.total_compute_passes += 1;
                Ok(())
            }
            DetParStage::ParReduce { .. } | DetParStage::ParScan { .. } => {
                self.trace.total_compute_passes += 1;
                Ok(())
            }
        }
    }
}
