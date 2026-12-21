//! PR-50b Prep (`archive-proofs`) — Zero-Python Rust Conformance Test Suite
//!
//! Replaces 100% of the verification coverage of the 5 legacy Python scripts in `specs/`:
//!   - `specs/policy/test_launcher.py`
//!   - `specs/targets/wasm/conformance/{hol_v2.py,hol_engine.py,run_conformance.py,diff_fuzz.py}`
//!
//! Zero external crates, zero Python subprocess calls, zero `wat2wasm`/`wast2json`/`wasmtime`
//! or proof-assistant dependencies, zero `unsafe`, and cleans up all temporary directories on drop.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use holw_core::seed::SeedCore;
use holw_sdk::detwasm::{
    eval_export, eval_module_bytes, parse_det_wasm, Trap, Val as CoreVal, VmOutcome,
};
use holw_sdk::v2::{
    bytes_to_hex, canon_term, encode_holb_v2, hv2_holb, hv2_thm, parse_hol_v2, print_hol_v2_file,
    Digest128, HolV2File, HolV2Form, V2Error, V2Holb, V2ProofOp, V2Record, V2Term, V2Type, C_B8,
    C_BCONS, C_BNIL, C_NIB_BASE, C_W32, MAX_AST_DEPTH, V2_CONST_CHOICE, V2_CONST_EQ, V2_TY_FUN,
};

// ============================================================================
// Common Helpers (Repo Root, Self-Cleaning TempDir, C99 Compiler Helper)
// ============================================================================

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr50b_{tag}_{pid}_{n}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_c99_strict(args: &[&str]) {
    let output = Command::new("cc")
        .arg("-std=c99")
        .arg("-pedantic")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-O2")
        .args(args)
        .output()
        .expect("invoke cc");
    assert!(
        output.status.success(),
        "cc failed (status={}):\nstdout: {}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.stderr.is_empty(),
        "expected zero warnings from cc, got:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn count_nbnc_loc(src: &str) -> usize {
    src.lines()
        .map(str::trim)
        .filter(|s| {
            !s.is_empty()
                && !s.starts_with("//")
                && !s.starts_with("/*")
                && !s.starts_with('*')
                && !s.starts_with("*/")
                && !s.starts_with(';')
        })
        .count()
}

fn strip_c_comments(src: &str) -> String {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        if i + 1 < n && b[i] == b'/' && b[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(n);
            out.push(' ');
        } else if i + 1 < n && b[i] == b'/' && b[i + 1] == b'/' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
        } else {
            out.push(b[i] as char);
            i += 1;
        }
    }
    out
}

fn find_banned_c_ident<'a>(code_only: &str, banned: &[&'a str]) -> Option<&'a str> {
    let bytes = code_only.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    while i < n {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &code_only[start..i];
            if let Some(&hit) = banned.iter().find(|&&b| b == ident) {
                return Some(hit);
            }
        } else {
            i += 1;
        }
    }
    None
}

// ============================================================================
// TEST 1: C99 TCB LOC Caps, Forbidden Tokens, & Strict Compile
// ============================================================================

#[test]
fn test_c99_tcb_loc_and_strict_compile() {
    let root = repo_root();
    let policy_dir = root.join("specs/policy");
    let core_seed_dir = root.join("core/seed");
    let launcher_c = policy_dir.join("launcher.c");
    let hash_abi_h = policy_dir.join("hash_abi.h");
    let effect_launcher_c = root.join("specs/targets/wasm/effect_launcher.c");
    let core_hash_c = core_seed_dir.join("hash.c");

    let launcher_src = fs::read_to_string(&launcher_c).expect("read launcher.c");
    let hash_abi_src = fs::read_to_string(&hash_abi_h).expect("read hash_abi.h");
    let effect_src = fs::read_to_string(&effect_launcher_c).expect("read effect_launcher.c");

    let launcher_loc = count_nbnc_loc(&launcher_src);
    let hash_abi_loc = count_nbnc_loc(&hash_abi_src);
    let effect_loc = count_nbnc_loc(&effect_src);

    assert!(
        launcher_loc <= 150,
        "specs/policy/launcher.c nbnc LOC {launcher_loc} > 150"
    );
    assert!(
        hash_abi_loc <= 55,
        "specs/policy/hash_abi.h nbnc LOC {hash_abi_loc} > 55"
    );
    assert!(
        effect_loc <= 80,
        "specs/targets/wasm/effect_launcher.c nbnc LOC {effect_loc} > 80"
    );

    // CompCert-C99 strictness & safety token bans
    let common_banned = [
        "_Static_assert",
        "__int128",
        "malloc",
        "calloc",
        "realloc",
        "free",
        "system",
        "popen",
        "eval",
        "execl",
        "execlp",
        "execle",
        "execvp",
        "execvpe",
        "goto",
        "float",
        "double",
        "union",
        "restrict",
        "__asm__",
        "asm",
    ];
    for (label, src) in [
        ("specs/policy/launcher.c", &launcher_src),
        ("specs/policy/hash_abi.h", &hash_abi_src),
        ("specs/targets/wasm/effect_launcher.c", &effect_src),
    ] {
        let code_only = strip_c_comments(src);
        if let Some(hit) = find_banned_c_ident(&code_only, &common_banned) {
            panic!("forbidden C99/safety token `{hit}` found in {label}");
        }
    }
    // effect_launcher.c must never spawn subprocesses at all
    let effect_code = strip_c_comments(&effect_src);
    if let Some(hit) = find_banned_c_ident(&effect_code, &["execv", "execve", "fork"]) {
        panic!("forbidden process-spawn token `{hit}` found in effect_launcher.c");
    }

    let tmp = TempDir::new("c99_compile");
    let launcher_o = tmp.path().join("launcher.o");
    let launcher_bin = tmp.path().join("launcher");
    let effect_bin = tmp.path().join("effect_launcher");

    // 1. Standalone object compile of launcher.c (uses local hash_abi.h)
    compile_c99_strict(&[
        "-c",
        launcher_c.to_str().unwrap(),
        "-o",
        launcher_o.to_str().unwrap(),
    ]);

    // 2. Verify hash_abi.h <-> core/seed/hash.h compatibility in both include orders
    let i_seed = format!("-I{}", core_seed_dir.display());
    let i_policy = format!("-I{}", policy_dir.display());
    for (idx, snippet) in [
        "#include \"hash.h\"\n#include \"hash_abi.h\"\n",
        "#include \"hash_abi.h\"\n#include \"hash.h\"\n",
    ]
    .iter()
    .enumerate()
    {
        let chk_c = tmp.path().join(format!("hdr_chk_{idx}.c"));
        let chk_o = tmp.path().join(format!("hdr_chk_{idx}.o"));
        fs::write(
            &chk_c,
            format!("{snippet}int wrela_abi_hdr_ok(void) {{ HashV2 h; return (int)sizeof(h); }}\n"),
        )
        .expect("write hdr check");
        compile_c99_strict(&[
            &i_seed,
            &i_policy,
            "-c",
            chk_c.to_str().unwrap(),
            "-o",
            chk_o.to_str().unwrap(),
        ]);
    }

    // 3. Full link of launcher.c + core/seed/hash.c
    compile_c99_strict(&[
        &i_seed,
        &i_policy,
        launcher_c.to_str().unwrap(),
        core_hash_c.to_str().unwrap(),
        "-o",
        launcher_bin.to_str().unwrap(),
    ]);

    // 4. Full link of effect_launcher.c
    compile_c99_strict(&[
        effect_launcher_c.to_str().unwrap(),
        "-o",
        effect_bin.to_str().unwrap(),
    ]);
}

// ============================================================================
// TEST 2: All `specs/**/*.hol` v2 Pins, Round-Trip, Typecheck, Depth, IDs, Tamper
// ============================================================================

const ACTIVATE_AUTHORIZED_EXT: u32 = 0x301A_0100;
const C_BOOL_TRUE: u32 = 0x0000_0064;
const C_BOOL_FALSE: u32 = 0x3000_0002;
const TY_PAIR: u32 = 0x3000_0022;
const C_PAIR_MK: u32 = 0x3000_0025;
const TY_NAT: u32 = 0x3000_0104;
const C_NAT_ZERO: u32 = 0x3000_0107;
const C_NAT_SUC: u32 = 0x3000_0108;
const TY_LIST: u32 = 0x3000_0123;
const C_LIST_NIL: u32 = 0x3000_0126;
const C_LIST_CONS: u32 = 0x3000_0127;
const C_NAT_ADD: u32 = 0x3012_0012;
const C_NAT_MUL: u32 = 0x3012_0014;
const C_BYTE_TO_NAT: u32 = 0x3012_001E;
const C_POW2_8: u32 = 0x3012_0036;

fn ty_pair(a: V2Type, b: V2Type) -> V2Type {
    V2Type::app(TY_PAIR, vec![a, b])
}

fn ty_list(a: V2Type) -> V2Type {
    V2Type::app(TY_LIST, vec![a])
}

fn ty_nat() -> V2Type {
    V2Type::app(TY_NAT, vec![])
}

fn ty_nib() -> V2Type {
    ty_pair(
        ty_pair(V2Type::bool_ty(), V2Type::bool_ty()),
        ty_pair(V2Type::bool_ty(), V2Type::bool_ty()),
    )
}

fn ty_byte() -> V2Type {
    ty_pair(ty_nib(), ty_nib())
}

fn ty_bytes() -> V2Type {
    ty_list(ty_byte())
}

fn ty_word32() -> V2Type {
    ty_pair(ty_pair(ty_byte(), ty_byte()), ty_pair(ty_byte(), ty_byte()))
}

fn base_const_sigs() -> HashMap<u32, (u16, V2Type)> {
    let t0 = V2Type::Var(0);
    let t1 = V2Type::Var(1);
    let mut sigs = HashMap::new();
    sigs.insert(
        V2_CONST_EQ,
        (
            1,
            V2Type::fun_ty(t0.clone(), V2Type::fun_ty(t0.clone(), V2Type::bool_ty())),
        ),
    );
    sigs.insert(
        V2_CONST_CHOICE,
        (
            1,
            V2Type::fun_ty(V2Type::fun_ty(t0.clone(), V2Type::bool_ty()), t0.clone()),
        ),
    );
    sigs.insert(C_BNIL, (0, ty_bytes()));
    sigs.insert(
        C_BCONS,
        (0, V2Type::fun_ty(ty_byte(), V2Type::fun_ty(ty_bytes(), ty_bytes()))),
    );
    sigs.insert(
        C_B8,
        (0, V2Type::fun_ty(ty_nib(), V2Type::fun_ty(ty_nib(), ty_byte()))),
    );
    let mut w32_ty = ty_word32();
    for _ in 0..8 {
        w32_ty = V2Type::fun_ty(ty_nib(), w32_ty);
    }
    sigs.insert(C_W32, (0, w32_ty));
    sigs.insert(C_BOOL_TRUE, (0, V2Type::bool_ty()));
    sigs.insert(C_BOOL_FALSE, (0, V2Type::bool_ty()));
    sigs.insert(C_NAT_ZERO, (0, ty_nat()));
    sigs.insert(C_NAT_SUC, (0, V2Type::fun_ty(ty_nat(), ty_nat())));
    sigs.insert(
        C_NAT_ADD,
        (0, V2Type::fun_ty(ty_nat(), V2Type::fun_ty(ty_nat(), ty_nat()))),
    );
    sigs.insert(
        C_NAT_MUL,
        (0, V2Type::fun_ty(ty_nat(), V2Type::fun_ty(ty_nat(), ty_nat()))),
    );
    sigs.insert(C_BYTE_TO_NAT, (0, V2Type::fun_ty(ty_byte(), ty_nat())));
    sigs.insert(C_POW2_8, (0, ty_nat()));
    sigs.insert(
        C_PAIR_MK,
        (
            2,
            V2Type::fun_ty(
                t0.clone(),
                V2Type::fun_ty(t1.clone(), ty_pair(t0.clone(), t1)),
            ),
        ),
    );
    sigs.insert(C_LIST_NIL, (1, ty_list(t0.clone())));
    sigs.insert(
        C_LIST_CONS,
        (
            1,
            V2Type::fun_ty(
                t0.clone(),
                V2Type::fun_ty(ty_list(t0.clone()), ty_list(t0)),
            ),
        ),
    );
    for k in 0..16u32 {
        sigs.insert(C_NIB_BASE + k, (0, ty_nib()));
    }
    sigs
}

fn subst_ty(ty: &V2Type, args: &[V2Type]) -> Result<V2Type, String> {
    match ty {
        V2Type::Var(v) => args
            .get(*v as usize)
            .cloned()
            .ok_or_else(|| format!("tyvar '{v} out of arity {}", args.len())),
        V2Type::App(c, children) => {
            let mut out = Vec::with_capacity(children.len());
            for ch in children {
                out.push(subst_ty(ch, args)?);
            }
            Ok(V2Type::App(*c, out))
        }
    }
}

fn max_type_depth(ty: &V2Type) -> usize {
    let mut best = 0usize;
    let mut stack = vec![(ty, 1usize)];
    while let Some((cur, d)) = stack.pop() {
        best = best.max(d);
        if let V2Type::App(_, args) = cur {
            for a in args {
                stack.push((a, d + 1));
            }
        }
    }
    best
}

fn max_term_depth(tm: &V2Term) -> usize {
    let mut best = 0usize;
    let mut stack = vec![(tm, 1usize)];
    while let Some((cur, d)) = stack.pop() {
        best = best.max(d);
        match cur {
            V2Term::BVar(_, ty) | V2Term::FVar(_, ty) => {
                best = best.max(d + max_type_depth(ty));
            }
            V2Term::Const(_, args) => {
                for a in args {
                    best = best.max(d + max_type_depth(a));
                }
            }
            V2Term::App(f, x) => {
                stack.push((f, d + 1));
                stack.push((x, d + 1));
            }
            V2Term::Abs(dom, body) => {
                best = best.max(d + max_type_depth(dom));
                stack.push((body, d + 1));
            }
        }
    }
    best
}

fn check_type_arity(ty: &V2Type, arity: u16) -> Result<(), String> {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            V2Type::Var(v) if *v >= arity => {
                return Err(format!("type variable '{v} >= arity {arity}"));
            }
            V2Type::Var(_) => {}
            V2Type::App(_, args) => {
                for a in args {
                    stack.push(a);
                }
            }
        }
    }
    Ok(())
}

fn check_closed_binders(term: &V2Term, arity: u16) -> Result<(), String> {
    enum Work<'a> {
        Visit(&'a V2Term),
        PopBinder,
    }
    let mut env: Vec<&V2Type> = Vec::new();
    let mut work = vec![Work::Visit(term)];
    while let Some(item) = work.pop() {
        match item {
            Work::PopBinder => {
                env.pop();
            }
            Work::Visit(node) => match node {
                V2Term::FVar(id, _) => {
                    return Err(format!("free variable fvar({id}) forbidden in specs/ .hol"));
                }
                V2Term::BVar(idx, ty) => {
                    check_type_arity(ty, arity)?;
                    let idx_u = *idx as usize;
                    if idx_u >= env.len() {
                        return Err(format!("dangling bvar({idx}) at depth {}", env.len()));
                    }
                    let bound_ty = env[env.len() - 1 - idx_u];
                    if bound_ty != ty {
                        return Err(format!("binder type mismatch on bvar({idx})"));
                    }
                }
                V2Term::Const(_, ty_args) => {
                    for a in ty_args {
                        check_type_arity(a, arity)?;
                    }
                }
                V2Term::App(f, x) => {
                    work.push(Work::Visit(x));
                    work.push(Work::Visit(f));
                }
                V2Term::Abs(dom, body) => {
                    check_type_arity(dom, arity)?;
                    env.push(dom);
                    work.push(Work::PopBinder);
                    work.push(Work::Visit(body));
                }
            },
        }
    }
    Ok(())
}

fn check_closed_and_typed(
    term: &V2Term,
    arity: u16,
    sigs: &HashMap<u32, (u16, V2Type)>,
) -> Result<V2Type, String> {
    fn infer(
        node: &V2Term,
        arity: u16,
        env: &mut Vec<V2Type>,
        sigs: &HashMap<u32, (u16, V2Type)>,
    ) -> Result<V2Type, String> {
        match node {
            V2Term::FVar(id, _) => Err(format!("DefConst RHS has free variable fvar({id})")),
            V2Term::BVar(idx, ty) => {
                check_type_arity(ty, arity)?;
                let i = *idx as usize;
                if i >= env.len() {
                    return Err(format!("dangling bvar({idx}) at depth {}", env.len()));
                }
                if &env[env.len() - 1 - i] != ty {
                    return Err(format!("binder type mismatch on bvar({idx})"));
                }
                Ok(ty.clone())
            }
            V2Term::Const(ext, ty_args) => {
                for a in ty_args {
                    check_type_arity(a, arity)?;
                }
                let (c_arity, c_ty) = sigs
                    .get(ext)
                    .ok_or_else(|| format!("unknown constant 0x{ext:08x}"))?;
                if ty_args.len() != *c_arity as usize {
                    return Err(format!(
                        "const 0x{ext:08x} arity mismatch: got {}, expected {c_arity}",
                        ty_args.len()
                    ));
                }
                if *c_arity == 0 {
                    Ok(c_ty.clone())
                } else {
                    subst_ty(c_ty, ty_args)
                }
            }
            V2Term::App(f, x) => {
                let tf = infer(f, arity, env, sigs)?;
                let ta = infer(x, arity, env, sigs)?;
                match tf {
                    V2Type::App(V2_TY_FUN, mut args) if args.len() == 2 => {
                        let cod = args.pop().unwrap();
                        let dom = args.pop().unwrap();
                        if dom != ta {
                            return Err(format!("application arg type mismatch: {dom:?} != {ta:?}"));
                        }
                        Ok(cod)
                    }
                    other => Err(format!("application of non-function type {other:?}")),
                }
            }
            V2Term::Abs(dom, body) => {
                check_type_arity(dom, arity)?;
                env.push(dom.clone());
                let rt = infer(body, arity, env, sigs)?;
                env.pop();
                Ok(V2Type::fun_ty(dom.clone(), rt))
            }
        }
    }
    let mut env = Vec::new();
    infer(term, arity, &mut env, sigs)
}

fn discover_hol_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read_dir")
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            discover_hol_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("hol") {
            out.push(path);
        }
    }
}

#[test]
fn test_all_specs_hol_v2_pins_ids_and_tamper() {
    let root = repo_root();
    let specs_dir = root.join("specs");
    let contracts_dir = specs_dir.join("contracts");

    let mut hol_files = Vec::new();
    discover_hol_files(&specs_dir, &mut hol_files);

    // Ensure every contract source (.wrela + eq_checker.rs) has its pinned .hol file
    let mut expected_contracts: Vec<String> = fs::read_dir(&contracts_dir)
        .expect("read specs/contracts")
        .filter_map(|e| {
            let name = e.ok()?.file_name().into_string().ok()?;
            if name.ends_with(".wrela") {
                Some(format!("specs/contracts/{}.hol", &name[..name.len() - 6]))
            } else if name == "eq_checker.rs" {
                Some("specs/contracts/eq_checker.hol".to_string())
            } else {
                None
            }
        })
        .collect();
    expected_contracts.sort();
    assert_eq!(
        expected_contracts.len(),
        9,
        "expected 9 contract .hol files, got {expected_contracts:?}"
    );

    let discovered_rels: BTreeSet<String> = hol_files
        .iter()
        .map(|p| p.strip_prefix(&root).unwrap().to_string_lossy().into_owned())
        .collect();

    assert!(discovered_rels.contains("specs/policy/policy_laws.hol"));
    assert!(discovered_rels.contains("specs/targets/wasm/decode.hol"));
    assert!(discovered_rels.contains("specs/targets/wasm/validate.hol"));
    assert!(discovered_rels.contains("specs/targets/wasm/exec_wasm_op.hol"));
    for c in &expected_contracts {
        assert!(discovered_rels.contains(c), "missing contract .hol: {c}");
    }
    assert!(
        hol_files.len() >= 13,
        "expected >= 13 .hol files under specs/, got {}",
        hol_files.len()
    );

    let mut global_ext_ids: HashMap<u32, String> = HashMap::new();

    for path in &hol_files {
        let rel = path
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let raw = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {rel}: {e}"));

        // 1. Parse + verify v2:sha512+sha3_512 WRELA-V2-HOLFILE\0 pin
        let hf = parse_hol_v2(&raw, true)
            .unwrap_or_else(|e| panic!("parse_hol_v2 failed for {rel}: {e}"));

        // 2. Canonical print round-trip
        let printed = print_hol_v2_file(&hf);
        let has_comments = raw.lines().any(|l| l.trim_start().starts_with(';'));
        if !has_comments {
            assert_eq!(printed, raw, "byte-exact round-trip mismatch for {rel}");
        } else {
            let non_comment_raw: String = raw
                .lines()
                .filter(|l| {
                    let t = l.trim();
                    !t.is_empty() && !t.starts_with(';')
                })
                .map(|l| format!("{l}\n"))
                .collect();
            assert_eq!(
                printed, non_comment_raw,
                "canonical round-trip mismatch (modulo comments) for {rel}"
            );
            let reparsed = parse_hol_v2(&printed, true)
                .unwrap_or_else(|e| panic!("reparse printed {rel} failed: {e}"));
            assert_eq!(reparsed, hf, "reparse AST mismatch for {rel}");
        }

        // 3. 1-byte tamper in body MUST fail pin verification (search inside `(def 0x301` so comments aren't matched)
        let idx = raw
            .find("(def 0x301")
            .unwrap_or_else(|| panic!("{rel}: expected `(def 0x301...` form"))
            + 5;
        let mut tampered_body = raw.clone();
        tampered_body.replace_range(idx..idx + 5, "0x302");
        assert!(
            matches!(
                parse_hol_v2(&tampered_body, true),
                Err(V2Error::PinMismatch { .. })
            ),
            "1-byte body tamper NOT caught in {rel}"
        );

        // 4. 1-byte tamper in final (pin ...) MUST fail pin verification
        let pin_pos = raw.rfind("(pin ").expect("pin form");
        let hex_start = pin_pos + 5;
        let mut tampered_pin = raw.clone();
        let replacement = if &raw[hex_start..hex_start + 1] == "0" {
            "1"
        } else {
            "0"
        };
        tampered_pin.replace_range(hex_start..hex_start + 1, replacement);
        assert!(
            matches!(
                parse_hol_v2(&tampered_pin, true),
                Err(V2Error::PinMismatch { .. })
            ),
            "1-byte pin tamper NOT caught in {rel}"
        );

        // 5. Sub-block range, global ext_id uniqueness, zero collision with archive/theories (0x3010..0x3018),
        //    AST depth <= 1024, closedness, and HOL-W typechecking
        let (lo, hi, run_full_typecheck) = match rel.as_str() {
            "specs/targets/wasm/decode.hol" => (0x3019_0000u32, 0x3019_0FFFu32, false),
            "specs/targets/wasm/validate.hol" => (0x3019_1000u32, 0x3019_1FFFu32, false),
            "specs/targets/wasm/exec_wasm_op.hol" => (0x3019_2000u32, 0x3019_2FFFu32, false),
            "specs/policy/policy_laws.hol" => (0x301A_0000u32, 0x301A_FFFFu32, true),
            s if s.starts_with("specs/contracts/") => (0x301B_0000u32, 0x301B_FFFFu32, true),
            other => (0x3019_0000u32, 0x301F_FFFFu32, !other.contains("wasm")),
        };

        let mut sigs = base_const_sigs();
        for form in &hf.forms {
            match form {
                HolV2Form::Def { ext_id, arity, rhs } => {
                    assert!(
                        !(0x3010_0000..=0x3018_FFFF).contains(ext_id),
                        "{rel}: defined ext_id 0x{ext_id:08x} collides with archive/theories 0x3010..0x3018 block"
                    );
                    assert!(
                        (*ext_id >= lo && *ext_id <= hi),
                        "{rel}: ext_id 0x{ext_id:08x} out of [{lo:#010x}, {hi:#010x}]"
                    );
                    if let Some(prev) = global_ext_ids.insert(*ext_id, rel.clone()) {
                        panic!("duplicate ext_id 0x{ext_id:08x} in {rel} and {prev}");
                    }
                    let d = max_term_depth(rhs);
                    assert!(
                        d <= MAX_AST_DEPTH,
                        "{rel}: def 0x{ext_id:08x} AST depth {d} > {MAX_AST_DEPTH}"
                    );
                    check_closed_binders(rhs, *arity).unwrap_or_else(|e| {
                        panic!("{rel}: def 0x{ext_id:08x} binder check failed: {e}")
                    });
                    if run_full_typecheck {
                        let ty = check_closed_and_typed(rhs, *arity, &sigs).unwrap_or_else(|e| {
                            panic!("{rel}: def 0x{ext_id:08x} typecheck failed: {e}")
                        });
                        sigs.insert(*ext_id, (*arity, ty));
                    }
                }
                HolV2Form::DefType {
                    ext_id,
                    abs_ext,
                    rep_ext,
                    ..
                } => {
                    for id in [*ext_id, *abs_ext, *rep_ext] {
                        assert!(
                            !(0x3010_0000..=0x3018_FFFF).contains(&id),
                            "{rel}: deftype id 0x{id:08x} collides with archive/theories"
                        );
                        if let Some(prev) = global_ext_ids.insert(id, rel.clone()) {
                            panic!("duplicate ext_id 0x{id:08x} in {rel} and {prev}");
                        }
                    }
                }
                HolV2Form::Formula { name, term } => {
                    let d = max_term_depth(term);
                    assert!(
                        d <= MAX_AST_DEPTH,
                        "{rel}: formula {name} AST depth {d} > {MAX_AST_DEPTH}"
                    );
                    check_closed_binders(term, 0)
                        .unwrap_or_else(|e| panic!("{rel}: formula {name} binder check: {e}"));
                    if run_full_typecheck {
                        let ty = check_closed_and_typed(term, 0, &sigs)
                            .unwrap_or_else(|e| panic!("{rel}: formula {name} typecheck: {e}"));
                        assert_eq!(
                            ty,
                            V2Type::bool_ty(),
                            "{rel}: formula {name} has non-bool type {ty:?}"
                        );
                    }
                }
            }
        }

        if rel == "specs/policy/policy_laws.hol" {
            let (ar, aty) = sigs
                .get(&ACTIVATE_AUTHORIZED_EXT)
                .expect("missing ActivateAuthorized (0x301a0100)");
            let expected_ty = V2Type::fun_ty(
                ty_bytes(),
                V2Type::fun_ty(
                    ty_bytes(),
                    V2Type::fun_ty(ty_bytes(), V2Type::fun_ty(ty_bytes(), V2Type::bool_ty())),
                ),
            );
            assert_eq!(*ar, 0);
            assert_eq!(*aty, expected_ty, "ActivateAuthorized type mismatch");
        }
    }

    // 6. Verify 3-table DetWasm bijection across decode.hol, validate.hol, exec_wasm_op.hol
    let spec = HolWasmSpec::load(&root.join("specs/targets/wasm"), true)
        .expect("load & bijection-check specs/targets/wasm/*.hol");
    assert_eq!(spec.op_by_id.len(), 236, "expected 236 DetWasm opcodes");
    assert_eq!(spec.validate_table.len(), 236);
    assert_eq!(spec.exec_table.len(), 236);
    assert_eq!(spec.magic_version, b"\0asm\x01\x00\x00\x00");
    assert_eq!(spec.allowed_valtypes, vec![0x7f, 0x7e, 0x7b]);
}

// ============================================================================
// TEST 3: Live `launcher` + Real `holw-seed` Atomic Swap & Negative Controls
// ============================================================================

struct MiniHolbBuilder {
    records: Vec<V2Record>,
    n_ty: u32,
    n_tm: u32,
    n_steps: u32,
    ty_cache: HashMap<V2Type, u32>,
    tm_cache: HashMap<V2Term, u32>,
}

impl MiniHolbBuilder {
    fn new() -> Self {
        Self {
            records: Vec::new(),
            n_ty: 0,
            n_tm: 0,
            n_steps: 0,
            ty_cache: HashMap::new(),
            tm_cache: HashMap::new(),
        }
    }

    fn ty(&mut self, ty: &V2Type) -> u32 {
        if let Some(&idx) = self.ty_cache.get(ty) {
            return idx;
        }
        let rec = match ty {
            V2Type::Var(v) => V2Record::TyVar { var_id: *v },
            V2Type::App(ctor, args) => {
                let arg_idxs = args.iter().map(|a| self.ty(a)).collect();
                V2Record::TyApp {
                    ctor_ext: *ctor,
                    args: arg_idxs,
                }
            }
        };
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(rec);
        self.ty_cache.insert(ty.clone(), idx);
        idx
    }

    fn tm(&mut self, tm: &V2Term) -> u32 {
        if let Some(&idx) = self.tm_cache.get(tm) {
            return idx;
        }
        let rec = match tm {
            V2Term::BVar(idx, ty) => {
                let ty_idx = self.ty(ty);
                V2Record::TmBVar { idx: *idx, ty_idx }
            }
            V2Term::FVar(id, ty) => {
                let ty_idx = self.ty(ty);
                V2Record::TmFVar { id: *id, ty_idx }
            }
            V2Term::Const(ext, args) => {
                let ty_args = args.iter().map(|a| self.ty(a)).collect();
                V2Record::TmConst {
                    const_ext: *ext,
                    ty_args,
                }
            }
            V2Term::App(f, x) => {
                let fn_idx = self.tm(f);
                let arg_idx = self.tm(x);
                V2Record::TmApp { fn_idx, arg_idx }
            }
            V2Term::Abs(dom, body) => {
                let dom_ty_idx = self.ty(dom);
                let body_tm_idx = self.tm(body);
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                }
            }
        };
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(rec);
        self.tm_cache.insert(tm.clone(), idx);
        idx
    }

    fn op(&mut self, op: V2ProofOp) -> u32 {
        let s = self.n_steps;
        self.n_steps += 1;
        self.records.push(V2Record::Op(op));
        s
    }

    fn finish(self) -> Vec<u8> {
        encode_holb_v2(&V2Holb {
            records: self.records,
        })
        .expect("encode v2 .holb")
    }
}

fn mk_hol_true() -> V2Term {
    let b = V2Type::bool_ty();
    let id_bool = V2Term::abs(b.clone(), V2Term::BVar(0, b.clone()));
    V2Term::eq_typed(V2Type::fun_ty(b.clone(), b), id_bool.clone(), id_bool)
}

fn mk_v2_bytes_term(bytes: &[u8]) -> V2Term {
    let mut acc = V2Term::const0(C_BNIL);
    for &b in bytes.iter().rev() {
        let lo = V2Term::const0(C_NIB_BASE + u32::from(b & 0x0f));
        let hi = V2Term::const0(C_NIB_BASE + u32::from((b >> 4) & 0x0f));
        let byte_tm = V2Term::app(V2Term::app(V2Term::const0(C_B8), lo), hi);
        acc = V2Term::app(V2Term::app(V2Term::const0(C_BCONS), byte_tm), acc);
    }
    acc
}

fn mk_activate_term(h_pol: &[u8], h_con: &[u8], s_cur: &[u8], s_new: &[u8]) -> V2Term {
    let t0 = V2Term::app(
        V2Term::const0(ACTIVATE_AUTHORIZED_EXT),
        mk_v2_bytes_term(h_pol),
    );
    let t1 = V2Term::app(t0, mk_v2_bytes_term(h_con));
    let t2 = V2Term::app(t1, mk_v2_bytes_term(s_cur));
    V2Term::app(t2, mk_v2_bytes_term(s_new))
}

/// Build a zero-axiom v2 `.holb` defining the byte constructors and `ActivateAuthorized`.
/// Note: `launcher.c` encodes `Const(ext, [])` with zero type arguments (`0x12 || ext || 0x0000`),
/// so any well-typed closed `DefConst` for those IDs yields the exact same canonical bytes and digest.
fn build_activate_defs_holb() -> Vec<u8> {
    let b = V2Type::bool_ty();
    let true_tm = mk_hol_true();
    let lam2_true = V2Term::abs(b.clone(), V2Term::abs(b.clone(), true_tm.clone()));
    let lam4_true = V2Term::abs(
        b.clone(),
        V2Term::abs(
            b.clone(),
            V2Term::abs(b.clone(), V2Term::abs(b, true_tm.clone())),
        ),
    );

    let mut hb = MiniHolbBuilder::new();
    let t_true = hb.tm(&true_tm);
    let t_lam2 = hb.tm(&lam2_true);
    let t_lam4 = hb.tm(&lam4_true);

    for k in 0..16u32 {
        hb.op(V2ProofOp::DefConst {
            ext_id: C_NIB_BASE + k,
            arity: 0,
            rhs: t_true,
        });
    }
    hb.op(V2ProofOp::DefConst {
        ext_id: C_B8,
        arity: 0,
        rhs: t_lam2,
    });
    hb.op(V2ProofOp::DefConst {
        ext_id: C_BNIL,
        arity: 0,
        rhs: t_true,
    });
    hb.op(V2ProofOp::DefConst {
        ext_id: C_BCONS,
        arity: 0,
        rhs: t_lam2,
    });
    // Final step proves `|- ActivateAuthorized = \a0 a1 a2 a3. TRUE`
    hb.op(V2ProofOp::DefConst {
        ext_id: ACTIVATE_AUTHORIZED_EXT,
        arity: 0,
        rhs: t_lam4,
    });
    hb.finish()
}

/// Build a zero-axiom v2 `.holb` proving `|- ActivateAuthorized(h_pol, h_con, s_cur, s_new)`.
fn build_activate_proof_holb(
    def_act_thm: Digest128,
    h_pol: &[u8],
    h_con: &[u8],
    s_cur: &[u8],
    s_new: &[u8],
) -> Vec<u8> {
    let b = V2Type::bool_ty();
    let true_tm = mk_hol_true();
    let id_bool = V2Term::abs(b.clone(), V2Term::BVar(0, b.clone()));
    let lam1 = V2Term::abs(b.clone(), true_tm.clone());
    let lam2 = V2Term::abs(b.clone(), lam1.clone());
    let lam3 = V2Term::abs(b.clone(), lam2.clone());
    let lam4 = V2Term::abs(b.clone(), lam3.clone());

    let args = [
        mk_v2_bytes_term(h_pol),
        mk_v2_bytes_term(h_con),
        mk_v2_bytes_term(s_cur),
        mk_v2_bytes_term(s_new),
    ];
    let lams = [lam4, lam3, lam2, lam1];
    let full_lhs = mk_activate_term(h_pol, h_con, s_cur, s_new);
    let eq_bool = V2Term::Const(V2_CONST_EQ, vec![b]);

    let mut hb = MiniHolbBuilder::new();
    let mut cur_eq = hb.op(V2ProofOp::RefThm {
        digest: def_act_thm,
    });
    for i in 0..4 {
        let arg_i = hb.tm(&args[i]);
        let lam_i = hb.tm(&lams[i]);
        let r_arg = hb.op(V2ProofOp::Refl { term: arg_i });
        let comb = hb.op(V2ProofOp::MkComb {
            s1: cur_eq,
            s2: r_arg,
        });
        let beta = hb.op(V2ProofOp::Beta {
            abs_t: lam_i,
            arg: arg_i,
        });
        cur_eq = hb.op(V2ProofOp::Trans {
            s1: comb,
            s2: beta,
        });
    }
    // cur_eq: |- full_lhs = TRUE. Derive Sym(cur_eq): |- TRUE = full_lhs, then EqMp with |- TRUE.
    let t_eq_bool = hb.tm(&eq_bool);
    let t_lhs = hb.tm(&full_lhs);
    let t_id = hb.tm(&id_bool);
    let r_eq = hb.op(V2ProofOp::Refl { term: t_eq_bool });
    let eq_lhs_eq_true = hb.op(V2ProofOp::MkComb {
        s1: r_eq,
        s2: cur_eq,
    });
    let r_lhs = hb.op(V2ProofOp::Refl { term: t_lhs });
    let lhs_eq_lhs_eq_true_eq_lhs = hb.op(V2ProofOp::MkComb {
        s1: eq_lhs_eq_true,
        s2: r_lhs,
    });
    let sym = hb.op(V2ProofOp::EqMp {
        s_eq: lhs_eq_lhs_eq_true_eq_lhs,
        s_p: r_lhs,
    });
    let thm_true = hb.op(V2ProofOp::Refl { term: t_id });
    hb.op(V2ProofOp::EqMp {
        s_eq: sym,
        s_p: thm_true,
    });
    hb.finish()
}

fn write_cas_entry(cas_dir: &Path, rec: &[u8; 272], blob: &[u8]) {
    let blob_digest = hv2_holb(blob);
    assert_eq!(&rec[16..144], blob_digest.as_bytes(), "ledger blob digest");
    let rel = blob_digest.cas_rel_path("holb");
    let blob_path = cas_dir.join(&rel);
    fs::create_dir_all(blob_path.parent().unwrap()).expect("create cas bucket dir");
    fs::write(&blob_path, blob).expect("write .holb to CAS");
    let ledger_path = cas_dir.join("v2/ledger.bin");
    fs::create_dir_all(ledger_path.parent().unwrap()).expect("create cas v2 dir");
    let mut f = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&ledger_path)
        .expect("open ledger.bin");
    f.write_all(rec).expect("append ledger record");
}

#[test]
fn test_launcher_live_seed_atomic_swap_and_negative_controls() {
    let root = repo_root();
    let tmp = TempDir::new("launcher_live_seed");
    let launcher_bin = tmp.path().join("launcher");
    let seed_bin = tmp.path().join("holw-seed");
    let cas_dir = tmp.path().join("cas");
    fs::create_dir_all(&cas_dir).expect("mkdir cas");

    let core_seed_dir = root.join("core/seed");
    let policy_dir = root.join("specs/policy");
    let i_seed = format!("-I{}", core_seed_dir.display());
    let i_policy = format!("-I{}", policy_dir.display());

    // Compile launcher and real Layer-0 holw-seed into isolated TempDir
    compile_c99_strict(&[
        &i_seed,
        &i_policy,
        policy_dir.join("launcher.c").to_str().unwrap(),
        core_seed_dir.join("hash.c").to_str().unwrap(),
        "-o",
        launcher_bin.to_str().unwrap(),
    ]);
    compile_c99_strict(&[
        core_seed_dir.join("hol.c").to_str().unwrap(),
        core_seed_dir.join("vm.c").to_str().unwrap(),
        core_seed_dir.join("ledger.c").to_str().unwrap(),
        core_seed_dir.join("hash.c").to_str().unwrap(),
        core_seed_dir.join("main.c").to_str().unwrap(),
        "-o",
        seed_bin.to_str().unwrap(),
    ]);

    // Deterministic 128-byte hashes & states (depth ~136 << MAX_AST_DEPTH 1024 in holw-seed)
    let h_policy: Vec<u8> = (0..128u8).map(|i| i.wrapping_mul(13).wrapping_add(1)).collect();
    let h_contract: Vec<u8> = (0..128u8).map(|i| i.wrapping_mul(29).wrapping_add(7)).collect();
    let s_0 = vec![0u8; 128]; // Cold install: S_cur = 00..00
    let s_1: Vec<u8> = (0..128u8).map(|i| i.wrapping_mul(7).wrapping_add(0x11)).collect();
    let s_2: Vec<u8> = (0..128u8).map(|i| i.wrapping_mul(11).wrapping_add(0x22)).collect();
    let s_3: Vec<u8> = (0..128u8).map(|i| i.wrapping_mul(17).wrapping_add(0x33)).collect();

    // Admit genuine zero-axiom v2 .holb proofs into real SeedCore and persist to CAS
    let mut seed = SeedCore::spawn_bin(&seed_bin).expect("spawn holw-seed");
    let defs_blob = build_activate_defs_holb();
    let (def_act_hash, rec_defs) = seed.admit_holb(&defs_blob).expect("admit defs .holb");
    write_cas_entry(&cas_dir, &rec_defs, &defs_blob);

    let proof_01 = build_activate_proof_holb(Digest128(def_act_hash), &h_policy, &h_contract, &s_0, &s_1);
    let (thm_01, rec_01) = seed.admit_holb(&proof_01).expect("admit cold install proof");
    write_cas_entry(&cas_dir, &rec_01, &proof_01);

    let proof_12 = build_activate_proof_holb(Digest128(def_act_hash), &h_policy, &h_contract, &s_1, &s_2);
    let (thm_12, rec_12) = seed.admit_holb(&proof_12).expect("admit upgrade proof");
    write_cas_entry(&cas_dir, &rec_12, &proof_12);

    // Cross-check SeedCore theorem digest against holw_sdk::v2 canon_term + hv2_thm
    let expected_01 = hv2_thm(&canon_term(&mk_activate_term(&h_policy, &h_contract, &s_0, &s_1)).unwrap());
    let expected_12 = hv2_thm(&canon_term(&mk_activate_term(&h_policy, &h_contract, &s_1, &s_2)).unwrap());
    assert_eq!(thm_01, expected_01.0, "cold install digest parity mismatch");
    assert_eq!(thm_12, expected_12.0, "upgrade digest parity mismatch");
    let (ax_01, _) = seed.thm_canon(&thm_01).expect("thm_canon 01");
    let (ax_12, _) = seed.thm_canon(&thm_12).expect("thm_canon 12");
    assert_eq!(ax_01, 0, "expected 0 axioms for proof_01");
    assert_eq!(ax_12, 0, "expected 0 axioms for proof_12");
    seed.close().expect("close SeedCore");

    // Verify independent `holw-seed replay --cas <cas>` succeeds from genesis
    let replay_st = Command::new(&seed_bin)
        .args(["replay", "--cas", cas_dir.to_str().unwrap()])
        .output()
        .expect("run holw-seed replay");
    assert!(
        replay_st.status.success(),
        "holw-seed replay failed: {}",
        String::from_utf8_lossy(&replay_st.stderr)
    );

    let ptr_path = cas_dir.join("v2/active.ptr");
    let ptr_tmp = cas_dir.join("v2/active.ptr.tmp");
    let hp_hex = bytes_to_hex(&h_policy);
    let hc_hex = bytes_to_hex(&h_contract);
    let s0_hex = bytes_to_hex(&s_0);
    let s1_hex = bytes_to_hex(&s_1);
    let s2_hex = bytes_to_hex(&s_2);
    let s3_hex = bytes_to_hex(&s_3);

    let run_launcher = |cas: &Path, ptr: &Path, pol: &str, con: &str, cur: &str, new: &str, target: &str| {
        Command::new(&launcher_bin)
            .args([
                "--cas",
                cas.to_str().unwrap(),
                "--pointer",
                ptr.to_str().unwrap(),
                "--holw-seed",
                seed_bin.to_str().unwrap(),
                "--policy",
                pol,
                "--contract",
                con,
                "--cur",
                cur,
                "--new",
                new,
                "--target",
                target,
            ])
            .status()
            .expect("spawn launcher")
            .code()
            .unwrap_or(-1)
    };

    // Positive 1: Cold install (S_cur = 00..00 -> S_1)
    let rc_cold = run_launcher(&cas_dir, &ptr_path, &hp_hex, &hc_hex, &s0_hex, &s1_hex, &s1_hex);
    assert_eq!(rc_cold, 0, "cold install should succeed");
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s1_hex);
    assert!(!ptr_tmp.exists(), "stray .tmp file after cold install");

    // Positive 2: Authorized upgrade (S_1 -> S_2)
    let rc_upg = run_launcher(&cas_dir, &ptr_path, &hp_hex, &hc_hex, &s1_hex, &s2_hex, &s2_hex);
    assert_eq!(rc_upg, 0, "authorized upgrade should succeed");
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);
    assert!(!ptr_tmp.exists(), "stray .tmp file after upgrade");

    // Positive 3: Relative pointer path (exercises dir_path = ".")
    let rc_rel = Command::new(&launcher_bin)
        .current_dir(tmp.path())
        .args([
            "--cas",
            cas_dir.to_str().unwrap(),
            "--pointer",
            "rel.ptr",
            "--holw-seed",
            seed_bin.to_str().unwrap(),
            "--policy",
            &hp_hex,
            "--contract",
            &hc_hex,
            "--cur",
            &s1_hex,
            "--new",
            &s2_hex,
            "--target",
            "rel_ok",
        ])
        .status()
        .expect("spawn launcher relative")
        .code()
        .unwrap_or(-1);
    assert_eq!(rc_rel, 0);
    assert_eq!(fs::read_to_string(tmp.path().join("rel.ptr")).unwrap(), "rel_ok");

    // Negative 1: Unadmitted ActivateAuthorized (S_2 -> S_3)
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &hp_hex, &hc_hex, &s2_hex, &s3_hex, "evil_unadmitted"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);
    assert!(!ptr_tmp.exists());

    // Negative 2: Wrong H_policy (1-byte flip)
    let mut bad_pol = h_policy.clone();
    bad_pol[0] ^= 0x01;
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &bytes_to_hex(&bad_pol), &hc_hex, &s1_hex, &s2_hex, "evil_pol"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 3: Wrong H_contract (1-byte flip)
    let mut bad_con = h_contract.clone();
    bad_con[127] ^= 0x80;
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &hp_hex, &bytes_to_hex(&bad_con), &s1_hex, &s2_hex, "evil_con"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 4: Stale S_cur mismatch (S_0 -> S_2 is not admitted)
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &hp_hex, &hc_hex, &s0_hex, &s2_hex, "evil_stale"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 5: Wrong S_new (1-byte flip)
    let mut bad_new = s_2.clone();
    bad_new[64] ^= 0x01;
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &hp_hex, &hc_hex, &s1_hex, &bytes_to_hex(&bad_new), "evil_new"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 6: Malformed odd-length hex -> exit 2, untouched
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, "abc", &hc_hex, &s1_hex, &s2_hex, "evil_odd"),
        2
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 7: Non-hex chars -> exit 2, untouched
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, "zzzz", &hc_hex, &s1_hex, &s2_hex, "evil_hex"),
        2
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 8: Oversized hex (> 2048 bytes) -> exit 2, untouched
    let huge_hex = "aa".repeat(2049);
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &huge_hex, &hc_hex, &s1_hex, &s2_hex, "evil_big"),
        2
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 9: Missing/invalid CLI args -> exit 2, untouched
    let rc_bad_cli = Command::new(&launcher_bin)
        .args(["--cas", cas_dir.to_str().unwrap()])
        .status()
        .expect("spawn bad cli")
        .code()
        .unwrap_or(-1);
    assert_eq!(rc_bad_cli, 2);
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 10: Failing holw-seed (non-existent CAS causes holw-seed exit 2) -> exit 1, untouched
    assert_eq!(
        run_launcher(&tmp.path().join("no_such_cas"), &ptr_path, &hp_hex, &hc_hex, &s1_hex, &s2_hex, "evil_err"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), s2_hex);

    // Negative 11: Tampered active.ptr content stays untouched on rejected activation
    fs::write(&ptr_path, "TAMPERED_SENTINEL").expect("write sentinel");
    assert_eq!(
        run_launcher(&cas_dir, &ptr_path, &hp_hex, &hc_hex, &s2_hex, &s3_hex, "evil_overwrite"),
        1
    );
    assert_eq!(fs::read_to_string(&ptr_path).unwrap(), "TAMPERED_SENTINEL");
    assert!(!ptr_tmp.exists());
}

// ============================================================================
// TEST 4: `effect_launcher.c` Positive & Fail-Closed Suite
// ============================================================================

fn encode_effect_frame(op: u8, rsv: [u8; 3], payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + payload.len());
    out.push(op);
    out.extend_from_slice(&rsv);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    out.extend_from_slice(payload);
    out
}

fn run_effect_launcher_with_input(
    bin: &Path,
    args: &[&str],
    input: &[u8],
    fb_file: Option<fs::File>,
) -> (i32, Vec<u8>) {
    let mut cmd = Command::new(bin);
    cmd.args(args).stdin(Stdio::piped()).stdout(Stdio::piped());
    if let Some(f) = fb_file {
        // fd 2 (stderr) is explicitly allowed by effect_launcher.c (`fb_fd >= 2`) and never logged to!
        cmd.stderr(Stdio::from(f));
    } else {
        cmd.stderr(Stdio::null());
    }
    let mut child = cmd.spawn().expect("spawn effect_launcher");
    {
        let mut stdin = child.stdin.take().expect("stdin");
        let _ = stdin.write_all(input);
    }
    let output = child.wait_with_output().expect("wait effect_launcher");
    (output.status.code().unwrap_or(-1), output.stdout)
}

#[test]
fn test_effect_launcher_positive_and_fail_closed() {
    let root = repo_root();
    let tmp = TempDir::new("effect_launcher");
    let eff_bin = tmp.path().join("effect_launcher");
    compile_c99_strict(&[
        root.join("specs/targets/wasm/effect_launcher.c")
            .to_str()
            .unwrap(),
        "-o",
        eff_bin.to_str().unwrap(),
    ]);

    let wal_path = tmp.path().join("wal.log");
    let fb_path = tmp.path().join("fb.raw");
    let wal_str = wal_path.to_str().unwrap();

    // Full 1280x1024x4 = 5,242,880-byte Renderer framebuffer (proves zero-malloc static buffer fits 5 MiB)
    let mut frame_bytes = Vec::with_capacity(1280 * 1024 * 4);
    for chunk in 0..20_480u32 {
        for b in 0..=255u8 {
            frame_bytes.push(b.wrapping_add((chunk & 0xff) as u8));
        }
    }
    assert_eq!(frame_bytes.len(), 1280 * 1024 * 4);

    // Positive: WAL append + fsync + append_sync + Renderer present via inherited fd 2
    let mut req = Vec::new();
    req.extend_from_slice(&encode_effect_frame(1, [0, 0, 0], b"WAL_ENTRY_1\n"));
    req.extend_from_slice(&encode_effect_frame(2, [0, 0, 0], &1u32.to_le_bytes()));
    req.extend_from_slice(&encode_effect_frame(3, [0, 0, 0], b"WAL_ENTRY_2\n"));
    req.extend_from_slice(&encode_effect_frame(4, [0, 0, 0], &frame_bytes));

    let fb_file = fs::File::create(&fb_path).expect("create fb.raw");
    let (rc, stdout) = run_effect_launcher_with_input(
        &eff_bin,
        &["--wal", wal_str, "--fb-fd", "2"],
        &req,
        Some(fb_file),
    );
    assert_eq!(rc, 0, "effect_launcher positive flow failed");
    assert_eq!(
        stdout,
        vec![0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0]
    );
    let expected_wal = b"WAL_ENTRY_1\nWAL_ENTRY_2\n".to_vec();
    assert_eq!(fs::read(&wal_path).unwrap(), expected_wal);
    assert_eq!(fs::read(&fb_path).unwrap(), frame_bytes);

    // Negative 1: unknown opcode -> fail-closed exit 1 + error frame, WAL untouched
    let (rc, stdout) = run_effect_launcher_with_input(
        &eff_bin,
        &["--wal", wal_str],
        &encode_effect_frame(99, [0, 0, 0], b"x"),
        None,
    );
    assert_eq!(rc, 1);
    assert_eq!(stdout, vec![1, 99, 0, 0]);
    assert_eq!(fs::read(&wal_path).unwrap(), expected_wal);

    // Negative 2: OP_RENDER_PRESENT without --fb-fd -> exit 1 + error frame
    let (rc, stdout) = run_effect_launcher_with_input(
        &eff_bin,
        &["--wal", wal_str],
        &encode_effect_frame(4, [0, 0, 0], b"pixels"),
        None,
    );
    assert_eq!(rc, 1);
    assert_eq!(stdout, vec![1, 4, 0, 0]);

    // Negative 3: non-zero reserved header byte -> exit 1, WAL untouched
    let (rc, _) = run_effect_launcher_with_input(
        &eff_bin,
        &["--wal", wal_str],
        &encode_effect_frame(1, [1, 0, 0], b"BAD_RSV"),
        None,
    );
    assert_eq!(rc, 1);
    assert_eq!(fs::read(&wal_path).unwrap(), expected_wal);

    // Negative 4: --fb-fd 1 (stdout collision) & --fb-fd 0 (stdin collision) -> exit 2
    let (rc1, _) = run_effect_launcher_with_input(&eff_bin, &["--fb-fd", "1"], &[], None);
    let (rc0, _) = run_effect_launcher_with_input(&eff_bin, &["--fb-fd", "0"], &[], None);
    assert_eq!(rc1, 2);
    assert_eq!(rc0, 2);

    // Negative 5: truncated header (3 bytes) -> exit 1, WAL untouched
    let (rc, _) = run_effect_launcher_with_input(&eff_bin, &["--wal", wal_str], &[1, 0, 0], None);
    assert_eq!(rc, 1);
    assert_eq!(fs::read(&wal_path).unwrap(), expected_wal);

    // Negative 6: truncated payload -> exit 1, WAL untouched
    let mut trunc = vec![1u8, 0, 0, 0];
    trunc.extend_from_slice(&16u32.to_le_bytes());
    trunc.extend_from_slice(b"1234");
    let (rc, _) = run_effect_launcher_with_input(&eff_bin, &["--wal", wal_str], &trunc, None);
    assert_eq!(rc, 1);
    assert_eq!(fs::read(&wal_path).unwrap(), expected_wal);

    // Negative 7: oversized frame (> MAX_PAYLOAD_BYTES = 6_291_456) -> exit 1, WAL untouched
    let mut big_hdr = vec![1u8, 0, 0, 0];
    big_hdr.extend_from_slice(&6_291_457u32.to_le_bytes());
    let (rc, _) = run_effect_launcher_with_input(&eff_bin, &["--wal", wal_str], &big_hdr, None);
    assert_eq!(rc, 1);
    assert_eq!(fs::read(&wal_path).unwrap(), expected_wal);

    // Negative 8: zero-length OP_WAL_APPEND -> exit 1 + error frame
    let (rc, stdout) = run_effect_launcher_with_input(
        &eff_bin,
        &["--wal", wal_str],
        &encode_effect_frame(1, [0, 0, 0], b""),
        None,
    );
    assert_eq!(rc, 1);
    assert_eq!(stdout, vec![1, 1, 0, 0]);

    // Negative 9: path traversal / non-existent parent directory -> exit 1, zero writes
    let bad_wal = tmp.path().join("nonexistent/../no_such_dir/wal.log");
    let (rc, _) = run_effect_launcher_with_input(
        &eff_bin,
        &["--wal", bad_wal.to_str().unwrap()],
        &encode_effect_frame(1, [0, 0, 0], b"escape"),
        None,
    );
    assert_eq!(rc, 1);
    assert!(!bad_wal.exists());

    // Negative 10: no arguments -> exit 2
    let (rc, _) = run_effect_launcher_with_input(&eff_bin, &[], &[], None);
    assert_eq!(rc, 2);
}

// ============================================================================
// TEST 5: Pure-Rust Table-Driven `.hol` DetWasm Engine, `.wast` Runner & Diff Fuzz
// ============================================================================

const VT_I32: u8 = 0x7F;
const VT_I64: u8 = 0x7E;
const VT_V128: u8 = 0x7B;
const VT_UNKNOWN: u8 = 0xFF;

const T_UNREACHABLE: u16 = 1 << 0;
const T_DIV_ZERO: u16 = 1 << 1;
const T_INT_OVERFLOW: u16 = 1 << 2;
const T_OUT_OF_FUEL: u16 = 1 << 4;
const T_INDIRECT_MISMATCH: u16 = 1 << 5;
const T_BAD_BRANCH: u16 = 1 << 6;
const T_CALL_DEPTH: u16 = 1 << 7;

const REQ_MEM: u16 = 1 << 0;
const REQ_TABLE: u16 = 1 << 1;
const REQ_GLOBAL_MUT: u16 = 1 << 4;
const REQ_ALIGN: u16 = 1 << 8;
const REQ_LANE: u16 = 1 << 9;
const REQ_SHUFFLE: u16 = 1 << 10;

const IMM_NONE: u8 = 0;
const IMM_BLOCKTYPE: u8 = 1;
const IMM_U32: u8 = 2;
const IMM_S32: u8 = 3;
const IMM_S64: u8 = 4;
const IMM_MEMARG: u8 = 5;
const IMM_BR_TABLE: u8 = 6;
const IMM_CALL_INDIRECT: u8 = 7;
const IMM_V128_CONST: u8 = 8;
const IMM_LANEIDX: u8 = 9;
const IMM_SHUFFLE16: u8 = 10;
const IMM_VALTYPE_VEC: u8 = 11;
const IMM_ZERO_BYTE: u8 = 12;
const IMM_TWO_ZERO_BYTES: u8 = 13;

const CTRL_SIMPLE: u8 = 0;
const CTRL_UNREACHABLE: u8 = 1;
const CTRL_BLOCK: u8 = 2;
const CTRL_LOOP: u8 = 3;
const CTRL_IF: u8 = 4;
const CTRL_ELSE: u8 = 5;
const CTRL_END: u8 = 6;
const CTRL_BR: u8 = 7;
const CTRL_BR_IF: u8 = 8;
const CTRL_BR_TABLE: u8 = 9;
const CTRL_RETURN: u8 = 10;
const CTRL_CALL: u8 = 11;
const CTRL_CALL_INDIRECT: u8 = 12;
const CTRL_DROP: u8 = 13;
const CTRL_SELECT: u8 = 14;
const CTRL_SELECT_TYPED: u8 = 15;
const CTRL_LOCAL_GET: u8 = 16;
const CTRL_LOCAL_SET: u8 = 17;
const CTRL_LOCAL_TEE: u8 = 18;
const CTRL_GLOBAL_GET: u8 = 19;
const CTRL_GLOBAL_SET: u8 = 20;

#[derive(Debug, Clone)]
struct DecodeEntry {
    op_id: u16,
    imm_kind: u8,
    imm_param: u8,
}

#[derive(Debug, Clone)]
struct ValidateEntry {
    pop_types: Vec<u8>,
    push_types: Vec<u8>,
    req_mask: u16,
    ctrl_rule: u8,
}

#[derive(Debug, Clone)]
struct ExecEntry {
    lift_id: u32,
    math_id: u32,
    mw: u8,
    trap_mask: u16,
    sem_tag: u8,
}

struct HolWasmSpec {
    magic_version: Vec<u8>,
    section_order: HashMap<u8, (bool, u8)>,
    decode_table: HashMap<(u8, u16), DecodeEntry>,
    op_by_id: HashMap<u16, DecodeEntry>,
    allowed_valtypes: Vec<u8>,
    determinism_gate: Vec<(u8, u8, u16, u16)>,
    validate_table: HashMap<u16, ValidateEntry>,
    trap_table: HashMap<u8, &'static str>,
    mem_config: HashMap<u8, u16>,
    exec_table: HashMap<u16, ExecEntry>,
}

fn unfold_app(mut tm: &V2Term) -> (&V2Term, Vec<&V2Term>) {
    let mut args = Vec::new();
    while let V2Term::App(f, x) = tm {
        args.push(x.as_ref());
        tm = f.as_ref();
    }
    args.reverse();
    (tm, args)
}

fn resolve_const<'a>(mut tm: &'a V2Term, defs: &'a HashMap<u32, V2Term>) -> &'a V2Term {
    while let V2Term::Const(id, _) = tm {
        if let Some(rhs) = defs.get(id) {
            tm = rhs;
        } else {
            break;
        }
    }
    tm
}

fn dec_nib(tm: &V2Term) -> Result<u8, String> {
    if let V2Term::Const(id, _) = tm {
        if (C_NIB_BASE..C_NIB_BASE + 16).contains(id) {
            return Ok((*id - C_NIB_BASE) as u8);
        }
    }
    Err(format!("expected C_NIB_k, got {tm:?}"))
}

fn dec_byte(tm: &V2Term) -> Result<u8, String> {
    let (head, args) = unfold_app(tm);
    if matches!(head, V2Term::Const(C_B8, _)) && args.len() == 2 {
        Ok(dec_nib(args[0])? | (dec_nib(args[1])? << 4))
    } else {
        Err(format!("expected C_B8, got {tm:?}"))
    }
}

fn dec_u16(tm: &V2Term) -> Result<u16, String> {
    let (head, args) = unfold_app(tm);
    if let V2Term::Const(id, _) = head {
        if matches!(*id, 0x3019_000F | 0x3019_100F | 0x3019_200F) && args.len() == 2 {
            return Ok(u16::from(dec_byte(args[0])?) | (u16::from(dec_byte(args[1])?) << 8));
        }
    }
    Err(format!("expected NAT_OF_U16, got {tm:?}"))
}

fn dec_bool(tm: &V2Term) -> Result<bool, String> {
    match tm {
        V2Term::Const(C_BOOL_TRUE, _) => Ok(true),
        V2Term::Const(C_BOOL_FALSE, _) => Ok(false),
        _ => Err(format!("expected bool const, got {tm:?}")),
    }
}

fn dec_bytes(mut tm: &V2Term) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    loop {
        if matches!(tm, V2Term::Const(C_BNIL, _)) {
            return Ok(out);
        }
        let (head, args) = unfold_app(tm);
        if matches!(head, V2Term::Const(C_BCONS, _)) && args.len() == 2 {
            out.push(dec_byte(args[0])?);
            tm = args[1];
        } else {
            return Err(format!("expected Bytes literal, got {tm:?}"));
        }
    }
}

fn dec_list(mut tm: &V2Term) -> Result<Vec<&V2Term>, String> {
    let mut out = Vec::new();
    loop {
        if matches!(tm, V2Term::Const(C_LIST_NIL, _)) {
            return Ok(out);
        }
        let (head, args) = unfold_app(tm);
        if matches!(head, V2Term::Const(C_LIST_CONS, _)) && args.len() == 2 {
            out.push(args[0]);
            tm = args[1];
        } else {
            return Err(format!("expected List literal, got {tm:?}"));
        }
    }
}

fn dec_pair(tm: &V2Term) -> Result<(&V2Term, &V2Term), String> {
    let (head, args) = unfold_app(tm);
    if matches!(head, V2Term::Const(C_PAIR_MK, _)) && args.len() == 2 {
        Ok((args[0], args[1]))
    } else {
        Err(format!("expected PairMk, got {tm:?}"))
    }
}

fn trap_name_from_ext(ext: u32) -> Result<&'static str, String> {
    match ext {
        0x3017_0010 => Ok("Unreachable"),
        0x3017_0011 => Ok("DivByZero"),
        0x3017_0012 => Ok("IntOverflow"),
        0x3017_0013 => Ok("OobMemory"),
        0x3017_0014 => Ok("OutOfFuel"),
        0x3017_0015 => Ok("IndirectCallMismatch"),
        0x3017_0016 => Ok("BadBranch"),
        0x3017_0017 => Ok("CallStackExhausted"),
        0x3017_0018 => Ok("UndefTableElem"),
        other => Err(format!("unknown trap ext 0x{other:08x}")),
    }
}

impl HolWasmSpec {
    fn load(wasm_dir: &Path, verify_pin: bool) -> Result<Self, String> {
        let dec = fs::read_to_string(wasm_dir.join("decode.hol")).map_err(|e| e.to_string())?;
        let val = fs::read_to_string(wasm_dir.join("validate.hol")).map_err(|e| e.to_string())?;
        let exe = fs::read_to_string(wasm_dir.join("exec_wasm_op.hol")).map_err(|e| e.to_string())?;
        Self::from_sources(&dec, &val, &exe, verify_pin)
    }

    fn from_sources(dec_src: &str, val_src: &str, exe_src: &str, verify_pin: bool) -> Result<Self, String> {
        let dec_hf: HolV2File = parse_hol_v2(dec_src, verify_pin).map_err(|e| e.to_string())?;
        let val_hf: HolV2File = parse_hol_v2(val_src, verify_pin).map_err(|e| e.to_string())?;
        let exe_hf: HolV2File = parse_hol_v2(exe_src, verify_pin).map_err(|e| e.to_string())?;

        let mut defs: HashMap<u32, V2Term> = HashMap::new();
        for (label, hf, lo, hi) in [
            ("decode.hol", &dec_hf, 0x3019_0000u32, 0x3019_0FFFu32),
            ("validate.hol", &val_hf, 0x3019_1000u32, 0x3019_1FFFu32),
            ("exec_wasm_op.hol", &exe_hf, 0x3019_2000u32, 0x3019_2FFFu32),
        ] {
            for f in &hf.forms {
                let HolV2Form::Def { ext_id, rhs, .. } = f else {
                    return Err(format!("{label}: expected DefForm only"));
                };
                if !(*ext_id >= lo && *ext_id <= hi) {
                    return Err(format!("{label}: ext_id 0x{ext_id:08x} out of range"));
                }
                if defs.insert(*ext_id, rhs.clone()).is_some() {
                    return Err(format!("{label}: duplicate ext_id 0x{ext_id:08x}"));
                }
            }
        }

        // Verify canonical NAT_OF_U16 definition at 0x3019000F / 0x3019100F / 0x3019200F
        let tb = ty_byte();
        let expected_u16 = V2Term::abs(
            tb.clone(),
            V2Term::abs(
                tb.clone(),
                V2Term::app(
                    V2Term::app(
                        V2Term::const0(C_NAT_ADD),
                        V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(1, tb.clone())),
                    ),
                    V2Term::app(
                        V2Term::app(V2Term::const0(C_NAT_MUL), V2Term::const0(C_POW2_8)),
                        V2Term::app(V2Term::const0(C_BYTE_TO_NAT), V2Term::BVar(0, tb)),
                    ),
                ),
            ),
        );
        for uid in [0x3019_000F, 0x3019_100F, 0x3019_200F] {
            if defs.get(&uid) != Some(&expected_u16) {
                return Err(format!("missing or mutated NAT_OF_U16 at 0x{uid:08x}"));
            }
        }

        let magic_version = dec_bytes(&defs[&0x3019_0000])?;
        let mut section_order = HashMap::new();
        for item in dec_list(&defs[&0x3019_0001])? {
            let (h, args) = unfold_app(item);
            if !matches!(h, V2Term::Const(0x3019_0021, _)) || args.len() != 3 {
                return Err("malformed SEC_ROW".into());
            }
            section_order.insert(dec_byte(args[0])?, (dec_bool(args[1])?, dec_byte(args[2])?));
        }

        let mut decode_table = HashMap::new();
        let mut op_by_id = HashMap::new();
        for row_ref in dec_list(&defs[&0x3019_0FFF])? {
            let row = resolve_const(row_ref, &defs);
            let (h, args) = unfold_app(row);
            if !matches!(h, V2Term::Const(0x3019_0020, _)) || args.len() != 5 {
                return Err("malformed DEC_ROW".into());
            }
            let pfx = dec_byte(args[0])?;
            let code = dec_u16(args[1])?;
            let op_id = dec_u16(args[2])?;
            let imm_kind = dec_nib(resolve_const(args[3], &defs))?;
            let imm_param = dec_byte(args[4])?;
            let ent = DecodeEntry {
                op_id,
                imm_kind,
                imm_param,
            };
            if decode_table.insert((pfx, code), ent.clone()).is_some() {
                return Err(format!("duplicate decode wire entry ({pfx:#x}, {code:#x})"));
            }
            op_by_id.insert(op_id, ent);
        }

        let mut allowed_valtypes = Vec::new();
        for x in dec_list(&defs[&0x3019_1010])? {
            allowed_valtypes.push(dec_byte(resolve_const(x, &defs))?);
        }

        let mut determinism_gate = Vec::new();
        for g in dec_list(&defs[&0x3019_1012])? {
            let (h, args) = unfold_app(g);
            if !matches!(h, V2Term::Const(0x3019_1021, _)) || args.len() != 4 {
                return Err("malformed GATE_ROW".into());
            }
            determinism_gate.push((
                dec_byte(args[0])?,
                dec_byte(args[1])?,
                dec_u16(args[2])?,
                dec_u16(args[3])?,
            ));
        }

        let mut validate_table = HashMap::new();
        for row_ref in dec_list(&defs[&0x3019_1FFF])? {
            let row = resolve_const(row_ref, &defs);
            let (h, args) = unfold_app(row);
            if !matches!(h, V2Term::Const(0x3019_1020, _)) || args.len() != 5 {
                return Err("malformed VAL_ROW".into());
            }
            let op_id = dec_u16(args[0])?;
            let pops = dec_list(args[1])?
                .into_iter()
                .map(|x| dec_byte(resolve_const(x, &defs)))
                .collect::<Result<Vec<_>, _>>()?;
            let pushes = dec_list(args[2])?
                .into_iter()
                .map(|x| dec_byte(resolve_const(x, &defs)))
                .collect::<Result<Vec<_>, _>>()?;
            let req_mask = dec_u16(args[3])?;
            let ctrl_rule = dec_byte(resolve_const(args[4], &defs))?;
            validate_table.insert(
                op_id,
                ValidateEntry {
                    pop_types: pops,
                    push_types: pushes,
                    req_mask,
                    ctrl_rule,
                },
            );
        }

        let mut trap_table = HashMap::new();
        for item in dec_list(&defs[&0x3019_2000])? {
            let (bit_t, trap_t) = dec_pair(item)?;
            let V2Term::Const(ext, _) = trap_t else {
                return Err("bad trap const".into());
            };
            trap_table.insert(dec_byte(bit_t)?, trap_name_from_ext(*ext)?);
        }

        let mut mem_config = HashMap::new();
        for item in dec_list(&defs[&0x3019_2002])? {
            let (k_t, v_t) = dec_pair(item)?;
            mem_config.insert(dec_byte(k_t)?, dec_u16(v_t)?);
        }

        let mut exec_table = HashMap::new();
        for row_ref in dec_list(&defs[&0x3019_2FFF])? {
            let row = resolve_const(row_ref, &defs);
            let (h, args) = unfold_app(row);
            if !matches!(h, V2Term::Const(0x3019_2020, _)) || args.len() != 5 {
                return Err("malformed EXEC_ROW".into());
            }
            let op_id = dec_u16(args[0])?;
            let V2Term::App(lfn, larg) = args[1] else {
                return Err(format!("malformed lifted op for {op_id:#x}"));
            };
            let (V2Term::Const(lift_id, _), V2Term::Const(math_id, _)) = (lfn.as_ref(), larg.as_ref()) else {
                return Err(format!("malformed math const for {op_id:#x}"));
            };
            let mw = dec_byte(args[2])?;
            let trap_mask = dec_u16(args[3])?;
            let sem_tag = dec_nib(args[4])?;
            exec_table.insert(
                op_id,
                ExecEntry {
                    lift_id: *lift_id,
                    math_id: *math_id,
                    mw,
                    trap_mask,
                    sem_tag,
                },
            );
        }

        // Cross-table 1-to-1 bijection check
        let dec_ids: BTreeSet<u16> = op_by_id.keys().copied().collect();
        let val_ids: BTreeSet<u16> = validate_table.keys().copied().collect();
        let exe_ids: BTreeSet<u16> = exec_table.keys().copied().collect();
        if dec_ids != val_ids || dec_ids != exe_ids {
            return Err(format!(
                "opcode bijection mismatch: decode={}, validate={}, exec={}",
                dec_ids.len(),
                val_ids.len(),
                exe_ids.len()
            ));
        }

        Ok(Self {
            magic_version,
            section_order,
            decode_table,
            op_by_id,
            allowed_valtypes,
            determinism_gate,
            validate_table,
            trap_table,
            mem_config,
            exec_table,
        })
    }

    fn check_gate_op(&self, prefix: u8, code: u16) -> bool {
        self.determinism_gate
            .iter()
            .any(|&(cat, pfx, lo, hi)| (5..=11).contains(&cat) && pfx == prefix && (lo..=hi).contains(&code))
    }
}

// --- Table-driven Wasm binary decoder + validator + stateful interpreter ---

#[derive(Debug, Clone, PartialEq, Eq)]
enum Imm {
    None,
    BlockType(i64),
    U32(u32),
    S32(i32),
    S64(i64),
    MemArg(u32, u32),
    BrTable(Vec<u32>, u32),
    CallIndirect(u32, u32),
    V128([u8; 16]),
    Lane(u8),
    Shuffle([u8; 16]),
    ValTypeVec(Vec<u8>),
}

#[derive(Debug, Clone)]
struct Instr {
    op_id: u16,
    imm: Imm,
    block_params: Vec<u8>,
    block_results: Vec<u8>,
    else_pc: Option<usize>,
    end_pc: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FuncType {
    params: Vec<u8>,
    results: Vec<u8>,
}

struct GlobalDef {
    valtype: u8,
    mutable: bool,
    init_ops: Vec<Instr>,
}

struct ElemSeg {
    offset_ops: Vec<Instr>,
    func_indices: Vec<u32>,
}

struct DataSeg {
    offset_ops: Vec<Instr>,
    data: Vec<u8>,
}

struct FuncBody {
    type_idx: u32,
    local_types: Vec<u8>,
    ops: Vec<Instr>,
}

struct HolWasmModule {
    types: Vec<FuncType>,
    func_type_idxs: Vec<u32>,
    has_table: bool,
    table_min: u32,
    has_memory: bool,
    mem_min: u32,
    mem_max: Option<u32>,
    globals: Vec<GlobalDef>,
    exports: HashMap<String, (u8, u32)>,
    elems: Vec<ElemSeg>,
    funcs: Vec<FuncBody>,
    data_segs: Vec<DataSeg>,
}

struct BinReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }
    fn is_eof(&self) -> bool {
        self.pos >= self.data.len()
    }
    fn read_u8(&mut self) -> Result<u8, String> {
        let b = *self.data.get(self.pos).ok_or("unexpected EOF")?;
        self.pos += 1;
        Ok(b)
    }
    fn read_slice(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.pos.checked_add(n).ok_or("slice overflow")?;
        if end > self.data.len() {
            return Err("unexpected EOF".into());
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn read_u32(&mut self) -> Result<u32, String> {
        let mut res = 0u32;
        let mut shift = 0u32;
        for i in 0..5 {
            let b = self.read_u8()?;
            if i == 4 && (b & 0xF0) != 0 {
                return Err("u32 LEB128 overflow".into());
            }
            res |= u32::from(b & 0x7F) << shift;
            if (b & 0x80) == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err("u32 LEB128 too long".into())
    }
    fn read_s32(&mut self) -> Result<i32, String> {
        let mut res = 0i64;
        let mut shift = 0u32;
        for i in 0..5 {
            let b = self.read_u8()?;
            if i == 4 {
                let sign = (b & 0x08) != 0;
                let hi = b & 0xF0;
                if (!sign && hi != 0) || (sign && hi != 0x70) {
                    return Err("s32 LEB128 overflow".into());
                }
            }
            res |= i64::from(b & 0x7F) << shift;
            shift += 7;
            if (b & 0x80) == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0i64 << shift;
                }
                return Ok(res as i32);
            }
        }
        Err("s32 LEB128 too long".into())
    }
    fn read_s33(&mut self) -> Result<i64, String> {
        let mut res = 0i64;
        let mut shift = 0u32;
        for i in 0..5 {
            let b = self.read_u8()?;
            if i == 4 {
                let sign = (b & 0x10) != 0;
                let hi = b & 0xE0;
                if (!sign && hi != 0) || (sign && hi != 0x60) {
                    return Err("s33 LEB128 overflow".into());
                }
            }
            res |= i64::from(b & 0x7F) << shift;
            shift += 7;
            if (b & 0x80) == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0i64 << shift;
                }
                return Ok(res);
            }
        }
        Err("s33 LEB128 too long".into())
    }
    fn read_s64(&mut self) -> Result<i64, String> {
        let mut res = 0i64;
        let mut shift = 0u32;
        for i in 0..10 {
            let b = self.read_u8()?;
            if i == 9 {
                let sign = (b & 0x01) != 0;
                let hi = b & 0xFE;
                if (!sign && hi != 0) || (sign && hi != 0x7E) {
                    return Err("s64 LEB128 overflow".into());
                }
            }
            res |= i64::from(b & 0x7F) << shift;
            shift += 7;
            if (b & 0x80) == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0i64 << shift;
                }
                return Ok(res);
            }
        }
        Err("s64 LEB128 too long".into())
    }
    fn read_valtype(&mut self, spec: &HolWasmSpec) -> Result<u8, String> {
        let vt = self.read_u8()?;
        if !spec.allowed_valtypes.contains(&vt) {
            return Err(format!("forbidden valtype 0x{vt:02x}"));
        }
        Ok(vt)
    }
    fn read_limits(&mut self) -> Result<(u32, Option<u32>), String> {
        let flag = self.read_u8()?;
        match flag {
            0x00 => Ok((self.read_u32()?, None)),
            0x01 => {
                let min = self.read_u32()?;
                let max = self.read_u32()?;
                if min > max {
                    return Err("size minimum must not be greater than maximum".into());
                }
                Ok((min, Some(max)))
            }
            other => Err(format!("forbidden limits flag 0x{other:02x}")),
        }
    }
    fn read_expr(&mut self, spec: &HolWasmSpec) -> Result<Vec<Instr>, String> {
        let mut ops = Vec::new();
        let mut depth = 1usize;
        while depth > 0 {
            let b0 = self.read_u8()?;
            let (pfx, code) = if matches!(b0, 0xFB..=0xFE) {
                let sub = self.read_u32()?;
                if sub > u32::from(u16::MAX) {
                    return Err(format!("prefixed opcode 0x{b0:02x} {sub} unsupported"));
                }
                (b0, sub as u16)
            } else {
                (0u8, u16::from(b0))
            };
            if spec.check_gate_op(pfx, code) {
                return Err(format!("determinism gate rejected op ({pfx:#x}, {code:#x})"));
            }
            let ent = spec
                .decode_table
                .get(&(pfx, code))
                .ok_or_else(|| format!("unknown opcode ({pfx:#x}, {code:#x})"))?;
            let imm = match ent.imm_kind {
                IMM_NONE => Imm::None,
                IMM_BLOCKTYPE => {
                    let peek = *self.data.get(self.pos).ok_or("EOF in blocktype")?;
                    if peek == 0x40 || spec.allowed_valtypes.contains(&peek) {
                        self.pos += 1;
                        Imm::BlockType(-(i64::from(peek)))
                    } else {
                        let bt = self.read_s33()?;
                        if bt < 0 {
                            return Err("forbidden blocktype".into());
                        }
                        Imm::BlockType(bt)
                    }
                }
                IMM_U32 => Imm::U32(self.read_u32()?),
                IMM_S32 => Imm::S32(self.read_s32()?),
                IMM_S64 => Imm::S64(self.read_s64()?),
                IMM_MEMARG => {
                    let align = self.read_u32()?;
                    let offset = self.read_u32()?;
                    Imm::MemArg(align, offset)
                }
                IMM_BR_TABLE => {
                    let n = self.read_u32()? as usize;
                    let mut targets = Vec::with_capacity(n.min(1024));
                    for _ in 0..n {
                        targets.push(self.read_u32()?);
                    }
                    let def = self.read_u32()?;
                    Imm::BrTable(targets, def)
                }
                IMM_CALL_INDIRECT => {
                    let tidx = self.read_u32()?;
                    let tbl = self.read_u32()?;
                    Imm::CallIndirect(tidx, tbl)
                }
                IMM_V128_CONST => {
                    let mut arr = [0u8; 16];
                    arr.copy_from_slice(self.read_slice(16)?);
                    Imm::V128(arr)
                }
                IMM_LANEIDX => Imm::Lane(self.read_u8()?),
                IMM_SHUFFLE16 => {
                    let mut arr = [0u8; 16];
                    arr.copy_from_slice(self.read_slice(16)?);
                    Imm::Shuffle(arr)
                }
                IMM_VALTYPE_VEC => {
                    let n = self.read_u32()? as usize;
                    let mut v = Vec::with_capacity(n.min(64));
                    for _ in 0..n {
                        v.push(self.read_valtype(spec)?);
                    }
                    Imm::ValTypeVec(v)
                }
                IMM_ZERO_BYTE => {
                    if self.read_u8()? != 0 {
                        return Err("expected zero byte".into());
                    }
                    Imm::None
                }
                IMM_TWO_ZERO_BYTES => {
                    if self.read_u8()? != 0 || self.read_u8()? != 0 {
                        return Err("expected two zero bytes".into());
                    }
                    Imm::None
                }
                other => return Err(format!("unknown imm_kind {other}")),
            };
            if matches!(ent.op_id, 0x02..=0x04) {
                depth += 1;
            } else if ent.op_id == 0x0B {
                depth -= 1;
            }
            ops.push(Instr {
                op_id: ent.op_id,
                imm,
                block_params: Vec::new(),
                block_results: Vec::new(),
                else_pc: None,
                end_pc: None,
            });
        }
        Ok(ops)
    }
}

fn decode_hol_module(bytes: &[u8], spec: &HolWasmSpec) -> Result<HolWasmModule, String> {
    if bytes.len() < 8 || bytes[..8] != spec.magic_version[..] {
        return Err("bad wasm magic/version".into());
    }
    let mut r = BinReader::new(&bytes[8..]);
    let mut types = Vec::new();
    let mut func_type_idxs = Vec::new();
    let mut has_table = false;
    let mut table_min = 0u32;
    let mut has_memory = false;
    let mut mem_min = 0u32;
    let mut mem_max = None;
    let mut globals = Vec::new();
    let mut exports = HashMap::new();
    let mut elems = Vec::new();
    let mut funcs = Vec::new();
    let mut data_segs = Vec::new();
    let mut last_rank = 0u8;

    while !r.is_eof() {
        let sid = r.read_u8()?;
        let slen = r.read_u32()? as usize;
        let payload = r.read_slice(slen)?;
        let &(allowed, rank) = spec
            .section_order
            .get(&sid)
            .ok_or_else(|| format!("unknown section {sid}"))?;
        if !allowed {
            return Err(format!("forbidden section {sid}"));
        }
        if sid != 0 {
            if rank <= last_rank {
                return Err("out-of-order or duplicate section".into());
            }
            last_rank = rank;
        }
        let mut sr = BinReader::new(payload);
        match sid {
            0 => continue,
            1 => {
                let n = sr.read_u32()? as usize;
                for _ in 0..n {
                    if sr.read_u8()? != 0x60 {
                        return Err("expected 0x60 func type".into());
                    }
                    let np = sr.read_u32()? as usize;
                    let mut params = Vec::with_capacity(np);
                    for _ in 0..np {
                        params.push(sr.read_valtype(spec)?);
                    }
                    let nr = sr.read_u32()? as usize;
                    let mut results = Vec::with_capacity(nr);
                    for _ in 0..nr {
                        results.push(sr.read_valtype(spec)?);
                    }
                    types.push(FuncType { params, results });
                }
            }
            3 => {
                let n = sr.read_u32()? as usize;
                for _ in 0..n {
                    let tidx = sr.read_u32()?;
                    if tidx as usize >= types.len() {
                        return Err("unknown type index".into());
                    }
                    func_type_idxs.push(tidx);
                }
            }
            4 => {
                let n = sr.read_u32()?;
                if n > 1 {
                    return Err("multiple tables unsupported".into());
                }
                if n == 1 {
                    if sr.read_u8()? != 0x70 {
                        return Err("table elemtype must be funcref".into());
                    }
                    let (tmin, _) = sr.read_limits()?;
                    has_table = true;
                    table_min = tmin;
                }
            }
            5 => {
                let n = sr.read_u32()?;
                if n > 1 {
                    return Err("multiple memories unsupported".into());
                }
                if n == 1 {
                    let (mmin, mmax) = sr.read_limits()?;
                    has_memory = true;
                    mem_min = mmin;
                    mem_max = mmax;
                }
            }
            6 => {
                let n = sr.read_u32()? as usize;
                for _ in 0..n {
                    let vt = sr.read_valtype(spec)?;
                    let mut_b = sr.read_u8()?;
                    if mut_b > 1 {
                        return Err("invalid global mutability".into());
                    }
                    let init_ops = sr.read_expr(spec)?;
                    globals.push(GlobalDef {
                        valtype: vt,
                        mutable: mut_b == 1,
                        init_ops,
                    });
                }
            }
            7 => {
                let n = sr.read_u32()? as usize;
                for _ in 0..n {
                    let nlen = sr.read_u32()? as usize;
                    let name = String::from_utf8(sr.read_slice(nlen)?.to_vec())
                        .map_err(|_| "invalid utf8 export name")?;
                    let kind = sr.read_u8()?;
                    let idx = sr.read_u32()?;
                    if exports.insert(name, (kind, idx)).is_some() {
                        return Err("duplicate export name".into());
                    }
                }
            }
            9 => {
                let n = sr.read_u32()? as usize;
                for _ in 0..n {
                    let flags = sr.read_u32()?;
                    if flags != 0 {
                        return Err("unsupported elem segment flags".into());
                    }
                    let offset_ops = sr.read_expr(spec)?;
                    let cnt = sr.read_u32()? as usize;
                    let mut func_indices = Vec::with_capacity(cnt);
                    for _ in 0..cnt {
                        func_indices.push(sr.read_u32()?);
                    }
                    elems.push(ElemSeg {
                        offset_ops,
                        func_indices,
                    });
                }
            }
            10 => {
                let n = sr.read_u32()? as usize;
                if n != func_type_idxs.len() {
                    return Err("code/function section count mismatch".into());
                }
                for (fi, &tidx) in func_type_idxs.iter().enumerate() {
                    let blen = sr.read_u32()? as usize;
                    let body = sr.read_slice(blen)?;
                    let mut br = BinReader::new(body);
                    let ng = br.read_u32()? as usize;
                    let mut local_types = Vec::new();
                    for _ in 0..ng {
                        let cnt = br.read_u32()? as usize;
                        let vt = br.read_valtype(spec)?;
                        if local_types.len().saturating_add(cnt) > 65_536 {
                            return Err("too many locals".into());
                        }
                        local_types.resize(local_types.len() + cnt, vt);
                    }
                    let ops = br.read_expr(spec)?;
                    if !br.is_eof() {
                        return Err(format!("trailing bytes in func {fi}"));
                    }
                    funcs.push(FuncBody {
                        type_idx: tidx,
                        local_types,
                        ops,
                    });
                }
            }
            11 => {
                let n = sr.read_u32()? as usize;
                for _ in 0..n {
                    let flags = sr.read_u32()?;
                    if flags != 0 {
                        return Err("unsupported data segment flags".into());
                    }
                    let offset_ops = sr.read_expr(spec)?;
                    let dlen = sr.read_u32()? as usize;
                    let data = sr.read_slice(dlen)?.to_vec();
                    data_segs.push(DataSeg { offset_ops, data });
                }
            }
            12 => {
                let _ = sr.read_u32()?;
            }
            _ => return Err(format!("unsupported section {sid}")),
        }
        if !sr.is_eof() {
            return Err(format!("trailing bytes in section {sid}"));
        }
    }
    if funcs.len() != func_type_idxs.len() {
        return Err("missing code section".into());
    }
    Ok(HolWasmModule {
        types,
        func_type_idxs,
        has_table,
        table_min,
        has_memory,
        mem_min,
        mem_max,
        globals,
        exports,
        elems,
        funcs,
        data_segs,
    })
}

fn validate_hol_module(mod_: &mut HolWasmModule, spec: &HolWasmSpec) -> Result<(), String> {
    struct CtrlFrame {
        kind: u16,
        start_types: Vec<u8>,
        end_types: Vec<u8>,
        height: usize,
        unreachable: bool,
        pc: Option<usize>,
        else_pc: Option<usize>,
    }
    impl CtrlFrame {
        fn label_types(&self) -> &[u8] {
            if self.kind == 0x03 {
                &self.start_types
            } else {
                &self.end_types
            }
        }
    }

    for fi in 0..mod_.funcs.len() {
        let tidx = mod_.funcs[fi].type_idx as usize;
        let ft = mod_.types[tidx].clone();
        let mut all_locals = ft.params.clone();
        all_locals.extend_from_slice(&mod_.funcs[fi].local_types);

        let mut vals: Vec<u8> = Vec::new();
        let mut ctrls = vec![CtrlFrame {
            kind: 0x02,
            start_types: Vec::new(),
            end_types: ft.results.clone(),
            height: 0,
            unreachable: false,
            pc: None,
            else_pc: None,
        }];

        let pop_val = |vals: &mut Vec<u8>, ctrls: &[CtrlFrame], expect: Option<u8>| -> Result<u8, String> {
            let f = ctrls.last().ok_or("empty ctrl stack")?;
            if vals.len() == f.height && f.unreachable {
                return Ok(expect.unwrap_or(VT_UNKNOWN));
            }
            if vals.len() <= f.height {
                return Err("type mismatch: stack underflow".into());
            }
            let actual = vals.pop().unwrap();
            if let Some(e) = expect {
                if actual != VT_UNKNOWN && e != VT_UNKNOWN && actual != e {
                    return Err(format!("type mismatch: got 0x{actual:02x}, expected 0x{e:02x}"));
                }
            }
            Ok(if actual == VT_UNKNOWN {
                expect.unwrap_or(VT_UNKNOWN)
            } else {
                actual
            })
        };

        let pop_vals = |vals: &mut Vec<u8>, ctrls: &[CtrlFrame], ts: &[u8]| -> Result<Vec<u8>, String> {
            let mut res = Vec::with_capacity(ts.len());
            for &t in ts.iter().rev() {
                res.push(pop_val(vals, ctrls, Some(t))?);
            }
            res.reverse();
            Ok(res)
        };

        let n_ops = mod_.funcs[fi].ops.len();
        for pc in 0..n_ops {
            let (op_id, imm) = {
                let ins = &mod_.funcs[fi].ops[pc];
                (ins.op_id, ins.imm.clone())
            };
            let dent = &spec.op_by_id[&op_id];
            let vent = &spec.validate_table[&op_id];
            let req = vent.req_mask;

            if (req & REQ_MEM) != 0 && !mod_.has_memory {
                return Err("unknown memory".into());
            }
            if (req & REQ_TABLE) != 0 && !mod_.has_table {
                return Err("unknown table".into());
            }
            if (req & REQ_ALIGN) != 0 {
                if let Imm::MemArg(align, _) = imm {
                    if align > u32::from(dent.imm_param) {
                        return Err("alignment must not be larger than natural".into());
                    }
                }
            }
            if (req & REQ_LANE) != 0 {
                if let Imm::Lane(l) = imm {
                    if l >= dent.imm_param {
                        return Err("invalid lane index".into());
                    }
                }
            }
            if (req & REQ_SHUFFLE) != 0 {
                if let Imm::Shuffle(lanes) = imm {
                    if lanes.iter().any(|&l| l >= dent.imm_param) {
                        return Err("invalid shuffle lane index".into());
                    }
                }
            }

            match vent.ctrl_rule {
                CTRL_SIMPLE => {
                    pop_vals(&mut vals, &ctrls, &vent.pop_types)?;
                    vals.extend_from_slice(&vent.push_types);
                }
                CTRL_UNREACHABLE => {
                    let f = ctrls.last_mut().unwrap();
                    vals.truncate(f.height);
                    f.unreachable = true;
                }
                CTRL_BLOCK | CTRL_LOOP | CTRL_IF => {
                    if vent.ctrl_rule == CTRL_IF {
                        pop_vals(&mut vals, &ctrls, &vent.pop_types)?;
                    }
                    let Imm::BlockType(bt) = imm else {
                        return Err("expected blocktype".into());
                    };
                    let (bp, br) = if bt == -0x40 {
                        (Vec::new(), Vec::new())
                    } else if bt < 0 {
                        (Vec::new(), vec![(-bt) as u8])
                    } else {
                        let ft_b = mod_
                            .types
                            .get(bt as usize)
                            .ok_or("unknown blocktype index")?;
                        (ft_b.params.clone(), ft_b.results.clone())
                    };
                    pop_vals(&mut vals, &ctrls, &bp)?;
                    mod_.funcs[fi].ops[pc].block_params = bp.clone();
                    mod_.funcs[fi].ops[pc].block_results = br.clone();
                    ctrls.push(CtrlFrame {
                        kind: op_id,
                        start_types: bp.clone(),
                        end_types: br,
                        height: vals.len(),
                        unreachable: false,
                        pc: Some(pc),
                        else_pc: None,
                    });
                    vals.extend_from_slice(&bp);
                }
                CTRL_ELSE => {
                    if ctrls.len() <= 1 || ctrls.last().unwrap().kind != 0x04 {
                        return Err("unexpected else".into());
                    }
                    let frame = ctrls.pop().unwrap();
                    pop_vals(&mut vals, &[CtrlFrame {
                        kind: frame.kind,
                        start_types: frame.start_types.clone(),
                        end_types: frame.end_types.clone(),
                        height: frame.height,
                        unreachable: frame.unreachable,
                        pc: frame.pc,
                        else_pc: frame.else_pc,
                    }], &frame.end_types)?;
                    if vals.len() != frame.height {
                        return Err("type mismatch at else".into());
                    }
                    if let Some(if_pc) = frame.pc {
                        mod_.funcs[fi].ops[if_pc].else_pc = Some(pc);
                    }
                    vals.extend_from_slice(&frame.start_types);
                    ctrls.push(CtrlFrame {
                        kind: 0x05,
                        start_types: frame.start_types,
                        end_types: frame.end_types,
                        height: frame.height,
                        unreachable: false,
                        pc: frame.pc,
                        else_pc: Some(pc),
                    });
                }
                CTRL_END => {
                    let frame = ctrls.pop().ok_or("unexpected end")?;
                    pop_vals(&mut vals, &[CtrlFrame {
                        kind: frame.kind,
                        start_types: frame.start_types.clone(),
                        end_types: frame.end_types.clone(),
                        height: frame.height,
                        unreachable: frame.unreachable,
                        pc: frame.pc,
                        else_pc: frame.else_pc,
                    }], &frame.end_types)?;
                    if vals.len() != frame.height {
                        return Err("type mismatch at end".into());
                    }
                    if frame.kind == 0x04 && frame.start_types != frame.end_types {
                        return Err("if without else must have identical param/result types".into());
                    }
                    if let Some(fpc) = frame.pc {
                        mod_.funcs[fi].ops[fpc].end_pc = Some(pc);
                    }
                    if let Some(epc) = frame.else_pc {
                        mod_.funcs[fi].ops[epc].end_pc = Some(pc);
                    }
                    vals.extend_from_slice(&frame.end_types);
                }
                CTRL_BR => {
                    let Imm::U32(lbl) = imm else { return Err("expected br label".into()); };
                    let lu = lbl as usize;
                    if lu >= ctrls.len() {
                        return Err("unknown label".into());
                    }
                    let lt = ctrls[ctrls.len() - 1 - lu].label_types().to_vec();
                    pop_vals(&mut vals, &ctrls, &lt)?;
                    let f = ctrls.last_mut().unwrap();
                    vals.truncate(f.height);
                    f.unreachable = true;
                }
                CTRL_BR_IF => {
                    let Imm::U32(lbl) = imm else { return Err("expected br_if label".into()); };
                    let lu = lbl as usize;
                    if lu >= ctrls.len() {
                        return Err("unknown label".into());
                    }
                    pop_vals(&mut vals, &ctrls, &vent.pop_types)?;
                    let lt = ctrls[ctrls.len() - 1 - lu].label_types().to_vec();
                    pop_vals(&mut vals, &ctrls, &lt)?;
                    vals.extend_from_slice(&lt);
                }
                CTRL_BR_TABLE => {
                    let Imm::BrTable(targets, default) = imm else {
                        return Err("expected br_table".into());
                    };
                    pop_vals(&mut vals, &ctrls, &vent.pop_types)?;
                    if (default as usize) >= ctrls.len() {
                        return Err("unknown label".into());
                    }
                    let def_lt = ctrls[ctrls.len() - 1 - default as usize].label_types().to_vec();
                    for lbl in targets {
                        if (lbl as usize) >= ctrls.len() {
                            return Err("unknown label".into());
                        }
                        let lt = ctrls[ctrls.len() - 1 - lbl as usize].label_types().to_vec();
                        if lt.len() != def_lt.len() {
                            return Err("br_table target arity mismatch".into());
                        }
                        let popped = pop_vals(&mut vals, &ctrls, &lt)?;
                        vals.extend_from_slice(&popped);
                    }
                    pop_vals(&mut vals, &ctrls, &def_lt)?;
                    let f = ctrls.last_mut().unwrap();
                    vals.truncate(f.height);
                    f.unreachable = true;
                }
                CTRL_RETURN => {
                    let rt = ctrls[0].end_types.clone();
                    pop_vals(&mut vals, &ctrls, &rt)?;
                    let f = ctrls.last_mut().unwrap();
                    vals.truncate(f.height);
                    f.unreachable = true;
                }
                CTRL_CALL => {
                    let Imm::U32(fidx) = imm else { return Err("expected call idx".into()); };
                    if (fidx as usize) >= mod_.funcs.len() {
                        return Err("unknown function".into());
                    }
                    let cft = &mod_.types[mod_.func_type_idxs[fidx as usize] as usize];
                    pop_vals(&mut vals, &ctrls, &cft.params)?;
                    vals.extend_from_slice(&cft.results);
                }
                CTRL_CALL_INDIRECT => {
                    let Imm::CallIndirect(tidx, tbl) = imm else {
                        return Err("expected call_indirect".into());
                    };
                    if tbl != 0 || !mod_.has_table {
                        return Err("unknown table".into());
                    }
                    let cft = mod_.types.get(tidx as usize).ok_or("unknown type")?;
                    pop_vals(&mut vals, &ctrls, &vent.pop_types)?;
                    pop_vals(&mut vals, &ctrls, &cft.params)?;
                    vals.extend_from_slice(&cft.results);
                }
                CTRL_DROP => {
                    pop_val(&mut vals, &ctrls, None)?;
                }
                CTRL_SELECT => {
                    pop_val(&mut vals, &ctrls, Some(VT_I32))?;
                    let t1 = pop_val(&mut vals, &ctrls, None)?;
                    let t2 = pop_val(&mut vals, &ctrls, None)?;
                    if t1 != VT_UNKNOWN && t2 != VT_UNKNOWN && t1 != t2 {
                        return Err("type mismatch in select".into());
                    }
                    vals.push(if t1 != VT_UNKNOWN { t1 } else { t2 });
                }
                CTRL_SELECT_TYPED => {
                    let Imm::ValTypeVec(tv) = imm else { return Err("expected valtype vec".into()); };
                    if tv.len() != 1 {
                        return Err("invalid typed select arity".into());
                    }
                    let vt = tv[0];
                    pop_val(&mut vals, &ctrls, Some(VT_I32))?;
                    pop_val(&mut vals, &ctrls, Some(vt))?;
                    pop_val(&mut vals, &ctrls, Some(vt))?;
                    vals.push(vt);
                }
                CTRL_LOCAL_GET => {
                    let Imm::U32(li) = imm else { return Err("expected local idx".into()); };
                    let vt = *all_locals.get(li as usize).ok_or("unknown local")?;
                    vals.push(vt);
                }
                CTRL_LOCAL_SET => {
                    let Imm::U32(li) = imm else { return Err("expected local idx".into()); };
                    let vt = *all_locals.get(li as usize).ok_or("unknown local")?;
                    pop_val(&mut vals, &ctrls, Some(vt))?;
                }
                CTRL_LOCAL_TEE => {
                    let Imm::U32(li) = imm else { return Err("expected local idx".into()); };
                    let vt = *all_locals.get(li as usize).ok_or("unknown local")?;
                    pop_val(&mut vals, &ctrls, Some(vt))?;
                    vals.push(vt);
                }
                CTRL_GLOBAL_GET => {
                    let Imm::U32(gi) = imm else { return Err("expected global idx".into()); };
                    let g = mod_.globals.get(gi as usize).ok_or("unknown global")?;
                    vals.push(g.valtype);
                }
                CTRL_GLOBAL_SET => {
                    let Imm::U32(gi) = imm else { return Err("expected global idx".into()); };
                    let g = mod_.globals.get(gi as usize).ok_or("unknown global")?;
                    if (req & REQ_GLOBAL_MUT) != 0 && !g.mutable {
                        return Err("global is immutable".into());
                    }
                    pop_val(&mut vals, &ctrls, Some(g.valtype))?;
                }
                other => return Err(format!("unknown ctrl_rule {other}")),
            }
        }
        if !ctrls.is_empty() {
            return Err("unclosed control frame".into());
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HVal {
    I32(u32),
    I64(u64),
    V128([u8; 16]),
}

impl HVal {
    fn as_i32(self) -> u32 {
        match self {
            HVal::I32(v) => v,
            _ => panic!("expected i32, got {self:?}"),
        }
    }
    fn as_i64(self) -> u64 {
        match self {
            HVal::I64(v) => v,
            _ => panic!("expected i64, got {self:?}"),
        }
    }
    fn as_v128(self) -> [u8; 16] {
        match self {
            HVal::V128(v) => v,
            _ => panic!("expected v128, got {self:?}"),
        }
    }
    fn zero(vt: u8) -> Self {
        match vt {
            VT_I32 => HVal::I32(0),
            VT_I64 => HVal::I64(0),
            VT_V128 => HVal::V128([0u8; 16]),
            _ => HVal::I32(0),
        }
    }
    fn to_core(self) -> CoreVal {
        match self {
            HVal::I32(v) => CoreVal::I32(v),
            HVal::I64(v) => CoreVal::I64(v),
            HVal::V128(v) => CoreVal::V128(v),
        }
    }
}

struct LazyMem {
    pages: u32,
    max_pages: u32,
    page_size: usize,
    page_map: HashMap<usize, Vec<u8>>,
}

impl LazyMem {
    fn new(min_pages: u32, max_pages: u32, page_size: usize) -> Self {
        Self {
            pages: min_pages,
            max_pages,
            page_size,
            page_map: HashMap::new(),
        }
    }
    fn check_bounds(&self, ea: u64, width: usize) -> Result<(), &'static str> {
        let total = u64::from(self.pages) * (self.page_size as u64);
        if ea.checked_add(width as u64).is_none_or(|end| end > total) {
            return Err("OobMemory");
        }
        Ok(())
    }
    fn read(&self, ea: u64, width: usize) -> Result<Vec<u8>, &'static str> {
        self.check_bounds(ea, width)?;
        let mut out = vec![0u8; width];
        let ps = self.page_size as u64;
        let mut cur = ea;
        let mut dst = 0usize;
        let mut rem = width;
        while rem > 0 {
            let p = (cur / ps) as usize;
            let off = (cur % ps) as usize;
            let take = rem.min(self.page_size - off);
            if let Some(pg) = self.page_map.get(&p) {
                out[dst..dst + take].copy_from_slice(&pg[off..off + take]);
            }
            cur += take as u64;
            dst += take;
            rem -= take;
        }
        Ok(out)
    }
    fn write(&mut self, ea: u64, data: &[u8]) -> Result<(), &'static str> {
        self.check_bounds(ea, data.len())?;
        let ps = self.page_size as u64;
        let mut cur = ea;
        let mut src = 0usize;
        let mut rem = data.len();
        while rem > 0 {
            let p = (cur / ps) as usize;
            let off = (cur % ps) as usize;
            let take = rem.min(self.page_size - off);
            let pg = self
                .page_map
                .entry(p)
                .or_insert_with(|| vec![0u8; self.page_size]);
            pg[off..off + take].copy_from_slice(&data[src..src + take]);
            cur += take as u64;
            src += take;
            rem -= take;
        }
        Ok(())
    }
    fn grow(&mut self, delta: u32) -> u32 {
        match self.pages.checked_add(delta) {
            Some(np) if np <= self.max_pages => {
                let old = self.pages;
                self.pages = np;
                old
            }
            _ => u32::MAX,
        }
    }
}

struct HolWasmInstance<'a> {
    mod_: HolWasmModule,
    spec: &'a HolWasmSpec,
    globals: Vec<HVal>,
    table: Vec<Option<u32>>,
    mem: Option<LazyMem>,
    max_call_depth: usize,
}

impl<'a> HolWasmInstance<'a> {
    fn instantiate(wasm_bytes: &[u8], spec: &'a HolWasmSpec) -> Result<Self, String> {
        let mut mod_ = decode_hol_module(wasm_bytes, spec)?;
        validate_hol_module(&mut mod_, spec)?;
        let page_size = 1usize << spec.mem_config.get(&1).copied().unwrap_or(16);
        let spec_max_pages = 1u32 << spec.mem_config.get(&2).copied().unwrap_or(16);
        let max_call_depth = spec.mem_config.get(&5).copied().unwrap_or(256) as usize;

        let mut globals = Vec::new();
        for g in &mod_.globals {
            globals.push(Self::eval_const_expr(&g.init_ops, &globals));
        }

        let mut table = if mod_.has_table {
            vec![None; mod_.table_min as usize]
        } else {
            Vec::new()
        };
        for seg in &mod_.elems {
            let off = Self::eval_const_expr(&seg.offset_ops, &globals).as_i32() as usize;
            if off.saturating_add(seg.func_indices.len()) > table.len() {
                return Err("OobMemory".into());
            }
            for (i, &fidx) in seg.func_indices.iter().enumerate() {
                table[off + i] = Some(fidx);
            }
        }

        let mut mem = if mod_.has_memory {
            let mmax = mod_.mem_max.map_or(spec_max_pages, |m| m.min(spec_max_pages));
            Some(LazyMem::new(mod_.mem_min, mmax, page_size))
        } else {
            None
        };
        if let Some(m) = mem.as_mut() {
            for seg in &mod_.data_segs {
                let off = u64::from(Self::eval_const_expr(&seg.offset_ops, &globals).as_i32());
                m.write(off, &seg.data).map_err(String::from)?;
            }
        }

        Ok(Self {
            mod_,
            spec,
            globals,
            table,
            mem,
            max_call_depth,
        })
    }

    fn eval_const_expr(ops: &[Instr], globals: &[HVal]) -> HVal {
        let mut stack = Vec::new();
        for ins in ops {
            match ins.op_id {
                0x0B => break,
                0x41 => {
                    if let Imm::S32(v) = ins.imm {
                        stack.push(HVal::I32(v as u32));
                    }
                }
                0x42 => {
                    if let Imm::S64(v) = ins.imm {
                        stack.push(HVal::I64(v as u64));
                    }
                }
                0x020C => {
                    if let Imm::V128(v) = ins.imm {
                        stack.push(HVal::V128(v));
                    }
                }
                0x23 => {
                    if let Imm::U32(gi) = ins.imm {
                        stack.push(globals[gi as usize]);
                    }
                }
                _ => {}
            }
        }
        stack[0]
    }

    fn trap(&self, bit: u8) -> &'static str {
        self.spec.trap_table.get(&bit).copied().unwrap_or("Trap")
    }

    fn invoke(&mut self, export_name: &str, args: &[HVal], mut fuel: i64) -> Result<Vec<HVal>, &'static str> {
        let &(kind, fidx) = self.mod_.exports.get(export_name).ok_or("BadFunc")?;
        if kind != 0 {
            return Err("BadFunc");
        }
        struct RtLabel {
            is_loop: bool,
            target_pc: usize,
            stack_height: usize,
            arity: usize,
            is_func: bool,
        }
        struct RtFrame {
            fidx: usize,
            locs: Vec<HVal>,
            lbls: Vec<RtLabel>,
            pc: usize,
        }

        let mut stack: Vec<HVal> = Vec::new();
        let make_frame = |mod_: &HolWasmModule, fidx: usize, fargs: &[HVal], sh: usize| -> RtFrame {
            let fb = &mod_.funcs[fidx];
            let ft = &mod_.types[fb.type_idx as usize];
            let mut locs = fargs.to_vec();
            for &vt in &fb.local_types {
                locs.push(HVal::zero(vt));
            }
            let lbls = vec![RtLabel {
                is_loop: false,
                target_pc: fb.ops.len(),
                stack_height: sh,
                arity: ft.results.len(),
                is_func: true,
            }];
            RtFrame {
                fidx,
                locs,
                lbls,
                pc: 0,
            }
        };

        let mut frames = vec![make_frame(&self.mod_, fidx as usize, args, 0)];

        while let Some(mut fr) = frames.pop() {
            let n_ops = self.mod_.funcs[fr.fidx].ops.len();
            let mut pushed_call = false;
            while fr.pc < n_ops {
                let ins = &self.mod_.funcs[fr.fidx].ops[fr.pc];
                fr.pc += 1;
                let ent = &self.spec.exec_table[&ins.op_id];
                let mid = ent.math_id;
                let hi = mid >> 16;

                if hi == 0x3017 {
                    match mid {
                        0x3017_0020 => {
                            if (ent.trap_mask & T_UNREACHABLE) != 0 {
                                return Err(self.trap(0));
                            }
                        }
                        0x3017_0021 => {}
                        0x3017_0022 => {
                            let base = stack.len() - ins.block_params.len();
                            fr.lbls.push(RtLabel {
                                is_loop: false,
                                target_pc: ins.end_pc.unwrap() + 1,
                                stack_height: base,
                                arity: ins.block_results.len(),
                                is_func: false,
                            });
                        }
                        0x3017_0023 => {
                            fuel -= 1;
                            if fuel <= 0 && (ent.trap_mask & T_OUT_OF_FUEL) != 0 {
                                return Err(self.trap(4));
                            }
                            let base = stack.len() - ins.block_params.len();
                            fr.lbls.push(RtLabel {
                                is_loop: true,
                                target_pc: fr.pc,
                                stack_height: base,
                                arity: ins.block_params.len(),
                                is_func: false,
                            });
                        }
                        0x3017_0024 => {
                            let cond = stack.pop().unwrap().as_i32();
                            let base = stack.len() - ins.block_params.len();
                            fr.lbls.push(RtLabel {
                                is_loop: false,
                                target_pc: ins.end_pc.unwrap() + 1,
                                stack_height: base,
                                arity: ins.block_results.len(),
                                is_func: false,
                            });
                            if cond == 0 {
                                if let Some(epc) = ins.else_pc {
                                    fr.pc = epc + 1;
                                } else {
                                    fr.lbls.pop();
                                    fr.pc = ins.end_pc.unwrap() + 1;
                                }
                            }
                        }
                        0x3017_0025 => {
                            fr.lbls.pop();
                            fr.pc = ins.end_pc.unwrap() + 1;
                        }
                        0x3017_0026 => {
                            let lbl = fr.lbls.pop().unwrap();
                            if lbl.is_func {
                                fr.pc = n_ops;
                                break;
                            }
                        }
                        0x3017_0027..=0x3017_0029 => {
                            let (take, depth) = match mid {
                                0x3017_0027 => {
                                    let Imm::U32(d) = ins.imm else { unreachable!() };
                                    (true, d as usize)
                                }
                                0x3017_0028 => {
                                    let cond = stack.pop().unwrap().as_i32();
                                    let Imm::U32(d) = ins.imm else { unreachable!() };
                                    (cond != 0, d as usize)
                                }
                                _ => {
                                    let idx = stack.pop().unwrap().as_i32() as usize;
                                    let Imm::BrTable(ref targets, def) = ins.imm else {
                                        unreachable!()
                                    };
                                    let d = targets.get(idx).copied().unwrap_or(def);
                                    (true, d as usize)
                                }
                            };
                            if take {
                                if depth >= fr.lbls.len() {
                                    if (ent.trap_mask & T_BAD_BRANCH) != 0 {
                                        return Err(self.trap(6));
                                    }
                                    return Err("BadBranch");
                                }
                                let t_idx = fr.lbls.len() - 1 - depth;
                                let (is_loop, target_pc, sh, arity, is_func) = {
                                    let tl = &fr.lbls[t_idx];
                                    (tl.is_loop, tl.target_pc, tl.stack_height, tl.arity, tl.is_func)
                                };
                                if arity > 0 {
                                    let carry = stack[stack.len() - arity..].to_vec();
                                    stack.truncate(sh);
                                    stack.extend_from_slice(&carry);
                                } else {
                                    stack.truncate(sh);
                                }
                                if is_loop {
                                    fuel -= 1;
                                    if fuel <= 0 {
                                        return Err(self.trap(4));
                                    }
                                    fr.lbls.truncate(t_idx + 1);
                                    fr.pc = target_pc;
                                } else {
                                    fr.lbls.truncate(t_idx);
                                    fr.pc = target_pc;
                                    if is_func {
                                        break;
                                    }
                                }
                            }
                        }
                        0x3017_002A => {
                            let arity = fr.lbls[0].arity;
                            let sh = fr.lbls[0].stack_height;
                            if arity > 0 {
                                let carry = stack[stack.len() - arity..].to_vec();
                                stack.truncate(sh);
                                stack.extend_from_slice(&carry);
                            } else {
                                stack.truncate(sh);
                            }
                            fr.lbls.clear();
                            fr.pc = n_ops;
                            break;
                        }
                        0x3017_002B | 0x3017_002C => {
                            fuel -= 1;
                            if fuel <= 0 && (ent.trap_mask & T_OUT_OF_FUEL) != 0 {
                                return Err(self.trap(4));
                            }
                            let callee_idx = if mid == 0x3017_002B {
                                let Imm::U32(fi) = ins.imm else { unreachable!() };
                                fi as usize
                            } else {
                                let Imm::CallIndirect(tidx, _) = ins.imm else { unreachable!() };
                                let elem_i = stack.pop().unwrap().as_i32() as usize;
                                let maybe_f = self.table.get(elem_i).copied().flatten();
                                let Some(fi) = maybe_f else {
                                    return Err(self.trap(8));
                                };
                                let exp_ft = &self.mod_.types[tidx as usize];
                                let act_ft = &self.mod_.types[self.mod_.func_type_idxs[fi as usize] as usize];
                                if exp_ft != act_ft && (ent.trap_mask & T_INDIRECT_MISMATCH) != 0 {
                                    return Err(self.trap(5));
                                }
                                fi as usize
                            };
                            if frames.len() + 1 >= self.max_call_depth && (ent.trap_mask & T_CALL_DEPTH) != 0 {
                                return Err(self.trap(7));
                            }
                            let n_p = self.mod_.types[self.mod_.func_type_idxs[callee_idx] as usize]
                                .params
                                .len();
                            let cargs = stack.split_off(stack.len() - n_p);
                            let child = make_frame(&self.mod_, callee_idx, &cargs, stack.len());
                            frames.push(fr);
                            frames.push(child);
                            pushed_call = true;
                            break;
                        }
                        0x3017_0030 => {
                            stack.pop();
                        }
                        0x3017_0031 | 0x3017_0032 => {
                            let c = stack.pop().unwrap().as_i32();
                            let v2 = stack.pop().unwrap();
                            let v1 = stack.pop().unwrap();
                            stack.push(if c != 0 { v1 } else { v2 });
                        }
                        0x3017_0033 => {
                            let Imm::U32(li) = ins.imm else { unreachable!() };
                            stack.push(fr.locs[li as usize]);
                        }
                        0x3017_0034 => {
                            let Imm::U32(li) = ins.imm else { unreachable!() };
                            fr.locs[li as usize] = stack.pop().unwrap();
                        }
                        0x3017_0035 => {
                            let Imm::U32(li) = ins.imm else { unreachable!() };
                            fr.locs[li as usize] = *stack.last().unwrap();
                        }
                        0x3017_0036 => {
                            let Imm::U32(gi) = ins.imm else { unreachable!() };
                            stack.push(self.globals[gi as usize]);
                        }
                        0x3017_0037 => {
                            let Imm::U32(gi) = ins.imm else { unreachable!() };
                            self.globals[gi as usize] = stack.pop().unwrap();
                        }
                        0x3017_0038 => {
                            let Imm::S32(v) = ins.imm else { unreachable!() };
                            stack.push(HVal::I32(v as u32));
                        }
                        0x3017_0039 => {
                            let Imm::S64(v) = ins.imm else { unreachable!() };
                            stack.push(HVal::I64(v as u64));
                        }
                        0x3017_003A => {
                            let Imm::V128(v) = ins.imm else { unreachable!() };
                            stack.push(HVal::V128(v));
                        }
                        _ => panic!("unhandled 0x3017 math_id 0x{mid:08x}"),
                    }
                } else if hi == 0x3014 {
                    let mem = self.mem.as_mut().unwrap();
                    match mid {
                        0x3014_0012 | 0x3014_0013 | 0x3014_0110..=0x3014_011A => {
                            let Imm::MemArg(_, off) = ins.imm else { unreachable!() };
                            let addr = u64::from(stack.pop().unwrap().as_i32());
                            let ea = addr + u64::from(off);
                            let raw = mem.read(ea, usize::from(ent.mw))?;
                            if mid == 0x3014_011A {
                                let mut arr = [0u8; 16];
                                arr.copy_from_slice(&raw);
                                stack.push(HVal::V128(arr));
                            } else {
                                let signed = ent.sem_tag == 2;
                                let v_u64 = match (raw.len(), signed) {
                                    (1, true) => raw[0] as i8 as i64 as u64,
                                    (1, false) => u64::from(raw[0]),
                                    (2, true) => i16::from_le_bytes([raw[0], raw[1]]) as i64 as u64,
                                    (2, false) => u64::from(u16::from_le_bytes([raw[0], raw[1]])),
                                    (4, true) => i32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as i64 as u64,
                                    (4, false) => u64::from(u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]])),
                                    (8, _) => u64::from_le_bytes(raw[..8].try_into().unwrap()),
                                    _ => unreachable!(),
                                };
                                if ent.lift_id == 0x3017_0066 {
                                    stack.push(HVal::I32(v_u64 as u32));
                                } else {
                                    stack.push(HVal::I64(v_u64));
                                }
                            }
                        }
                        0x3014_0016 | 0x3014_0017 | 0x3014_0120..=0x3014_0125 => {
                            let Imm::MemArg(_, off) = ins.imm else { unreachable!() };
                            let v = stack.pop().unwrap();
                            let addr = u64::from(stack.pop().unwrap().as_i32());
                            let ea = addr + u64::from(off);
                            if mid == 0x3014_0125 {
                                mem.write(ea, &v.as_v128())?;
                            } else {
                                let iv = match v {
                                    HVal::I32(x) => u64::from(x),
                                    HVal::I64(x) => x,
                                    _ => unreachable!(),
                                };
                                let raw = iv.to_le_bytes();
                                mem.write(ea, &raw[..usize::from(ent.mw)])?;
                            }
                        }
                        0x3014_0130 => stack.push(HVal::I32(mem.pages)),
                        0x3014_0018 => {
                            let delta = stack.pop().unwrap().as_i32();
                            stack.push(HVal::I32(mem.grow(delta)));
                        }
                        0x3014_0132 => {
                            let n = stack.pop().unwrap().as_i32() as usize;
                            let s = u64::from(stack.pop().unwrap().as_i32());
                            let d = u64::from(stack.pop().unwrap().as_i32());
                            mem.check_bounds(s, n)?;
                            mem.check_bounds(d, n)?;
                            if n > 0 {
                                let buf = mem.read(s, n)?;
                                mem.write(d, &buf)?;
                            }
                        }
                        0x3014_0133 => {
                            let n = stack.pop().unwrap().as_i32() as usize;
                            let val_b = stack.pop().unwrap().as_i32() as u8;
                            let d = u64::from(stack.pop().unwrap().as_i32());
                            mem.check_bounds(d, n)?;
                            if n > 0 {
                                mem.write(d, &vec![val_b; n])?;
                            }
                        }
                        _ => panic!("unhandled 0x3014 math_id 0x{mid:08x}"),
                    }
                } else if hi == 0x3013 {
                    self.exec_bv_math(mid, ent, &ins.imm, &mut stack)?;
                } else {
                    panic!("unknown math_id 0x{mid:08x}");
                }
            }
            if pushed_call {
                continue;
            }
        }
        Ok(stack)
    }

    fn exec_bv_math(
        &self,
        mid: u32,
        ent: &ExecEntry,
        imm: &Imm,
        stack: &mut Vec<HVal>,
    ) -> Result<(), &'static str> {
        let mw = u32::from(ent.mw);
        let tmask = ent.trap_mask;
        match mid {
            // --- Bv32 ---
            0x3013_0100 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I32(u32::from(a == 0)));
            }
            0x3013_0042 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(u32::from(a == b)));
            }
            0x3013_0102 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(u32::from(a != b)));
            }
            0x3013_0103 => {
                let (b, a) = (stack.pop().unwrap().as_i32() as i32, stack.pop().unwrap().as_i32() as i32);
                stack.push(HVal::I32(u32::from(a < b)));
            }
            0x3013_0043 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(u32::from(a < b)));
            }
            0x3013_0105 => {
                let (b, a) = (stack.pop().unwrap().as_i32() as i32, stack.pop().unwrap().as_i32() as i32);
                stack.push(HVal::I32(u32::from(a > b)));
            }
            0x3013_0106 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(u32::from(a > b)));
            }
            0x3013_0107 => {
                let (b, a) = (stack.pop().unwrap().as_i32() as i32, stack.pop().unwrap().as_i32() as i32);
                stack.push(HVal::I32(u32::from(a <= b)));
            }
            0x3013_0108 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(u32::from(a <= b)));
            }
            0x3013_0109 => {
                let (b, a) = (stack.pop().unwrap().as_i32() as i32, stack.pop().unwrap().as_i32() as i32);
                stack.push(HVal::I32(u32::from(a >= b)));
            }
            0x3013_010A => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(u32::from(a >= b)));
            }
            0x3013_0110 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I32(a.leading_zeros()));
            }
            0x3013_0111 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I32(a.trailing_zeros()));
            }
            0x3013_0112 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I32(a.count_ones()));
            }
            0x3013_0038 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.wrapping_add(b)));
            }
            0x3013_0039 => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.wrapping_sub(b)));
            }
            0x3013_003A => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.wrapping_mul(b)));
            }
            0x3013_0116 => {
                let (b, a) = (stack.pop().unwrap().as_i32() as i32, stack.pop().unwrap().as_i32() as i32);
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                if a == i32::MIN && b == -1 && (tmask & T_INT_OVERFLOW) != 0 {
                    return Err(self.trap(2));
                }
                stack.push(HVal::I32(a.wrapping_div(b) as u32));
            }
            0x3013_003B => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                stack.push(HVal::I32(a / b));
            }
            0x3013_0118 => {
                let (b, a) = (stack.pop().unwrap().as_i32() as i32, stack.pop().unwrap().as_i32() as i32);
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                stack.push(HVal::I32(if a == i32::MIN && b == -1 { 0 } else { (a % b) as u32 }));
            }
            0x3013_003C => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                stack.push(HVal::I32(a % b));
            }
            0x3013_003D => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a & b));
            }
            0x3013_003E => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a | b));
            }
            0x3013_003F => {
                let (b, a) = (stack.pop().unwrap().as_i32(), stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a ^ b));
            }
            0x3013_0040 => {
                let (b, a) = (stack.pop().unwrap().as_i32() & mw, stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.wrapping_shl(b)));
            }
            0x3013_011E => {
                let (b, a) = (stack.pop().unwrap().as_i32() & mw, stack.pop().unwrap().as_i32() as i32);
                stack.push(HVal::I32(a.wrapping_shr(b) as u32));
            }
            0x3013_0041 => {
                let (b, a) = (stack.pop().unwrap().as_i32() & mw, stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.wrapping_shr(b)));
            }
            0x3013_0120 => {
                let (b, a) = (stack.pop().unwrap().as_i32() & mw, stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.rotate_left(b)));
            }
            0x3013_0121 => {
                let (b, a) = (stack.pop().unwrap().as_i32() & mw, stack.pop().unwrap().as_i32());
                stack.push(HVal::I32(a.rotate_right(b)));
            }
            0x3013_0122 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I32(a as u32));
            }
            0x3013_0123 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I32(a as i8 as i32 as u32));
            }
            0x3013_0124 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I32(a as i16 as i32 as u32));
            }
            // --- Bv64 ---
            0x3013_0200 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I32(u32::from(a == 0)));
            }
            0x3013_0061 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I32(u32::from(a == b)));
            }
            0x3013_0202 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I32(u32::from(a != b)));
            }
            0x3013_0203 => {
                let (b, a) = (stack.pop().unwrap().as_i64() as i64, stack.pop().unwrap().as_i64() as i64);
                stack.push(HVal::I32(u32::from(a < b)));
            }
            0x3013_0062 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I32(u32::from(a < b)));
            }
            0x3013_0205 => {
                let (b, a) = (stack.pop().unwrap().as_i64() as i64, stack.pop().unwrap().as_i64() as i64);
                stack.push(HVal::I32(u32::from(a > b)));
            }
            0x3013_0206 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I32(u32::from(a > b)));
            }
            0x3013_0207 => {
                let (b, a) = (stack.pop().unwrap().as_i64() as i64, stack.pop().unwrap().as_i64() as i64);
                stack.push(HVal::I32(u32::from(a <= b)));
            }
            0x3013_0208 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I32(u32::from(a <= b)));
            }
            0x3013_0209 => {
                let (b, a) = (stack.pop().unwrap().as_i64() as i64, stack.pop().unwrap().as_i64() as i64);
                stack.push(HVal::I32(u32::from(a >= b)));
            }
            0x3013_020A => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I32(u32::from(a >= b)));
            }
            0x3013_0210 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I64(u64::from(a.leading_zeros())));
            }
            0x3013_0211 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I64(u64::from(a.trailing_zeros())));
            }
            0x3013_0212 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I64(u64::from(a.count_ones())));
            }
            0x3013_0057 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.wrapping_add(b)));
            }
            0x3013_0058 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.wrapping_sub(b)));
            }
            0x3013_0059 => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.wrapping_mul(b)));
            }
            0x3013_0216 => {
                let (b, a) = (stack.pop().unwrap().as_i64() as i64, stack.pop().unwrap().as_i64() as i64);
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                if a == i64::MIN && b == -1 && (tmask & T_INT_OVERFLOW) != 0 {
                    return Err(self.trap(2));
                }
                stack.push(HVal::I64(a.wrapping_div(b) as u64));
            }
            0x3013_005A => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                stack.push(HVal::I64(a / b));
            }
            0x3013_0218 => {
                let (b, a) = (stack.pop().unwrap().as_i64() as i64, stack.pop().unwrap().as_i64() as i64);
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                stack.push(HVal::I64(if a == i64::MIN && b == -1 { 0 } else { (a % b) as u64 }));
            }
            0x3013_005B => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                if b == 0 && (tmask & T_DIV_ZERO) != 0 {
                    return Err(self.trap(1));
                }
                stack.push(HVal::I64(a % b));
            }
            0x3013_005C => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a & b));
            }
            0x3013_005D => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a | b));
            }
            0x3013_005E => {
                let (b, a) = (stack.pop().unwrap().as_i64(), stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a ^ b));
            }
            0x3013_005F => {
                let (b, a) = ((stack.pop().unwrap().as_i64() as u32) & mw, stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.wrapping_shl(b)));
            }
            0x3013_021E => {
                let (b, a) = ((stack.pop().unwrap().as_i64() as u32) & mw, stack.pop().unwrap().as_i64() as i64);
                stack.push(HVal::I64(a.wrapping_shr(b) as u64));
            }
            0x3013_0060 => {
                let (b, a) = ((stack.pop().unwrap().as_i64() as u32) & mw, stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.wrapping_shr(b)));
            }
            0x3013_0220 => {
                let (b, a) = ((stack.pop().unwrap().as_i64() as u32) & mw, stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.rotate_left(b)));
            }
            0x3013_0221 => {
                let (b, a) = ((stack.pop().unwrap().as_i64() as u32) & mw, stack.pop().unwrap().as_i64());
                stack.push(HVal::I64(a.rotate_right(b)));
            }
            0x3013_0222 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I64(a as i32 as i64 as u64));
            }
            0x3013_0223 => {
                let a = stack.pop().unwrap().as_i32();
                stack.push(HVal::I64(u64::from(a)));
            }
            0x3013_0224 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I64(a as i8 as i64 as u64));
            }
            0x3013_0225 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I64(a as i16 as i64 as u64));
            }
            0x3013_0226 => {
                let a = stack.pop().unwrap().as_i64();
                stack.push(HVal::I64(a as i32 as i64 as u64));
            }
            // --- Bv128 SIMD ---
            0x3013_0300 => {
                let b = stack.pop().unwrap().as_v128();
                let a = stack.pop().unwrap().as_v128();
                let Imm::Shuffle(lanes) = *imm else { unreachable!() };
                let mut out = [0u8; 16];
                for i in 0..16 {
                    let idx = usize::from(lanes[i]);
                    out[i] = if idx < 16 { a[idx] } else { b[idx - 16] };
                }
                stack.push(HVal::V128(out));
            }
            0x3013_0301 => {
                let s = stack.pop().unwrap().as_v128();
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..16 {
                    let idx = usize::from(s[i]);
                    out[i] = if idx < 16 { a[idx] } else { 0 };
                }
                stack.push(HVal::V128(out));
            }
            0x3013_0304 => {
                // i32x4.splat
                let v = stack.pop().unwrap().as_i32().to_le_bytes();
                let mut out = [0u8; 16];
                for i in 0..4 {
                    out[i * 4..i * 4 + 4].copy_from_slice(&v);
                }
                stack.push(HVal::V128(out));
            }
            0x3013_0316 => {
                // i32x4.extract_lane
                let Imm::Lane(l) = *imm else { unreachable!() };
                let v = stack.pop().unwrap().as_v128();
                let off = usize::from(l) * 4;
                stack.push(HVal::I32(u32::from_le_bytes(v[off..off + 4].try_into().unwrap())));
            }
            0x3013_0317 => {
                // i32x4.replace_lane
                let Imm::Lane(l) = *imm else { unreachable!() };
                let x = stack.pop().unwrap().as_i32().to_le_bytes();
                let mut v = stack.pop().unwrap().as_v128();
                let off = usize::from(l) * 4;
                v[off..off + 4].copy_from_slice(&x);
                stack.push(HVal::V128(v));
            }
            0x3013_0340..=0x3013_0343 => {
                // i32x4.{eq, ne, lt_s, lt_u}
                let b = stack.pop().unwrap().as_v128();
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..4 {
                    let off = i * 4;
                    let xa = u32::from_le_bytes(a[off..off + 4].try_into().unwrap());
                    let xb = u32::from_le_bytes(b[off..off + 4].try_into().unwrap());
                    let cond = match mid {
                        0x3013_0340 => xa == xb,
                        0x3013_0341 => xa != xb,
                        0x3013_0342 => (xa as i32) < (xb as i32),
                        0x3013_0343 => xa < xb,
                        _ => unreachable!(),
                    };
                    let mask = if cond { u32::MAX } else { 0 };
                    out[off..off + 4].copy_from_slice(&mask.to_le_bytes());
                }
                stack.push(HVal::V128(out));
            }
            0x3013_0350 => {
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..16 {
                    out[i] = !a[i];
                }
                stack.push(HVal::V128(out));
            }
            0x3013_007C..=0x3013_007E => {
                let b = stack.pop().unwrap().as_v128();
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..16 {
                    out[i] = match mid {
                        0x3013_007C => a[i] & b[i],
                        0x3013_007D => a[i] | b[i],
                        _ => a[i] ^ b[i],
                    };
                }
                stack.push(HVal::V128(out));
            }
            0x3013_0355 => {
                let c = stack.pop().unwrap().as_v128();
                let v2 = stack.pop().unwrap().as_v128();
                let v1 = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..16 {
                    out[i] = (v1[i] & c[i]) | (v2[i] & !c[i]);
                }
                stack.push(HVal::V128(out));
            }
            0x3013_0356 => {
                let a = stack.pop().unwrap().as_v128();
                stack.push(HVal::I32(u32::from(a.iter().any(|&x| x != 0))));
            }
            0x3013_036F | 0x3013_0370 => {
                // i8x16.min_u / i8x16.max_s
                let b = stack.pop().unwrap().as_v128();
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..16 {
                    out[i] = if mid == 0x3013_036F {
                        a[i].min(b[i])
                    } else {
                        (a[i] as i8).max(b[i] as i8) as u8
                    };
                }
                stack.push(HVal::V128(out));
            }
            0x3013_03A4..=0x3013_03A6 => {
                // i32x4.{shl, shr_s, shr_u}
                let s = stack.pop().unwrap().as_i32() & mw;
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..4 {
                    let off = i * 4;
                    let x = u32::from_le_bytes(a[off..off + 4].try_into().unwrap());
                    let r = match mid {
                        0x3013_03A4 => x.wrapping_shl(s),
                        0x3013_03A5 => ((x as i32).wrapping_shr(s)) as u32,
                        _ => x.wrapping_shr(s),
                    };
                    out[off..off + 4].copy_from_slice(&r.to_le_bytes());
                }
                stack.push(HVal::V128(out));
            }
            0x3013_03A7..=0x3013_03A9 => {
                // i32x4.{add, sub, mul}
                let b = stack.pop().unwrap().as_v128();
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..4 {
                    let off = i * 4;
                    let xa = u32::from_le_bytes(a[off..off + 4].try_into().unwrap());
                    let xb = u32::from_le_bytes(b[off..off + 4].try_into().unwrap());
                    let r = match mid {
                        0x3013_03A7 => xa.wrapping_add(xb),
                        0x3013_03A8 => xa.wrapping_sub(xb),
                        _ => xa.wrapping_mul(xb),
                    };
                    out[off..off + 4].copy_from_slice(&r.to_le_bytes());
                }
                stack.push(HVal::V128(out));
            }
            0x3013_03C4 => {
                // i64x2.shl
                let s = stack.pop().unwrap().as_i32() & mw;
                let a = stack.pop().unwrap().as_v128();
                let mut out = [0u8; 16];
                for i in 0..2 {
                    let off = i * 8;
                    let x = u64::from_le_bytes(a[off..off + 8].try_into().unwrap());
                    out[off..off + 8].copy_from_slice(&x.wrapping_shl(s).to_le_bytes());
                }
                stack.push(HVal::V128(out));
            }
            _ => panic!("unhandled bv math_id 0x{mid:08x}"),
        }
        Ok(())
    }
}

// --- Binary Wasm encoding helpers ---

fn uleb(mut n: u32, out: &mut Vec<u8>) {
    loop {
        let b = (n & 0x7F) as u8;
        n >>= 7;
        if n != 0 {
            out.push(b | 0x80);
        } else {
            out.push(b);
            break;
        }
    }
}

fn sleb(mut n: i64, out: &mut Vec<u8>) {
    loop {
        let b = (n & 0x7F) as u8;
        n >>= 7;
        if (n == 0 && (b & 0x40) == 0) || (n == -1 && (b & 0x40) != 0) {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn wasm_section(sid: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = vec![sid];
    uleb(payload.len() as u32, &mut out);
    out.extend_from_slice(payload);
    out
}

fn wrap_single_func(params: &[u8], results: &[u8], body_ops: &[u8]) -> Vec<u8> {
    let mut out = b"\0asm\x01\x00\x00\x00".to_vec();
    let mut tp = vec![1, 0x60, params.len() as u8];
    tp.extend_from_slice(params);
    tp.push(results.len() as u8);
    tp.extend_from_slice(results);
    out.extend_from_slice(&wasm_section(1, &tp));
    out.extend_from_slice(&wasm_section(3, &[1, 0]));
    let mut body = vec![0];
    body.extend_from_slice(body_ops);
    body.push(0x0B);
    let mut cp = vec![1];
    uleb(body.len() as u32, &mut cp);
    cp.extend_from_slice(&body);
    out.extend_from_slice(&wasm_section(10, &cp));
    out
}

// --- Pure-Rust `.wast` S-Expression Parser & WAT-to-Wasm Binary Compiler ---

#[derive(Debug, Clone)]
enum WastSx {
    Atom(String),
    Str(Vec<u8>),
    List(Vec<WastSx>),
}

impl WastSx {
    fn as_atom(&self) -> Option<&str> {
        match self {
            WastSx::Atom(s) => Some(s.as_str()),
            _ => None,
        }
    }
    fn as_str_bytes(&self) -> Option<&[u8]> {
        match self {
            WastSx::Str(b) => Some(b.as_slice()),
            _ => None,
        }
    }
    fn as_list(&self) -> Option<&[WastSx]> {
        match self {
            WastSx::List(v) => Some(v.as_slice()),
            _ => None,
        }
    }
}

fn parse_wast_sexprs(src: &str) -> Vec<WastSx> {
    let b = src.as_bytes();
    let n = b.len();
    let mut i = 0usize;
    let mut stack: Vec<Vec<WastSx>> = vec![Vec::new()];

    while i < n {
        match b[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b';' if i + 1 < n && b[i + 1] == b';' => {
                while i < n && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' if i + 1 < n && b[i + 1] == b';' => {
                let mut depth = 1usize;
                i += 2;
                while i < n && depth > 0 {
                    if i + 1 < n && b[i] == b'(' && b[i + 1] == b';' {
                        depth += 1;
                        i += 2;
                    } else if i + 1 < n && b[i] == b';' && b[i + 1] == b')' {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
            }
            b'(' => {
                stack.push(Vec::new());
                i += 1;
            }
            b')' => {
                let lst = stack.pop().expect("balanced parens in .wast");
                stack.last_mut().unwrap().push(WastSx::List(lst));
                i += 1;
            }
            b'"' => {
                i += 1;
                let mut s = Vec::new();
                while i < n && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                        match b[i] {
                            b'n' => { s.push(b'\n'); i += 1; }
                            b't' => { s.push(b'\t'); i += 1; }
                            b'r' => { s.push(b'\r'); i += 1; }
                            b'"' => { s.push(b'"'); i += 1; }
                            b'\\' => { s.push(b'\\'); i += 1; }
                            _ => {
                                let hex = std::str::from_utf8(&b[i..i + 2]).unwrap();
                                s.push(u8::from_str_radix(hex, 16).unwrap());
                                i += 2;
                            }
                        }
                    } else {
                        s.push(b[i]);
                        i += 1;
                    }
                }
                assert_eq!(b[i], b'"', "unterminated string literal");
                i += 1;
                stack.last_mut().unwrap().push(WastSx::Str(s));
            }
            _ => {
                let start = i;
                while i < n && !matches!(b[i], b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b'"' | b';') {
                    i += 1;
                }
                stack
                    .last_mut()
                    .unwrap()
                    .push(WastSx::Atom(src[start..i].to_string()));
            }
        }
    }
    assert_eq!(stack.len(), 1, "unclosed '(' in .wast");
    stack.pop().unwrap()
}

fn parse_wat_i64(tok: &str) -> i64 {
    let clean = tok.replace('_', "");
    let (neg, rest) = if let Some(r) = clean.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = clean.strip_prefix('+') {
        (false, r)
    } else {
        (false, clean.as_str())
    };
    let mag = if let Some(hex) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("bad hex int {tok}: {e}"))
    } else {
        rest.parse::<u64>()
            .unwrap_or_else(|e| panic!("bad dec int {tok}: {e}"))
    };
    if neg {
        (0u64.wrapping_sub(mag)) as i64
    } else {
        mag as i64
    }
}

fn parse_wat_valtype(tok: &str) -> u8 {
    match tok {
        "i32" => VT_I32,
        "i64" => VT_I64,
        "v128" => VT_V128,
        other => panic!("unsupported valtype {other}"),
    }
}

fn parse_wast_const_val(sx: &WastSx) -> HVal {
    let items = sx.as_list().expect("const list");
    match items[0].as_atom().unwrap() {
        "i32.const" => HVal::I32(parse_wat_i64(items[1].as_atom().unwrap()) as u32),
        "i64.const" => HVal::I64(parse_wat_i64(items[1].as_atom().unwrap()) as u64),
        "v128.const" => {
            let mut out = [0u8; 16];
            match items[1].as_atom().unwrap() {
                "i8x16" => {
                    for i in 0..16 {
                        out[i] = parse_wat_i64(items[2 + i].as_atom().unwrap()) as u8;
                    }
                }
                "i16x8" => {
                    for i in 0..8 {
                        let v = parse_wat_i64(items[2 + i].as_atom().unwrap()) as u16;
                        out[i * 2..i * 2 + 2].copy_from_slice(&v.to_le_bytes());
                    }
                }
                "i32x4" => {
                    for i in 0..4 {
                        let v = parse_wat_i64(items[2 + i].as_atom().unwrap()) as u32;
                        out[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
                    }
                }
                "i64x2" => {
                    for i in 0..2 {
                        let v = parse_wat_i64(items[2 + i].as_atom().unwrap()) as u64;
                        out[i * 8..i * 8 + 8].copy_from_slice(&v.to_le_bytes());
                    }
                }
                other => panic!("unsupported v128.const shape {other}"),
            }
            HVal::V128(out)
        }
        other => panic!("unsupported const val head {other}"),
    }
}

/// Compile a `(module ...)` or `(module binary "...")` S-expression to canonical Wasm binary bytes.
/// If `exclude_exports` is non-empty, skips functions exporting any name in that set.
fn compile_wat_module(mod_sx: &WastSx, exclude_exports: &HashSet<&str>) -> Vec<u8> {
    let items = mod_sx.as_list().expect("module list");
    assert_eq!(items[0].as_atom(), Some("module"));
    if items.get(1).and_then(WastSx::as_atom) == Some("binary") {
        let mut raw = Vec::new();
        for s in &items[2..] {
            raw.extend_from_slice(s.as_str_bytes().expect("binary string chunk"));
        }
        return raw;
    }

    let mut types: Vec<FuncType> = Vec::new();
    let mut type_names: HashMap<String, u32> = HashMap::new();
    let mut global_names: HashMap<String, u32> = HashMap::new();
    let mut globals: Vec<(u8, bool, Vec<u8>)> = Vec::new();
    let mut func_names: HashMap<String, u32> = HashMap::new();
    let mut has_memory = false;
    let mut mem_min = 0u32;
    let mut mem_max: Option<u32> = None;
    let mut has_table = false;
    let mut table_min = 0u32;
    let mut data_segs: Vec<(i32, Vec<u8>)> = Vec::new();
    let mut elem_segs: Vec<(i32, Vec<String>)> = Vec::new();
    let mut func_nodes: Vec<&[WastSx]> = Vec::new();

    // Pass 1: collect types, memory, table, globals, data, elem, and func declarations
    for field in &items[1..] {
        let fl = field.as_list().expect("module field");
        match fl[0].as_atom().unwrap() {
            "type" => {
                let mut idx = 1;
                let name = if fl[idx].as_atom().is_some_and(|s| s.starts_with('$')) {
                    let n = fl[idx].as_atom().unwrap().to_string();
                    idx += 1;
                    Some(n)
                } else {
                    None
                };
                let fspec = fl[idx].as_list().unwrap();
                assert_eq!(fspec[0].as_atom(), Some("func"));
                let (mut params, mut results) = (Vec::new(), Vec::new());
                for sub in &fspec[1..] {
                    let sl = sub.as_list().unwrap();
                    match sl[0].as_atom().unwrap() {
                        "param" => {
                            for a in &sl[1..] {
                                let t = a.as_atom().unwrap();
                                if !t.starts_with('$') {
                                    params.push(parse_wat_valtype(t));
                                }
                            }
                        }
                        "result" => {
                            for a in &sl[1..] {
                                results.push(parse_wat_valtype(a.as_atom().unwrap()));
                            }
                        }
                        _ => {}
                    }
                }
                let tid = types.len() as u32;
                types.push(FuncType { params, results });
                if let Some(n) = name {
                    type_names.insert(n, tid);
                }
            }
            "memory" => {
                has_memory = true;
                mem_min = parse_wat_i64(fl[1].as_atom().unwrap()) as u32;
                if fl.len() > 2 {
                    mem_max = Some(parse_wat_i64(fl[2].as_atom().unwrap()) as u32);
                }
            }
            "table" => {
                has_table = true;
                table_min = parse_wat_i64(fl[1].as_atom().unwrap()) as u32;
            }
            "global" => {
                let mut idx = 1;
                let gidx = globals.len() as u32;
                if fl[idx].as_atom().is_some_and(|s| s.starts_with('$')) {
                    global_names.insert(fl[idx].as_atom().unwrap().to_string(), gidx);
                    idx += 1;
                }
                let (vt, mutable) = if let Some(ml) = fl[idx].as_list() {
                    assert_eq!(ml[0].as_atom(), Some("mut"));
                    (parse_wat_valtype(ml[1].as_atom().unwrap()), true)
                } else {
                    (parse_wat_valtype(fl[idx].as_atom().unwrap()), false)
                };
                idx += 1;
                let mut init = Vec::new();
                let il = fl[idx].as_list().unwrap();
                match il[0].as_atom().unwrap() {
                    "i32.const" => {
                        init.push(0x41);
                        sleb(parse_wat_i64(il[1].as_atom().unwrap()), &mut init);
                    }
                    "i64.const" => {
                        init.push(0x42);
                        sleb(parse_wat_i64(il[1].as_atom().unwrap()), &mut init);
                    }
                    other => panic!("unsupported global init {other}"),
                }
                globals.push((vt, mutable, init));
            }
            "data" => {
                let off_l = fl[1].as_list().unwrap();
                assert_eq!(off_l[0].as_atom(), Some("i32.const"));
                let off = parse_wat_i64(off_l[1].as_atom().unwrap()) as i32;
                let mut raw = Vec::new();
                for s in &fl[2..] {
                    raw.extend_from_slice(s.as_str_bytes().unwrap());
                }
                data_segs.push((off, raw));
            }
            "elem" => {
                let off_l = fl[1].as_list().unwrap();
                assert_eq!(off_l[0].as_atom(), Some("i32.const"));
                let off = parse_wat_i64(off_l[1].as_atom().unwrap()) as i32;
                let frefs = fl[2..]
                    .iter()
                    .map(|x| x.as_atom().unwrap().to_string())
                    .collect();
                elem_segs.push((off, frefs));
            }
            "func" => {
                // Check if this function's export is in exclude_exports
                let mut excluded = false;
                for sub in &fl[1..] {
                    if let Some(sl) = sub.as_list() {
                        if sl[0].as_atom() == Some("export") {
                            let ename = std::str::from_utf8(sl[1].as_str_bytes().unwrap()).unwrap();
                            if exclude_exports.contains(ename) {
                                excluded = true;
                            }
                        }
                    }
                }
                if !excluded {
                    let fidx = func_nodes.len() as u32;
                    if fl.get(1).and_then(WastSx::as_atom).is_some_and(|s| s.starts_with('$')) {
                        func_names.insert(fl[1].as_atom().unwrap().to_string(), fidx);
                    }
                    func_nodes.push(fl);
                }
            }
            other => panic!("unsupported module field {other}"),
        }
    }

    // Pass 2: compile functions & exports
    let mut func_type_idxs = Vec::new();
    let mut exports: Vec<(String, u8, u32)> = Vec::new();
    let mut func_bodies: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();

    for (fidx, fl) in func_nodes.iter().enumerate() {
        let mut i = 1;
        if fl.get(i).and_then(WastSx::as_atom).is_some_and(|s| s.starts_with('$')) {
            i += 1;
        }
        let mut explicit_type: Option<u32> = None;
        let mut params = Vec::new();
        let mut results = Vec::new();
        let mut local_names: HashMap<String, u32> = HashMap::new();
        let mut locals = Vec::new();

        while i < fl.len() {
            let Some(sl) = fl[i].as_list() else { break };
            match sl[0].as_atom().unwrap() {
                "export" => {
                    let name = String::from_utf8(sl[1].as_str_bytes().unwrap().to_vec()).unwrap();
                    exports.push((name, 0, fidx as u32));
                    i += 1;
                }
                "type" => {
                    let tok = sl[1].as_atom().unwrap();
                    let tid = if tok.starts_with('$') {
                        type_names[tok]
                    } else {
                        tok.parse().unwrap()
                    };
                    explicit_type = Some(tid);
                    params = types[tid as usize].params.clone();
                    results = types[tid as usize].results.clone();
                    i += 1;
                }
                "param" => {
                    let mut j = 1;
                    while j < sl.len() {
                        let tok = sl[j].as_atom().unwrap();
                        if tok.starts_with('$') {
                            local_names.insert(tok.to_string(), params.len() as u32);
                            j += 1;
                        }
                        params.push(parse_wat_valtype(sl[j].as_atom().unwrap()));
                        j += 1;
                    }
                    i += 1;
                }
                "result" => {
                    for a in &sl[1..] {
                        results.push(parse_wat_valtype(a.as_atom().unwrap()));
                    }
                    i += 1;
                }
                "local" => {
                    let mut j = 1;
                    while j < sl.len() {
                        let tok = sl[j].as_atom().unwrap();
                        if tok.starts_with('$') {
                            local_names.insert(tok.to_string(), (params.len() + locals.len()) as u32);
                            j += 1;
                        }
                        locals.push(parse_wat_valtype(sl[j].as_atom().unwrap()));
                        j += 1;
                    }
                    i += 1;
                }
                _ => break,
            }
        }

        let tid = if let Some(t) = explicit_type {
            t
        } else {
            let sig = FuncType { params, results };
            if let Some(pos) = types.iter().position(|t| *t == sig) {
                pos as u32
            } else {
                let id = types.len() as u32;
                types.push(sig);
                id
            }
        };
        func_type_idxs.push(tid);

        let mut code = Vec::new();
        let mut labels: Vec<Option<String>> = Vec::new();
        for expr in &fl[i..] {
            emit_wat_expr(
                expr,
                &type_names,
                &global_names,
                &local_names,
                &mut labels,
                &mut code,
            );
        }
        func_bodies.push((locals, code));
    }

    // Serialize Wasm binary sections
    let mut out = b"\0asm\x01\x00\x00\x00".to_vec();

    // Sec 1: Type
    let mut tp = Vec::new();
    uleb(types.len() as u32, &mut tp);
    for t in &types {
        tp.push(0x60);
        uleb(t.params.len() as u32, &mut tp);
        tp.extend_from_slice(&t.params);
        uleb(t.results.len() as u32, &mut tp);
        tp.extend_from_slice(&t.results);
    }
    out.extend_from_slice(&wasm_section(1, &tp));

    // Sec 3: Function
    if !func_type_idxs.is_empty() {
        let mut fp = Vec::new();
        uleb(func_type_idxs.len() as u32, &mut fp);
        for &ti in &func_type_idxs {
            uleb(ti, &mut fp);
        }
        out.extend_from_slice(&wasm_section(3, &fp));
    }

    // Sec 4: Table
    if has_table {
        let mut tblp = vec![1, 0x70, 0x00];
        uleb(table_min, &mut tblp);
        out.extend_from_slice(&wasm_section(4, &tblp));
    }

    // Sec 5: Memory
    if has_memory {
        let mut mp = vec![1];
        if let Some(mx) = mem_max {
            mp.push(0x01);
            uleb(mem_min, &mut mp);
            uleb(mx, &mut mp);
        } else {
            mp.push(0x00);
            uleb(mem_min, &mut mp);
        }
        out.extend_from_slice(&wasm_section(5, &mp));
    }

    // Sec 6: Global
    if !globals.is_empty() {
        let mut gp = Vec::new();
        uleb(globals.len() as u32, &mut gp);
        for (vt, mutable, init) in &globals {
            gp.push(*vt);
            gp.push(u8::from(*mutable));
            gp.extend_from_slice(init);
            gp.push(0x0B);
        }
        out.extend_from_slice(&wasm_section(6, &gp));
    }

    // Sec 7: Export
    if !exports.is_empty() {
        let mut ep = Vec::new();
        uleb(exports.len() as u32, &mut ep);
        for (name, kind, idx) in &exports {
            uleb(name.len() as u32, &mut ep);
            ep.extend_from_slice(name.as_bytes());
            ep.push(*kind);
            uleb(*idx, &mut ep);
        }
        out.extend_from_slice(&wasm_section(7, &ep));
    }

    // Sec 9: Elem
    if !elem_segs.is_empty() {
        let mut elp = Vec::new();
        uleb(elem_segs.len() as u32, &mut elp);
        for (off, frefs) in &elem_segs {
            elp.push(0x00);
            elp.push(0x41);
            sleb(i64::from(*off), &mut elp);
            elp.push(0x0B);
            uleb(frefs.len() as u32, &mut elp);
            for fr in frefs {
                let fi = if fr.starts_with('$') {
                    func_names[fr]
                } else {
                    fr.parse().unwrap()
                };
                uleb(fi, &mut elp);
            }
        }
        out.extend_from_slice(&wasm_section(9, &elp));
    }

    // Sec 10: Code
    if !func_bodies.is_empty() {
        let mut cp = Vec::new();
        uleb(func_bodies.len() as u32, &mut cp);
        for (locs, code) in &func_bodies {
            let mut body = Vec::new();
            uleb(locs.len() as u32, &mut body);
            for &vt in locs {
                uleb(1, &mut body);
                body.push(vt);
            }
            body.extend_from_slice(code);
            body.push(0x0B);
            uleb(body.len() as u32, &mut cp);
            cp.extend_from_slice(&body);
        }
        out.extend_from_slice(&wasm_section(10, &cp));
    }

    // Sec 11: Data
    if !data_segs.is_empty() {
        let mut dp = Vec::new();
        uleb(data_segs.len() as u32, &mut dp);
        for (off, raw) in &data_segs {
            dp.push(0x00);
            dp.push(0x41);
            sleb(i64::from(*off), &mut dp);
            dp.push(0x0B);
            uleb(raw.len() as u32, &mut dp);
            dp.extend_from_slice(raw);
        }
        out.extend_from_slice(&wasm_section(11, &dp));
    }

    out
}

fn resolve_label(tok: &str, labels: &[Option<String>]) -> u32 {
    if tok.starts_with('$') {
        for (depth, lbl) in labels.iter().rev().enumerate() {
            if lbl.as_deref() == Some(tok) {
                return depth as u32;
            }
        }
        panic!("unknown label {tok}");
    } else {
        tok.parse().unwrap()
    }
}

fn emit_wat_expr(
    sx: &WastSx,
    type_names: &HashMap<String, u32>,
    global_names: &HashMap<String, u32>,
    local_names: &HashMap<String, u32>,
    labels: &mut Vec<Option<String>>,
    out: &mut Vec<u8>,
) {
    let items = sx.as_list().expect("folded WAT expr");
    let op = items[0].as_atom().expect("op atom");

    match op {
        "block" | "loop" => {
            let mut i = 1;
            let lbl = if items.get(i).and_then(WastSx::as_atom).is_some_and(|s| s.starts_with('$')) {
                let s = items[i].as_atom().unwrap().to_string();
                i += 1;
                Some(s)
            } else {
                None
            };
            let mut bt = 0x40u8;
            if let Some(rl) = items.get(i).and_then(WastSx::as_list) {
                if rl[0].as_atom() == Some("result") {
                    bt = parse_wat_valtype(rl[1].as_atom().unwrap());
                    i += 1;
                }
            }
            out.push(if op == "block" { 0x02 } else { 0x03 });
            out.push(bt);
            labels.push(lbl);
            for sub in &items[i..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            labels.pop();
            out.push(0x0B);
        }
        "br" | "br_if" => {
            let depth = resolve_label(items[1].as_atom().unwrap(), labels);
            for sub in &items[2..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.push(if op == "br" { 0x0C } else { 0x0D });
            uleb(depth, out);
        }
        "br_table" => {
            let mut lbls = Vec::new();
            let mut i = 1;
            while i < items.len() {
                if let Some(tok) = items[i].as_atom() {
                    lbls.push(resolve_label(tok, labels));
                    i += 1;
                } else {
                    break;
                }
            }
            for sub in &items[i..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            let def = lbls.pop().unwrap();
            out.push(0x0E);
            uleb(lbls.len() as u32, out);
            for l in lbls {
                uleb(l, out);
            }
            uleb(def, out);
        }
        "call_indirect" => {
            let mut i = 1;
            let mut tid = 0u32;
            if let Some(tl) = items.get(i).and_then(WastSx::as_list) {
                if tl[0].as_atom() == Some("type") {
                    let tok = tl[1].as_atom().unwrap();
                    tid = if tok.starts_with('$') {
                        type_names[tok]
                    } else {
                        tok.parse().unwrap()
                    };
                    i += 1;
                }
            }
            for sub in &items[i..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.push(0x11);
            uleb(tid, out);
            out.push(0x00);
        }
        "local.get" | "local.set" | "local.tee" => {
            let tok = items[1].as_atom().unwrap();
            let li = if tok.starts_with('$') {
                local_names[tok]
            } else {
                tok.parse().unwrap()
            };
            for sub in &items[2..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.push(match op {
                "local.get" => 0x20,
                "local.set" => 0x21,
                _ => 0x22,
            });
            uleb(li, out);
        }
        "global.get" | "global.set" => {
            let tok = items[1].as_atom().unwrap();
            let gi = if tok.starts_with('$') {
                global_names[tok]
            } else {
                tok.parse().unwrap()
            };
            for sub in &items[2..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.push(if op == "global.get" { 0x23 } else { 0x24 });
            uleb(gi, out);
        }
        "i32.const" => {
            out.push(0x41);
            sleb(parse_wat_i64(items[1].as_atom().unwrap()), out);
        }
        "i64.const" => {
            out.push(0x42);
            sleb(parse_wat_i64(items[1].as_atom().unwrap()), out);
        }
        "v128.const" => {
            let HVal::V128(raw) = parse_wast_const_val(sx) else { unreachable!() };
            out.push(0xFD);
            uleb(0x0C, out);
            out.extend_from_slice(&raw);
        }
        "i32.load" | "i32.load8_s" | "i32.load8_u" | "i32.store" | "v128.load" | "v128.store" => {
            let mut offset = 0u32;
            let (nat_align, opcode_bytes): (u32, &[u8]) = match op {
                "i32.load" => (2, &[0x28]),
                "i32.load8_s" => (0, &[0x2C]),
                "i32.load8_u" => (0, &[0x2D]),
                "i32.store" => (2, &[0x36]),
                "v128.load" => (4, &[0xFD, 0x00]),
                "v128.store" => (4, &[0xFD, 0x0B]),
                _ => unreachable!(),
            };
            let mut align = nat_align;
            let mut i = 1;
            while i < items.len() {
                if let Some(tok) = items[i].as_atom() {
                    if let Some(ov) = tok.strip_prefix("offset=") {
                        offset = parse_wat_i64(ov) as u32;
                        i += 1;
                        continue;
                    }
                    if let Some(av) = tok.strip_prefix("align=") {
                        align = (parse_wat_i64(av) as u32).trailing_zeros();
                        i += 1;
                        continue;
                    }
                }
                break;
            }
            for sub in &items[i..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.extend_from_slice(opcode_bytes);
            uleb(align, out);
            uleb(offset, out);
        }
        "i32x4.extract_lane" | "i32x4.replace_lane" => {
            let lane = parse_wat_i64(items[1].as_atom().unwrap()) as u8;
            for sub in &items[2..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.push(0xFD);
            uleb(if op == "i32x4.extract_lane" { 0x1B } else { 0x1C }, out);
            out.push(lane);
        }
        "i8x16.shuffle" => {
            let mut lanes = [0u8; 16];
            for k in 0..16 {
                lanes[k] = parse_wat_i64(items[1 + k].as_atom().unwrap()) as u8;
            }
            for sub in &items[17..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            out.push(0xFD);
            uleb(0x0D, out);
            out.extend_from_slice(&lanes);
        }
        _ => {
            // Standard folded instruction: emit all operand sub-expressions, then opcode
            for sub in &items[1..] {
                emit_wat_expr(sub, type_names, global_names, local_names, labels, out);
            }
            match op {
                "unreachable" => out.push(0x00),
                "nop" => out.push(0x01),
                "return" => out.push(0x0F),
                "drop" => out.push(0x1A),
                "select" => out.push(0x1B),
                "memory.size" => out.extend_from_slice(&[0x3F, 0x00]),
                "memory.grow" => out.extend_from_slice(&[0x40, 0x00]),
                "memory.copy" => out.extend_from_slice(&[0xFC, 0x0A, 0x00, 0x00]),
                "memory.fill" => out.extend_from_slice(&[0xFC, 0x0B, 0x00]),
                "i32.le_s" => out.push(0x4C),
                "i32.clz" => out.push(0x67),
                "i32.ctz" => out.push(0x68),
                "i32.popcnt" => out.push(0x69),
                "i32.add" => out.push(0x6A),
                "i32.sub" => out.push(0x6B),
                "i32.mul" => out.push(0x6C),
                "i32.div_s" => out.push(0x6D),
                "i32.div_u" => out.push(0x6E),
                "i32.rem_s" => out.push(0x6F),
                "i32.rem_u" => out.push(0x70),
                "i32.shl" => out.push(0x74),
                "i32.shr_s" => out.push(0x75),
                "i32.shr_u" => out.push(0x76),
                "i32.rotl" => out.push(0x77),
                "i32.rotr" => out.push(0x78),
                "i64.clz" => out.push(0x79),
                "i64.ctz" => out.push(0x7A),
                "i64.popcnt" => out.push(0x7B),
                "i64.div_s" => out.push(0x7F),
                "i64.rem_s" => out.push(0x81),
                "i64.shl" => out.push(0x86),
                "i64.shr_s" => out.push(0x87),
                "i64.rotl" => out.push(0x89),
                "i32.wrap_i64" => out.push(0xA7),
                "i64.extend_i32_s" => out.push(0xAC),
                "i64.extend_i32_u" => out.push(0xAD),
                "i32.extend8_s" => out.push(0xC0),
                "i32.extend16_s" => out.push(0xC1),
                "i64.extend32_s" => out.push(0xC4),
                "i8x16.swizzle" => { out.push(0xFD); uleb(0x0E, out); }
                "i32x4.splat" => { out.push(0xFD); uleb(0x11, out); }
                "v128.bitselect" => { out.push(0xFD); uleb(0x52, out); }
                "v128.any_true" => { out.push(0xFD); uleb(0x53, out); }
                "i8x16.min_u" => { out.push(0xFD); uleb(0x77, out); }
                "i8x16.max_s" => { out.push(0xFD); uleb(0x78, out); }
                "i32x4.add" => { out.push(0xFD); uleb(0xAE, out); }
                "i32x4.sub" => { out.push(0xFD); uleb(0xB1, out); }
                "i32x4.mul" => { out.push(0xFD); uleb(0xB5, out); }
                "i64x2.shl" => { out.push(0xFD); uleb(0xCB, out); }
                other => panic!("unsupported WAT op {other}"),
            }
        }
    }
}

fn expected_trap_class(w3c_msg: &str) -> &'static str {
    let m = w3c_msg.to_ascii_lowercase();
    if m.contains("unreachable") {
        "Unreachable"
    } else if m.contains("divide by zero") {
        "DivByZero"
    } else if m.contains("integer overflow") {
        "IntOverflow"
    } else if m.contains("out of bounds") {
        "OobMemory"
    } else if m.contains("indirect call type mismatch") {
        "IndirectCallMismatch"
    } else if m.contains("uninitialized element") || m.contains("undefined element") {
        "UndefTableElem"
    } else {
        panic!("unmapped W3C trap message: {w3c_msg}")
    }
}

fn core_trap_matches_hol(core_trap: Trap, hol_trap: &str) -> bool {
    matches!(
        (core_trap, hol_trap),
        (Trap::Unreachable, "Unreachable")
            | (Trap::DivByZero, "DivByZero")
            | (Trap::IntOverflow, "IntOverflow")
            | (Trap::OutOfBounds, "OobMemory")
            | (Trap::OutOfFuel, "OutOfFuel")
            | (Trap::BadIndirectCall, "IndirectCallMismatch" | "UndefTableElem")
            | (Trap::CallDepthExceeded, "CallStackExhausted")
    )
}

// --- Deterministic SplitMix64 PRNG for Differential Fuzzing ---

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
    fn choose<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        &slice[self.next_usize(slice.len())]
    }
}

type FuzzFuncBody<'a> = (&'a [(u32, u8)], &'a [u8]);

struct FuzzModuleSpec<'a> {
    types: &'a [(&'a [u8], &'a [u8])],
    func_type_idxs: &'a [u32],
    func_bodies: &'a [FuzzFuncBody<'a>],
    has_memory: bool,
    mem_max: Option<u32>,
    data_seg: Option<(i32, &'a [u8])>,
    globals: &'a [(u8, bool, &'a [u8])],
    table_elems: Option<(u32, &'a [u32])>,
}

fn encode_fuzz_module(spec: &FuzzModuleSpec<'_>) -> Vec<u8> {
    let FuzzModuleSpec {
        types,
        func_type_idxs,
        func_bodies,
        has_memory,
        mem_max,
        data_seg,
        globals,
        table_elems,
    } = *spec;
    let mut out = b"\0asm\x01\x00\x00\x00".to_vec();

    // Sec 1: Type
    let mut tp = Vec::new();
    uleb(types.len() as u32, &mut tp);
    for (p, r) in types {
        tp.push(0x60);
        uleb(p.len() as u32, &mut tp);
        tp.extend_from_slice(p);
        uleb(r.len() as u32, &mut tp);
        tp.extend_from_slice(r);
    }
    out.extend_from_slice(&wasm_section(1, &tp));

    // Sec 3: Function
    let mut fp = Vec::new();
    uleb(func_type_idxs.len() as u32, &mut fp);
    for &ti in func_type_idxs {
        uleb(ti, &mut fp);
    }
    out.extend_from_slice(&wasm_section(3, &fp));

    // Sec 4: Table
    if let Some((tmin, _)) = table_elems {
        let mut tblp = vec![1, 0x70, 0x00];
        uleb(tmin, &mut tblp);
        out.extend_from_slice(&wasm_section(4, &tblp));
    }

    // Sec 5: Memory
    if has_memory {
        let mut mp = vec![1];
        if let Some(mx) = mem_max {
            mp.push(0x01);
            uleb(1, &mut mp);
            uleb(mx, &mut mp);
        } else {
            mp.push(0x00);
            uleb(1, &mut mp);
        }
        out.extend_from_slice(&wasm_section(5, &mp));
    }

    // Sec 6: Global
    if !globals.is_empty() {
        let mut gp = Vec::new();
        uleb(globals.len() as u32, &mut gp);
        for (vt, mut_, init) in globals {
            gp.push(*vt);
            gp.push(u8::from(*mut_));
            gp.extend_from_slice(init);
            gp.push(0x0B);
        }
        out.extend_from_slice(&wasm_section(6, &gp));
    }

    // Sec 7: Export "main" -> func 0
    out.extend_from_slice(&wasm_section(7, b"\x01\x04main\x00\x00"));

    // Sec 9: Elem
    if let Some((_, fidxs)) = table_elems {
        let mut el = vec![1, 0, 0x41, 0x00, 0x0B];
        uleb(fidxs.len() as u32, &mut el);
        for &fi in fidxs {
            uleb(fi, &mut el);
        }
        out.extend_from_slice(&wasm_section(9, &el));
    }

    // Sec 10: Code
    let mut cp = Vec::new();
    uleb(func_bodies.len() as u32, &mut cp);
    for (locs, code) in func_bodies {
        let mut body = Vec::new();
        uleb(locs.len() as u32, &mut body);
        for &(cnt, vt) in *locs {
            uleb(cnt, &mut body);
            body.push(vt);
        }
        body.extend_from_slice(code);
        body.push(0x0B);
        uleb(body.len() as u32, &mut cp);
        cp.extend_from_slice(&body);
    }
    out.extend_from_slice(&wasm_section(10, &cp));

    // Sec 11: Data
    if let Some((off, raw)) = data_seg {
        let mut dp = vec![1, 0, 0x41];
        sleb(i64::from(off), &mut dp);
        dp.push(0x0B);
        uleb(raw.len() as u32, &mut dp);
        dp.extend_from_slice(raw);
        out.extend_from_slice(&wasm_section(11, &dp));
    }

    out
}

fn push_i32_const(code: &mut Vec<u8>, v: u32) {
    code.push(0x41);
    sleb(i64::from(v as i32), code);
}

fn push_i64_const(code: &mut Vec<u8>, v: u64) {
    code.push(0x42);
    sleb(v as i64, code);
}

fn gen_valid_fuzz_module(rng: &mut SplitMix64, idx: usize) -> Vec<u8> {
    const EDGE_I32: &[u32] = &[
        0, 1, 2, 7, 31, 32, 33, 127, 128, 255, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, 0xDEAD_BEEF,
    ];
    const EDGE_I64: &[u64] = &[
        0, 1, 2, 31, 63, 64, 65, 0x7FFF_FFFF, 0x8000_0000, 0x7FFF_FFFF_FFFF_FFFF,
        0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF, 0x0123_4567_89AB_CDEF,
    ];
    const I32_SAFE_BINOPS: &[u8] = &[
        0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F, 0x6A, 0x6B, 0x6C, 0x71, 0x72,
        0x73, 0x74, 0x75, 0x76, 0x77, 0x78,
    ];
    const I32_UNOPS: &[u8] = &[0x45, 0x67, 0x68, 0x69, 0xC0, 0xC1];
    const I64_SAFE_BINOPS: &[u8] = &[0x7C, 0x7D, 0x7E, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8A];
    const I64_UNOPS: &[u8] = &[0x79, 0x7A, 0x7B, 0xC2, 0xC3, 0xC4];

    let rand_i32 = |r: &mut SplitMix64| -> u32 {
        if r.next_usize(2) == 0 { *r.choose(EDGE_I32) } else { r.next_u32() }
    };
    let rand_i64 = |r: &mut SplitMix64| -> u64 {
        if r.next_usize(2) == 0 { *r.choose(EDGE_I64) } else { r.next_u64() }
    };

    match idx % 6 {
        // 0: i32 ALU + div/rem edge traps
        0 => {
            let mut code = Vec::new();
            let mode = rng.next_usize(20);
            if mode == 0 {
                push_i32_const(&mut code, 0x8000_0000);
                push_i32_const(&mut code, 0xFFFF_FFFF);
                code.push(0x6D); // IntOverflow
            } else if mode == 1 {
                push_i32_const(&mut code, rand_i32(rng));
                push_i32_const(&mut code, 0);
                code.push(*rng.choose(&[0x6D, 0x6E, 0x6F, 0x70])); // DivByZero
            } else {
                for li in 0..3u8 {
                    push_i32_const(&mut code, rand_i32(rng));
                    code.extend_from_slice(&[0x21, li]);
                }
                code.extend_from_slice(&[0x20, 0]);
                for _ in 0..8 {
                    match rng.next_usize(4) {
                        0 => code.push(*rng.choose(I32_UNOPS)),
                        1 | 2 => {
                            push_i32_const(&mut code, rand_i32(rng));
                            code.push(*rng.choose(I32_SAFE_BINOPS));
                            code.extend_from_slice(&[0x22, (rng.next_usize(3)) as u8]);
                        }
                        _ => {
                            code.extend_from_slice(&[0x20, (rng.next_usize(3)) as u8]);
                            push_i32_const(&mut code, rand_i32(rng));
                            code.push(0x1B); // select
                        }
                    }
                }
            }
            encode_fuzz_module(&FuzzModuleSpec {
                types: &[(&[], &[VT_I32])],
                func_type_idxs: &[0],
                func_bodies: &[(&[(3, VT_I32)], &code)],
                has_memory: false,
                mem_max: None,
                data_seg: None,
                globals: &[],
                table_elems: None,
            })
        }
        // 1: i64 ALU + conversions + traps
        1 => {
            let mut code = Vec::new();
            let mode = rng.next_usize(20);
            if mode == 0 {
                push_i64_const(&mut code, 0x8000_0000_0000_0000);
                push_i64_const(&mut code, 0xFFFF_FFFF_FFFF_FFFF);
                code.push(0x7F);
            } else if mode == 1 {
                push_i64_const(&mut code, rand_i64(rng));
                push_i64_const(&mut code, 0);
                code.push(*rng.choose(&[0x7F, 0x80, 0x81, 0x82]));
            } else {
                push_i64_const(&mut code, rand_i64(rng));
                for _ in 0..8 {
                    match rng.next_usize(4) {
                        0 => code.push(*rng.choose(I64_UNOPS)),
                        1 | 2 => {
                            push_i64_const(&mut code, rand_i64(rng));
                            code.push(*rng.choose(I64_SAFE_BINOPS));
                        }
                        _ => {
                            code.push(0xA7); // i32.wrap_i64
                            push_i32_const(&mut code, rand_i32(rng));
                            code.push(0x73); // i32.xor
                            code.push(*rng.choose(&[0xAC, 0xAD]));
                        }
                    }
                }
            }
            encode_fuzz_module(&FuzzModuleSpec {
                types: &[(&[], &[VT_I64])],
                func_type_idxs: &[0],
                func_bodies: &[(&[], &code)],
                has_memory: false,
                mem_max: None,
                data_seg: None,
                globals: &[],
                table_elems: None,
            })
        }
        // 2: Linear memory loads/stores/fill/copy/grow + OOB traps
        2 => {
            let mut code = Vec::new();
            let init_data: Vec<u8> = (0..32).map(|_| rng.next_u32() as u8).collect();
            if rng.next_usize(6) == 0 {
                // Deliberate EA overflow or OOB trap
                push_i32_const(&mut code, 0xFFFF_FFF8);
                code.extend_from_slice(&[0x28, 0x02, 0x10]); // i32.load offset=16 -> OobMemory
            } else {
                // memory.fill + memory.copy + store + load + memory.grow
                push_i32_const(&mut code, 64);
                push_i32_const(&mut code, rng.next_u32() & 0xFF);
                push_i32_const(&mut code, 16);
                code.extend_from_slice(&[0xFC, 0x0B, 0x00]); // memory.fill
                push_i32_const(&mut code, 72);
                push_i32_const(&mut code, 64);
                push_i32_const(&mut code, 16);
                code.extend_from_slice(&[0xFC, 0x0A, 0x00, 0x00]); // memory.copy
                let addr = (rng.next_usize(48) * 4) as u32;
                push_i32_const(&mut code, addr);
                push_i32_const(&mut code, rand_i32(rng));
                code.extend_from_slice(&[0x36, 0x02, 0x00]); // i32.store
                push_i32_const(&mut code, addr);
                code.extend_from_slice(&[0x28, 0x02, 0x00]); // i32.load
                push_i32_const(&mut code, rng.next_usize(3) as u32);
                code.extend_from_slice(&[0x40, 0x00]); // memory.grow
                code.push(0x73); // i32.xor
                push_i32_const(&mut code, 4);
                code.extend_from_slice(&[0x2C, 0x00, 0x00]); // i32.load8_s
                code.push(0x6A); // i32.add
            }
            encode_fuzz_module(&FuzzModuleSpec {
                types: &[(&[], &[VT_I32])],
                func_type_idxs: &[0],
                func_bodies: &[(&[], &code)],
                has_memory: true,
                mem_max: Some(2),
                data_seg: Some((0, &init_data)),
                globals: &[],
                table_elems: None,
            })
        }
        // 3: Structured control flow (block/loop/if/else/br/br_if/br_table/return/unreachable + globals)
        3 => {
            let mut code = Vec::new();
            push_i32_const(&mut code, rand_i32(rng));
            code.extend_from_slice(&[0x21, 0]); // acc
            push_i32_const(&mut code, (rng.next_usize(8) + 1) as u32);
            code.extend_from_slice(&[0x21, 1]); // counter
            // block $done; loop $cont; br_if 1 (counter <= 0); br_table; acc += ...; counter -= 1; br 0; end; end
            code.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
            code.extend_from_slice(&[0x20, 1]);
            push_i32_const(&mut code, 0);
            code.extend_from_slice(&[0x4C, 0x0D, 0x01]);
            code.extend_from_slice(&[0x02, VT_I32, 0x02, VT_I32]);
            code.extend_from_slice(&[0x20, 0]);
            push_i32_const(&mut code, rand_i32(rng));
            code.push(0x73);
            code.extend_from_slice(&[0x20, 1]);
            push_i32_const(&mut code, 3);
            code.extend_from_slice(&[0x70, 0x0E, 0x01, 0x00, 0x01]); // br_table [0] default=1
            code.push(0x0B); // end inner block (1 i32)
            code.extend_from_slice(&[0x21, 2, 0x20, 2]);
            push_i32_const(&mut code, 1);
            code.extend_from_slice(&[0x71, 0x04, VT_I32]);
            if rng.next_usize(15) == 0 {
                code.push(0x00); // unreachable
            } else {
                code.extend_from_slice(&[0x20, 2, 0x23, 0, 0x6A]);
            }
            code.extend_from_slice(&[0x05, 0x20, 2, 0x23, 1, 0x73, 0x0B, 0x0B]);
            code.extend_from_slice(&[0x22, 2, 0x20, 0, 0x73, 0x21, 0]);
            code.extend_from_slice(&[0x23, 1, 0x20, 2, 0x6A, 0x24, 1]);
            code.extend_from_slice(&[0x20, 1]);
            push_i32_const(&mut code, 1);
            code.extend_from_slice(&[0x6B, 0x21, 1, 0x01, 0x0C, 0x00, 0x0B, 0x0B]);
            code.extend_from_slice(&[0x20, 0, 0x23, 1, 0x6A]);
            let mut g0_init = Vec::new();
            push_i32_const(&mut g0_init, rand_i32(rng));
            let mut g1_init = Vec::new();
            push_i32_const(&mut g1_init, rand_i32(rng));
            encode_fuzz_module(&FuzzModuleSpec {
                types: &[(&[], &[VT_I32])],
                func_type_idxs: &[0],
                func_bodies: &[(&[(3, VT_I32)], &code)],
                has_memory: false,
                mem_max: None,
                data_seg: None,
                globals: &[(VT_I32, false, &g0_init), (VT_I32, true, &g1_init)],
                table_elems: None,
            })
        }
        // 4: Direct & indirect calls + uninit / mismatch table traps
        4 => {
            let f1 = [0x20, 0, 0x20, 1, *rng.choose(I32_SAFE_BINOPS)];
            let f2 = [0x20, 0, 0x20, 1, 0x73];
            let f3 = [0x20, 0, *rng.choose(I32_UNOPS)];
            let mut code = Vec::new();
            push_i32_const(&mut code, rand_i32(rng));
            push_i32_const(&mut code, rand_i32(rng));
            code.extend_from_slice(&[0x10, 1, 0x10, 3]); // call f1; call f3
            push_i32_const(&mut code, rand_i32(rng));
            let slot = match rng.next_usize(12) {
                0 => 5, // OOB table
                1 => 3, // uninit slot
                2 => 2, // type mismatch (unary f3 called as binary)
                k => (k % 2) as u32,
            };
            push_i32_const(&mut code, slot);
            code.extend_from_slice(&[0x11, 1, 0]); // call_indirect type 1 table 0
            encode_fuzz_module(&FuzzModuleSpec {
                types: &[(&[], &[VT_I32]), (&[VT_I32, VT_I32], &[VT_I32]), (&[VT_I32], &[VT_I32])],
                func_type_idxs: &[0, 1, 1, 2],
                func_bodies: &[(&[], &code), (&[], &f1), (&[], &f2), (&[], &f3)],
                has_memory: false,
                mem_max: None,
                data_seg: None,
                globals: &[],
                table_elems: Some((4, &[1, 2, 3])),
            })
        }
        // 5: Deterministic v128 i32x4 + bitwise + memory SIMD (supported by BOTH HolWasmSpec & holw_sdk::detwasm!)
        _ => {
            let mut code = Vec::new();
            let mut v0 = [0u8; 16];
            let mut v1 = [0u8; 16];
            for b in &mut v0 { *b = rng.next_u32() as u8; }
            for b in &mut v1 { *b = rng.next_u32() as u8; }
            code.extend_from_slice(&[0xFD, 0x0C]);
            code.extend_from_slice(&v0);
            code.extend_from_slice(&[0x21, 0]); // local 0 = v0
            push_i32_const(&mut code, rand_i32(rng));
            code.extend_from_slice(&[0xFD, 0x11, 0x21, 1]); // local 1 = i32x4.splat(...)
            // Store local 0 to mem[16], reload, apply random i32x4/bitwise ops, extract lane
            push_i32_const(&mut code, 16);
            code.extend_from_slice(&[0x20, 0, 0xFD, 0x0B, 0x04, 0x00]); // v128.store
            push_i32_const(&mut code, 16);
            code.extend_from_slice(&[0xFD, 0x00, 0x04, 0x00]); // v128.load
            let bin_subs: &[u32] = &[55, 56, 57, 58, 78, 80, 81, 174, 177, 181];
            let shift_subs: &[u32] = &[171, 172, 173];
            for _ in 0..4 {
                match rng.next_usize(4) {
                    0 | 1 => {
                        code.extend_from_slice(&[0x20, 1]);
                        code.push(0xFD);
                        uleb(*rng.choose(bin_subs), &mut code);
                    }
                    2 => {
                        push_i32_const(&mut code, rand_i32(rng));
                        code.push(0xFD);
                        uleb(*rng.choose(shift_subs), &mut code);
                    }
                    _ => {
                        code.extend_from_slice(&[0x20, 1, 0xFD, 0x0C]);
                        code.extend_from_slice(&v1);
                        code.push(0xFD);
                        uleb(82, &mut code); // v128.bitselect
                        code.push(0xFD);
                        uleb(77, &mut code); // v128.not
                    }
                }
            }
            push_i32_const(&mut code, rand_i32(rng));
            code.extend_from_slice(&[0xFD, 0x1C, (rng.next_usize(4)) as u8]); // i32x4.replace_lane
            code.extend_from_slice(&[0xFD, 0x1B, (rng.next_usize(4)) as u8]); // i32x4.extract_lane
            encode_fuzz_module(&FuzzModuleSpec {
                types: &[(&[], &[VT_I32])],
                func_type_idxs: &[0],
                func_bodies: &[(&[(2, VT_V128)], &code)],
                has_memory: true,
                mem_max: Some(1),
                data_seg: None,
                globals: &[],
                table_elems: None,
            })
        }
    }
}

fn gen_invalid_fuzz_module(rng: &mut SplitMix64, idx: usize) -> Vec<u8> {
    match idx % 10 {
        0 => b"\x00bad\x01\x00\x00\x00".to_vec(), // bad magic
        1 => wrap_single_func(&[0x7D], &[0x7D], &[0x20, 0x00]), // forbidden f32
        2 => wrap_single_func(&[], &[0x7C], &[0x44, 0, 0, 0, 0, 0, 0, 0, 0]), // forbidden f64.const
        3 => {
            // forbidden import section
            let mut m = b"\0asm\x01\x00\x00\x00".to_vec();
            m.extend_from_slice(&wasm_section(1, &[1, 0x60, 0, 0]));
            m.extend_from_slice(&wasm_section(2, &[1, 1, b'm', 1, b'f', 0, 0]));
            m
        }
        4 => {
            // out-of-order sections (code before type)
            let mut m = b"\0asm\x01\x00\x00\x00".to_vec();
            m.extend_from_slice(&wasm_section(3, &[0]));
            m.extend_from_slice(&wasm_section(1, &[0]));
            m
        }
        5 => {
            // non-canonical / truncated LEB128 in section length
            let mut m = b"\0asm\x01\x00\x00\x00\x01\x80\x80\x80\x80\x80\x80".to_vec();
            m.push(rng.next_u32() as u8);
            m
        }
        6 => wrap_single_func(&[], &[VT_I32], &[0x20, 0x05]), // out-of-range local
        7 => wrap_single_func(&[], &[], &[0x02, 0x40, 0x0C, 0x05, 0x0B]), // out-of-range br label
        8 => wrap_single_func(&[], &[], &[0xFE, 0x03, 0x00]), // forbidden threads/atomics prefix
        _ => {
            // forbidden relaxed SIMD or GC prefix
            if idx.is_multiple_of(2) {
                let mut ops = vec![0x20, 0x00, 0x20, 0x01, 0xFD];
                uleb(0x100 + (rng.next_usize(16) as u32), &mut ops);
                wrap_single_func(&[VT_V128, VT_V128], &[VT_V128], &ops)
            } else {
                wrap_single_func(&[], &[], &[0xFB, 0x00, 0x00])
            }
        }
    }
}

#[test]
fn test_detwasm_offline_wast_conformance_and_diff_fuzz() {
    let root = repo_root();
    let wasm_dir = root.join("specs/targets/wasm");
    let spec = HolWasmSpec::load(&wasm_dir, true).expect("load specs/targets/wasm/*.hol");

    // 1. Live table-mutation sensitivity check (from run_conformance.py):
    //    mutating i32.add (0x30130038) -> i32.sub (0x30130039) flips f(10, 3) from 13 to 7!
    let dec_src = fs::read_to_string(wasm_dir.join("decode.hol")).unwrap();
    let val_src = fs::read_to_string(wasm_dir.join("validate.hol")).unwrap();
    let exe_src = fs::read_to_string(wasm_dir.join("exec_wasm_op.hol")).unwrap();
    assert!(exe_src.contains("(const 0x30130038)"));
    let mut_exe_src = exe_src.replacen("(const 0x30130038)", "(const 0x30130039)", 1);
    let mut_spec = HolWasmSpec::from_sources(&dec_src, &val_src, &mut_exe_src, false)
        .expect("load mutated spec");
    let mut add_wasm = b"\0asm\x01\x00\x00\x00".to_vec();
    add_wasm.extend_from_slice(&wasm_section(1, &[1, 0x60, 2, VT_I32, VT_I32, 1, VT_I32]));
    add_wasm.extend_from_slice(&wasm_section(3, &[1, 0]));
    add_wasm.extend_from_slice(&wasm_section(7, &[1, 1, b'f', 0, 0]));
    add_wasm.extend_from_slice(&wasm_section(10, &[1, 7, 0, 0x20, 0, 0x20, 1, 0x6A, 0x0B]));

    assert_eq!(
        HolWasmInstance::instantiate(&add_wasm, &spec)
            .unwrap()
            .invoke("f", &[HVal::I32(10), HVal::I32(3)], 10_000),
        Ok(vec![HVal::I32(13)])
    );
    assert_eq!(
        HolWasmInstance::instantiate(&add_wasm, &mut_spec)
            .unwrap()
            .invoke("f", &[HVal::I32(10), HVal::I32(3)], 10_000),
        Ok(vec![HVal::I32(7)])
    );

    // 2. Determinism gate: all 12 forbidden binary categories rejected by BOTH HolWasmSpec & holw_sdk::detwasm
    let mut f32x4_op = vec![0x20, 0x00, 0x20, 0x01, 0xFD];
    uleb(0xE4, &mut f32x4_op);
    let mut relaxed_op = vec![0x20, 0x00, 0x20, 0x01, 0xFD];
    uleb(0x100, &mut relaxed_op);
    let forbidden: Vec<(&str, Vec<u8>)> = vec![
        ("f32_valtype", wrap_single_func(&[0x7D], &[0x7D], &[0x20, 0x00])),
        ("f64_const_op", wrap_single_func(&[], &[0x7C], &[0x44, 0, 0, 0, 0, 0, 0, 0, 0])),
        ("f32x4_simd_op", wrap_single_func(&[VT_V128, VT_V128], &[VT_V128], &f32x4_op)),
        ("relaxed_simd_op", wrap_single_func(&[VT_V128, VT_V128], &[VT_V128], &relaxed_op)),
        ("threads_atomic_op", wrap_single_func(&[], &[], &[0xFE, 0x03, 0x00])),
        ("shared_memory_flag", {
            let mut m = b"\0asm\x01\x00\x00\x00".to_vec();
            m.extend_from_slice(&wasm_section(5, &[1, 0x03, 1, 2]));
            m
        }),
        ("import_section", {
            let mut m = b"\0asm\x01\x00\x00\x00".to_vec();
            m.extend_from_slice(&wasm_section(1, &[1, 0x60, 0, 0]));
            m.extend_from_slice(&wasm_section(2, &[1, 1, b'm', 1, b'f', 0, 0]));
            m
        }),
        ("exception_tag_section", {
            let mut m = b"\0asm\x01\x00\x00\x00".to_vec();
            m.extend_from_slice(&wasm_section(1, &[1, 0x60, 0, 0]));
            m.extend_from_slice(&wasm_section(13, &[1, 0, 0]));
            m
        }),
        ("exception_try_op", wrap_single_func(&[], &[], &[0x06, 0x40, 0x0B])),
        ("gc_prefix_op", wrap_single_func(&[], &[], &[0xFB, 0x00, 0x00])),
        ("ref_null_op", wrap_single_func(&[], &[], &[0xD0, 0x70, 0x1A])),
        ("externref_valtype", wrap_single_func(&[0x6F], &[], &[])),
    ];
    for (label, blob) in &forbidden {
        assert!(
            HolWasmInstance::instantiate(blob, &spec).is_err(),
            "HolWasmSpec failed to reject forbidden feature {label}"
        );
        assert!(
            parse_det_wasm(blob).is_err(),
            "holw_sdk::detwasm::parse_det_wasm failed to reject forbidden feature {label}"
        );
    }

    // 3. Parse & execute 100% of specs/targets/wasm/conformance/fixtures/detwasm_offline.wast
    //    (plus synthetic `(module binary ...)` and `(assert_malformed (module binary ...) ...)` coverage)
    let fixture_path = wasm_dir.join("conformance/fixtures/detwasm_offline.wast");
    let mut wast_src = fs::read_to_string(&fixture_path).expect("read detwasm_offline.wast");
    wast_src.push_str(
        "\n(assert_malformed (module binary \"\\00bad\\01\\00\\00\\00\") \"magic header not detected\")\n\
         (module binary \"\\00asm\\01\\00\\00\\00\\01\\07\\01\\60\\02\\7f\\7f\\01\\7f\\03\\02\\01\\00\\07\\05\\01\\01f\\00\\00\\0a\\09\\01\\07\\00\\20\\00\\20\\01\\6a\\0b\")\n\
         (assert_return (invoke \"f\" (i32.const 19) (i32.const 23)) (i32.const 42))\n",
    );

    let cmds = parse_wast_sexprs(&wast_src);
    let empty_excl: HashSet<&str> = HashSet::new();
    // Exports using extended SIMD opcodes present in specs/targets/wasm/*.hol but outside holw_sdk::detwasm's core subset
    let core_unsupported_exports: HashSet<&str> = [
        "simd_swizzle_shuffle",
        "simd_bitselect_any",
        "simd_i8x16_min_max",
        "simd_i64x2_shl",
    ]
    .into_iter()
    .collect();
    // Stateful exports in detwasm_offline.wast that depend on mutated memory/globals from earlier assertions
    let stateful_exports: HashSet<&str> = ["mem_grow_ret", "simd_load_store"].into_iter().collect();

    let mut hol_inst: Option<HolWasmInstance<'_>> = None;
    let mut core_mod: Option<holw_sdk::detwasm::DetModule> = None;
    let mut n_return = 0usize;
    let mut n_trap = 0usize;
    let mut n_invalid = 0usize;
    let mut n_malformed = 0usize;
    let mut n_core_crosschecked = 0usize;

    for cmd in &cmds {
        let lst = cmd.as_list().expect("top-level wast form");
        match lst[0].as_atom().unwrap() {
            "module" => {
                let full_wasm = compile_wat_module(cmd, &empty_excl);
                hol_inst = Some(
                    HolWasmInstance::instantiate(&full_wasm, &spec)
                        .expect("instantiate fixture module in HolWasmSpec"),
                );
                let core_wasm = compile_wat_module(cmd, &core_unsupported_exports);
                core_mod = Some(
                    parse_det_wasm(&core_wasm)
                        .expect("parse fixture core-subset module in holw_sdk::detwasm"),
                );
            }
            "assert_return" => {
                let inv = lst[1].as_list().unwrap();
                assert_eq!(inv[0].as_atom(), Some("invoke"));
                let fname = std::str::from_utf8(inv[1].as_str_bytes().unwrap()).unwrap();
                let args: Vec<HVal> = inv[2..].iter().map(parse_wast_const_val).collect();
                let expected: Vec<HVal> = lst[2..].iter().map(parse_wast_const_val).collect();

                let actual = hol_inst
                    .as_mut()
                    .unwrap()
                    .invoke(fname, &args, 1_000_000)
                    .unwrap_or_else(|t| panic!("assert_return `{fname}` unexpectedly trapped: {t}"));
                assert_eq!(actual, expected, "HolWasmSpec assert_return mismatch on `{fname}`");
                n_return += 1;

                // Cross-check stateless core-supported exports directly against holw_sdk::detwasm::eval_export
                if !core_unsupported_exports.contains(fname) && !stateful_exports.contains(fname) {
                    let core_args: Vec<CoreVal> = args.iter().map(|v| v.to_core()).collect();
                    let res = eval_export(core_mod.as_ref().unwrap(), fname, &core_args, None, 1_000_000);
                    let exp_core = expected.first().map(|v| v.to_core());
                    assert_eq!(
                        res.outcome,
                        VmOutcome::Ok(exp_core),
                        "holw_sdk::detwasm assert_return mismatch on `{fname}`"
                    );
                    n_core_crosschecked += 1;
                }
            }
            "assert_trap" => {
                let inv = lst[1].as_list().unwrap();
                assert_eq!(inv[0].as_atom(), Some("invoke"));
                let fname = std::str::from_utf8(inv[1].as_str_bytes().unwrap()).unwrap();
                let args: Vec<HVal> = inv[2..].iter().map(parse_wast_const_val).collect();
                let msg = std::str::from_utf8(lst[2].as_str_bytes().unwrap()).unwrap();
                let exp_cls = expected_trap_class(msg);

                let res = hol_inst.as_mut().unwrap().invoke(fname, &args, 1_000_000);
                match res {
                    Err(got_cls) => assert_eq!(
                        got_cls, exp_cls,
                        "assert_trap `{fname}` class mismatch: got {got_cls}, expected {exp_cls}"
                    ),
                    Ok(vals) => panic!("assert_trap `{fname}` expected {exp_cls}, returned {vals:?}"),
                }
                n_trap += 1;

                if !core_unsupported_exports.contains(fname) && !stateful_exports.contains(fname) {
                    let core_args: Vec<CoreVal> = args.iter().map(|v| v.to_core()).collect();
                    let cres = eval_export(core_mod.as_ref().unwrap(), fname, &core_args, None, 1_000_000);
                    match cres.outcome {
                        VmOutcome::Trap(ct) => assert!(
                            core_trap_matches_hol(ct, exp_cls),
                            "holw_sdk::detwasm trap mismatch on `{fname}`: got {ct:?}, expected {exp_cls}"
                        ),
                        VmOutcome::Ok(v) => panic!(
                            "holw_sdk::detwasm expected trap {exp_cls} on `{fname}`, got Ok({v:?})"
                        ),
                    }
                    n_core_crosschecked += 1;
                }
            }
            "assert_invalid" => {
                let wasm = compile_wat_module(&lst[1], &empty_excl);
                assert!(
                    HolWasmInstance::instantiate(&wasm, &spec).is_err(),
                    "assert_invalid module unexpectedly passed HolWasmSpec validation"
                );
                n_invalid += 1;
            }
            "assert_malformed" => {
                let wasm = compile_wat_module(&lst[1], &empty_excl);
                assert!(
                    HolWasmInstance::instantiate(&wasm, &spec).is_err(),
                    "assert_malformed module unexpectedly passed HolWasmSpec decoding"
                );
                assert!(
                    parse_det_wasm(&wasm).is_err(),
                    "assert_malformed module unexpectedly passed holw_sdk::detwasm"
                );
                n_malformed += 1;
            }
            other => panic!("unexpected wast directive {other}"),
        }
    }

    assert_eq!(n_return, 51, "expected 51 assert_return (50 fixture + 1 binary), got {n_return}");
    assert_eq!(n_trap, 13, "expected 13 assert_trap from detwasm_offline.wast, got {n_trap}");
    assert_eq!(n_invalid, 4, "expected 4 assert_invalid from detwasm_offline.wast");
    assert_eq!(n_malformed, 1, "expected 1 assert_malformed");
    assert!(n_core_crosschecked >= 50, "expected >= 50 holw_sdk::detwasm cross-checks, got {n_core_crosschecked}");

    // 4. Deterministic Seeded Differential Fuzzing (500 valid + 100 invalid DetWasm modules)
    let mut rng = SplitMix64::new(0x5752_454C_4150_5235);
    let mut fuzz_ok = 0usize;
    let mut fuzz_traps: BTreeMap<&'static str, usize> = BTreeMap::new();

    for idx in 0..500usize {
        let wasm = gen_valid_fuzz_module(&mut rng, idx);

        // Engine A: holw_sdk::detwasm (tested twice to prove 100% determinism!)
        let core_m = parse_det_wasm(&wasm)
            .unwrap_or_else(|e| panic!("fuzz case {idx} failed holw_sdk::detwasm parse: {e:?}"));
        let r1 = eval_export(&core_m, "main", &[], None, 100_000);
        let r2 = eval_export(&core_m, "main", &[], None, 100_000);
        assert_eq!(r1, r2, "fuzz case {idx} non-deterministic in holw_sdk::detwasm");

        // Engine B: independent .hol-table-driven interpreter (specs/targets/wasm/*.hol)
        let mut h_inst = HolWasmInstance::instantiate(&wasm, &spec)
            .unwrap_or_else(|e| panic!("fuzz case {idx} failed HolWasmSpec instantiate: {e}"));
        let h_res = h_inst.invoke("main", &[], 100_000);

        match (r1.outcome, h_res) {
            (VmOutcome::Ok(Some(cv)), Ok(hv)) => {
                assert_eq!(hv.len(), 1);
                assert_eq!(
                    cv,
                    hv[0].to_core(),
                    "fuzz case {idx} value divergence: core={cv:?}, hol={hv:?}"
                );
                fuzz_ok += 1;
            }
            (VmOutcome::Trap(ct), Err(ht)) => {
                assert!(
                    core_trap_matches_hol(ct, ht),
                    "fuzz case {idx} trap divergence: core={ct:?}, hol={ht}"
                );
                *fuzz_traps.entry(ht).or_insert(0) += 1;
            }
            (core_out, hol_out) => panic!(
                "fuzz case {idx} outcome divergence: core={core_out:?}, hol={hol_out:?}"
            ),
        }
    }
    assert!(fuzz_ok > 350, "expected mostly succeeding fuzz cases, got {fuzz_ok}");
    assert!(!fuzz_traps.is_empty(), "expected fuzz trap coverage");

    // 5. Invalid/forbidden DetWasm fuzz rejection (100 generated invalid binaries)
    for idx in 0..100usize {
        let bad = gen_invalid_fuzz_module(&mut rng, idx);
        assert!(
            parse_det_wasm(&bad).is_err(),
            "invalid fuzz module {idx} was NOT rejected by holw_sdk::detwasm::parse_det_wasm"
        );
    }

    // 6. Explicit OutOfFuel determinism check via eval_module_bytes
    let infinite_loop = encode_fuzz_module(&FuzzModuleSpec {
        types: &[(&[], &[VT_I32])],
        func_type_idxs: &[0],
        func_bodies: &[(&[], &[0x03, 0x40, 0x0C, 0x00, 0x0B, 0x41, 0x00])],
        has_memory: false,
        mem_max: None,
        data_seg: None,
        globals: &[],
        table_elems: None,
    });
    let loop_mod = parse_det_wasm(&infinite_loop).expect("parse loop module");
    let oof1 = eval_module_bytes(&loop_mod, &[], 5);
    let oof2 = eval_module_bytes(&loop_mod, &[], 5);
    assert_eq!(oof1.outcome, VmOutcome::Trap(Trap::OutOfFuel));
    assert_eq!(oof1, oof2, "OutOfFuel run must be 100% deterministic");
}
