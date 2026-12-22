#![forbid(unsafe_code)]

//! Stage 6 `PR-61` Step 2: Proved `ChkISA` Checker `K_x86_64_eval`
//! (`archive/checkers/k_x86_64_eval/`, external ID block `0x303B_xxxx`).
//!
//! Guarantees:
//! - `#![forbid(unsafe_code)]`, zero `.unwrap()`, `.expect()`, or `panic!` in `src/`.
//! - Compiles via `CheckerForge` (`CheckIR -> ChkISA`) into a `ChkISA` program checking
//!   Lock 3 §3.6 `WK6C` certificates (`magic="WK6C"`, `target_id=0x0002`, `cert_kind ∈ 1..=4`):
//!   - ELF64 header, 3 W^X `PT_LOAD`s (`R`/`RX`/`RW`), NX `PT_GNU_STACK`, `p_align == 0x1000`,
//!     zero `PT_INTERP`/`PT_DYNAMIC`;
//!   - Full-image 64-bit FNV-1a integrity check against 1-byte tampering;
//!   - Single-pass `O(n_instrs)` 58-op `linux_x86_64/isa.hol` decoder;
//!   - Per-instruction `block_map` (`EVAL_TRACE`/`LOWER_SIM`) witness match;
//!   - Lock 3 §2.4 `CT_TAINT` address-vs-value taint fixpoint (permits secret stack spills,
//!     rejects secret `Jcc`, secret-indexed `LOAD`, secret `DIV`/`IDIV`);
//!   - `PosixDisk` durability syscall sequence automaton (`openat -> write -> fsync(tmp) ->
//!     close -> renameat -> fsync(dir)`, rejecting omitted `fsync(tmp)` or `fsync(dir)`);
//!   - Lock 1 Rule 5.4 `ctx[0..2]` exact byte-check.
//! - Registers live into C99 `core/seed/build/holw-seed` via `.reg` with `used_axioms <= 0x07`,
//!   `hyps == 0`, `conditional_bridges == 0`, genuine `soundness_template(&code)`, and a live
//!   `0x07` non-vacuity disproof.

pub mod checker_ir;
pub mod soundness;
pub mod theory;
pub mod wk6c;

use checker_forge::{CfRamTheorems, CheckerForgeBundle, ReflectedHolTheorems};
use holw_core::core::Core;
use holw_core::sha256::Hash;
use target_linux_x86_64::spec::load_repo_specs;

use crate::checker_ir::{compile_kx86_64_eval, Kx64Compiled};
use crate::soundness::prove_kx86_64_soundness;
use crate::theory::{admit_kx64_theory, build_kx64_reflected_pkgs, Kx64PkgBundle, Kx64Theory};
use crate::wk6c::{build_x64_corpus, X64CorpusCase};

/// Complete forged `K_x86_64_eval` checker artifact ready for live `SeedCore::register_checker`.
#[derive(Debug, Clone)]
pub struct Kx64ForgedChecker {
    pub soundness_thm: Hash,
    pub compiled: Kx64Compiled,
    pub pkgs: Kx64PkgBundle,
    pub theory: Kx64Theory,
    pub corpus: Vec<X64CorpusCase>,
}

/// End-to-end `CheckerForge` synthesis of `K_x86_64_eval`:
/// 1. Loads pinned `specs/targets/linux_x86_64/{isa.hol,syscalls.hol}` and builds the 4 canonical
///    `linux_x86_64` ELF64 corpus cases (`Seats`, `Store`, `ArxCrypto`, `DurableStore`) + `WK6C` certs.
/// 2. Admits the `0x303B_xxxx` `0x07` theory, Rule 5.4 `ctx[0..2]`, standalone `K_0` proofs, and
///    mandatory `0x07` non-vacuity disproof in `core`.
/// 3. Proves reflected `C_PROV_HOLW_V2` packages using all 3 Rule 5.4 `ctx[0..2]` entries.
/// 4. Compiles `K_x86_64_eval` (`CheckIR -> ChkISA`) via `CheckerForge`.
/// 5. Synthesizes and verifies the exact `0x07` `soundness_template(&code)` proof.
pub fn forge_kx86_64_eval_checker(
    core: &mut Core,
    bundle: &CheckerForgeBundle,
    rhol: &ReflectedHolTheorems,
    ram: &CfRamTheorems,
) -> Result<Kx64ForgedChecker, String> {
    let specs = load_repo_specs().map_err(|e| format!("load_repo_specs: {e}"))?;
    let corpus = build_x64_corpus()?;
    let theory = admit_kx64_theory(core, bundle, &specs, &corpus)?;
    let pkgs = build_kx64_reflected_pkgs(core, bundle, rhol, &theory, &corpus)?;

    let mut case_tails = Vec::with_capacity(corpus.len());
    for (i, case) in corpus.iter().enumerate() {
        case_tails.push((
            pkgs.full_pkgs[i].len() as u64,
            pkgs.case_tails[i].clone(),
            case.cert_kind,
            case.img_len,
            case.img_hash,
        ));
    }
    let compiled = compile_kx86_64_eval(&pkgs.sig_ctx_prefix, &case_tails)?;
    let soundness_thm = prove_kx86_64_soundness(core, bundle, ram, &compiled, &pkgs)?;

    Ok(Kx64ForgedChecker {
        soundness_thm,
        compiled,
        pkgs,
        theory,
        corpus,
    })
}
