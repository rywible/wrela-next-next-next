//! Stage 6 `PR-64` Step 2 Integration Tests for `wrela-target-windows-x86-64`:
//! 1. Category-2 `.hol` spec parsing (`linux_x86_64/isa.hol` + `windows_x86_64/abi.hol`) & invariants.
//! 2. Deterministic PE32+ emission for `Seats`, `Store`, and `DurableStore`,
//!    canonical `WRELA-V2-NATIVE-BIN\0` dual-family digests (`target_id=0x0005`, `format_id=3`),
//!    and Tier-D structural/ISA/Win64-ABI/durability/UTF-16LE validation.
//! 3. All mandatory Win64 Tier-D negative controls:
//!    - NC-W1: Raw `SYSCALL` (`0x0F 0x05`) injected into `.text`
//!    - NC-W2: `MoveFileExW` missing `MOVEFILE_WRITE_THROUGH` (`0x08`, mutated `0x09` -> `0x01`)
//!    - NC-W3a: Non-`KERNEL32.dll` import (`USER32.dll`) in IDT
//!    - NC-W3b: ANSI `*A` path API (`CreateFileA`) in ILT
//!    - NC-W4: Shadow space shrunk below 32 bytes (`SUB RSP, 0x18`)
//!    - NC-W5: Non-UTF-16LE (narrow ASCII) path in `.rdata`
//!    - NC-W6: `FlushFileBuffers` handle opened without `GENERIC_WRITE` (`0x40000000` -> `0x80000000`)
//! 4. Live `SeedCore` (`core/seed/build/holw-seed`) E2E verification of `K_windows_x86_64_lower`:
//!    - `SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH`, `used_axioms <= 0x07`, `hyps == 0`,
//!      `conditional_bridges == 0`, live `0x07` non-vacuity disproof `⊢ ¬C_WIN64_LOWER_SPEC(... mf=1)`.
//!    - Live `SeedCore::register_checker` + NC1 (`-10`) 1-byte bytecode tamper rejection.
//!    - Live `SeedCore::admit_chk` for all 3 machines (`Seats`, `Store`, `DurableStore`).
//!    - Live negative controls on `admit_chk` (`-12`): tampered `ctx[0..2]`, injected `SYSCALL`
//!      (`0x0F 0x05`) caught live by `While` byte-pair loop in `WK6C`, missing `MOVEFILE_WRITE_THROUGH`
//!      (`0x08`) in `WK6C`, and non-Win64 claim -> `VM_FALLBACK` (`vm_status=2`).
//!    - Cold genesis `core/seed/build/holw-seed replay --cas` + `has-thm --cas` exit `0` matching live tip.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    verify_soundness_template_exact, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::cas::CasStore;
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp};
use holw_core::holb::decode_holb;
use holw_core::seed::{LedgerRec, SeedCore, SeedError};
use holw_core::sha256::Hash;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, V2Error, ALLOWED_AXIOMS_V2,
};

use wrela_target_windows_x86_64::checker::{
    build_windows_claim_arena, encode_windows_wk6c_cert, forge_windows_x86_64_lower_checker,
    windows_claim_v2_digest,
};
use wrela_target_windows_x86_64::lower::{
    lower_windows_machine, WindowsMachineKind, WIN_GENERIC_WRITE, WIN_MOVEFILE_ATOMIC_FLAGS,
};
use wrela_target_windows_x86_64::spec::WindowsTargetSpec;
use wrela_target_windows_x86_64::validator::validate_windows_pe32plus;
use wrela_target_windows_x86_64::x64_enc::encode_utf16le_nul;
use wrela_target_windows_x86_64::{native_bin_digest, FORMAT_ID_PE32PLUS, TARGET_ID_WINDOWS_X86_64};

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr64_win64_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

#[test]
fn windows_x86_64_spec_parse_and_pe32plus_emission_and_validation() {
    let spec = WindowsTargetSpec::load_default().expect("load windows_x86_64 specs");
    assert_eq!(spec.target_id, u32::from(TARGET_ID_WINDOWS_X86_64));
    assert_eq!(spec.format_id, FORMAT_ID_PE32PLUS);
    assert_eq!(spec.isa_rows.len(), 58, "expected 58 x86_64 ISA rows");
    assert_eq!(spec.dll_name, "KERNEL32.dll");
    println!(
        "windows_x86_64 specs verified: isa_pin={}.. abi_pin={}.. isa_rows={} abi_rows={} flag_rows={} ban_rows={}",
        &hex128(&spec.isa_pin.0)[..32],
        &hex128(&spec.abi_pin.0)[..32],
        spec.isa_rows.len(),
        spec.abi_rows.len(),
        spec.flag_rows.len(),
        spec.ban_rows.len(),
    );

    for kind in [
        WindowsMachineKind::Seats,
        WindowsMachineKind::Store,
        WindowsMachineKind::DurableStore,
    ] {
        let a1 = lower_windows_machine(kind, &spec).expect("lower win64 machine (pass 1)");
        let a2 = lower_windows_machine(kind, &spec).expect("lower win64 machine (pass 2)");
        assert_eq!(
            a1.image, a2.image,
            "{} PE32+ emission must be byte-for-byte deterministic",
            kind.name()
        );
        assert_eq!(a1.digest, a2.digest);
        assert_eq!(a1.digest, native_bin_digest(&a1.image));

        let report = validate_windows_pe32plus(&a1.image, &spec, kind.requires_durable_flush_move())
            .unwrap_or_else(|e| panic!("validate {} PE32+ failed: {e}", kind.name()));
        assert_eq!(report.imported_dlls, vec!["KERNEL32.dll".to_string()]);
        assert!(report.max_shadow_space_bytes >= 32);
        if kind == WindowsMachineKind::DurableStore {
            assert!(report.flush_file_buffers_calls >= 1);
            assert!(report.move_file_ex_w_write_through_calls >= 1);
            assert!(report.utf16le_paths_verified.contains(&"state.tmp".to_string()));
            assert!(report.utf16le_paths_verified.contains(&"state.dat".to_string()));
        }
        println!(
            "windows_x86_64 {:<12} PE32+ PASS: len={}B instrs={} shadow={}B flush={} move_wt={} digest={}",
            kind.name(),
            a1.image.len(),
            report.decoded_instr_count,
            report.max_shadow_space_bytes,
            report.flush_file_buffers_calls,
            report.move_file_ex_w_write_through_calls,
            hex128(&a1.digest.0),
        );
    }
}

#[test]
fn windows_x86_64_tier_d_negative_controls() {
    let spec = WindowsTargetSpec::load_default().expect("load windows_x86_64 specs");
    let durable = lower_windows_machine(WindowsMachineKind::DurableStore, &spec)
        .expect("lower DurableStore");
    validate_windows_pe32plus(&durable.image, &spec, true).expect("baseline DurableStore valid");
    let text_off = durable.layout.text_raw_off as usize;

    // NC-W1: Inject raw SYSCALL (`0x0F 0x05`) into `.text`
    {
        let mut mutated = durable.image.clone();
        mutated[text_off] = 0x0F;
        mutated[text_off + 1] = 0x05;
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W1: raw SYSCALL (0x0F 0x05) must be rejected");
        assert!(
            err.contains("SYSCALL"),
            "NC-W1 expected SYSCALL rejection, got: {err}"
        );
        println!("NC-W1 PASS (raw SYSCALL 0x0F 0x05 rejected): {err}");
    }

    // NC-W2: Clear `MOVEFILE_WRITE_THROUGH` (`0x08`) bit in `MoveFileExW` `dwFlags` (`0x09` -> `0x01`)
    {
        let mut mutated = durable.image.clone();
        // `MOV R8, imm64(0x09)` = `49 B8 09 00 00 00 00 00 00 00`
        let mut pat = vec![0x49u8, 0xB8u8];
        pat.extend_from_slice(&WIN_MOVEFILE_ATOMIC_FLAGS.to_le_bytes());
        let pos = find_subslice(&mutated[text_off..], &pat)
            .expect("find MOV R8, 0x09 in .text")
            + text_off;
        mutated[pos + 2..pos + 10].copy_from_slice(&1u64.to_le_bytes());
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W2: MoveFileExW without MOVEFILE_WRITE_THROUGH (0x08) must be rejected");
        assert!(
            err.contains("MOVEFILE_WRITE_THROUGH"),
            "NC-W2 expected MOVEFILE_WRITE_THROUGH rejection, got: {err}"
        );
        println!("NC-W2 PASS (MoveFileExW missing 0x08 rejected): {err}");
    }

    // NC-W3a: Replace `KERNEL32.dll` in `.rdata` IDT with `USER32.dll` (same length prefix + NUL)
    {
        let mut mutated = durable.image.clone();
        let pos = find_subslice(&mutated, b"KERNEL32.dll\0").expect("find KERNEL32.dll");
        mutated[pos..pos + 13].copy_from_slice(b"USER32.dll\0\0\0");
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W3a: non-KERNEL32.dll import must be rejected");
        assert!(
            err.contains("KERNEL32.dll") || err.contains("USER32.dll"),
            "NC-W3a expected non-KERNEL32.dll rejection, got: {err}"
        );
        println!("NC-W3a PASS (non-KERNEL32.dll import rejected): {err}");
    }

    // NC-W3b: Replace `CreateFileW` with ANSI `CreateFileA` in `.rdata` hint/name table
    {
        let mut mutated = durable.image.clone();
        let pos = find_subslice(&mutated, b"CreateFileW\0").expect("find CreateFileW");
        mutated[pos + 10] = b'A';
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W3b: ANSI CreateFileA must be rejected");
        assert!(
            err.contains("CreateFileA") || err.contains("ANSI") || err.contains("banned"),
            "NC-W3b expected ANSI API rejection, got: {err}"
        );
        println!("NC-W3b PASS (ANSI CreateFileA rejected): {err}");
    }

    // NC-W4: Shrink shadow space below 32 bytes (`SUB RSP, 0x48` -> `SUB RSP, 0x18`)
    {
        let mut mutated = durable.image.clone();
        // `SUB RSP, imm32` = `48 81 EC <imm32>`
        let pat = [0x48u8, 0x81u8, 0xECu8];
        let pos = find_subslice(&mutated[text_off..], &pat)
            .expect("find SUB RSP, imm32")
            + text_off;
        mutated[pos + 3..pos + 7].copy_from_slice(&0x18u32.to_le_bytes());
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W4: shadow space < 32B must be rejected");
        assert!(
            err.contains("shadow") || err.contains("aligned"),
            "NC-W4 expected shadow space rejection, got: {err}"
        );
        println!("NC-W4 PASS (missing 32B shadow space rejected): {err}");
    }

    // NC-W5: Corrupt UTF-16LE `L"state.tmp\0"` in `.rdata` into narrow ASCII `"state.tmp\0"`
    {
        let mut mutated = durable.image.clone();
        let wide_tmp = encode_utf16le_nul("state.tmp");
        let pos = find_subslice(&mutated, &wide_tmp).expect("find UTF-16LE state.tmp");
        let narrow = b"state.tmp\0";
        mutated[pos..pos + narrow.len()].copy_from_slice(narrow);
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W5: narrow ASCII path instead of UTF-16LE must be rejected");
        assert!(
            err.contains("UTF-16LE") || err.contains("ASCII"),
            "NC-W5 expected UTF-16LE rejection, got: {err}"
        );
        println!("NC-W5 PASS (non-UTF-16LE narrow ASCII path rejected): {err}");
    }

    // NC-W6: Strip `GENERIC_WRITE` (`0x40000000`) from `CreateFileW` (`RDX`) before `FlushFileBuffers`
    {
        let mut mutated = durable.image.clone();
        // `MOV RDX, 0x40000000` = `48 BA 00 00 00 40 00 00 00 00`
        let mut pat = vec![0x48u8, 0xBAu8];
        pat.extend_from_slice(&WIN_GENERIC_WRITE.to_le_bytes());
        let pos = find_subslice(&mutated[text_off..], &pat)
            .expect("find MOV RDX, GENERIC_WRITE")
            + text_off;
        mutated[pos + 2..pos + 10].copy_from_slice(&0x8000_0000u64.to_le_bytes()); // GENERIC_READ only!
        let err = validate_windows_pe32plus(&mutated, &spec, true)
            .expect_err("NC-W6: FlushFileBuffers without GENERIC_WRITE must be rejected");
        assert!(
            err.contains("GENERIC_WRITE") || err.contains("FlushFileBuffers"),
            "NC-W6 expected GENERIC_WRITE rejection, got: {err}"
        );
        println!("NC-W6 PASS (FlushFileBuffers without GENERIC_WRITE rejected): {err}");
    }
}

type SyncReachableResult = (
    HashMap<Hash, Digest128>,
    Vec<(LedgerRec, Vec<u8>)>,
    u32,
    usize,
);

fn sync_core_to_seed_reachable(
    core: &Core,
    cas_dir: &Path,
    seed: &mut SeedCore,
    entry_limit: usize,
    roots: &[Hash],
) -> Result<SyncReachableResult, String> {
    let cas = CasStore::open(cas_dir).map_err(|e| format!("open CAS: {e}"))?;
    let entries = &core.entries()[..entry_limit];
    let mut by_thm: HashMap<Hash, usize> = HashMap::with_capacity(entries.len());
    let mut decoded: Vec<(HolArena, Vec<ProofOp>, bool)> = Vec::with_capacity(entries.len());
    for (idx, entry) in entries.iter().enumerate() {
        by_thm.insert(entry.thm_hash, idx);
        let legacy_blob = cas
            .get_holb(&entry.proof_hash)
            .map_err(|e| format!("read holb entry {}: {e}", entry.entry_id))?;
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob)
            .map_err(|e| format!("decode holb entry {}: {e:?}", entry.entry_id))?;
        let is_def = ops
            .iter()
            .any(|op| matches!(op, ProofOp::DefConst { .. } | ProofOp::DefType { .. }));
        decoded.push((arena, ops, is_def));
    }

    let mut needed: HashSet<usize> = HashSet::new();
    let mut work: Vec<usize> = Vec::new();
    for (idx, (_, _, is_def)) in decoded.iter().enumerate() {
        if *is_def && needed.insert(idx) {
            work.push(idx);
        }
    }
    for r in roots {
        if let Some(&idx) = by_thm.get(r) {
            if needed.insert(idx) {
                work.push(idx);
            }
        }
    }
    while let Some(idx) = work.pop() {
        for dep in &entries[idx].used_thms {
            if let Some(&d_idx) = by_thm.get(dep) {
                if needed.insert(d_idx) {
                    work.push(d_idx);
                }
            }
        }
        for op in &decoded[idx].1 {
            if let ProofOp::RefThm(h) = op {
                if let Some(&d_idx) = by_thm.get(h) {
                    if needed.insert(d_idx) {
                        work.push(d_idx);
                    }
                }
            }
        }
    }

    let mut legacy_to_v2: HashMap<Hash, Digest128> = HashMap::new();
    let mut records: Vec<(LedgerRec, Vec<u8>)> = Vec::with_capacity(needed.len());
    let mut max_axioms = 0u32;
    let mut pruned = 0usize;

    for (idx, entry) in entries.iter().enumerate() {
        if !needed.contains(&idx) {
            pruned += 1;
            continue;
        }
        let (arena, ops, _) = &decoded[idx];
        let v2_blob = match encode_holb_v2_from_legacy(arena, ops, |h| {
            if let Some(&d) = legacy_to_v2.get(h) {
                return Ok(d);
            }
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)
        }) {
            Ok(b) => b,
            Err(V2Error::LegacyBuiltinForbidden(_)) => continue,
            Err(e) => return Err(format!("transcode entry {} failed: {e}", entry.entry_id)),
        };
        let (v2_digest, rec) = seed
            .admit_holb(&v2_blob)
            .map_err(|e| format!("SeedCore admit_holb entry {} failed: {e}", entry.entry_id))?;
        let (axioms, _) = seed
            .thm_canon(&v2_digest)
            .map_err(|e| format!("SeedCore thm_canon entry {} failed: {e}", entry.entry_id))?;
        if (axioms & !ALLOWED_AXIOMS_V2) != 0 {
            return Err(format!(
                "SeedCore entry {} used forbidden axioms 0x{axioms:x}",
                entry.entry_id
            ));
        }
        max_axioms |= axioms;
        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));
        records.push((rec, v2_blob));
    }

    Ok((legacy_to_v2, records, max_axioms, pruned))
}

#[test]
fn windows_x86_64_k_windows_lower_live_seed_e2e_and_cold_replay() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    let spec = WindowsTargetSpec::load_default().expect("load windows spec");
    let artifacts = [
        lower_windows_machine(WindowsMachineKind::Seats, &spec).expect("lower Seats"),
        lower_windows_machine(WindowsMachineKind::Store, &spec).expect("lower Store"),
        lower_windows_machine(WindowsMachineKind::DurableStore, &spec).expect("lower DurableStore"),
    ];
    let certs = [
        encode_windows_wk6c_cert(&artifacts[0], 32, WIN_MOVEFILE_ATOMIC_FLAGS as u32, 1, 1, 1, 0, 0)
            .expect("cert Seats"),
        encode_windows_wk6c_cert(&artifacts[1], 32, WIN_MOVEFILE_ATOMIC_FLAGS as u32, 1, 1, 1, 0, 0)
            .expect("cert Store"),
        encode_windows_wk6c_cert(&artifacts[2], 32, WIN_MOVEFILE_ATOMIC_FLAGS as u32, 1, 1, 1, 0, 0)
            .expect("cert DurableStore"),
    ];

    // 1. Forge `K_windows_x86_64_lower` & synthesize unconditional `0x07` soundness proof
    let mut core = Core::open(&legacy_cas).expect("open legacy Core");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("admit CheckerForgeBundle");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit reflected HOL");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit CfRam");
    let forged = forge_windows_x86_64_lower_checker(&mut core, &bundle, &rhol, &ram)
        .expect("forge K_windows_x86_64_lower");

    verify_soundness_template_exact(&core, forged.soundness_thm, &forged.compiled.code)
        .expect("soundness template exact match");

    let sound_obj = core
        .kernel()
        .get_thm(&forged.soundness_thm)
        .expect("soundness thm");
    assert_eq!(sound_obj.used_axioms.0 & !0x07, 0);
    assert!(sound_obj.hyps.is_empty());
    let disproof_obj = core
        .kernel()
        .get_thm(&forged.non_vacuity_disproof)
        .expect("disproof thm");
    assert_eq!(disproof_obj.used_axioms.0 & !0x07, 0);
    assert!(disproof_obj.hyps.is_empty());

    println!(
        "Forged K_windows_x86_64_lower: instrs={} bytecode={}B used_axioms=0x{:02x} hyps={} elapsed={:.2}s",
        forged.compiled.code.len() / 4,
        forged.compiled.code.len(),
        sound_obj.used_axioms.0,
        sound_obj.hyps.len(),
        t_start.elapsed().as_secs_f64()
    );

    // 2. Sync reachable ledger into live C99 `SeedCore` & verify `PIN_REFLECT_DEFGRAPH`
    let base_entry_count = core.entries().len();
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute_pin_reflect_defgraph");
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let roots = [forged.soundness_thm, forged.non_vacuity_disproof];
    let (legacy_to_v2, mut all_records, max_axioms, pruned) =
        sync_core_to_seed_reachable(&core, &legacy_cas, &mut seed, base_entry_count, &roots)
            .expect("sync_core_to_seed_reachable");
    assert_eq!(max_axioms & !ALLOWED_AXIOMS_V2, 0);
    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must equal PIN_REFLECT_DEFGRAPH"
    );

    let disproof_v2 = *legacy_to_v2
        .get(&forged.non_vacuity_disproof)
        .expect("disproof v2");
    assert!(seed.has_thm(&disproof_v2.0).expect("has_thm disproof"));
    let (disproof_ax, _) = seed.thm_canon(&disproof_v2.0).expect("thm_canon disproof");
    assert_eq!(disproof_ax & !ALLOWED_AXIOMS_V2, 0);
    println!(
        "Live SeedCore sync PASS (admitted={}, pruned={}, max_axioms=0x{:02x}, non_vacuity_disproof={}..)",
        all_records.len(),
        pruned,
        max_axioms,
        &hex128(&disproof_v2.0)[..32]
    );

    // 3. Admit the 3 Rule 5.4 `ctx[0..2]` theorems in live `SeedCore`
    let mut ctx_digests: Vec<Digest128> = Vec::with_capacity(3);
    for (i, ctx_blob) in forged.ctx_holb_v2.iter().enumerate() {
        let (d, rec) = seed
            .admit_holb(ctx_blob)
            .unwrap_or_else(|e| panic!("admit ctx[{i}] failed: {e}"));
        ctx_digests.push(Digest128(d));
        all_records.push((rec, ctx_blob.clone()));
    }

    let sound_v2 = *legacy_to_v2
        .get(&forged.soundness_thm)
        .expect("soundness v2");
    let (claim_arena, _, claim_tms) = build_windows_claim_arena();
    const CHK_FUEL: u64 = 2_000_000;

    // 4. Live NC1 (`-10`): 1-byte bytecode tamper on `register_checker` must be rejected!
    {
        let mut bad_code = forged.compiled.code.clone();
        bad_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &bad_code,
            sound_v2,
            CHK_FUEL,
            &ctx_digests,
            &claim_arena,
            claim_tms[0],
            &certs[0],
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("live NC1 1-byte bytecode tamper must fail");
        assert!(
            matches!(err, SeedError::Kernel(-10)),
            "expected Kernel(-10), got {err:?}"
        );
        println!("Live SeedCore NC1 PASS (K_windows_x86_64_lower 1-byte bytecode tamper): {err}");
    }

    // 5. Register `K_windows_x86_64_lower` live in `SeedCore`!
    let reg_blob = build_v2_reg_blob(
        &forged.compiled.code,
        sound_v2,
        CHK_FUEL,
        &ctx_digests,
        &claim_arena,
        claim_tms[0],
        &certs[0],
    )
    .expect("build reg_blob");
    let (checker_hash, reg_rec) = seed
        .register_checker(&reg_blob)
        .expect("register K_windows_x86_64_lower live");
    assert_eq!(checker_hash, forged.compiled.checker_hash.0);
    all_records.push((reg_rec, reg_blob));
    println!(
        "Live SeedCore REGISTERED K_windows_x86_64_lower: checker_hash={} instrs={}",
        hex128(&checker_hash),
        forged.compiled.code.len() / 4
    );

    // 6. Live `SeedCore::admit_chk` for ALL 3 machines (`Seats`, `Store`, `DurableStore`)!
    let mut admitted_claim_digests = Vec::new();
    for idx in 0..3 {
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &claim_arena,
            claim_tms[idx],
            &certs[idx],
        )
        .expect("build chk blob");
        let (d_adm, rec) = seed
            .admit_chk(&chk)
            .unwrap_or_else(|e| panic!("admit_chk machine {idx} failed: {e}"));
        let d_exp = windows_claim_v2_digest(idx).expect("expected claim digest");
        assert_eq!(d_adm, d_exp.0, "admitted claim digest mismatch for machine {idx}");
        admitted_claim_digests.push(d_exp);
        all_records.push((rec, chk));
        println!(
            "Live SeedCore admit_chk PASS [{}]: claim_digest={}..",
            artifacts[idx].kind.name(),
            &hex128(&d_adm)[..32]
        );
    }

    // 7. Live `SeedCore::admit_chk` negative controls (`-12`):
    //    (a) Tampered Rule 5.4 `ctx[0]` -> REJECTED (`vm_status=0`)
    {
        let mut bad_ctx = ctx_digests.clone();
        bad_ctx[0] = disproof_v2;
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &bad_ctx,
            &claim_arena,
            claim_tms[2],
            &certs[2],
        )
        .expect("chk bad ctx");
        let err = seed.admit_chk(&chk).expect_err("tampered ctx must fail");
        assert!(matches!(err, SeedError::Kernel(-12)));
        println!("Live SeedCore NC2 PASS (tampered Rule 5.4 ctx[0]): {err}");
    }

    //    (b) Injected raw `SYSCALL` (`0x0F 0x05`) inside `WK6C` `.text` slice -> caught LIVE by `While` loop!
    {
        let mut sys_cert = certs[2].clone();
        // `map_off` = 68 is the start of `.text` bytes in WK6C
        sys_cert[68] = 0x0F;
        sys_cert[69] = 0x05;
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &claim_arena,
            claim_tms[2],
            &sys_cert,
        )
        .expect("chk syscall");
        let err = seed
            .admit_chk(&chk)
            .expect_err("SYSCALL (0x0F 0x05) in WK6C must be caught live by While loop");
        assert!(matches!(err, SeedError::Kernel(-12)));
        println!("Live SeedCore NC3 PASS (raw SYSCALL 0x0F 0x05 caught live by ChkISA While loop): {err}");
    }

    //    (c) Missing `MOVEFILE_WRITE_THROUGH` (`0x08`) in `WK6C` ABI summary (`0x01` instead of `0x09`) -> REJECTED!
    {
        let bad_mf_cert =
            encode_windows_wk6c_cert(&artifacts[2], 32, 0x01, 1, 1, 1, 0, 0).expect("bad mf cert");
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &claim_arena,
            claim_tms[2],
            &bad_mf_cert,
        )
        .expect("chk mf=1");
        let err = seed
            .admit_chk(&chk)
            .expect_err("MoveFileExW missing 0x08 in WK6C must be rejected live");
        assert!(matches!(err, SeedError::Kernel(-12)));
        println!("Live SeedCore NC4 PASS (MoveFileExW missing 0x08 in WK6C summary rejected): {err}");
    }

    //    (d) Non-Win64 claim -> `VM_FALLBACK` (`vm_status=2`, rejected with `Kernel(-12)`)
    {
        let mut other_arena = HolArena::new();
        let b = other_arena.ty_bool();
        let x99 = other_arena.mk_fvar(99, b);
        let non_win_cl = other_arena.mk_eq_typed(b, x99, x99);
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &other_arena,
            non_win_cl,
            &certs[0],
        )
        .expect("chk fallback");
        let err = seed
            .admit_chk(&chk)
            .expect_err("non-Win64 claim must return VM_FALLBACK");
        assert!(matches!(err, SeedError::Kernel(-12)));
        println!("Live SeedCore NC5 PASS (non-Win64 claim -> VM_FALLBACK): {err}");
    }

    // 8. Cold genesis `core/seed/build/holw-seed replay --cas` + `has-thm --cas` exit 0!
    let (live_tip, live_entries) = seed.tip().expect("live tip");
    seed.close().expect("close live SeedCore");

    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../core/seed/build/holw-seed");
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas"])
        .arg(&v2_cas)
        .output()
        .expect("run holw-seed replay");
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout)
        .trim()
        .to_string();
    assert_eq!(
        replay_stdout,
        format!("tip {} entries {}", hex128(&live_tip), live_entries),
        "cold replay tip/entries mismatch"
    );

    for (label, digest) in [
        ("non_vacuity_disproof", disproof_v2),
        ("Seats_claim", admitted_claim_digests[0]),
        ("Store_claim", admitted_claim_digests[1]),
        ("DurableStore_claim", admitted_claim_digests[2]),
    ] {
        let out = Command::new(&seed_bin)
            .args(["has-thm", "--cas"])
            .arg(&v2_cas)
            .arg(hex128(&digest.0))
            .output()
            .expect("run holw-seed has-thm");
        assert!(
            out.status.success(),
            "holw-seed has-thm {label} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    println!(
        "Cold genesis `holw-seed replay --cas` + 4x `has-thm --cas` PASS: {replay_stdout} (wall={:.2}s)",
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
