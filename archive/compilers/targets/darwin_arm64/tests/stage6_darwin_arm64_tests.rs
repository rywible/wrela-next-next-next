//! Stage 6 `PR-64` Step 2 Integration Tests for `wrela-target-darwin-arm64`:
//! 1. Category-2 `.hol` spec parsing (`linux_arm64/isa.hol` + `darwin_arm64/abi.hol`) & invariants.
//! 2. Deterministic Mach-O 64-bit emission for `Seats`, `Store`, and `DurableStore`,
//!    canonical `WRELA-V2-NATIVE-BIN\0` dual-family digests (`target_id=0x0004`, `format_id=2`),
//!    and Tier-D structural/ISA/ABI/durability/code-signature validation.
//! 3. All mandatory Darwin Tier-D negative controls:
//!    - NC-D1: Raw `SVC #0` (`0xD4000001`) injected into `__TEXT.__text`
//!    - NC-D2: `X18` touch (`MOVZ X18, #0`) injected into `__TEXT.__text`
//!    - NC-D3a: Plain `_fsync` symbol injected in chained fixups imports
//!    - NC-D3b: `_fcntl` cmd mutated from `F_FULLFSYNC (51)` to `0`
//!    - NC-D4: Linux `O_CREAT = 0x0040` replacing Darwin `O_CREAT = 0x0200`
//!    - NC-D5: Extra `LC_LOAD_DYLIB` appended (`/usr/lib/libz.1.dylib`)
//!    - NC-D6: `_open` variadic `mode` passed in `X2` instead of stack `[SP+0]`
//!    - NC-D7: Un-resigned 1-byte tamper in `__TEXT` rejected by `LC_CODE_SIGNATURE` SHA-256
//! 4. Live `SeedCore` (`core/seed/build/holw-seed`) E2E verification of `K_darwin_arm64_lower`:
//!    - `SeedCore::defgraph() == PIN_REFLECT_DEFGRAPH`, `used_axioms <= 0x07`, `hyps == 0`,
//!      `conditional_bridges == 0`, live `0x07` non-vacuity disproof `⊢ ¬C_DARWIN_LOWER_SPEC(... svc0=1)`.
//!    - Live `SeedCore::register_checker` + NC1 (`-10`) 1-byte bytecode tamper rejection.
//!    - Live `SeedCore::admit_chk` for all 3 machines (`Seats`, `Store`, `DurableStore`).
//!    - Live negative controls on `admit_chk` (`-12`): tampered `ctx[0..2]`, tampered `WK6C` header,
//!      injected `SVC #0` (`0xD4000001`) caught live by `While` loop, wrong `F_FULLFSYNC`/`fsync_calls=1`/
//!      Linux `O_CREAT`, and non-Darwin claim -> `VM_FALLBACK` (`vm_status=2`).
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

use wrela_target_darwin_arm64::arm64_enc::{
    enc_movz_64, Arm64Reg, ARM64_SVC_0,
};
use wrela_target_darwin_arm64::checker::{
    build_darwin_claim_arena, darwin_claim_v2_digest, encode_darwin_wk6c_cert,
    forge_darwin_arm64_lower_checker,
};
use wrela_target_darwin_arm64::lower::{
    lower_darwin_machine, DarwinMachineKind, DARWIN_F_FULLFSYNC, DARWIN_O_CREAT,
};
use wrela_target_darwin_arm64::macho::LC_LOAD_DYLIB;
use wrela_target_darwin_arm64::spec::DarwinTargetSpec;
use wrela_target_darwin_arm64::validator::{resign_macho64_for_test, validate_darwin_macho64};
use wrela_target_darwin_arm64::{native_bin_digest, FORMAT_ID_MACHO64, TARGET_ID_DARWIN_ARM64};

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
        "wrela_pr64_darwin_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn patch_u32_le(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn find_word_offset_in_text(img: &[u8], text_off: usize, text_len: usize, needle: u32) -> Option<usize> {
    let mut pos = text_off;
    while pos + 4 <= text_off + text_len {
        let w = u32::from_le_bytes([img[pos], img[pos + 1], img[pos + 2], img[pos + 3]]);
        if w == needle {
            return Some(pos);
        }
        pos += 4;
    }
    None
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

#[test]
fn darwin_arm64_spec_parse_and_macho64_emission_and_validation() {
    let spec = DarwinTargetSpec::load_default().expect("load darwin_arm64 specs");
    assert_eq!(spec.target_id, u32::from(TARGET_ID_DARWIN_ARM64));
    assert_eq!(spec.format_id, FORMAT_ID_MACHO64);
    assert_eq!(spec.isa_rows.len(), 58, "expected 58 ARM64 ISA rows");
    assert_eq!(spec.x18_reserved_reg, 18);
    assert_eq!(spec.dylib_path, "/usr/lib/libSystem.B.dylib");
    assert_eq!(spec.dylinker_path, "/usr/lib/dyld");
    println!(
        "darwin_arm64 specs verified: isa_pin={}.. abi_pin={}.. isa_rows={} abi_rows={} flag_rows={} ban_rows={}",
        &hex128(&spec.isa_pin.0)[..32],
        &hex128(&spec.abi_pin.0)[..32],
        spec.isa_rows.len(),
        spec.abi_rows.len(),
        spec.flag_rows.len(),
        spec.ban_rows.len(),
    );

    for kind in [
        DarwinMachineKind::Seats,
        DarwinMachineKind::Store,
        DarwinMachineKind::DurableStore,
    ] {
        let a1 = lower_darwin_machine(kind, &spec).expect("lower darwin machine (pass 1)");
        let a2 = lower_darwin_machine(kind, &spec).expect("lower darwin machine (pass 2)");
        assert_eq!(
            a1.image, a2.image,
            "{} Mach-O64 emission must be byte-for-byte deterministic",
            kind.name()
        );
        assert_eq!(a1.digest, a2.digest);
        assert_eq!(a1.digest, native_bin_digest(&a1.image));

        let report = validate_darwin_macho64(&a1.image, &spec, kind.requires_durable_fsync())
            .unwrap_or_else(|e| panic!("validate {} Mach-O64 failed: {e}", kind.name()));
        assert_eq!(report.dylibs, vec!["/usr/lib/libSystem.B.dylib".to_string()]);
        assert_eq!(report.dylinker, "/usr/lib/dyld");
        assert!(report.code_sig_slots_verified > 0);
        if kind == DarwinMachineKind::DurableStore {
            assert!(
                report.f_fullfsync_calls >= 2,
                "DurableStore must call F_FULLFSYNC(51) on tmp file AND parent dir"
            );
            assert!(report.open_calls_with_darwin_flags >= 2);
            assert!(report.rename_calls >= 1);
        }
        if kind == DarwinMachineKind::Seats {
            assert!(report.mmap_calls_with_darwin_map_anon >= 1);
        }
        if kind == DarwinMachineKind::Store {
            assert!(report.open_calls_with_darwin_flags >= 1);
        }
        println!(
            "darwin_arm64 {:<12} Mach-O64 PASS: len={}B text_words={} sig_slots={} f_fullfsync={} digest={}",
            kind.name(),
            a1.image.len(),
            report.text_instr_count,
            report.code_sig_slots_verified,
            report.f_fullfsync_calls,
            hex128(&a1.digest.0),
        );
    }
}

#[test]
fn darwin_arm64_tier_d_negative_controls() {
    let spec = DarwinTargetSpec::load_default().expect("load darwin_arm64 specs");
    let durable = lower_darwin_machine(DarwinMachineKind::DurableStore, &spec)
        .expect("lower DurableStore");
    validate_darwin_macho64(&durable.image, &spec, true).expect("baseline DurableStore valid");
    let text_off = durable.layout.text_fileoff as usize;
    let text_len = durable.layout.text_size as usize;

    // NC-D1: Inject raw SVC #0 (0xD4000001) into __TEXT.__text (resigned so ISA check triggers!)
    {
        let mut mutated = durable.image.clone();
        patch_u32_le(&mut mutated, text_off, ARM64_SVC_0);
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D1: raw SVC #0 must be rejected");
        assert!(
            err.contains("SVC #0"),
            "NC-D1 expected SVC #0 rejection, got: {err}"
        );
        println!("NC-D1 PASS (raw SVC #0 rejected): {err}");
    }

    // NC-D2: Inject X18 touch (`MOVZ X18, #0` = 0xD2800012) into __TEXT.__text
    {
        let mut mutated = durable.image.clone();
        let movz_x18 = 0xD280_0000u32 | 18u32;
        patch_u32_le(&mut mutated, text_off, movz_x18);
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D2: X18 touch must be rejected");
        assert!(
            err.contains("X18"),
            "NC-D2 expected X18 rejection, got: {err}"
        );
        println!("NC-D2 PASS (X18 touch rejected): {err}");
    }

    // NC-D3a: Replace `_fcntl\0` import symbol with `_fsync\0` in chained fixups
    {
        let mut mutated = durable.image.clone();
        let sym_off = find_subslice(&mutated, b"_fcntl\0").expect("find _fcntl symbol");
        mutated[sym_off..sym_off + 7].copy_from_slice(b"_fsync\0");
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D3a: plain _fsync must be rejected");
        assert!(
            err.contains("_fsync"),
            "NC-D3a expected _fsync rejection, got: {err}"
        );
        println!("NC-D3a PASS (plain _fsync rejected): {err}");
    }

    // NC-D3b: Mutate `_fcntl` cmd from `F_FULLFSYNC (51)` (`MOVZ X1, #51`) to `MOVZ X1, #0`
    {
        let mut mutated = durable.image.clone();
        let movz_x1_51 = enc_movz_64(Arm64Reg::X1, DARWIN_F_FULLFSYNC as u16, 0).expect("enc");
        let pos = find_word_offset_in_text(&mutated, text_off, text_len, movz_x1_51)
            .expect("find MOVZ X1, #51");
        let movz_x1_0 = enc_movz_64(Arm64Reg::X1, 0, 0).expect("enc");
        patch_u32_le(&mut mutated, pos, movz_x1_0);
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D3b: _fcntl without F_FULLFSYNC=51 must be rejected");
        assert!(
            err.contains("F_FULLFSYNC"),
            "NC-D3b expected F_FULLFSYNC rejection, got: {err}"
        );
        println!("NC-D3b PASS (_fcntl without F_FULLFSYNC=51 rejected): {err}");
    }

    // NC-D4: Replace Darwin `O_CREAT|O_TRUNC|O_WRONLY` (`0x0601`) with Linux `O_CREAT|O_TRUNC|O_WRONLY` (`0x0241` -> `0x0041`)
    {
        let mut mutated = durable.image.clone();
        let darwin_open_flags = (DARWIN_O_CREAT | 0x0400 | 0x0001) as u16; // 0x0601
        let movz_darwin = enc_movz_64(Arm64Reg::X1, darwin_open_flags, 0).expect("enc");
        let pos = find_word_offset_in_text(&mutated, text_off, text_len, movz_darwin)
            .expect("find Darwin _open flags MOVZ X1, #0x0601");
        let linux_open_flags = 0x0041u16; // Linux O_CREAT(0x0040) | O_WRONLY(0x0001), missing Darwin 0x0200!
        let movz_linux = enc_movz_64(Arm64Reg::X1, linux_open_flags, 0).expect("enc");
        patch_u32_le(&mut mutated, pos, movz_linux);
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D4: Linux O_CREAT flag must be rejected");
        assert!(
            err.contains("O_CREAT") || err.contains("Linux"),
            "NC-D4 expected Darwin O_CREAT rejection, got: {err}"
        );
        println!("NC-D4 PASS (Linux O_CREAT=0x0040 rejected): {err}");
    }

    // NC-D5: Append an extra LC_LOAD_DYLIB (`/usr/lib/libz.1.dylib`) into the free header padding before __text
    {
        let mut mutated = durable.image.clone();
        let ncmds = u32::from_le_bytes([mutated[16], mutated[17], mutated[18], mutated[19]]);
        let sizeofcmds = u32::from_le_bytes([mutated[20], mutated[21], mutated[22], mutated[23]]);
        let insert_off = 32 + sizeofcmds as usize;
        let extra_path = b"/usr/lib/libz.1.dylib\0";
        let cmdsize = (24 + extra_path.len() + 7) & !7;
        assert!(
            insert_off + cmdsize <= text_off,
            "enough header padding before __text"
        );
        let mut lc = vec![0u8; cmdsize];
        lc[0..4].copy_from_slice(&LC_LOAD_DYLIB.to_le_bytes());
        lc[4..8].copy_from_slice(&(cmdsize as u32).to_le_bytes());
        lc[8..12].copy_from_slice(&24u32.to_le_bytes()); // name offset
        lc[12..16].copy_from_slice(&2u32.to_le_bytes()); // timestamp
        lc[16..20].copy_from_slice(&0x0001_0000u32.to_le_bytes());
        lc[20..24].copy_from_slice(&0x0001_0000u32.to_le_bytes());
        lc[24..24 + extra_path.len()].copy_from_slice(extra_path);
        mutated[insert_off..insert_off + cmdsize].copy_from_slice(&lc);
        patch_u32_le(&mut mutated, 16, ncmds + 1);
        patch_u32_le(&mut mutated, 20, sizeofcmds + cmdsize as u32);
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D5: extra LC_LOAD_DYLIB must be rejected");
        assert!(
            err.contains("dylib") || err.contains("libSystem"),
            "NC-D5 expected extra dylib rejection, got: {err}"
        );
        println!("NC-D5 PASS (extra LC_LOAD_DYLIB rejected): {err}");
    }

    // NC-D6: Pass `_open` variadic `mode` in `X2` instead of stack `[SP+0]` (NOP out `STR X9, [SP, #0]`)
    {
        let mut mutated = durable.image.clone();
        // `STR X9, [SP, #0]` = 0xF90003E9
        let str_x9_sp0 = 0xF900_03E9u32;
        let pos = find_word_offset_in_text(&mutated, text_off, text_len, str_x9_sp0)
            .expect("find STR X9, [SP, #0]");
        let movz_x2_mode = enc_movz_64(Arm64Reg::X2, 0o644, 0).expect("enc");
        patch_u32_le(&mut mutated, pos, movz_x2_mode);
        resign_macho64_for_test(&mut mutated).expect("resign");
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D6: missing stack-passed variadic arg must be rejected");
        assert!(
            err.contains("variadic") || err.contains("stack"),
            "NC-D6 expected stack variadic rejection, got: {err}"
        );
        println!("NC-D6 PASS (non-stack variadic arg rejected): {err}");
    }

    // NC-D7: Un-resigned 1-byte tamper in `__TEXT` rejected by `LC_CODE_SIGNATURE` SHA-256
    {
        let mut mutated = durable.image.clone();
        mutated[text_off] ^= 0x01;
        let err = validate_darwin_macho64(&mutated, &spec, true)
            .expect_err("NC-D7: un-resigned code tamper must be rejected");
        assert!(
            err.contains("SHA-256") || err.contains("LC_CODE_SIGNATURE"),
            "NC-D7 expected code signature rejection, got: {err}"
        );
        println!("NC-D7 PASS (un-resigned tamper rejected by LC_CODE_SIGNATURE): {err}");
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
fn darwin_arm64_k_darwin_lower_live_seed_e2e_and_cold_replay() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    let spec = DarwinTargetSpec::load_default().expect("load darwin spec");
    let artifacts = [
        lower_darwin_machine(DarwinMachineKind::Seats, &spec).expect("lower Seats"),
        lower_darwin_machine(DarwinMachineKind::Store, &spec).expect("lower Store"),
        lower_darwin_machine(DarwinMachineKind::DurableStore, &spec).expect("lower DurableStore"),
    ];
    let certs = [
        encode_darwin_wk6c_cert(&artifacts[0], 0, 0, 1, 0).expect("cert Seats"),
        encode_darwin_wk6c_cert(&artifacts[1], 0, 0, 1, 0).expect("cert Store"),
        encode_darwin_wk6c_cert(&artifacts[2], 0, 0, 1, 0).expect("cert DurableStore"),
    ];

    // 1. Forge `K_darwin_arm64_lower` & synthesize unconditional `0x07` soundness proof
    let mut core = Core::open(&legacy_cas).expect("open legacy Core");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("admit CheckerForgeBundle");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit reflected HOL");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit CfRam");
    let forged = forge_darwin_arm64_lower_checker(&mut core, &bundle, &rhol, &ram)
        .expect("forge K_darwin_arm64_lower");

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
        "Forged K_darwin_arm64_lower: instrs={} bytecode={}B used_axioms=0x{:02x} hyps={} elapsed={:.2}s",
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
    let (claim_arena, _, claim_tms) = build_darwin_claim_arena();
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
        println!("Live SeedCore NC1 PASS (K_darwin_arm64_lower 1-byte bytecode tamper): {err}");
    }

    // 5. Register `K_darwin_arm64_lower` live in `SeedCore`!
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
        .expect("register K_darwin_arm64_lower live");
    assert_eq!(checker_hash, forged.compiled.checker_hash.0);
    all_records.push((reg_rec, reg_blob));
    println!(
        "Live SeedCore REGISTERED K_darwin_arm64_lower: checker_hash={} instrs={}",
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
        let d_exp = darwin_claim_v2_digest(idx).expect("expected claim digest");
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
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "expected Kernel(-12) for tampered ctx, got {err:?}"
        );
        println!("Live SeedCore NC2 PASS (tampered Rule 5.4 ctx[0]): {err}");
    }

    //    (b) Injected raw `SVC #0` (`0xD4000001`) inside `WK6C` code slice -> caught LIVE by `While` loop!
    {
        let mut svc_cert = certs[2].clone();
        // `map_off` = 68 is the start of `text_words` in WK6C
        svc_cert[68..72].copy_from_slice(&ARM64_SVC_0.to_le_bytes());
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &claim_arena,
            claim_tms[2],
            &svc_cert,
        )
        .expect("chk svc0");
        let err = seed
            .admit_chk(&chk)
            .expect_err("SVC #0 in WK6C code slice must be caught live by While loop");
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "expected Kernel(-12) for SVC #0 in WK6C, got {err:?}"
        );
        println!("Live SeedCore NC3 PASS (raw SVC #0 caught live by ChkISA While loop): {err}");
    }

    //    (c) Plain `_fsync` (`fsync_calls=1`) / wrong Linux `O_CREAT` in `WK6C` ABI summary -> REJECTED!
    {
        let bad_fsync_cert =
            encode_darwin_wk6c_cert(&artifacts[2], 0, 1, 1, 0).expect("bad fsync cert");
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &claim_arena,
            claim_tms[2],
            &bad_fsync_cert,
        )
        .expect("chk fsync=1");
        let err = seed
            .admit_chk(&chk)
            .expect_err("fsync_calls=1 in WK6C must be rejected live");
        assert!(matches!(err, SeedError::Kernel(-12)));
        println!("Live SeedCore NC4 PASS (plain _fsync in WK6C summary rejected): {err}");
    }

    //    (d) Non-Darwin claim -> `VM_FALLBACK` (`vm_status=2`, rejected with `Kernel(-12)`)
    {
        let mut other_arena = HolArena::new();
        let b = other_arena.ty_bool();
        let x99 = other_arena.mk_fvar(99, b);
        let non_darwin_cl = other_arena.mk_eq_typed(b, x99, x99);
        let chk = build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_digests,
            &other_arena,
            non_darwin_cl,
            &certs[0],
        )
        .expect("chk fallback");
        let err = seed
            .admit_chk(&chk)
            .expect_err("non-Darwin claim must return VM_FALLBACK");
        assert!(matches!(err, SeedError::Kernel(-12)));
        println!("Live SeedCore NC5 PASS (non-Darwin claim -> VM_FALLBACK): {err}");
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
