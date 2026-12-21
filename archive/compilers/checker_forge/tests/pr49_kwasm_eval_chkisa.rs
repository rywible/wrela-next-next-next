//! Stage 4 PR-49 Shard C E2E Test:
//! Proved `ChkISA` DetWasm evaluator `K_wasm_eval` via `CheckerForge`
//! against live C99 `core/seed/build/holw-seed` (`defgraph == PIN_REFLECT_DEFGRAPH`),
//! covering `Seats`, `Store`, `Universe` benchmark patterns + `OutOfFuel` + `Trap`
//! bit-for-bit against `holw_sdk::detwasm`, all 5 negative controls, and cold genesis replay.

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use checker_forge::k_wasm_eval::{
    admit_kwasm_eval_lemmas, build_kwasm_cert_from_wasm, build_kwasm_eval_checker,
    compute_prog_id, mk_kwasm_eval_claim_term, synthesize_kwasm_eval_soundness, KWasmOutcome,
    SUPPORTED_OPCODES,
};
use checker_forge::{
    build_v2_chk_blob, build_v2_reg_blob, sync_core_to_seed, verify_soundness_template_exact,
    write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::detwasm::{eval_export, parse_det_wasm, Trap, Val, VmOutcome};
use archive_theories::chkvm::compute_pin_reflect_defgraph;
use holw_sdk::v2::{hash_v2_thm_from_legacy, ALLOWED_AXIOMS_V2};

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn mk_claim(a: &mut HolArena, prog_id: u64, input: u64, fuel: u64, out: KWasmOutcome) -> holw_core::hol::TermId {
    let (st, val) = out.to_status_val();
    mk_kwasm_eval_claim_term(a, prog_id, input, fuel, st, val)
}

fn push_uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut byte = (v & 0x7F) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
}

fn push_sleb64(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let byte = (v & 0x7F) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if done {
            out.push(byte);
            break;
        } else {
            out.push(byte | 0x80);
        }
    }
}

fn push_section(wasm: &mut Vec<u8>, id: u8, payload: &[u8]) {
    wasm.push(id);
    push_uleb(wasm, payload.len() as u32);
    wasm.extend_from_slice(payload);
}

/// Builds a valid W3C DetWasm module with 1 exported function `run(i32) -> i32`,
/// 1 page (64 KiB) of linear memory, and the given extra locals `[(count, valtype)]`.
fn build_wasm_module(locals: &[(u32, u8)], body: &[u8]) -> Vec<u8> {
    let mut wasm = Vec::new();
    wasm.extend_from_slice(&[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]);

    // Type section: 1 func type `(i32) -> (i32)`
    let type_sec = [0x01, 0x60, 0x01, 0x7F, 0x01, 0x7F];
    push_section(&mut wasm, 1, &type_sec);

    // Function section: 1 function of type 0
    let func_sec = [0x01, 0x00];
    push_section(&mut wasm, 3, &func_sec);

    // Memory section: 1 memory (min=1, max=1)
    let mem_sec = [0x01, 0x01, 0x01, 0x01];
    push_section(&mut wasm, 5, &mem_sec);

    // Export section: export "run" -> func 0
    let mut exp_sec = Vec::new();
    exp_sec.push(0x01); // 1 export
    exp_sec.push(0x03); // len("run")
    exp_sec.extend_from_slice(b"run");
    exp_sec.push(0x00); // func
    exp_sec.push(0x00); // index 0
    push_section(&mut wasm, 7, &exp_sec);

    // Code section: 1 function body
    let mut func_body = Vec::new();
    push_uleb(&mut func_body, locals.len() as u32);
    for &(cnt, vt) in locals {
        push_uleb(&mut func_body, cnt);
        func_body.push(vt);
    }
    func_body.extend_from_slice(body);
    func_body.push(0x0B); // end of function

    let mut code_sec = Vec::new();
    push_uleb(&mut code_sec, 1);
    push_uleb(&mut code_sec, func_body.len() as u32);
    code_sec.extend_from_slice(&func_body);
    push_section(&mut wasm, 10, &code_sec);

    wasm
}

/// 1. `Seats`-pattern Wasm:
///    Input `param0 = (op << 8) | seat_idx`:
///    - `seat_idx >= 16` -> returns `0xFF` (bounds guard)
///    - `op == 0` (reserve): if `mem[64 + seat_idx] == 0`, sets to `1`, increments `u32 mem[0]`, returns new count; else `0xFE`
///    - `op == 1` (cancel): if `mem[64 + seat_idx] == 1`, sets to `0`, decrements `u32 mem[0]`, returns new count; else `0xFD`
fn build_seats_wasm() -> Vec<u8> {
    // locals: 0 = input (i32), 1 = seat_idx (i32), 2 = op (i32), 3 = addr (i32), 4 = cnt (i32)
    let mut b = Vec::new();
    // seat_idx = input & 0xFF
    b.extend_from_slice(&[0x20, 0x00]); // local.get 0
    b.push(0x41);
    push_sleb64(&mut b, 0xFF);
    b.push(0x71); // i32.and
    b.extend_from_slice(&[0x21, 0x01]); // local.set 1

    // op = input >> 8
    b.extend_from_slice(&[0x20, 0x00]); // local.get 0
    b.push(0x41);
    push_sleb64(&mut b, 8);
    b.push(0x76); // i32.shr_u
    b.extend_from_slice(&[0x21, 0x02]); // local.set 2

    // if seat_idx >= 16 { return 0xFF; }
    b.extend_from_slice(&[0x20, 0x01]); // local.get 1
    b.push(0x41);
    push_sleb64(&mut b, 16);
    b.push(0x4F); // i32.ge_u
    b.extend_from_slice(&[0x04, 0x40]); // if void
    b.push(0x41);
    push_sleb64(&mut b, 0xFF);
    b.push(0x0F); // return
    b.push(0x0B); // end if

    // addr = 64 + seat_idx
    b.push(0x41);
    push_sleb64(&mut b, 64);
    b.extend_from_slice(&[0x20, 0x01]); // local.get 1
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x21, 0x03]); // local.set 3

    // if op == 0 (reserve)
    b.extend_from_slice(&[0x20, 0x02]); // local.get 2
    b.push(0x45); // i32.eqz
    b.extend_from_slice(&[0x04, 0x40]); // if void
    // if mem[addr] == 0
    b.extend_from_slice(&[0x20, 0x03]); // local.get 3
    b.extend_from_slice(&[0x2D, 0x00, 0x00]); // i32.load8_u align=0 off=0
    b.push(0x45); // i32.eqz
    b.extend_from_slice(&[0x04, 0x40]); // if void
    // mem[addr] = 1
    b.extend_from_slice(&[0x20, 0x03]); // local.get 3
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.extend_from_slice(&[0x3A, 0x00, 0x00]); // i32.store8 align=0 off=0
    // cnt = mem32[0] + 1; mem32[0] = cnt; return cnt
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.extend_from_slice(&[0x28, 0x02, 0x00]); // i32.load align=2 off=0
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x22, 0x04]); // local.tee 4
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.extend_from_slice(&[0x20, 0x04]); // local.get 4
    b.extend_from_slice(&[0x36, 0x02, 0x00]); // i32.store align=2 off=0
    b.push(0x0F); // return (top of stack is cnt from local.tee!)
    b.push(0x05); // else (already reserved)
    b.push(0x41);
    push_sleb64(&mut b, 0xFE);
    b.push(0x0F); // return
    b.push(0x0B); // end inner if
    b.push(0x05); // else (cancel)
    // if mem[addr] != 0
    b.extend_from_slice(&[0x20, 0x03]); // local.get 3
    b.extend_from_slice(&[0x2D, 0x00, 0x00]); // i32.load8_u
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.push(0x47); // i32.ne
    b.extend_from_slice(&[0x04, 0x40]); // if void
    // mem[addr] = 0
    b.extend_from_slice(&[0x20, 0x03]);
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.extend_from_slice(&[0x3A, 0x00, 0x00]); // i32.store8
    // cnt = mem32[0] - 1; mem32[0] = cnt; return cnt
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.extend_from_slice(&[0x28, 0x02, 0x00]); // i32.load
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x6B); // i32.sub
    b.extend_from_slice(&[0x22, 0x04]); // local.tee 4
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.extend_from_slice(&[0x20, 0x04]);
    b.extend_from_slice(&[0x36, 0x02, 0x00]); // i32.store
    b.push(0x0F); // return
    b.push(0x05); // else (not reserved)
    b.push(0x41);
    push_sleb64(&mut b, 0xFD);
    b.push(0x0F); // return
    b.push(0x0B); // end inner if
    b.push(0x0B); // end outer if

    // fallback return 0
    b.push(0x41);
    push_sleb64(&mut b, 0);
    build_wasm_module(&[(4, 0x7F)], &b)
}

/// 2. `Store`-pattern Wasm:
///    4-slot `(key: u32, val: u32)` table at memory offsets `0..32` using `block` + `loop` + `br_if` + `br`!
///    Lookup `key`: if found, increments `val` and returns it; if empty slot `0`, inserts `(key, key * 3 + 7)` and returns it.
fn build_store_wasm() -> Vec<u8> {
    // locals: 0 = key, 1 = i, 2 = addr, 3 = slot_key, 4 = val
    let mut b = Vec::new();
    // i = 0
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.extend_from_slice(&[0x21, 0x01]);

    // block (void)
    b.extend_from_slice(&[0x02, 0x40]);
    // loop (void)
    b.extend_from_slice(&[0x03, 0x40]);

    // addr = i << 3
    b.extend_from_slice(&[0x20, 0x01]); // local.get 1
    b.push(0x41);
    push_sleb64(&mut b, 3);
    b.push(0x74); // i32.shl
    b.extend_from_slice(&[0x22, 0x02]); // local.tee 2

    // slot_key = i32.load(addr)
    b.extend_from_slice(&[0x28, 0x02, 0x00]);
    b.extend_from_slice(&[0x22, 0x03]); // local.tee 3

    // if slot_key == key
    b.extend_from_slice(&[0x20, 0x00]); // local.get 0
    b.push(0x46); // i32.eq
    b.extend_from_slice(&[0x04, 0x40]); // if void
    // val = i32.load(addr + 4) + 1
    b.extend_from_slice(&[0x20, 0x02]);
    b.extend_from_slice(&[0x28, 0x02, 0x04]); // i32.load off=4
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x21, 0x04]); // local.set 4
    // i32.store(addr + 4, val)
    b.extend_from_slice(&[0x20, 0x02]);
    b.extend_from_slice(&[0x20, 0x04]);
    b.extend_from_slice(&[0x36, 0x02, 0x04]); // i32.store off=4
    b.extend_from_slice(&[0x0C, 0x02]); // br 2 (exit block!)
    b.push(0x0B); // end if

    // if slot_key == 0 (empty slot -> insert!)
    b.extend_from_slice(&[0x20, 0x03]);
    b.push(0x45); // i32.eqz
    b.extend_from_slice(&[0x04, 0x40]); // if void
    // i32.store(addr, key)
    b.extend_from_slice(&[0x20, 0x02]);
    b.extend_from_slice(&[0x20, 0x00]);
    b.extend_from_slice(&[0x36, 0x02, 0x00]);
    // val = key * 3 + 7
    b.extend_from_slice(&[0x20, 0x00]);
    b.push(0x41);
    push_sleb64(&mut b, 3);
    b.push(0x6C); // i32.mul
    b.push(0x41);
    push_sleb64(&mut b, 7);
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x21, 0x04]); // local.set 4
    // i32.store(addr + 4, val)
    b.extend_from_slice(&[0x20, 0x02]);
    b.extend_from_slice(&[0x20, 0x04]);
    b.extend_from_slice(&[0x36, 0x02, 0x04]);
    b.extend_from_slice(&[0x0C, 0x02]); // br 2 (exit block!)
    b.push(0x0B); // end if

    // i = i + 1; if i < 4 { br 0 (continue loop) }
    b.extend_from_slice(&[0x20, 0x01]);
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x22, 0x01]); // local.tee 1
    b.push(0x41);
    push_sleb64(&mut b, 4);
    b.push(0x49); // i32.lt_u
    b.extend_from_slice(&[0x0D, 0x00]); // br_if 0

    b.push(0x0B); // end loop
    b.push(0x0B); // end block

    b.extend_from_slice(&[0x20, 0x04]); // local.get 4 (return val)
    build_wasm_module(&[(4, 0x7F)], &b)
}

/// 3. `Universe`-pattern Wasm:
///    Deterministic tick loop exercising i32 & i64 arithmetic, bitwise, shift, div_u/rem_u,
///    comparisons, `select`, `drop`, `nop`, and bounds guard!
fn build_universe_wasm() -> Vec<u8> {
    // locals: 0 = ticks (i32), 1 = step (i32), 2 = acc32 (i32), 3 = acc64 (i64)
    let mut b = Vec::new();
    b.push(0x01); // nop

    // Bounds guard: if ticks > 32 { return 0; }
    b.extend_from_slice(&[0x20, 0x00]);
    b.push(0x41);
    push_sleb64(&mut b, 32);
    b.push(0x4B); // i32.gt_u
    b.extend_from_slice(&[0x04, 0x40]);
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.push(0x0F); // return
    b.push(0x0B);

    // acc32 = 17, acc64 = 1000
    b.push(0x41);
    push_sleb64(&mut b, 17);
    b.extend_from_slice(&[0x21, 0x02]);
    b.push(0x42);
    push_sleb64(&mut b, 1000);
    b.extend_from_slice(&[0x21, 0x03]);

    // if ticks == 0 { return acc32; }
    b.extend_from_slice(&[0x20, 0x00]);
    b.push(0x45); // i32.eqz
    b.extend_from_slice(&[0x04, 0x40]);
    b.extend_from_slice(&[0x20, 0x02]);
    b.push(0x0F);
    b.push(0x0B);

    // loop over step = 0..ticks
    b.extend_from_slice(&[0x03, 0x40]);
    // acc32 = ((acc32 * 5 + step) ^ (acc32 >> 1)) | 1
    b.extend_from_slice(&[0x20, 0x02]);
    b.push(0x41);
    push_sleb64(&mut b, 5);
    b.push(0x6C); // i32.mul
    b.extend_from_slice(&[0x20, 0x01]);
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x20, 0x02]);
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x76); // i32.shr_u
    b.push(0x73); // i32.xor
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x72); // i32.or
    // Also exercise div_u, rem_u, le_u, select, drop
    b.extend_from_slice(&[0x22, 0x02]); // tee acc32
    b.push(0x41);
    push_sleb64(&mut b, 97);
    b.push(0x70); // i32.rem_u
    b.push(0x1A); // drop
    // Exercise i64 ops: acc64 = ((acc64 + 13) * 3 / 2) ^ (acc64 >> 2)
    b.extend_from_slice(&[0x20, 0x03]);
    b.push(0x42);
    push_sleb64(&mut b, 13);
    b.push(0x7C); // i64.add
    b.push(0x42);
    push_sleb64(&mut b, 3);
    b.push(0x7E); // i64.mul
    b.push(0x42);
    push_sleb64(&mut b, 2);
    b.push(0x80); // i64.div_u
    b.extend_from_slice(&[0x20, 0x03]);
    b.push(0x42);
    push_sleb64(&mut b, 2);
    b.push(0x88); // i64.shr_u
    b.push(0x85); // i64.xor
    b.extend_from_slice(&[0x21, 0x03]); // set acc64

    // acc32 = select(acc32, acc32 + 1, acc64 > 500)
    b.extend_from_slice(&[0x20, 0x02]);
    b.extend_from_slice(&[0x20, 0x02]);
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x6A); // i32.add
    b.extend_from_slice(&[0x20, 0x03]);
    b.push(0x42);
    push_sleb64(&mut b, 500);
    b.push(0x56); // i64.gt_u
    b.push(0x1B); // select
    b.extend_from_slice(&[0x21, 0x02]);

    // step += 1; br_if 0 (step < ticks)
    b.extend_from_slice(&[0x20, 0x01]);
    b.push(0x41);
    push_sleb64(&mut b, 1);
    b.push(0x6A);
    b.extend_from_slice(&[0x22, 0x01]);
    b.extend_from_slice(&[0x20, 0x00]);
    b.push(0x49); // i32.lt_u
    b.extend_from_slice(&[0x0D, 0x00]); // br_if 0
    b.push(0x0B); // end loop

    // return acc32 / 3
    b.extend_from_slice(&[0x20, 0x02]);
    b.push(0x41);
    push_sleb64(&mut b, 3);
    b.push(0x6E); // i32.div_u
    build_wasm_module(&[(2, 0x7F), (1, 0x7E)], &b)
}

/// 4. Trap-pattern Wasm (`i32.div_u` by 0):
fn build_trap_div0_wasm() -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(&[0x20, 0x00]); // local.get 0
    b.push(0x41);
    push_sleb64(&mut b, 0);
    b.push(0x6E); // i32.div_u (traps!)
    build_wasm_module(&[], &b)
}

#[test]
fn pr49_kwasm_eval_chkisa_e2e_live_seed() {
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let legacy_cas = std::env::temp_dir().join(format!("wrela_pr49_kwasm_legacy_{ts}"));
    let v2_cas = std::env::temp_dir().join(format!("wrela_pr49_kwasm_v2_{ts}"));

    // 1. Open legacy Core, admit ChkVM v2 + CheckerForgeBundle + compact `0x301E` DetWasm lemmas!
    let t0 = Instant::now();
    let mut core = Core::open(&legacy_cas).expect("open legacy CAS");
    let chkvm = archive_theories::chkvm::admit_chkvm_v2(&mut core).expect("admit_chkvm_v2");
    let pin_digest_rust =
        compute_pin_reflect_defgraph(&core).expect("compute PIN_REFLECT_DEFGRAPH");
    let bundle =
        CheckerForgeBundle::from_chkvm(&mut core, chkvm).expect("admit CheckerForgeBundle");
    let lemmas = admit_kwasm_eval_lemmas(&mut core).expect("admit_kwasm_eval_lemmas");
    println!(
        "Admitted 0x301E DetWasm lemmas in {:.2}s (sig={}B, ctx0={}B, supported_opcodes={})",
        t0.elapsed().as_secs_f64(),
        lemmas.sig_bytes.len(),
        lemmas.ctx0_canon_bytes.len(),
        SUPPORTED_OPCODES.len()
    );

    // 2. Compile `K_wasm_eval` from `CheckIR` -> `ChkISA` bytecode!
    let checker = build_kwasm_eval_checker(&lemmas).expect("build_kwasm_eval_checker");
    let code_instrs = checker.compiled.code.len() / 4;
    println!(
        "Compiled K_wasm_eval: {} ChkISA instructions ({} bytes), checker_hash={}, total_pkg_len={}B",
        code_instrs,
        checker.compiled.code.len(),
        hex128(&checker.compiled.checker_hash.0),
        checker.total_pkg_len
    );

    // 3. Synthesize genuine `0x07` soundness theorem targeting `soundness_template(code)`!
    let t_synth = Instant::now();
    let synth = synthesize_kwasm_eval_soundness(&mut core, &bundle, &checker)
        .expect("synthesize_kwasm_eval_soundness");
    verify_soundness_template_exact(&core, synth.thm_hash, &checker.compiled.code)
        .expect("verify_soundness_template_exact");
    assert_eq!(synth.used_axioms & !(ALLOWED_AXIOMS_V2 as u8), 0);
    println!(
        "Synthesized K_wasm_eval soundness theorem in {:.2}s: used_axioms=0x{:02x}, hyps=0, conditional_bridges=0, total_legacy_entries={}",
        t_synth.elapsed().as_secs_f64(),
        synth.used_axioms,
        core.entries().len()
    );

    // 4. Spawn live C99 `core/seed/build/holw-seed` & sync!
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);
    let seed_dg = seed.defgraph().expect("SeedCore defgraph");
    assert_eq!(
        seed_dg, pin_digest_rust.0,
        "SeedCore defgraph() must match PIN_REFLECT_DEFGRAPH exactly"
    );
    println!(
        "Live SeedCore defgraph == PIN_REFLECT_DEFGRAPH ({})",
        hex128(&seed_dg)
    );

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&synth.thm_hash)
        .expect("sound_thm v2 digest");
    let ctx0_thm_v2 = *sync
        .legacy_to_v2
        .get(&lemmas.kwasm_ctx_soundness_thm)
        .expect("ctx0_thm v2 digest");
    let other_thm_v2 = *sync
        .legacy_to_v2
        .get(&lemmas.kwasm_step_sound_thm)
        .expect("other_thm v2 digest");

    let mut all_records = sync.records;

    // 5. Prepare real W3C DetWasm benchmark programs (`Seats`, `Store`, `Universe`, `OutOfFuel`, `Trap`)
    //    and verify EVERY ONE bit-for-bit against `holw_sdk::detwasm::eval_export`!
    let seats_wasm = build_seats_wasm();
    let store_wasm = build_store_wasm();
    let universe_wasm = build_universe_wasm();
    let trap_wasm = build_trap_div0_wasm();

    // Helper: run `holw_sdk::detwasm::eval_export` AND `build_kwasm_cert_from_wasm`, asserting bit-for-bit agreement!
    let run_and_verify_oracle = |name: &str,
                                 wasm: &[u8],
                                 input: u32,
                                 init_mem: &[u8],
                                 fuel: u64|
     -> (KWasmOutcome, Vec<u8>) {
        let parsed = parse_det_wasm(wasm).unwrap_or_else(|e| panic!("{name}: parse_det_wasm: {e:?}"));
        let oracle_res = eval_export(&parsed, "run", &[Val::I32(input)], Some(init_mem), fuel);
        let (_pid, outcome, cert) =
            build_kwasm_cert_from_wasm(wasm, u64::from(input), init_mem, fuel)
                .unwrap_or_else(|e| panic!("{name}: build_kwasm_cert_from_wasm: {e}"));
        match (&oracle_res.outcome, outcome) {
            (VmOutcome::Ok(Some(Val::I32(ov))), KWasmOutcome::OkI32(v)) => {
                assert_eq!(
                    v, *ov,
                    "{name}: K_wasm_eval outcome mismatch vs holw_sdk::detwasm"
                );
            }
            (VmOutcome::Trap(Trap::OutOfFuel), KWasmOutcome::OutOfFuel) => {}
            (VmOutcome::Trap(_), KWasmOutcome::Trap(_)) => {}
            (other_o, other_k) => {
                panic!("{name}: oracle={other_o:?} vs K_wasm_eval={other_k:?}");
            }
        }
        (outcome, cert)
    };

    // Seats: reserve seat 5 on empty memory -> returns 1
    let seats_init = vec![0u8; 128];
    let (seats_out, seats_cert) = run_and_verify_oracle("Seats(reserve 5)", &seats_wasm, 5, &seats_init, 50_000);
    assert_eq!(seats_out, KWasmOutcome::OkI32(1));

    // Store: insert key 42 on table with existing slot 0 = (10, 99) -> returns 42*3+7 = 133
    let mut store_init = vec![0u8; 64];
    store_init[0..4].copy_from_slice(&10u32.to_le_bytes());
    store_init[4..8].copy_from_slice(&99u32.to_le_bytes());
    let (store_out, store_cert) = run_and_verify_oracle("Store(insert 42)", &store_wasm, 42, &store_init, 50_000);
    assert_eq!(store_out, KWasmOutcome::OkI32(133));

    // Universe: 6 ticks on empty memory
    let univ_init = vec![0u8; 64];
    let (univ_out, univ_cert) = run_and_verify_oracle("Universe(6 ticks)", &universe_wasm, 6, &univ_init, 50_000);
    assert!(matches!(univ_out, KWasmOutcome::OkI32(_)));

    // OutOfFuel: Universe with 6 ticks and fuel=5 -> deterministic OutOfFuel
    let (oof_out, oof_cert) = run_and_verify_oracle("Universe(OutOfFuel)", &universe_wasm, 6, &univ_init, 5);
    assert_eq!(oof_out, KWasmOutcome::OutOfFuel);

    // Trap: DivByZero
    let (trap_out, trap_cert) = run_and_verify_oracle("Trap(DivByZero)", &trap_wasm, 99, &[], 50_000);
    assert!(matches!(trap_out, KWasmOutcome::Trap(_)));

    // Build claim arena & claim terms for all 5 cases
    let mut claim_arena = HolArena::new();
    let seats_cl = mk_claim(&mut claim_arena, compute_prog_id(&seats_wasm), 5, 50_000, seats_out);
    let store_cl = mk_claim(&mut claim_arena, compute_prog_id(&store_wasm), 42, 50_000, store_out);
    let univ_cl = mk_claim(&mut claim_arena, compute_prog_id(&universe_wasm), 6, 50_000, univ_out);
    let oof_cl = mk_claim(&mut claim_arena, compute_prog_id(&universe_wasm), 6, 5, oof_out);
    let trap_cl = mk_claim(&mut claim_arena, compute_prog_id(&trap_wasm), 99, 50_000, trap_out);

    // 6. NEGATIVE CONTROL 1: 1-byte bytecode mutation on `K_wasm_eval` -> rejected (`ERR_SHAPE` / `-10`)!
    {
        let mut mutated_code = checker.compiled.code.clone();
        let mid = mutated_code.len() / 2;
        mutated_code[mid] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &mutated_code,
            sound_thm_v2,
            2_000_000,
            &[ctx0_thm_v2],
            &claim_arena,
            seats_cl,
            &seats_cert,
        )
        .expect("build bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("1-byte bytecode mutation MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(_)), "expected Kernel error, got {err:?}");
        println!("Negative control 1 PASS (1-byte bytecode mutation rejected): {err}");
    }

    // 7. Register `K_wasm_eval` live (`conditional_bridges = 0`) using `Seats` as witness!
    let reg_blob = build_v2_reg_blob(
        &checker.compiled.code,
        sound_thm_v2,
        2_000_000,
        &[ctx0_thm_v2],
        &claim_arena,
        seats_cl,
        &seats_cert,
    )
    .expect("build_v2_reg_blob");
    let t_reg = Instant::now();
    let (reg_hash, reg_rec) = seed
        .register_checker(&reg_blob)
        .expect("SeedCore::register_checker MUST accept K_wasm_eval");
    assert_eq!(reg_hash, checker.compiled.checker_hash.0);
    let vm_reg = seed.last_vm().expect("last_vm after register");
    assert_eq!(vm_reg.status, 1, "witness run must be VM_ACCEPT (1)");
    all_records.push((reg_rec, reg_blob));
    println!(
        "Live SeedCore::register_checker ACCEPTED in {:.2}ms: checker_hash={}, witness fuel_used={}",
        t_reg.elapsed().as_secs_f64() * 1000.0,
        hex128(&reg_hash),
        vm_reg.fuel_used
    );

    // 8. Admit `.chk` evaluation claims via live `SeedCore::admit_chk` for ALL benchmark cases!
    let cases: [(&str, holw_core::hol::TermId, &[u8]); 5] = [
        ("Seats(reserve 5 -> Ok(1))", seats_cl, &seats_cert),
        ("Store(insert 42 -> Ok(133))", store_cl, &store_cert),
        ("Universe(6 ticks -> Ok)", univ_cl, &univ_cert),
        ("Universe(OutOfFuel)", oof_cl, &oof_cert),
        ("Trap(DivByZero)", trap_cl, &trap_cert),
    ];
    let mut admitted_digests = Vec::new();
    for (name, cl_tm, cert) in cases {
        let expected_d = hash_v2_thm_from_legacy(&claim_arena, cl_tm).expect("hash_v2_thm");
        let chk_blob = build_v2_chk_blob(
            checker.compiled.checker_hash,
            2_000_000,
            &[ctx0_thm_v2],
            &claim_arena,
            cl_tm,
            cert,
        )
        .expect("build_v2_chk_blob");
        let t_chk = Instant::now();
        let (d_adm, chk_rec) = seed
            .admit_chk(&chk_blob)
            .unwrap_or_else(|e| panic!("{name}: SeedCore::admit_chk failed: {e}"));
        let dt_ms = t_chk.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(d_adm, expected_d.0);
        assert!(seed.has_thm(&d_adm).expect("has_thm"));
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 1);
        all_records.push((chk_rec, chk_blob));
        admitted_digests.push((name, d_adm));
        println!(
            "Live SeedCore::admit_chk ACCEPTED [{name}]: {:.2}ms, fuel_used={}, thm={}...",
            dt_ms,
            vm_out.fuel_used,
            &hex128(&d_adm)[..16]
        );
    }

    // 9. NEGATIVE CONTROL 2: Wrong expected outcome on `Seats`/`Store`/`Universe` claim -> rejected (`ERR_REJECT` / `-12`)!
    {
        let wrong_seats_cl = mk_claim(
            &mut claim_arena,
            compute_prog_id(&seats_wasm),
            5,
            50_000,
            KWasmOutcome::OkI32(999),
        );
        let bad_chk = build_v2_chk_blob(
            checker.compiled.checker_hash,
            2_000_000,
            &[ctx0_thm_v2],
            &claim_arena,
            wrong_seats_cl,
            &seats_cert,
        )
        .expect("build bad outcome chk");
        let err = seed
            .admit_chk(&bad_chk)
            .expect_err("wrong expected outcome MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 0, "wrong outcome must halt with VM_REJECT (0)");
        println!("Negative control 2 PASS (wrong outcome rejected): {err}, vm_status={}", vm_out.status);
    }

    // 10. NEGATIVE CONTROL 3: Mutated cert / forged intermediate trace step -> rejected (`ERR_REJECT` / `-12`)!
    {
        let mut forged_cert = store_cert.clone();
        // Mutate the last byte of the execution trace commitment in the cert!
        let last = forged_cert.len() - 1;
        forged_cert[last] ^= 0xFF;
        let bad_chk = build_v2_chk_blob(
            checker.compiled.checker_hash,
            2_000_000,
            &[ctx0_thm_v2],
            &claim_arena,
            store_cl,
            &forged_cert,
        )
        .expect("build forged cert chk");
        let err = seed
            .admit_chk(&bad_chk)
            .expect_err("forged trace step MUST be rejected");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 0, "forged cert must halt with VM_REJECT (0)");
        println!("Negative control 3 PASS (forged trace step rejected): {err}, vm_status={}", vm_out.status);
    }

    // 11. NEGATIVE CONTROL 4: Missing AND tampered Rule 5.4 `ctx` lemma -> rejected (`ERR_REJECT` / `-12`)!
    {
        let missing_ctx_chk = build_v2_chk_blob(
            checker.compiled.checker_hash,
            2_000_000,
            &[],
            &claim_arena,
            seats_cl,
            &seats_cert,
        )
        .expect("build missing ctx chk");
        let err1 = seed
            .admit_chk(&missing_ctx_chk)
            .expect_err("missing ctx[0] MUST be rejected");
        assert!(matches!(err1, SeedError::Kernel(_)));
        assert_eq!(seed.last_vm().expect("last_vm").status, 0);

        let tampered_ctx_chk = build_v2_chk_blob(
            checker.compiled.checker_hash,
            2_000_000,
            &[other_thm_v2],
            &claim_arena,
            seats_cl,
            &seats_cert,
        )
        .expect("build tampered ctx chk");
        let err2 = seed
            .admit_chk(&tampered_ctx_chk)
            .expect_err("tampered ctx[0] MUST be rejected");
        assert!(matches!(err2, SeedError::Kernel(_)));
        assert_eq!(seed.last_vm().expect("last_vm").status, 0);
        println!("Negative control 4 PASS (missing & tampered Rule 5.4 ctx rejected): {err1} / {err2}");
    }

    // 12. NEGATIVE CONTROL 5: Non-DetWasm claim -> triggers `HALT 2` (`VM_FALLBACK`, `-12`, `vm_status = 2`)!
    {
        // Construct a valid non-DetWasm claim `x0 = x0` (with same `sig` so it passes `sig` + `ctx0`
        // and hits the `claim_head` check -> `ReturnCode::Fallback` = `HALT 2`!)
        let mut fb_arena = HolArena::new();
        let b_ty = fb_arena.ty_bool();
        let sub_cl = mk_claim(&mut fb_arena, 0, 0, 0, KWasmOutcome::OkI32(0));
        let non_detwasm_cl = fb_arena.mk_eq_typed(b_ty, sub_cl, sub_cl);
        let fb_chk = build_v2_chk_blob(
            checker.compiled.checker_hash,
            2_000_000,
            &[ctx0_thm_v2],
            &fb_arena,
            non_detwasm_cl,
            &[],
        )
        .expect("build fallback chk");
        let err = seed
            .admit_chk(&fb_chk)
            .expect_err("non-DetWasm claim MUST trigger Fallback HALT 2");
        assert!(matches!(err, SeedError::Kernel(_)));
        let vm_out = seed.last_vm().expect("last_vm");
        assert_eq!(vm_out.status, 2, "non-DetWasm claim must halt with VM_FALLBACK (2)");
        println!("Negative control 5 PASS (non-DetWasm claim Fallback HALT 2): {err}, vm_status={}", vm_out.status);
    }

    // 13. Cold genesis replay: write v2 CAS + ledger & run `holw-seed replay --cas` + `has-thm --cas`!
    let (live_tip, live_entries) = seed.tip().expect("live tip");
    assert_eq!(live_entries as usize, all_records.len());
    seed.close().expect("close live SeedCore");

    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../core/seed/build/holw-seed");
    assert!(seed_bin.is_file(), "missing holw-seed at {}", seed_bin.display());

    let t_rep = Instant::now();
    let replay_out = Command::new(&seed_bin)
        .arg("replay")
        .arg("--cas")
        .arg(&v2_cas)
        .output()
        .expect("run holw-seed replay");
    let rep_ms = t_rep.elapsed().as_secs_f64() * 1000.0;
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: stderr={}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_stdout = String::from_utf8_lossy(&replay_out.stdout).trim().to_string();
    let expected_line = format!("tip {} entries {}", hex128(&live_tip), live_entries);
    assert_eq!(replay_stdout, expected_line);
    println!("Cold genesis replay PASS in {rep_ms:.2}ms: {replay_stdout}");

    for (name, d_adm) in &admitted_digests {
        let has_out = Command::new(&seed_bin)
            .arg("has-thm")
            .arg("--cas")
            .arg(&v2_cas)
            .arg(hex128(d_adm))
            .output()
            .expect("run holw-seed has-thm");
        assert!(has_out.status.success(), "holw-seed has-thm failed for {name}");
    }
    println!("Cold genesis `holw-seed has-thm` PASS for all {} admitted .chk claims!", admitted_digests.len());

    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
}
