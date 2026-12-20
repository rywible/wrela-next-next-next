use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind};
use holw_core::holb::encode_holb;
use holw_core::relation::Relationship;
use holw_core::wasm::{
    eval_into_scratch, eval_module_bytes_with_config, parse_det_wasm, Trap, Val, VmMemoryConfig,
    VmOutcome, VmScratch, DEFAULT_MAX_MEM_PAGES, MAX_MEM_PAGES, PAGE_ALLOC_FUEL,
};

const PAGE_SIZE: usize = 65_536;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas(tag: &str) -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "holw_pr37_{tag}_{}_{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    dir
}

fn push_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_i32_sleb(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if done {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_i64_sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if done {
            out.push(b);
            break;
        }
        out.push(b | 0x80);
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn build_mem_module(
    mem_min: u32,
    mem_max: Option<u32>,
    params: &[u8],
    result: Option<u8>,
    locals: &[(u32, u8)],
    body_ops: &[u8],
    data_segs: &[(u32, &[u8])],
) -> Vec<u8> {
    let mut wasm = b"\0asm\x01\0\0\0".to_vec();

    // Type section
    let mut ty = vec![1, 0x60];
    push_u32_leb(&mut ty, params.len() as u32);
    ty.extend_from_slice(params);
    match result {
        Some(r) => {
            ty.push(1);
            ty.push(r);
        }
        None => ty.push(0),
    }
    push_section(&mut wasm, 1, &ty);

    // Function section
    push_section(&mut wasm, 3, &[1, 0]);

    // Memory section
    let mut mem = vec![1];
    match mem_max {
        Some(mx) => {
            mem.push(0x01);
            push_u32_leb(&mut mem, mem_min);
            push_u32_leb(&mut mem, mx);
        }
        None => {
            mem.push(0x00);
            push_u32_leb(&mut mem, mem_min);
        }
    }
    push_section(&mut wasm, 5, &mem);

    // Export section ("check")
    let mut exp = vec![1, 5];
    exp.extend_from_slice(b"check");
    exp.push(0x00);
    exp.push(0);
    push_section(&mut wasm, 7, &exp);

    // Code section
    let mut body = Vec::new();
    push_u32_leb(&mut body, locals.len() as u32);
    for &(cnt, lty) in locals {
        push_u32_leb(&mut body, cnt);
        body.push(lty);
    }
    body.extend_from_slice(body_ops);
    body.push(0x0b);
    let mut code = vec![1];
    push_u32_leb(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_section(&mut wasm, 10, &code);

    // Data section (optional)
    if !data_segs.is_empty() {
        let mut data = Vec::new();
        push_u32_leb(&mut data, data_segs.len() as u32);
        for &(off, bytes) in data_segs {
            data.push(0x00);
            data.push(0x41);
            push_i32_sleb(&mut data, off as i32);
            data.push(0x0b);
            push_u32_leb(&mut data, bytes.len() as u32);
            data.extend_from_slice(bytes);
        }
        push_section(&mut wasm, 11, &data);
    }

    wasm
}

fn push_i32_const(ops: &mut Vec<u8>, v: i32) {
    ops.push(0x41);
    push_i32_sleb(ops, v);
}

#[test]
fn rejects_mem_min_and_memory_grow_exceeding_fuel_before_allocating() {
    // 1. 256 MiB module (mem_min = 4096) rejected BEFORE any allocation when fuel < 4096 * PAGE_ALLOC_FUEL
    let mut ops = Vec::new();
    push_i32_const(&mut ops, 7);
    let wasm_256m = build_mem_module(MAX_MEM_PAGES, Some(MAX_MEM_PAGES), &[0x7f], Some(0x7f), &[], &ops, &[]);
    let mod_256m = parse_det_wasm(&wasm_256m).expect("256 MiB module must parse");

    let cfg_256m = VmMemoryConfig::with_max_pages(MAX_MEM_PAGES);
    let mut scratch = VmScratch::new();
    let required = u64::from(MAX_MEM_PAGES) * PAGE_ALLOC_FUEL;
    for fuel in [0u64, 1, 100_000, required - 1] {
        let res = eval_into_scratch(&mut scratch, &mod_256m, &[], fuel, cfg_256m);
        assert_eq!(res.outcome, VmOutcome::Trap(Trap::OutOfFuel));
        assert_eq!(res.fuel_used, fuel);
        assert_eq!(scratch.capacity_bytes(), 0, "must NOT allocate before upfront fuel check");
        assert_eq!(scratch.allocated_bytes(), 0);
        assert_eq!(scratch.active_pages(), 0);
    }

    // 2. memory.grow(2048) (128 MiB delta) rejected BEFORE allocating when remaining fuel is insufficient
    let mut grow_ops = Vec::new();
    push_i32_const(&mut grow_ops, 2048);
    grow_ops.extend_from_slice(&[0x40, 0x00]); // memory.grow 0
    let wasm_grow = build_mem_module(1, Some(MAX_MEM_PAGES), &[0x7f], Some(0x7f), &[], &grow_ops, &[]);
    let mod_grow = parse_det_wasm(&wasm_grow).expect("parse grow module");

    let mut scratch_grow = VmScratch::new();
    let low_fuel = PAGE_ALLOC_FUEL + 100; // enough for mem_min=1 + const + grow op, NOT for 2048 pages
    let res_grow = eval_into_scratch(&mut scratch_grow, &mod_grow, &[], low_fuel, cfg_256m);
    assert_eq!(res_grow.outcome, VmOutcome::Trap(Trap::OutOfFuel));
    assert_eq!(res_grow.fuel_used, low_fuel);
    assert_eq!(
        scratch_grow.allocated_bytes(),
        PAGE_SIZE,
        "memory.grow must trap BEFORE resizing scratch buffer"
    );
    assert_eq!(scratch_grow.active_pages(), 1);

    // 3. memory.grow exceeding configured max_mem_pages (64) returns -1 with 0 extra allocation
    let mut grow_cap_ops = Vec::new();
    push_i32_const(&mut grow_cap_ops, 100);
    grow_cap_ops.extend_from_slice(&[0x40, 0x00]); // memory.grow 0
    let wasm_cap = build_mem_module(1, Some(MAX_MEM_PAGES), &[0x7f], Some(0x7f), &[], &grow_cap_ops, &[]);
    let mod_cap = parse_det_wasm(&wasm_cap).expect("parse grow cap module");
    let mut scratch_cap = VmScratch::new();
    let res_cap = eval_into_scratch(
        &mut scratch_cap,
        &mod_cap,
        &[],
        10_000_000,
        VmMemoryConfig::default_4mib(),
    );
    assert_eq!(res_cap.outcome, VmOutcome::Ok(Some(Val::I32(u32::MAX))));
    assert_eq!(res_cap.fuel_used, PAGE_ALLOC_FUEL + 3); // mem_min(1) + const + grow + end
    assert_eq!(scratch_cap.allocated_bytes(), PAGE_SIZE);
    assert_eq!(scratch_cap.active_pages(), 1);
}

#[test]
fn rejects_hostile_1000_step_256mib_proof_immediately_with_zero_oom() {
    let mut ops = Vec::new();
    push_i32_const(&mut ops, 1);
    let wasm_256m = build_mem_module(MAX_MEM_PAGES, Some(MAX_MEM_PAGES), &[0x7f], Some(0x7f), &[], &ops, &[]);

    let mut core = Core::with_max_mem_pages(MAX_MEM_PAGES);
    let mod_hash = core.put_wasm(&wasm_256m).expect("put 256 MiB wasm");

    // 1,000 hostile WasmEval steps against a 256 MiB module with insufficient fuel (100,000 < 4,194,304)
    let mut proof_ops = Vec::with_capacity(1000);
    for i in 0..1000u32 {
        proof_ops.push(ProofOp::WasmEval {
            wasm_hash: mod_hash,
            input_bytes: i.to_le_bytes().to_vec(),
            fuel: 100_000,
        });
    }
    let holb = encode_holb(&HolArena::new(), &proof_ops).expect("encode 1000-step holb");
    let entry = core
        .admit(&holb, Relationship::Theorem)
        .expect("admit 1000-step Trap(OutOfFuel) reflection");

    // ZERO bytes were ever allocated in Kernel's VmScratch across all 1,000 steps!
    assert_eq!(core.kernel().vm_scratch_capacity_bytes(), 0);

    // Final theorem conclusion must reflect Trap(OutOfFuel), NOT Ok!
    let thm = core.kernel().get_thm(&entry.thm_hash).expect("thm present");
    let (_, _, rhs) = core.kernel().arena().dest_eq(thm.concl).expect("eq concl");
    assert_eq!(
        core.kernel().arena().terms.get(rhs),
        Ok(&TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfFuel)))
    );

    // And Relationship::ResourceBound MUST reject this OutOfFuel proof!
    let single_holb = encode_holb(
        &HolArena::new(),
        &[ProofOp::WasmEval {
            wasm_hash: mod_hash,
            input_bytes: 0u32.to_le_bytes().to_vec(),
            fuel: 100_000,
        }],
    )
    .expect("encode single holb");
    assert!(
        core.admit(
            &single_holb,
            Relationship::ResourceBound {
                module_hash: mod_hash,
                max_fuel: 100_000,
            }
        )
        .is_err(),
        "ResourceBound must reject OutOfFuel trap on 256 MiB module"
    );
    assert_eq!(core.kernel().vm_scratch_capacity_bytes(), 0);
}

#[test]
fn dirty_page_bitmap_isolation_across_consecutive_wasm_eval_calls() {
    // 600-page (~37.5 MiB) module:
    //   input[0..4] == 1 => WRITE mode:
    //     - i32.store at offset 0 (page 0)
    //     - unaligned i64.store at offset 300*65536 - 4 (straddling page 299 and page 300!)
    //     - v128.store at page 500 offset 128
    //     - memory.fill 32 bytes at page 500 offset 256
    //     - memory.copy 32 bytes from page 500 offset 256 -> page 500 offset 512
    //     returns 0x1111
    //   input[0..4] == 0 => READ-VERIFY mode:
    //     - reads offset 16 (page 0), page 299 tail, page 300 head, page 500 (128, 256, 512),
    //       plus untouched page 1 and page 599, ORing them together (must be 0!)
    let boundary_off = (300 * PAGE_SIZE - 4) as i32;
    let page500_base = (500 * PAGE_SIZE) as i32;
    let page1_off = PAGE_SIZE as i32;
    let page599_off = (599 * PAGE_SIZE) as i32;

    let mut ops = Vec::new();
    // if param 0 (input_len) != 0 -> write mode else read-verify mode
    ops.extend_from_slice(&[0x20, 0]); // local.get 0 (len)
    ops.extend_from_slice(&[0x04, 0x7f]); // if (result i32)
    // --- WRITE MODE ---
    // page 0 offset 0: i32.store 0x1234_5678
    push_i32_const(&mut ops, 0);
    push_i32_const(&mut ops, 0x1234_5678);
    ops.extend_from_slice(&[0x36, 2, 0]);
    // page 299/300 boundary: i64.store (align=0) 0x11223344_55667788
    push_i32_const(&mut ops, boundary_off);
    ops.push(0x42);
    push_i64_sleb(&mut ops, 0x1122_3344_5566_7788);
    ops.extend_from_slice(&[0x37, 0, 0]); // i64.store align=0 offset=0
    // page 500 offset 128: v128.store(i32x4.splat(0x77))
    push_i32_const(&mut ops, page500_base + 128);
    push_i32_const(&mut ops, 0x77);
    ops.extend_from_slice(&[0xfd, 17]); // i32x4.splat
    ops.extend_from_slice(&[0xfd, 11, 4, 0]); // v128.store align=4 offset=0
    // page 500 offset 256: memory.fill(dst, val=0xab, len=32)
    push_i32_const(&mut ops, page500_base + 256);
    push_i32_const(&mut ops, 0xab);
    push_i32_const(&mut ops, 32);
    ops.extend_from_slice(&[0xfc, 0x0b, 0x00]); // memory.fill
    // page 500 offset 512: memory.copy(dst, src, len=32)
    push_i32_const(&mut ops, page500_base + 512);
    push_i32_const(&mut ops, page500_base + 256);
    push_i32_const(&mut ops, 32);
    ops.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]); // memory.copy
    push_i32_const(&mut ops, 0x1111);
    ops.push(0x05); // else
    // --- READ-VERIFY MODE ---
    // OR together loads from offset 0 + all previously written addresses + untouched pages
    for &off in &[
        0i32,
        boundary_off,
        boundary_off + 4,
        page500_base + 128,
        page500_base + 256,
        page500_base + 512,
        page1_off,
        page599_off,
    ] {
        push_i32_const(&mut ops, off);
        ops.extend_from_slice(&[0x28, 2, 0]); // i32.load
    }
    ops.resize(ops.len() + 7, 0x72); // i32.or
    ops.push(0x0b); // end if

    let wasm = build_mem_module(600, Some(600), &[0x7f], Some(0x7f), &[], &ops, &[]);
    let module = parse_det_wasm(&wasm).expect("parse 600-page isolation module");
    let cfg = VmMemoryConfig::with_max_pages(1024);
    let fuel = 600 * PAGE_ALLOC_FUEL + 10_000;

    // 1. Direct VmScratch check: verify exact dirty-page bitmap tracking & zeroing
    let mut scratch = VmScratch::new();
    let r_write = eval_into_scratch(&mut scratch, &module, &[1], fuel, cfg);
    assert_eq!(r_write.outcome, VmOutcome::Ok(Some(Val::I32(0x1111))));
    assert!(scratch.is_page_dirty(0));
    assert!(scratch.is_page_dirty(299));
    assert!(scratch.is_page_dirty(300));
    assert!(scratch.is_page_dirty(500));
    assert!(!scratch.is_page_dirty(1));
    assert!(!scratch.is_page_dirty(100));
    assert!(!scratch.is_page_dirty(499));
    assert!(!scratch.is_page_dirty(501));
    assert!(!scratch.is_page_dirty(599));
    assert_eq!(scratch.dirty_page_count(), 4, "only the 4 written pages should be marked dirty");

    // Next call in read-verify mode with empty input: dirty bitmap zeroes ONLY those 4 pages, leaving 0 leakage at offset 0 and high pages!
    let r_read = eval_into_scratch(&mut scratch, &module, &[], fuel, cfg);
    assert_eq!(r_read.outcome, VmOutcome::Ok(Some(Val::I32(0))), "dirty pages leaked across calls!");
    assert_eq!(scratch.dirty_page_count(), 0, "read-only call with empty input should leave 0 dirty pages");
    assert!(!scratch.is_page_dirty(0));
    assert!(!scratch.is_page_dirty(299));
    assert!(!scratch.is_page_dirty(300));
    assert!(!scratch.is_page_dirty(500));

    // Also verify data segment dirty tracking does not leak to a second module without that data segment!
    let mut data_ops = Vec::new();
    push_i32_const(&mut data_ops, (10 * PAGE_SIZE) as i32);
    data_ops.extend_from_slice(&[0x28, 2, 0]);
    let wasm_with_data = build_mem_module(
        16,
        Some(16),
        &[0x7f],
        Some(0x7f),
        &[],
        &data_ops,
        &[(10 * PAGE_SIZE as u32, &[0xde, 0xad, 0xbe, 0xef])],
    );
    let wasm_no_data = build_mem_module(16, Some(16), &[0x7f], Some(0x7f), &[], &data_ops, &[]);
    let m_data = parse_det_wasm(&wasm_with_data).expect("parse data mod");
    let m_nodata = parse_det_wasm(&wasm_no_data).expect("parse nodata mod");
    let r_d = eval_into_scratch(&mut scratch, &m_data, &[], fuel, cfg);
    assert_eq!(r_d.outcome, VmOutcome::Ok(Some(Val::I32(0xefbe_adde))));
    assert!(scratch.is_page_dirty(10));
    let r_nd = eval_into_scratch(&mut scratch, &m_nodata, &[], fuel, cfg);
    assert_eq!(r_nd.outcome, VmOutcome::Ok(Some(Val::I32(0))), "data segment bytes leaked!");
    assert_eq!(scratch.dirty_page_count(), 0);

    // 2. End-to-end Core::WasmEval consecutive calls inside one proof AND across replay!
    let cas_dir = temp_cas("dirty_isolation");
    let mut core = Core::open_with_max_mem_pages(&cas_dir, 1024).expect("open cas");
    let h = core.put_wasm(&wasm).expect("put isolation wasm");
    let holb = encode_holb(
        &HolArena::new(),
        &[
            ProofOp::WasmEval { wasm_hash: h, input_bytes: vec![1], fuel },
            ProofOp::WasmEval { wasm_hash: h, input_bytes: vec![], fuel },
        ],
    )
    .expect("encode holb");
    let e = core.admit(&holb, Relationship::Theorem).expect("admit isolation proof");
    let thm = core.kernel().get_thm(&e.thm_hash).expect("thm");
    let (_, _, rhs) = core.kernel().arena().dest_eq(thm.concl).expect("eq");
    assert_eq!(
        core.kernel().arena().terms.get(rhs),
        Ok(&TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(0)))))
    );

    let replayed = Core::replay_with_max_mem_pages(&cas_dir, 1024).expect("replay isolation cas");
    assert_eq!(replayed.entries().len(), 1);
    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn enforces_configured_max_mem_pages_deterministically_without_allocating() {
    let mut ops = Vec::new();
    push_i32_const(&mut ops, (127 * PAGE_SIZE) as i32);
    push_i32_const(&mut ops, 42);
    ops.extend_from_slice(&[0x36, 2, 0]);
    push_i32_const(&mut ops, (127 * PAGE_SIZE) as i32);
    ops.extend_from_slice(&[0x28, 2, 0]);
    let wasm_128 = build_mem_module(128, Some(128), &[0x7f], Some(0x7f), &[], &ops, &[]);
    let mod_128 = parse_det_wasm(&wasm_128).expect("128-page module must parse");

    // 1. Default 4 MiB (64-page) config rejects 128-page module deterministically with 0 allocation
    let mut scratch = VmScratch::new();
    let fuel = 128 * PAGE_ALLOC_FUEL + 10_000;
    let r_def = eval_into_scratch(&mut scratch, &mod_128, &[], fuel, VmMemoryConfig::default_4mib());
    assert_eq!(r_def.outcome, VmOutcome::Trap(Trap::OutOfBounds));
    assert_eq!(r_def.fuel_used, 0);
    assert_eq!(scratch.capacity_bytes(), 0);

    // 2. Core::in_memory() (default 64 pages) reflects Trap(OutOfBounds) with 0 scratch allocation
    let mut core_def = Core::in_memory();
    assert_eq!(core_def.max_mem_pages(), DEFAULT_MAX_MEM_PAGES);
    let h = core_def.put_wasm(&wasm_128).expect("put 128-page wasm");
    let holb = encode_holb(
        &HolArena::new(),
        &[ProofOp::WasmEval { wasm_hash: h, input_bytes: vec![], fuel }],
    )
    .expect("encode holb");
    let e_def = core_def.admit(&holb, Relationship::Theorem).expect("admit oob reflection");
    assert_eq!(core_def.kernel().vm_scratch_capacity_bytes(), 0);
    let (_, _, rhs_def) = core_def
        .kernel()
        .arena()
        .dest_eq(core_def.kernel().get_thm(&e_def.thm_hash).unwrap().concl)
        .unwrap();
    assert_eq!(
        core_def.kernel().arena().terms.get(rhs_def),
        Ok(&TermKind::OutcomeLit(VmOutcome::Trap(Trap::OutOfBounds)))
    );

    // 3. Explicit 128-page config succeeds cleanly with exact page fuel accounting!
    let r_ok = eval_into_scratch(&mut scratch, &mod_128, &[], fuel, VmMemoryConfig::with_max_pages(128));
    assert_eq!(r_ok.outcome, VmOutcome::Ok(Some(Val::I32(42))));
    assert_eq!(r_ok.fuel_used, 128 * PAGE_ALLOC_FUEL + 6);
    assert_eq!(scratch.allocated_bytes(), 128 * PAGE_SIZE);

    // 4. Clamping check: with_max_pages(u32::MAX) clamps to MAX_MEM_PAGES (4096)
    assert_eq!(VmMemoryConfig::with_max_pages(u32::MAX).max_mem_pages, MAX_MEM_PAGES);
    // And raw struct literal exceeding MAX_MEM_PAGES is still clamped safely
    let raw_cfg = VmMemoryConfig { max_mem_pages: 999_999, page_alloc_fuel: PAGE_ALLOC_FUEL };
    let r_raw = eval_module_bytes_with_config(&mod_128, &[], fuel, raw_cfg);
    assert_eq!(r_raw.outcome, VmOutcome::Ok(Some(Val::I32(42))));
}

#[test]
fn live_64mib_working_set_cas_replay_and_cli_max_mem_pages() {
    // Real 64 MiB (1,024 pages) linear-memory working-set workload:
    // Writes & verifies across pages 0, 128, 256, 512, 768, and 1023 using i32, v128, fill, and copy.
    let mut ops = Vec::new();
    // local 1 = seed from i32.load(0)
    push_i32_const(&mut ops, 0);
    ops.extend_from_slice(&[0x28, 2, 0, 0x21, 1]);

    let touch_pages: [u32; 6] = [0, 128, 256, 512, 768, 1023];
    for (idx, &p) in touch_pages.iter().enumerate() {
        let off = (p as usize * PAGE_SIZE + 64) as i32;
        push_i32_const(&mut ops, off);
        ops.push(0x20);
        ops.push(1);
        push_i32_const(&mut ops, ((idx as i32) + 1) * 17);
        ops.push(0x6a); // i32.add
        ops.extend_from_slice(&[0x36, 2, 0]); // i32.store
    }
    // Bulk copy 64 bytes from page 0 offset 64 -> page 1023 offset 128
    push_i32_const(&mut ops, (1023 * PAGE_SIZE + 128) as i32);
    push_i32_const(&mut ops, 64);
    push_i32_const(&mut ops, 64);
    ops.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]); // memory.copy

    // Sum all 6 touched pages + copied word + untouched page 500 (must be 0)
    for &p in &touch_pages {
        push_i32_const(&mut ops, (p as usize * PAGE_SIZE + 64) as i32);
        ops.extend_from_slice(&[0x28, 2, 0]);
    }
    ops.resize(ops.len() + (touch_pages.len() - 1), 0x6a);
    push_i32_const(&mut ops, (1023 * PAGE_SIZE + 128) as i32);
    ops.extend_from_slice(&[0x28, 2, 0, 0x6a]);
    push_i32_const(&mut ops, (500 * PAGE_SIZE + 64) as i32);
    ops.extend_from_slice(&[0x28, 2, 0, 0x6a]);

    let wasm_64m = build_mem_module(1024, Some(1024), &[0x7f], Some(0x7f), &[(1, 0x7f)], &ops, &[]);
    let fuel = 1024 * PAGE_ALLOC_FUEL + 100_000;

    let cas_dir = temp_cas("live_64mib");
    let mut core = Core::open_with_max_mem_pages(&cas_dir, 1024).expect("open 64 MiB cas");
    let mod_hash = core.put_wasm(&wasm_64m).expect("put 64 MiB wasm");

    // Admit 5 entries x 4 WasmEval calls = 20 executions over 64 MiB working set
    for batch in 0..5u32 {
        let mut p_ops = Vec::new();
        for k in 0..4u32 {
            let seed = batch * 4 + k;
            p_ops.push(ProofOp::WasmEval {
                wasm_hash: mod_hash,
                input_bytes: seed.to_le_bytes().to_vec(),
                fuel,
            });
        }
        let holb = encode_holb(&HolArena::new(), &p_ops).expect("encode 64m holb");
        let e = core.admit(&holb, Relationship::Theorem).expect("admit 64m proof");
        let last_seed = batch * 4 + 3;
        let expected = (1..=6u32)
            .map(|m| last_seed.wrapping_add(m * 17))
            .fold(0u32, u32::wrapping_add)
            .wrapping_add(last_seed.wrapping_add(17));
        let (_, _, rhs) = core
            .kernel()
            .arena()
            .dest_eq(core.kernel().get_thm(&e.thm_hash).unwrap().concl)
            .unwrap();
        assert_eq!(
            core.kernel().arena().terms.get(rhs),
            Ok(&TermKind::OutcomeLit(VmOutcome::Ok(Some(Val::I32(expected)))))
        );
    }

    // Scratch memory stays bounded to ONE 64 MiB reusable buffer!
    assert_eq!(core.kernel().vm_scratch_capacity_bytes(), 1024 * PAGE_SIZE);

    // Replay with --max-mem-pages 1024 succeeds (API + CLI)
    let replayed = Core::replay_with_max_mem_pages(&cas_dir, 1024).expect("replay 64 MiB cas");
    assert_eq!(replayed.entries().len(), 5);
    assert_eq!(replayed.kernel().vm_scratch_capacity_bytes(), 1024 * PAGE_SIZE);

    // Default 4 MiB replay MUST reject (64 MiB module traps OutOfBounds -> theorem hash mismatch)
    assert!(
        Core::replay(&cas_dir).is_err(),
        "default 4 MiB Core::replay must reject 64 MiB ledger"
    );

    // Real CLI binary verification
    let bin = env!("CARGO_BIN_EXE_holw-core");
    let ok_cli = Command::new(bin)
        .args(["replay", "--cas"])
        .arg(&cas_dir)
        .args(["--max-mem-pages", "1024"])
        .output()
        .expect("run holw-core replay --max-mem-pages 1024");
    assert!(
        ok_cli.status.success(),
        "holw-core replay 64 MiB failed: {}",
        String::from_utf8_lossy(&ok_cli.stderr)
    );
    assert!(String::from_utf8_lossy(&ok_cli.stdout).contains("OK: replayed 5 entries"));

    let fail_default = Command::new(bin)
        .args(["replay", "--cas"])
        .arg(&cas_dir)
        .output()
        .expect("run holw-core replay default 4 MiB");
    assert!(!fail_default.status.success(), "CLI default 4 MiB replay must reject 64 MiB cas");

    let fail_over_cap = Command::new(bin)
        .args(["replay", "--cas"])
        .arg(&cas_dir)
        .args(["--max-mem-pages", "4097"])
        .output()
        .expect("run holw-core replay > MAX_MEM_PAGES");
    assert!(!fail_over_cap.status.success(), "CLI must reject --max-mem-pages > 4096");

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn live_10000_call_wasm_eval_cas_replay_bounded_scratch_and_cli() {
    // 16-page (1 MiB) module writing page 0 and page 15 across 10,000 WasmEval calls (100 entries x 100 ops)
    let mut ops = Vec::new();
    push_i32_const(&mut ops, 0);
    ops.extend_from_slice(&[0x28, 2, 0, 0x21, 1]); // local 1 = input u32
    push_i32_const(&mut ops, 16);
    ops.push(0x20);
    ops.push(1);
    push_i32_const(&mut ops, 0x5a5a);
    ops.push(0x73); // xor
    ops.extend_from_slice(&[0x36, 2, 0]);
    let hi_off = (15 * PAGE_SIZE + 16) as i32;
    push_i32_const(&mut ops, hi_off);
    ops.push(0x20);
    ops.push(1);
    push_i32_const(&mut ops, 13);
    ops.push(0x6a); // add
    ops.extend_from_slice(&[0x36, 2, 0]);
    push_i32_const(&mut ops, 16);
    ops.extend_from_slice(&[0x28, 2, 0]);
    push_i32_const(&mut ops, hi_off);
    ops.extend_from_slice(&[0x28, 2, 0, 0x6a]);
    push_i32_const(&mut ops, (8 * PAGE_SIZE) as i32);
    ops.extend_from_slice(&[0x28, 2, 0, 0x6a]);

    let wasm = build_mem_module(16, Some(16), &[0x7f], Some(0x7f), &[(1, 0x7f)], &ops, &[]);
    let fuel = 100_000u64;

    let cas_dir = temp_cas("live_10k_replay");
    let mut core = Core::open(&cas_dir).expect("open 10k cas");
    let h = core.put_wasm(&wasm).expect("put 16-page wasm");

    for batch in 0..100u32 {
        let mut p_ops = Vec::with_capacity(100);
        for k in 0..100u32 {
            let i = batch * 100 + k;
            p_ops.push(ProofOp::WasmEval {
                wasm_hash: h,
                input_bytes: i.to_le_bytes().to_vec(),
                fuel,
            });
        }
        let holb = encode_holb(&HolArena::new(), &p_ops).expect("encode batch");
        core.admit(&holb, Relationship::Theorem).expect("admit batch");
    }
    assert_eq!(core.kernel().vm_scratch_capacity_bytes(), 16 * PAGE_SIZE);

    let replayed = Core::replay(&cas_dir).expect("replay 10k cas");
    assert_eq!(replayed.entries().len(), 100);
    assert_eq!(
        replayed.kernel().vm_scratch_capacity_bytes(),
        16 * PAGE_SIZE,
        "10,000-call replay must reuse exactly one 1 MiB scratch buffer"
    );

    let bin = env!("CARGO_BIN_EXE_holw-core");
    let cli = Command::new(bin)
        .args(["replay", "--cas"])
        .arg(&cas_dir)
        .output()
        .expect("run holw-core replay on 10k cas");
    assert!(
        cli.status.success(),
        "holw-core replay failed: {}",
        String::from_utf8_lossy(&cli.stderr)
    );
    assert!(String::from_utf8_lossy(&cli.stdout).contains("OK: replayed 100 entries"));

    let _ = fs::remove_dir_all(&cas_dir);
}
