use holw_sdk::detwasm::{
    eval_export, eval_module_bytes, lift_detvm_block, lift_detvm_init, lift_straight_line_i32,
    parse_det_wasm, DetWasmInstance, ParseError, Trap, Val, VmMemoryConfig, VmOutcome,
    PAGE_ALLOC_FUEL,
};
use holw_sdk::WasmBuilder;

const WASM_HEADER: [u8; 8] = *b"\0asm\x01\0\0\0";

fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

fn write_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

fn write_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    write_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn write_name(out: &mut Vec<u8>, name: &str) {
    write_u32_leb(out, name.len() as u32);
    out.extend_from_slice(name.as_bytes());
}

fn write_func_body(out: &mut Vec<u8>, local_i32s: u32, body: &[u8]) {
    let mut fb = Vec::with_capacity(body.len() + 8);
    if local_i32s == 0 {
        write_u32_leb(&mut fb, 0);
    } else {
        write_u32_leb(&mut fb, 1);
        write_u32_leb(&mut fb, local_i32s);
        fb.push(0x7f);
    }
    fb.extend_from_slice(body);
    fb.push(0x0b);
    write_u32_leb(out, fb.len() as u32);
    out.extend_from_slice(&fb);
}

fn map_core_val(v: holw_core::wasm::Val) -> Val {
    match v {
        holw_core::wasm::Val::I32(x) => Val::I32(x),
        holw_core::wasm::Val::I64(x) => Val::I64(x),
        holw_core::wasm::Val::V128(x) => Val::V128(x),
    }
}

fn map_core_trap(t: holw_core::wasm::Trap) -> Trap {
    match t {
        holw_core::wasm::Trap::Unreachable => Trap::Unreachable,
        holw_core::wasm::Trap::OutOfFuel => Trap::OutOfFuel,
        holw_core::wasm::Trap::StackUnderflow => Trap::StackUnderflow,
        holw_core::wasm::Trap::TypeMismatch => Trap::TypeMismatch,
        holw_core::wasm::Trap::BadLocal => Trap::BadLocal,
        holw_core::wasm::Trap::BadGlobal => Trap::BadGlobal,
        holw_core::wasm::Trap::BadFunc => Trap::BadFunc,
        holw_core::wasm::Trap::BadIndirectCall => Trap::BadIndirectCall,
        holw_core::wasm::Trap::OutOfBounds => Trap::OutOfBounds,
        holw_core::wasm::Trap::DivByZero => Trap::DivByZero,
        holw_core::wasm::Trap::IntOverflow => Trap::IntOverflow,
        holw_core::wasm::Trap::CallDepthExceeded => Trap::CallDepthExceeded,
    }
}

fn map_core_outcome(o: holw_core::wasm::VmOutcome) -> VmOutcome {
    match o {
        holw_core::wasm::VmOutcome::Ok(v) => VmOutcome::Ok(v.map(map_core_val)),
        holw_core::wasm::VmOutcome::Trap(t) => VmOutcome::Trap(map_core_trap(t)),
    }
}

fn to_core_val(v: Val) -> holw_core::wasm::Val {
    match v {
        Val::I32(x) => holw_core::wasm::Val::I32(x),
        Val::I64(x) => holw_core::wasm::Val::I64(x),
        Val::V128(x) => holw_core::wasm::Val::V128(x),
    }
}

fn assert_eval_bytes_parity(wasm: &[u8], input: &[u8], fuel: u64) {
    let sdk_mod = parse_det_wasm(wasm).expect("sdk parse_det_wasm");
    let core_mod = holw_core::wasm::parse_det_wasm(wasm).expect("core parse_det_wasm");
    let sdk_res = eval_module_bytes(&sdk_mod, input, fuel);
    let core_res = holw_core::wasm::eval_module_bytes(&core_mod, input, fuel);
    assert_eq!(sdk_res.outcome, map_core_outcome(core_res.outcome));
    assert_eq!(sdk_res.fuel_used, core_res.fuel_used);
    assert_eq!(sdk_res.memory, core_res.memory);
}

fn assert_eval_export_parity(
    wasm: &[u8],
    export_name: &str,
    args: &[Val],
    init_mem: Option<&[u8]>,
    fuel: u64,
) {
    let sdk_mod = parse_det_wasm(wasm).expect("sdk parse_det_wasm");
    let core_mod = holw_core::wasm::parse_det_wasm(wasm).expect("core parse_det_wasm");
    let core_args: Vec<holw_core::wasm::Val> = args.iter().copied().map(to_core_val).collect();
    let sdk_res = eval_export(&sdk_mod, export_name, args, init_mem, fuel);
    let core_res = holw_core::wasm::eval_export(&core_mod, export_name, &core_args, init_mem, fuel);
    assert_eq!(sdk_res.outcome, map_core_outcome(core_res.outcome));
    assert_eq!(sdk_res.fuel_used, core_res.fuel_used);
    assert_eq!(sdk_res.memory, core_res.memory);
}

/// Build a Stage 5 §4.2-compatible zero-import DetWasm module:
/// - `memory` (1 page min, 4 pages max; data segment initializes `[0..4]` to `10u32.to_le_bytes()`)
/// - mutable global 0 (`i32`, init `4096`): persistent bump allocator pointer
/// - `wrela_abi_version() -> 5`
/// - `wrela_alloc(len) -> ptr` (8-byte-aligned bump allocator in global 0)
/// - `wrela_step(in_ptr, in_len, out_ptr, out_cap) -> i32`:
///     - returns `-2` if `out_cap < 8`
///     - increments persistent u32 counter at linear memory `[0..4]`
///     - sums `in_len` bytes starting at `in_ptr`
///     - writes `[counter_le32, sum_le32]` to `out_ptr` and returns `8`
/// - `grow_pages(delta) -> prev_pages`
/// - `div_i32(a, b) -> a / b`
fn build_stage5_trampoline_module() -> Vec<u8> {
    let mut wasm = Vec::new();
    wasm.extend_from_slice(&WASM_HEADER);

    // Section 1: Type
    // 0: () -> i32
    // 1: (i32) -> i32
    // 2: (i32, i32, i32, i32) -> i32
    // 3: (i32, i32) -> i32
    let type_sec = [
        4, // count
        0x60, 0, 1, 0x7f, // type 0
        0x60, 1, 0x7f, 1, 0x7f, // type 1
        0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f, // type 2
        0x60, 2, 0x7f, 0x7f, 1, 0x7f, // type 3
    ];
    write_section(&mut wasm, 1, &type_sec);

    // Section 3: Function (5 functions)
    write_section(&mut wasm, 3, &[5, 0, 1, 2, 1, 3]);

    // Section 5: Memory (min=1, max=4)
    write_section(&mut wasm, 5, &[1, 0x01, 1, 4]);

    // Section 6: Global (1 mutable i32 = 4096)
    let mut global_sec = vec![1, 0x7f, 0x01, 0x41];
    write_i32_leb(&mut global_sec, 4096);
    global_sec.push(0x0b);
    write_section(&mut wasm, 6, &global_sec);

    // Section 7: Export
    let mut exp = vec![6];
    write_name(&mut exp, "memory");
    exp.extend_from_slice(&[0x02, 0]);
    write_name(&mut exp, "wrela_abi_version");
    exp.extend_from_slice(&[0x00, 0]);
    write_name(&mut exp, "wrela_alloc");
    exp.extend_from_slice(&[0x00, 1]);
    write_name(&mut exp, "wrela_step");
    exp.extend_from_slice(&[0x00, 2]);
    write_name(&mut exp, "grow_pages");
    exp.extend_from_slice(&[0x00, 3]);
    write_name(&mut exp, "div_i32");
    exp.extend_from_slice(&[0x00, 4]);
    write_section(&mut wasm, 7, &exp);

    // Section 10: Code
    let mut code = Vec::new();
    write_u32_leb(&mut code, 5);

    // Func 0: wrela_abi_version() -> 5
    write_func_body(&mut code, 0, &[0x41, 5]);

    // Func 1: wrela_alloc(len: local 0) -> ptr (local 1)
    let mut alloc_body = Vec::new();
    alloc_body.extend_from_slice(&[0x23, 0, 0x22, 1]); // ptr = global.get 0; local.tee 1
    alloc_body.extend_from_slice(&[0x20, 0, 0x41, 7, 0x6a, 0x41]); // len + 7
    write_i32_leb(&mut alloc_body, -8);
    alloc_body.push(0x71); // & -8
    alloc_body.push(0x6a); // ptr + aligned_len
    alloc_body.extend_from_slice(&[0x24, 0]); // global.set 0
    alloc_body.extend_from_slice(&[0x20, 1]); // return ptr
    write_func_body(&mut code, 1, &alloc_body);

    // Func 2: wrela_step(in_ptr=0, in_len=1, out_ptr=2, out_cap=3) -> i32
    // extra locals: counter=4, sum=5, idx=6
    let mut step_body = Vec::new();
    // if out_cap < 8 { return -2; }
    step_body.extend_from_slice(&[0x20, 3, 0x41, 8, 0x49, 0x04, 0x40, 0x41]);
    write_i32_leb(&mut step_body, -2);
    step_body.extend_from_slice(&[0x0f, 0x0b]);
    // counter = i32.load[0] + 1; i32.store[0] = counter
    step_body.extend_from_slice(&[
        0x41, 0, 0x28, 2, 0, // i32.load offset=0
        0x41, 1, 0x6a, // + 1
        0x22, 4, // local.tee 4
        0x1a, // drop
        0x41, 0, 0x20, 4, 0x36, 2, 0, // mem[0] = counter
    ]);
    // loop: sum += mem8_u[in_ptr + idx]
    step_body.extend_from_slice(&[
        0x02, 0x40, // block
        0x03, 0x40, // loop
        0x20, 6, 0x20, 1, 0x4f, 0x0d, 1, // if idx >= in_len: br 1
        0x20, 5, // sum
        0x20, 0, 0x20, 6, 0x6a, // in_ptr + idx
        0x2d, 0, 0, // i32.load8_u
        0x6a, 0x21, 5, // sum = sum + byte
        0x20, 6, 0x41, 1, 0x6a, 0x21, 6, // idx += 1
        0x0c, 0, // br 0
        0x0b, // end loop
        0x0b, // end block
    ]);
    // mem[out_ptr + 0] = counter; mem[out_ptr + 4] = sum; return 8
    step_body.extend_from_slice(&[
        0x20, 2, 0x20, 4, 0x36, 2, 0, // store counter at out_ptr + 0
        0x20, 2, 0x20, 5, 0x36, 2, 4, // store sum at out_ptr + 4
        0x41, 8, // return 8
    ]);
    write_func_body(&mut code, 3, &step_body);

    // Func 3: grow_pages(delta) -> memory.grow(delta)
    write_func_body(&mut code, 0, &[0x20, 0, 0x40, 0x00]);

    // Func 4: div_i32(a, b) -> i32.div_s(a, b)
    write_func_body(&mut code, 0, &[0x20, 0, 0x20, 1, 0x6d]);

    write_section(&mut wasm, 10, &code);

    // Section 11: Data segment initializing mem[0..4] = 10u32.to_le_bytes()
    let mut data = vec![1, 0, 0x41, 0, 0x0b, 4];
    data.extend_from_slice(&10u32.to_le_bytes());
    write_section(&mut wasm, 11, &data);

    wasm
}

/// Build a v128 SIMD module exporting `simd_check(x: i32) -> i32`:
/// splats `x`, replaces lane 2 with `x + 10`, adds `v128.const [1, 2, 3, 4]`,
/// extracts lane 2 -> `(x + 10) + 3 = x + 13`.
fn build_simd_module() -> Vec<u8> {
    let mut wasm = Vec::new();
    wasm.extend_from_slice(&WASM_HEADER);
    write_section(&mut wasm, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    write_section(&mut wasm, 3, &[1, 0]);
    let mut exp = vec![1];
    write_name(&mut exp, "check");
    exp.extend_from_slice(&[0x00, 0]);
    write_section(&mut wasm, 7, &exp);

    let mut body = Vec::new();
    body.extend_from_slice(&[0x20, 0]); // local.get 0
    body.push(0xfd);
    write_u32_leb(&mut body, 17); // i32x4.splat
    body.extend_from_slice(&[0x20, 0, 0x41, 10, 0x6a]); // x + 10
    body.push(0xfd);
    write_u32_leb(&mut body, 28); // i32x4.replace_lane
    body.push(2);
    body.push(0xfd);
    write_u32_leb(&mut body, 12); // v128.const
    for lane in [1u32, 2, 3, 4] {
        body.extend_from_slice(&lane.to_le_bytes());
    }
    body.push(0xfd);
    write_u32_leb(&mut body, 174); // i32x4.add
    body.push(0xfd);
    write_u32_leb(&mut body, 27); // i32x4.extract_lane
    body.push(2);

    let mut code = vec![1];
    write_func_body(&mut code, 0, &body);
    write_section(&mut wasm, 10, &code);
    wasm
}

/// Build a module with memory and a function `oob()` that reads at `0xFFFF_FFF0 + 32`.
fn build_oob_module() -> Vec<u8> {
    let mut wasm = Vec::new();
    wasm.extend_from_slice(&WASM_HEADER);
    write_section(&mut wasm, 1, &[1, 0x60, 0, 1, 0x7f]);
    write_section(&mut wasm, 3, &[1, 0]);
    write_section(&mut wasm, 5, &[1, 0x01, 1, 1]);
    let mut exp = vec![1];
    write_name(&mut exp, "oob");
    exp.extend_from_slice(&[0x00, 0]);
    write_section(&mut wasm, 7, &exp);

    let mut body = vec![0x41];
    write_i32_leb(&mut body, -16);
    body.extend_from_slice(&[0x28, 2, 32]); // i32.load align=2 offset=32
    let mut code = vec![1];
    write_func_body(&mut code, 0, &body);
    write_section(&mut wasm, 10, &code);
    wasm
}

#[test]
fn parity_with_holw_core_wasm_across_features_and_traps() {
    // 1. Arithmetic & bitwise module
    let mut arith = WasmBuilder::new();
    arith
        .local_get(0)
        .i32_const(7)
        .i32_mul()
        .i32_const(13)
        .i32_add()
        .i32_const(0x5a)
        .i32_xor();
    let arith_wasm = arith.finish();
    for x in [0u32, 1, 42, u32::MAX, 0x1234_5678] {
        assert_eval_bytes_parity(&arith_wasm, &x.to_le_bytes(), 10_000);
        assert_eval_export_parity(&arith_wasm, "check", &[Val::I32(x)], None, 10_000);
    }

    // 2. Loop module: sum 1..=n (and OOF trap when fuel is tiny)
    let mut looper = WasmBuilder::new();
    looper
        .local_i32s(1)
        .block_void()
        .loop_void()
        .local_get(0)
        .i32_eqz()
        .br_if(1)
        .local_get(1)
        .local_get(0)
        .i32_add()
        .local_set(1)
        .local_get(0)
        .i32_const(1)
        .i32_sub()
        .local_set(0)
        .br(0)
        .end()
        .end()
        .local_get(1);
    let loop_wasm = looper.finish();
    assert_eval_bytes_parity(&loop_wasm, &25u32.to_le_bytes(), 50_000);
    // Out-of-fuel parity
    assert_eval_bytes_parity(&loop_wasm, &100u32.to_le_bytes(), 10);

    // 3. Linear memory load/store + globals + data segments (trampoline module)
    let tramp_wasm = build_stage5_trampoline_module();
    assert_eval_export_parity(
        &tramp_wasm,
        "wrela_step",
        &[Val::I32(16), Val::I32(4), Val::I32(64), Val::I32(32)],
        Some(&[
            10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // 0..16
            1, 2, 3, 4, // 16..20
        ]),
        50_000,
    );
    // Div-by-zero & signed overflow parity
    assert_eval_export_parity(&tramp_wasm, "div_i32", &[Val::I32(10), Val::I32(0)], None, 10_000);
    assert_eval_export_parity(
        &tramp_wasm,
        "div_i32",
        &[Val::I32(i32::MIN as u32), Val::I32(u32::MAX)],
        None,
        10_000,
    );

    // 4. SIMD v128 parity
    let simd_wasm = build_simd_module();
    assert_eval_bytes_parity(&simd_wasm, &29u32.to_le_bytes(), 10_000);
    let simd_mod = parse_det_wasm(&simd_wasm).expect("parse simd");
    assert_eq!(
        eval_module_bytes(&simd_mod, &29u32.to_le_bytes(), 10_000).outcome,
        VmOutcome::Ok(Some(Val::I32(42)))
    );

    // 5. Out-of-bounds trap parity
    let oob_wasm = build_oob_module();
    assert_eval_export_parity(&oob_wasm, "oob", &[], None, 10_000);
    let oob_mod = parse_det_wasm(&oob_wasm).expect("parse oob");
    assert_eq!(
        eval_export(&oob_mod, "oob", &[], None, 10_000).outcome,
        VmOutcome::Trap(Trap::OutOfBounds)
    );

    // 6. Lifter parity: straight-line i32 lift & DetVm init/block lift
    let sdk_arith = parse_det_wasm(&arith_wasm).expect("sdk parse arith");
    let core_arith = holw_core::wasm::parse_det_wasm(&arith_wasm).expect("core parse arith");
    let sdk_lift =
        lift_straight_line_i32(&sdk_arith, VmMemoryConfig::default_4mib()).expect("sdk lift");
    let core_lift =
        holw_core::wasm::lift_straight_line_i32(&core_arith, holw_core::wasm::VmMemoryConfig::default_4mib())
            .expect("core lift");
    assert_eq!(sdk_lift.required_fuel, core_lift.required_fuel);
    for x in [0u32, 7, 99, 0xDEAD_BEEF] {
        assert_eq!(sdk_lift.eval(x), core_lift.eval(x));
    }

    // Minimal linear-memory check(i32) -> i32 module with no data segments for DetVm lift
    let mut mem_mod_bytes = Vec::new();
    mem_mod_bytes.extend_from_slice(&WASM_HEADER);
    write_section(&mut mem_mod_bytes, 1, &[1, 0x60, 1, 0x7f, 1, 0x7f]);
    write_section(&mut mem_mod_bytes, 3, &[1, 0]);
    write_section(&mut mem_mod_bytes, 5, &[1, 0x01, 1, 1]);
    let mut exp = vec![1];
    write_name(&mut exp, "check");
    exp.extend_from_slice(&[0x00, 0]);
    write_section(&mut mem_mod_bytes, 7, &exp);
    let mut code = vec![1];
    write_func_body(&mut code, 0, &[0x20, 0, 0x41, 1, 0x6a]);
    write_section(&mut mem_mod_bytes, 10, &code);

    let sdk_mm = parse_det_wasm(&mem_mod_bytes).expect("sdk parse mem_mod");
    let core_mm = holw_core::wasm::parse_det_wasm(&mem_mod_bytes).expect("core parse mem_mod");
    let sdk_init = lift_detvm_init(&sdk_mm, VmMemoryConfig::default_4mib()).expect("sdk init");
    let core_init = holw_core::wasm::lift_detvm_init(
        &core_mm,
        holw_core::wasm::VmMemoryConfig::default_4mib(),
    )
    .expect("core init");
    assert_eq!(sdk_init.entry_func, core_init.entry_func);
    assert_eq!(sdk_init.mem_len, core_init.mem_len);
    assert_eq!(sdk_init.alloc_fuel, core_init.alloc_fuel);
    assert_eq!(sdk_init.total_locals, core_init.total_locals);
    let sdk_blk =
        lift_detvm_block(&sdk_mm, 0, 0, 4, VmMemoryConfig::default_4mib()).expect("sdk blk");
    let core_blk = holw_core::wasm::lift_detvm_block(
        &core_mm,
        0,
        0,
        4,
        holw_core::wasm::VmMemoryConfig::default_4mib(),
    )
    .expect("core blk");
    assert_eq!(sdk_blk.cost, core_blk.cost);
    assert_eq!(sdk_blk.num_locals, core_blk.num_locals);
}

#[test]
fn persistent_instance_stage5_trampoline_lifecycle() {
    let wasm = build_stage5_trampoline_module();
    let cfg = VmMemoryConfig::default_4mib();
    let mut inst = DetWasmInstance::from_bytes(&wasm, cfg).expect("instantiate trampoline");

    assert_eq!(inst.memory_pages(), 1);
    assert_eq!(inst.memory_len(), 65_536);
    assert_eq!(inst.module().func_count(), 5);
    assert_eq!(inst.total_fuel_consumed(), 0);

    // Data segment initialized mem[0..4] to 10
    assert_eq!(
        inst.memory_slice(0, 4).expect("initial counter"),
        &10u32.to_le_bytes()
    );

    // 1. wrela_abi_version() -> 5
    let abi = inst
        .call_i32_0("wrela_abi_version", 1_000)
        .expect("wrela_abi_version");
    assert_eq!(abi, 5);
    let fuel_after_abi = inst.total_fuel_consumed();
    assert!(fuel_after_abi > 0);

    // 2. Sequential wrela_alloc calls advance the persistent bump pointer global
    let out_buf = inst.call_i32_1("wrela_alloc", 64, 1_000).expect("alloc out");
    assert_eq!(out_buf, 4096);
    let in_buf_1 = inst.call_i32_1("wrela_alloc", 5, 1_000).expect("alloc in1");
    assert_eq!(in_buf_1, 4096 + 64);
    let in_buf_2 = inst.call_i32_1("wrela_alloc", 12, 1_000).expect("alloc in2");
    // 5 bytes rounded up to 8-byte alignment -> +8
    assert_eq!(in_buf_2, 4096 + 64 + 8);
    let in_buf_3 = inst.call_i32_1("wrela_alloc", 1, 1_000).expect("alloc in3");
    // 12 bytes rounded up to 8-byte alignment -> +16
    assert_eq!(in_buf_3, 4096 + 64 + 8 + 16);

    // 3. Sequential wrela_step calls observe mutated linear memory from earlier calls
    let payload1 = [10u8, 20, 30, 40, 50]; // sum = 150
    inst.memory_write(in_buf_1 as u32, &payload1)
        .expect("write payload1");
    assert_eq!(
        inst.memory_slice(in_buf_1 as u32, payload1.len() as u32)
            .expect("read payload1"),
        &payload1
    );

    let out_len_1 = inst
        .call_i32_4("wrela_step", in_buf_1, payload1.len() as i32, out_buf, 64, 10_000)
        .expect("step 1");
    assert_eq!(out_len_1, 8);
    let frame1 = inst.memory_slice(out_buf as u32, 8).expect("frame1");
    assert_eq!(&frame1[0..4], &11u32.to_le_bytes()); // 10 -> 11
    assert_eq!(&frame1[4..8], &150u32.to_le_bytes());

    let payload2 = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]; // sum = 78
    inst.memory_write(in_buf_2 as u32, &payload2)
        .expect("write payload2");
    let out_len_2 = inst
        .call_i32_4("wrela_step", in_buf_2, payload2.len() as i32, out_buf, 64, 10_000)
        .expect("step 2");
    assert_eq!(out_len_2, 8);
    let frame2 = inst.memory_slice(out_buf as u32, 8).expect("frame2");
    assert_eq!(&frame2[0..4], &12u32.to_le_bytes()); // 11 -> 12 (persisted!)
    assert_eq!(&frame2[4..8], &78u32.to_le_bytes());

    // Negative status code (-2) when out_cap is too small
    let small_cap = inst
        .call_i32_4("wrela_step", in_buf_2, 4, out_buf, 4, 10_000)
        .expect("step small cap");
    assert_eq!(small_cap, -2);
    // Counter was NOT incremented on early return -2
    assert_eq!(
        inst.memory_slice(0, 4).expect("counter unchanged"),
        &12u32.to_le_bytes()
    );

    // 4. Persistent memory.grow charges PAGE_ALLOC_FUEL and persists across calls
    let fuel_before_grow = inst.total_fuel_consumed();
    let prev_pages = inst
        .call_i32_1("grow_pages", 2, PAGE_ALLOC_FUEL * 2 + 100)
        .expect("grow 2 pages");
    assert_eq!(prev_pages, 1);
    assert_eq!(inst.memory_pages(), 3);
    assert_eq!(inst.memory_len(), 3 * 65_536);
    assert!(inst.total_fuel_consumed() >= fuel_before_grow + PAGE_ALLOC_FUEL * 2);

    // Can write & read into the newly grown 3rd page
    let high_ptr = (2 * 65_536 + 128) as u32;
    inst.memory_write(high_ptr, b"wrela-stage5")
        .expect("write high page");
    assert_eq!(
        inst.memory_slice(high_ptr, 12).expect("read high page"),
        b"wrela-stage5"
    );

    // memory.grow exceeding remaining fuel traps OutOfFuel without corrupting page count
    let grow_oof = inst.call_i32_1("grow_pages", 1, PAGE_ALLOC_FUEL / 2);
    assert_eq!(grow_oof, Err(Trap::OutOfFuel));
    assert_eq!(inst.memory_pages(), 3);
    assert_eq!(inst.memory_len(), 3 * 65_536);

    // Instance remains completely usable and deterministic after a trap
    assert_eq!(
        inst.call_i32_0("wrela_abi_version", 1_000)
            .expect("post-trap abi"),
        5
    );
}

#[test]
fn persistent_instance_memory_bounds_and_traps() {
    let wasm = build_stage5_trampoline_module();
    let mut inst =
        DetWasmInstance::from_bytes(&wasm, VmMemoryConfig::default_4mib()).expect("instantiate");

    // Memory round-trip at valid boundaries
    let last_four = (inst.memory_len() - 4) as u32;
    inst.memory_write(last_four, &[0xDE, 0xAD, 0xBE, 0xEF])
        .expect("write end");
    assert_eq!(
        inst.memory_slice(last_four, 4).expect("read end"),
        &[0xDE, 0xAD, 0xBE, 0xEF]
    );

    // OOB & u32::MAX overflow checks -> Trap::MemoryOutOfBounds (== Trap::OutOfBounds)
    assert_eq!(Trap::MemoryOutOfBounds, Trap::OutOfBounds);
    assert_eq!(
        inst.memory_slice(last_four + 1, 4),
        Err(Trap::MemoryOutOfBounds)
    );
    assert_eq!(
        inst.memory_slice(u32::MAX, 1),
        Err(Trap::MemoryOutOfBounds)
    );
    assert_eq!(
        inst.memory_slice(u32::MAX, u32::MAX),
        Err(Trap::MemoryOutOfBounds)
    );
    assert_eq!(
        inst.memory_slice(u32::MAX, 0),
        Err(Trap::MemoryOutOfBounds)
    );
    assert_eq!(
        inst.memory_write(last_four + 1, &[1, 2, 3, 4]),
        Err(Trap::MemoryOutOfBounds)
    );
    assert_eq!(
        inst.memory_write(u32::MAX, &[1]),
        Err(Trap::MemoryOutOfBounds)
    );

    // OutOfFuel trap
    assert_eq!(
        inst.call_i32_4("wrela_step", 4096, 100, 4096, 64, 5),
        Err(Trap::OutOfFuel)
    );

    // Missing export trap
    assert_eq!(
        inst.call_i32_0("does_not_exist", 1_000),
        Err(Trap::BadFunc)
    );
    assert_eq!(
        inst.call_export("missing_fn", &[], 1_000).outcome,
        VmOutcome::Trap(Trap::BadFunc)
    );

    // Wrong arity traps -> Trap::TypeMismatch
    assert_eq!(
        inst.call_i32_1("wrela_abi_version", 99, 1_000),
        Err(Trap::TypeMismatch)
    );
    assert_eq!(
        inst.call_i32_0("wrela_alloc", 1_000),
        Err(Trap::TypeMismatch)
    );
    assert_eq!(
        inst.call_export("wrela_step", &[Val::I32(0)], 1_000).outcome,
        VmOutcome::Trap(Trap::TypeMismatch)
    );

    // Wrong argument type traps -> Trap::TypeMismatch
    assert_eq!(
        inst.call_export("wrela_alloc", &[Val::I64(16)], 1_000).outcome,
        VmOutcome::Trap(Trap::TypeMismatch)
    );

    // DivByZero trap inside instance leaves invariants intact
    assert_eq!(
        inst.call_export("div_i32", &[Val::I32(10), Val::I32(0)], 1_000)
            .outcome,
        VmOutcome::Trap(Trap::DivByZero)
    );
    assert_eq!(
        inst.call_export("div_i32", &[Val::I32(20), Val::I32(4)], 1_000)
            .outcome,
        VmOutcome::Ok(Some(Val::I32(5)))
    );
}

#[test]
fn persistent_instance_rejects_imports_and_excess_memory() {
    // Module with section 2 (Import) MUST be rejected by parse_det_wasm and from_bytes
    let mut with_import = Vec::new();
    with_import.extend_from_slice(&WASM_HEADER);
    write_section(&mut with_import, 1, &[1, 0x60, 0, 0]);
    let mut imp = vec![1];
    write_name(&mut imp, "env");
    write_name(&mut imp, "host_fn");
    imp.extend_from_slice(&[0x00, 0]);
    write_section(&mut with_import, 2, &imp);

    assert_eq!(parse_det_wasm(&with_import).unwrap_err(), ParseError::ForbiddenImport);
    let err = DetWasmInstance::from_bytes(&with_import, VmMemoryConfig::default_4mib())
        .expect_err("must reject imports");
    assert!(err.contains("ForbiddenImport"), "unexpected error: {err}");

    // Module requiring more pages than config.max_mem_pages MUST fail instantiate
    let tramp_wasm = build_stage5_trampoline_module();
    let module = parse_det_wasm(&tramp_wasm).expect("parse tramp");
    let zero_pages_cfg = VmMemoryConfig::with_max_pages(0);
    assert_eq!(
        DetWasmInstance::instantiate(module, zero_pages_cfg).unwrap_err(),
        Trap::OutOfBounds
    );
}
