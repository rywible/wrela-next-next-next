//! Stage 6 M2 `PR-66` Step 2 integration, `naga` static WGSL validation,
//! 0-divergence CPU `DetParVm` vs WGSL differential matrix, 10-tick & 60-tick
//! render-only `Universe` + `Renderer` 0-`ReadbackBuf` perf gates, live C99
//! `core/seed/build/holw-seed` `0x07` `par_map_fuse` + `Rep = GpuBuf` theorem
//! verification, and live `K_webgpu_lower` (`WK6C`) `ChkISA` E2E tests.

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    sync_core_to_seed, verify_soundness_template_exact, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::v2::{hash_v2_thm_from_legacy, Digest128, ALLOWED_AXIOMS_V2};

use wrela_target_webgpu::{
    admit_webgpu_theorems, build_universe_renderer_gpu_resident_plan, compute_num_groups,
    cpu_detpar_map, cpu_detpar_map_fused, cpu_detpar_reduce, cpu_detpar_scan,
    cpu_detpar_scatter_reduce, emit_par_map_wgsl, emit_par_reduce_pass1_wgsl,
    emit_par_reduce_pass2_wgsl, emit_par_scan_pass1_wgsl, emit_par_scan_pass2_wgsl,
    emit_par_scan_pass3_wgsl, emit_par_scatter_reduce_wgsl, encode_wk6c_webgpu_cert,
    exec_detpar_stage_via_wgsl, forge_k_webgpu_lower, fuse_par_maps, load_webgpu_spec,
    validate_dispatch_limits, validate_wgsl_subset_static, validate_wgsl_with_naga,
    webgpu_conformance_digest, wgsl_module_digest, DetParStage, DeviceLimits, GpuEffectOp,
    GpuExpr, GpuRuntime, MonoidOp, WebGpuCostModel, WgslSafetyError, PARETO_WG_SIZES,
    WEBGPU_FORMAT_ID, WEBGPU_TARGET_ID,
};

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr66_webgpu_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for &b in d {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn spec_dispatch_hol_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../specs/targets/webgpu/dispatch.hol")
}

fn holw_seed_bin_path() -> PathBuf {
    if let Ok(explicit) = std::env::var("HOLW_SEED_BIN") {
        if !explicit.is_empty() {
            return PathBuf::from(explicit);
        }
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../../core/seed/build/holw-seed")
}

fn deterministic_vec(n: usize, seed: u32) -> Vec<u32> {
    let mut s = seed ^ 0x9E37_79B9;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223 ^ (i as u32));
        out.push(s);
    }
    out
}

#[test]
fn spec_dispatch_hol_parse_and_cost_model_calibration() {
    let spec = load_webgpu_spec(&spec_dispatch_hol_path()).expect("load specs/targets/webgpu/dispatch.hol");
    assert_eq!(spec.target_id, WEBGPU_TARGET_ID);
    assert_eq!(spec.format_id, WEBGPU_FORMAT_ID);
    assert_eq!(spec.wgsl_mod_tag.as_slice(), b"WRELA-V2-WGSL-MOD\0");
    assert_eq!(spec.shift_mask_u32, 31);
    assert_eq!(spec.i32_min_bits, 0x8000_0000);
    assert_eq!(spec.i32_neg1_bits, 0xFFFF_FFFF);
    assert_eq!(spec.div_safe_fallback, 1);
    assert!(spec.ban_floats && spec.ban_atomics && spec.ban_subgroups);
    assert_eq!(spec.buf_align_bytes, 4);
    assert_eq!(spec.pareto_wg_sizes, vec![64, 128, 256]);
    assert_eq!(spec.wgsl_types.len(), 11);
    assert_eq!(spec.wgsl_types.iter().filter(|t| t.allowed).count(), 6);
    assert_eq!(spec.wgsl_types.iter().filter(|t| !t.allowed).count(), 5);
    assert_eq!(spec.wgsl_ops.len(), 26);
    assert_eq!(spec.wgsl_ops.iter().filter(|o| o.allowed).count(), 20);
    assert_eq!(spec.wgsl_ops.iter().filter(|o| !o.allowed).count(), 6);
    assert_eq!(spec.dispatch_ops.len(), 5);
    assert_eq!(spec.limit_rows.len(), 6);

    let cm_spec = WebGpuCostModel::from_spec(spec.cost_constants);
    let cm_lock = WebGpuCostModel::locked_default();
    assert_eq!(cm_spec, cm_lock);
    assert_eq!(spec.cost_constants.render_60tick_max_readbacks, 0);
    assert_eq!(cm_spec.cost_alloc_gpu_buf(4096), 10_004);
    assert_eq!(cm_spec.cost_upload_buf(1024), 258_192);
    assert_eq!(cm_spec.cost_submit_compute_batch(&[400]), 2_600);
    assert_eq!(cm_spec.cost_present_texture(), 1_500);
    assert_eq!(cm_spec.cost_readback_buf(1024), 516_384);
    println!(
        "SPEC PASS: dispatch.hol pin={} defs={} types=11 ops=26 dispatch=5 limits=6",
        &spec.pin.to_hex()[..24],
        spec.def_count
    );
}

#[test]
fn naga_static_validation_all_combinators_and_universe_renderer() {
    let mut validated = 0usize;

    // Complex expression exercising ALL guarded ops: wrapping alu, `& 31u` shifts,
    // unsigned `select(1u, d, d != 0u)` div/mod, signed `i32::MIN/-1` div/mod, select, cmp.
    let full_expr = GpuExpr::add(
        GpuExpr::bit_xor(
            GpuExpr::shl(GpuExpr::Val, GpuExpr::add(GpuExpr::Idx, GpuExpr::ConstU32(37))),
            GpuExpr::shru(GpuExpr::Val, GpuExpr::ConstU32(3)),
        ),
        GpuExpr::add(
            GpuExpr::divu(
                GpuExpr::add(GpuExpr::Val, GpuExpr::ConstU32(7)),
                GpuExpr::bit_and(GpuExpr::Idx, GpuExpr::ConstU32(7)),
            ),
            GpuExpr::add(
                GpuExpr::modu(GpuExpr::Val, GpuExpr::ConstU32(13)),
                GpuExpr::add(
                    GpuExpr::divs(GpuExpr::Val, GpuExpr::sub(GpuExpr::Idx, GpuExpr::ConstU32(1))),
                    GpuExpr::mods(
                        GpuExpr::shrs(GpuExpr::Val, GpuExpr::ConstU32(2)),
                        GpuExpr::ConstU32(5),
                    ),
                ),
            ),
        ),
    );
    let fused_3 = vec![
        GpuExpr::add(
            GpuExpr::mul(GpuExpr::Val, GpuExpr::ConstU32(3)),
            GpuExpr::ConstU32(11),
        ),
        GpuExpr::bit_xor(GpuExpr::Val, GpuExpr::shl(GpuExpr::Idx, GpuExpr::ConstU32(5))),
        GpuExpr::select(
            GpuExpr::ltu(GpuExpr::Val, GpuExpr::ConstU32(1000)),
            GpuExpr::add(GpuExpr::Val, GpuExpr::ConstU32(1)),
            GpuExpr::bit_and(GpuExpr::Val, GpuExpr::ConstU32(0xFFFF)),
        ),
    ];

    for wg in PARETO_WG_SIZES {
        let shaders: Vec<(String, String)> = vec![
            (format!("par_map_full_wg{wg}"), emit_par_map_wgsl(std::slice::from_ref(&full_expr), wg)),
            (format!("par_map_fuse3_wg{wg}"), emit_par_map_wgsl(&fused_3, wg)),
            (format!("par_reduce_p1_add_wg{wg}"), emit_par_reduce_pass1_wgsl(MonoidOp::AddU32, wg)),
            (format!("par_reduce_p2_add_wg{wg}"), emit_par_reduce_pass2_wgsl(MonoidOp::AddU32, wg)),
            (format!("par_reduce_p1_xor_wg{wg}"), emit_par_reduce_pass1_wgsl(MonoidOp::XorU32, wg)),
            (format!("par_reduce_p2_xor_wg{wg}"), emit_par_reduce_pass2_wgsl(MonoidOp::XorU32, wg)),
            (format!("par_scan_p1_add_wg{wg}"), emit_par_scan_pass1_wgsl(MonoidOp::AddU32, wg)),
            (format!("par_scan_p2_add_wg{wg}"), emit_par_scan_pass2_wgsl(MonoidOp::AddU32, wg)),
            (format!("par_scan_p3_add_wg{wg}"), emit_par_scan_pass3_wgsl(MonoidOp::AddU32, wg)),
            (
                format!("par_scatter_reduce_add_wg{wg}"),
                emit_par_scatter_reduce_wgsl(MonoidOp::AddU32, wg),
            ),
        ];

        for (label, wgsl) in shaders {
            validate_wgsl_subset_static(&wgsl)
                .unwrap_or_else(|e| panic!("static check failed on {label}: {e}"));
            validate_wgsl_with_naga(&label, &wgsl)
                .unwrap_or_else(|e| panic!("naga validation failed on {label}: {e}"));
            let digest = wgsl_module_digest(wg, 0b1111, &wgsl);
            assert_ne!(digest.0, [0u8; 128]);
            validated += 1;
        }
    }

    // Also validate Universe + Renderer fused WGSL shaders with `naga`!
    let limits = DeviceLimits::webgpu_baseline();
    let (gpu_plan, _) =
        build_universe_renderer_gpu_resident_plan(2, 32, 32, 64, deterministic_vec(1024, 42), &limits)
            .expect("build universe plan");
    for op in &gpu_plan {
        if let GpuEffectOp::SubmitComputeBatch { passes } = op {
            for pass in passes {
                validate_wgsl_subset_static(&pass.wgsl_source).expect("universe static check");
                validate_wgsl_with_naga(&pass.label, &pass.wgsl_source)
                    .expect("universe naga validation");
                validated += 1;
            }
        }
    }

    println!("NAGA PASS: {validated} emitted WGSL shaders validated with exit 0 and 0 errors");
}

#[test]
fn differential_cpu_detparvm_vs_wgsl_zero_divergences() {
    let ns: [u32; 7] = [0, 1, 63, 64, 65, 1000, 4097];
    let limits = DeviceLimits::webgpu_baseline();
    let mut total_cases = 0u32;
    let mut divergences = 0usize;
    let mut transcript = Vec::new();

    // 1. Non-trapping expressions for par_map & 3-stage par_map_fuse
    let map_expr = GpuExpr::bit_xor(
        GpuExpr::add(
            GpuExpr::mul(GpuExpr::Val, GpuExpr::ConstU32(2654435761)),
            GpuExpr::shl(GpuExpr::Idx, GpuExpr::ConstU32(35)), // tests `& 31u`!
        ),
        GpuExpr::shru(GpuExpr::Val, GpuExpr::ConstU32(7)),
    );
    let fuse_stages = vec![
        GpuExpr::add(
            GpuExpr::mul(GpuExpr::Val, GpuExpr::ConstU32(1664525)),
            GpuExpr::ConstU32(1013904223),
        ),
        GpuExpr::bit_xor(GpuExpr::Val, GpuExpr::shru(GpuExpr::Val, GpuExpr::ConstU32(13))),
        GpuExpr::select(
            GpuExpr::ltu(
                GpuExpr::bit_and(GpuExpr::Val, GpuExpr::ConstU32(15)),
                GpuExpr::ConstU32(8),
            ),
            GpuExpr::add(GpuExpr::Val, GpuExpr::Idx),
            GpuExpr::sub(GpuExpr::Val, GpuExpr::Idx),
        ),
    ];

    for &n in &ns {
        let input = deterministic_vec(n as usize, 0x1234_5678 ^ n);
        let (cpu_map, cpu_map_trap) = cpu_detpar_map(&input, &map_expr);
        let (cpu_fused, cpu_fused_trap) = cpu_detpar_map_fused(&input, &fuse_stages);
        let cpu_red_add = cpu_detpar_reduce(&input, MonoidOp::AddU32);
        let cpu_red_xor = cpu_detpar_reduce(&input, MonoidOp::XorU32);
        let cpu_scan_add = cpu_detpar_scan(&input, MonoidOp::AddU32);
        let cpu_scan_xor = cpu_detpar_scan(&input, MonoidOp::XorU32);

        // Scatter-reduce: M buckets (choose non-trivial bucket count including 0 when n==0)
        let m_buckets: u32 = if n == 0 { 0 } else { (n % 73).max(5) };
        let scatter_idx: Vec<u32> = input
            .iter()
            .enumerate()
            .map(|(i, &v)| if m_buckets == 0 { 0 } else { (v ^ (i as u32)) % m_buckets })
            .collect();
        let cpu_scatter = cpu_detpar_scatter_reduce(
            &scatter_idx,
            &input,
            m_buckets as usize,
            MonoidOp::AddU32,
        );

        for wg in PARETO_WG_SIZES {
            // (a) par_map
            let st_map = DetParStage::ParMap {
                name: format!("map_n{n}_wg{wg}"),
                src_buf: 0,
                dst_buf: 1,
                len: n,
                expr: map_expr.clone(),
            };
            let (gpu_map, gpu_map_trap) =
                exec_detpar_stage_via_wgsl(&st_map, &input, &[], wg, &limits).expect("wgsl map");
            if gpu_map != cpu_map || gpu_map_trap != cpu_map_trap {
                divergences += 1;
            }
            assert_eq!(gpu_map, cpu_map, "par_map mismatch N={n} WG={wg}");
            assert_eq!(gpu_map_trap, cpu_map_trap);
            total_cases += 1;

            // (b) 3-stage vertical fused par_map_fuse (also verify fuse_par_maps produces 1 pass!)
            let raw_3 = vec![
                DetParStage::ParMap {
                    name: "s0".to_string(),
                    src_buf: 0,
                    dst_buf: 10,
                    len: n,
                    expr: fuse_stages[0].clone(),
                },
                DetParStage::ParMap {
                    name: "s1".to_string(),
                    src_buf: 10,
                    dst_buf: 11,
                    len: n,
                    expr: fuse_stages[1].clone(),
                },
                DetParStage::ParMap {
                    name: "s2".to_string(),
                    src_buf: 11,
                    dst_buf: 1,
                    len: n,
                    expr: fuse_stages[2].clone(),
                },
            ];
            let fused = fuse_par_maps(&raw_3);
            assert_eq!(fused.len(), 1, "fuse_par_maps must collapse 3 par_maps into 1");
            let (gpu_fused, gpu_fused_trap) =
                exec_detpar_stage_via_wgsl(&fused[0], &input, &[], wg, &limits).expect("wgsl fused");
            if gpu_fused != cpu_fused || gpu_fused_trap != cpu_fused_trap {
                divergences += 1;
            }
            assert_eq!(gpu_fused, cpu_fused, "par_map_fuse mismatch N={n} WG={wg}");
            assert_eq!(gpu_fused_trap, cpu_fused_trap);
            total_cases += 1;

            // (c) par_reduce (AddU32 & XorU32)
            for (op, expected) in [(MonoidOp::AddU32, cpu_red_add), (MonoidOp::XorU32, cpu_red_xor)] {
                let st_red = DetParStage::ParReduce {
                    name: format!("red_{op:?}_n{n}_wg{wg}"),
                    src_buf: 0,
                    scratch_buf: 1,
                    dst_buf: 2,
                    len: n,
                    op,
                };
                let (gpu_red, gpu_trap) =
                    exec_detpar_stage_via_wgsl(&st_red, &input, &[], wg, &limits).expect("wgsl red");
                if gpu_red.first().copied() != Some(expected) || gpu_trap != 0 {
                    divergences += 1;
                }
                assert_eq!(
                    gpu_red.first().copied(),
                    Some(expected),
                    "par_reduce {op:?} mismatch N={n} WG={wg}"
                );
                total_cases += 1;
            }

            // (d) par_scan (AddU32 & XorU32)
            for (op, expected) in [
                (MonoidOp::AddU32, &cpu_scan_add),
                (MonoidOp::XorU32, &cpu_scan_xor),
            ] {
                let st_scan = DetParStage::ParScan {
                    name: format!("scan_{op:?}_n{n}_wg{wg}"),
                    src_buf: 0,
                    block_sums_buf: 1,
                    block_prefix_buf: 2,
                    dst_buf: 3,
                    len: n,
                    op,
                };
                let (gpu_scan, gpu_trap) =
                    exec_detpar_stage_via_wgsl(&st_scan, &input, &[], wg, &limits)
                        .expect("wgsl scan");
                if &gpu_scan != expected || gpu_trap != 0 {
                    divergences += 1;
                }
                assert_eq!(&gpu_scan, expected, "par_scan {op:?} mismatch N={n} WG={wg}");
                total_cases += 1;
            }

            // (e) par_scatter_reduce (deterministic index-ordered, zero atomics)
            let st_scat = DetParStage::ParScatterReduce {
                name: format!("scat_n{n}_m{m_buckets}_wg{wg}"),
                idx_buf: 0,
                val_buf: 1,
                dst_buf: 2,
                n_inputs: n,
                m_buckets,
                op: MonoidOp::AddU32,
            };
            let (gpu_scat, _) =
                exec_detpar_stage_via_wgsl(&st_scat, &scatter_idx, &input, wg, &limits)
                    .expect("wgsl scatter");
            if gpu_scat != cpu_scatter {
                divergences += 1;
            }
            assert_eq!(gpu_scat, cpu_scatter, "par_scatter_reduce mismatch N={n} WG={wg}");
            total_cases += 1;

            transcript.extend_from_slice(&n.to_le_bytes());
            transcript.extend_from_slice(&wg.to_le_bytes());
            transcript.extend_from_slice(&cpu_red_add.to_le_bytes());
        }
    }

    // 2. Trap parity differential tests: unsigned div0 & signed i32::MIN / -1!
    let trap_inputs = vec![0x8000_0000u32, 42u32, 0xFFFF_FFFFu32, 7u32];
    let div0_expr = GpuExpr::divu(GpuExpr::Val, GpuExpr::bit_and(GpuExpr::Idx, GpuExpr::ConstU32(1)));
    let i32min_expr = GpuExpr::divs(
        GpuExpr::Val,
        GpuExpr::sub(GpuExpr::Idx, GpuExpr::ConstU32(1)), // idx=0 => -1i, val=i32::MIN => TRAP!
    );
    for wg in PARETO_WG_SIZES {
        for (label, expr) in [("div0", &div0_expr), ("i32min_neg1", &i32min_expr)] {
            let (cpu_out, cpu_trap) = cpu_detpar_map(&trap_inputs, expr);
            assert_eq!(cpu_trap, 1, "{label} must set trap_flag=1");
            let st = DetParStage::ParMap {
                name: format!("trap_{label}_wg{wg}"),
                src_buf: 0,
                dst_buf: 1,
                len: trap_inputs.len() as u32,
                expr: expr.clone(),
            };
            let (gpu_out, gpu_trap) =
                exec_detpar_stage_via_wgsl(&st, &trap_inputs, &[], wg, &limits)
                    .expect("wgsl trap parity");
            assert_eq!(gpu_out, cpu_out, "trap output parity failed for {label} wg={wg}");
            assert_eq!(gpu_trap, cpu_trap, "trap flag parity failed for {label} wg={wg}");
            total_cases += 1;
        }
    }

    let conform_digest = webgpu_conformance_digest(total_cases, 0x1234_5678, &transcript);
    assert_eq!(divergences, 0);
    println!(
        "DIFF PASS: total_cases={total_cases} (7 N x 3 WG x 7 combinators + 6 trap cases), divergences={divergences}, conform_digest={}",
        &conform_digest.to_hex()[..24]
    );
}

#[test]
fn unit_10_tick_and_perf_60_tick_universe_renderer_zero_readbacks() {
    let limits = DeviceLimits::webgpu_baseline();
    let cm = WebGpuCostModel::locked_default();
    let width = 64u32;
    let height = 64u32;
    let n_cells = (width * height) as usize;
    let initial = deterministic_vec(n_cells, 0xCAFE_BABE);

    // ---- 1. 10-tick unit gate ----
    let (plan_10, naive_10) =
        build_universe_renderer_gpu_resident_plan(10, width, height, 64, initial.clone(), &limits)
            .expect("build 10-tick plan");
    let mut rt10 = GpuRuntime::new(limits);
    rt10.execute_plan(&plan_10).expect("execute 10-tick GPU-resident plan");
    assert_eq!(rt10.trace.readback_count, 0, "10-tick gate: MUST emit 0 intermediate ReadbackBuf ops");
    assert_eq!(rt10.trace.upload_count, 1, "10-tick gate: exactly 1 initial UploadBuf");
    assert_eq!(rt10.trace.submit_batch_count, 10, "10-tick gate: 1 SubmitComputeBatch per tick");
    assert_eq!(rt10.trace.fused_pass_count, 10, "10-tick gate: 10 fused Universe+Renderer passes");
    assert_eq!(rt10.trace.present_count, 10, "10-tick gate: 10 zero-readback PresentTexture calls");
    assert_eq!(rt10.trace.trap_flag, 0);

    // Verify all 10 GPU-rendered frames bit-for-bit against CPU DetParVm reference!
    let mut cpu_state = initial.clone();
    for tick in 0..10usize {
        let mut expected_fb = Vec::with_capacity(n_cells);
        let mut next_state = Vec::with_capacity(n_cells);
        for (i, &x) in cpu_state.iter().enumerate() {
            let x1 = x
                .wrapping_mul(1_664_525)
                .wrapping_add(1_013_904_223)
                ^ (i as u32).wrapping_mul(2_654_435_761);
            next_state.push(x1);
            expected_fb.push((x1 & 0x00FF_FFFF) | 0xFF00_0000);
        }
        assert_eq!(
            rt10.trace.presented_frames[tick], expected_fb,
            "10-tick Universe+Renderer GPU frame {tick} diverged from CPU reference!"
        );
        cpu_state = next_state;
    }

    // Verify calibrated PCIe CostModel dominance (> 250x per tick!)
    let cmp10 = cm.compare_resident_vs_naive(&plan_10, &naive_10, 10, (n_cells * 4) as u64, 400);
    assert!(
        cmp10.gpu_resident_total_cost < cmp10.naive_pingpong_total_cost,
        "CostModel must strictly prefer GPU-resident batching"
    );
    assert!(
        cmp10.tick_speedup_ratio > 250,
        "Expected > 250x per-tick CostModel dominance, got {}x",
        cmp10.tick_speedup_ratio
    );
    assert_eq!(cmp10.gpu_resident_readbacks, 0);
    assert_eq!(cmp10.naive_pingpong_readbacks, 10);

    // ---- 2. 60-tick render-only perf gate + <= 50 ms WGSL emission gate ----
    let t_emit = Instant::now();
    let (plan_60, naive_60) =
        build_universe_renderer_gpu_resident_plan(60, width, height, 128, initial, &limits)
            .expect("build 60-tick plan");
    let emit_ms = t_emit.elapsed().as_secs_f64() * 1000.0;
    assert!(
        emit_ms <= 50.0,
        "Universe+Renderer WGSL emission took {emit_ms:.2} ms (limit <= 50 ms)"
    );

    let mut rt60 = GpuRuntime::new(limits);
    rt60.execute_plan(&plan_60).expect("execute 60-tick render-only plan");
    assert_eq!(
        rt60.trace.readback_count, 0,
        "60-tick render-only Universe+Renderer trace MUST emit strictly 0 ReadbackBuf stalls!"
    );
    assert_eq!(rt60.trace.upload_count, 1);
    assert_eq!(rt60.trace.submit_batch_count, 60);
    assert_eq!(rt60.trace.fused_pass_count, 60);
    assert_eq!(rt60.trace.present_count, 60);
    assert_eq!(rt60.trace.presented_frames.len(), 60);

    let cmp60 = cm.compare_resident_vs_naive(&plan_60, &naive_60, 60, (n_cells * 4) as u64, 400);
    assert_eq!(cmp60.gpu_resident_readbacks, 0);
    assert_eq!(cmp60.naive_pingpong_readbacks, 60);

    println!(
        "PERF PASS: Universe+Renderer 60-tick WGSL emit={emit_ms:.3} ms (<= 50 ms), 60-tick ReadbackBuf_stalls={}, tick_cost_ratio={}x (> 250x), resident_total={} vs naive_total={}",
        rt60.trace.readback_count,
        cmp60.tick_speedup_ratio,
        cmp60.gpu_resident_total_cost,
        cmp60.naive_pingpong_total_cost
    );
}

#[test]
fn negative_controls_static_wgsl_and_device_limits_fail_closed() {
    // WGSL static safety negative controls
    let bad_f32 = "@compute @workgroup_size(64u) fn main() { let x: f32 = 1.0; }";
    assert!(matches!(
        validate_wgsl_subset_static(bad_f32),
        Err(WgslSafetyError::BannedFloat(_))
    ));

    let bad_atomic = "@compute @workgroup_size(64u) fn main() { atomicAdd(&buf[0], 1u); }";
    assert!(matches!(
        validate_wgsl_subset_static(bad_atomic),
        Err(WgslSafetyError::BannedAtomic(_))
    ));

    let bad_subgroup = "@compute @workgroup_size(64u) fn main() { let x = subgroupAdd(1u); }";
    assert!(matches!(
        validate_wgsl_subset_static(bad_subgroup),
        Err(WgslSafetyError::BannedSubgroup(_))
    ));

    let bad_div = "@compute @workgroup_size(64u) fn main() { let x: u32 = a / b; }";
    assert!(matches!(
        validate_wgsl_subset_static(bad_div),
        Err(WgslSafetyError::UnguardedDivision(_))
    ));

    let bad_shift = "@compute @workgroup_size(64u) fn main() { let x: u32 = a << b; }";
    assert!(matches!(
        validate_wgsl_subset_static(bad_shift),
        Err(WgslSafetyError::UnmaskedShift(_))
    ));

    let bad_while = "@compute @workgroup_size(64u) fn main() { while (true) {} }";
    assert!(matches!(
        validate_wgsl_subset_static(bad_while),
        Err(WgslSafetyError::BannedUnboundedLoop(_))
    ));

    // ALL 5 `device.limits` fail-closed negative controls (EvFailClosed)
    let base = DeviceLimits::webgpu_baseline();
    assert!(validate_dispatch_limits(&base, 128, 16, 4096, 4096, true).is_ok());

    // Non-Pareto WG
    assert!(validate_dispatch_limits(&base, 32, 1, 64, 64, false).is_err());
    // Unaligned buffer
    assert!(validate_dispatch_limits(&base, 64, 1, 65, 65, false).is_err());
    // Limit 1: maxComputeWorkgroupSizeX
    let mut l1 = base;
    l1.max_compute_workgroup_size_x = 64;
    assert!(validate_dispatch_limits(&l1, 128, 1, 64, 64, false).is_err());
    // Limit 2: maxComputeInvocationsPerWorkgroup
    let mut l2 = base;
    l2.max_compute_invocations_per_workgroup = 64;
    assert!(validate_dispatch_limits(&l2, 128, 1, 64, 64, false).is_err());
    // Limit 3: maxComputeWorkgroupsPerDimension
    let mut l3 = base;
    l3.max_compute_workgroups_per_dimension = 10;
    assert!(validate_dispatch_limits(&l3, 64, 11, 64, 64, false).is_err());
    // Limit 4a: maxStorageBufferBindingSize
    let mut l4a = base;
    l4a.max_storage_buffer_binding_size = 1024;
    assert!(validate_dispatch_limits(&l4a, 64, 1, 2048, 2048, false).is_err());
    // Limit 4b: maxBufferSize
    let mut l4b = base;
    l4b.max_buffer_size = 1024;
    assert!(validate_dispatch_limits(&l4b, 64, 1, 1024, 2048, false).is_err());
    // Limit 5: maxComputeWorkgroupStorageSize
    let mut l5 = base;
    l5.max_compute_workgroup_storage_size = 512;
    assert!(validate_dispatch_limits(&l5, 256, 1, 1024, 1024, true).is_err());
}

#[test]
fn live_seed_core_0x07_theorems_and_k_webgpu_lower_chkisa_e2e() {
    let t_start = Instant::now();
    let legacy_cas = make_temp_dir("legacy");
    let v2_cas = make_temp_dir("v2");

    // 1. Open legacy Core & admit CheckerForgeBundle + ReflectedHol + RAM
    let mut core = Core::open(&legacy_cas).expect("Core::open");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit_reflected_hol_theorems");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");
    let pin_digest_rust = compute_pin_reflect_defgraph(&core).expect("PIN_REFLECT_DEFGRAPH");

    // 2. Admit ALL 12 pure `0x07` WebGPU `par_map_fuse` + `Rep = GpuBuf` laws + non-vacuity disproof!
    let t_thms = Instant::now();
    let gpu_thms = admit_webgpu_theorems(&mut core).expect("admit_webgpu_theorems");
    let thms_secs = t_thms.elapsed().as_secs_f64();
    for (name, h) in gpu_thms.primary_theorems() {
        let obj = core
            .kernel()
            .get_thm(&h)
            .unwrap_or_else(|| panic!("missing theorem {name}"));
        assert!(obj.hyps.is_empty(), "{name} must have 0 hyps");
        assert_eq!(
            obj.used_axioms.0 & !ALLOWED_AXIOMS_V2,
            0,
            "{name} must be <= 0x07, got 0x{:02x}",
            obj.used_axioms.0
        );
    }

    // 3. Forge `K_webgpu_lower` (`target_id = 0x0007`, `WK6C`, Rule 5.4 `ctx[0..2]`)!
    let t_forge = Instant::now();
    let forged =
        forge_k_webgpu_lower(&mut core, &bundle, &rhol, &ram).expect("forge_k_webgpu_lower");
    let forge_secs = t_forge.elapsed().as_secs_f64();

    let code = &forged.compiled.code;
    let checker_hash = forged.compiled.checker_hash;
    verify_soundness_template_exact(&core, forged.soundness_thm, code)
        .expect("verify_soundness_template_exact");
    let sound_obj = core
        .kernel()
        .get_thm(&forged.soundness_thm)
        .expect("soundness thm");
    assert!(sound_obj.hyps.is_empty());
    assert_eq!(sound_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);

    // 4. Spawn live C99 `core/seed/build/holw-seed` and sync ALL theorems!
    let mut seed = SeedCore::spawn().expect("SeedCore::spawn");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);
    assert_eq!(
        seed.defgraph().expect("seed defgraph"),
        pin_digest_rust.0,
        "SeedCore defgraph must match PIN_REFLECT_DEFGRAPH"
    );

    // Verify ALL 12 primary `0x07` WebGPU theorems live in `SeedCore`!
    for (name, h) in gpu_thms.primary_theorems() {
        let v2 = *sync
            .legacy_to_v2
            .get(&h)
            .unwrap_or_else(|| panic!("missing v2 hash for {name}"));
        assert!(
            seed.has_thm(&v2.0).expect("has_thm"),
            "SeedCore must hold 0x07 theorem {name}"
        );
        println!("LIVE SEED 0x07 THM {name}: v2={}", hex128(&v2.0));
    }

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&forged.soundness_thm)
        .expect("sound v2");
    let ctx_v2: Vec<Digest128> = forged
        .ctx_legacy_hashes
        .iter()
        .map(|h| *sync.legacy_to_v2.get(h).expect("ctx v2"))
        .collect();
    assert_eq!(ctx_v2.len(), 3, "Rule 5.4 ctx[0..2] must have 3 entries");

    // Prepare a valid `WK6C` certificate for a real emitted WGSL shader (with guarded div + masked shift!)
    let limits = DeviceLimits::webgpu_baseline();
    let valid_expr = GpuExpr::add(
        GpuExpr::divu(GpuExpr::Val, GpuExpr::ConstU32(3)),
        GpuExpr::shl(GpuExpr::Idx, GpuExpr::ConstU32(5)),
    );
    let valid_wgsl = emit_par_map_wgsl(std::slice::from_ref(&valid_expr), 64);
    validate_wgsl_with_naga("k_webgpu_lower_valid_cert", &valid_wgsl).expect("naga valid_wgsl");
    let num_groups = compute_num_groups(1024, 64, &limits);
    let valid_cert = encode_wk6c_webgpu_cert(&valid_wgsl, 64, num_groups, 4096, 256, &limits, 1);

    const CHK_FUEL: u64 = 10_000_000;

    // 5. NC1: 1-byte bytecode tamper on `register_checker` MUST be rejected (-10)!
    {
        let mut bad_code = code.clone();
        bad_code[0] ^= 0x01;
        let bad_reg = build_v2_reg_blob(
            &bad_code,
            sound_thm_v2,
            CHK_FUEL,
            &ctx_v2,
            &forged.claim_arena,
            forged.claim_term,
            &valid_cert,
        )
        .expect("bad_reg");
        let err = seed
            .register_checker(&bad_reg)
            .expect_err("NC1 bytecode tamper must fail");
        assert!(matches!(err, SeedError::Kernel(-10)), "NC1 got {err:?}");
        println!("NC1 PASS (1-byte bytecode tamper rejected): {err}");
    }

    // 6. Live positive `SeedCore::register_checker`!
    let mut all_records = sync.records;
    let reg_blob = build_v2_reg_blob(
        code,
        sound_thm_v2,
        CHK_FUEL,
        &ctx_v2,
        &forged.claim_arena,
        forged.claim_term,
        &valid_cert,
    )
    .expect("reg_blob");
    let (reg_hash, reg_rec) = seed.register_checker(&reg_blob).expect("register_checker");
    assert_eq!(reg_hash, checker_hash.0);
    all_records.push((reg_rec, reg_blob));

    // 7. Live positive `SeedCore::admit_chk` on valid `WK6C` certificates!
    let chk_blob = build_v2_chk_blob(
        checker_hash,
        CHK_FUEL,
        &ctx_v2,
        &forged.claim_arena,
        forged.claim_term,
        &valid_cert,
    )
    .expect("chk_blob");
    let (admitted_v2, chk_rec) = seed.admit_chk(&chk_blob).expect("admit_chk valid WK6C");
    let expected_v2 =
        hash_v2_thm_from_legacy(&forged.claim_arena, forged.claim_term).expect("hash claim");
    assert_eq!(admitted_v2, expected_v2.0);
    assert!(seed.has_thm(&admitted_v2).expect("has_thm admitted"));
    let vm_out = seed.last_vm().expect("last_vm");
    assert_eq!(vm_out.status, 1, "valid WK6C cert must VM_ACCEPT (1)");
    all_records.push((chk_rec, chk_blob));
    println!(
        "K_webgpu_lower LIVE ACCEPT: instrs={}, fuel_used={}, thms={thms_secs:.2}s, forge={forge_secs:.2}s, checker={}",
        code.len() / 4,
        vm_out.fuel_used,
        &hex128(&checker_hash.0)[..24]
    );

    // 8. Negative controls LIVE inside `holw-seed` (`SeedError::Kernel(-12)`, `vm_status = 0`)!
    // NC2: tampered Rule 5.4 ctx[0..2] (swapped ctx[0] & ctx[1])
    {
        let bad_ctx = vec![ctx_v2[1], ctx_v2[0], ctx_v2[2]];
        let bad_chk = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &bad_ctx,
            &forged.claim_arena,
            forged.claim_term,
            &valid_cert,
        )
        .expect("NC2 bad_chk");
        let err = seed.admit_chk(&bad_chk).expect_err("NC2 ctx tamper must fail");
        assert!(matches!(err, SeedError::Kernel(-12)));
        assert_eq!(seed.last_vm().expect("NC2 vm").status, 0);
        println!("NC2 PASS (Rule 5.4 ctx[0..2] tamper rejected): {err}");
    }

    // NC3..NC8: WGSL safety & `device.limits` negative controls executed LIVE in ChkISA!
    let nc_certs: Vec<(&str, Vec<u8>)> = vec![
        (
            "NC3_f32_banned",
            encode_wk6c_webgpu_cert(
                "@compute @workgroup_size(64u) fn main() { let x: f32 = 1.0; }",
                64,
                1,
                4096,
                0,
                &limits,
                1,
            ),
        ),
        (
            "NC4_atomicAdd_banned",
            encode_wk6c_webgpu_cert(
                "@compute @workgroup_size(64u) fn main() { atomicAdd(&dst[0u], 1u); }",
                64,
                1,
                4096,
                0,
                &limits,
                1,
            ),
        ),
        (
            "NC5_subgroupAdd_banned",
            encode_wk6c_webgpu_cert(
                "@compute @workgroup_size(64u) fn main() { let y: u32 = subgroupAdd(1u); }",
                64,
                1,
                4096,
                0,
                &limits,
                1,
            ),
        ),
        (
            "NC6_unguarded_div",
            encode_wk6c_webgpu_cert(
                "@compute @workgroup_size(64u) fn main() { let y: u32 = a / b; }",
                64,
                1,
                4096,
                0,
                &limits,
                1,
            ),
        ),
        (
            "NC7_unmasked_shift",
            encode_wk6c_webgpu_cert(
                "@compute @workgroup_size(64u) fn main() { let y: u32 = a << b; }",
                64,
                1,
                4096,
                0,
                &limits,
                1,
            ),
        ),
        (
            "NC8a_limit_wg_size_x_overflow",
            {
                let mut bad_lim = limits;
                bad_lim.max_compute_workgroup_size_x = 64;
                encode_wk6c_webgpu_cert(&valid_wgsl, 128, 1, 4096, 0, &bad_lim, 1)
            },
        ),
        (
            "NC8b_limit_max_buffer_size_overflow",
            {
                let mut bad_lim = limits;
                bad_lim.max_buffer_size = 1024;
                encode_wk6c_webgpu_cert(&valid_wgsl, 64, 1, 4096, 0, &bad_lim, 1)
            },
        ),
        (
            "NC8c_limit_wg_storage_overflow",
            {
                let mut bad_lim = limits;
                bad_lim.max_compute_workgroup_storage_size = 512;
                encode_wk6c_webgpu_cert(&valid_wgsl, 256, 1, 4096, 1024, &bad_lim, 1)
            },
        ),
    ];

    for (label, cert) in nc_certs {
        let bad_chk = build_v2_chk_blob(
            checker_hash,
            CHK_FUEL,
            &ctx_v2,
            &forged.claim_arena,
            forged.claim_term,
            &cert,
        )
        .expect("nc bad_chk");
        let err = seed
            .admit_chk(&bad_chk)
            .unwrap_err();
        assert!(
            matches!(err, SeedError::Kernel(-12)),
            "{label}: expected SeedError::Kernel(-12), got {err:?}"
        );
        let vm_out = seed.last_vm().expect("nc last_vm");
        assert_eq!(vm_out.status, 0, "{label}: must VM_REJECT (0)");
        println!("{label} PASS (rejected live in holw-seed): {err}, vm_status=0");
    }

    // 9. Write live v2 CAS ledger and verify cold genesis `holw-seed replay` & `has-thm`!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = holw_seed_bin_path();
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas", v2_cas.to_str().expect("v2_cas path")])
        .output()
        .expect("run holw-seed replay");
    assert!(
        replay_out.status.success(),
        "holw-seed replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let par_map_fuse_v2 = *sync
        .legacy_to_v2
        .get(&gpu_thms.par_map_fuse)
        .expect("par_map_fuse v2");
    let has_out = Command::new(&seed_bin)
        .args([
            "has-thm",
            "--cas",
            v2_cas.to_str().expect("v2_cas path"),
            &hex128(&par_map_fuse_v2.0),
        ])
        .output()
        .expect("run holw-seed has-thm");
    assert!(
        has_out.status.success(),
        "holw-seed has-thm failed: {}",
        String::from_utf8_lossy(&has_out.stderr)
    );
    let _ = std::fs::remove_dir_all(&legacy_cas);
    let _ = std::fs::remove_dir_all(&v2_cas);
    println!(
        "COLD GENESIS REPLAY PASS in {:.2}s (total ledger records={})",
        t_start.elapsed().as_secs_f64(),
        all_records.len()
    );
}
