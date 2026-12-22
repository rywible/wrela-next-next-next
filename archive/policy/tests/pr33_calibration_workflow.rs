use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_policy::{
    compute_round_stats, run_calibration_with_options, CacheMode, CalibrationBandManifest,
    CalibrationCase, CalibrationEntry, CalibrationJit, CalibrationReport, CostModel,
    CostScoreBreakdown, DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS, DEFAULT_IQR_CUTOFF_BPS,
};
use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr33_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn mk_entry(name: &str, family: &str, cost: u64, rounds: Vec<f64>) -> CalibrationEntry {
    let (med, min_v, max_v, iqr, iqr_bps) = compute_round_stats(&rounds);
    CalibrationEntry {
        name: name.to_owned(),
        family: family.to_owned(),
        code_size_bytes: 256,
        unit_fuel: cost,
        cost_model_score: cost,
        breakdown: CostScoreBreakdown {
            total_cost: cost,
            unit_fuel: cost,
            ..CostScoreBreakdown::default()
        },
        native_median_ms: med,
        native_min_ms: min_v,
        native_max_ms: max_v,
        native_iqr_ms: iqr,
        iqr_ratio_bps: iqr_bps,
        native_ns_per_workload: med * 1e6,
        native_iters_per_round: 1,
        round_ms: rounds,
        parity_errors: 0,
    }
}

fn build_16_cell_green_reports(target_alpha_scale: f64) -> Vec<CalibrationReport> {
    let cpus = [
        "c3-standard-4",
        "c3d-standard-4",
        "c4a-standard-4",
        "n1-standard-4",
    ];
    let jits = ["wasmtime-cranelift", "node-v8-wasm-jit"];
    let modes = [CacheMode::Warm, CacheMode::ColdFlush];

    let mut reports = Vec::with_capacity(16);
    for (ci, cpu) in cpus.iter().enumerate() {
        for (ji, jit) in jits.iter().enumerate() {
            for (mi, &mode) in modes.iter().enumerate() {
                // Keep distortion strictly bounded:
                // baseline cost=1000, time=10.0ms -> rate=0.010
                // candidate cost=500, time=5.0 * distortion_factor -> distortion = factor
                // pair_alpha = sqrt(factor) - 1
                // Make the worst cell achieve exact target_alpha_scale^2 distortion.
                let is_max_cell = ci == 3 && ji == 1 && mi == 1;
                let mult = if is_max_cell {
                    target_alpha_scale * target_alpha_scale
                } else {
                    1.1025 // alpha = 0.0500
                };
                let entries = vec![
                    mk_entry("seats_reference", "seats", 1_000, vec![10.0; 9]),
                    mk_entry("seats_bitset", "seats", 500, vec![5.0 * mult; 9]),
                    mk_entry("store_full_scan", "store", 2_000, vec![20.0; 9]),
                    mk_entry("store_ivm_indexed", "store", 1_000, vec![10.0 * mult; 9]),
                ];
                let rep = CalibrationReport {
                    cpu: (*cpu).to_owned(),
                    backend: (*jit).to_owned(),
                    cache_mode: mode,
                    cost_model_name: "throughput_x86".to_owned(),
                    rounds: 9,
                    entries,
                    total_parity_errors: 0,
                    pearson_r: 0.99,
                    spearman_rho: 1.0,
                };
                // Round-trip through JSON to validate serialization fidelity across all 16 cells.
                let parsed = CalibrationReport::from_json(&rep.to_json())
                    .expect("round-trip cell report JSON");
                reports.push(parsed);
            }
        }
    }
    reports
}

fn emit_simple_add_const_wasm(k: i32) -> Vec<u8> {
    // (module (func (export "check") (param i32) (result i32) local.get 0 i32.const k i32.add))
    let mut body = vec![0x00, 0x20, 0x00, 0x41];
    let mut v = k;
    loop {
        let b = (v & 0x7f) as u8;
        let sign = (b & 0x40) != 0;
        v >>= 7;
        let done = (v == 0 && !sign) || (v == -1 && sign);
        body.push(if done { b } else { b | 0x80 });
        if done {
            break;
        }
    }
    body.extend_from_slice(&[0x6a, 0x0b]);

    let mut wasm = b"\0asm\x01\0\0\0".to_vec();
    wasm.extend_from_slice(&[1, 6, 1, 0x60, 1, 0x7f, 1, 0x7f]);
    wasm.extend_from_slice(&[3, 2, 1, 0]);
    wasm.extend_from_slice(&[7, 9, 1, 5, b'c', b'h', b'e', b'c', b'k', 0x00, 0]);
    wasm.push(10);
    wasm.push((body.len() + 2) as u8);
    wasm.push(1);
    wasm.push(body.len() as u8);
    wasm.extend_from_slice(&body);
    wasm
}

#[test]
fn gcp_batch_script_syntax_and_dry_run_generates_all_four_spot_architectures() {
    let root = repo_root();
    let script = root.join("scripts/calibrate-gcp-batch.sh");
    assert!(script.is_file(), "missing {}", script.display());

    // 1. Verify bash syntax of scripts/calibrate-gcp-batch.sh
    let bash_n = Command::new("bash")
        .arg("-n")
        .arg(&script)
        .output()
        .expect("run bash -n");
    assert!(
        bash_n.status.success(),
        "bash -n failed: {}",
        String::from_utf8_lossy(&bash_n.stderr)
    );

    // 2. Verify hard budget cap rejection (> 900s max-run-seconds)
    let over_cap = Command::new(&script)
        .args(["--dry-run", "--max-run-seconds", "901"])
        .output()
        .expect("run over-cap dry-run");
    assert!(
        !over_cap.status.success(),
        "script must reject --max-run-seconds > 900"
    );

    // 3. Verify offline --dry-run produces valid specs for all 4 Spot machine families
    let out_dir = temp_dir("gcp_dry_run");
    let run = Command::new(&script)
        .args([
            "--dry-run",
            "--run-id",
            "pr33-offline-test",
            "--project",
            "test-proj",
            "--region",
            "us-central1",
            "--bucket",
            "test-calib-bucket",
            "--service-account",
            "wrela-calib@test-proj.iam.gserviceaccount.com",
            "--out-dir",
        ])
        .arg(&out_dir)
        .output()
        .expect("run calibrate-gcp-batch.sh --dry-run");
    assert!(
        run.status.success(),
        "dry-run failed: stdout={} stderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(stdout.contains("SWEEP_SPEC_READY dry_run=true"));
    assert!(stdout.contains("jobs=4"));
    assert!(stdout.contains("expected_reports=16"));

    // Verify controller script enforces auto-teardown cleanup trap and zero static keys
    let script_src = fs::read_to_string(&script).expect("read script");
    assert!(script_src.contains("trap cleanup EXIT INT TERM"));
    assert!(script_src.contains("gcloud batch jobs delete"));
    assert!(script_src.contains("gcloud compute instances list"));
    for forbidden in [
        "GOOGLE_APPLICATION_CREDENTIALS",
        "BEGIN PRIVATE KEY",
        "private_key_id",
        "credentials_json",
    ] {
        assert!(
            !script_src.contains(forbidden),
            "script must not contain static GCP credential pattern `{forbidden}`"
        );
    }

    // Parse and validate every generated Cloud Batch JSON spec via Python stdlib json + bash -n
    let py_check = r#"
import json, os, subprocess, sys

out_dir = sys.argv[1]
manifest = json.load(open(os.path.join(out_dir, "sweep_manifest.json")))
assert manifest["dry_run"] is True
assert manifest["expected_report_count"] == 16
assert len(manifest["jobs"]) == 4

expected_families = {
    "c3-standard-4": ("x86_64", "pd-balanced"),
    "c3d-standard-4": ("x86_64", "pd-balanced"),
    "c4a-standard-4": ("arm64", "hyperdisk-balanced"),
    "n1-standard-4": ("x86_64", "pd-balanced"),
}
seen = set()
for job in manifest["jobs"]:
    fam = job["machine_family"]
    seen.add(fam)
    arch, disk_type = expected_families[fam]
    assert job["arch"] == arch, (fam, job["arch"], arch)
    assert job["provisioning_model"] == "SPOT"
    assert job["boot_disk_type"] == disk_type
    assert len(job["expected_reports"]) == 4

    spec_raw = open(job["spec_path"], "r", encoding="utf-8").read()
    for bad in ("GOOGLE_APPLICATION_CREDENTIALS", "BEGIN PRIVATE KEY", "private_key_id", "credentials_json"):
        assert bad not in spec_raw, f"forbidden key {bad} in {job['spec_path']}"

    spec = json.loads(spec_raw)
    tg = spec["taskGroups"][0]
    ts = tg["taskSpec"]
    dur = ts["maxRunDuration"]
    assert dur.endswith("s"), dur
    secs = int(dur[:-1])
    assert 60 <= secs <= 900, secs
    assert ts["maxRetryCount"] == 1
    assert ts["lifecyclePolicies"][0]["action"] == "RETRY_TASK"
    assert 50001 in ts["lifecyclePolicies"][0]["actionCondition"]["exitCodes"]

    pol = spec["allocationPolicy"]["instances"][0]["policy"]
    assert pol["machineType"] == fam
    assert pol["provisioningModel"] == "SPOT"
    assert pol["bootDisk"]["type"] == disk_type
    assert spec["allocationPolicy"]["serviceAccount"]["email"] == "wrela-calib@test-proj.iam.gserviceaccount.com"

    container = ts["runnables"][0]["container"]
    assert container["entrypoint"] == "/bin/bash"
    worker = container["commands"][1]
    subprocess.run(["bash", "-n"], input=worker, text=True, check=True)
    for req in (
        "taskset -c",
        "for JIT in wasmtime v8",
        "for MODE in warm cold_flush",
        "wasmtime_calib_runner.c",
        "WRELA_WASMTIME_RUNNER",
        "metadata.google.internal",
        "--retries",
        "--iqr-cutoff-bps",
    ):
        assert req in worker, f"missing `{req}` in embedded worker script for {fam}"

assert seen == set(expected_families.keys()), seen
print("DRY_RUN_JSON_SPECS_OK")
"#;

    let check = Command::new("python3")
        .args(["-c", py_check])
        .arg(&out_dir)
        .output()
        .expect("run python3 spec verifier");
    assert!(
        check.status.success(),
        "spec verifier failed: stdout={} stderr={}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );

    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn github_workflow_enforces_keyless_oidc_drift_gated_pr_and_alerts() {
    let wf_path = repo_root().join(".github/workflows/cost-calibration.yml");
    assert!(wf_path.is_file(), "missing {}", wf_path.display());
    let src = fs::read_to_string(&wf_path).expect("read workflow");

    for required in [
        "schedule:",
        "cron:",
        "workflow_dispatch:",
        "id-token: write",
        "contents: write",
        "pull-requests: write",
        "google-github-actions/auth@v2",
        "workload_identity_provider:",
        "vars.GCP_WIF_PROVIDER",
        "vars.GCP_SERVICE_ACCOUNT",
        "scripts/calibrate-gcp-batch.sh",
        "wrela calibrate-band",
        "--expected-cells 16",
        "--strict-cells",
        "--drift-baseline",
        "--drift-threshold-bps",
        "GOODHART_VIOLATION_DETECTED",
        "PARTIAL_CELL_FAILURE",
        "steps.aggregate.outputs.drifted == 'true'",
        "gh pr create",
        "archive/policy/calibration/default_band.json",
    ] {
        assert!(
            src.contains(required),
            ".github/workflows/cost-calibration.yml missing required token `{required}`"
        );
    }

    for forbidden in [
        "credentials_json",
        "GOOGLE_APPLICATION_CREDENTIALS",
        "BEGIN PRIVATE KEY",
        "GCP_SA_KEY",
    ] {
        assert!(
            !src.contains(forbidden),
            ".github/workflows/cost-calibration.yml must not reference static key `{forbidden}`"
        );
    }
}

#[test]
fn wasmtime_c_api_runner_compiles_cleanly_and_speaks_calibration_protocol() {
    let has_cc = Command::new("which")
        .arg("cc")
        .output()
        .is_ok_and(|o| o.status.success());
    if !has_cc {
        return;
    }

    let c_src = repo_root().join("verification/calibration/wasmtime_calib_runner.c");
    assert!(c_src.is_file(), "missing {}", c_src.display());

    let dir = temp_dir("wasmtime_c_compile");
    let inc = dir.join("include");
    fs::create_dir_all(&inc).expect("create mock include dir");

    fs::write(
        inc.join("wasm.h"),
        r#"
#ifndef MOCK_WASM_H
#define MOCK_WASM_H
#include <stddef.h>
#include <stdint.h>
typedef struct wasm_engine_t wasm_engine_t;
typedef struct wasm_trap_t wasm_trap_t;
typedef struct wasm_functype_t wasm_functype_t;
typedef struct { size_t size; char *data; } wasm_byte_vec_t;
typedef struct { size_t size; void **data; } wasm_valtype_vec_t;
wasm_engine_t *wasm_engine_new(void);
void wasm_engine_delete(wasm_engine_t *);
void wasm_byte_vec_delete(wasm_byte_vec_t *);
void wasm_trap_message(const wasm_trap_t *, wasm_byte_vec_t *out);
void wasm_trap_delete(wasm_trap_t *);
const wasm_valtype_vec_t *wasm_functype_results(const wasm_functype_t *);
void wasm_functype_delete(wasm_functype_t *);
#endif
"#,
    )
    .expect("write mock wasm.h");

    fs::write(
        inc.join("wasmtime.h"),
        r#"
#ifndef MOCK_WASMTIME_H
#define MOCK_WASMTIME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <wasm.h>
typedef struct wasmtime_error_t wasmtime_error_t;
typedef struct wasmtime_module_t wasmtime_module_t;
typedef struct wasmtime_store_t wasmtime_store_t;
typedef struct wasmtime_context_t wasmtime_context_t;
typedef struct { uint64_t store_id; size_t index; } wasmtime_instance_t;
typedef struct { uint64_t store_id; size_t index; } wasmtime_func_t;
typedef struct { uint64_t store_id; size_t index; } wasmtime_memory_t;
#define WASMTIME_EXTERN_FUNC 0
#define WASMTIME_EXTERN_MEMORY 3
#define WASMTIME_I32 0
typedef struct {
    uint8_t kind;
    union {
        wasmtime_func_t func;
        wasmtime_memory_t memory;
    } of;
} wasmtime_extern_t;
typedef struct {
    uint8_t kind;
    union {
        int32_t i32;
        int64_t i64;
    } of;
} wasmtime_val_t;
void wasmtime_error_message(const wasmtime_error_t *, wasm_byte_vec_t *out);
void wasmtime_error_delete(wasmtime_error_t *);
wasmtime_error_t *wasmtime_module_new(wasm_engine_t *, const uint8_t *, size_t, wasmtime_module_t **);
void wasmtime_module_delete(wasmtime_module_t *);
wasmtime_store_t *wasmtime_store_new(wasm_engine_t *, void *, void (*)(void *));
void wasmtime_store_delete(wasmtime_store_t *);
wasmtime_context_t *wasmtime_store_context(wasmtime_store_t *);
wasmtime_error_t *wasmtime_instance_new(wasmtime_context_t *, const wasmtime_module_t *, const wasmtime_extern_t *, size_t, wasmtime_instance_t *, wasm_trap_t **);
bool wasmtime_instance_export_get(wasmtime_context_t *, const wasmtime_instance_t *, const char *, size_t, wasmtime_extern_t *);
wasm_functype_t *wasmtime_func_type(const wasmtime_context_t *, const wasmtime_func_t *);
uint8_t *wasmtime_memory_data(const wasmtime_context_t *, const wasmtime_memory_t *);
size_t wasmtime_memory_data_size(const wasmtime_context_t *, const wasmtime_memory_t *);
typedef union { int32_t i32; int64_t i64; } wasmtime_val_raw_t;
wasmtime_error_t *wasmtime_func_call(wasmtime_context_t *, const wasmtime_func_t *, const wasmtime_val_t *, size_t, wasmtime_val_t *, size_t, wasm_trap_t **);
wasmtime_error_t *wasmtime_func_call_unchecked(wasmtime_context_t *, const wasmtime_func_t *, wasmtime_val_raw_t *, size_t, wasm_trap_t **);
#endif
"#,
    )
    .expect("write mock wasmtime.h");

    let stub_c = dir.join("stub.c");
    fs::write(
        &stub_c,
        r#"
#include <stdlib.h>
#include <string.h>
#include <wasm.h>
#include <wasmtime.h>
struct wasm_engine_t { int d; };
struct wasmtime_module_t { int d; };
struct wasmtime_store_t { uint8_t mem[65536]; };
struct wasmtime_context_t { uint8_t mem[65536]; };
struct wasm_functype_t { wasm_valtype_vec_t res; };
wasm_engine_t *wasm_engine_new(void) { return calloc(1, sizeof(struct wasm_engine_t)); }
void wasm_engine_delete(wasm_engine_t *e) { free(e); }
void wasm_byte_vec_delete(wasm_byte_vec_t *v) { (void)v; }
void wasm_trap_message(const wasm_trap_t *t, wasm_byte_vec_t *out) { (void)t; out->size = 0; out->data = NULL; }
void wasm_trap_delete(wasm_trap_t *t) { (void)t; }
const wasm_valtype_vec_t *wasm_functype_results(const wasm_functype_t *ft) { return &ft->res; }
void wasm_functype_delete(wasm_functype_t *ft) { free(ft); }
void wasmtime_error_message(const wasmtime_error_t *e, wasm_byte_vec_t *out) { (void)e; out->size = 0; out->data = NULL; }
void wasmtime_error_delete(wasmtime_error_t *e) { (void)e; }
wasmtime_error_t *wasmtime_module_new(wasm_engine_t *e, const uint8_t *b, size_t l, wasmtime_module_t **out) {
    (void)e; (void)b; (void)l; *out = calloc(1, sizeof(struct wasmtime_module_t)); return NULL;
}
void wasmtime_module_delete(wasmtime_module_t *m) { free(m); }
wasmtime_store_t *wasmtime_store_new(wasm_engine_t *e, void *d, void (*f)(void *)) {
    (void)e; (void)d; (void)f; return calloc(1, sizeof(struct wasmtime_store_t));
}
void wasmtime_store_delete(wasmtime_store_t *s) { free(s); }
wasmtime_context_t *wasmtime_store_context(wasmtime_store_t *s) { return (wasmtime_context_t *)s; }
wasmtime_error_t *wasmtime_instance_new(wasmtime_context_t *c, const wasmtime_module_t *m, const wasmtime_extern_t *im, size_t ni, wasmtime_instance_t *out, wasm_trap_t **tr) {
    (void)c; (void)m; (void)im; (void)ni; *tr = NULL; out->store_id = 1; out->index = 0; return NULL;
}
bool wasmtime_instance_export_get(wasmtime_context_t *c, const wasmtime_instance_t *in, const char *n, size_t nl, wasmtime_extern_t *out) {
    (void)c; (void)in;
    if (nl == 6 && memcmp(n, "memory", 6) == 0) {
        out->kind = WASMTIME_EXTERN_MEMORY; out->of.memory.index = 0; return true;
    }
    out->kind = WASMTIME_EXTERN_FUNC; out->of.func.index = 0; return true;
}
wasm_functype_t *wasmtime_func_type(const wasmtime_context_t *c, const wasmtime_func_t *f) {
    (void)c; (void)f;
    wasm_functype_t *ft = calloc(1, sizeof(struct wasm_functype_t));
    ft->res.size = 1;
    return ft;
}
uint8_t *wasmtime_memory_data(const wasmtime_context_t *c, const wasmtime_memory_t *m) {
    (void)m; return ((wasmtime_store_t *)c)->mem;
}
size_t wasmtime_memory_data_size(const wasmtime_context_t *c, const wasmtime_memory_t *m) {
    (void)c; (void)m; return 65536;
}
wasmtime_error_t *wasmtime_func_call_unchecked(wasmtime_context_t *c, const wasmtime_func_t *f, wasmtime_val_raw_t *vals, size_t nvals, wasm_trap_t **tr) {
    (void)c; (void)f; *tr = NULL;
    if (nvals > 0 && vals != NULL) {
        vals[0].i32 = vals[0].i32 + 7;
    }
    return NULL;
}
wasmtime_error_t *wasmtime_func_call(wasmtime_context_t *c, const wasmtime_func_t *f, const wasmtime_val_t *args, size_t nargs, wasmtime_val_t *res, size_t nres, wasm_trap_t **tr) {
    (void)c; (void)f; *tr = NULL;
    if (nres > 0) {
        res[0].kind = WASMTIME_I32;
        res[0].of.i32 = (nargs > 0) ? (args[0].of.i32 + 7) : 99;
    }
    return NULL;
}
"#,
    )
    .expect("write stub.c");

    let bin = dir.join("wrela-wasmtime-runner-mock");
    let cc = Command::new("cc")
        .args(["-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wpedantic"])
        .arg(format!("-I{}", inc.display()))
        .arg(&c_src)
        .arg(&stub_c)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("compile wasmtime_calib_runner.c");
    assert!(
        cc.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );

    let wasm_file = dir.join("dummy.wasm");
    let in_file = dir.join("in.bin");
    fs::write(&wasm_file, b"\0asm\x01\0\0\0").expect("write dummy wasm");
    fs::write(&in_file, 10u32.to_le_bytes()).expect("write input");

    for mode in ["warm", "cold_flush"] {
        let man_path = dir.join(format!("manifest_{mode}.json"));
        let man = format!(
            "{{\"rounds\":5,\"cache_mode\":\"{mode}\",\"cold_scratch_bytes\":65536,\"cold_batches_per_round\":4,\"seed\":42,\"cases\":[{{\"wasm\":\"{}\",\"export\":\"check\",\"arity\":1,\"has_memory\":false,\"iters\":8,\"inputs\":[\"{}\"]}},{{\"wasm\":\"{}\",\"export\":\"run\",\"arity\":2,\"has_memory\":true,\"iters\":6,\"inputs\":[\"{}\"]}}]}}",
            wasm_file.display(),
            in_file.display(),
            wasm_file.display(),
            in_file.display()
        );
        fs::write(&man_path, man).expect("write manifest");
        let run = Command::new(&bin)
            .arg(&man_path)
            .output()
            .expect("execute mock runner");
        assert!(
            run.status.success(),
            "runner {mode} failed: {}",
            String::from_utf8_lossy(&run.stderr)
        );
        let out = String::from_utf8_lossy(&run.stdout);
        let lines: Vec<&str> = out.lines().filter(|l| l.starts_with("CASE ")).collect();
        assert_eq!(lines.len(), 2, "expected 2 CASE rows, got: {out}");
        let expected_iters_0 = if mode == "cold_flush" { "CASE 4 |" } else { "CASE 8 |" };
        assert!(lines[0].starts_with(expected_iters_0), "row 0: {}", lines[0]);
        assert!(lines[0].ends_with("| 17"), "scalar output 10+7=17: {}", lines[0]);
        assert!(lines[1].ends_with("| 7"), "mem arity2 arg0=0 -> 0+7=7: {}", lines[1]);
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn external_wasmtime_runner_and_iqr_retry_filtering_converge_to_clean_measurement() {
    let dir = temp_dir("ext_wt_retry");
    let w1 = emit_simple_add_const_wasm(3);
    let w2 = emit_simple_add_const_wasm(5);
    let inp = 10u32.to_le_bytes().to_vec();

    // Verify expected DetVm outputs so mock runner produces exact parity outputs.
    let m1 = parse_det_wasm(&w1).expect("parse w1");
    let m2 = parse_det_wasm(&w2).expect("parse w2");
    assert_eq!(
        eval_module_bytes(&m1, &inp, 1000).outcome,
        VmOutcome::Ok(Some(Val::I32(13)))
    );
    assert_eq!(
        eval_module_bytes(&m2, &inp, 1000).outcome,
        VmOutcome::Ok(Some(Val::I32(15)))
    );

    let cases = vec![
        CalibrationCase {
            name: "add_3".to_owned(),
            family: "arith".to_owned(),
            wasm: w1,
            inputs: vec![inp.clone()],
            fuel_cap: 1000,
            native_iters_per_round: 100,
        },
        CalibrationCase {
            name: "add_5".to_owned(),
            family: "arith".to_owned(),
            wasm: w2,
            inputs: vec![inp],
            fuel_cap: 1000,
            native_iters_per_round: 100,
        },
    ];

    let count_file = dir.join("invocations.txt");
    let mock_runner = dir.join("mock_wasmtime_runner.sh");
    let script = format!(
        r#"#!/usr/bin/env bash
set -euo pipefail
COUNT_FILE="{}"
N=0
if [[ -f "$COUNT_FILE" ]]; then
  N="$(cat "$COUNT_FILE")"
fi
N=$((N + 1))
echo "$N" > "$COUNT_FILE"
if [[ "$N" -eq 1 ]]; then
  # Attempt 0: high IQR (>50%) triggers IQR retry filtering
  echo "CASE 100 | 1.000000,2.000000,4.000000,10.000000,16.000000,20.000000,25.000000 | 13"
  echo "CASE 100 | 1.000000,2.000000,4.000000,10.000000,16.000000,20.000000,25.000000 | 15"
else
  # Attempt 1: clean tight IQR (<1%)
  echo "CASE 100 | 10.000000,10.020000,9.990000,10.010000,10.000000,10.030000,9.980000 | 13"
  echo "CASE 100 | 10.000000,10.010000,9.990000,10.020000,10.000000,10.010000,9.990000 | 15"
fi
"#,
        count_file.display()
    );
    fs::write(&mock_runner, script).expect("write mock runner");
    let chmod = Command::new("chmod")
        .args(["+x"])
        .arg(&mock_runner)
        .status()
        .expect("chmod +x mock runner");
    assert!(chmod.success());

    let prev = std::env::var_os("WRELA_WASMTIME_RUNNER");
    std::env::set_var("WRELA_WASMTIME_RUNNER", &mock_runner);

    let report = run_calibration_with_options(
        &cases,
        &CostModel::throughput_x86(),
        7,
        CacheMode::Warm,
        CalibrationJit::Wasmtime,
        3,
        DEFAULT_IQR_CUTOFF_BPS,
    )
    .expect("run calibration with mock wasmtime runner");

    // Verify missing runner path fails explicitly when requested
    std::env::set_var("WRELA_WASMTIME_RUNNER", dir.join("does_not_exist"));
    let missing_err = run_calibration_with_options(
        &cases,
        &CostModel::throughput_x86(),
        7,
        CacheMode::Warm,
        CalibrationJit::Wasmtime,
        0,
        DEFAULT_IQR_CUTOFF_BPS,
    )
    .expect_err("missing WRELA_WASMTIME_RUNNER must fail explicitly");
    assert!(missing_err.to_string().contains("WRELA_WASMTIME_RUNNER"));

    match prev {
        Some(v) => std::env::set_var("WRELA_WASMTIME_RUNNER", v),
        None => std::env::remove_var("WRELA_WASMTIME_RUNNER"),
    }

    assert_eq!(report.backend, "wasmtime-cranelift");
    assert_eq!(report.total_parity_errors, 0);
    assert_eq!(report.entries.len(), 2);
    for e in &report.entries {
        assert!(
            e.iqr_ratio_bps <= DEFAULT_IQR_CUTOFF_BPS,
            "expected retry filtering to select clean IQR <= 500 bps, got {} bps",
            e.iqr_ratio_bps
        );
    }
    let calls: usize = fs::read_to_string(&count_file)
        .expect("read count")
        .trim()
        .parse()
        .expect("parse count");
    assert_eq!(
        calls, 2,
        "expected exactly 1 retry after noisy attempt 0, stopping immediately once clean"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn sixteen_cell_multi_silicon_aggregation_determinism_partial_noisy_goodhart_and_drift() {
    // 1. Full 16-cell green sweep -> deterministic alpha and snapshot_hash regardless of input order
    let reports_fwd = build_16_cell_green_reports(1.25); // max cell distortion = 1.5625 -> alpha = 0.2500 (2500 bps)
    assert_eq!(reports_fwd.len(), 16);
    let mut reports_rev = reports_fwd.clone();
    reports_rev.reverse();

    let m_fwd = CalibrationBandManifest::aggregate(
        &reports_fwd,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate 16 green cells fwd");
    let m_rev = CalibrationBandManifest::aggregate(
        &reports_rev,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate 16 green cells rev");

    assert_eq!(m_fwd.total_cells, 16);
    assert_eq!(m_fwd.distinct_valid_cell_count(), 16);
    assert_eq!(m_fwd.alpha_bps, 2_500);
    assert!(!m_fwd.has_goodhart_violation());
    assert_eq!(m_fwd.snapshot_hash, m_rev.snapshot_hash);
    assert_eq!(m_fwd.to_json(), m_rev.to_json());

    // 2. Partial cell failure: missing c4a-standard-4 (only 12 cells) and duplicate cell spoofing
    let missing_c4a: Vec<CalibrationReport> = reports_fwd
        .iter()
        .filter(|r| r.cpu != "c4a-standard-4")
        .cloned()
        .collect();
    assert_eq!(missing_c4a.len(), 12);
    let m_partial = CalibrationBandManifest::aggregate(
        &missing_c4a,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate partial");
    assert_eq!(m_partial.distinct_valid_cell_count(), 12);
    assert!(m_partial.distinct_valid_cell_count() < 16);

    let mut spoofed_16 = missing_c4a.clone();
    spoofed_16.extend(missing_c4a.iter().take(4).cloned());
    assert_eq!(spoofed_16.len(), 16);
    let m_spoofed = CalibrationBandManifest::aggregate(
        &spoofed_16,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate spoofed");
    assert_eq!(m_spoofed.total_cells, 16);
    assert_eq!(
        m_spoofed.distinct_valid_cell_count(),
        12,
        "duplicate cell keys must not satisfy distinct 16-cell count"
    );

    // 3. Noisy cell rejection (IQR > 5%): noisy pairs discarded while clean cells compute exact alpha
    let mut with_noisy = reports_fwd.clone();
    with_noisy[5].entries.push(mk_entry(
        "seats_noisy_blip",
        "seats",
        500,
        vec![1.0, 2.0, 4.0, 10.0, 18.0, 22.0, 28.0, 30.0, 35.0],
    ));
    let m_noisy = CalibrationBandManifest::aggregate(
        &with_noisy,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate with noisy entry");
    assert_eq!(m_noisy.discarded_noisy_pairs, 2);
    assert_eq!(m_noisy.alpha_bps, 2_500);
    assert_eq!(m_noisy.distinct_valid_cell_count(), 16);

    // 4. Goodhart regression violation (> 50% predicted gain, actual regression on n1-standard-4 cold_flush)
    let mut with_goodhart = reports_fwd.clone();
    let n1_cold = with_goodhart
        .iter_mut()
        .find(|r| {
            r.cpu == "n1-standard-4"
                && r.backend == "node-v8-wasm-jit"
                && r.cache_mode == CacheMode::ColdFlush
        })
        .expect("find n1 cold_flush cell");
    n1_cold.entries.push(mk_entry("gh_base", "goodhart_fam", 1_000, vec![10.0; 9]));
    n1_cold
        .entries
        .push(mk_entry("gh_cand_cache_blowup", "goodhart_fam", 400, vec![14.5; 9]));
    let m_gh = CalibrationBandManifest::aggregate(
        &with_goodhart,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate goodhart");
    assert!(m_gh.has_goodhart_violation());
    assert_eq!(m_gh.goodhart_violations.len(), 1);
    let v = &m_gh.goodhart_violations[0];
    assert_eq!(v.cpu, "n1-standard-4");
    assert_eq!(v.cache_mode, CacheMode::ColdFlush);
    assert_eq!(v.candidate_name, "gh_cand_cache_blowup");

    // 5. Drift gating: within threshold vs exceeding threshold
    let reports_small_shift = build_16_cell_green_reports(1.26); // alpha = 2600 bps (delta = 100 <= 250)
    let m_small = CalibrationBandManifest::aggregate(
        &reports_small_shift,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate small shift");
    let d_small = m_small.compare_drift(&m_fwd, 250);
    assert!(!d_small.drifted, "delta 100 bps must be within 250 bps tolerance");
    assert_eq!(d_small.alpha_delta_bps, 100);
    assert!(d_small.format_line().contains("DRIFT_STATUS drifted=false"));

    let reports_large_shift = build_16_cell_green_reports(1.375); // 11/8 exact binary: alpha = 3750 bps (delta = 1250 > 250), 5.0 * 1.890625 = 9.453ms < 10.0ms
    let m_large = CalibrationBandManifest::aggregate(
        &reports_large_shift,
        DEFAULT_IQR_CUTOFF_BPS,
        DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
    )
    .expect("aggregate large shift");
    assert!(!m_large.has_goodhart_violation());
    let d_large = m_large.compare_drift(&m_fwd, 250);
    assert!(d_large.drifted, "delta 1250 bps must exceed 250 bps tolerance");
    assert_eq!(d_large.alpha_delta_bps, 1_250);
    assert!(d_large.format_line().contains("DRIFT_STATUS drifted=true"));

    // Verify docs/tcb.md documents PR-33 offline boundary
    let tcb_md = fs::read_to_string(Path::new(&repo_root()).join("docs/tcb.md")).expect("read tcb.md");
    assert!(tcb_md.contains("PR-33"));
    assert!(tcb_md.contains("Workload Identity Federation"));
    assert!(tcb_md.contains("c4a-standard-4"));
}
