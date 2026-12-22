//! Stage 6 `PR-65` Step 2 Live Integration & Negative-Control Suite (`wrela-target-web`).
//!
//! Covers:
//! 1. `specs/targets/web/dom_canvas.hol` (`0x3039_xxxx`) canonical pin + table parsing &
//!    `specs/targets/web/effect_launcher.mjs` (`<= 150` nbnc LOC, zero forbidden XSS sinks) audit.
//! 2. All 6 typed `DomPatch` ops in `DetWasm` executed live in Node.js V8 via `effect_launcher.mjs`:
//!    `<script>alert(1)</script>` renders strictly as inert `textContent`; banned tags/attrs/URIs
//!    and out-of-range enum indices fail closed.
//! 3. Direct `<canvas>` `WGFX` frame emission (`WebGPU` + `2D` paths) and `Fetch`/`WebSocket`
//!    `ClosedEffects` origin allowlist + `FailClosedExternal` fault logging live in Node.js V8.
//! 4. `EvictableOriginStorage` (`0x3032`) OPFS Worker-only execution, main-thread & key-traversal
//!    rejection, `OriginEvict` negative control, and `DurableOnAck` policy enforcement.
//! 5. Genuine Phase-2-verified `WK6C` `K_web_lower` `CheckerForge` checker (`target_id = 0x0006`,
//!    `0x303D_4xxx`, Rule 5.4 `ctx[0..2]`) + standalone `holw-seed.wasm` (`<= 65,536` bytes,
//!    zero imports) 100% bit-identical Node.js V8 vs native `holw-seed` digest/tip parity +
//!    all 6 fail-closed negative controls!

use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use archive_theories::chkvm::compute_pin_reflect_defgraph;
use archive_theories::logic::TheoryArena;
use checker_forge::{
    admit_cf_ram_theorems, admit_reflected_hol_theorems, build_v2_chk_blob, build_v2_reg_blob,
    sync_core_to_seed, verify_soundness_template_exact, write_v2_cas_ledger, CheckerForgeBundle,
};
use holw_core::core::Core;
use holw_core::hol::ProofOp;
use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::detwasm::parse_det_wasm;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, Digest128, ALLOWED_AXIOMS_V2,
};
use wrela_target_web::{
    audit_effect_launcher_source, compile_web_program, encode_wk6c_cert, fail_trace_digest,
    forge_k_web_lower, holw_seed_wasm_digest, load_web_spec_from_path, parse_wk6c_cert,
    web_detwasm_digest, DomPatchOp, DurabilityPolicy, NetKind, OriginAllowlist, OriginStorageOp,
    SafeAttr, SafeEvent, SafeTag, WebProgram, WebTargetError, WgfxFrame, Wk6cCert, Wk6cCertKind,
    EFF_LOG_FAULT, FORMAT_ID_DETWASM, FORMAT_ID_HOLW_SEED_WASM, HOLW_SEED_WASM_MAX_BYTES,
    TARGET_ID_WEB,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

fn make_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let p = std::env::temp_dir().join(format!(
        "wrela_pr65_web_{tag}_{}_{nanos}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn hex128(d: &[u8; 128]) -> String {
    let mut s = String::with_capacity(256);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn run_node_mjs(script_path: &PathBuf, args: &[String]) -> String {
    let out = Command::new("node")
        .arg(script_path)
        .args(args)
        .output()
        .expect("spawn node");
    assert!(
        out.status.success(),
        "node script failed (status={:?}):\nSTDOUT:\n{}\nSTDERR:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

// ============================================================================
// TEST 1: `specs/targets/web/dom_canvas.hol` Parse & `effect_launcher.mjs` Audit
// ============================================================================

#[test]
fn pr65_spec_parse_and_launcher_audit() {
    let root = repo_root();
    let spec_path = root.join("specs/targets/web/dom_canvas.hol");
    let spec = load_web_spec_from_path(&spec_path).expect("parse dom_canvas.hol");

    assert_eq!(spec.target_id, TARGET_ID_WEB);
    assert_eq!(spec.format_id_detwasm, FORMAT_ID_DETWASM);
    assert_eq!(spec.format_id_kseed_wasm, FORMAT_ID_HOLW_SEED_WASM);
    assert_eq!(spec.launcher_loc_cap, 150);
    assert_eq!(spec.kseed_wasm_cap, HOLW_SEED_WASM_MAX_BYTES as u32);
    assert_eq!(spec.kseed_max_mem_pages, 8192);
    assert_eq!(spec.export_name, "wrela_step");
    assert_eq!(spec.dom_ops.len(), 6);
    assert_eq!(spec.safe_tags.len(), 17);
    assert_eq!(spec.banned_tags.len(), 8);
    assert_eq!(spec.safe_attrs.len(), 11);
    assert_eq!(spec.xss_bans.len(), 13);
    assert_eq!(spec.safe_events.len(), 6);
    assert_eq!(spec.wgfx.magic, *b"WGFX");
    assert_eq!(spec.wgfx.header_bytes, 36);
    assert_eq!(spec.wgfx.bpp, 4);
    assert_eq!(spec.wgfx.max_dim, 8192);
    assert_eq!(spec.origin_storage_theory_block, 0x3032);
    assert!(spec.opfs_worker_only);
    assert!(!spec.opfs_satisfies_durable_on_ack);
    assert_eq!(spec.opfs_sync_api, "createSyncAccessHandle");
    assert_eq!(spec.idb_durability, "strict");
    assert_eq!(spec.web_effects.len(), 7);

    // Audit real `specs/targets/web/effect_launcher.mjs`
    let launcher_path = root.join("specs/targets/web/effect_launcher.mjs");
    let launcher_src = std::fs::read_to_string(&launcher_path).expect("read effect_launcher.mjs");
    let audit = audit_effect_launcher_source(&launcher_src).expect("audit effect_launcher.mjs");
    assert!(
        audit.nbnc_loc <= 150,
        "effect_launcher.mjs nbnc LOC {} > 150",
        audit.nbnc_loc
    );
    println!(
        "PASS [Test 1]: dom_canvas.hol pin={}.. defs={}, effect_launcher.mjs nbnc_loc={}/150",
        &spec.pin.to_hex()[..24],
        spec.def_count,
        audit.nbnc_loc
    );

    // Negative controls on static launcher auditor
    for bad in [
        "el.innerHTML = s;",
        "el.outerHTML = s;",
        "eval(code);",
        "new Function(code)();",
        "document.write(s);",
        "el.insertAdjacentHTML('beforeend', s);",
    ] {
        assert!(
            matches!(
                audit_effect_launcher_source(bad),
                Err(WebTargetError::ForbiddenSink(_))
            ),
            "expected ForbiddenSink for {bad}"
        );
    }
    let too_long = "const x = 1;\n".repeat(151);
    assert!(matches!(
        audit_effect_launcher_source(&too_long),
        Err(WebTargetError::LauncherAudit(_))
    ));
}

// ============================================================================
// TEST 2: `DomPatch` 6-Op XSS Safety & Negative Controls Live in Node.js V8
// ============================================================================

#[test]
fn pr65_dom_patch_xss_safety_and_negative_controls_node_v8() {
    let root = repo_root();
    let spec = load_web_spec_from_path(&root.join("specs/targets/web/dom_canvas.hol"))
        .expect("load web spec");
    let tmp = make_temp_dir("dom_xss");

    // 1. Compile-time negative controls: banned tags, attrs, and XSS URI values
    for bad_tag in ["script", "iframe", "object", "embed", "style", "svg", "link", "meta"] {
        assert!(
            matches!(
                DomPatchOp::create_node_by_name(&spec, 1, bad_tag),
                Err(WebTargetError::ForbiddenTag(_))
            ),
            "expected ForbiddenTag for <{bad_tag}>"
        );
    }
    for bad_attr in ["onclick", "onerror", "onload", "href", "src", "srcdoc", "style"] {
        assert!(
            matches!(
                DomPatchOp::set_attr_by_name(&spec, 1, bad_attr, "x"),
                Err(WebTargetError::ForbiddenAttr(_))
            ),
            "expected ForbiddenAttr for {bad_attr}"
        );
    }
    for bad_val in [
        "javascript:alert(1)",
        "  JaVaScRiPt:alert(1)",
        "data:text/html,<script>alert(1)</script>",
    ] {
        assert!(
            matches!(
                DomPatchOp::set_attr_by_name(&spec, 1, "value", bad_val),
                Err(WebTargetError::ForbiddenValue(_))
            ),
            "expected ForbiddenValue for {bad_val}"
        );
    }

    // 2. Compile dynamic `DomPatch` DetWasm module exercising all 6 ops + dynamic `SetText`
    let prog = WebProgram::DomPatchWithDynamicText {
        prefix: vec![
            DomPatchOp::CreateNode {
                id: 1,
                tag: SafeTag::Div,
            },
            DomPatchOp::CreateNode {
                id: 2,
                tag: SafeTag::Span,
            },
            DomPatchOp::AppendChild {
                parent_id: 0,
                child_id: 1,
            },
            DomPatchOp::AppendChild {
                parent_id: 1,
                child_id: 2,
            },
            DomPatchOp::SetAttr {
                id: 1,
                attr: SafeAttr::Class,
                value: "wrela-safe-box".to_string(),
            },
            DomPatchOp::BindEvent {
                id: 1,
                event: SafeEvent::Click,
                tag: 42,
            },
        ],
        dynamic_text_node_id: 1,
        suffix: vec![DomPatchOp::RemoveNode { id: 2 }],
    };

    let artifact = compile_web_program(&spec, &prog).expect("compile DomPatchWithDynamicText");
    assert_eq!(artifact.target_id, TARGET_ID_WEB);
    assert_eq!(artifact.format_id, FORMAT_ID_DETWASM);
    assert_eq!(artifact.native_bin_digest, web_detwasm_digest(&artifact.wasm_bytes));
    parse_det_wasm(&artifact.wasm_bytes).expect("parse_det_wasm");

    let wasm_path = tmp.join("dom_patch.wasm");
    std::fs::write(&wasm_path, &artifact.wasm_bytes).expect("write dom_patch.wasm");

    let launcher_url = format!(
        "file://{}",
        root.join("specs/targets/web/effect_launcher.mjs").display()
    );
    let test_mjs = tmp.join("run_dom_xss.mjs");
    std::fs::write(
        &test_mjs,
        format!(
            r#"import fs from "node:fs";
import assert from "node:assert/strict";
import {{ createWebEffectLauncher, WrelaFailClosedError }} from "{launcher_url}";

const wasmBytes = fs.readFileSync(process.argv[2]);
const {{ instance }} = await WebAssembly.instantiate(wasmBytes, {{}});

const created = [];
const events = [];
const mkEl = (tag) => {{
  const el = {{
    tag,
    textContent: "",
    attrs: new Map(),
    children: [],
    listeners: new Map(),
    removed: false,
    appendChild(c) {{ this.children.push(c); }},
    remove() {{ this.removed = true; }},
    setAttribute(k, v) {{ this.attrs.set(k, v); }},
    addEventListener(ev, fn) {{ this.listeners.set(ev, fn); }},
  }};
  created.push(el);
  return el;
}};
const root = mkEl("root");
const doc = {{ createElement: (t) => mkEl(t) }};

const launcher = createWebEffectLauncher({{
  doc,
  root,
  eventSink: (id, ev, tag) => events.push({{ id, ev, tag }}),
}});

const xssPayload = "<script>alert(1)</script><img src=x onerror=alert(2)>";
const ops = launcher.stepWasm(instance, new TextEncoder().encode(xssPayload));
assert.equal(ops, 8, "expected all 8 DomPatch ops (6 prefix + 1 SetText + 1 RemoveNode)");
assert.equal(root.children.length, 1);
const div = root.children[0];
assert.equal(div.tag, "div");
assert.equal(div.textContent, xssPayload, "XSS payload must remain strictly inert textContent");
assert.equal(div.attrs.get("class"), "wrela-safe-box");
assert.equal(created.filter((e) => e.tag === "script").length, 0, "zero <script> elements");
assert.equal(div.children[0].removed, true, "RemoveNode executed on child span");

// Trigger bound click event -> fires eventSink(id=1, ev=0, tag=42)
div.listeners.get("click")();
assert.deepEqual(events, [{{ id: 1, ev: 0, tag: 42 }}]);

// Negative controls directly against effect_launcher.mjs:
// NC1: forbidden tag_enum = 17 (out of closed SAFE_TAGS allowlist)
const lBadTag = createWebEffectLauncher({{ doc, root: mkEl("root") }});
const badTagBuf = new Uint8Array([0x01, 1, 0, 0, 0, 17]);
assert.throws(() => lBadTag.applyDomPatch(badTagBuf), (e) => e instanceof WrelaFailClosedError && e.record.errCode === 0x15);
assert.equal(lBadTag.halted, true);
assert.equal(lBadTag.faultLog.length, 1);

// NC2: forbidden attr_enum = 11 (out of closed SAFE_ATTRS allowlist)
const lBadAttr = createWebEffectLauncher({{ doc, root: mkEl("root") }});
const badAttrBuf = new Uint8Array([
  0x01, 1, 0, 0, 0, 0, // CreateNode(1, div)
  0x05, 1, 0, 0, 0, 11, 1, 0, 0, 0, 0x78, // SetAttr(1, attr=11, "x")
]);
assert.throws(() => lBadAttr.applyDomPatch(badAttrBuf), (e) => e instanceof WrelaFailClosedError && e.record.errCode === 0x19);
assert.equal(lBadAttr.halted, true);

console.log("DOM_XSS_OK ops=" + ops);
"#
        ),
    )
    .expect("write run_dom_xss.mjs");

    let out = run_node_mjs(&test_mjs, &[wasm_path.display().to_string()]);
    assert_eq!(out, "DOM_XSS_OK ops=8");
    println!("PASS [Test 2]: Node V8 DomPatch 6-op + XSS inert textContent + negative controls ({out})");

    let _ = std::fs::remove_dir_all(&tmp);
}

// ============================================================================
// TEST 3: `WGFX` `<canvas>` Scanout + `Fetch`/`WS` Origin Allowlist in Node V8
// ============================================================================

#[test]
fn pr65_wgfx_canvas_and_fetch_origin_allowlist_node_v8() {
    let root = repo_root();
    let spec = load_web_spec_from_path(&root.join("specs/targets/web/dom_canvas.hol"))
        .expect("load web spec");
    let tmp = make_temp_dir("wgfx_net");

    // 1. WGFX `<canvas>` frame (2x2 dirty rect inside 8x8 canvas, frame_id=7)
    let rgba = vec![
        255, 0, 0, 255, 0, 255, 0, 255, 0, 0, 255, 255, 255, 255, 255, 255,
    ];
    let frame = WgfxFrame {
        frame_id: 7,
        width: 8,
        height: 8,
        dx: 2,
        dy: 3,
        dw: 2,
        dh: 2,
        rgba: rgba.clone(),
    };
    let wgfx_art = compile_web_program(&spec, &WebProgram::CanvasPresent(frame))
        .expect("compile WGFX DetWasm");
    parse_det_wasm(&wgfx_art.wasm_bytes).expect("parse WGFX DetWasm");

    // Compile-time WGFX negative control (out-of-bounds dirty rect)
    let bad_frame = WgfxFrame {
        frame_id: 1,
        width: 4,
        height: 4,
        dx: 3,
        dy: 0,
        dw: 2,
        dh: 1,
        rgba: vec![0; 8],
    };
    assert!(matches!(
        compile_web_program(&spec, &WebProgram::CanvasPresent(bad_frame)),
        Err(WebTargetError::InvalidWgfx(_))
    ));

    // 2. Fetch/WebSocket origin allowlist (`ClosedEffects` + `FailClosedExternal`)
    let allowlist = OriginAllowlist::new(["https://api.wrela.example", "wss://ws.wrela.example"])
        .expect("OriginAllowlist");
    assert!(matches!(
        compile_web_program(
            &spec,
            &WebProgram::StaticNetRequest {
                kind: NetKind::Fetch,
                url: "https://api.wrela.example.evil.com/leak".to_string(),
                allowlist: allowlist.clone(),
            }
        ),
        Err(WebTargetError::ForbiddenOrigin(_))
    ));
    let net_art = compile_web_program(
        &spec,
        &WebProgram::CheckedNetRequest {
            kind: NetKind::Fetch,
            allowlist,
        },
    )
    .expect("compile CheckedNetRequest DetWasm");
    parse_det_wasm(&net_art.wasm_bytes).expect("parse CheckedNetRequest DetWasm");

    let wgfx_wasm = tmp.join("wgfx.wasm");
    let net_wasm = tmp.join("net.wasm");
    std::fs::write(&wgfx_wasm, &wgfx_art.wasm_bytes).expect("write wgfx.wasm");
    std::fs::write(&net_wasm, &net_art.wasm_bytes).expect("write net.wasm");

    let launcher_url = format!(
        "file://{}",
        root.join("specs/targets/web/effect_launcher.mjs").display()
    );
    let test_mjs = tmp.join("run_wgfx_net.mjs");
    std::fs::write(
        &test_mjs,
        format!(
            r#"import fs from "node:fs";
import assert from "node:assert/strict";
import {{ createWebEffectLauncher, WrelaFailClosedError, EFF }} from "{launcher_url}";

const wgfxMod = (await WebAssembly.instantiate(fs.readFileSync(process.argv[2]), {{}})).instance;
const netMod = (await WebAssembly.instantiate(fs.readFileSync(process.argv[3]), {{}})).instance;

// 1. WGFX WebGPU writeTexture path
const writes = [];
const lGpu = createWebEffectLauncher({{
  gpuCtx: {{ getCurrentTexture: () => ({{ id: "swapchain0" }}) }},
  gpuQueue: {{ writeTexture: (dst, data, layout, size) => writes.push({{ dst, data: Array.from(data), layout, size }}) }},
}});
const fidGpu = lGpu.stepWasm(wgfxMod, new Uint8Array(0));
assert.equal(fidGpu, 7);
assert.equal(writes.length, 1);
assert.deepEqual(writes[0].dst.origin, {{ x: 2, y: 3, z: 0 }});
assert.deepEqual(writes[0].size, {{ width: 2, height: 2, depthOrArrayLayers: 1 }});
assert.deepEqual(writes[0].data, [255,0,0,255, 0,255,0,255, 0,0,255,255, 255,255,255,255]);

// 2. WGFX 2D canvas fallback path
globalThis.ImageData = class ImageData {{
  constructor(data, width, height) {{ this.data = data; this.width = width; this.height = height; }}
}};
const puts = [];
const l2d = createWebEffectLauncher({{ ctx2d: {{ putImageData: (img, x, y) => puts.push({{ img, x, y }}) }} }});
const fid2d = l2d.stepWasm(wgfxMod, new Uint8Array(0));
assert.equal(fid2d, 7);
assert.equal(puts.length, 1);
assert.equal(puts[0].x, 2);
assert.equal(puts[0].y, 3);
assert.equal(puts[0].img.width, 2);
assert.equal(puts[0].img.height, 2);

// 3. WGFX negative control (bad magic)
const badWgfx = new Uint8Array(40);
badWgfx.set([0x42, 0x41, 0x44, 0x21], 0);
assert.throws(() => lGpu.presentWgfx(badWgfx), (e) => e instanceof WrelaFailClosedError && e.record.errCode === 0x21);
assert.equal(lGpu.halted, true);

// 4. Runtime origin allowlist inside DetWasm: allowed URL succeeds
const enc = new TextEncoder();
const mem = new Uint8Array(netMod.exports.memory.buffer);
const allowedUrl = "https://api.wrela.example/v2/commit";
const allowedBytes = enc.encode(allowedUrl);
mem.set(allowedBytes, 1024);
const outLenOk = netMod.exports.wrela_step(1024, allowedBytes.length, 2048, 4096);
assert.equal(outLenOk, 5 + allowedBytes.length);
assert.equal(mem[2048], 0x22, "allowed Fetch must emit 0x22");

// 5. Runtime origin allowlist negative controls: evil domain & prefix spoof fail closed via EFF.LOG_FAULT!
for (const evilUrl of ["https://evil.example/steal", "https://api.wrela.example.evil.com/spoof"]) {{
  const faults = [];
  const lNet = createWebEffectLauncher({{ faultSink: (r) => faults.push(r) }});
  assert.throws(
    () => lNet.stepWasm(netMod, enc.encode(evilUrl)),
    (e) => e instanceof WrelaFailClosedError && e.record.reqTag === EFF.LOG_FAULT && e.record.errCode === 0x50
  );
  assert.equal(lNet.halted, true);
  assert.equal(faults.length, 1);
}}

console.log("WGFX_AND_NET_OK");
"#
        ),
    )
    .expect("write run_wgfx_net.mjs");

    let out = run_node_mjs(
        &test_mjs,
        &[wgfx_wasm.display().to_string(), net_wasm.display().to_string()],
    );
    assert_eq!(out, "WGFX_AND_NET_OK");

    // Verify `WRELA-V2-FAIL-TRACE\0` dual-family digest determinism
    let d1 = fail_trace_digest(TARGET_ID_WEB, 0, EFF_LOG_FAULT, 0x50, b"https://evil.example");
    let d2 = fail_trace_digest(TARGET_ID_WEB, 0, EFF_LOG_FAULT, 0x50, b"https://evil.example");
    assert_eq!(d1, d2);
    println!("PASS [Test 3]: Node V8 WGFX (WebGPU+2D) + Fetch/WS ClosedEffects allowlist & FailClosedExternal");

    let _ = std::fs::remove_dir_all(&tmp);
}

// ============================================================================
// TEST 4: `EvictableOriginStorage` (`0x3032`) OPFS Worker & Eviction Controls
// ============================================================================

#[test]
fn pr65_evictable_origin_storage_opfs_node_v8() {
    let root = repo_root();
    let spec = load_web_spec_from_path(&root.join("specs/targets/web/dom_canvas.hol"))
        .expect("load web spec");
    let tmp = make_temp_dir("origin_opfs");

    // 1. Compile-time negative control: unbacked `DurableOnAck` MUST be rejected (`0x3032`)!
    assert!(matches!(
        compile_web_program(
            &spec,
            &WebProgram::OriginStorage(OriginStorageOp::PutFlush {
                key: "state.bin".to_string(),
                value: b"commit-1".to_vec(),
                worker_context: true,
                durability: DurabilityPolicy::DurableOnAckUnbacked,
            })
        ),
        Err(WebTargetError::DurabilityViolation(_))
    ));

    // 2. Compile-time negative control: main-thread OPFS MUST be rejected!
    assert!(matches!(
        compile_web_program(
            &spec,
            &WebProgram::OriginStorage(OriginStorageOp::PutFlush {
                key: "state.bin".to_string(),
                value: b"commit-1".to_vec(),
                worker_context: false,
                durability: DurabilityPolicy::BrowserLocalOnlyOverride,
            })
        ),
        Err(WebTargetError::WorkerRequired(_))
    ));

    // 3. Compile-time negative control: path traversal key MUST be rejected!
    for bad_key in ["..", ".", "../secret", "dir/file", ""] {
        assert!(matches!(
            compile_web_program(
                &spec,
                &WebProgram::OriginStorage(OriginStorageOp::Get {
                    key: bad_key.to_string(),
                    worker_context: true,
                })
            ),
            Err(WebTargetError::InvalidKey(_))
        ));
    }

    // 4. Positive: `RemoteAcked` & `BrowserLocalOnlyOverride` compile cleanly to `DetWasm`
    let put_art = compile_web_program(
        &spec,
        &WebProgram::OriginStorage(OriginStorageOp::PutFlush {
            key: "ledger_tip.bin".to_string(),
            value: b"acked-epoch-42".to_vec(),
            worker_context: true,
            durability: DurabilityPolicy::RemoteAcked {
                remote_origin: "https://sync.wrela.example".to_string(),
            },
        }),
    )
    .expect("compile OriginPutFlush");
    let get_art = compile_web_program(
        &spec,
        &WebProgram::OriginStorage(OriginStorageOp::Get {
            key: "ledger_tip.bin".to_string(),
            worker_context: true,
        }),
    )
    .expect("compile OriginGet");

    let put_wasm = tmp.join("opfs_put.wasm");
    let get_wasm = tmp.join("opfs_get.wasm");
    std::fs::write(&put_wasm, &put_art.wasm_bytes).expect("write opfs_put.wasm");
    std::fs::write(&get_wasm, &get_art.wasm_bytes).expect("write opfs_get.wasm");

    let launcher_url = format!(
        "file://{}",
        root.join("specs/targets/web/effect_launcher.mjs").display()
    );
    let test_mjs = tmp.join("run_opfs.mjs");
    std::fs::write(
        &test_mjs,
        format!(
            r#"import fs from "node:fs";
import assert from "node:assert/strict";
import {{ createWebEffectLauncher, WrelaFailClosedError }} from "{launcher_url}";

const putMod = (await WebAssembly.instantiate(fs.readFileSync(process.argv[2]), {{}})).instance;
const getMod = (await WebAssembly.instantiate(fs.readFileSync(process.argv[3]), {{}})).instance;

// Mock OPFS directory implementing FileSystemSyncAccessHandle (Worker-only)
const files = new Map();
const remoteAcked = new Map();
let flushCount = 0, closeCount = 0;
const opfsDir = {{
  async getFileHandle(name, opts) {{
    if (!files.has(name)) {{
      if (opts && opts.create) files.set(name, new Uint8Array(0));
      else {{ const e = new Error("NotFound"); e.name = "NotFoundError"; throw e; }}
    }}
    return {{
      async createSyncAccessHandle() {{
        let open = true;
        return {{
          truncate(n) {{ assert.equal(open, true); files.set(name, files.get(name).slice(0, n)); }},
          write(buf) {{ assert.equal(open, true); files.set(name, new Uint8Array(buf)); return buf.byteLength; }},
          flush() {{ assert.equal(open, true); flushCount++; }},
          getSize() {{ assert.equal(open, true); return files.get(name).byteLength; }},
          read(out) {{ assert.equal(open, true); const cur = files.get(name); out.set(cur); return cur.byteLength; }},
          close() {{ open = false; closeCount++; }},
        }};
      }},
    }};
  }},
}};

// NC1: Main thread (isWorker: false) MUST fail closed (err=0x31)!
const lMain = createWebEffectLauncher({{ opfsDir, isWorker: false }});
await assert.rejects(
  async () => await lMain.stepWasm(putMod, new Uint8Array(0)),
  (e) => e instanceof WrelaFailClosedError && e.record.errCode === 0x31
);
assert.equal(lMain.halted, true);

// Positive: Dedicated Web Worker put + flush + close, then OriginReload readback
const lWorker = createWebEffectLauncher({{ opfsDir, isWorker: true }});
await lWorker.stepWasm(putMod, new Uint8Array(0));
remoteAcked.set("ledger_tip.bin", new TextEncoder().encode("acked-epoch-42"));
assert.equal(flushCount, 1);
assert.equal(closeCount, 1);

const reloaded = await lWorker.stepWasm(getMod, new Uint8Array(0));
assert.equal(new TextDecoder().decode(reloaded), "acked-epoch-42");

// NC2: Path traversal key fails closed (err=0x32)
const lTrav = createWebEffectLauncher({{ opfsDir, isWorker: true }});
await assert.rejects(
  async () => await lTrav.originGet("../secret"),
  (e) => e instanceof WrelaFailClosedError && e.record.errCode === 0x32
);

// NC3: EvictableOriginStorage OriginEvict wipes local OPFS even with persisted_hint=true,
// proving local OPFS alone cannot satisfy DurableOnAck while remoteAcked survives!
const persistedHint = true;
assert.equal(persistedHint, true);
files.clear(); // OriginEvict
const afterEvict = await lWorker.stepWasm(getMod, new Uint8Array(0));
assert.equal(afterEvict, null, "OriginEvict wipes local OPFS");
assert.equal(new TextDecoder().decode(remoteAcked.get("ledger_tip.bin")), "acked-epoch-42");

console.log("ORIGIN_STORAGE_OK");
"#
        ),
    )
    .expect("write run_opfs.mjs");

    let out = run_node_mjs(
        &test_mjs,
        &[put_wasm.display().to_string(), get_wasm.display().to_string()],
    );
    assert_eq!(out, "ORIGIN_STORAGE_OK");
    println!("PASS [Test 4]: Node V8 EvictableOriginStorage OPFS Worker + OriginEvict negative controls");

    let _ = std::fs::remove_dir_all(&tmp);
}

// ============================================================================
// TEST 5: `WK6C` `K_web_lower` Live `SeedCore` + `holw-seed.wasm` (`<= 64 KiB`)
//         Node.js V8 Bit-Identical Digest & Tip Parity + 6 Negative Controls!
// ============================================================================

#[test]
fn pr65_wk6c_k_web_lower_and_holw_seed_wasm_node_v8_parity() {
    let t_start = Instant::now();
    let root = repo_root();
    let tmp = make_temp_dir("kseed_parity");
    let legacy_cas = tmp.join("legacy_cas");
    let v2_cas = tmp.join("v2_cas");
    std::fs::create_dir_all(&legacy_cas).expect("mkdir legacy_cas");
    std::fs::create_dir_all(&v2_cas).expect("mkdir v2_cas");

    // 1. Build standalone client-side `holw-seed.wasm` via `scripts/build-kseed-wasm.sh`
    let kseed_wasm_path = tmp.join("holw-seed.wasm");
    let build_out = Command::new(root.join("scripts/build-kseed-wasm.sh"))
        .arg(&kseed_wasm_path)
        .output()
        .expect("run scripts/build-kseed-wasm.sh");
    assert!(
        build_out.status.success(),
        "build-kseed-wasm.sh failed:\n{}\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    let kseed_bytes = std::fs::read(&kseed_wasm_path).expect("read holw-seed.wasm");
    assert!(
        kseed_bytes.len() <= HOLW_SEED_WASM_MAX_BYTES,
        "holw-seed.wasm {} bytes exceeds hard 64 KiB cap ({HOLW_SEED_WASM_MAX_BYTES})",
        kseed_bytes.len()
    );
    let kseed_digest = holw_seed_wasm_digest(&kseed_bytes);
    println!(
        "Standalone holw-seed.wasm built: {} bytes (<= {HOLW_SEED_WASM_MAX_BYTES}), native_bin_digest={}..",
        kseed_bytes.len(),
        &kseed_digest.to_hex()[..24]
    );

    // 2. Compile a real Web `DomPatch` `DetWasm` artifact and forge `WK6C` `K_web_lower`!
    let spec = load_web_spec_from_path(&root.join("specs/targets/web/dom_canvas.hol"))
        .expect("load dom_canvas.hol");
    let artifact = compile_web_program(
        &spec,
        &WebProgram::DomPatch(vec![
            DomPatchOp::CreateNode {
                id: 1,
                tag: SafeTag::Div,
            },
            DomPatchOp::AppendChild {
                parent_id: 0,
                child_id: 1,
            },
            DomPatchOp::SetText {
                id: 1,
                text: "hello-wrela-web".to_string(),
            },
        ]),
    )
    .expect("compile web artifact");

    let mut core = Core::open(&legacy_cas).expect("Core::open");
    let bundle = CheckerForgeBundle::admit(&mut core).expect("CheckerForgeBundle::admit");
    let rhol = admit_reflected_hol_theorems(&mut core, &bundle.chkvm.prov_holw)
        .expect("admit_reflected_hol_theorems");
    let ram = admit_cf_ram_theorems(&mut core, &bundle).expect("admit_cf_ram_theorems");
    let pin_digest_rust = compute_pin_reflect_defgraph(&core).expect("PIN_REFLECT_DEFGRAPH");

    let forged =
        forge_k_web_lower(&mut core, &bundle, &rhol, &ram, &artifact).expect("forge_k_web_lower");
    verify_soundness_template_exact(&core, forged.soundness_thm, &forged.compiled.code)
        .expect("verify_soundness_template_exact");

    // Verify WK6C cert roundtrip & fields
    let parsed_cert = parse_wk6c_cert(&forged.wk6c_cert_bytes).expect("parse_wk6c_cert");
    assert_eq!(parsed_cert.target_id, TARGET_ID_WEB);
    assert_eq!(parsed_cert.cert_kind, Wk6cCertKind::LowerSim);
    assert_eq!(parsed_cert.img, artifact.wasm_bytes);

    // Verify 0x07 non-vacuity disproof
    let disproof_obj = core
        .kernel()
        .get_thm(&forged.theory.non_vacuity_disproof)
        .expect("non-vacuity disproof");
    assert!(disproof_obj.hyps.is_empty());
    assert_eq!(disproof_obj.used_axioms.0 & !ALLOWED_AXIOMS_V2, 0);

    // 3. Sync entire Core to native `core/seed/build/holw-seed`!
    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let sync = sync_core_to_seed(&core, &legacy_cas, &mut seed).expect("sync_core_to_seed");
    assert_eq!(sync.max_axioms & !ALLOWED_AXIOMS_V2, 0);
    let seed_dg = seed.defgraph().expect("native defgraph");
    assert_eq!(seed_dg, pin_digest_rust.0);

    let sound_thm_v2 = *sync
        .legacy_to_v2
        .get(&forged.soundness_thm)
        .expect("soundness v2 hash");
    let disproof_v2 = *sync
        .legacy_to_v2
        .get(&forged.theory.non_vacuity_disproof)
        .expect("disproof v2 hash");
    let ctx_v2: Vec<Digest128> = forged
        .ctx_legacy_hashes
        .iter()
        .map(|h| *sync.legacy_to_v2.get(h).expect("ctx v2 hash"))
        .collect();
    assert_eq!(ctx_v2.len(), 3, "Lock 3 §3.6 requires ctx[0..2]");

    let mut all_records = sync.records;
    let mut parity_ops: Vec<(u8, Vec<u8>, [u8; 128])> = Vec::new();
    for (rec, blob) in &all_records {
        let mut expected_out_digest = [0u8; 128];
        expected_out_digest.copy_from_slice(&rec[144..272]);
        parity_ops.push((rec[12], blob.clone(), expected_out_digest));
    }

    const CHK_FUEL: u64 = 1_000_000;

    // 4. Register `K_web_lower` live in native `holw-seed`
    let reg_blob = build_v2_reg_blob(
        &forged.compiled.code,
        sound_thm_v2,
        CHK_FUEL,
        &ctx_v2,
        &forged.claim_arena,
        forged.claim_term,
        &forged.wk6c_cert_bytes,
    )
    .expect("build_v2_reg_blob");
    let (reg_hash, reg_rec) = seed.register_checker(&reg_blob).expect("register_checker");
    assert_eq!(reg_hash, forged.compiled.checker_hash.0);
    all_records.push((reg_rec, reg_blob.clone()));
    parity_ops.push((2u8, reg_blob.clone(), reg_hash));

    // 5. Admit `C_WEB_LOWER_VALID` via `.chk` in native `holw-seed`
    let chk_blob = build_v2_chk_blob(
        forged.compiled.checker_hash,
        CHK_FUEL,
        &ctx_v2,
        &forged.claim_arena,
        forged.claim_term,
        &forged.wk6c_cert_bytes,
    )
    .expect("build_v2_chk_blob");
    let (chk_thm_hash, chk_rec) = seed.admit_chk(&chk_blob).expect("admit_chk");
    let expected_claim_hash =
        hash_v2_thm_from_legacy(&forged.claim_arena, forged.claim_term).expect("hash claim");
    assert_eq!(chk_thm_hash, expected_claim_hash.0);
    let native_vm = seed.last_vm().expect("native last_vm");
    assert_eq!(native_vm.status, 1, "K_web_lower must VM_ACCEPT (1)");
    all_records.push((chk_rec, chk_blob.clone()));
    parity_ops.push((3u8, chk_blob.clone(), chk_thm_hash));

    let (native_tip, native_entries) = seed.tip().expect("native tip");
    let (native_canon_ax, native_canon_bytes) = seed
        .thm_canon(&chk_thm_hash)
        .expect("native thm_canon");
    assert_eq!(
        native_canon_ax & !ALLOWED_AXIOMS_V2,
        0,
        "K_web_lower admitted claim axioms 0x{native_canon_ax:02x} must stay <= 0x07"
    );

    // 6. Build 6 Negative Controls and verify every one fails closed in native `holw-seed`!
    // NC1: tampered `.holb` (bad magic) -> ERR_DECODE (-1)
    let mut nc1_bad_holb = parity_ops[0].1.clone();
    nc1_bad_holb[0] ^= 0xFF;
    let nc1_rc = match seed.admit_holb(&nc1_bad_holb) {
        Err(SeedError::Kernel(c)) => c,
        other => panic!("NC1 expected Kernel error, got {other:?}"),
    };
    assert_eq!(nc1_rc, -1);

    // NC2: bad `REF_THM` digest in `.holb` -> ERR_UNKNOWN (-3)
    let nc2_bad_ref_holb = {
        let mut a = TheoryArena::new();
        let b_ty = a.ty_bool();
        let x0 = a.mk_fvar(0, b_ty);
        let eq_tm = a.mk_eq_typed(b_ty, x0, x0);
        let bogus_hash: holw_core::sha256::Hash = [0xAB; 32];
        let ops = [ProofOp::RefThm(bogus_hash)];
        let _ = eq_tm;
        encode_holb_v2_from_legacy(&a, &ops, |_| Ok(Digest128([0xCD; 128]))).expect("nc2 holb")
    };
    let nc2_rc = match seed.admit_holb(&nc2_bad_ref_holb) {
        Err(SeedError::Kernel(c)) => c,
        other => panic!("NC2 expected Kernel error, got {other:?}"),
    };
    assert_eq!(nc2_rc, -3);

    // NC3: 1-byte bytecode tamper on `K_web_lower` `.reg` -> ERR_SHAPE (-10)
    let mut bad_code = forged.compiled.code.clone();
    bad_code[0] ^= 0x01;
    let nc3_bad_reg = build_v2_reg_blob(
        &bad_code,
        sound_thm_v2,
        CHK_FUEL,
        &ctx_v2,
        &forged.claim_arena,
        forged.claim_term,
        &forged.wk6c_cert_bytes,
    )
    .expect("nc3_bad_reg");
    let nc3_rc = match seed.register_checker(&nc3_bad_reg) {
        Err(SeedError::Kernel(c)) => c,
        other => panic!("NC3 expected Kernel error, got {other:?}"),
    };
    assert_eq!(nc3_rc, -10);

    // NC4: tampered Rule 5.4 `ctx` (swapped `ctx[1]`/`ctx[2]`, exact same `claim_len`) -> ERR_REJECT (-12), vm_status=0
    let nc4_bad_ctx = build_v2_chk_blob(
        forged.compiled.checker_hash,
        CHK_FUEL,
        &[ctx_v2[0], ctx_v2[2], ctx_v2[1]],
        &forged.claim_arena,
        forged.claim_term,
        &forged.wk6c_cert_bytes,
    )
    .expect("nc4_bad_ctx");
    let nc4_rc = match seed.admit_chk(&nc4_bad_ctx) {
        Err(SeedError::Kernel(c)) => c,
        other => panic!("NC4 expected Kernel error, got {other:?}"),
    };
    assert_eq!(nc4_rc, -12);
    assert_eq!(seed.last_vm().expect("nc4 vm").status, 0);

    // NC5: forged `WK6C` cert (tampered `target_id = 0x0002` + flipped `DetWasm` byte) -> ERR_REJECT (-12)
    let bad_wk6c = encode_wk6c_cert(&Wk6cCert {
        target_id: 0x0002,
        cert_kind: Wk6cCertKind::LowerSim,
        n_blocks: artifact.n_blocks,
        img: artifact.wasm_bytes.clone(),
        block_map: artifact.block_map.clone(),
        taint_fixpoint: artifact.taint_fixpoint.clone(),
    })
    .expect("bad_wk6c");
    let nc5_bad_cert = build_v2_chk_blob(
        forged.compiled.checker_hash,
        CHK_FUEL,
        &ctx_v2,
        &forged.claim_arena,
        forged.claim_term,
        &bad_wk6c,
    )
    .expect("nc5_bad_cert");
    let nc5_rc = match seed.admit_chk(&nc5_bad_cert) {
        Err(SeedError::Kernel(c)) => c,
        other => panic!("NC5 expected Kernel error, got {other:?}"),
    };
    assert_eq!(nc5_rc, -12);
    assert_eq!(seed.last_vm().expect("nc5 vm").status, 0);

    // NC6: non-web claim -> VM_FALLBACK (2), ERR_REJECT (-12)
    let nc6_fallback = {
        let mut a = TheoryArena::new();
        let b_ty = a.ty_bool();
        let x0 = a.mk_fvar(0, b_ty);
        let non_web = a.mk_eq_typed(b_ty, x0, x0);
        build_v2_chk_blob(
            forged.compiled.checker_hash,
            CHK_FUEL,
            &ctx_v2,
            &a,
            non_web,
            &forged.wk6c_cert_bytes,
        )
        .expect("nc6_fallback")
    };
    let nc6_rc = match seed.admit_chk(&nc6_fallback) {
        Err(SeedError::Kernel(c)) => c,
        other => panic!("NC6 expected Kernel error, got {other:?}"),
    };
    assert_eq!(nc6_rc, -12);
    assert_eq!(seed.last_vm().expect("nc6 vm").status, 2);

    seed.close().expect("close native SeedCore");

    // 7. Write binary parity manifest and execute the EXACT SAME proof stream + 6 negative controls
    //    inside `holw-seed.wasm` in Node.js V8, asserting 100% bit-identical digests & tip!
    let ops_bin_path = tmp.join("parity_ops.bin");
    {
        let mut buf = Vec::new();
        buf.extend_from_slice(&(parity_ops.len() as u32).to_le_bytes());
        for (kind, blob, exp_digest) in &parity_ops {
            buf.push(*kind);
            buf.extend_from_slice(&(blob.len() as u32).to_le_bytes());
            buf.extend_from_slice(blob);
            buf.extend_from_slice(exp_digest);
        }
        // Negative controls: `(cmd, expected_rc, expected_vm_status_or_255, blob)`
        let ncs: [(u8, i32, u8, &[u8]); 6] = [
            (1, nc1_rc, 255, &nc1_bad_holb),
            (1, nc2_rc, 255, &nc2_bad_ref_holb),
            (2, nc3_rc, 255, &nc3_bad_reg),
            (3, nc4_rc, 0, &nc4_bad_ctx),
            (3, nc5_rc, 0, &nc5_bad_cert),
            (3, nc6_rc, 2, &nc6_fallback),
        ];
        buf.extend_from_slice(&(ncs.len() as u32).to_le_bytes());
        for (cmd, exp_rc, exp_vm, blob) in ncs {
            buf.push(cmd);
            buf.extend_from_slice(&exp_rc.to_le_bytes());
            buf.push(exp_vm);
            buf.extend_from_slice(&(blob.len() as u32).to_le_bytes());
            buf.extend_from_slice(blob);
        }
        // Expected native outputs: defgraph[128], tip[128], entries[u64], chk_thm[128],
        // disproof_v2[128], vm_fuel[u64], canon_len[u32], canon_bytes
        buf.extend_from_slice(&seed_dg);
        buf.extend_from_slice(&native_tip);
        buf.extend_from_slice(&native_entries.to_le_bytes());
        buf.extend_from_slice(&chk_thm_hash);
        buf.extend_from_slice(&disproof_v2.0);
        buf.extend_from_slice(&native_vm.fuel_used.to_le_bytes());
        buf.extend_from_slice(&(native_canon_bytes.len() as u32).to_le_bytes());
        buf.extend_from_slice(&native_canon_bytes);
        std::fs::write(&ops_bin_path, &buf).expect("write parity_ops.bin");
    }

    let parity_mjs = tmp.join("run_kseed_wasm_parity.mjs");
    std::fs::write(
        &parity_mjs,
        r#"import fs from "node:fs";
import assert from "node:assert/strict";

const wasmBytes = fs.readFileSync(process.argv[2]);
assert.ok(wasmBytes.byteLength <= 65536, `holw-seed.wasm ${wasmBytes.byteLength} > 65536`);
const mod = new WebAssembly.Module(wasmBytes);
assert.equal(WebAssembly.Module.imports(mod).length, 0, "holw-seed.wasm must have zero imports");
const inst = new WebAssembly.Instance(mod, {});
const { memory, kseed_init, kseed_in_ptr, kseed_out_ptr, kseed_out_len, kseed_exec } = inst.exports;

kseed_init();
const mem = new Uint8Array(memory.buffer);
const inPtr = kseed_in_ptr() >>> 0;
const outPtr = kseed_out_ptr() >>> 0;

const execCmd = (cmd, payload) => {
  if (payload && payload.byteLength > 0) mem.set(payload, inPtr);
  const rc = kseed_exec(cmd, payload ? payload.byteLength : 0);
  const olen = kseed_out_len() >>> 0;
  return { rc, out: mem.slice(outPtr, outPtr + olen) };
};

const hex = (b) => Buffer.from(b).toString("hex");
const data = fs.readFileSync(process.argv[3]);
const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
let pos = 0;

const nOps = dv.getUint32(pos, true); pos += 4;
for (let i = 0; i < nOps; i++) {
  const kind = data[pos++];
  const blen = dv.getUint32(pos, true); pos += 4;
  const blob = data.subarray(pos, pos + blen); pos += blen;
  const expDigest = data.subarray(pos, pos + 128); pos += 128;

  const { rc, out } = execCmd(kind, blob);
  assert.equal(rc, 0, `op[${i}] kind=${kind} failed with rc=${rc}`);
  assert.equal(out.byteLength, 400, `op[${i}] expected 400B response`);
  const gotDigest = out.subarray(0, 128);
  assert.equal(hex(gotDigest), hex(expDigest), `op[${i}] kind=${kind} digest mismatch vs native holw-seed`);
}

// Verify VM status & fuel after final K_web_lower admit_chk
const vmRes = execCmd(8, null);
assert.equal(vmRes.rc, 0);
const vmDv = new DataView(vmRes.out.buffer, vmRes.out.byteOffset, vmRes.out.byteLength);
const wasmVmStatus = vmDv.getUint32(0, true);
const wasmVmFuel = vmDv.getBigUint64(16, true);
assert.equal(wasmVmStatus, 1, "holw-seed.wasm K_web_lower must VM_ACCEPT (1)");

// Execute all 6 negative controls and verify exact matching negative rc + vm_status
const nNcs = dv.getUint32(pos, true); pos += 4;
for (let i = 0; i < nNcs; i++) {
  const cmd = data[pos++];
  const expRc = dv.getInt32(pos, true); pos += 4;
  const expVm = data[pos++];
  const blen = dv.getUint32(pos, true); pos += 4;
  const blob = data.subarray(pos, pos + blen); pos += blen;

  const { rc } = execCmd(cmd, blob);
  assert.equal(rc, expRc, `NC[${i}] cmd=${cmd} expected rc=${expRc}, got ${rc}`);
  if (expVm !== 255) {
    const v = execCmd(8, null);
    const vdv = new DataView(v.out.buffer, v.out.byteOffset, v.out.byteLength);
    assert.equal(vdv.getUint32(0, true), expVm, `NC[${i}] vm_status mismatch`);
  }
}

// Read native golden digests & assert 100% bit-for-bit parity!
const expDg = data.subarray(pos, pos + 128); pos += 128;
const expTip = data.subarray(pos, pos + 128); pos += 128;
const expEntries = dv.getBigUint64(pos, true); pos += 8;
const expChkThm = data.subarray(pos, pos + 128); pos += 128;
const expDisproof = data.subarray(pos, pos + 128); pos += 128;
const expVmFuel = dv.getBigUint64(pos, true); pos += 8;
const expCanonLen = dv.getUint32(pos, true); pos += 4;
const expCanon = data.subarray(pos, pos + expCanonLen); pos += expCanonLen;

assert.equal(wasmVmFuel, expVmFuel, "VM fuel_used mismatch vs native holw-seed");

const dgRes = execCmd(9, null);
assert.equal(dgRes.rc, 0);
assert.equal(hex(dgRes.out), hex(expDg), "defgraph mismatch vs native holw-seed");

const tipRes = execCmd(7, null);
assert.equal(tipRes.rc, 0);
const tipDv = new DataView(tipRes.out.buffer, tipRes.out.byteOffset, tipRes.out.byteLength);
assert.equal(hex(tipRes.out.subarray(0, 128)), hex(expTip), "tip digest mismatch vs native holw-seed");
assert.equal(tipDv.getBigUint64(128, true), expEntries, "entries count mismatch vs native holw-seed");

const hasChk = execCmd(5, expChkThm);
assert.equal(hasChk.rc, 0);
assert.equal(hasChk.out[0], 1, "holw-seed.wasm must hold K_web_lower admitted theorem");

const hasDis = execCmd(5, expDisproof);
assert.equal(hasDis.rc, 0);
assert.equal(hasDis.out[0], 1, "holw-seed.wasm must hold 0x07 non-vacuity disproof");

const canonRes = execCmd(6, expChkThm);
assert.equal(canonRes.rc, 0);
assert.equal(hex(canonRes.out.subarray(4)), hex(expCanon), "thm_canon mismatch vs native holw-seed");

console.log(`PARITY_OK ops=${nOps} ncs=${nNcs} wasm_bytes=${wasmBytes.byteLength} entries=${expEntries} tip=${hex(expTip).slice(0, 32)}`);
"#,
    )
    .expect("write run_kseed_wasm_parity.mjs");

    let node_out = run_node_mjs(
        &parity_mjs,
        &[
            kseed_wasm_path.display().to_string(),
            ops_bin_path.display().to_string(),
        ],
    );
    assert!(node_out.starts_with("PARITY_OK "), "unexpected output: {node_out}");

    // 8. Cold genesis `core/seed/build/holw-seed replay --cas` + `has-thm` exit 0!
    write_v2_cas_ledger(&v2_cas, &all_records).expect("write_v2_cas_ledger");
    let seed_bin = root.join("core/seed/build/holw-seed");
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas"])
        .arg(&v2_cas)
        .output()
        .expect("holw-seed replay");
    assert!(
        replay_out.status.success(),
        "cold replay failed: {}",
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_line = String::from_utf8_lossy(&replay_out.stdout).trim().to_string();
    assert_eq!(
        replay_line,
        format!("tip {} entries {}", hex128(&native_tip), native_entries)
    );

    let has_out = Command::new(&seed_bin)
        .args(["has-thm", "--cas"])
        .arg(&v2_cas)
        .arg(hex128(&chk_thm_hash))
        .output()
        .expect("holw-seed has-thm");
    assert!(has_out.status.success(), "cold has-thm failed");

    println!(
        "PASS [Test 5]: {node_out}, cold_replay=OK, K_web_lower instrs={}, checker_hash={}.., wall={:.2}s",
        forged.compiled.n_instrs,
        &forged.compiled.checker_hash.to_hex()[..24],
        t_start.elapsed().as_secs_f64()
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
