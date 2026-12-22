#![forbid(unsafe_code)]

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

use archive_provers::holes::{extract_goals, mk_curried_imp, stitch_draft, HType, HTerm};
use archive_provers::proof_sketch::{
    compile_sketch, parse_sketch_dsl, parse_sketch_json, print_sketch_dsl, LemmaOracle, MatchKind,
    OracleHit, ProofSketch, SketchCtx, SketchFormat, SketchJust, SketchStep,
};
use holw_sdk::v2::{encode_holb_v2, hash_v2_thm, V2ProofOp, V2Record, V2Term, V2Type};

fn resolve_holw_seed() -> PathBuf {
    if let Ok(explicit) = std::env::var("HOLW_SEED_BIN") {
        if !explicit.is_empty() {
            return PathBuf::from(explicit);
        }
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf();
    let bin = root.join("core/seed/build/holw-seed");
    if !bin.is_file() {
        let st = Command::new("make")
            .args(["-s", "-C"])
            .arg(root.join("core/seed"))
            .status()
            .expect("make core/seed");
        assert!(st.success(), "make -C core/seed failed");
    }
    bin
}

fn seed_admit_sequence(blobs: &[&[u8]]) -> Vec<(i32, Option<[u8; 128]>)> {
    let bin = resolve_holw_seed();
    let mut child = Command::new(&bin)
        .arg("serve")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn holw-seed");
    let mut stdin = child.stdin.take().expect("stdin");
    let mut stdout = child.stdout.take().expect("stdout");

    let mut results = Vec::with_capacity(blobs.len());
    for blob in blobs {
        let mut hdr = [0u8; 8];
        hdr[0] = 1; // CMD_ADMIT_HOLB
        hdr[4..8].copy_from_slice(&(blob.len() as u32).to_le_bytes());
        stdin.write_all(&hdr).expect("write hdr");
        stdin.write_all(blob).expect("write blob");
        stdin.flush().expect("flush");

        let mut rhdr = [0u8; 8];
        stdout.read_exact(&mut rhdr).expect("read resp hdr");
        let status = u32::from_le_bytes([rhdr[0], rhdr[1], rhdr[2], rhdr[3]]) as i32;
        let rlen = u32::from_le_bytes([rhdr[4], rhdr[5], rhdr[6], rhdr[7]]) as usize;
        let mut resp = vec![0u8; rlen];
        if rlen > 0 {
            stdout.read_exact(&mut resp).expect("read resp");
        }
        if status == 0 && resp.len() >= 128 {
            let mut d = [0u8; 128];
            d.copy_from_slice(&resp[..128]);
            results.push((0, Some(d)));
        } else {
            results.push((status, None));
        }
    }
    let _ = stdin.write_all(&[0u8; 8]);
    let _ = stdin.flush();
    drop(stdin);
    let _ = child.wait();
    results
}

struct MockOracle {
    hits: Vec<OracleHit>,
}

impl LemmaOracle for MockOracle {
    fn lookup(&self, _goal: &HTerm, limit: usize) -> Vec<OracleHit> {
        self.hits.iter().take(limit).cloned().collect()
    }
}

#[test]
fn sketch_dsl_roundtrip_and_unsupported_steps_rejected() {
    let b = HType::bool_ty();
    let x = HTerm::FVar(0, b.clone());
    let y = HTerm::FVar(1, b.clone());
    let eq_xy = HTerm::eq_typed(b.clone(), x.clone(), y.clone());
    let eq_yx = HTerm::eq_typed(b, y, x);

    let sketch = ProofSketch {
        schema_version: 1,
        name: "sym_example".to_string(),
        assumptions: vec![("h1".to_string(), eq_xy)],
        goal: eq_yx,
        body: SketchStep::Exact(SketchJust::Sym(Box::new(SketchJust::Hyp("h1".to_string())))),
    };
    let dsl = print_sketch_dsl(&sketch);
    let parsed = parse_sketch_dsl(&dsl).expect("parse printed DSL");
    assert_eq!(parsed, sketch);

    // Cases / Induct MUST be rejected with E_UNSUPPORTED_STEP in both DSL and JSON!
    let cases_dsl = "sketch bad { goal (app (app (const 0x00000000 bool) (fvar 0 bool)) (fvar 0 bool)); cases h; }";
    let err1 = parse_sketch_dsl(cases_dsl).expect_err("cases rejected");
    assert_eq!(err1.code, "E_UNSUPPORTED_STEP");

    let induct_json = r#"{"schema_version":1,"name":"bad","assumptions":[],"goal":"(app (app (const 0x00000000 bool) (fvar 0 bool)) (fvar 0 bool))","body":{"kind":"Induct"}}"#;
    let err2 = parse_sketch_json(induct_json).expect_err("induct rejected");
    assert_eq!(err2.code, "E_UNSUPPORTED_STEP");
}

#[test]
fn sketch_discharges_assumptions_and_verifies_in_seed() {
    let b = HType::bool_ty();
    let x = HTerm::FVar(1, b.clone());
    let y = HTerm::FVar(2, b.clone());
    let z = HTerm::FVar(3, b.clone());
    let p = HTerm::eq_typed(b.clone(), x.clone(), y.clone());
    let q = HTerm::eq_typed(b.clone(), y.clone(), z.clone());
    let xz = HTerm::eq_typed(b, x.clone(), z.clone());

    let sketch = ProofSketch {
        schema_version: 1,
        name: "trans_calc".to_string(),
        assumptions: vec![("hp".to_string(), p.clone()), ("hq".to_string(), q.clone())],
        goal: xz.clone(),
        body: SketchStep::Calc {
            start: x,
            steps: vec![
                (y, SketchJust::Hyp("hp".to_string())),
                (z, SketchJust::Hyp("hq".to_string())),
            ],
        },
    };
    let ctx = SketchCtx::new();
    let out = compile_sketch(&sketch, &ctx, None).expect("compile calc sketch");
    assert_eq!(out.format, SketchFormat::Holb);
    assert_eq!(out.hole_count, 0);
    assert_eq!(out.concl, mk_curried_imp(&[p, q], xz));

    // Verify LIVE in core/seed/!
    let res = seed_admit_sequence(&[&out.bytes]);
    assert_eq!(res[0].0, 0, "compiled sketch must verify in core/seed");
    assert_eq!(res[0].1, Some(hash_v2_thm(&out.concl).expect("hash").0));
}

#[test]
fn sketch_auto_match_requires_oracle_and_uses_injected_oracle() {
    let b = HType::bool_ty();
    let x = HTerm::FVar(5, b.clone());
    let eq_xx = HTerm::eq_typed(b.clone(), x.clone(), x.clone());

    // Build a polymorphic refl theorem: `(fvar 0 '0) = (fvar 0 '0)`
    let poly_t = V2Term::FVar(0, V2Type::Var(0));
    let poly_concl = V2Term::eq_typed(V2Type::Var(0), poly_t.clone(), poly_t);
    let poly_holb = encode_holb_v2(&holw_sdk::v2::V2Holb {
        records: vec![
            V2Record::TyVar { var_id: 0 },
            V2Record::TmFVar { id: 0, ty_idx: 0 },
            V2Record::Op(V2ProofOp::Refl { term: 0 }),
        ],
    })
    .expect("encode poly refl");
    let poly_digest = hash_v2_thm(&poly_concl).expect("hash");

    let mut ctx = SketchCtx::new();
    ctx.env.thms.insert(poly_digest.0, poly_concl);

    let sketch = ProofSketch {
        schema_version: 1,
        name: "auto_test".to_string(),
        assumptions: vec![],
        goal: eq_xx.clone(),
        body: SketchStep::Exact(SketchJust::AutoMatch),
    };

    // Without oracle -> E_NO_ORACLE!
    let err = compile_sketch(&sketch, &ctx, None).expect_err("no oracle must error");
    assert_eq!(err.code, "E_NO_ORACLE");

    // With oracle -> emits valid HOLB verified in core/seed!
    let oracle = MockOracle {
        hits: vec![OracleHit {
            thm: poly_digest.0,
            kind: MatchKind::Instance,
            inst_type: vec![(0, b.clone())],
            inst_term: vec![(0, b, x)],
            subgoals: vec![],
        }],
    };
    let out = compile_sketch(&sketch, &ctx, Some(&oracle)).expect("compile with oracle");
    assert_eq!(out.format, SketchFormat::Holb);

    let res = seed_admit_sequence(&[&poly_holb, &out.bytes]);
    assert_eq!(res[0].0, 0);
    assert_eq!(res[1].0, 0, "AutoMatch compiled proof must verify in core/seed");
    assert_eq!(res[1].1, Some(hash_v2_thm(&eq_xx).expect("hash").0));
}

#[test]
fn sketch_hole_emits_hld2_and_stitches_cleanly() {
    let b = HType::bool_ty();
    let x = HTerm::FVar(1, b.clone());
    let eq_xx = HTerm::eq_typed(b, x.clone(), x);
    let sketch = ProofSketch {
        schema_version: 1,
        name: "with_hole".to_string(),
        assumptions: vec![],
        goal: eq_xx.clone(),
        body: SketchStep::Hole {
            hole_id: 0,
            label: "fill_me".to_string(),
        },
    };
    let ctx = SketchCtx::new();
    let out = compile_sketch(&sketch, &ctx, None).expect("compile hole sketch");
    assert_eq!(out.format, SketchFormat::Hld2);
    assert_eq!(out.hole_count, 1);

    // core/seed/ rejects .hld2 at byte 0!
    let seed_rej = seed_admit_sequence(&[&out.bytes]);
    assert_eq!(seed_rej[0].0, -1);

    // Extract goals & stitch with a closed refl fragment
    let goals = extract_goals(&out.bytes, &ctx.env).expect("extract_goals");
    assert_eq!(goals.holes.len(), 1);
    let frag_sketch = ProofSketch {
        schema_version: 1,
        name: "frag".to_string(),
        assumptions: vec![],
        goal: eq_xx,
        body: SketchStep::Exact(SketchJust::Refl),
    };
    let frag = compile_sketch(&frag_sketch, &ctx, None).expect("compile frag");
    let stitched = stitch_draft(&out.bytes, &[(0, frag.bytes)], &ctx.env).expect("stitch");
    let seed_ok = seed_admit_sequence(&[&stitched.holb_bytes]);
    assert_eq!(seed_ok[0].0, 0, "stitched sketch must verify in core/seed");
}

#[test]
fn sketch_rewrite_beta_and_cong_verified_in_seed() {
    let b = HType::bool_ty();
    let f = HTerm::FVar(10, HType::fun_ty(b.clone(), b.clone()));
    let x = HTerm::FVar(1, b.clone());
    let y = HTerm::FVar(2, b.clone());
    let id_b = HTerm::abs(b.clone(), HTerm::BVar(0, b.clone()));
    let id_x = HTerm::app(id_b, x.clone());
    let fx = HTerm::app(f.clone(), x.clone());
    let fy = HTerm::app(f.clone(), y.clone());
    let fid_x = HTerm::app(f, id_x);

    // Assume h: x = y, prove f ((λz. z) x) = f y via calc:
    //   f ((λz. z) x) == f x   by rewrite([1], ltr, beta)
    //                 == f y   by cong(refl, hyp(h))
    let sketch = ProofSketch {
        schema_version: 1,
        name: "rewrite_beta_cong".to_string(),
        assumptions: vec![("h".to_string(), HTerm::eq_typed(b.clone(), x, y))],
        goal: HTerm::eq_typed(b, fid_x.clone(), fy.clone()),
        body: SketchStep::Calc {
            start: fid_x,
            steps: vec![
                (
                    fx,
                    SketchJust::Rewrite {
                        path: vec![1],
                        rtl: false,
                        eq: Box::new(SketchJust::Beta),
                    },
                ),
                (
                    fy,
                    SketchJust::Cong {
                        fun: Box::new(SketchJust::Refl),
                        arg: Box::new(SketchJust::Hyp("h".to_string())),
                    },
                ),
            ],
        },
    };
    let ctx = SketchCtx::new();
    let out = compile_sketch(&sketch, &ctx, None).expect("compile rewrite+beta+cong");
    let res = seed_admit_sequence(&[&out.bytes]);
    assert_eq!(res[0].0, 0, "rewrite+beta+cong sketch must verify in core/seed");
}

#[test]
fn perf_gate_20_step_calc_sketch_under_100ms() {
    // Build a 20-step calc chain: v0 == v1 == v2 == ... == v20 using assumptions h0..h19
    // (including reversed assumptions to exercise auto-SYM!)
    let b = HType::bool_ty();
    let mut assumptions = Vec::with_capacity(20);
    let mut steps = Vec::with_capacity(20);
    for i in 0..20u32 {
        let lhs = HTerm::FVar(i, b.clone());
        let rhs = HTerm::FVar(i + 1, b.clone());
        let eq = if i % 2 == 0 {
            HTerm::eq_typed(b.clone(), lhs, rhs.clone())
        } else {
            // Reversed orientation to test auto-SYM inside calc!
            HTerm::eq_typed(b.clone(), rhs.clone(), lhs)
        };
        let name = format!("h{i}");
        assumptions.push((name.clone(), eq));
        steps.push((rhs, SketchJust::Hyp(name)));
    }

    let sketch = ProofSketch {
        schema_version: 1,
        name: "calc_20_perf".to_string(),
        assumptions,
        goal: HTerm::eq_typed(b.clone(), HTerm::FVar(0, b.clone()), HTerm::FVar(20, b.clone())),
        body: SketchStep::Calc {
            start: HTerm::FVar(0, b),
            steps,
        },
    };
    let ctx = SketchCtx::new();

    let t0 = Instant::now();
    let out = compile_sketch(&sketch, &ctx, None).expect("compile 20-step calc");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    println!(
        "PERF_GATE_SKETCH: steps={} emitted_ops={} elapsed_ms={:.3}",
        out.steps_compiled, out.emitted_ops, elapsed_ms
    );

    assert_eq!(out.steps_compiled, 20);
    assert_eq!(out.format, SketchFormat::Holb);
    let res = seed_admit_sequence(&[&out.bytes]);
    assert_eq!(res[0].0, 0, "20-step calc proof must verify in core/seed");
    assert!(
        elapsed_ms <= 100.0,
        "sketch perf gate failed: {elapsed_ms:.3} ms > 100 ms"
    );
}
