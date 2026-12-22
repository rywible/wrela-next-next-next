#![forbid(unsafe_code)]

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

use archive_provers::holes::{
    decode_hld2, encode_hld2, extract_goals, mk_curried_imp, stitch_draft, HType, HTerm,
    Hld2Draft, Hld2Record, HoleEnv, V2PoolEmitter,
};
use holw_sdk::v2::{encode_holb_v2, hash_v2_thm, V2ProofOp, V2Record};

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

/// Live IPC call to `holw-seed serve` CMD_ADMIT_HOLB (1); returns `(status, opt_thm_digest)`.
fn seed_admit_holb(blob: &[u8]) -> (i32, Option<[u8; 128]>) {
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
    // CMD_QUIT
    let _ = stdin.write_all(&[0u8; 8]);
    let _ = stdin.flush();
    drop(stdin);
    let _ = child.wait();

    if status == 0 && resp.len() >= 128 {
        let mut d = [0u8; 128];
        d.copy_from_slice(&resp[..128]);
        (0, Some(d))
    } else {
        (status, None)
    }
}

fn build_closed_eq_frag(lhs: &HTerm, rhs: &HTerm, hyps: &[HTerm]) -> Vec<u8> {
    // Only works when lhs == rhs (proven via REFL, then discharged with hyps).
    assert_eq!(lhs, rhs);
    let mut em = V2PoolEmitter::new();
    let t_idx = em.emit_term(lhs);
    let mut cur_s = em.push_op(V2ProofOp::Refl { term: t_idx });
    let mut cur_c = HTerm::eq_typed(HType::bool_ty(), lhs.clone(), rhs.clone());
    for (fresh, h) in (50_000u32..).zip(hyps.iter().rev()) {
        cur_s = em.emit_disch(h, &cur_c, cur_s, fresh);
        cur_c = archive_provers::holes::mk_imp(h.clone(), cur_c);
    }
    let _ = cur_s;
    encode_holb_v2(&em.into_holb()).expect("encode frag")
}

#[test]
fn hld2_roundtrip_and_core_seed_rejects_at_byte_zero() {
    let x = HTerm::FVar(0, HType::bool_ty());
    let eq_xx = HTerm::eq_typed(HType::bool_ty(), x.clone(), x.clone());
    let mut em = V2PoolEmitter::new();
    let concl_idx = em.emit_term(&eq_xx);
    let mut recs: Vec<Hld2Record> = em
        .into_holb()
        .records
        .into_iter()
        .map(Hld2Record::V2)
        .collect();
    recs.push(Hld2Record::Hole {
        hole_id: 0,
        hyps: Vec::new(),
        concl: concl_idx,
        label: "refl_hole".to_string(),
    });
    let draft = Hld2Draft { records: recs };
    let bytes = encode_hld2(&draft).expect("encode hld2");
    assert_eq!(&bytes[0..4], b"HLD2");
    let decoded = decode_hld2(&bytes).expect("decode hld2");
    assert_eq!(decoded, draft);

    // core/seed/ MUST reject .hld2 at byte 0 with ERR_DECODE (-1)!
    let (rc, thm) = seed_admit_holb(&bytes);
    assert_eq!(rc, -1, "core/seed must reject HLD2 with ERR_DECODE (-1)");
    assert!(thm.is_none());
}

#[test]
fn holes_forbids_def_const_in_draft_and_fragment() {
    let draft = Hld2Draft {
        records: vec![
            Hld2Record::V2(V2Record::TyApp {
                ctor_ext: 0,
                args: vec![],
            }),
            Hld2Record::V2(V2Record::TmFVar { id: 0, ty_idx: 0 }),
            Hld2Record::V2(V2Record::Op(V2ProofOp::DefConst {
                ext_id: 0x3029_0001,
                arity: 0,
                rhs: 0,
            })),
        ],
    };
    let err = encode_hld2(&draft).expect_err("DEF_CONST must be forbidden");
    assert_eq!(err.code, "E_DRAFT_DEFINES");
}

#[test]
fn canonical_hyp_order_and_live_mp_gadget_stitch_verified_by_seed() {
    // Draft:
    //   Assume p: x = y
    //   Assume q: y = z
    //   Hole 0 with hyps [q, p] (deliberately reversed!) concluding x = z
    //   Disch q, Disch p -> closed theorem imp(p, imp(q, x = z))
    let b = HType::bool_ty();
    let x = HTerm::FVar(1, b.clone());
    let y = HTerm::FVar(2, b.clone());
    let z = HTerm::FVar(3, b.clone());
    let p = HTerm::eq_typed(b.clone(), x.clone(), y.clone());
    let q = HTerm::eq_typed(b.clone(), y.clone(), z.clone());
    let xz = HTerm::eq_typed(b.clone(), x.clone(), z.clone());

    let mut em = V2PoolEmitter::new();
    let p_idx = em.emit_term(&p);
    let q_idx = em.emit_term(&q);
    let xz_idx = em.emit_term(&xz);
    // Emit draft records with Hole 0 (step 0) having hyps [q, p]
    let mut recs: Vec<Hld2Record> = em
        .into_holb()
        .records
        .into_iter()
        .map(Hld2Record::V2)
        .collect();
    recs.push(Hld2Record::Hole {
        hole_id: 0,
        hyps: vec![q_idx, p_idx],
        concl: xz_idx,
        label: "trans_xz".to_string(),
    });
    // Now discharge q then p by building a fresh emitter from step 0?
    // Simpler: build a draft where Hole 0 has hyps [q, p] and concludes x = z,
    // and then we discharge p and q with DEDUCT_ANTISYM!
    let mut em2 = V2PoolEmitter::new();
    let p_i = em2.emit_term(&p);
    let q_i = em2.emit_term(&q);
    let xz_i = em2.emit_term(&xz);
    let h0_step = em2.push_op(V2ProofOp::Refl { term: p_i }); // placeholder slot 0 replaced by Hole
    let s1 = em2.emit_disch(&q, &xz, h0_step, 70_000);
    let q_imp_xz = archive_provers::holes::mk_imp(q.clone(), xz.clone());
    let _s2 = em2.emit_disch(&p, &q_imp_xz, s1, 70_001);

    let mut draft_recs: Vec<Hld2Record> = Vec::new();
    let mut op_seen = 0u32;
    for r in em2.into_holb().records {
        if matches!(r, V2Record::Op(_)) {
            if op_seen == 0 {
                draft_recs.push(Hld2Record::Hole {
                    hole_id: 0,
                    hyps: vec![q_i, p_i], // intentionally unsorted
                    concl: xz_i,
                    label: "trans_xz".to_string(),
                });
            } else {
                draft_recs.push(Hld2Record::V2(r));
            }
            op_seen += 1;
        } else {
            draft_recs.push(Hld2Record::V2(r));
        }
    }
    let _ = recs;

    let draft_bytes = encode_hld2(&Hld2Draft {
        records: draft_recs,
    })
    .expect("encode draft");

    let env = HoleEnv::new();
    let goals = extract_goals(&draft_bytes, &env).expect("extract_goals");
    assert!(goals.skeleton_valid);
    assert_eq!(goals.holes.len(), 1);
    let hole0 = &goals.holes[0];
    assert_eq!(hole0.hyps.len(), 2);
    // Verify canonical sorting: hyps_canon[0] < hyps_canon[1]
    assert!(hole0.hyps_canon[0] < hole0.hyps_canon[1]);
    assert_eq!(
        hole0.required_fragment_goal,
        mk_curried_imp(&hole0.hyps, xz.clone())
    );

    // Build closed fragment proving `imp(h0, imp(h1, x = z))` where `{h0, h1} = {p, q}` in canonical order!
    let mut fem = V2PoolEmitter::new();
    let p_fi = fem.emit_term(&p);
    let q_fi = fem.emit_term(&q);
    let sp = fem.push_op(V2ProofOp::Assume { prop: p_fi });
    let sq = fem.push_op(V2ProofOp::Assume { prop: q_fi });
    let sxz = fem.push_op(V2ProofOp::Trans { s1: sp, s2: sq });
    // Discharge in reverse canonical hyp order!
    let d1 = fem.emit_disch(&hole0.hyps[1], &xz, sxz, 80_000);
    let mid = archive_provers::holes::mk_imp(hole0.hyps[1].clone(), xz.clone());
    let _d2 = fem.emit_disch(&hole0.hyps[0], &mid, d1, 80_001);
    let frag_bytes = encode_holb_v2(&fem.into_holb()).expect("encode fragment");

    // Verify fragment standalone on core/seed/
    let (frc, _) = seed_admit_holb(&frag_bytes);
    assert_eq!(frc, 0, "standalone curried-imp fragment must admit in core/seed");

    // Stitch!
    let st1 = stitch_draft(&draft_bytes, &[(0, frag_bytes.clone())], &env).expect("stitch");
    let st2 = stitch_draft(&draft_bytes, &[(0, frag_bytes.clone())], &env).expect("stitch 2");
    assert_eq!(st1.holb_bytes, st2.holb_bytes, "stitch must be bit-deterministic");
    assert_eq!(st1.holes_filled, 1);
    assert_eq!(st1.holes_remaining, 0);

    // Verify stitched .holb LIVE in core/seed/!
    let (rc, seed_thm) = seed_admit_holb(&st1.holb_bytes);
    assert_eq!(rc, 0, "stitched .holb with 2-hyp MP gadget must verify in core/seed");
    assert_eq!(seed_thm, Some(st1.out_thm_digest.0));

    // Negative controls: missing hole, duplicate fill, wrong goal
    let err_miss = stitch_draft(&draft_bytes, &[], &env).expect_err("missing hole");
    assert_eq!(err_miss.code, "E_MISSING_HOLE");
    let err_dup = stitch_draft(
        &draft_bytes,
        &[(0, frag_bytes.clone()), (0, frag_bytes)],
        &env,
    )
    .expect_err("duplicate fill");
    assert_eq!(err_dup.code, "E_DUPLICATE_FILL");

    let wrong_frag = build_closed_eq_frag(&x, &x, &[]);
    let err_goal = stitch_draft(&draft_bytes, &[(0, wrong_frag)], &env).expect_err("wrong goal");
    assert_eq!(err_goal.code, "E_FRAGMENT_GOAL");
}

#[test]
fn perf_gate_1000_op_draft_goals_and_stitch_under_50ms() {
    // Construct a 1,000-op draft chaining TRANS over `x = x` with 4 holes inserted along the chain.
    let b = HType::bool_ty();
    let x = HTerm::FVar(0, b.clone());
    let eq_xx = HTerm::eq_typed(b, x.clone(), x.clone());

    let mut em = V2PoolEmitter::new();
    let x_idx = em.emit_term(&x);
    let eq_idx = em.emit_term(&eq_xx);

    let mut recs: Vec<Hld2Record> = em
        .into_holb()
        .records
        .into_iter()
        .map(Hld2Record::V2)
        .collect();

    // 500 REFL/HOLE + 500 TRANS = 1001 ops total, with 4 holes at indices 0, 200, 400, 600.
    let hole_positions = [0u32, 200, 400, 600];
    let mut next_hole_id = 0u32;

    // Op 0: Hole 0 (x = x)
    recs.push(Hld2Record::Hole {
        hole_id: next_hole_id,
        hyps: vec![],
        concl: eq_idx,
        label: "h0".to_string(),
    });
    next_hole_id += 1;
    let mut acc_step = 0u32;
    let mut cur_op = 1u32;

    for i in 1..=500u32 {
        let step_i = cur_op;
        if hole_positions.contains(&cur_op) {
            recs.push(Hld2Record::Hole {
                hole_id: next_hole_id,
                hyps: vec![],
                concl: eq_idx,
                label: format!("h{next_hole_id}"),
            });
            next_hole_id += 1;
        } else {
            recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Refl { term: x_idx })));
        }
        cur_op += 1;

        let trans_step = cur_op;
        recs.push(Hld2Record::V2(V2Record::Op(V2ProofOp::Trans {
            s1: acc_step,
            s2: step_i,
        })));
        cur_op += 1;
        acc_step = trans_step;
        let _ = i;
    }
    assert!(cur_op >= 1000, "draft must have >= 1000 ops, got {cur_op}");

    let draft_bytes = encode_hld2(&Hld2Draft { records: recs }).expect("encode 1000-op draft");
    let frag = build_closed_eq_frag(&x, &x, &[]);
    let fills: Vec<(u32, Vec<u8>)> = (0..next_hole_id).map(|id| (id, frag.clone())).collect();
    let env = HoleEnv::new();

    let t_goals = Instant::now();
    let goals = extract_goals(&draft_bytes, &env).expect("extract_goals 1000-op");
    let goals_ms = t_goals.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(goals.holes.len(), next_hole_id as usize);
    assert!(goals.total_ops >= 1000);

    let t_stitch = Instant::now();
    let stitched = stitch_draft(&draft_bytes, &fills, &env).expect("stitch 1000-op");
    let stitch_ms = t_stitch.elapsed().as_secs_f64() * 1000.0;

    println!(
        "PERF_GATE_HOLES: total_ops={} goals_ms={:.3} stitch_ms={:.3}",
        goals.total_ops, goals_ms, stitch_ms
    );

    // Live verify stitched 1000-op proof in core/seed/!
    let (rc, seed_thm) = seed_admit_holb(&stitched.holb_bytes);
    assert_eq!(rc, 0, "stitched 1000-op proof must verify in core/seed");
    assert_eq!(seed_thm, Some(hash_v2_thm(&eq_xx).expect("hash").0));

    assert!(
        goals_ms <= 50.0,
        "goals perf gate failed: {goals_ms:.3} ms > 50 ms"
    );
    assert!(
        stitch_ms <= 50.0,
        "stitch perf gate failed: {stitch_ms:.3} ms > 50 ms"
    );
}
