//! Op `0x07 DIAGNOSE_PROOF` (Lock 2 §5.4 & §6.4):
//! `blob || opt(VmOut[24]) || snapshot_slice` -> `<= 50`-line typed Lock 2 §5.4 failure dossier
//! (`<= 100 ms`). Strictly non-authoritative (`0x07 EMIT_JSON` only).

use holw_sdk::v2::{
    decode_chk_v2, decode_holb_v2, decode_reg_v2, hv2_chk, hv2_holb, hv2_reg, V2ProofOp, V2Record,
};

use crate::chkisa::{ChkVmOut, VM_ACCEPT, VM_FALLBACK, VM_OOF, VM_REJECT, VM_TRAP};
use crate::wire::{
    BinReader, BinWriter, DossierCatalogMatch, DossierLocation, DossierVmInfo, FailureDossier,
    MineAuthorityGate, WireError,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiagnoseProofRequest {
    pub file_label: String,
    pub blob: Vec<u8>,
    pub vm_out: Option<ChkVmOut>,
    pub snapshot_slice: Vec<u8>,
}

impl DiagnoseProofRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(self.blob.len() + self.snapshot_slice.len() + 64);
        w.push_str(&self.file_label);
        w.push_bytes(&self.blob);
        match &self.vm_out {
            None => w.push_u8(0),
            Some(v) => {
                w.push_u8(1);
                w.push_raw(&v.to_bytes_24());
            }
        }
        w.push_bytes(&self.snapshot_slice);
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let file_label = r.read_str()?;
        let blob = r.read_bytes()?.to_vec();
        let has_vm = r.read_u8()?;
        let vm_out = if has_vm == 1 {
            let raw = r.read_raw(24)?;
            ChkVmOut::from_bytes_24(raw)
        } else {
            None
        };
        let snapshot_slice = r.read_bytes()?.to_vec();
        r.expect_eof()?;
        Ok(Self {
            file_label,
            blob,
            vm_out,
            snapshot_slice,
        })
    }
}

/// Execute `0x07 DIAGNOSE_PROOF` returning a Lock 2 §5.4 compact 14-line dossier (`<= 50` lines).
pub fn run_diagnose_proof(
    req: &DiagnoseProofRequest,
    gate: &mut MineAuthorityGate,
) -> Result<(FailureDossier, String, u64), WireError> {
    let mut fuel_used = (req.blob.len() as u64 / 16).max(1);
    let file = if req.file_label.is_empty() {
        "proof.blob".to_owned()
    } else {
        req.file_label.clone()
    };

    // Parse optional top catalog match hints from snapshot_slice (newline-separated "hash16:name")
    let mut top_matches = Vec::new();
    if !req.snapshot_slice.is_empty() {
        let s = String::from_utf8_lossy(&req.snapshot_slice);
        for line in s.lines().take(3) {
            if let Some((h16, name)) = line.split_once(':') {
                top_matches.push(DossierCatalogMatch {
                    thm_hash_16: h16.trim().to_owned(),
                    name: name.trim().to_owned(),
                    kind: "instance".to_owned(),
                });
            }
        }
    }

    let dossier = if req.blob.starts_with(b"HLD2") {
        FailureDossier {
            source: "diagnose-proof".to_owned(),
            error_code: "ERR_DECODE".to_owned(),
            failing_goal: "HLD2 draft contains unfilled holes (0x2E) and cannot be admitted directly".to_owned(),
            expected: "HOLB or CHKA v2 closed proof blob".to_owned(),
            actual: "HLD2 draft header".to_owned(),
            location: DossierLocation {
                file: file.clone(),
                line: 0,
                col: 0,
                op_or_pc: 0,
            },
            bindings: vec![("magic".to_owned(), "HLD2".to_owned())],
            trace: vec!["Run `wrela goals` then `wrela stitch` before admission".to_owned()],
            top_catalog_matches: top_matches,
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: format!("wrela goals {file} --json"),
        }
    } else if req.blob.starts_with(b"HOLB") {
        match decode_holb_v2(&req.blob) {
            Ok(holb) => {
                let mut n_types = 0u32;
                let mut n_terms = 0u32;
                let mut n_ops = 0u32;
                let mut first_err: Option<(u32, String, String, String)> = None;

                for rec in &holb.records {
                    fuel_used = fuel_used.saturating_add(1);
                    match rec {
                        V2Record::TyVar { .. } | V2Record::TyApp { .. } => n_types += 1,
                        V2Record::TmBVar { .. }
                        | V2Record::TmFVar { .. }
                        | V2Record::TmConst { .. }
                        | V2Record::TmApp { .. }
                        | V2Record::TmAbs { .. } => n_terms += 1,
                        V2Record::Op(op) => {
                            let op_idx = n_ops;
                            match op {
                                V2ProofOp::Refl { term } if *term >= n_terms => {
                                    first_err = Some((
                                        op_idx,
                                        "ERR_DECODE".to_owned(),
                                        format!("term_idx < {n_terms}"),
                                        format!("REFL(term={term}) out of pool bounds"),
                                    ));
                                    break;
                                }
                                V2ProofOp::Trans { s1, s2 }
                                | V2ProofOp::MkComb { s1, s2 }
                                | V2ProofOp::EqMp { s_eq: s1, s_p: s2 }
                                | V2ProofOp::DeductAntisym { s1, s2 }
                                    if *s1 >= op_idx || *s2 >= op_idx =>
                                {
                                    first_err = Some((
                                        op_idx,
                                        "ERR_RULE".to_owned(),
                                        format!("step refs < {op_idx}"),
                                        format!("step ref ({s1}, {s2}) >= {op_idx}"),
                                    ));
                                    break;
                                }
                                V2ProofOp::Axiom { k } if *k > 2 => {
                                    first_err = Some((
                                        op_idx,
                                        "ERR_AXIOM".to_owned(),
                                        "foundational axiom kind in {0=ETA,1=CHOICE,2=INFINITY}"
                                            .to_owned(),
                                        format!("unknown axiom kind {k}"),
                                    ));
                                    break;
                                }
                                _ => {}
                            }
                            n_ops += 1;
                        }
                    }
                }

                let blob_hash = hv2_holb(&req.blob).to_hex();
                if let Some((op_idx, code, expected, actual)) = first_err {
                    FailureDossier {
                        source: "diagnose-proof".to_owned(),
                        error_code: code,
                        failing_goal: format!("HOLB v2 op #{op_idx} validation failure"),
                        expected,
                        actual,
                        location: DossierLocation {
                            file: file.clone(),
                            line: 0,
                            col: 0,
                            op_or_pc: op_idx,
                        },
                        bindings: vec![
                            ("blob_digest_16".to_owned(), blob_hash[..16].to_owned()),
                            ("n_types".to_owned(), n_types.to_string()),
                            ("n_terms".to_owned(), n_terms.to_string()),
                        ],
                        trace: vec![format!("decoded {op_idx} ops before error")],
                        top_catalog_matches: top_matches,
                        cost_delta_by_family: Vec::new(),
                        vm: None,
                        repro_cmd: format!("wrela diagnose-proof {file} --json"),
                    }
                } else {
                    FailureDossier {
                        source: "diagnose-proof".to_owned(),
                        error_code: if n_ops == 0 {
                            "ERR_DECODE".to_owned()
                        } else {
                            "OK_STRUCTURAL".to_owned()
                        },
                        failing_goal: format!(
                            "HOLB v2 well-formed ({n_types} types, {n_terms} terms, {n_ops} ops)"
                        ),
                        expected: "valid HOLB v2 proof stream".to_owned(),
                        actual: format!("n_ops={n_ops}"),
                        location: DossierLocation {
                            file: file.clone(),
                            line: 0,
                            col: 0,
                            op_or_pc: n_ops.saturating_sub(1),
                        },
                        bindings: vec![
                            ("blob_digest_16".to_owned(), blob_hash[..16].to_owned()),
                            ("n_ops".to_owned(), n_ops.to_string()),
                        ],
                        trace: Vec::new(),
                        top_catalog_matches: top_matches,
                        cost_delta_by_family: Vec::new(),
                        vm: None,
                        repro_cmd: format!("wrela diagnose-proof {file} --json"),
                    }
                }
            }
            Err(e) => FailureDossier {
                source: "diagnose-proof".to_owned(),
                error_code: "ERR_DECODE".to_owned(),
                failing_goal: format!("HOLB v2 decode failed: {e}"),
                expected: "valid HOLB v2 wire encoding".to_owned(),
                actual: e.to_string(),
                location: DossierLocation {
                    file: file.clone(),
                    line: 0,
                    col: 0,
                    op_or_pc: 0,
                },
                bindings: vec![("blob_len".to_owned(), req.blob.len().to_string())],
                trace: Vec::new(),
                top_catalog_matches: top_matches,
                cost_delta_by_family: Vec::new(),
                vm: None,
                repro_cmd: format!("wrela diagnose-proof {file} --json"),
            },
        }
    } else if req.blob.starts_with(b"CHKA") {
        let vm_info = req.vm_out.map(|v| DossierVmInfo {
            status: v.status,
            trap: v.trap,
            pc: v.pc,
            fuel_used: v.fuel_used,
        });
        let (code, expected, actual, pc) = match req.vm_out {
            Some(v) => {
                let code = match v.status {
                    VM_ACCEPT => "OK_ACCEPT",
                    VM_REJECT => "ERR_REJECT",
                    VM_FALLBACK => "ERR_FALLBACK",
                    VM_TRAP => "ERR_VM_TRAP",
                    VM_OOF => "ERR_VM_OOF",
                    _ => "ERR_REJECT",
                };
                (
                    code.to_owned(),
                    "VM_ACCEPT (status=1, trap=0)".to_owned(),
                    format!(
                        "{}({}) trap={} pc={} fuel={}",
                        ChkVmOut::status_name(v.status),
                        v.status,
                        ChkVmOut::trap_name(v.trap),
                        v.pc,
                        v.fuel_used
                    ),
                    v.pc,
                )
            }
            None => (
                "OK_DECODED".to_owned(),
                "CHKA v2 certificate".to_owned(),
                "no VmOut supplied".to_owned(),
                0,
            ),
        };
        let chk_hash = hv2_chk(&req.blob).to_hex();
        let detail = match decode_chk_v2(&req.blob) {
            Ok(chk) => format!(
                "CHKA v2 checker={}.. fuel={} cert_len={}",
                &chk.checker_hash.to_hex()[..16],
                chk.fuel,
                chk.cert.len()
            ),
            Err(e) => format!("CHKA v2 decode failed: {e}"),
        };
        FailureDossier {
            source: "diagnose-proof".to_owned(),
            error_code: code,
            failing_goal: detail,
            expected,
            actual,
            location: DossierLocation {
                file: file.clone(),
                line: 0,
                col: 0,
                op_or_pc: pc,
            },
            bindings: vec![("chk_digest_16".to_owned(), chk_hash[..16].to_owned())],
            trace: Vec::new(),
            top_catalog_matches: top_matches,
            cost_delta_by_family: Vec::new(),
            vm: vm_info,
            repro_cmd: format!("wrela diagnose-proof {file} --json"),
        }
    } else if req.blob.starts_with(b"CHKR") {
        let reg_hash = hv2_reg(&req.blob).to_hex();
        let (code, goal) = match decode_reg_v2(&req.blob) {
            Ok(reg) => (
                "OK_DECODED".to_owned(),
                format!(
                    "CHKR v2 n_instrs={} sound_thm={}..",
                    reg.code.len() / 4,
                    &reg.sound_thm.to_hex()[..16]
                ),
            ),
            Err(e) => ("ERR_DECODE".to_owned(), format!("CHKR v2 decode failed: {e}")),
        };
        FailureDossier {
            source: "diagnose-proof".to_owned(),
            error_code: code,
            failing_goal: goal,
            expected: "valid CHKR v2 registration".to_owned(),
            actual: format!("blob_len={}", req.blob.len()),
            location: DossierLocation {
                file: file.clone(),
                line: 0,
                col: 0,
                op_or_pc: 0,
            },
            bindings: vec![("reg_digest_16".to_owned(), reg_hash[..16].to_owned())],
            trace: Vec::new(),
            top_catalog_matches: top_matches,
            cost_delta_by_family: Vec::new(),
            vm: req.vm_out.map(|v| DossierVmInfo {
                status: v.status,
                trap: v.trap,
                pc: v.pc,
                fuel_used: v.fuel_used,
            }),
            repro_cmd: format!("wrela diagnose-proof {file} --json"),
        }
    } else {
        FailureDossier {
            source: "diagnose-proof".to_owned(),
            error_code: "ERR_DECODE".to_owned(),
            failing_goal: "unknown proof blob magic (expected HOLB, CHKA, or CHKR)".to_owned(),
            expected: "HOLB | CHKA | CHKR".to_owned(),
            actual: format!("{} bytes", req.blob.len()),
            location: DossierLocation {
                file: file.clone(),
                line: 0,
                col: 0,
                op_or_pc: 0,
            },
            bindings: Vec::new(),
            trace: Vec::new(),
            top_catalog_matches: top_matches,
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: format!("wrela diagnose-proof {file} --json"),
        }
    };

    let json = dossier.to_compact_json();
    gate.emit_json(1, &json)?;
    Ok((dossier, json, fuel_used))
}
