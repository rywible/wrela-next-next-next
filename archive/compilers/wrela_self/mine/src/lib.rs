#![forbid(unsafe_code)]

//! Stage 5 Milestone 2 (`PR-58`, `zone=archive-proofs`):
//! Self-hosted compiler part 4 **`part mine`** (`0x3027_xxxx`).
//!
//! Implements all 8 locked `MN5R`/`MN5O` ops (`FALSIFY`, `DIFF_SPEC`, `CATALOG_MATCH`,
//! `MINE_CONJECTURES`, `CATALOG_OP`, `PROFILE_ARCHIVE`, `DIAGNOSE_PROOF`, `CHECKER_BENCH`)
//! PLUS DST curiosity exploration and goal-directed `wrela optimize <spec> --fuel <N>`
//! (`0x09 OPTIMIZE_SPEC`), standalone zero-import DetWasm module, and live `0x07` proofs
//! admitted in `core/seed/build/holw-seed` (`C_MINE_NON_AUTHORITY` + `C_PART_MINE_SPEC`).
//!
//! Strictly enforces `C_MINE_NON_AUTHORITY` (`part_id = 4`, `mask = 0x0380` — ZERO
//! `WRITE_FILE`, `CORE_ADMIT`, `CORE_REGISTER_CHECKER`, `CORE_QUERY`, or `ACTIVATE`).

pub mod catalog_match;
pub mod catalog_op;
pub mod checker_bench;
pub mod chkisa;
pub mod detpar;
pub mod diagnose_proof;
pub mod diff_spec;
pub mod falsify;
pub mod json;
pub mod mine_conjectures;
pub mod mir2;
pub mod profile_archive;
pub mod proofs;
pub mod wasm_module;
pub mod wire;

use catalog_match::{run_catalog_match, CatalogMatchRequest};
use catalog_op::{run_catalog_op, CatalogOpRequest};
use checker_bench::{run_checker_bench, CheckerBenchRequest};
use diagnose_proof::{run_diagnose_proof, DiagnoseProofRequest};
use diff_spec::{run_diff_spec, DiffSpecRequest};
use falsify::{run_falsify, FalsifyRequest};
use mine_conjectures::{run_mine_conjectures, MineConjecturesRequest};
use profile_archive::{run_profile_archive, ProfileArchiveRequest};
use wire::{
    DossierLocation, FailureDossier, MineAuthorityGate, MineOp, Mn5oResponse, Mn5rRequest,
    W5efFrame, WireError,
};

/// Result of executing one `MN5R` request through `part mine`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MineExecution {
    pub effects: Vec<W5efFrame>,
    pub response: Mn5oResponse,
}

/// Execute any `MN5R` request deterministically across `lanes` (`lanes >= 1`, bit-identical
/// across `lanes ∈ {1, 2, 4, 8}`), strictly enforcing `C_MINE_NON_AUTHORITY` (`mask = 0x0380`).
pub fn execute_mn5r_par(req: &Mn5rRequest, lanes: usize) -> Result<MineExecution, WireError> {
    let eff_lanes = lanes.max(1);
    let mut gate = MineAuthorityGate::new();

    if req.fuel_budget == 0 {
        let dossier = FailureDossier {
            source: "mine".to_owned(),
            error_code: "ERR_OUT_OF_FUEL".to_owned(),
            failing_goal: format!("MN5R op {} received fuel_budget=0", req.op.name()),
            expected: "fuel_budget > 0".to_owned(),
            actual: "0".to_owned(),
            location: DossierLocation {
                file: "archive/compilers/wrela_self/mine/wrela/mine.wrela".to_owned(),
                line: 0,
                col: 0,
                op_or_pc: req.op as u32,
            },
            bindings: Vec::new(),
            trace: Vec::new(),
            top_catalog_matches: Vec::new(),
            cost_delta_by_family: Vec::new(),
            vm: None,
            repro_cmd: "wrela optimize --fuel 10000 --json".to_owned(),
        };
        return Ok(MineExecution {
            effects: gate.into_frames(),
            response: Mn5oResponse::out_of_fuel(0, dossier.to_compact_json()),
        });
    }

    let response = match req.op {
        MineOp::Falsify => {
            let parsed = FalsifyRequest::decode(&req.body)?;
            let (report, fuel_used) =
                run_falsify(&parsed, req.seed, req.fuel_budget, eff_lanes, &mut gate)?;
            Mn5oResponse::ok(fuel_used, report.to_json().into_bytes())
        }
        MineOp::DiffSpec => {
            let parsed = DiffSpecRequest::decode(&req.body)?;
            let (report, fuel_used) =
                run_diff_spec(&parsed, req.seed, req.fuel_budget, eff_lanes, &mut gate)?;
            Mn5oResponse::ok(fuel_used, report.to_json().into_bytes())
        }
        MineOp::CatalogMatch => {
            let parsed = CatalogMatchRequest::decode(&req.body)?;
            let (report, fuel_used) = run_catalog_match(&parsed, req.fuel_budget, &mut gate)?;
            Mn5oResponse::ok(fuel_used, report.to_json().into_bytes())
        }
        MineOp::MineConjectures | MineOp::OptimizeSpec => {
            let parsed = MineConjecturesRequest::decode(&req.body)?;
            let (report, fuel_used) =
                run_mine_conjectures(&parsed, req.seed, req.fuel_budget, eff_lanes, &mut gate)?;
            Mn5oResponse::ok(fuel_used, report.to_json().into_bytes())
        }
        MineOp::CatalogOp => {
            let parsed = CatalogOpRequest::decode(&req.body)?;
            match run_catalog_op(&parsed, &mut gate) {
                Ok((report, fuel_used)) => Mn5oResponse::ok(fuel_used, report.json.into_bytes()),
                Err(WireError::ForbiddenCatalogPath(p)) => {
                    let dossier = FailureDossier {
                        source: "mine".to_owned(),
                        error_code: "E_FORBIDDEN_CURATED_PATH".to_owned(),
                        failing_goal: format!(
                            "C_MINE_NON_AUTHORITY forbids catalog output path '{p}'"
                        ),
                        expected: "relative path outside archive/catalog/curated/ and protected zones"
                            .to_owned(),
                        actual: p,
                        location: DossierLocation {
                            file: "archive/compilers/wrela_self/mine/wrela/mine.wrela".to_owned(),
                            line: 0,
                            col: 0,
                            op_or_pc: 5,
                        },
                        bindings: vec![("part_id".to_owned(), "4".to_owned())],
                        trace: Vec::new(),
                        top_catalog_matches: Vec::new(),
                        cost_delta_by_family: Vec::new(),
                        vm: None,
                        repro_cmd: "wrela catalog sync --out archive/catalog/mechanical.jsonl --json"
                            .to_owned(),
                    };
                    Mn5oResponse::err(1, dossier.to_compact_json())
                }
                Err(e) => return Err(e),
            }
        }
        MineOp::ProfileArchive => {
            let parsed = ProfileArchiveRequest::decode(&req.body)?;
            let (report, fuel_used) = run_profile_archive(&parsed, &mut gate)?;
            Mn5oResponse::ok(fuel_used, report.to_json().into_bytes())
        }
        MineOp::DiagnoseProof => {
            let parsed = DiagnoseProofRequest::decode(&req.body)?;
            let (_dossier, json, fuel_used) = run_diagnose_proof(&parsed, &mut gate)?;
            Mn5oResponse::ok(fuel_used, json.into_bytes())
        }
        MineOp::CheckerBench => {
            let parsed = CheckerBenchRequest::decode(&req.body)?;
            let (report, fuel_used) = run_checker_bench(&parsed, eff_lanes, &mut gate)?;
            Mn5oResponse::ok(fuel_used, report.to_json().into_bytes())
        }
    };

    Ok(MineExecution {
        effects: gate.into_frames(),
        response,
    })
}

/// Sequential convenience wrapper (`lanes = 1`).
pub fn execute_mn5r_seq(req: &Mn5rRequest) -> Result<MineExecution, WireError> {
    execute_mn5r_par(req, 1)
}
