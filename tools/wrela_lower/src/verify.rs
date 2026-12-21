use std::fmt;

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Trap, Val, VmOutcome};
use wrela_ir::{CmpOp, DeploySpec, MachineIr};

use crate::abi::{
    abs_bitset_state, abs_plan_state, abs_ref_state, all_128_cases, all_16_migration_cases,
    decode_seats_output, is_valid_bitset_state, is_valid_plan_state, is_valid_ref_state,
    pack_seats_input, LowerError, SeatsEventKind, SeatsPlanKind, SeatsReplyTag,
};

pub const DEFAULT_STEP_FUEL: u64 = 1024;
pub const DEFAULT_MIGRATE_FUEL: u64 = 128;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyError {
    Lower(LowerError),
    WasmParse(String),
    Trap {
        context: String,
        trap: Trap,
    },
    UnexpectedOutcome {
        context: String,
        actual: VmOutcome,
    },
    StepMismatch {
        mask: u32,
        event_kind: SeatsEventKind,
        seat: u32,
        expected_word: u32,
        actual_word: u32,
    },
    InvalidRepresentation {
        context: String,
        rep: u32,
    },
    MigrationMismatch {
        mask: u32,
        input_rep: u32,
        expected_rep: u32,
        actual_rep: u32,
    },
    DeployLimitExceeded {
        metric: String,
        actual: u64,
        limit: u64,
    },
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lower(e) => write!(f, "{e}"),
            Self::WasmParse(s) => write!(f, "wasm parse error: {s}"),
            Self::Trap { context, trap } => write!(f, "{context}: VM trapped with {trap:?}"),
            Self::UnexpectedOutcome { context, actual } => {
                write!(f, "{context}: unexpected VM outcome {actual:?}")
            }
            Self::StepMismatch {
                mask,
                event_kind,
                seat,
                expected_word,
                actual_word,
            } => write!(
                f,
                "step refinement mismatch at state=0x{mask:x} event={event_kind:?}({seat}): expected 0x{expected_word:08x}, got 0x{actual_word:08x}"
            ),
            Self::InvalidRepresentation { context, rep } => {
                write!(f, "{context}: invalid representation 0x{rep:x}")
            }
            Self::MigrationMismatch {
                mask,
                input_rep,
                expected_rep,
                actual_rep,
            } => write!(
                f,
                "migration mismatch at state=0x{mask:x} (in=0x{input_rep:x}): expected 0x{expected_rep:x}, got 0x{actual_rep:x}"
            ),
            Self::DeployLimitExceeded {
                metric,
                actual,
                limit,
            } => write!(
                f,
                "deploy limit exceeded for `{metric}`: actual {actual} violates limit {limit}"
            ),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<LowerError> for VerifyError {
    fn from(e: LowerError) -> Self {
        Self::Lower(e)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepVerificationReport {
    pub plan_kind: SeatsPlanKind,
    pub cases_checked: usize,
    pub max_fuel: u64,
    pub min_fuel: u64,
    pub total_fuel: u64,
    pub code_size: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrationVerificationReport {
    pub states_checked: usize,
    pub max_fuel: u64,
    pub total_fuel: u64,
    pub code_size: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TracePerfResult {
    pub replies: Vec<SeatsReplyTag>,
    pub final_abs_mask: u32,
    pub final_free_mask: u32,
    pub total_fuel: u64,
    pub max_step_fuel: u64,
    pub code_size: usize,
}

pub fn verify_seats_plan_exhaustive(
    ir: &MachineIr,
    plan_kind: SeatsPlanKind,
    wasm: &[u8],
    fuel_budget: u64,
) -> Result<StepVerificationReport, VerifyError> {
    let module = parse_det_wasm(wasm).map_err(|e| VerifyError::WasmParse(format!("{e:?}")))?;
    let cases = all_128_cases(ir, plan_kind)?;

    let mut max_fuel = 0u64;
    let mut min_fuel = u64::MAX;
    let mut total_fuel = 0u64;

    for c in &cases {
        let run = eval_module_bytes(&module, &c.input_word.to_le_bytes(), fuel_budget);
        let actual_word = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v,
            VmOutcome::Trap(trap) => {
                return Err(VerifyError::Trap {
                    context: format!("Seats {:?} state={} {:?}({})", plan_kind, c.mask, c.event_kind, c.seat),
                    trap,
                });
            }
            other => {
                return Err(VerifyError::UnexpectedOutcome {
                    context: format!("Seats {:?} state={}", plan_kind, c.mask),
                    actual: other,
                });
            }
        };
        let dec = decode_seats_output(actual_word);
        if !is_valid_plan_state(plan_kind, dec.next_rep) {
            return Err(VerifyError::InvalidRepresentation {
                context: format!("Seats {:?} state={}", plan_kind, c.mask),
                rep: dec.next_rep,
            });
        }
        if actual_word != c.expected_output_word
            || abs_plan_state(plan_kind, dec.next_rep) != c.next_mask
            || dec.reply_tag != c.expected_reply as u32
            || dec.free_mask != c.expected_free
        {
            return Err(VerifyError::StepMismatch {
                mask: c.mask,
                event_kind: c.event_kind,
                seat: c.seat,
                expected_word: c.expected_output_word,
                actual_word,
            });
        }
        max_fuel = max_fuel.max(run.fuel_used);
        min_fuel = min_fuel.min(run.fuel_used);
        total_fuel += run.fuel_used;
    }

    Ok(StepVerificationReport {
        plan_kind,
        cases_checked: cases.len(),
        max_fuel,
        min_fuel,
        total_fuel,
        code_size: wasm.len(),
    })
}

pub fn verify_seats_migration_exhaustive(
    wasm: &[u8],
    ref_to_bitset: bool,
    fuel_budget: u64,
) -> Result<MigrationVerificationReport, VerifyError> {
    let module = parse_det_wasm(wasm).map_err(|e| VerifyError::WasmParse(format!("{e:?}")))?;
    let cases = all_16_migration_cases(ref_to_bitset);

    let mut max_fuel = 0u64;
    let mut total_fuel = 0u64;

    for c in &cases {
        let run = eval_module_bytes(&module, &c.input_rep.to_le_bytes(), fuel_budget);
        let actual_rep = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v,
            VmOutcome::Trap(trap) => {
                return Err(VerifyError::Trap {
                    context: format!("migrate state={}", c.mask),
                    trap,
                });
            }
            other => {
                return Err(VerifyError::UnexpectedOutcome {
                    context: format!("migrate state={}", c.mask),
                    actual: other,
                });
            }
        };
        let (valid_out, abs_in, abs_out) = if ref_to_bitset {
            (
                is_valid_bitset_state(actual_rep),
                abs_ref_state(c.input_rep),
                abs_bitset_state(actual_rep),
            )
        } else {
            (
                is_valid_ref_state(actual_rep),
                abs_bitset_state(c.input_rep),
                abs_ref_state(actual_rep),
            )
        };
        if !valid_out {
            return Err(VerifyError::InvalidRepresentation {
                context: format!("migrate state={}", c.mask),
                rep: actual_rep,
            });
        }
        if actual_rep != c.expected_output_rep || abs_out != abs_in {
            return Err(VerifyError::MigrationMismatch {
                mask: c.mask,
                input_rep: c.input_rep,
                expected_rep: c.expected_output_rep,
                actual_rep,
            });
        }
        max_fuel = max_fuel.max(run.fuel_used);
        total_fuel += run.fuel_used;
    }

    Ok(MigrationVerificationReport {
        states_checked: cases.len(),
        max_fuel,
        total_fuel,
        code_size: wasm.len(),
    })
}

pub fn check_deploy_limits(deploy: &DeploySpec, code_size: usize) -> Result<(), VerifyError> {
    for lim in &deploy.limits {
        if lim.metric == "code_size" {
            let actual = code_size as u64;
            let ok = match lim.op {
                CmpOp::Le => actual <= lim.normalized_value,
                CmpOp::Lt => actual < lim.normalized_value,
                CmpOp::Ge => actual >= lim.normalized_value,
                CmpOp::Gt => actual > lim.normalized_value,
                CmpOp::Eq => actual == lim.normalized_value,
            };
            if !ok {
                return Err(VerifyError::DeployLimitExceeded {
                    metric: lim.metric.clone(),
                    actual,
                    limit: lim.normalized_value,
                });
            }
        }
    }
    Ok(())
}

/// Deterministic box-office workload trace exercising reservations, contentions, full-house, and releases.
pub fn box_office_trace() -> Vec<(SeatsEventKind, u32)> {
    use SeatsEventKind::{Release, Reserve};
    let pattern: [(SeatsEventKind, u32); 16] = [
        (Reserve, 2),
        (Reserve, 2),
        (Release, 2),
        (Reserve, 0),
        (Reserve, 1),
        (Reserve, 2),
        (Reserve, 3),
        (Reserve, 3),
        (Reserve, 0),
        (Release, 1),
        (Reserve, 1),
        (Release, 0),
        (Release, 0),
        (Release, 3),
        (Reserve, 3),
        (Release, 2),
    ];
    let mut trace = Vec::with_capacity(64);
    for _ in 0..4 {
        trace.extend_from_slice(&pattern);
    }
    trace
}

pub fn run_seats_trace_wasm(
    wasm: &[u8],
    plan_kind: SeatsPlanKind,
    trace: &[(SeatsEventKind, u32)],
    fuel_per_step: u64,
) -> Result<TracePerfResult, VerifyError> {
    let module = parse_det_wasm(wasm).map_err(|e| VerifyError::WasmParse(format!("{e:?}")))?;
    let mut rep = 0u32;
    let mut replies = Vec::with_capacity(trace.len());
    let mut total_fuel = 0u64;
    let mut max_step_fuel = 0u64;
    let mut free_mask = 0xFu32;

    for &(ev, seat) in trace {
        let inp = pack_seats_input(rep, ev, seat);
        let run = eval_module_bytes(&module, &inp.to_le_bytes(), fuel_per_step);
        let out_word = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v,
            VmOutcome::Trap(trap) => {
                return Err(VerifyError::Trap {
                    context: format!("trace {ev:?}({seat})"),
                    trap,
                });
            }
            other => {
                return Err(VerifyError::UnexpectedOutcome {
                    context: format!("trace {ev:?}({seat})"),
                    actual: other,
                });
            }
        };
        let dec = decode_seats_output(out_word);
        let reply = SeatsReplyTag::from_tag(dec.reply_tag).ok_or(VerifyError::UnexpectedOutcome {
            context: format!("invalid reply tag {}", dec.reply_tag),
            actual: run.outcome,
        })?;
        rep = dec.next_rep;
        free_mask = dec.free_mask;
        replies.push(reply);
        total_fuel += run.fuel_used;
        max_step_fuel = max_step_fuel.max(run.fuel_used);
    }

    Ok(TracePerfResult {
        replies,
        final_abs_mask: abs_plan_state(plan_kind, rep),
        final_free_mask: free_mask,
        total_fuel,
        max_step_fuel,
        code_size: wasm.len(),
    })
}

pub fn run_migrated_trace_wasm(
    ref_wasm: &[u8],
    bitset_wasm: &[u8],
    migrate_wasm: &[u8],
    prefix: &[(SeatsEventKind, u32)],
    suffix: &[(SeatsEventKind, u32)],
    fuel_per_step: u64,
) -> Result<TracePerfResult, VerifyError> {
    let ref_mod = parse_det_wasm(ref_wasm).map_err(|e| VerifyError::WasmParse(format!("{e:?}")))?;
    let bitset_mod =
        parse_det_wasm(bitset_wasm).map_err(|e| VerifyError::WasmParse(format!("{e:?}")))?;
    let mig_mod =
        parse_det_wasm(migrate_wasm).map_err(|e| VerifyError::WasmParse(format!("{e:?}")))?;

    let mut rep = 0u32;
    let mut replies = Vec::with_capacity(prefix.len() + suffix.len());
    let mut total_fuel = 0u64;
    let mut max_step_fuel = 0u64;
    let mut free_mask = 0xFu32;

    for &(ev, seat) in prefix {
        let inp = pack_seats_input(rep, ev, seat);
        let run = eval_module_bytes(&ref_mod, &inp.to_le_bytes(), fuel_per_step);
        let out_word = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v,
            VmOutcome::Trap(trap) => {
                return Err(VerifyError::Trap {
                    context: format!("prefix {ev:?}({seat})"),
                    trap,
                });
            }
            other => {
                return Err(VerifyError::UnexpectedOutcome {
                    context: format!("prefix {ev:?}({seat})"),
                    actual: other,
                });
            }
        };
        let dec = decode_seats_output(out_word);
        rep = dec.next_rep;
        free_mask = dec.free_mask;
        replies.push(
            SeatsReplyTag::from_tag(dec.reply_tag).ok_or(VerifyError::UnexpectedOutcome {
                context: "prefix reply tag".to_owned(),
                actual: run.outcome,
            })?,
        );
        total_fuel += run.fuel_used;
        max_step_fuel = max_step_fuel.max(run.fuel_used);
    }

    // Live migration at commit boundary: Rep_ref -> Rep_bitset
    let mig_run = eval_module_bytes(&mig_mod, &rep.to_le_bytes(), fuel_per_step);
    rep = match mig_run.outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => v,
        VmOutcome::Trap(trap) => {
            return Err(VerifyError::Trap {
                context: "live migration".to_owned(),
                trap,
            });
        }
        other => {
            return Err(VerifyError::UnexpectedOutcome {
                context: "live migration".to_owned(),
                actual: other,
            });
        }
    };
    total_fuel += mig_run.fuel_used;
    max_step_fuel = max_step_fuel.max(mig_run.fuel_used);

    for &(ev, seat) in suffix {
        let inp = pack_seats_input(rep, ev, seat);
        let run = eval_module_bytes(&bitset_mod, &inp.to_le_bytes(), fuel_per_step);
        let out_word = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(v))) => v,
            VmOutcome::Trap(trap) => {
                return Err(VerifyError::Trap {
                    context: format!("suffix {ev:?}({seat})"),
                    trap,
                });
            }
            other => {
                return Err(VerifyError::UnexpectedOutcome {
                    context: format!("suffix {ev:?}({seat})"),
                    actual: other,
                });
            }
        };
        let dec = decode_seats_output(out_word);
        rep = dec.next_rep;
        free_mask = dec.free_mask;
        replies.push(
            SeatsReplyTag::from_tag(dec.reply_tag).ok_or(VerifyError::UnexpectedOutcome {
                context: "suffix reply tag".to_owned(),
                actual: run.outcome,
            })?,
        );
        total_fuel += run.fuel_used;
        max_step_fuel = max_step_fuel.max(run.fuel_used);
    }

    Ok(TracePerfResult {
        replies,
        final_abs_mask: abs_bitset_state(rep),
        final_free_mask: free_mask,
        total_fuel,
        max_step_fuel,
        code_size: bitset_wasm.len(),
    })
}
