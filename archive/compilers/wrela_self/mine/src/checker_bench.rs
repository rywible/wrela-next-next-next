//! Op `0x08 CHECKER_BENCH` (Lock 2 §6.4): fast deterministic ChkISA corpus benchmark
//! reporting false positives, fallback rate (integer bps), certificate size, and `check_fuel`
//! speedup (`<= 1 s`), lane-invariant across `lanes ∈ {1, 2, 4, 8}`.

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

use crate::chkisa::{ChkVmBuf, VM_ACCEPT, VM_FALLBACK, VM_OOF, VM_REJECT, VM_TRAP};
use crate::detpar::detpar_map;
use crate::falsify::CheckerCase;
use crate::json::{escape_json_str, push_u64_json};
use crate::wire::{BinReader, BinWriter, MineAuthorityGate, WireError};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerBenchRequest {
    pub checker_name: String,
    pub code: Vec<u8>,
    pub per_case_fuel: u64,
    pub baseline_k0_fuel: u64,
    pub corpus: Vec<CheckerCase>,
}

impl CheckerBenchRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(self.code.len() + self.corpus.len() * 64 + 64);
        w.push_str(&self.checker_name);
        w.push_bytes(&self.code);
        w.push_le64(self.per_case_fuel);
        w.push_le64(self.baseline_k0_fuel);
        w.push_le32(self.corpus.len() as u32);
        for c in &self.corpus {
            w.push_bytes(&c.claim_pkg);
            w.push_bytes(&c.cert);
            w.push_u8(u8::from(c.expect_accept));
        }
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let checker_name = r.read_str()?;
        let code = r.read_bytes()?.to_vec();
        let per_case_fuel = r.read_le64()?;
        let baseline_k0_fuel = r.read_le64()?;
        let n = r.read_le32()? as usize;
        let mut corpus = Vec::with_capacity(n.min(65_536));
        for _ in 0..n {
            let claim_pkg = r.read_bytes()?.to_vec();
            let cert = r.read_bytes()?.to_vec();
            let expect_accept = r.read_u8()? != 0;
            corpus.push(CheckerCase {
                claim_pkg,
                cert,
                expect_accept,
            });
        }
        r.expect_eof()?;
        Ok(Self {
            checker_name,
            code,
            per_case_fuel,
            baseline_k0_fuel,
            corpus,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerBenchReport {
    pub checker_name: String,
    pub total_cases: u32,
    pub accepted: u32,
    pub rejected: u32,
    pub fallbacks: u32,
    pub traps: u32,
    pub out_of_fuel: u32,
    pub false_positives: u32,
    pub false_negatives: u32,
    pub fallback_rate_bps: u32,
    pub avg_cert_bytes: u64,
    pub total_check_fuel: u64,
    pub baseline_k0_fuel: u64,
    /// Integer milli-multiples (`1000` = `1.000x`, `5000` = `5.000x`), zero floats.
    pub speedup_milli_x: u64,
    pub first_false_positive_case: Option<u32>,
}

impl CheckerBenchReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(",\"checker_name\":");
        escape_json_str(&self.checker_name, &mut out);
        out.push_str(&format!(
            ",\"total_cases\":{},\"accepted\":{},\"rejected\":{},\"fallbacks\":{},\"traps\":{},\"out_of_fuel\":{},\"false_positives\":{},\"false_negatives\":{},\"fallback_rate_bps\":{},\"avg_cert_bytes\":",
            self.total_cases,
            self.accepted,
            self.rejected,
            self.fallbacks,
            self.traps,
            self.out_of_fuel,
            self.false_positives,
            self.false_negatives,
            self.fallback_rate_bps
        ));
        push_u64_json(self.avg_cert_bytes, &mut out);
        out.push_str(",\"total_check_fuel\":");
        push_u64_json(self.total_check_fuel, &mut out);
        out.push_str(",\"baseline_k0_fuel\":");
        push_u64_json(self.baseline_k0_fuel, &mut out);
        out.push_str(",\"speedup_milli_x\":");
        push_u64_json(self.speedup_milli_x, &mut out);
        out.push_str(",\"first_false_positive_case\":");
        match self.first_false_positive_case {
            None => out.push_str("null"),
            Some(i) => out.push_str(&i.to_string()),
        }
        out.push_str(",\"fuel_used\":");
        push_u64_json(self.total_check_fuel, &mut out);
        out.push_str("}\n");
        out
    }
}

/// Execute `0x08 CHECKER_BENCH` deterministically across `lanes` (`DetParVm` invariant).
pub fn run_checker_bench(
    req: &CheckerBenchRequest,
    lanes: usize,
    gate: &mut MineAuthorityGate,
) -> Result<(CheckerBenchReport, u64), WireError> {
    let per_case_fuel = req.per_case_fuel.max(1);
    let results = detpar_map(&req.corpus, lanes, |_, case| {
        let mut vm = ChkVmBuf::new();
        let out = vm.run_case(&req.code, &case.claim_pkg, &case.cert, per_case_fuel);
        (out, case.expect_accept, case.cert.len() as u64)
    });

    let total_cases = results.len() as u32;
    let mut accepted = 0u32;
    let mut rejected = 0u32;
    let mut fallbacks = 0u32;
    let mut traps = 0u32;
    let mut out_of_fuel = 0u32;
    let mut false_positives = 0u32;
    let mut false_negatives = 0u32;
    let mut first_fp: Option<u32> = None;
    let mut total_cert_bytes = 0u64;
    let mut total_check_fuel = 0u64;

    for (idx, (out, expect_accept, cert_len)) in results.into_iter().enumerate() {
        total_cert_bytes = total_cert_bytes.saturating_add(cert_len);
        total_check_fuel = total_check_fuel.saturating_add(out.fuel_used);
        match out.status {
            VM_ACCEPT => {
                accepted += 1;
                if !expect_accept {
                    false_positives += 1;
                    first_fp.get_or_insert(idx as u32);
                }
            }
            VM_REJECT => {
                rejected += 1;
                if expect_accept {
                    false_negatives += 1;
                }
            }
            VM_FALLBACK => fallbacks += 1,
            VM_TRAP => traps += 1,
            VM_OOF => out_of_fuel += 1,
            _ => traps += 1,
        }
    }

    let fallback_rate_bps = if total_cases == 0 {
        0
    } else {
        ((u64::from(fallbacks) * 10_000) / u64::from(total_cases)) as u32
    };
    let avg_cert_bytes = if total_cases == 0 {
        0
    } else {
        total_cert_bytes / u64::from(total_cases)
    };
    let speedup_milli_x = req
        .baseline_k0_fuel
        .saturating_mul(1000)
        .checked_div(total_check_fuel)
        .unwrap_or(0);

    let report = CheckerBenchReport {
        checker_name: req.checker_name.clone(),
        total_cases,
        accepted,
        rejected,
        fallbacks,
        traps,
        out_of_fuel,
        false_positives,
        false_negatives,
        fallback_rate_bps,
        avg_cert_bytes,
        total_check_fuel,
        baseline_k0_fuel: req.baseline_k0_fuel,
        speedup_milli_x,
        first_false_positive_case: first_fp,
    };
    gate.emit_json(1, &report.to_json())?;
    Ok((report, total_check_fuel))
}
