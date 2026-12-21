use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use archive_policy::{
    format_f64_json, parse_json_value, push_json_escaped, registered_wasm_checkers,
    resolve_checker_by_hash, JsonVal,
};
use holw_core::core::Core;
use holw_core::sha256::{sha256, to_hex, Hash};
use holw_sdk::detwasm::{
    eval_into_scratch, parse_det_wasm, DetModule, Val, VmMemoryConfig, VmOutcome, VmScratch,
};

use crate::composite::K1_POLY34_DEFAULT_FUEL;

pub const CHECKER_BENCH_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_CHECKER_BENCH_FUEL: u64 = K1_POLY34_DEFAULT_FUEL;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerBenchCase {
    pub id: String,
    pub claim_label: Option<String>,
    pub expected_accept: bool,
    pub input_bytes: Vec<u8>,
    pub cert_bytes: usize,
    pub baseline_fuel: Option<u64>,
    pub baseline_proof_ops: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckerBenchCaseResult {
    pub id: String,
    pub claim_label: Option<String>,
    pub expected_accept: bool,
    pub verdict: String,
    pub return_code: Option<i32>,
    pub trap: Option<String>,
    pub proto_fuel: u64,
    pub baseline_fuel: u64,
    pub cert_bytes: usize,
    pub false_positive: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BaselineCheckerRef {
    pub checker_id: u32,
    pub checker_hash: Hash,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CheckerBenchReport {
    pub schema_version: u32,
    pub proto_wasm: String,
    pub proto_wasm_hash: Hash,
    pub proto_code_size: usize,
    pub fuel_limit: u64,
    pub total_cases: usize,
    pub positive_cases: usize,
    pub negative_cases: usize,
    pub true_positives: usize,
    pub true_negatives: usize,
    pub false_positives: usize,
    pub false_negatives: usize,
    pub fallbacks: usize,
    pub fallback_rate: f64,
    pub avg_cert_bytes: f64,
    pub total_proto_check_fuel: u64,
    pub total_baseline_check_fuel: u64,
    pub check_fuel_speedup: f64,
    pub sound_on_corpus: bool,
    pub baseline_checkers: Vec<BaselineCheckerRef>,
    pub cases: Vec<CheckerBenchCaseResult>,
}

pub fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, String> {
    let clean = hex.trim();
    if !clean.len().is_multiple_of(2) {
        return Err(format!("odd-length hex string (len={})", clean.len()));
    }
    let mut out = Vec::with_capacity(clean.len() / 2);
    let bytes = clean.as_bytes();
    for i in (0..bytes.len()).step_by(2) {
        let hi = hex_nibble(bytes[i])
            .ok_or_else(|| format!("invalid hex byte at offset {i}"))?;
        let lo = hex_nibble(bytes[i + 1])
            .ok_or_else(|| format!("invalid hex byte at offset {}", i + 1))?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn infer_cert_bytes(input_bytes: &[u8]) -> usize {
    if input_bytes.len() >= 40 {
        let claim_len = u32::from_le_bytes([
            input_bytes[32],
            input_bytes[33],
            input_bytes[34],
            input_bytes[35],
        ]) as usize;
        let cert_len = u32::from_le_bytes([
            input_bytes[36],
            input_bytes[37],
            input_bytes[38],
            input_bytes[39],
        ]) as usize;
        if 40usize
            .checked_add(claim_len)
            .and_then(|v| v.checked_add(cert_len))
            == Some(input_bytes.len())
        {
            return cert_len;
        }
    }
    input_bytes.len()
}

fn parse_case_obj(val: &JsonVal, default_id: &str) -> Result<CheckerBenchCase, String> {
    let obj = val
        .as_obj()
        .ok_or_else(|| "corpus case JSON must be an object".to_owned())?;
    let id = obj
        .get("id")
        .and_then(JsonVal::as_str)
        .unwrap_or(default_id)
        .to_owned();
    let expected_accept = obj
        .get("expected_accept")
        .and_then(JsonVal::as_bool)
        .ok_or_else(|| format!("corpus case `{id}` missing boolean `expected_accept`"))?;
    let input_hex = obj
        .get("input_hex")
        .and_then(JsonVal::as_str)
        .ok_or_else(|| format!("corpus case `{id}` missing `input_hex`"))?;
    let input_bytes = decode_hex_bytes(input_hex)
        .map_err(|e| format!("corpus case `{id}` invalid input_hex: {e}"))?;
    let cert_bytes = obj
        .get("cert_bytes")
        .and_then(JsonVal::as_u64)
        .map_or_else(|| infer_cert_bytes(&input_bytes), |v| v as usize);
    let baseline_fuel = obj.get("baseline_fuel").and_then(JsonVal::as_u64);
    let baseline_proof_ops = obj.get("baseline_proof_ops").and_then(JsonVal::as_u64);
    let claim_label = obj
        .get("claim_label")
        .and_then(JsonVal::as_str)
        .map(str::to_owned);
    Ok(CheckerBenchCase {
        id,
        claim_label,
        expected_accept,
        input_bytes,
        cert_bytes,
        baseline_fuel,
        baseline_proof_ops,
    })
}

fn load_jsonl_cases(path: &Path, out: &mut Vec<CheckerBenchCase>) -> Result<(), String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = parse_json_value(trimmed)
            .map_err(|e| format!("{}:{}: {e}", path.display(), idx + 1))?;
        out.push(parse_case_obj(&val, &format!("line_{}", idx + 1))?);
    }
    Ok(())
}

fn load_json_file_cases(path: &Path, out: &mut Vec<CheckerBenchCase>) -> Result<(), String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let val = parse_json_value(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("case")
        .to_owned();
    if let Some(arr) = val.as_array() {
        for (idx, item) in arr.iter().enumerate() {
            out.push(parse_case_obj(item, &format!("{stem}_{idx}"))?);
        }
    } else {
        out.push(parse_case_obj(&val, &stem)?);
    }
    Ok(())
}

pub fn load_checker_corpus(corpus_path: &Path) -> Result<Vec<CheckerBenchCase>, String> {
    let mut cases = Vec::new();
    if corpus_path.is_file() {
        let is_jsonl = corpus_path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("jsonl"));
        if is_jsonl {
            load_jsonl_cases(corpus_path, &mut cases)?;
        } else {
            load_json_file_cases(corpus_path, &mut cases)?;
        }
    } else if corpus_path.is_dir() {
        let jsonl = corpus_path.join("corpus.jsonl");
        if jsonl.is_file() {
            load_jsonl_cases(&jsonl, &mut cases)?;
        }

        let cases_dir = corpus_path.join("cases");
        if cases_dir.is_dir() {
            let mut json_files: Vec<PathBuf> = Vec::new();
            for entry in fs::read_dir(&cases_dir)
                .map_err(|e| format!("failed to read {}: {e}", cases_dir.display()))?
            {
                let p = entry
                    .map_err(|e| format!("dir entry error: {e}"))?
                    .path();
                if p.is_file()
                    && p.extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|e| e.eq_ignore_ascii_case("json"))
                {
                    json_files.push(p);
                }
            }
            json_files.sort();
            for p in json_files {
                load_json_file_cases(&p, &mut cases)?;
            }
        }

        let mut root_files: Vec<PathBuf> = Vec::new();
        for entry in fs::read_dir(corpus_path)
            .map_err(|e| format!("failed to read {}: {e}", corpus_path.display()))?
        {
            let p = entry
                .map_err(|e| format!("dir entry error: {e}"))?
                .path();
            if p.is_file() {
                root_files.push(p);
            }
        }
        root_files.sort();
        for p in root_files {
            let Some(name) = p.file_name().and_then(|s| s.to_str()) else {
                continue;
            };
            if name.ends_with(".bin") && (name.starts_with("pos_") || name.starts_with("neg_")) {
                let expected_accept = name.starts_with("pos_");
                let input_bytes =
                    fs::read(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?;
                let cert_bytes = infer_cert_bytes(&input_bytes);
                let id = p
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or(name)
                    .to_owned();
                cases.push(CheckerBenchCase {
                    id,
                    claim_label: None,
                    expected_accept,
                    input_bytes,
                    cert_bytes,
                    baseline_fuel: None,
                    baseline_proof_ops: None,
                });
            } else if cases.is_empty() && name.ends_with(".json") {
                load_json_file_cases(&p, &mut cases)?;
            }
        }
    } else {
        return Err(format!(
            "corpus path does not exist: {}",
            corpus_path.display()
        ));
    }

    if cases.is_empty() {
        return Err(format!(
            "no benchmark cases found in corpus {}",
            corpus_path.display()
        ));
    }
    cases.sort_by(|a, b| a.id.cmp(&b.id));
    Ok(cases)
}

pub fn bench_checker_file(
    proto_wasm_path: &Path,
    corpus_path: &Path,
    cas_dir: Option<&Path>,
    fuel: u64,
) -> Result<CheckerBenchReport, String> {
    let wasm_bytes = fs::read(proto_wasm_path).map_err(|e| {
        format!(
            "failed to read prototype wasm {}: {e}",
            proto_wasm_path.display()
        )
    })?;
    let corpus = load_checker_corpus(corpus_path)?;
    let cas_core = match cas_dir {
        Some(dir) if dir.is_dir() => Some(
            Core::replay(dir)
                .map_err(|e| format!("failed to replay CAS {}: {e}", dir.display()))?,
        ),
        Some(dir) => return Err(format!("CAS directory does not exist: {}", dir.display())),
        None => None,
    };
    bench_checker_bytes(
        &proto_wasm_path.to_string_lossy(),
        &wasm_bytes,
        &corpus,
        cas_core.as_ref(),
        fuel,
    )
}

pub fn bench_checker_bytes(
    proto_label: &str,
    proto_wasm: &[u8],
    corpus: &[CheckerBenchCase],
    cas_core: Option<&Core>,
    fuel: u64,
) -> Result<CheckerBenchReport, String> {
    if corpus.is_empty() {
        return Err("checker-bench corpus must be non-empty".to_owned());
    }
    if fuel == 0 {
        return Err("checker-bench --fuel must be > 0".to_owned());
    }
    let proto_mod = parse_det_wasm(proto_wasm)
        .map_err(|e| format!("invalid prototype DetWasm module: {e:?}"))?;
    let proto_wasm_hash = sha256(proto_wasm);
    let mem_cfg = cas_core.map_or_else(VmMemoryConfig::default_4mib, |c| {
        let cfg = c.kernel().vm_mem_config();
        VmMemoryConfig {
            max_mem_pages: cfg.max_mem_pages,
            page_alloc_fuel: cfg.page_alloc_fuel,
        }
    });

    let mut baseline_refs = Vec::new();
    let mut baseline_mods: Vec<(u32, Hash, DetModule)> = Vec::new();
    if let Some(core) = cas_core {
        for reg in registered_wasm_checkers(core) {
            if let Some(resolved) = resolve_checker_by_hash(core, &reg.checker_hash) {
                if let Ok(raw) = core.get_wasm(&resolved.checker_hash) {
                    if let Ok(parsed) = parse_det_wasm(&raw) {
                        baseline_refs.push(BaselineCheckerRef {
                            checker_id: resolved.checker_id,
                            checker_hash: resolved.checker_hash,
                        });
                        baseline_mods.push((resolved.checker_id, resolved.checker_hash, parsed));
                    }
                }
            }
        }
    }

    let mut proto_scratch = VmScratch::new();
    let mut base_scratch = VmScratch::new();

    let mut positive_cases = 0usize;
    let mut negative_cases = 0usize;
    let mut true_positives = 0usize;
    let mut true_negatives = 0usize;
    let mut false_positives = 0usize;
    let mut false_negatives = 0usize;
    let mut fallbacks = 0usize;
    let mut total_cert_bytes = 0usize;
    let mut total_proto_check_fuel = 0u64;
    let mut total_baseline_check_fuel = 0u64;
    let mut results = Vec::with_capacity(corpus.len());

    for case in corpus {
        if case.expected_accept {
            positive_cases += 1;
        } else {
            negative_cases += 1;
        }
        total_cert_bytes = total_cert_bytes.saturating_add(case.cert_bytes);

        let run = eval_into_scratch(
            &mut proto_scratch,
            &proto_mod,
            &case.input_bytes,
            fuel,
            mem_cfg,
        );
        let proto_fuel = run.fuel_used;
        total_proto_check_fuel = total_proto_check_fuel.saturating_add(proto_fuel);

        let (verdict, return_code, trap, false_positive) = match run.outcome {
            VmOutcome::Ok(Some(Val::I32(1))) => {
                if case.expected_accept {
                    true_positives += 1;
                    ("accept".to_owned(), Some(1), None, false)
                } else {
                    false_positives += 1;
                    ("accept".to_owned(), Some(1), None, true)
                }
            }
            VmOutcome::Ok(Some(Val::I32(2))) => {
                fallbacks += 1;
                ("fallback".to_owned(), Some(2), None, false)
            }
            VmOutcome::Ok(Some(Val::I32(code))) => {
                if case.expected_accept {
                    false_negatives += 1;
                } else {
                    true_negatives += 1;
                }
                ("reject".to_owned(), Some(code as i32), None, false)
            }
            VmOutcome::Trap(t) => {
                if case.expected_accept {
                    false_negatives += 1;
                } else {
                    true_negatives += 1;
                }
                ("trap".to_owned(), None, Some(format!("{t:?}")), false)
            }
            _ => {
                if case.expected_accept {
                    false_negatives += 1;
                } else {
                    true_negatives += 1;
                }
                ("error".to_owned(), None, None, false)
            }
        };

        let baseline_fuel = if let Some(bf) = case.baseline_fuel {
            bf
        } else if !baseline_mods.is_empty() {
            let mut best: Option<u64> = None;
            for (_, _, bmod) in &baseline_mods {
                let brun = eval_into_scratch(
                    &mut base_scratch,
                    bmod,
                    &case.input_bytes,
                    fuel,
                    mem_cfg,
                );
                if matches!(brun.outcome, VmOutcome::Ok(Some(Val::I32(1)))) {
                    best = Some(best.map_or(brun.fuel_used, |prev| prev.min(brun.fuel_used)));
                }
            }
            if let Some(f) = best {
                f
            } else if let Some(ops) = case.baseline_proof_ops {
                ops.saturating_mul(64)
            } else {
                let first_run = eval_into_scratch(
                    &mut base_scratch,
                    &baseline_mods[0].2,
                    &case.input_bytes,
                    fuel,
                    mem_cfg,
                );
                first_run.fuel_used.max(1)
            }
        } else if let Some(ops) = case.baseline_proof_ops {
            ops.saturating_mul(64)
        } else {
            proto_fuel
        };

        total_baseline_check_fuel = total_baseline_check_fuel.saturating_add(baseline_fuel);

        results.push(CheckerBenchCaseResult {
            id: case.id.clone(),
            claim_label: case.claim_label.clone(),
            expected_accept: case.expected_accept,
            verdict,
            return_code,
            trap,
            proto_fuel,
            baseline_fuel,
            cert_bytes: case.cert_bytes,
            false_positive,
        });
    }

    let total_cases = corpus.len();
    let fallback_rate = fallbacks as f64 / total_cases as f64;
    let avg_cert_bytes = total_cert_bytes as f64 / total_cases as f64;
    let check_fuel_speedup = if total_proto_check_fuel > 0 {
        total_baseline_check_fuel as f64 / total_proto_check_fuel as f64
    } else {
        0.0
    };

    Ok(CheckerBenchReport {
        schema_version: CHECKER_BENCH_SCHEMA_VERSION,
        proto_wasm: proto_label.to_owned(),
        proto_wasm_hash,
        proto_code_size: proto_wasm.len(),
        fuel_limit: fuel,
        total_cases,
        positive_cases,
        negative_cases,
        true_positives,
        true_negatives,
        false_positives,
        false_negatives,
        fallbacks,
        fallback_rate,
        avg_cert_bytes,
        total_proto_check_fuel,
        total_baseline_check_fuel,
        check_fuel_speedup,
        sound_on_corpus: false_positives == 0,
        baseline_checkers: baseline_refs,
        cases: results,
    })
}

impl CheckerBenchReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(2048);
        let _ = write!(
            out,
            r#"{{"schema_version":{},"proto_wasm":"#,
            self.schema_version
        );
        push_json_escaped(&mut out, &self.proto_wasm);
        let _ = write!(
            out,
            r#","proto_wasm_hash":"{}","proto_code_size":{},"fuel_limit":{},"total_cases":{},"positive_cases":{},"negative_cases":{},"true_positives":{},"true_negatives":{},"false_positives":{},"false_negatives":{},"fallbacks":{},"fallback_rate":{},"avg_cert_bytes":{},"total_proto_check_fuel":{},"total_baseline_check_fuel":{},"check_fuel_speedup":{},"sound_on_corpus":{},"baseline_checkers":["#,
            to_hex(&self.proto_wasm_hash),
            self.proto_code_size,
            self.fuel_limit,
            self.total_cases,
            self.positive_cases,
            self.negative_cases,
            self.true_positives,
            self.true_negatives,
            self.false_positives,
            self.false_negatives,
            self.fallbacks,
            format_f64_json(self.fallback_rate),
            format_f64_json(self.avg_cert_bytes),
            self.total_proto_check_fuel,
            self.total_baseline_check_fuel,
            format_f64_json(self.check_fuel_speedup),
            if self.sound_on_corpus {
                "true"
            } else {
                "false"
            },
        );
        for (i, b) in self.baseline_checkers.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(
                out,
                r#"{{"checker_id":{},"checker_hash":"{}"}}"#,
                b.checker_id,
                to_hex(&b.checker_hash),
            );
        }
        out.push_str(r#"],"cases":["#);
        for (i, c) in self.cases.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(r#"{"id":"#);
            push_json_escaped(&mut out, &c.id);
            out.push_str(r#","claim_label":"#);
            match c.claim_label.as_deref() {
                Some(s) => push_json_escaped(&mut out, s),
                None => out.push_str("null"),
            }
            let _ = write!(
                out,
                r#","expected_accept":{},"verdict":"#,
                if c.expected_accept { "true" } else { "false" }
            );
            push_json_escaped(&mut out, &c.verdict);
            out.push_str(r#","return_code":"#);
            match c.return_code {
                Some(rc) => {
                    let _ = write!(out, "{rc}");
                }
                None => out.push_str("null"),
            }
            out.push_str(r#","trap":"#);
            match c.trap.as_deref() {
                Some(t) => push_json_escaped(&mut out, t),
                None => out.push_str("null"),
            }
            let _ = write!(
                out,
                r#","proto_fuel":{},"baseline_fuel":{},"cert_bytes":{},"false_positive":{}}}"#,
                c.proto_fuel,
                c.baseline_fuel,
                c.cert_bytes,
                if c.false_positive { "true" } else { "false" },
            );
        }
        out.push_str("]}");
        out
    }

    pub fn to_text(&self) -> String {
        format!(
            "checker-bench proto={} sound={} cases={} pos={} neg={} tp={} tn={} fp={} fn={} fallbacks={} fallback_rate={:.4} avg_cert_bytes={:.1} proto_fuel={} baseline_fuel={} speedup={:.2}x\n",
            self.proto_wasm,
            self.sound_on_corpus,
            self.total_cases,
            self.positive_cases,
            self.negative_cases,
            self.true_positives,
            self.true_negatives,
            self.false_positives,
            self.false_negatives,
            self.fallbacks,
            self.fallback_rate,
            self.avg_cert_bytes,
            self.total_proto_check_fuel,
            self.total_baseline_check_fuel,
            self.check_fuel_speedup,
        )
    }
}
