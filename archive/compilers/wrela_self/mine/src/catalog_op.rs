//! Op `0x05 CATALOG_OP` (Lock 2 §6.4): `0 sync`, `1 query`, `2 show`, `3 queue`, `4 validate`.
//! Emits strictly `0x09 CATALOG_ENTRY` and `0x07 EMIT_JSON`. NEVER targets `archive/catalog/curated/`!

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

use crate::json::{escape_json_str, parse_json, push_u64_json, JsonVal};
use crate::wire::{
    validate_mine_catalog_out_path, BinReader, BinWriter, MineAuthorityGate, WireError,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum CatalogSubOp {
    Sync = 0,
    Query = 1,
    Show = 2,
    Queue = 3,
    Validate = 4,
}

impl CatalogSubOp {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Sync),
            1 => Some(Self::Query),
            2 => Some(Self::Show),
            3 => Some(Self::Queue),
            4 => Some(Self::Validate),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogOpRequest {
    pub sub_op: CatalogSubOp,
    /// Output path for `sync` (`"-"` or relative path; `archive/catalog/curated/` is forbidden!).
    pub out_path: String,
    /// Query / show filter string (name, hash prefix, or tag).
    pub filter: String,
    pub max_axioms: u32,
    pub limit: u32,
    /// Coordinator-supplied `mechanical.jsonl` bytes (zero `READ_FILE` or `CORE_QUERY` by `mine`).
    pub mechanical_jsonl: Vec<u8>,
    /// Coordinator-supplied curated cards `(rel_path, json_bytes)` (advisory / validate-only).
    pub curated_cards: Vec<(String, Vec<u8>)>,
}

impl CatalogOpRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(self.mechanical_jsonl.len() + 128);
        w.push_u8(self.sub_op as u8);
        w.push_str(&self.out_path);
        w.push_str(&self.filter);
        w.push_le32(self.max_axioms);
        w.push_le32(self.limit);
        w.push_bytes(&self.mechanical_jsonl);
        w.push_le32(self.curated_cards.len() as u32);
        for (p, b) in &self.curated_cards {
            w.push_str(p);
            w.push_bytes(b);
        }
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let sub = r.read_u8()?;
        let sub_op = CatalogSubOp::from_u8(sub).ok_or(WireError::UnknownTag(sub))?;
        let out_path = r.read_str()?;
        let filter = r.read_str()?;
        let max_axioms = r.read_le32()?;
        let limit = r.read_le32()?;
        let mechanical_jsonl = r.read_bytes()?.to_vec();
        let nc = r.read_le32()? as usize;
        let mut curated_cards = Vec::with_capacity(nc.min(4096));
        for _ in 0..nc {
            let p = r.read_str()?;
            let b = r.read_bytes()?.to_vec();
            curated_cards.push((p, b));
        }
        r.expect_eof()?;
        Ok(Self {
            sub_op,
            out_path,
            filter,
            max_axioms,
            limit,
            mechanical_jsonl,
            curated_cards,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MechanicalRecord {
    pub entry_id: u64,
    pub thm_hash: String,
    pub used_axioms: u32,
    pub reuse_count: u32,
    pub proof_scope: String,
    pub canonical_statement: String,
    pub head_symbols: Vec<String>,
    pub used_thms: Vec<String>,
    pub raw_line: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CuratedCardInfo {
    pub path: String,
    pub thm_hash: String,
    pub canonical_name: String,
    pub meaning: String,
    pub tags: Vec<String>,
}

fn parse_mechanical_jsonl(bytes: &[u8]) -> Vec<MechanicalRecord> {
    let text = String::from_utf8_lossy(bytes);
    let mut out = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Ok(val) = parse_json(trimmed) else {
            continue;
        };
        let entry_id = val.get("entry_id").and_then(JsonVal::as_u64).unwrap_or(0);
        let thm_hash = val
            .get("thm_hash")
            .and_then(JsonVal::as_str)
            .unwrap_or("")
            .to_owned();
        if thm_hash.is_empty() {
            continue;
        }
        let used_axioms = val.get("used_axioms").and_then(JsonVal::as_u64).unwrap_or(0) as u32;
        let reuse_count = val.get("reuse_count").and_then(JsonVal::as_u64).unwrap_or(0) as u32;
        let proof_scope = val
            .get("proof_scope")
            .and_then(JsonVal::as_str)
            .unwrap_or("deductive")
            .to_owned();
        let canonical_statement = val
            .get("canonical_statement")
            .and_then(JsonVal::as_str)
            .unwrap_or("")
            .to_owned();
        let head_symbols: Vec<String> = val
            .get("head_symbols")
            .and_then(JsonVal::as_arr)
            .map(|arr| {
                arr.iter()
                    .filter_map(JsonVal::as_str)
                    .map(str::to_owned)
                    .collect()
            })
            .unwrap_or_default();
        let used_thms: Vec<String> = val
            .get("used_thms")
            .and_then(JsonVal::as_arr)
            .map(|arr| {
                arr.iter()
                    .filter_map(JsonVal::as_str)
                    .map(str::to_owned)
                    .collect()
            })
            .unwrap_or_default();
        out.push(MechanicalRecord {
            entry_id,
            thm_hash,
            used_axioms,
            reuse_count,
            proof_scope,
            canonical_statement,
            head_symbols,
            used_thms,
            raw_line: trimmed.to_owned(),
        });
    }
    out
}

fn parse_curated_cards(cards: &[(String, Vec<u8>)]) -> (BTreeMap<String, CuratedCardInfo>, Vec<String>) {
    let mut map = BTreeMap::new();
    let mut parse_errors = Vec::new();
    for (path, raw) in cards {
        let Ok(text) = std::str::from_utf8(raw) else {
            parse_errors.push(format!("{path}: invalid utf8"));
            continue;
        };
        let Ok(val) = parse_json(text) else {
            parse_errors.push(format!("{path}: invalid json"));
            continue;
        };
        let thm_hash = val
            .get("thm_hash")
            .and_then(JsonVal::as_str)
            .unwrap_or("")
            .to_owned();
        let canonical_name = val
            .get("canonical_name")
            .and_then(JsonVal::as_str)
            .unwrap_or("")
            .to_owned();
        let meaning = val
            .get("meaning")
            .and_then(JsonVal::as_str)
            .unwrap_or("")
            .to_owned();
        let tags: Vec<String> = val
            .get("tags")
            .and_then(JsonVal::as_arr)
            .map(|arr| {
                arr.iter()
                    .filter_map(JsonVal::as_str)
                    .map(str::to_owned)
                    .collect()
            })
            .unwrap_or_default();
        if thm_hash.is_empty() || canonical_name.is_empty() {
            parse_errors.push(format!("{path}: missing thm_hash or canonical_name"));
            continue;
        }
        map.insert(
            thm_hash.clone(),
            CuratedCardInfo {
                path: path.clone(),
                thm_hash,
                canonical_name,
                meaning,
                tags,
            },
        );
    }
    (map, parse_errors)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogOpReport {
    pub sub_op: CatalogSubOp,
    pub ok: bool,
    pub json: String,
    pub fuel_used: u64,
}

/// Execute `0x05 CATALOG_OP` (`sync`/`query`/`show`/`queue`/`validate`).
/// Enforces `C_MINE_NON_AUTHORITY` and rejects any `CATALOG_ENTRY` targeting `archive/catalog/curated/`.
pub fn run_catalog_op(
    req: &CatalogOpRequest,
    gate: &mut MineAuthorityGate,
) -> Result<(CatalogOpReport, u64), WireError> {
    let mut records = parse_mechanical_jsonl(&req.mechanical_jsonl);
    let (curated, card_errors) = parse_curated_cards(&req.curated_cards);
    let fuel_used = (records.len() as u64 * 4).saturating_add(curated.len() as u64 * 4).max(1);
    let limit = (req.limit as usize).clamp(1, 256);

    match req.sub_op {
        CatalogSubOp::Sync => {
            // Strictly enforce write path policy + ban on archive/catalog/curated/!
            validate_mine_catalog_out_path(&req.out_path)?;
            records.sort_by(|a, b| a.entry_id.cmp(&b.entry_id).then_with(|| a.thm_hash.cmp(&b.thm_hash)));
            let mut canonical_out = String::new();
            for rec in &records {
                canonical_out.push_str(&rec.raw_line);
                canonical_out.push('\n');
            }
            gate.emit_catalog_entry(&req.out_path, canonical_out.as_bytes())?;
            let mut json = String::with_capacity(256);
            json.push_str("{\"schema_version\":1,\"digest_alg\":");
            escape_json_str(DIGEST_ALG_NAME_V2, &mut json);
            json.push_str(",\"op\":\"sync\",\"out\":");
            escape_json_str(&req.out_path, &mut json);
            json.push_str(&format!(",\"entries_synced\":{},\"fuel_used\":", records.len()));
            push_u64_json(fuel_used, &mut json);
            json.push_str("}\n");
            gate.emit_json(1, &json)?;
            Ok((
                CatalogOpReport {
                    sub_op: CatalogSubOp::Sync,
                    ok: true,
                    json,
                    fuel_used,
                },
                fuel_used,
            ))
        }
        CatalogSubOp::Query => {
            let needle = req.filter.to_ascii_lowercase();
            let mut matched: Vec<&MechanicalRecord> = records
                .iter()
                .filter(|r| r.used_axioms <= req.max_axioms)
                .filter(|r| {
                    if needle.is_empty() {
                        return true;
                    }
                    let c_hit = curated.get(&r.thm_hash).is_some_and(|c| {
                        c.canonical_name.to_ascii_lowercase().contains(&needle)
                            || c.tags.iter().any(|t| t.to_ascii_lowercase().contains(&needle))
                    });
                    c_hit
                        || r.thm_hash.to_ascii_lowercase().contains(&needle)
                        || r.canonical_statement.to_ascii_lowercase().contains(&needle)
                        || r.head_symbols.iter().any(|h| h.to_ascii_lowercase().contains(&needle))
                })
                .collect();
            matched.sort_by(|a, b| {
                (Reverse(a.reuse_count), a.used_axioms, a.entry_id, &a.thm_hash)
                    .cmp(&(Reverse(b.reuse_count), b.used_axioms, b.entry_id, &b.thm_hash))
            });
            matched.truncate(limit);

            let mut json = String::with_capacity(512);
            json.push_str("{\"schema_version\":1,\"digest_alg\":");
            escape_json_str(DIGEST_ALG_NAME_V2, &mut json);
            json.push_str(",\"op\":\"query\",\"total_corpus\":");
            json.push_str(&records.len().to_string());
            json.push_str(",\"hits\":[");
            for (i, r) in matched.iter().enumerate() {
                if i > 0 {
                    json.push(',');
                }
                json.push_str(&format!("{{\"entry_id\":{},\"thm_hash\":", r.entry_id));
                escape_json_str(&r.thm_hash, &mut json);
                json.push_str(&format!(
                    ",\"used_axioms\":{},\"reuse_count\":{},\"canonical_name\":",
                    r.used_axioms, r.reuse_count
                ));
                match curated.get(&r.thm_hash) {
                    Some(c) => escape_json_str(&c.canonical_name, &mut json),
                    None => json.push_str("null"),
                }
                json.push_str(",\"curated_advisory\":true}");
            }
            json.push_str("],\"fuel_used\":");
            push_u64_json(fuel_used, &mut json);
            json.push_str("}\n");
            gate.emit_json(1, &json)?;
            Ok((
                CatalogOpReport {
                    sub_op: CatalogSubOp::Query,
                    ok: true,
                    json,
                    fuel_used,
                },
                fuel_used,
            ))
        }
        CatalogSubOp::Show => {
            let needle = req.filter.trim();
            let found = records.iter().find(|r| {
                r.thm_hash.starts_with(needle)
                    || curated
                        .get(&r.thm_hash)
                        .is_some_and(|c| c.canonical_name == needle)
            });
            let mut json = String::with_capacity(512);
            json.push_str("{\"schema_version\":1,\"digest_alg\":");
            escape_json_str(DIGEST_ALG_NAME_V2, &mut json);
            json.push_str(",\"op\":\"show\",\"found\":");
            match found {
                None => {
                    json.push_str("false,\"entry\":null,\"fuel_used\":");
                    push_u64_json(fuel_used, &mut json);
                    json.push_str("}\n");
                }
                Some(r) => {
                    json.push_str(&format!(
                        "true,\"entry\":{{\"entry_id\":{},\"thm_hash\":",
                        r.entry_id
                    ));
                    escape_json_str(&r.thm_hash, &mut json);
                    json.push_str(&format!(
                        ",\"used_axioms\":{},\"reuse_count\":{},\"canonical_statement\":",
                        r.used_axioms, r.reuse_count
                    ));
                    escape_json_str(&r.canonical_statement, &mut json);
                    json.push_str(",\"curated_advisory\":true,\"canonical_name\":");
                    match curated.get(&r.thm_hash) {
                        Some(c) => escape_json_str(&c.canonical_name, &mut json),
                        None => json.push_str("null"),
                    }
                    json.push_str("},\"fuel_used\":");
                    push_u64_json(fuel_used, &mut json);
                    json.push_str("}\n");
                }
            }
            gate.emit_json(1, &json)?;
            Ok((
                CatalogOpReport {
                    sub_op: CatalogSubOp::Show,
                    ok: found.is_some(),
                    json,
                    fuel_used,
                },
                fuel_used,
            ))
        }
        CatalogSubOp::Queue => {
            // Blinded mathematical dossiers for Step 2 Blind Curators (ZERO file paths/commits/prose)
            let mut uncurated: Vec<&MechanicalRecord> = records
                .iter()
                .filter(|r| !curated.contains_key(&r.thm_hash))
                .collect();
            uncurated.sort_by(|a, b| {
                (Reverse(a.reuse_count), a.used_axioms, a.entry_id, &a.thm_hash)
                    .cmp(&(Reverse(b.reuse_count), b.used_axioms, b.entry_id, &b.thm_hash))
            });
            uncurated.truncate(limit);

            let mut json = String::with_capacity(512);
            json.push_str("{\"schema_version\":1,\"digest_alg\":");
            escape_json_str(DIGEST_ALG_NAME_V2, &mut json);
            json.push_str(",\"op\":\"queue\",\"blinded\":true,\"dossiers\":[");
            for (i, r) in uncurated.iter().enumerate() {
                if i > 0 {
                    json.push(',');
                }
                json.push_str("{\"thm_hash\":");
                escape_json_str(&r.thm_hash, &mut json);
                json.push_str(&format!(
                    ",\"used_axioms\":{},\"reuse_count\":{},\"canonical_statement\":",
                    r.used_axioms, r.reuse_count
                ));
                escape_json_str(&r.canonical_statement, &mut json);
                json.push_str(",\"used_thms\":[");
                for (j, ut) in r.used_thms.iter().enumerate() {
                    if j > 0 {
                        json.push(',');
                    }
                    escape_json_str(ut, &mut json);
                }
                json.push_str("]}");
            }
            json.push_str("],\"fuel_used\":");
            push_u64_json(fuel_used, &mut json);
            json.push_str("}\n");
            gate.emit_json(1, &json)?;
            Ok((
                CatalogOpReport {
                    sub_op: CatalogSubOp::Queue,
                    ok: true,
                    json,
                    fuel_used,
                },
                fuel_used,
            ))
        }
        CatalogSubOp::Validate => {
            let mech_hashes: BTreeSet<&str> = records.iter().map(|r| r.thm_hash.as_str()).collect();
            let mut errors = card_errors;
            let mut verified_cards = 0usize;
            for (h, info) in &curated {
                if !mech_hashes.contains(h.as_str()) {
                    errors.push(format!("{}: orphan thm_hash {} not in mechanical.jsonl", info.path, h));
                } else {
                    verified_cards += 1;
                }
            }
            let ok = errors.is_empty();
            let mut json = String::with_capacity(512);
            json.push_str("{\"schema_version\":1,\"digest_alg\":");
            escape_json_str(DIGEST_ALG_NAME_V2, &mut json);
            json.push_str(&format!(
                ",\"op\":\"validate\",\"ok\":{},\"mechanical_entries\":{},\"curated_verified\":{},\"errors\":[",
                ok,
                records.len(),
                verified_cards
            ));
            for (i, e) in errors.iter().enumerate() {
                if i > 0 {
                    json.push(',');
                }
                escape_json_str(e, &mut json);
            }
            json.push_str("],\"fuel_used\":");
            push_u64_json(fuel_used, &mut json);
            json.push_str("}\n");
            gate.emit_json(1, &json)?;
            Ok((
                CatalogOpReport {
                    sub_op: CatalogSubOp::Validate,
                    ok,
                    json,
                    fuel_used,
                },
                fuel_used,
            ))
        }
    }
}
