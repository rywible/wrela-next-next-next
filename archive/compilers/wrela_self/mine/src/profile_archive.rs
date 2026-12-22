//! Op `0x06 PROFILE_ARCHIVE` (Lock 2 §6.4): ranks top replay `ProofOp`/fuel hogs,
//! highest-fan-in lemmas, and worst search/fallback families (`<= 250 ms`).

use std::cmp::Reverse;
use std::collections::BTreeMap;

use holw_sdk::v2::DIGEST_ALG_NAME_V2;

use crate::json::{escape_json_str, push_u64_json};
use crate::wire::{BinReader, BinWriter, MineAuthorityGate, WireError};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchiveEntrySample {
    pub entry_id: u64,
    pub thm_hash_16: String,
    pub family: String,
    pub proof_ops: u32,
    pub replay_fuel: u64,
    pub reuse_count: u32,
    pub used_fallback: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileArchiveRequest {
    pub top_k: u32,
    pub samples: Vec<ArchiveEntrySample>,
}

impl ProfileArchiveRequest {
    pub fn encode(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(64 + self.samples.len() * 64);
        w.push_le32(self.top_k);
        w.push_le32(self.samples.len() as u32);
        for s in &self.samples {
            w.push_le64(s.entry_id);
            w.push_str(&s.thm_hash_16);
            w.push_str(&s.family);
            w.push_le32(s.proof_ops);
            w.push_le64(s.replay_fuel);
            w.push_le32(s.reuse_count);
            w.push_u8(u8::from(s.used_fallback));
        }
        w.into_bytes()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = BinReader::new(bytes);
        let top_k = r.read_le32()?;
        let n = r.read_le32()? as usize;
        let mut samples = Vec::with_capacity(n.min(65_536));
        for _ in 0..n {
            let entry_id = r.read_le64()?;
            let thm_hash_16 = r.read_str()?;
            let family = r.read_str()?;
            let proof_ops = r.read_le32()?;
            let replay_fuel = r.read_le64()?;
            let reuse_count = r.read_le32()?;
            let used_fallback = r.read_u8()? != 0;
            samples.push(ArchiveEntrySample {
                entry_id,
                thm_hash_16,
                family,
                proof_ops,
                replay_fuel,
                reuse_count,
                used_fallback,
            });
        }
        r.expect_eof()?;
        Ok(Self { top_k, samples })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FamilyProfile {
    pub family: String,
    pub total_entries: u32,
    pub total_replay_fuel: u64,
    pub fallbacks: u32,
    pub fallback_rate_bps: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProfileArchiveReport {
    pub total_entries: usize,
    pub total_replay_fuel: u64,
    pub top_fuel_hogs: Vec<ArchiveEntrySample>,
    pub top_fan_in_lemmas: Vec<ArchiveEntrySample>,
    pub worst_families: Vec<FamilyProfile>,
    pub fuel_used: u64,
}

impl ProfileArchiveReport {
    pub fn to_json(&self) -> String {
        let mut out = String::with_capacity(512);
        out.push_str("{\"schema_version\":1,\"digest_alg\":");
        escape_json_str(DIGEST_ALG_NAME_V2, &mut out);
        out.push_str(&format!(",\"total_entries\":{},\"total_replay_fuel\":", self.total_entries));
        push_u64_json(self.total_replay_fuel, &mut out);
        out.push_str(",\"top_fuel_hogs\":[");
        for (i, s) in self.top_fuel_hogs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!("{{\"entry_id\":{},\"thm_hash_16\":", s.entry_id));
            escape_json_str(&s.thm_hash_16, &mut out);
            out.push_str(",\"family\":");
            escape_json_str(&s.family, &mut out);
            out.push_str(&format!(",\"proof_ops\":{},\"replay_fuel\":", s.proof_ops));
            push_u64_json(s.replay_fuel, &mut out);
            out.push('}');
        }
        out.push_str("],\"top_fan_in_lemmas\":[");
        for (i, s) in self.top_fan_in_lemmas.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!("{{\"entry_id\":{},\"thm_hash_16\":", s.entry_id));
            escape_json_str(&s.thm_hash_16, &mut out);
            out.push_str(&format!(",\"reuse_count\":{}}}", s.reuse_count));
        }
        out.push_str("],\"worst_families\":[");
        for (i, fam) in self.worst_families.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"family\":");
            escape_json_str(&fam.family, &mut out);
            out.push_str(&format!(
                ",\"total_entries\":{},\"fallbacks\":{},\"fallback_rate_bps\":{},\"total_replay_fuel\":",
                fam.total_entries, fam.fallbacks, fam.fallback_rate_bps
            ));
            push_u64_json(fam.total_replay_fuel, &mut out);
            out.push('}');
        }
        out.push_str("],\"fuel_used\":");
        push_u64_json(self.fuel_used, &mut out);
        out.push_str("}\n");
        out
    }
}

/// Execute `0x06 PROFILE_ARCHIVE` deterministically (BTree-ordered, total tie-breaking).
pub fn run_profile_archive(
    req: &ProfileArchiveRequest,
    gate: &mut MineAuthorityGate,
) -> Result<(ProfileArchiveReport, u64), WireError> {
    let k = (req.top_k as usize).clamp(1, 32);
    let mut total_replay_fuel = 0u64;
    let mut fam_acc: BTreeMap<String, (u32, u64, u32)> = BTreeMap::new();

    for s in &req.samples {
        total_replay_fuel = total_replay_fuel.saturating_add(s.replay_fuel);
        let ent = fam_acc.entry(s.family.clone()).or_insert((0, 0, 0));
        ent.0 += 1;
        ent.1 = ent.1.saturating_add(s.replay_fuel);
        if s.used_fallback {
            ent.2 += 1;
        }
    }

    let mut hogs = req.samples.clone();
    hogs.sort_by(|a, b| {
        (Reverse(a.replay_fuel), Reverse(a.proof_ops), a.entry_id, &a.thm_hash_16)
            .cmp(&(Reverse(b.replay_fuel), Reverse(b.proof_ops), b.entry_id, &b.thm_hash_16))
    });
    hogs.truncate(k);

    let mut fan_in = req.samples.clone();
    fan_in.sort_by(|a, b| {
        (Reverse(a.reuse_count), a.entry_id, &a.thm_hash_16)
            .cmp(&(Reverse(b.reuse_count), b.entry_id, &b.thm_hash_16))
    });
    fan_in.truncate(k);

    let mut worst_families: Vec<FamilyProfile> = fam_acc
        .into_iter()
        .map(|(family, (total_entries, fam_fuel, fallbacks))| {
            let bps = if total_entries == 0 {
                0
            } else {
                ((u64::from(fallbacks) * 10_000) / u64::from(total_entries)) as u32
            };
            FamilyProfile {
                family,
                total_entries,
                total_replay_fuel: fam_fuel,
                fallbacks,
                fallback_rate_bps: bps,
            }
        })
        .collect();
    worst_families.sort_by(|a, b| {
        (Reverse(a.fallback_rate_bps), Reverse(a.total_replay_fuel), &a.family)
            .cmp(&(Reverse(b.fallback_rate_bps), Reverse(b.total_replay_fuel), &b.family))
    });
    worst_families.truncate(k);

    let fuel_used = (req.samples.len() as u64 * 6).max(1);
    let report = ProfileArchiveReport {
        total_entries: req.samples.len(),
        total_replay_fuel,
        top_fuel_hogs: hogs,
        top_fan_in_lemmas: fan_in,
        worst_families,
        fuel_used,
    };
    gate.emit_json(1, &report.to_json())?;
    Ok((report, fuel_used))
}
