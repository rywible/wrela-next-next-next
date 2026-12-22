//! `DEFAULTS_AUDIT` (`op 0x04`, Lock 2 §6.1 + §6.7 + §7.3).
//!
//! Emits deterministic JSON + plain-English prose listing:
//! - Active defaults / `ProjectDefaults` digest
//! - Every `override` (with law, spec, reason)
//! - Every explicit relaxation (`override`, `choose`, `approx`, `terminal`, `allow_behavior`)
//! - Every `auth public` endpoint (machine, event, params)

use alloc::fmt::Write as _;
use alloc::string::String;
use alloc::vec::Vec;

use super::cnl::{render_expr_cnl, render_override_spec_cnl, render_type_cnl};
use super::hash_v2::bytes_to_hex;
use super::mir2::{decode_mir2, law_name, ErrorSpan, EventAuth, ProjectDefaults};

pub fn run_defaults_audit(
    pdf2_opt: Option<&[u8]>,
    machines: &[(String, Vec<u8>)],
) -> Result<(String, String), ErrorSpan> {
    let pdf = match pdf2_opt {
        Some(raw) => Some((ProjectDefaults::decode(raw)?, raw)),
        None => None,
    };

    let mut decoded = Vec::with_capacity(machines.len());
    for (path, mir_bytes) in machines {
        decoded.push((path.as_str(), decode_mir2(mir_bytes)?));
    }

    // Build deterministic JSON (Lock 2 §7.3: fixed key order, minimal escapes, LF, 1 trailing newline)
    let mut json = String::new();
    json.push_str(r#"{"schema_version":1,"digest_alg":"v2:sha512+sha3_512","defaults":"#);
    match &pdf {
        Some((pd, _)) => {
            let dig = bytes_to_hex(&pd.digest()?);
            json.push_str(r#"{"name":"#);
            push_json_str(&mut json, &pd.name);
            json.push_str(r#","digest":"#);
            push_json_str(&mut json, &dig);
            let _ = write!(json, r#","extra_laws":{}}}"#, pd.extras.len());
        }
        None => {
            json.push_str(r#"{"name":"SafeDefaultsV1","digest":"0","extra_laws":0}"#);
        }
    }

    // Overrides
    json.push_str(r#","overrides":["#);
    let mut ov_count = 0usize;
    for (path, m) in &decoded {
        for ov in &m.overrides {
            if ov_count > 0 {
                json.push(',');
            }
            ov_count += 1;
            json.push_str(r#"{"path":"#);
            push_json_str(&mut json, path);
            json.push_str(r#","machine":"#);
            push_json_str(&mut json, &m.name);
            json.push_str(r#","law":"#);
            push_json_str(&mut json, law_name(ov.law_id).unwrap_or("UnknownLaw"));
            json.push_str(r#","spec":"#);
            push_json_str(&mut json, &render_override_spec_cnl(&ov.spec));
            json.push_str(r#","reason":"#);
            push_json_str(&mut json, &ov.reason);
            json.push('}');
        }
    }
    json.push(']');

    // Explicit relaxations
    json.push_str(r#","explicit_relaxations":["#);
    let mut rx_count = 0usize;
    for (path, m) in &decoded {
        for rx in &m.relaxations {
            if rx_count > 0 {
                json.push(',');
            }
            rx_count += 1;
            json.push_str(r#"{"path":"#);
            push_json_str(&mut json, path);
            json.push_str(r#","machine":"#);
            push_json_str(&mut json, &m.name);
            json.push_str(r#","kind":"#);
            push_json_str(&mut json, rx.kind.as_str());
            json.push_str(r#","name":"#);
            push_json_str(&mut json, &rx.name);
            json.push_str(r#","condition":"#);
            push_json_str(&mut json, &render_expr_cnl(&rx.condition));
            json.push_str(r#","reason":"#);
            push_json_str(&mut json, &rx.reason);
            json.push('}');
        }
    }
    json.push(']');

    // Public auth endpoints
    json.push_str(r#","public_endpoints":["#);
    let mut pub_count = 0usize;
    for (path, m) in &decoded {
        for ev in &m.events {
            if matches!(ev.auth, EventAuth::Public) {
                if pub_count > 0 {
                    json.push(',');
                }
                pub_count += 1;
                json.push_str(r#"{"path":"#);
                push_json_str(&mut json, path);
                json.push_str(r#","machine":"#);
                push_json_str(&mut json, &m.name);
                json.push_str(r#","event":"#);
                push_json_str(&mut json, &ev.name);
                json.push_str(r#","params":["#);
                for (i, p) in ev.params.iter().enumerate() {
                    if i > 0 {
                        json.push(',');
                    }
                    let mut pdesc = String::new();
                    pdesc.push_str(&p.name);
                    pdesc.push_str(if p.is_secret { ": secret " } else { ": " });
                    pdesc.push_str(&render_type_cnl(&p.ty));
                    push_json_str(&mut json, &pdesc);
                }
                json.push_str("]}");
            }
        }
    }
    json.push(']');

    let _ = write!(
        json,
        r#","summary":{{"machines":{},"overrides":{},"explicit_relaxations":{},"public_endpoints":{}}}}}"#,
        decoded.len(),
        ov_count,
        rx_count,
        pub_count
    );
    json.push('\n');

    // Build deterministic plain-English prose
    let mut prose = String::new();
    match &pdf {
        Some((pd, _)) => {
            let _ = writeln!(
                prose,
                "# Defaults Audit ({}, {} extra pinned laws)",
                pd.name,
                pd.extras.len()
            );
        }
        None => {
            prose.push_str("# Defaults Audit (SafeDefaultsV1)\n");
        }
    }
    prose.push_str("## Overrides\n");
    if ov_count == 0 {
        prose.push_str("- None; all 14 SafeDefaultsV1 laws hold across all audited machines.\n");
    } else {
        for (path, m) in &decoded {
            for ov in &m.overrides {
                let _ = writeln!(
                    prose,
                    "- `{}` (`{}`): Overrides `{}` with `{}` because \"{}\".",
                    m.name,
                    path,
                    law_name(ov.law_id).unwrap_or("UnknownLaw"),
                    render_override_spec_cnl(&ov.spec),
                    ov.reason
                );
            }
        }
    }
    prose.push_str("## Explicit Relaxations\n");
    if rx_count == 0 {
        prose.push_str("- None.\n");
    } else {
        for (path, m) in &decoded {
            for rx in &m.relaxations {
                let _ = writeln!(
                    prose,
                    "- `{}` (`{}`): Relax {} `{}` when `{}` because \"{}\".",
                    m.name,
                    path,
                    rx.kind.as_str(),
                    rx.name,
                    render_expr_cnl(&rx.condition),
                    rx.reason
                );
            }
        }
    }
    prose.push_str("## Public Endpoints\n");
    if pub_count == 0 {
        prose.push_str("- None.\n");
    } else {
        for (path, m) in &decoded {
            for ev in &m.events {
                if matches!(ev.auth, EventAuth::Public) {
                    let _ = writeln!(prose, "- `{}`.`{}` (`{}`): auth public.", m.name, ev.name, path);
                }
            }
        }
    }

    Ok((json, prose))
}

pub fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
