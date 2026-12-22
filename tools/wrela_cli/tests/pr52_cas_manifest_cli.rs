#![forbid(unsafe_code)]

//! PR-52 Step 2 verification for durable `archive/cas/manifest.json` and
//! `wrela cas publish` / `wrela cas fetch [--verify-genesis]`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::seed_fresh_store_with_theories;
use archive_policy::parse_json_value;
use holw_core::seed::{seed_binary_path, SeedCore, SeedError};
use holw_sdk::cas::CasStore;
use holw_sdk::core::Core;
use holw_sdk::hol::HolArena;
use holw_sdk::holb::decode_holb;
use holw_sdk::v2::{
    encode_holb_v2_from_legacy, hash_v2_thm_from_legacy, hv2_chk, hv2_file_untagged, hv2_holb,
    hv2_ledger, hv2_reg, Digest128, V2Error, V2LedgerRecord, DIGEST_ALG_NAME_V2, LEDGER_KIND_CHK,
    LEDGER_KIND_HOLB, LEDGER_KIND_REG, LEDGER_RECORD_BYTES,
};
use wrela_cli::cas_cli::{
    CasBlobKind, CasManifest, CasManifestBlob, CAS_MANIFEST_SCHEMA_VERSION, DEFAULT_RELEASE_TAG,
};

const FOUNDATIONAL_0X07: u32 = 0x07;
static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let n = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_pr52_cas_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn wrela_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wrela")
}

fn run_wrela(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(wrela_bin())
        .args(args)
        .output()
        .expect("spawn wrela binary");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn flip_first_hex_char(s: &str) -> String {
    let mut b = s.as_bytes().to_vec();
    b[0] = if b[0] == b'0' { b'1' } else { b'0' };
    String::from_utf8(b).expect("valid utf8")
}

/// Builds the canonical deterministic `holw-seed`-admitted v2 genesis CAS corpus
/// from the pure `0x07` Wrela prelude + seeded theories.
fn build_deterministic_genesis_v2_cas(v2_cas_dir: &Path) -> (String, u64) {
    let tmp = TempDir::new("legacy_seed");
    let legacy_cas = tmp.path().join("legacy_cas");
    {
        let mut core = Core::open(&legacy_cas).expect("open legacy CAS");
        seed_fresh_store_with_theories(&mut core).expect("seed fresh store with theories");
        assert_eq!(core.conditional_checker_bridges().len(), 0);
    }

    let core = Core::replay(&legacy_cas).expect("replay legacy CAS");
    let cas = CasStore::open(&legacy_cas).expect("open legacy CasStore");

    let mut seed = SeedCore::spawn().expect("spawn live holw-seed");
    let mut legacy_to_v2: HashMap<[u8; 32], Digest128> = HashMap::new();
    let mut skipped_legacy: HashSet<[u8; 32]> = HashSet::new();

    let v2_root = v2_cas_dir.join("v2");
    fs::create_dir_all(&v2_root).expect("create v2 root");

    let mut ledger_bytes = Vec::new();
    for entry in core.entries() {
        if (entry.used_axioms & !FOUNDATIONAL_0X07) != 0 {
            skipped_legacy.insert(entry.thm_hash);
            continue;
        }
        let Ok(legacy_blob) = cas.get_holb(&entry.proof_hash) else {
            skipped_legacy.insert(entry.thm_hash);
            continue;
        };
        let mut arena = HolArena::new();
        let ops = decode_holb(&mut arena, &legacy_blob).expect("decode legacy holb");
        let v2_blob = match encode_holb_v2_from_legacy(&arena, &ops, |h| {
            if let Some(&d) = legacy_to_v2.get(h) {
                return Ok(d);
            }
            if skipped_legacy.contains(h) {
                return Err(V2Error::LegacyBuiltinForbidden(0));
            }
            let thm = core.kernel().get_thm(h).ok_or_else(|| {
                V2Error::InvalidArg("missing prerequisite theorem in legacy kernel".into())
            })?;
            let d = hash_v2_thm_from_legacy(core.kernel().arena(), thm.concl)?;
            if seed.has_thm(&d.0).unwrap_or(false) {
                Ok(d)
            } else {
                Err(V2Error::LegacyBuiltinForbidden(0))
            }
        }) {
            Ok(b) => b,
            Err(V2Error::LegacyBuiltinForbidden(_)) => {
                skipped_legacy.insert(entry.thm_hash);
                continue;
            }
            Err(e) => panic!("transcode entry {} to v2 holb failed: {e}", entry.entry_id),
        };

        let (v2_digest, rec) = match seed.admit_holb(&v2_blob) {
            Ok(pair) => pair,
            Err(SeedError::Kernel(-3)) => {
                skipped_legacy.insert(entry.thm_hash);
                continue;
            }
            Err(e) => panic!("SeedCore rejected entry {}: {e}", entry.entry_id),
        };
        legacy_to_v2.insert(entry.thm_hash, Digest128(v2_digest));

        let h64 = hex_encode(&rec[16..80]);
        let shard_dir = v2_root.join(&h64[..2]);
        fs::create_dir_all(&shard_dir).expect("create shard dir");
        let blob_path = shard_dir.join(format!("{}.holb", &h64[2..]));
        fs::write(&blob_path, &v2_blob).expect("write v2 holb blob");
        ledger_bytes.extend_from_slice(&rec);
    }

    let (tip, entries) = seed.tip().expect("SeedCore tip");
    seed.close().expect("close SeedCore");
    fs::write(v2_root.join("ledger.bin"), &ledger_bytes).expect("write v2/ledger.bin");
    (hex_encode(&tip), entries)
}

/// Minimal pure-Rust GNU/ustar tar builder for crafting exact positive and adversarial archives.
struct RawTarEntry<'a> {
    path: &'a str,
    typeflag: u8,
    linkname: &'a str,
    data: &'a [u8],
}

fn write_tar_header(buf: &mut Vec<u8>, name: &str, typeflag: u8, size: usize, linkname: &str) {
    let mut hdr = [0u8; 512];
    let nb = name.as_bytes();
    assert!(nb.len() <= 100, "caller must emit GNU longname for paths > 100B");
    hdr[..nb.len()].copy_from_slice(nb);
    hdr[100..108].copy_from_slice(b"0000644\0");
    hdr[108..116].copy_from_slice(b"0000000\0");
    hdr[116..124].copy_from_slice(b"0000000\0");
    let sz_oct = format!("{size:011o}\0");
    hdr[124..136].copy_from_slice(sz_oct.as_bytes());
    hdr[136..148].copy_from_slice(b"00000000000\0");
    hdr[148..156].copy_from_slice(b"        ");
    hdr[156] = typeflag;
    let lb = linkname.as_bytes();
    assert!(lb.len() <= 100);
    hdr[157..157 + lb.len()].copy_from_slice(lb);
    hdr[257..263].copy_from_slice(b"ustar ");
    hdr[263..265].copy_from_slice(b" \0");

    let cksum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
    let ck_str = format!("{cksum:06o}\0 ");
    hdr[148..156].copy_from_slice(ck_str.as_bytes());
    buf.extend_from_slice(&hdr);
}

fn push_padded(buf: &mut Vec<u8>, data: &[u8]) {
    buf.extend_from_slice(data);
    let rem = data.len() % 512;
    if rem != 0 {
        buf.resize(buf.len() + (512 - rem), 0);
    }
}

fn build_tar_zst(entries: &[RawTarEntry<'_>], out_path: &Path) -> Digest128 {
    let mut tar = Vec::new();
    for e in entries {
        if e.path.len() > 100 {
            let mut long_bytes = e.path.as_bytes().to_vec();
            long_bytes.push(0);
            write_tar_header(&mut tar, "././@LongLink", b'L', long_bytes.len(), "");
            push_padded(&mut tar, &long_bytes);
            let short = &e.path[..100];
            write_tar_header(&mut tar, short, e.typeflag, e.data.len(), e.linkname);
        } else {
            write_tar_header(&mut tar, e.path, e.typeflag, e.data.len(), e.linkname);
        }
        if !e.data.is_empty() {
            push_padded(&mut tar, e.data);
        }
    }
    tar.resize(tar.len() + 1024, 0);

    let mut child = Command::new("zstd")
        .args(["-q", "--no-progress", "-T1", "-f", "-o"])
        .arg(out_path)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn zstd");
    {
        let mut stdin = child.stdin.take().expect("zstd stdin");
        stdin.write_all(&tar).expect("write tar to zstd");
    }
    let out = child.wait_with_output().expect("wait zstd");
    assert!(
        out.status.success(),
        "zstd failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let archive_bytes = fs::read(out_path).expect("read compressed archive");
    hv2_file_untagged(&archive_bytes)
}

#[test]
fn pr52_cas_publish_fetch_roundtrip_deterministic_and_scratch_pruning() {
    let root = TempDir::new("roundtrip");
    let src_cas = root.path().join("src_cas");
    let (expected_tip, expected_entries) = build_deterministic_genesis_v2_cas(&src_cas);
    assert!(
        expected_entries >= 80,
        "expected >= 80 genesis entries, got {expected_entries}"
    );

    // Plant unreachable 3b scratch inside `src_cas` — `publish` MUST prune all of it!
    fs::write(src_cas.join("conjectures.jsonl"), b"{\"scratch\":true}\n")
        .expect("write scratch conjectures");
    fs::write(src_cas.join("v2").join("scratch.tmp"), b"unreferenced")
        .expect("write scratch.tmp");
    let fake_shard = src_cas.join("v2").join("ff");
    fs::create_dir_all(&fake_shard).expect("create fake shard");
    let fake_blob_name = format!("{}.holb", "f".repeat(126));
    fs::write(fake_shard.join(&fake_blob_name), b"orphan blob").expect("write orphan blob");

    let pack1 = root.path().join("wrela-cas-v0.4.0-m3.tar.zst");
    let manifest1 = root.path().join("manifest1.json");
    let src_s = src_cas.to_string_lossy().into_owned();
    let pack1_s = pack1.to_string_lossy().into_owned();
    let manifest1_s = manifest1.to_string_lossy().into_owned();

    // Run 1: `wrela cas publish --json`
    let (c1, out1, err1) = run_wrela(&[
        "cas",
        "publish",
        "--cas",
        &src_s,
        "--out",
        &pack1_s,
        "--manifest",
        &manifest1_s,
        "--tag",
        DEFAULT_RELEASE_TAG,
        "--json",
    ]);
    assert_eq!(c1, 0, "cas publish #1 failed: stdout={out1} stderr={err1}");
    let j1 = parse_json_value(&out1).expect("parse publish #1 JSON");
    assert_eq!(
        j1.as_obj().and_then(|o| o.get("ok")).and_then(|v| v.as_bool()),
        Some(true)
    );

    // Run 2: `wrela cas publish` into second path — MUST be bit-identical!
    let pack2_dir = root.path().join("run2");
    fs::create_dir_all(&pack2_dir).expect("mkdir run2");
    let pack2 = pack2_dir.join("wrela-cas-v0.4.0-m3.tar.zst");
    let manifest2 = root.path().join("manifest2.json");
    let pack2_s = pack2.to_string_lossy().into_owned();
    let manifest2_s = manifest2.to_string_lossy().into_owned();

    let (c2, out2, err2) = run_wrela(&[
        "cas",
        "publish",
        "--cas",
        &src_s,
        "--out",
        &pack2_s,
        "--manifest",
        &manifest2_s,
        "--tag",
        DEFAULT_RELEASE_TAG,
    ]);
    assert_eq!(c2, 0, "cas publish #2 failed: stdout={out2} stderr={err2}");

    let bytes1 = fs::read(&pack1).expect("read pack1");
    let bytes2 = fs::read(&pack2).expect("read pack2");
    assert_eq!(
        bytes1, bytes2,
        "running `wrela cas publish` twice MUST produce bit-identical .tar.zst archives"
    );
    let raw_m1 = fs::read_to_string(&manifest1).expect("read manifest1");
    let raw_m2 = fs::read_to_string(&manifest2).expect("read manifest2");
    assert_eq!(
        raw_m1, raw_m2,
        "running `wrela cas publish` twice MUST produce byte-identical manifest.json"
    );

    let m1 = CasManifest::from_json(&raw_m1).expect("parse manifest1");
    assert_eq!(m1.schema_version, CAS_MANIFEST_SCHEMA_VERSION);
    assert_eq!(m1.digest_alg, DIGEST_ALG_NAME_V2);
    assert_eq!(m1.release_tag, DEFAULT_RELEASE_TAG);
    assert_eq!(m1.archive_name, "wrela-cas-v0.4.0-m3.tar.zst");
    assert_eq!(m1.ledger_tip, expected_tip);
    assert_eq!(m1.ledger_entries, expected_entries);
    assert!(!m1.blobs.is_empty());

    // Hydrate into a brand-new empty directory with `--verify-genesis` (local path)!
    let dest_cas = root.path().join("hydrated_cas");
    let dest_s = dest_cas.to_string_lossy().into_owned();
    let (fc, fout, ferr) = run_wrela(&[
        "cas",
        "fetch",
        "--manifest",
        &manifest1_s,
        "--cas",
        &dest_s,
        "--source",
        &pack1_s,
        "--verify-genesis",
        "--json",
    ]);
    assert_eq!(fc, 0, "cas fetch --verify-genesis failed: stdout={fout} stderr={ferr}");
    let fj = parse_json_value(&fout).expect("parse fetch JSON");
    let fobj = fj.as_obj().expect("fetch JSON obj");
    assert_eq!(fobj.get("ok").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(
        fobj.get("genesis_verified").and_then(|v| v.as_bool()),
        Some(true)
    );
    assert_eq!(
        fobj.get("ledger_tip").and_then(|v| v.as_str()),
        Some(expected_tip.as_str())
    );
    assert_eq!(
        fobj.get("ledger_entries").and_then(|v| v.as_u64()),
        Some(expected_entries)
    );

    // Scratch files MUST NOT be present in the hydrated CAS!
    assert!(!dest_cas.join("conjectures.jsonl").exists());
    assert!(!dest_cas.join("v2").join("scratch.tmp").exists());
    assert!(!dest_cas.join("v2").join("ff").join(&fake_blob_name).exists());

    // Independent `holw-seed replay --cas` on hydrated CAS matches exact tip & entries!
    let seed_bin = seed_binary_path().expect("resolve holw-seed");
    let replay_out = Command::new(&seed_bin)
        .args(["replay", "--cas", &dest_s])
        .output()
        .expect("run holw-seed replay");
    assert!(replay_out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&replay_out.stdout).trim(),
        format!("tip {expected_tip} entries {expected_entries}")
    );

    // Also verify `file://` URL source works offline!
    let dest_file_url = root.path().join("hydrated_file_url");
    let dest_url_s = dest_file_url.to_string_lossy().into_owned();
    let file_url = format!("file://{pack1_s}");
    let (uc, uout, uerr) = run_wrela(&[
        "cas",
        "fetch",
        "--manifest",
        &manifest1_s,
        "--cas",
        &dest_url_s,
        "--source",
        &file_url,
        "--verify-genesis",
    ]);
    assert_eq!(
        uc, 0,
        "cas fetch via file:// URL failed: stdout={uout} stderr={uerr}"
    );

    // Also verify `-`-prefixed local archive filename works safely (zstd `--` option separator)!
    let dash_dir = root.path().join("dash_src");
    fs::create_dir_all(&dash_dir).expect("mkdir dash_src");
    fs::copy(&pack1, dash_dir.join("-dash-pack.tar.zst")).expect("copy dash-prefixed pack");
    let dest_dash = root.path().join("hydrated_dash");
    let dash_out = Command::new(wrela_bin())
        .current_dir(&dash_dir)
        .args([
            "cas",
            "fetch",
            "--manifest",
            &manifest1_s,
            "--cas",
            &dest_dash.to_string_lossy(),
            "--source",
            "-dash-pack.tar.zst",
            "--verify-genesis",
        ])
        .output()
        .expect("spawn wrela for dash-prefixed source");
    assert!(
        dash_out.status.success(),
        "cas fetch with `-`-prefixed local source failed: stdout={} stderr={}",
        String::from_utf8_lossy(&dash_out.stdout),
        String::from_utf8_lossy(&dash_out.stderr)
    );

    // Verify committed `archive/cas/manifest.json` matches this canonical genesis corpus!
    let committed_path = workspace_root().join("archive/cas/manifest.json");
    let committed = CasManifest::load_from_file(&committed_path)
        .expect("committed archive/cas/manifest.json must parse and validate");
    assert_eq!(
        committed.ledger_tip, m1.ledger_tip,
        "committed archive/cas/manifest.json ledger_tip drifted from genesis corpus"
    );
    assert_eq!(
        committed.ledger_entries, m1.ledger_entries,
        "committed archive/cas/manifest.json ledger_entries drifted from genesis corpus"
    );
    assert_eq!(
        committed.blobs, m1.blobs,
        "committed archive/cas/manifest.json blobs drifted from genesis corpus"
    );
}

#[test]
fn pr52_cas_fetch_negative_controls_fail_closed() {
    let root = TempDir::new("neg_controls");
    let src_cas = root.path().join("src_cas");
    let (_tip, _entries) = build_deterministic_genesis_v2_cas(&src_cas);

    let pack_path = root.path().join("wrela-cas-v0.4.0-m3.tar.zst");
    let manifest_path = root.path().join("manifest.json");
    let src_s = src_cas.to_string_lossy().into_owned();
    let pack_s = pack_path.to_string_lossy().into_owned();
    let manifest_s = manifest_path.to_string_lossy().into_owned();

    let (pc, pout, perr) = run_wrela(&[
        "cas",
        "publish",
        "--cas",
        &src_s,
        "--out",
        &pack_s,
        "--manifest",
        &manifest_s,
    ]);
    assert_eq!(pc, 0, "setup publish failed: stdout={pout} stderr={perr}");
    let base_manifest = CasManifest::load_from_file(&manifest_path).expect("load base manifest");

    // ------------------------------------------------------------------------
    // NC1: 1-byte tampered `.tar.zst` archive -> rejected BEFORE extraction!
    // ------------------------------------------------------------------------
    {
        let mut tampered_bytes = fs::read(&pack_path).expect("read valid pack");
        let mid = tampered_bytes.len() / 2;
        tampered_bytes[mid] ^= 0x01;
        let tampered_pack = root.path().join("tampered_1byte.tar.zst");
        fs::write(&tampered_pack, &tampered_bytes).expect("write tampered pack");

        let dest = root.path().join("dest_nc1");
        let (code, _out, err) = run_wrela(&[
            "cas",
            "fetch",
            "--manifest",
            &manifest_s,
            "--cas",
            &dest.to_string_lossy(),
            "--source",
            &tampered_pack.to_string_lossy(),
            "--verify-genesis",
        ]);
        assert_ne!(code, 0, "NC1: 1-byte tampered archive MUST fail closed");
        assert!(
            err.contains("SHA-512 mismatch") || err.contains("SHA3-512 mismatch"),
            "NC1: expected digest mismatch error, got: {err}"
        );
        assert!(
            !dest.exists(),
            "NC1: destination directory MUST NOT be created on archive tamper"
        );
    }

    // ------------------------------------------------------------------------
    // NC2: Mismatched blob digest in `manifest.json` -> rejected!
    // ------------------------------------------------------------------------
    {
        let mut bad_m = base_manifest.clone();
        // Flip the SHA3-512 half (bytes 64..128 => hex index 128) so relative path stays identical
        // while the dual-family blob digest mismatches!
        let mut d_bytes = bad_m.blobs[0].digest.as_bytes().to_vec();
        d_bytes[128] = if d_bytes[128] == b'0' { b'1' } else { b'0' };
        bad_m.blobs[0].digest = String::from_utf8(d_bytes).expect("utf8");
        bad_m.blobs.sort_by(|a, b| a.digest.cmp(&b.digest).then(a.kind.cmp(&b.kind)));

        let bad_manifest_path = root.path().join("bad_blob_manifest.json");
        fs::write(&bad_manifest_path, bad_m.to_canonical_json()).expect("write bad manifest");

        let dest = root.path().join("dest_nc2");
        let (code, _out, err) = run_wrela(&[
            "cas",
            "fetch",
            "--manifest",
            &bad_manifest_path.to_string_lossy(),
            "--cas",
            &dest.to_string_lossy(),
            "--source",
            &pack_s,
            "--verify-genesis",
        ]);
        assert_ne!(code, 0, "NC2: mismatched blob digest in manifest MUST fail closed");
        assert!(
            err.contains("digest mismatch") || err.contains("undeclared"),
            "NC2: expected blob digest mismatch error, got: {err}"
        );
        assert!(
            !dest.exists(),
            "NC2: destination directory MUST NOT be created on blob mismatch"
        );
    }

    // ------------------------------------------------------------------------
    // NC3: Path traversal (`../evil`) tar entry (even with matching archive hashes!) -> rejected!
    // ------------------------------------------------------------------------
    {
        let evil_pack = root.path().join("evil_traversal.tar.zst");
        let ledger_bytes = fs::read(src_cas.join("v2/ledger.bin")).expect("read ledger");
        let entries = vec![
            RawTarEntry {
                path: "../evil",
                typeflag: b'0',
                linkname: "",
                data: b"pwned",
            },
            RawTarEntry {
                path: "v2/ledger.bin",
                typeflag: b'0',
                linkname: "",
                data: &ledger_bytes,
            },
        ];
        let evil_digest = build_tar_zst(&entries, &evil_pack);

        let mut m_evil = base_manifest.clone();
        m_evil.archive_sha512 = evil_digest.sha512_hex();
        m_evil.archive_sha3_512 = evil_digest.sha3_512_hex();
        let evil_manifest_path = root.path().join("evil_manifest.json");
        fs::write(&evil_manifest_path, m_evil.to_canonical_json()).expect("write evil manifest");

        let dest = root.path().join("dest_nc3");
        let (code, _out, err) = run_wrela(&[
            "cas",
            "fetch",
            "--manifest",
            &evil_manifest_path.to_string_lossy(),
            "--cas",
            &dest.to_string_lossy(),
            "--source",
            &evil_pack.to_string_lossy(),
        ]);
        assert_ne!(code, 0, "NC3: `../evil` path traversal tar entry MUST fail closed");
        assert!(
            err.contains("path traversal"),
            "NC3: expected path traversal rejection, got: {err}"
        );
        assert!(!dest.exists(), "NC3: dest dir MUST NOT be created");
        assert!(!root.path().join("evil").exists(), "NC3: ../evil MUST NOT exist");
    }

    // ------------------------------------------------------------------------
    // NC3b: Symlink tar entry -> rejected!
    // ------------------------------------------------------------------------
    {
        let sym_pack = root.path().join("evil_symlink.tar.zst");
        let entries = vec![RawTarEntry {
            path: "v2/ledger.bin",
            typeflag: b'2',
            linkname: "/etc/passwd",
            data: &[],
        }];
        let sym_digest = build_tar_zst(&entries, &sym_pack);

        let mut m_sym = base_manifest.clone();
        m_sym.archive_sha512 = sym_digest.sha512_hex();
        m_sym.archive_sha3_512 = sym_digest.sha3_512_hex();
        let sym_manifest_path = root.path().join("sym_manifest.json");
        fs::write(&sym_manifest_path, m_sym.to_canonical_json()).expect("write sym manifest");

        let dest = root.path().join("dest_nc3b");
        let (code, _out, err) = run_wrela(&[
            "cas",
            "fetch",
            "--manifest",
            &sym_manifest_path.to_string_lossy(),
            "--cas",
            &dest.to_string_lossy(),
            "--source",
            &sym_pack.to_string_lossy(),
        ]);
        assert_ne!(code, 0, "NC3b: symlink tar entry MUST fail closed");
        assert!(
            err.contains("symlink"),
            "NC3b: expected symlink rejection, got: {err}"
        );
        assert!(!dest.exists(), "NC3b: dest dir MUST NOT be created");
    }

    // ------------------------------------------------------------------------
    // NC4a: Tampered `ledger.bin` (forged result_digest with recomputed manifest tip & archive
    //       digests so ONLY `holw-seed replay` catches it!) -> rejected by `--verify-genesis`!
    // ------------------------------------------------------------------------
    {
        let mut forged_ledger = fs::read(src_cas.join("v2/ledger.bin")).expect("read ledger");
        // Flip 1 byte in record 0's `result_digest` (bytes 144..272) — blob hash stays valid!
        forged_ledger[144] ^= 0x01;

        // Recompute ledger_tip over the forged ledger.bin
        let (forged_chunks, forged_rem) = forged_ledger.as_chunks::<LEDGER_RECORD_BYTES>();
        assert!(forged_rem.is_empty());
        let mut forged_tip = Digest128::ZERO;
        for chunk in forged_chunks {
            forged_tip = hv2_ledger(&forged_tip, chunk);
        }

        // Pack all real blobs + forged ledger.bin into a valid `.tar.zst`
        let mut blob_store: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        for b in &base_manifest.blobs {
            let rel = b.cas_rel_path().expect("rel path");
            let data = fs::read(src_cas.join(&rel)).expect("read blob");
            blob_store.insert(rel, data);
        }
        let mut entries = Vec::with_capacity(blob_store.len() + 1);
        entries.push(RawTarEntry {
            path: "v2/ledger.bin",
            typeflag: b'0',
            linkname: "",
            data: &forged_ledger,
        });
        for (rel, data) in &blob_store {
            entries.push(RawTarEntry {
                path: rel,
                typeflag: b'0',
                linkname: "",
                data,
            });
        }
        let forged_pack = root.path().join("forged_ledger.tar.zst");
        let forged_arch_digest = build_tar_zst(&entries, &forged_pack);

        let mut m_forged = base_manifest.clone();
        m_forged.archive_sha512 = forged_arch_digest.sha512_hex();
        m_forged.archive_sha3_512 = forged_arch_digest.sha3_512_hex();
        m_forged.ledger_tip = forged_tip.to_hex();
        let forged_manifest_path = root.path().join("forged_ledger_manifest.json");
        fs::write(&forged_manifest_path, m_forged.to_canonical_json())
            .expect("write forged ledger manifest");

        let dest = root.path().join("dest_nc4a");
        let (code, _out, err) = run_wrela(&[
            "cas",
            "fetch",
            "--manifest",
            &forged_manifest_path.to_string_lossy(),
            "--cas",
            &dest.to_string_lossy(),
            "--source",
            &forged_pack.to_string_lossy(),
            "--verify-genesis",
        ]);
        assert_ne!(
            code, 0,
            "NC4a: forged ledger.bin result_digest MUST be rejected by holw-seed --verify-genesis"
        );
        assert!(
            err.contains("holw-seed replay"),
            "NC4a: expected holw-seed replay rejection, got: {err}"
        );
        assert!(
            !dest.exists(),
            "NC4a: destination directory MUST NOT be created when holw-seed rejects ledger"
        );
    }

    // ------------------------------------------------------------------------
    // NC4b: Wrong `ledger_tip` in `manifest.json` under `--verify-genesis` -> rejected!
    // ------------------------------------------------------------------------
    {
        let mut wrong_tip_m = base_manifest.clone();
        wrong_tip_m.ledger_tip = flip_first_hex_char(&wrong_tip_m.ledger_tip);
        let wrong_tip_path = root.path().join("wrong_tip_manifest.json");
        fs::write(&wrong_tip_path, wrong_tip_m.to_canonical_json()).expect("write wrong tip");

        let dest = root.path().join("dest_nc4b");
        let (code, _out, err) = run_wrela(&[
            "cas",
            "fetch",
            "--manifest",
            &wrong_tip_path.to_string_lossy(),
            "--cas",
            &dest.to_string_lossy(),
            "--source",
            &pack_s,
            "--verify-genesis",
        ]);
        assert_ne!(code, 0, "NC4b: wrong ledger_tip MUST fail closed");
        assert!(
            err.contains("tip mismatch"),
            "NC4b: expected tip mismatch error, got: {err}"
        );
        assert!(!dest.exists(), "NC4b: dest dir MUST NOT be created");
    }
}

#[test]
fn pr52_cas_fetch_verifies_all_three_blob_kinds_holb_reg_chk() {
    let root = TempDir::new("all_kinds");

    let holb_bytes = b"HOLB\x02\x02\x00\x00synthetic_holb".to_vec();
    let reg_bytes = b"CHKR\x02\x02\x00\x00synthetic_reg".to_vec();
    let chk_bytes = b"CHKA\x02\x02\x00\x00synthetic_chk".to_vec();

    let d_holb = hv2_holb(&holb_bytes);
    let d_reg = hv2_reg(&reg_bytes);
    let d_chk = hv2_chk(&chk_bytes);

    let r0 = V2LedgerRecord {
        entry_id: 0,
        kind: LEDGER_KIND_HOLB,
        blob_digest: d_holb,
        result_digest: Digest128([0x11; 128]),
    }
    .encode()
    .expect("encode r0");
    let r1 = V2LedgerRecord {
        entry_id: 1,
        kind: LEDGER_KIND_REG,
        blob_digest: d_reg,
        result_digest: Digest128([0x22; 128]),
    }
    .encode()
    .expect("encode r1");
    let r2 = V2LedgerRecord {
        entry_id: 2,
        kind: LEDGER_KIND_CHK,
        blob_digest: d_chk,
        result_digest: Digest128([0x33; 128]),
    }
    .encode()
    .expect("encode r2");

    let mut ledger = Vec::new();
    ledger.extend_from_slice(&r0);
    ledger.extend_from_slice(&r1);
    ledger.extend_from_slice(&r2);

    let mut tip = Digest128::ZERO;
    tip = hv2_ledger(&tip, &r0);
    tip = hv2_ledger(&tip, &r1);
    tip = hv2_ledger(&tip, &r2);

    let rel_holb = d_holb.cas_rel_path("holb");
    let rel_reg = d_reg.cas_rel_path("reg");
    let rel_chk = d_chk.cas_rel_path("chk");

    let pack_path = root.path().join("wrela-cas-all-kinds.tar.zst");
    let arch_digest = build_tar_zst(
        &[
            RawTarEntry {
                path: "v2/ledger.bin",
                typeflag: b'0',
                linkname: "",
                data: &ledger,
            },
            RawTarEntry {
                path: &rel_holb,
                typeflag: b'0',
                linkname: "",
                data: &holb_bytes,
            },
            RawTarEntry {
                path: &rel_reg,
                typeflag: b'0',
                linkname: "",
                data: &reg_bytes,
            },
            RawTarEntry {
                path: &rel_chk,
                typeflag: b'0',
                linkname: "",
                data: &chk_bytes,
            },
        ],
        &pack_path,
    );

    let mut blobs = vec![
        CasManifestBlob {
            kind: CasBlobKind::Holb,
            digest: d_holb.to_hex(),
            bytes: holb_bytes.len() as u64,
        },
        CasManifestBlob {
            kind: CasBlobKind::Reg,
            digest: d_reg.to_hex(),
            bytes: reg_bytes.len() as u64,
        },
        CasManifestBlob {
            kind: CasBlobKind::Chk,
            digest: d_chk.to_hex(),
            bytes: chk_bytes.len() as u64,
        },
    ];
    blobs.sort_by(|a, b| a.digest.cmp(&b.digest).then(a.kind.cmp(&b.kind)));

    let manifest = CasManifest {
        schema_version: CAS_MANIFEST_SCHEMA_VERSION,
        digest_alg: DIGEST_ALG_NAME_V2.to_owned(),
        release_tag: DEFAULT_RELEASE_TAG.to_owned(),
        archive_name: "wrela-cas-all-kinds.tar.zst".to_owned(),
        archive_sha512: arch_digest.sha512_hex(),
        archive_sha3_512: arch_digest.sha3_512_hex(),
        ledger_tip: tip.to_hex(),
        ledger_entries: 3,
        blobs,
    };
    let manifest_path = root.path().join("all_kinds_manifest.json");
    fs::write(&manifest_path, manifest.to_canonical_json()).expect("write manifest");

    let dest = root.path().join("dest_all_kinds");
    let (code, out, err) = run_wrela(&[
        "cas",
        "fetch",
        "--manifest",
        &manifest_path.to_string_lossy(),
        "--cas",
        &dest.to_string_lossy(),
        "--source",
        &pack_path.to_string_lossy(),
        "--json",
    ]);
    assert_eq!(code, 0, "fetch all 3 blob kinds failed: stdout={out} stderr={err}");
    assert!(dest.join(&rel_holb).is_file());
    assert!(dest.join(&rel_reg).is_file());
    assert!(dest.join(&rel_chk).is_file());
}

#[test]
fn pr52_committed_archive_cas_manifest_validates_schema() {
    let manifest_path = workspace_root().join("archive/cas/manifest.json");
    let raw = fs::read_to_string(&manifest_path)
        .expect("read committed archive/cas/manifest.json");
    let manifest = CasManifest::from_json(&raw)
        .expect("committed archive/cas/manifest.json must satisfy schema v1");

    assert_eq!(manifest.schema_version, CAS_MANIFEST_SCHEMA_VERSION);
    assert_eq!(manifest.digest_alg, DIGEST_ALG_NAME_V2);
    assert_eq!(manifest.release_tag, DEFAULT_RELEASE_TAG);
    assert_eq!(manifest.archive_name, "wrela-cas-v0.4.0-m3.tar.zst");
    assert!(
        manifest.ledger_entries >= 80,
        "expected >= 80 entries in committed manifest, got {}",
        manifest.ledger_entries
    );
    assert!(
        !manifest.blobs.is_empty(),
        "committed manifest must pin reachable admitted blobs"
    );
    assert_eq!(
        manifest.to_canonical_json(),
        raw,
        "committed archive/cas/manifest.json must be in exact canonical JSON form"
    );
}
