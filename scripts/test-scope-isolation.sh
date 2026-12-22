#!/usr/bin/env bash
# Unit & performance fixture tests for scripts/check-scope-isolation.sh (PR-43 + PR-46c).
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SCRIPT="$ROOT_DIR/scripts/check-scope-isolation.sh"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

git -C "$TMP" init -q
git -C "$TMP" config user.name "Test"
git -C "$TMP" config user.email "test@example.com"

mkdir -p "$TMP/kernel/src" "$TMP/specs/contracts" "$TMP/specs/policy/src" "$TMP/archive/theories/src" \
         "$TMP/archive/catalog/curated/arith" "$TMP/docs" "$TMP/scripts" "$TMP/.agents/skills/wrela-rsi" "$TMP/.githooks"
cp "$SCRIPT" "$TMP/scripts/check-scope-isolation.sh"
chmod +x "$TMP/scripts/check-scope-isolation.sh"

THM1="aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
THM2="bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
THM_NEW="cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
DIG1="1111111111111111111111111111111111111111111111111111111111111111"
DIG2="2222222222222222222222222222222222222222222222222222222222222222"

cat > "$TMP/archive/catalog/mechanical.jsonl" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","entry_id":1,"thm_hash":"$THM1","statement_digest":"$DIG1"}
{"schema_version":1,"digest_alg":"v1:sha256","entry_id":2,"thm_hash":"$THM2","statement_digest":"$DIG2"}
EOF
echo "// base" > "$TMP/kernel/src/lib.rs"
printf '// core a line 1\n// core a line 2\n// core a line 3\n// core a line 4\n' > "$TMP/kernel/src/a.rs"
echo "// spec" > "$TMP/specs/contracts/seats.wrela"
echo "// policy a" > "$TMP/specs/policy/src/a.rs"
echo "// theory" > "$TMP/archive/theories/src/lib.rs"
echo "# doc" > "$TMP/docs/notes.md"
echo "# agents" > "$TMP/AGENTS.md"
echo "# rsi skill" > "$TMP/.agents/skills/wrela-rsi/SKILL.md"
echo "#!/bin/sh" > "$TMP/.githooks/pre-commit"
echo "#!/usr/bin/env bash" > "$TMP/scripts/check-arch-gate.sh"
echo "#!/usr/bin/env bash" > "$TMP/scripts/merge-to-main.sh"
printf '[toolchain]\nchannel = "stable"\n' > "$TMP/rust-toolchain.toml"

git -C "$TMP" add .
git -C "$TMP" commit -q -m "base"
BASE="$(git -C "$TMP" rev-parse HEAD)"

run_gate() {
  env -u WRELA_CLI_BIN "$TMP/scripts/check-scope-isolation.sh" "$BASE"
}

run_gate_args() {
  env -u WRELA_CLI_BIN "$TMP/scripts/check-scope-isolation.sh" "$@"
}

reset_base() {
  git -C "$TMP" reset --hard -q "$BASE"
  git -C "$TMP" clean -fdx -q
}

assert_pass() {
  local label="$1"
  if ! out="$(run_gate 2>&1)"; then
    echo "FAIL ($label): expected PASS, got FAIL: $out" >&2
    exit 1
  fi
  echo "OK (pass): $label -> $out"
}

assert_fail() {
  local label="$1"
  if out="$(run_gate 2>&1)"; then
    echo "FAIL ($label): expected FAIL, got PASS: $out" >&2
    exit 1
  fi
  echo "OK (fail): $label -> $(echo "$out" | head -n 1)"
}

# 1. Single zone: kernel (including .github/ dotfiles)
reset_base
mkdir -p "$TMP/.github/workflows"
echo "// kernel tweak" >> "$TMP/kernel/src/lib.rs"
echo "name: ci" > "$TMP/.github/workflows/ci.yml"
echo "# ignore" > "$TMP/.gitignore"
git -C "$TMP" add . && git -C "$TMP" commit -m "kernel" -q
assert_pass "single zone kernel"

# 2. Single zone: specs + neutral doc
reset_base
echo "// spec tweak" >> "$TMP/specs/contracts/seats.wrela"
echo "note" >> "$TMP/docs/notes.md"
git -C "$TMP" commit -am "specs + neutral" -q
assert_pass "specs + neutral doc"

# 3. Single zone: archive-proofs
reset_base
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "archive-proofs" -q
assert_pass "single zone archive-proofs"

# 4. Single zone: valid catalog-curation referencing pre-existing THM1
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"arith.zero","aliases":[],"meaning":"Zero.","tags":["arith"],"status":"curated","superseded_by":null}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "curate thm1" -q
assert_pass "valid catalog-curation"

# 5. Mixed kernel + archive-proofs (must fail)
reset_base
echo "// kernel" >> "$TMP/kernel/src/lib.rs"
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "mix kernel+archive" -q
assert_fail "mixed kernel + archive-proofs"

# 6. Mixed specs + archive-proofs (must fail)
reset_base
echo "// spec" >> "$TMP/specs/contracts/seats.wrela"
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "mix specs+archive" -q
assert_fail "mixed specs + archive-proofs"

# 7. Mixed archive-proofs + catalog-curation (must fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith"
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"arith.zero","aliases":[],"meaning":"Zero.","tags":["arith"],"status":"curated","superseded_by":null}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "mix archive+curate" -q
assert_fail "mixed archive-proofs + catalog-curation"

# 8. Curated entry naming a newly introduced thm_hash absent from base mechanical.jsonl (must fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith"
cat > "$TMP/archive/catalog/curated/arith/${THM_NEW:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM_NEW","statement_digest":"$DIG1","canonical_name":"arith.new","aliases":[],"meaning":"New.","tags":["arith"],"status":"curated","superseded_by":null}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "curate unseen thm" -q
assert_fail "curated unseen thm_hash"

# 9. Duplicate active canonical_name across domain directories (must fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith" "$TMP/archive/catalog/curated/logic"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"shared.dup_name","aliases":[],"meaning":"First.","tags":["arith"],"status":"curated","superseded_by":null}
EOF
cat > "$TMP/archive/catalog/curated/logic/${THM2:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM2","statement_digest":"$DIG2","canonical_name":"shared.dup_name","aliases":[],"meaning":"Second.","tags":["logic"],"status":"curated","superseded_by":null}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "duplicate canonical_name" -q
assert_fail "duplicate active canonical_name"

# 10. Cross-zone git mv: specs/policy/src/a.rs -> archive/theories/src/moved.rs (must fail)
reset_base
git -C "$TMP" mv specs/policy/src/a.rs archive/theories/src/moved.rs
git -C "$TMP" commit -m "cross-zone git mv specs -> archive-proofs" -q
assert_fail "cross-zone git mv specs/policy/src/a.rs -> archive/theories/src/moved.rs"

# 11. Cross-zone git mv: kernel/src/a.rs -> docs/a.rs (exact and slightly modified, must fail)
reset_base
git -C "$TMP" mv kernel/src/a.rs docs/a.rs
git -C "$TMP" commit -m "cross-zone git mv core -> docs" -q
assert_fail "cross-zone git mv kernel/src/a.rs -> docs/a.rs"

reset_base
git -C "$TMP" mv kernel/src/a.rs docs/a.rs
echo "// slight tweak" >> "$TMP/docs/a.rs"
git -C "$TMP" add docs/a.rs && git -C "$TMP" commit -m "cross-zone modified git mv core -> docs" -q
assert_fail "cross-zone modified git mv kernel/src/a.rs -> docs/a.rs"

# 12. Dangling symlink under archive/catalog/curated/evil.sh (must fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated"
ln -s /nonexistent/target/does/not/exist "$TMP/archive/catalog/curated/evil.sh"
git -C "$TMP" add archive/catalog/curated/evil.sh
git -C "$TMP" commit -m "dangling symlink in curated" -q
assert_fail "dangling symlink under archive/catalog/curated/evil.sh"

# 13. Symlink under archive/catalog/curated/logic/<hash16>.json -> ../../../../docs/card.json (must fail)
reset_base
cat > "$TMP/docs/card.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"logic.symlink_target","aliases":[],"meaning":"Symlinked card.","tags":["logic"],"status":"curated","superseded_by":null}
EOF
mkdir -p "$TMP/archive/catalog/curated/logic"
ln -s ../../../../docs/card.json "$TMP/archive/catalog/curated/logic/${THM1:0:16}.json"
git -C "$TMP" add docs/card.json "archive/catalog/curated/logic/${THM1:0:16}.json"
git -C "$TMP" commit -m "2-step symlink curated -> docs" -q
assert_fail "symlink archive/catalog/curated/logic/<hash16>.json -> ../../../../docs/card.json"

# 14. Trailing-space filename archive/catalog/curated/arith/<hash16>.json  (must fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json " <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"arith.trailing_space","aliases":[],"meaning":"Trailing space.","tags":["arith"],"status":"curated","superseded_by":null}
EOF
git -C "$TMP" add "archive/catalog/curated/arith/${THM1:0:16}.json "
git -C "$TMP" commit -m "trailing-space curated filename" -q
assert_fail "trailing-space filename archive/catalog/curated/arith/<hash16>.json "

# 15. Duplicate active canonical_name bypassed via superseded_by: "" on status: "curated" (must fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith" "$TMP/archive/catalog/curated/logic"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"shared.empty_sup_bypass","aliases":[],"meaning":"First.","tags":["arith"],"status":"curated","superseded_by":null}
EOF
cat > "$TMP/archive/catalog/curated/logic/${THM2:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM2","statement_digest":"$DIG2","canonical_name":"shared.empty_sup_bypass","aliases":[],"meaning":"Second.","tags":["logic"],"status":"curated","superseded_by":""}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "duplicate canonical_name via empty superseded_by" -q
assert_fail "duplicate active canonical_name with superseded_by empty string"

# 16. Status / superseded_by consistency (valid superseding passes; curated+non-null or superseded+null fail)
reset_base
mkdir -p "$TMP/archive/catalog/curated/arith" "$TMP/archive/catalog/curated/logic"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"arith.zero","aliases":[],"meaning":"Superseded.","tags":["arith"],"status":"superseded","superseded_by":"$THM2"}
EOF
cat > "$TMP/archive/catalog/curated/logic/${THM2:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM2","statement_digest":"$DIG2","canonical_name":"arith.zero","aliases":[],"meaning":"Replacement.","tags":["logic"],"status":"curated","superseded_by":null}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "valid superseded card" -q
assert_pass "valid superseded card handoff"

reset_base
mkdir -p "$TMP/archive/catalog/curated/arith"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"arith.zero","aliases":[],"meaning":"Missing target.","tags":["arith"],"status":"superseded","superseded_by":null}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "superseded without target" -q
assert_fail "superseded status with null superseded_by"

reset_base
mkdir -p "$TMP/archive/catalog/curated/arith"
cat > "$TMP/archive/catalog/curated/arith/${THM1:0:16}.json" <<EOF
{"schema_version":1,"digest_alg":"v1:sha256","thm_hash":"$THM1","statement_digest":"$DIG1","canonical_name":"arith.zero","aliases":[],"meaning":"Bad curated sup.","tags":["arith"],"status":"curated","superseded_by":"$THM2"}
EOF
git -C "$TMP" add . && git -C "$TMP" commit -m "curated with non-null superseded_by" -q
assert_fail "curated status with non-null superseded_by"

# 17. rust-toolchain.toml classified as kernel (passes alone as zone=kernel, fails mixed with archive-proofs)
reset_base
echo 'targets = ["wasm32-unknown-unknown"]' >> "$TMP/rust-toolchain.toml"
git -C "$TMP" commit -am "rust-toolchain kernel" -q
out="$(run_gate 2>&1)"
if [[ "$out" != *"zone=kernel"* ]]; then
  echo "FAIL (rust-toolchain.toml kernel zone): expected zone=kernel, got: $out" >&2
  exit 1
fi
echo "OK (pass): rust-toolchain.toml classified as kernel -> $out"

reset_base
echo 'targets = ["wasm32-unknown-unknown"]' >> "$TMP/rust-toolchain.toml"
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "mix rust-toolchain + archive-proofs" -q
assert_fail "mixed rust-toolchain.toml (kernel) + archive-proofs"

# 18. PR-46c governance paths strictly in kernel zone (never neutral!)
for gov_file in \
  "AGENTS.md" \
  ".agents/skills/wrela-rsi/SKILL.md" \
  ".githooks/pre-commit" \
  "scripts/check-arch-gate.sh" \
  "scripts/merge-to-main.sh"
do
  reset_base
  echo "# governance edit" >> "$TMP/$gov_file"
  git -C "$TMP" commit -am "gov $gov_file" -q
  out="$(run_gate 2>&1)"
  if [[ "$out" != *"zone=kernel"* ]]; then
    echo "FAIL ($gov_file kernel zone): expected zone=kernel, got: $out" >&2
    exit 1
  fi
  echo "OK (pass): $gov_file classified as kernel -> $out"

  reset_base
  echo "# governance edit" >> "$TMP/$gov_file"
  echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
  git -C "$TMP" commit -am "mix $gov_file + archive" -q
  assert_fail "mixed $gov_file (kernel) + archive-proofs"
done

# 19. --head <ref> pure read-only per-commit auditing across multi-commit branch
reset_base
echo "// spec step" >> "$TMP/specs/contracts/seats.wrela"
git -C "$TMP" commit -am "c1 specs" -q
C1="$(git -C "$TMP" rev-parse HEAD)"
echo "// archive step" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "c2 archive" -q
C2="$(git -C "$TMP" rev-parse HEAD)"
echo "// mixed step" >> "$TMP/kernel/src/lib.rs"
echo "// mixed archive" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "c3 mixed" -q
C3="$(git -C "$TMP" rev-parse HEAD)"

out1="$(run_gate_args --base "$BASE" --head "$C1" 2>&1)"
[[ "$out1" == *"zone=specs"* ]] || { echo "FAIL (--head C1): $out1" >&2; exit 1; }
echo "OK (pass): --head C1 -> $out1"
out2="$(run_gate_args --base "$C1" --head "$C2" 2>&1)"
[[ "$out2" == *"zone=archive-proofs"* ]] || { echo "FAIL (--head C2): $out2" >&2; exit 1; }
echo "OK (pass): --head C2 -> $out2"
if out3="$(run_gate_args --base "$C2" --head "$C3" 2>&1)"; then
  echo "FAIL (--head C3): expected FAIL, got PASS: $out3" >&2
  exit 1
fi
echo "OK (fail): --head C3 mixed -> $(echo "$out3" | head -n 1)"

# 20. --staged mode checks index directly without committing
reset_base
echo "// staged archive" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" add archive/theories/src/lib.rs
out_s="$(run_gate_args --staged 2>&1)"
[[ "$out_s" == *"zone=archive-proofs"* ]] || { echo "FAIL (--staged single zone): $out_s" >&2; exit 1; }
echo "OK (pass): --staged single zone -> $out_s"

echo "# staged agents" >> "$TMP/AGENTS.md"
git -C "$TMP" add AGENTS.md
if out_sm="$(run_gate_args --staged 2>&1)"; then
  echo "FAIL (--staged mixed): expected FAIL, got PASS: $out_sm" >&2
  exit 1
fi
echo "OK (fail): --staged mixed kernel+archive -> $(echo "$out_sm" | head -n 1)"

# 21. Perf gate: 500-file synthetic diff must finish in <= 500 ms
reset_base
mkdir -p "$TMP/archive/theories/src/synth"
python3 - "$TMP" <<'PY'
import pathlib, sys
d = pathlib.Path(sys.argv[1]) / "archive/theories/src/synth"
for i in range(500):
    (d / f"f_{i:04d}.rs").write_text(f"// file {i}\n")
PY
git -C "$TMP" add . && git -C "$TMP" commit -m "500 files" -q
python3 - "$TMP" "$BASE" <<'PY'
import os, subprocess, time, sys
tmp, base = sys.argv[1:3]
env = dict(os.environ)
env.pop("WRELA_CLI_BIN", None)
t0 = time.perf_counter()
r = subprocess.run([f"{tmp}/scripts/check-scope-isolation.sh", base], check=True, capture_output=True, text=True, env=env)
dt_ms = (time.perf_counter() - t0) * 1000.0
print(f"PERF 500-file diff: {dt_ms:.2f} ms ({r.stdout.strip()})")
if dt_ms > 500.0:
    raise SystemExit(f"FAIL: exceeded 500 ms perf gate ({dt_ms:.2f} ms)")
PY

echo "PASS: all PR-43 + PR-46c scope-isolation unit and perf tests passed."
