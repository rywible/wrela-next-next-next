#!/usr/bin/env bash
# Stage 4 (PR-46c): Unit, fixture, hook, and performance tests for scripts/check-arch-gate.sh,
# .githooks/{pre-commit,pre-merge-commit,reference-transaction,pre-push}, scripts/merge-to-main.sh,
# and .agents/skills/wrela-rsi/scripts/check-rsi-boundaries.sh.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

TMP_OUTER="$(mktemp -d)"
trap 'rm -rf "$TMP_OUTER"' EXIT

TMP="$TMP_OUTER/repo"
CARGO_TARGET="$TMP_OUTER/cargo-target"
FAKE_PA_BIN="$TMP_OUTER/fake-proof-assistants"
REMOTE_BARE="$TMP_OUTER/remote.git"

mkdir -p "$TMP" "$CARGO_TARGET" "$FAKE_PA_BIN"

# Build fake proof-assistant binaries to verify clean-PATH scrubbing.
for tool in lean "la""ke" elan coqc ccomp clightgen charon aeneas; do
  cat > "$FAKE_PA_BIN/$tool" <<'EOF'
#!/bin/sh
echo "FAKE_PROOF_ASSISTANT_LEAKED"
exit 0
EOF
  chmod +x "$FAKE_PA_BIN/$tool"
done

# Initialize synthetic repository using real kernel/src + docs/tcb.lock + real scripts/hooks/CODEOWNERS.
git -C "$TMP" init -b main -q
git -C "$TMP" config user.name "Test"
git -C "$TMP" config user.email "test@example.com"

mkdir -p \
  "$TMP/core" \
  "$TMP/specs/policy" \
  "$TMP/specs/targets/wasm" \
  "$TMP/specs/contracts" \
  "$TMP/archive/theories/src" \
  "$TMP/archive/prelude/src" \
  "$TMP/archive/catalog/curated" \
  "$TMP/archive/cas" \
  "$TMP/tools/wrela_cli/src" \
  "$TMP/tests/fixtures" \
  "$TMP/docs" \
  "$TMP/scripts" \
  "$TMP/.githooks" \
  "$TMP/.github/workflows" \
  "$TMP/.agents/skills/wrela-rsi/scripts" \
  "$TMP/.agents/skills/wrela-specs"

# Copy real sole Layer-0 kernel/c99 + thin Rust bridge kernel/src/*.rs + docs/tcb.lock + Category-2 C99 launchers so real check-core-gate.sh runs unmodified.
cp "$ROOT_DIR/kernel/Cargo.toml" "$TMP/kernel/Cargo.toml"
cp -R "$ROOT_DIR/kernel/src" "$TMP/kernel/src"
mkdir -p "$TMP/kernel/c99"
cp "$ROOT_DIR/kernel/c99/"*.c "$ROOT_DIR/kernel/c99/"*.h "$ROOT_DIR/kernel/c99/Makefile" "$ROOT_DIR/kernel/c99/.gitignore" "$TMP/kernel/c99/"
cp "$ROOT_DIR/specs/policy/launcher.c" "$ROOT_DIR/specs/policy/hash_abi.h" "$TMP/specs/policy/"
if [[ -f "$ROOT_DIR/specs/targets/wasm/effect_launcher.c" ]]; then
  cp "$ROOT_DIR/specs/targets/wasm/effect_launcher.c" "$TMP/specs/targets/wasm/"
fi
cp "$ROOT_DIR/specs/contracts/seats.wrela" "$ROOT_DIR/specs/contracts/seats.hol" "$TMP/specs/contracts/"
cp "$ROOT_DIR/docs/tcb.lock" "$TMP/docs/tcb.lock"
cp "$ROOT_DIR/docs/tcb.md" "$TMP/docs/tcb.md"
cp "$ROOT_DIR/.github/CODEOWNERS" "$TMP/.github/CODEOWNERS"
cp "$ROOT_DIR/.github/workflows/ci.yml" "$TMP/.github/workflows/ci.yml"
cp "$ROOT_DIR/AGENTS.md" "$TMP/AGENTS.md"
cp "$ROOT_DIR/.agents/skills/wrela-rsi/SKILL.md" "$TMP/.agents/skills/wrela-rsi/SKILL.md"
cp "$ROOT_DIR/.agents/skills/wrela-rsi/scripts/check-rsi-boundaries.sh" "$TMP/.agents/skills/wrela-rsi/scripts/check-rsi-boundaries.sh"
cp "$ROOT_DIR/.agents/skills/wrela-specs/SKILL.md" "$TMP/.agents/skills/wrela-specs/SKILL.md"

for sc in check-core-gate.sh check-scope-isolation.sh check-arch-gate.sh merge-to-main.sh; do
  cp "$ROOT_DIR/scripts/$sc" "$TMP/scripts/$sc"
  chmod +x "$TMP/scripts/$sc"
done
for hk in pre-commit pre-merge-commit reference-transaction pre-push; do
  cp "$ROOT_DIR/.githooks/$hk" "$TMP/.githooks/$hk"
  chmod +x "$TMP/.githooks/$hk"
done
chmod +x "$TMP/.agents/skills/wrela-rsi/scripts/check-rsi-boundaries.sh"

# Minimal zero-external-dep post-PR-50/PR-50b workspace (0 Cargo crates under specs/).
cat > "$TMP/Cargo.toml" <<'EOF'
[workspace]
resolver = "2"
members = [
    "kernel",
    "archive/theories",
    "archive/prelude",
    "tools/wrela_cli",
]
EOF

cat > "$TMP/archive/theories/Cargo.toml" <<'EOF'
[package]
name = "archive-theories"
version = "0.1.0"
edition = "2021"

[dependencies]
holw-core = { path = "../../core" }
EOF
cat > "$TMP/archive/theories/src/lib.rs" <<'EOF'
pub fn theory_marker() -> u32 {
    holw_core::kernel::KERNEL_ABI_VERSION
}

#[cfg(test)]
mod tests {
    use std::io::ErrorKind;
    use std::process::Command;

    #[test]
    fn proof_assistants_absent_from_path() {
        let forbidden = [
            "lean",
            concat!("la", "ke"),
            "elan",
            "coqc",
            "ccomp",
            "clightgen",
            "charon",
            "aeneas",
        ];
        for tool in forbidden {
            let res = Command::new(tool).arg("--version").output();
            match res {
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                Ok(out) => panic!(
                    "proof assistant '{tool}' leaked into test PATH (status={:?}, stdout={})",
                    out.status,
                    String::from_utf8_lossy(&out.stdout)
                ),
                Err(e) => panic!("unexpected error probing '{tool}': {e}"),
            }
        }
        assert_eq!(super::theory_marker(), 2);
    }
}
EOF

cat > "$TMP/archive/prelude/Cargo.toml" <<'EOF'
[package]
name = "archive-prelude"
version = "0.1.0"
edition = "2021"

[dependencies]
holw-core = { path = "../../core" }
EOF
cat > "$TMP/archive/prelude/src/lib.rs" <<'EOF'
pub fn prelude_marker() -> u32 {
    1
}
EOF

cat > "$TMP/tools/wrela_cli/Cargo.toml" <<'EOF'
[package]
name = "wrela-cli"
version = "0.1.0"
edition = "2021"

[[bin]]
name = "wrela"
path = "src/main.rs"
EOF
cat > "$TMP/tools/wrela_cli/src/main.rs" <<'EOF'
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() >= 2 && args[0] == "catalog" && args[1] == "validate" {
        println!("OK: synthetic catalog valid");
        return;
    }
    eprintln!("unsupported stub args: {args:?}");
    std::process::exit(2);
}
EOF

echo '{"schema_version":1,"digest_alg":"v1:sha256","entry_id":1,"thm_hash":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","statement_digest":"1111111111111111111111111111111111111111111111111111111111111111"}' > "$TMP/archive/catalog/mechanical.jsonl"
echo "{}" > "$TMP/archive/cas/manifest.json"
echo "fixture" > "$TMP/tests/fixtures/pinned.holb"

# Generate Cargo.lock completely offline (0 external crates).
CARGO_TARGET_DIR="$CARGO_TARGET" cargo generate-lockfile --offline --manifest-path "$TMP/Cargo.toml" >/dev/null 2>&1

git -C "$TMP" add .
git -C "$TMP" commit -q -m "base: synthetic repo"
BASE_MAIN="$(git -C "$TMP" rev-parse HEAD)"

# Enable versioned hooks in temp repo AFTER initial base commit.
git -C "$TMP" config core.hooksPath .githooks

reset_branch() {
  local b="$1"
  git -C "$TMP" checkout -f -q -B "$b" "$BASE_MAIN"
  git -C "$TMP" reset --hard -q "$BASE_MAIN"
  git -C "$TMP" clean -fdx -q
}

assert_gate_pass() {
  local label="$1"
  shift
  if ! out="$(env -u WRELA_CLI_BIN CARGO_TARGET_DIR="$CARGO_TARGET" "$TMP/scripts/check-arch-gate.sh" "$@" 2>&1)"; then
    echo "FAIL ($label): expected PASS, got FAIL:" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "OK (pass): $label -> $(echo "$out" | tail -n 1)"
}

assert_gate_fail() {
  local label="$1"
  local expected_substr="$2"
  shift 2
  if out="$(env -u WRELA_CLI_BIN CARGO_TARGET_DIR="$CARGO_TARGET" "$TMP/scripts/check-arch-gate.sh" "$@" 2>&1)"; then
    echo "FAIL ($label): expected FAIL, got PASS:" >&2
    echo "$out" >&2
    exit 1
  fi
  if [[ -n "$expected_substr" && "$out" != *"$expected_substr"* ]]; then
    echo "FAIL ($label): expected stderr/stdout containing '$expected_substr', got:" >&2
    echo "$out" >&2
    exit 1
  fi
  echo "OK (fail): $label -> $(echo "$out" | grep -m1 'FAIL' || echo "$out" | head -n 1)"
}

# 1. Clean multi-commit branch passes per-commit isolation (--fast), while mixed commit in middle fails.
reset_branch "feat/multi-clean"
echo "// specs change" >> "$TMP/specs/contracts/seats.wrela"
git -C "$TMP" commit -am "commit 1: specs" -q
echo "// archive change" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "commit 2: archive-proofs" -q
echo "# doc tweak" >> "$TMP/AGENTS.md"
git -C "$TMP" commit -am "commit 3: kernel" -q
assert_gate_pass "multi-commit clean branch (--fast)" --base main --fast

reset_branch "feat/multi-mixed"
echo "// archive ok" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "commit 1: archive ok" -q
echo "// mixed spec" >> "$TMP/specs/contracts/seats.wrela"
echo "// mixed archive" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit --no-verify -am "commit 2: mixed specs+archive" -q
echo "// archive tail" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "commit 3: archive tail" -q
assert_gate_fail "mixed commit inside multi-commit branch" "mixes multiple disjoint write zones" --base main --fast

# 2. Reject ANY specs/ -> archive/ (normal or dev) and specs/ -> tools/ Cargo edges (zero allowlist post-PR-50b),
#    and reject any specs/contracts/*.wrela missing a pinned sibling .hol file.
add_synthetic_specs_crate() {
  local deps_toml="$1"
  mkdir -p "$TMP/specs/synth_spec/src"
  cat > "$TMP/specs/synth_spec/Cargo.toml" <<EOF
[package]
name = "synth-spec"
version = "0.1.0"
edition = "2021"

$deps_toml
EOF
  cat > "$TMP/specs/synth_spec/src/lib.rs" <<'EOF'
pub fn marker() -> u32 { 1 }
EOF
  cat > "$TMP/Cargo.toml" <<'EOF'
[workspace]
resolver = "2"
members = [
    "kernel",
    "specs/synth_spec",
    "archive/theories",
    "archive/prelude",
    "tools/wrela_cli",
]
EOF
  CARGO_TARGET_DIR="$CARGO_TARGET" cargo generate-lockfile --offline --manifest-path "$TMP/Cargo.toml" >/dev/null 2>&1
  git -C "$TMP" add Cargo.toml Cargo.lock specs/synth_spec
}

reset_branch "feat/bad-dag-archive"
add_synthetic_specs_crate $'[dependencies]\narchive-prelude = { path = "../../archive/prelude" }'
git -C "$TMP" commit -m "specs: illegal edge synth-spec -> archive-prelude" -q
assert_gate_fail "illegal specs/ -> archive/ Cargo edge (normal)" "forbidden specs/ -> archive/ dependency edge" --base main --fast

reset_branch "feat/bad-dag-archive-dev"
add_synthetic_specs_crate $'[dev-dependencies]\narchive-prelude = { path = "../../archive/prelude" }'
git -C "$TMP" commit -m "specs: illegal dev edge synth-spec -> archive-prelude" -q
assert_gate_fail "illegal specs/ -> archive/ Cargo edge (dev)" "forbidden specs/ -> archive/ dependency edge" --base main --fast

reset_branch "feat/bad-dag-tools"
add_synthetic_specs_crate $'[dependencies]\nwrela-cli = { path = "../../tools/wrela_cli" }'
git -C "$TMP" commit -m "specs: illegal edge synth-spec -> wrela-cli" -q
assert_gate_fail "illegal specs/ -> tools/ Cargo edge" "forbidden specs/ -> tools/ dependency edge" --base main --fast

reset_branch "feat/unpinned-contract"
echo "// unpinned contract" > "$TMP/specs/contracts/unpinned.wrela"
git -C "$TMP" add specs/contracts/unpinned.wrela
git -C "$TMP" commit -m "specs: contract missing pinned .hol" -q
assert_gate_fail "unpinned .wrela contract without sibling .hol" "missing pinned sibling specs/contracts/unpinned.hol" --base main --fast

# 3. Reject committed Category-3b scratch (conjectures.jsonl, stray .holb, stray .wchk, cas/, *.tmp).
reset_branch "feat/scratch-conjectures"
echo '{"id":1}' > "$TMP/archive/conjectures.jsonl"
git -C "$TMP" add archive/conjectures.jsonl
git -C "$TMP" commit --no-verify -m "bad: commit conjectures.jsonl" -q
assert_gate_fail "committed conjectures.jsonl" "committed 3b conjecture scratch" --base main --fast

reset_branch "feat/scratch-holb"
echo "raw" > "$TMP/archive/stray.holb"
git -C "$TMP" add archive/stray.holb
git -C "$TMP" commit --no-verify -m "bad: commit stray .holb" -q
assert_gate_fail "committed stray .holb outside fixtures" "unverified .holb/.wchk blob outside fixtures" --base main --fast

reset_branch "feat/scratch-wchk"
echo "raw" > "$TMP/archive/stray.wchk"
git -C "$TMP" add archive/stray.wchk
git -C "$TMP" commit --no-verify -m "bad: commit stray .wchk" -q
assert_gate_fail "committed stray .wchk outside fixtures" "unverified .holb/.wchk blob outside fixtures" --base main --fast

# 4. Reject edits to AGENTS.md and .agents/ mixed inside archive-proofs + verify check-rsi-boundaries.sh.
reset_branch "feat/agents-in-archive"
echo "# weakened rule" >> "$TMP/AGENTS.md"
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit --no-verify -am "bad: AGENTS.md + archive" -q
assert_gate_fail "AGENTS.md edit mixed in archive-proofs diff" "mixes multiple disjoint write zones" --base main --fast

reset_branch "feat/dotagents-in-archive"
echo "# weakened skill" >> "$TMP/.agents/skills/wrela-rsi/SKILL.md"
echo "// proof" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit --no-verify -am "bad: .agents + archive" -q
assert_gate_fail ".agents/ edit mixed in archive-proofs diff" "mixes multiple disjoint write zones" --base main --fast

reset_branch "feat/rsi-blocks-agents"
echo "# weakened rule" >> "$TMP/AGENTS.md"
git -C "$TMP" commit -am "kernel-only edit to AGENTS.md" -q
if out_rsi="$("$TMP/.agents/skills/wrela-rsi/scripts/check-rsi-boundaries.sh" --base main --zone builder 2>&1)"; then
  echo "FAIL (check-rsi-boundaries builder blocks AGENTS.md): expected FAIL, got PASS: $out_rsi" >&2
  exit 1
fi
echo "OK (fail): check-rsi-boundaries.sh --zone builder rejects AGENTS.md -> $(echo "$out_rsi" | grep -m1 'FAIL')"

# 5. Clean-PATH proof-assistant scrubber + --stamp-tree requires --full.
reset_branch "feat/clean-path-and-merge"
echo "// clean archive improvement" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "archive: clean improvement" -q

# Confirm --stamp-tree with --fast is rejected.
assert_gate_fail "--stamp-tree rejected under --fast" "--stamp-tree requires --full mode" --base main --fast --stamp-tree

# Prove WITHOUT scrubber, fake lean/coqc/ccomp on PATH makes proof_assistants_absent_from_path FAIL!
if neg_out="$(PATH="$FAKE_PA_BIN:$PATH" CARGO_TARGET_DIR="$CARGO_TARGET" cargo test --manifest-path "$TMP/Cargo.toml" --offline --locked -p archive-theories 2>&1)"; then
  echo "FAIL (unscrubbed PATH negative control): expected test to fail when fake lean/coqc/ccomp are on PATH" >&2
  exit 1
fi
if [[ "$neg_out" != *"leaked into test PATH"* ]]; then
  echo "FAIL (unscrubbed PATH negative control): failed for unexpected reason instead of PATH leak:" >&2
  echo "$neg_out" >&2
  exit 1
fi
echo "OK (negative control): unscrubbed PATH leaks fake lean/coqc/ccomp into cargo test"

# Prove WITH check-arch-gate.sh --full --stamp-tree under polluted PATH, scrubber hides all fake binaries & stamps receipt!
if ! out_full="$(env -u WRELA_CLI_BIN PATH="$FAKE_PA_BIN:$PATH" CARGO_TARGET_DIR="$CARGO_TARGET" "$TMP/scripts/check-arch-gate.sh" --base main --full --stamp-tree 2>&1)"; then
  echo "FAIL (scrubbed --full --stamp-tree under fake proof-assistant PATH):" >&2
  echo "$out_full" >&2
  exit 1
fi
echo "OK (pass): scrubbed --full --stamp-tree hides fake proof-assistant binaries -> $(echo "$out_full" | tail -n 1)"

# 6. .githooks/pre-commit, .githooks/reference-transaction, scripts/merge-to-main.sh, and .githooks/pre-push.
# 6a. pre-commit blocks mixed zones, staged conjectures.jsonl, and unlocked staged kernel/src/lib.rs.
reset_branch "feat/hook-precommit"
echo "// staged archive" >> "$TMP/archive/theories/src/lib.rs"
echo "// staged spec" >> "$TMP/specs/contracts/seats.wrela"
git -C "$TMP" add archive/theories/src/lib.rs specs/contracts/seats.wrela
if pc_out="$(git -C "$TMP" commit -m "should fail pre-commit mixed" 2>&1)"; then
  echo "FAIL (pre-commit mixed zones): commit unexpectedly succeeded" >&2
  exit 1
fi
[[ "$pc_out" == *"mixes multiple disjoint write zones"* ]] || { echo "FAIL (pre-commit mixed reason): $pc_out" >&2; exit 1; }
echo "OK (fail): .githooks/pre-commit blocks mixed-zone staged commit"

reset_branch "feat/hook-precommit-scratch"
echo '{"x":1}' > "$TMP/archive/conjectures.jsonl"
git -C "$TMP" add archive/conjectures.jsonl
if pc_out="$(git -C "$TMP" commit -m "should fail pre-commit scratch" 2>&1)"; then
  echo "FAIL (pre-commit conjectures.jsonl): commit unexpectedly succeeded" >&2
  exit 1
fi
[[ "$pc_out" == *"staged 3b conjecture scratch"* ]] || { echo "FAIL (pre-commit scratch reason): $pc_out" >&2; exit 1; }
echo "OK (fail): .githooks/pre-commit blocks staged conjectures.jsonl"

reset_branch "feat/hook-precommit-core"
echo "// unlocked core tamper" >> "$TMP/kernel/src/lib.rs"
git -C "$TMP" add kernel/src/lib.rs
if pc_out="$(git -C "$TMP" commit -m "should fail pre-commit unlocked core" 2>&1)"; then
  echo "FAIL (pre-commit unlocked core): commit unexpectedly succeeded" >&2
  exit 1
fi
[[ "$pc_out" == *"unlocked kernel/ edit"* ]] || { echo "FAIL (pre-commit core reason): $pc_out" >&2; exit 1; }
echo "OK (fail): .githooks/pre-commit blocks unlocked kernel/src/lib.rs edit"

# 6b. reference-transaction blocks unverified git merge --ff-only, direct git commit on main, and git reset on main.
reset_branch "feat/unverified-ff"
echo "// unverified archive change" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "archive: unverified change" -q
UNVERIFIED_SHA="$(git -C "$TMP" rev-parse HEAD)"

git -C "$TMP" checkout -q main
if out_ff="$(git -C "$TMP" merge --ff-only feat/unverified-ff 2>&1)"; then
  echo "FAIL (reference-transaction blocks unverified --ff-only): merge unexpectedly succeeded: $out_ff" >&2
  exit 1
fi
if [[ "$(git -C "$TMP" rev-parse main)" != "$BASE_MAIN" ]]; then
  echo "FAIL (reference-transaction): main moved despite failed --ff-only" >&2
  exit 1
fi
echo "OK (fail): .githooks/reference-transaction blocks unverified git merge --ff-only on main"

echo "// direct commit on main" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" add archive/theories/src/lib.rs
if git -C "$TMP" commit -m "direct commit on main" >/dev/null 2>&1; then
  echo "FAIL (reference-transaction blocks direct commit on main): commit unexpectedly succeeded" >&2
  exit 1
fi
git -C "$TMP" reset -q HEAD archive/theories/src/lib.rs
git -C "$TMP" checkout -q -- archive/theories/src/lib.rs
echo "OK (fail): .githooks/reference-transaction blocks direct unverified commit on main"

if git -C "$TMP" reset --hard "$UNVERIFIED_SHA" >/dev/null 2>&1; then
  echo "FAIL (reference-transaction blocks unverified git reset on main): reset unexpectedly succeeded" >&2
  exit 1
fi
if [[ "$(git -C "$TMP" rev-parse main)" != "$BASE_MAIN" ]]; then
  echo "FAIL (reference-transaction): main moved despite failed git reset" >&2
  exit 1
fi
git -C "$TMP" checkout -f -q HEAD -- .
echo "OK (fail): .githooks/reference-transaction blocks unverified git reset on main"

# 6c. Verified --ff-only succeeds AFTER check-arch-gate.sh --full --stamp-tree!
git -C "$TMP" checkout -q main
if ! out_ff_ok="$(git -C "$TMP" merge --ff-only feat/clean-path-and-merge 2>&1)"; then
  echo "FAIL (verified --ff-only after --stamp-tree): $out_ff_ok" >&2
  exit 1
fi
echo "OK (pass): .githooks/reference-transaction allows --ff-only after green --stamp-tree receipt"

# 6d. scripts/merge-to-main.sh <branch> end-to-end (--no-ff merge with matching tree receipt)!
git -C "$TMP" checkout -q -b feat/merge-script-branch main
echo "// via merge-to-main.sh" >> "$TMP/archive/theories/src/lib.rs"
git -C "$TMP" commit -am "archive: merge-to-main test" -q
if ! out_m2m="$(env -u WRELA_CLI_BIN PATH="$FAKE_PA_BIN:$PATH" CARGO_TARGET_DIR="$CARGO_TARGET" "$TMP/scripts/merge-to-main.sh" feat/merge-script-branch 2>&1)"; then
  echo "FAIL (scripts/merge-to-main.sh):" >&2
  echo "$out_m2m" >&2
  exit 1
fi
echo "OK (pass): scripts/merge-to-main.sh merged --no-ff with verified receipt -> $(echo "$out_m2m" | grep 'PASS: merged')"

# 6e. .githooks/pre-push passes on verified main push to bare remote.
git init --bare -q "$REMOTE_BARE"
git -C "$TMP" remote add origin "$REMOTE_BARE"
if ! out_push="$(env -u WRELA_CLI_BIN CARGO_TARGET_DIR="$CARGO_TARGET" git -C "$TMP" push -q origin main 2>&1)"; then
  echo "FAIL (.githooks/pre-push verified main): $out_push" >&2
  exit 1
fi
echo "OK (pass): .githooks/pre-push allows verified main push to remote"

# 7. Performance checks (median & min..max across >= 7 runs):
#    (a) .githooks/reference-transaction overhead on non-main ref <= 20 ms
#    (b) scripts/check-arch-gate.sh --fast on the REAL repo <= 2,000 ms
python3 - "$ROOT_DIR" "$TMP" <<'PY'
import os
import statistics
import subprocess
import sys
import time

root_dir, tmp_repo = sys.argv[1:3]

# 7a. Measure .githooks/reference-transaction overhead on non-main ref (9 runs, prepared + committed pair).
hook_path = os.path.join(root_dir, ".githooks", "reference-transaction")
fake_payload = (
    "0" * 64 + " " + "a" * 64 + " refs/heads/feat/non-main-perf\n"
    "0" * 64 + " " + "a" * 64 + " HEAD\n"
).encode("ascii")

# Warmup
subprocess.run([hook_path, "prepared"], input=fake_payload, cwd=tmp_repo, check=True)
subprocess.run([hook_path, "committed"], input=fake_payload, cwd=tmp_repo, check=True)

hook_pair_ms = []
for _ in range(9):
    t0 = time.perf_counter()
    subprocess.run([hook_path, "prepared"], input=fake_payload, cwd=tmp_repo, check=True)
    subprocess.run([hook_path, "committed"], input=fake_payload, cwd=tmp_repo, check=True)
    hook_pair_ms.append((time.perf_counter() - t0) * 1000.0)

hook_med = statistics.median(hook_pair_ms)
print(
    f"PERF reference-transaction non-main (prepared+committed, n={len(hook_pair_ms)}): "
    f"median={hook_med:.2f} ms (min={min(hook_pair_ms):.2f}..max={max(hook_pair_ms):.2f} ms, budget<=20.00 ms)"
)
if hook_med > 20.0:
    raise SystemExit(f"FAIL: reference-transaction non-main median {hook_med:.2f} ms > 20 ms budget")

# Also measure real non-main commit overhead delta (hooks enabled vs disabled) across 7 commits.
subprocess.run(["git", "-C", tmp_repo, "checkout", "-q", "-B", "feat/perf-non-main", "main"], check=True)
commit_with_hooks_ms = []
for i in range(7):
    p = os.path.join(tmp_repo, "archive", "theories", "src", "lib.rs")
    with open(p, "a", encoding="utf-8") as f:
        f.write(f"// perf {i}\n")
    subprocess.run(["git", "-C", tmp_repo, "add", "archive/theories/src/lib.rs"], check=True)
    t0 = time.perf_counter()
    subprocess.run(["git", "-C", tmp_repo, "commit", "-q", "--no-verify", "-m", f"perf {i}"], check=True)
    commit_with_hooks_ms.append((time.perf_counter() - t0) * 1000.0)

subprocess.run(["git", "-C", tmp_repo, "config", "--unset", "core.hooksPath"], check=True)
commit_no_hooks_ms = []
for i in range(7):
    p = os.path.join(tmp_repo, "archive", "theories", "src", "lib.rs")
    with open(p, "a", encoding="utf-8") as f:
        f.write(f"// perf nohook {i}\n")
    subprocess.run(["git", "-C", tmp_repo, "add", "archive/theories/src/lib.rs"], check=True)
    t0 = time.perf_counter()
    subprocess.run(["git", "-C", tmp_repo, "commit", "-q", "--no-verify", "-m", f"perf nohook {i}"], check=True)
    commit_no_hooks_ms.append((time.perf_counter() - t0) * 1000.0)

delta_med = statistics.median(commit_with_hooks_ms) - statistics.median(commit_no_hooks_ms)
print(
    f"PERF non-main git commit reference-transaction delta (n=7): "
    f"with_hook={statistics.median(commit_with_hooks_ms):.2f} ms, "
    f"without_hook={statistics.median(commit_no_hooks_ms):.2f} ms, "
    f"overhead={delta_med:.2f} ms (budget<=20.00 ms)"
)
if delta_med > 20.0:
    raise SystemExit(f"FAIL: non-main commit reference-transaction overhead {delta_med:.2f} ms > 20 ms budget")

# 7b. Measure scripts/check-arch-gate.sh --fast wall time on the REAL repository (n=7).
arch_gate = os.path.join(root_dir, "scripts", "check-arch-gate.sh")
env = dict(os.environ)
env.pop("WRELA_CLI_BIN", None)

probe = subprocess.run([arch_gate, "--base", "HEAD~1", "--fast"], cwd=root_dir, capture_output=True, text=True, env=env)
perf_base = "HEAD~1" if probe.returncode == 0 else "HEAD"
if perf_base != "HEAD~1":
    probe2 = subprocess.run([arch_gate, "--base", "HEAD", "--fast"], cwd=root_dir, capture_output=True, text=True, env=env)
    if probe2.returncode != 0:
        raise SystemExit(f"FAIL: check-arch-gate.sh --fast failed on real repo:\n{probe2.stdout}\n{probe2.stderr}")

fast_ms = []
for _ in range(7):
    t0 = time.perf_counter()
    subprocess.run([arch_gate, "--base", perf_base, "--fast"], cwd=root_dir, check=True, capture_output=True, text=True, env=env)
    fast_ms.append((time.perf_counter() - t0) * 1000.0)

fast_med = statistics.median(fast_ms)
print(
    f"PERF check-arch-gate.sh --base {perf_base} --fast on real repo (n={len(fast_ms)}): "
    f"median={fast_med:.2f} ms (min={min(fast_ms):.2f}..max={max(fast_ms):.2f} ms, budget<=2000.00 ms)"
)
if fast_med > 2000.0:
    raise SystemExit(f"FAIL: check-arch-gate.sh --fast median {fast_med:.2f} ms > 2000 ms budget")
PY

echo "PASS: all PR-46c architecture gate, hook, merge, and perf tests passed."
