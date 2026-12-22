#!/usr/bin/env bash
set -euo pipefail

# Wrela PR-33: Multi-silicon GCP Cloud Batch Spot calibration sweep controller.
#
# Launches four ephemeral dedicated-core Linux Spot Cloud Batch jobs across:
#   1. c3-standard-4  (Intel Sapphire Rapids, x86_64)
#   2. c3d-standard-4 (AMD Zen 4, x86_64)
#   3. c4a-standard-4 (ARM64 Axion, arm64)
#   4. n1-standard-4  (Broadwell/Skylake 32 KiB L1d / 256 KiB L2 profile, x86_64)
#
# Each Spot VM pins execution with `taskset`, builds `wrela` + `wrela-wasmtime-runner`
# (libwasmtime C API) and installs Node 22, runs both JITs (`wasmtime`, `v8`) in both
# cache modes (`warm`, `cold_flush`) with counterbalanced randomized interleaved A/B
# rounds and IQR <= 5% retry filtering, uploads its 4 JSON reports to GCS using the
# GCE metadata server OAuth token (zero static keys), and exits so Cloud Batch
# immediately terminates the VM and deletes the boot disk.
#
# Offline mode (`--dry-run --out-dir <dir>`) generates the exact GCP Cloud Batch v1
# JSON job specs and sweep_manifest.json without calling `gcloud`.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

DRY_RUN=0
PROJECT=""
REGION="us-central1"
BUCKET=""
SERVICE_ACCOUNT=""
ZONES=""
C4A_ZONES=""
C4A_BOOT_IMAGE=""
RUN_ID=""
OUT_DIR=""
SOURCE_TARBALL=""
KEEP_GCS=0
IMAGE_URI="rust:bookworm"
WASMTIME_VERSION="${WRELA_WASMTIME_VERSION:-v29.0.1}"
NODE_VERSION="${WRELA_NODE_VERSION:-v22.14.0}"
COST_MODEL="throughput"
MACHINES="all"
ROUNDS=9
RETRIES=3
IQR_CUTOFF_BPS=500
MAX_RUN_SECONDS=600
POLL_TIMEOUT_SECONDS=840
POLL_INTERVAL_SECONDS=15

usage() {
  cat <<'EOF'
Usage: scripts/calibrate-gcp-batch.sh [options]

Modes:
  --dry-run                     Generate exact GCP Cloud Batch JSON job specs + sweep_manifest.json
                                offline without invoking gcloud.
  --out-dir <dir>               Output directory for job_specs/, sweep_manifest.json, and reports/.

GCP options (required for live runs; optional defaults used in --dry-run):
  --project <id>                GCP project ID.
  --region <region>             GCP Batch region (default: us-central1).
  --bucket <bucket>             GCS bucket name (without gs:// prefix) for staging tarball & reports.
  --service-account <email>     Least-privilege GCP service account email for Batch VMs.
  --zones <csv>                 Allowed zones for x86 families (c3, c3d, n1).
  --c4a-zones <csv>             Allowed zones for ARM64 c4a-standard-4.
  --c4a-boot-image <uri>        Optional custom ARM64 boot image override for c4a-standard-4.
  --run-id <id>                 Run identifier (lowercase [a-z0-9-], max 24 chars).
  --source-tarball <path>       Pre-built source tarball to upload instead of archiving workspace.
  --keep-gcs                    Keep staging tarball and reports in GCS after downloading.

Calibration options:
  --image <uri>                 Multi-arch container image (default: rust:bookworm).
  --wasmtime-version <ver>      Wasmtime C-API release tag (default: v29.0.1).
  --node-version <ver>          Node.js release tag (default: v22.14.0).
  --cost-model <preset>         CostModel preset (default: throughput).
  --machines <core|all>         Calibration suite (default: all).
  --rounds <N>                  Interleaved rounds per run (default: 9).
  --retries <N>                 Max IQR retry attempts per noisy family (default: 3).
  --iqr-cutoff-bps <N>          IQR cutoff in bps for retry filtering (default: 500 = 5.00%).
  --max-run-seconds <N>         Per-VM hard auto-termination timeout in seconds (default: 600, max: 900).
  --poll-timeout-seconds <N>    Controller wall-clock timeout in seconds (default: 840, max: 900).
  -h, --help                    Show this help text.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --project)
      PROJECT="${2:-}"
      shift 2
      ;;
    --region)
      REGION="${2:-}"
      shift 2
      ;;
    --bucket)
      BUCKET="${2:-}"
      shift 2
      ;;
    --service-account)
      SERVICE_ACCOUNT="${2:-}"
      shift 2
      ;;
    --zones)
      ZONES="${2:-}"
      shift 2
      ;;
    --c4a-zones)
      C4A_ZONES="${2:-}"
      shift 2
      ;;
    --c4a-boot-image)
      C4A_BOOT_IMAGE="${2:-}"
      shift 2
      ;;
    --run-id)
      RUN_ID="${2:-}"
      shift 2
      ;;
    --out-dir)
      OUT_DIR="${2:-}"
      shift 2
      ;;
    --source-tarball)
      SOURCE_TARBALL="${2:-}"
      shift 2
      ;;
    --keep-gcs)
      KEEP_GCS=1
      shift
      ;;
    --image)
      IMAGE_URI="${2:-}"
      shift 2
      ;;
    --wasmtime-version)
      WASMTIME_VERSION="${2:-}"
      shift 2
      ;;
    --node-version)
      NODE_VERSION="${2:-}"
      shift 2
      ;;
    --cost-model)
      COST_MODEL="${2:-}"
      shift 2
      ;;
    --machines)
      MACHINES="${2:-}"
      shift 2
      ;;
    --rounds)
      ROUNDS="${2:-}"
      shift 2
      ;;
    --retries)
      RETRIES="${2:-}"
      shift 2
      ;;
    --iqr-cutoff-bps)
      IQR_CUTOFF_BPS="${2:-}"
      shift 2
      ;;
    --max-run-seconds)
      MAX_RUN_SECONDS="${2:-}"
      shift 2
      ;;
    --poll-timeout-seconds)
      POLL_TIMEOUT_SECONDS="${2:-}"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERR: unknown argument: $1" >&2
      usage >&2
      exit 1
      ;;
  esac
done

# Validate numeric bounds and budget caps
if ! [[ "$MAX_RUN_SECONDS" =~ ^[0-9]+$ ]] || [[ "$MAX_RUN_SECONDS" -lt 60 ]] || [[ "$MAX_RUN_SECONDS" -gt 900 ]]; then
  echo "ERR: --max-run-seconds must be between 60 and 900 (got $MAX_RUN_SECONDS)" >&2
  exit 1
fi
if ! [[ "$POLL_TIMEOUT_SECONDS" =~ ^[0-9]+$ ]] || [[ "$POLL_TIMEOUT_SECONDS" -lt 60 ]] || [[ "$POLL_TIMEOUT_SECONDS" -gt 900 ]]; then
  echo "ERR: --poll-timeout-seconds must be between 60 and 900 (got $POLL_TIMEOUT_SECONDS)" >&2
  exit 1
fi
if ! [[ "$ROUNDS" =~ ^[0-9]+$ ]] || [[ "$ROUNDS" -lt 1 ]]; then
  echo "ERR: --rounds must be a positive integer (got $ROUNDS)" >&2
  exit 1
fi
if ! [[ "$RETRIES" =~ ^[0-9]+$ ]]; then
  echo "ERR: --retries must be a non-negative integer (got $RETRIES)" >&2
  exit 1
fi
if ! [[ "$IQR_CUTOFF_BPS" =~ ^[0-9]+$ ]] || [[ "$IQR_CUTOFF_BPS" -lt 1 ]]; then
  echo "ERR: --iqr-cutoff-bps must be a positive integer (got $IQR_CUTOFF_BPS)" >&2
  exit 1
fi
if [[ "$MACHINES" != "core" && "$MACHINES" != "all" ]]; then
  echo "ERR: --machines must be 'core' or 'all' (got $MACHINES)" >&2
  exit 1
fi

if [[ -z "$RUN_ID" ]]; then
  RUN_ID="$(date -u +%Y%m%d-%H%M%S)"
fi
# Sanitize RUN_ID for GCP Batch job naming rules: lowercase [a-z0-9-], max 24 chars
RUN_ID="$(printf '%s' "$RUN_ID" | tr '[:upper:]_' '[:lower:]-' | sed -E 's/[^a-z0-9-]+/-/g; s/^-+//; s/-+$//' | cut -c1-24)"
RUN_ID="${RUN_ID%-}"
if [[ -z "$RUN_ID" ]]; then
  echo "ERR: sanitized --run-id is empty" >&2
  exit 1
fi

if [[ "$DRY_RUN" -eq 1 ]]; then
  PROJECT="${PROJECT:-dry-run-project}"
  BUCKET="${BUCKET:-dry-run-bucket}"
else
  if [[ -z "$PROJECT" || -z "$BUCKET" ]]; then
    echo "ERR: live mode requires --project <id> and --bucket <bucket> (or pass --dry-run)" >&2
    exit 1
  fi
fi

BUCKET="${BUCKET#gs://}"
BUCKET="${BUCKET%%/*}"

if [[ -z "$OUT_DIR" ]]; then
  OUT_DIR="$ROOT_DIR/calib-out/$RUN_ID"
fi
mkdir -p "$OUT_DIR/job_specs" "$OUT_DIR/reports"

# Generate exact GCP Cloud Batch v1 JSON job specs for all 4 Spot machine families
python3 - \
  "$OUT_DIR" \
  "$PROJECT" \
  "$REGION" \
  "$BUCKET" \
  "$SERVICE_ACCOUNT" \
  "$ZONES" \
  "$C4A_ZONES" \
  "$C4A_BOOT_IMAGE" \
  "$RUN_ID" \
  "$DRY_RUN" \
  "$IMAGE_URI" \
  "$WASMTIME_VERSION" \
  "$NODE_VERSION" \
  "$COST_MODEL" \
  "$MACHINES" \
  "$ROUNDS" \
  "$RETRIES" \
  "$IQR_CUTOFF_BPS" \
  "$MAX_RUN_SECONDS" <<'PY'
import json
import os
import sys

(
    out_dir,
    project,
    region,
    bucket,
    service_account,
    zones_csv,
    c4a_zones_csv,
    c4a_boot_image,
    run_id,
    dry_run_str,
    image_uri,
    wasmtime_version,
    node_version,
    cost_model,
    machines,
    rounds,
    retries,
    iqr_cutoff_bps,
    max_run_seconds,
) = sys.argv[1:20]

dry_run = dry_run_str == "1"

def parse_locations(csv_val, default_zones_us_central1):
    if csv_val.strip():
        locs = []
        for item in csv_val.split(","):
            z = item.strip()
            if not z:
                continue
            if z.startswith("zones/") or z.startswith("regions/"):
                locs.append(z)
            else:
                locs.append(f"zones/{z}")
        if locs:
            return locs
    if region == "us-central1":
        return [f"zones/{z}" for z in default_zones_us_central1]
    return [f"regions/{region}"]

x86_locations = parse_locations(
    zones_csv,
    ["us-central1-a", "us-central1-b", "us-central1-c", "us-central1-f"],
)
c4a_locations = parse_locations(
    c4a_zones_csv,
    ["us-central1-a", "us-central1-b", "us-central1-c"],
)

worker_script = r'''set -euo pipefail

ARCH="$(uname -m)"
case "$ARCH" in
  x86_64|amd64)
    NODE_ARCH="x64"
    WT_ARCH="x86_64"
    ;;
  aarch64|arm64)
    NODE_ARCH="arm64"
    WT_ARCH="aarch64"
    ;;
  *)
    echo "Unsupported architecture: $ARCH" >&2
    exit 1
    ;;
esac

if ! command -v taskset >/dev/null 2>&1 || ! command -v xz >/dev/null 2>&1 || ! command -v curl >/dev/null 2>&1 || ! command -v cc >/dev/null 2>&1; then
  export DEBIAN_FRONTEND=noninteractive
  apt-get update -qq
  apt-get install -y -qq --no-install-recommends util-linux xz-utils curl ca-certificates gcc libc6-dev
fi

WORK="/tmp/wrela-calib"
rm -rf "$WORK"
mkdir -p "$WORK/src" "$WORK/tools" "$WORK/reports"

fetch_token() {
  curl -fsSL -H "Metadata-Flavor: Google" \
    "http://metadata.google.internal/computeMetadata/v1/instance/service-accounts/default/token" \
  | sed -n 's/.*"access_token":"\([^"]*\)".*/\1/p'
}

TOKEN="$(fetch_token)"
if [[ -z "$TOKEN" ]]; then
  echo "Failed to acquire GCE metadata OAuth token" >&2
  exit 1
fi

SRC_OBJ_ESC="$(printf '%s' "calibration/${WRELA_RUN_ID}/src.tar.gz" | sed 's|/|%2F|g')"
curl -fsSL --retry 3 --retry-delay 2 \
  -H "Authorization: Bearer ${TOKEN}" \
  "https://storage.googleapis.com/storage/v1/b/${WRELA_BUCKET}/o/${SRC_OBJ_ESC}?alt=media" \
  -o "$WORK/src.tar.gz" &
PID_SRC=$!

NODE_TAR="node-${WRELA_NODE_VERSION}-linux-${NODE_ARCH}.tar.xz"
curl -fsSL --retry 3 --retry-delay 2 \
  "https://nodejs.org/dist/${WRELA_NODE_VERSION}/${NODE_TAR}" \
  -o "$WORK/tools/${NODE_TAR}" &
PID_NODE=$!

WT_BASE="wasmtime-${WRELA_WASMTIME_VERSION}-${WT_ARCH}-linux-c-api"
WT_TAR="${WT_BASE}.tar.xz"
curl -fsSL --retry 3 --retry-delay 2 \
  "https://github.com/bytecodealliance/wasmtime/releases/download/${WRELA_WASMTIME_VERSION}/${WT_TAR}" \
  -o "$WORK/tools/${WT_TAR}" &
PID_WT=$!

wait "$PID_SRC" "$PID_NODE" "$PID_WT"

tar -xzf "$WORK/src.tar.gz" -C "$WORK/src"
tar -xJf "$WORK/tools/${NODE_TAR}" -C "$WORK/tools"
tar -xJf "$WORK/tools/${WT_TAR}" -C "$WORK/tools"

export PATH="$WORK/tools/node-${WRELA_NODE_VERSION}-linux-${NODE_ARCH}/bin:$PATH"
WT_DIR="$WORK/tools/${WT_BASE}"

cc -O3 -std=c11 -Wall -Wextra \
  -I"${WT_DIR}/include" \
  "$WORK/src/verification/calibration/wasmtime_calib_runner.c" \
  -L"${WT_DIR}/lib" -Wl,-rpath,"${WT_DIR}/lib" \
  -lwasmtime -lpthread -ldl -lm \
  -o "$WORK/tools/wrela-wasmtime-runner"
chmod +x "$WORK/tools/wrela-wasmtime-runner"
export WRELA_WASMTIME_RUNNER="$WORK/tools/wrela-wasmtime-runner"

cd "$WORK/src"
rm -f rust-toolchain.toml
export CARGO_PROFILE_RELEASE_LTO=false
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=4
if [[ -d vendor && -f .cargo/config.toml ]]; then
  cargo build --offline --locked --release -p wrela-cli
else
  cargo build --locked --release -p wrela-cli
fi
WRELA_BIN="$WORK/src/target/release/wrela"

PIN_CORE=1
NPROC="$(nproc 2>/dev/null || echo 1)"
if [[ "$NPROC" -lt 2 ]] || ! taskset -c "$PIN_CORE" true 2>/dev/null; then
  PIN_CORE=0
fi

echo "CALIB_START family=${WRELA_MACHINE_FAMILY} arch=${ARCH} nproc=${NPROC} pin_core=${PIN_CORE}"
rustc --version
node --version

for JIT in wasmtime v8; do
  for MODE in warm cold_flush; do
    OUT_FILE="$WORK/reports/${WRELA_MACHINE_FAMILY}__${JIT}__${MODE}.json"
    echo "CALIB_CELL family=${WRELA_MACHINE_FAMILY} jit=${JIT} cache_mode=${MODE}"
    taskset -c "$PIN_CORE" "$WRELA_BIN" calibrate \
      --cost-model "$WRELA_COST_MODEL" \
      --machines "$WRELA_MACHINES" \
      --jit "$JIT" \
      --cache-mode "$MODE" \
      --rounds "$WRELA_ROUNDS" \
      --retries "$WRELA_RETRIES" \
      --iqr-cutoff-bps "$WRELA_IQR_CUTOFF_BPS" \
      --cpu "$WRELA_MACHINE_FAMILY" \
      --json-out "$OUT_FILE"
  done
done

TOKEN="$(fetch_token)"
for REPORT in "$WORK/reports/"*.json; do
  BASE="$(basename "$REPORT")"
  OBJ_NAME="calibration/${WRELA_RUN_ID}/reports/${BASE}"
  OBJ_ESC="$(printf '%s' "$OBJ_NAME" | sed 's|/|%2F|g')"
  curl -fsSL --retry 3 --retry-delay 2 \
    -X POST \
    -H "Authorization: Bearer ${TOKEN}" \
    -H "Content-Type: application/json" \
    --data-binary "@${REPORT}" \
    "https://storage.googleapis.com/upload/storage/v1/b/${WRELA_BUCKET}/o?uploadType=media&name=${OBJ_ESC}" >/dev/null
  echo "UPLOADED gs://${WRELA_BUCKET}/${OBJ_NAME}"
done

echo "CALIB_DONE family=${WRELA_MACHINE_FAMILY} reports=4"
'''

families = [
    {
        "tag": "c3",
        "machine_type": "c3-standard-4",
        "arch": "x86_64",
        "cpu_profile": "Intel Sapphire Rapids",
        "boot_disk_type": "pd-balanced",
        "boot_disk_image": "",
        "locations": x86_locations,
    },
    {
        "tag": "c3d",
        "machine_type": "c3d-standard-4",
        "arch": "x86_64",
        "cpu_profile": "AMD Zen 4",
        "boot_disk_type": "pd-balanced",
        "boot_disk_image": "",
        "locations": x86_locations,
    },
    {
        "tag": "c4a",
        "machine_type": "c4a-standard-4",
        "arch": "arm64",
        "cpu_profile": "ARM64 Axion",
        "boot_disk_type": "hyperdisk-balanced",
        "boot_disk_image": c4a_boot_image,
        "locations": c4a_locations,
    },
    {
        "tag": "n1",
        "machine_type": "n1-standard-4",
        "arch": "x86_64",
        "cpu_profile": "Broadwell/Skylake 32KiB L1d / 256KiB L2",
        "boot_disk_type": "pd-balanced",
        "boot_disk_image": "",
        "locations": x86_locations,
    },
]

summary_jobs = []
for fam in families:
    mtype = fam["machine_type"]
    job_name = f"wrela-calib-{run_id}-{fam['tag']}"
    boot_disk = {
        "type": fam["boot_disk_type"],
        "sizeGb": 50,
    }
    if fam["boot_disk_image"]:
        boot_disk["image"] = fam["boot_disk_image"]

    alloc_policy = {
        "instances": [
            {
                "policy": {
                    "machineType": mtype,
                    "provisioningModel": "SPOT",
                    "bootDisk": boot_disk,
                }
            }
        ],
        "location": {
            "allowedLocations": fam["locations"],
        },
        "labels": {
            "app": "wrela-calibration",
            "run-id": run_id,
            "machine-family": mtype,
        },
    }
    if service_account:
        alloc_policy["serviceAccount"] = {
            "email": service_account,
            "scopes": ["https://www.googleapis.com/auth/cloud-platform"],
        }

    job_spec = {
        "taskGroups": [
            {
                "taskCount": 1,
                "parallelism": 1,
                "taskSpec": {
                    "runnables": [
                        {
                            "container": {
                                "imageUri": image_uri,
                                "entrypoint": "/bin/bash",
                                "commands": ["-c", worker_script],
                            }
                        }
                    ],
                    "environment": {
                        "variables": {
                            "WRELA_BUCKET": bucket,
                            "WRELA_RUN_ID": run_id,
                            "WRELA_MACHINE_FAMILY": mtype,
                            "WRELA_COST_MODEL": cost_model,
                            "WRELA_MACHINES": machines,
                            "WRELA_ROUNDS": str(rounds),
                            "WRELA_RETRIES": str(retries),
                            "WRELA_IQR_CUTOFF_BPS": str(iqr_cutoff_bps),
                            "WRELA_WASMTIME_VERSION": wasmtime_version,
                            "WRELA_NODE_VERSION": node_version,
                        }
                    },
                    "computeResource": {
                        "cpuMilli": 2000,
                        "memoryMib": 4096,
                    },
                    "maxRetryCount": 1,
                    "maxRunDuration": f"{max_run_seconds}s",
                    "lifecyclePolicies": [
                        {
                            "action": "RETRY_TASK",
                            "actionCondition": {
                                "exitCodes": [50001],
                            },
                        }
                    ],
                },
            }
        ],
        "allocationPolicy": alloc_policy,
        "logsPolicy": {
            "destination": "CLOUD_LOGGING",
        },
    }

    spec_path = os.path.join(out_dir, "job_specs", f"{mtype}.json")
    with open(spec_path, "w", encoding="utf-8") as f:
        json.dump(job_spec, f, indent=2)
        f.write("\n")

    expected_reports = [
        f"{mtype}__{jit}__{mode}.json"
        for jit in ("wasmtime", "v8")
        for mode in ("warm", "cold_flush")
    ]
    summary_jobs.append(
        {
            "job_name": job_name,
            "machine_family": mtype,
            "arch": fam["arch"],
            "cpu_profile": fam["cpu_profile"],
            "provisioning_model": "SPOT",
            "boot_disk_type": fam["boot_disk_type"],
            "max_run_duration": f"{max_run_seconds}s",
            "allowed_locations": fam["locations"],
            "spec_path": spec_path,
            "expected_reports": expected_reports,
        }
    )

manifest = {
    "schema_version": 1,
    "dry_run": dry_run,
    "run_id": run_id,
    "project": project,
    "region": region,
    "bucket": bucket,
    "gcs_prefix": f"gs://{bucket}/calibration/{run_id}",
    "service_account": service_account or None,
    "image_uri": image_uri,
    "wasmtime_version": wasmtime_version,
    "node_version": node_version,
    "cost_model": cost_model,
    "machines": machines,
    "rounds": int(rounds),
    "retries": int(retries),
    "iqr_cutoff_bps": int(iqr_cutoff_bps),
    "max_run_seconds": int(max_run_seconds),
    "expected_report_count": sum(len(j["expected_reports"]) for j in summary_jobs),
    "jobs": summary_jobs,
}

manifest_path = os.path.join(out_dir, "sweep_manifest.json")
with open(manifest_path, "w", encoding="utf-8") as f:
    json.dump(manifest, f, indent=2)
    f.write("\n")

print(
    f"SWEEP_SPEC_READY dry_run={str(dry_run).lower()} run_id={run_id} "
    f"project={project} region={region} jobs={len(summary_jobs)} "
    f"expected_reports={manifest['expected_report_count']} out_dir={out_dir}"
)
for j in summary_jobs:
    print(
        f"  job: name={j['job_name']} family={j['machine_family']} arch={j['arch']} "
        f"provisioning={j['provisioning_model']} disk={j['boot_disk_type']} "
        f"timeout={j['max_run_duration']} spec={j['spec_path']}"
    )
PY

if [[ "$DRY_RUN" -eq 1 ]]; then
  exit 0
fi

# ---------- Live GCP Cloud Batch orchestration ----------

if ! command -v gcloud >/dev/null 2>&1; then
  echo "ERR: gcloud CLI is required for live GCP Cloud Batch calibration" >&2
  exit 1
fi

START_EPOCH="$(date +%s)"
TMP_STAGE="$(mktemp -d -t wrela-calib-stage-XXXXXX)"
SUBMITTED_JOBS=()
GCS_SRC_URI="gs://${BUCKET}/calibration/${RUN_ID}/src.tar.gz"
GCS_REPORTS_PREFIX="gs://${BUCKET}/calibration/${RUN_ID}/reports"
GCS_RUN_PREFIX="gs://${BUCKET}/calibration/${RUN_ID}"

gcs_cp() {
  if gcloud storage cp "$@" >/dev/null 2>&1; then
    return 0
  fi
  gsutil -q cp "$@"
}

gcs_rm_recursive() {
  if gcloud storage rm -r "$@" >/dev/null 2>&1; then
    return 0
  fi
  gsutil -q -m rm -r "$@" >/dev/null 2>&1 || true
}

get_job_state() {
  local job_name="$1"
  gcloud batch jobs describe "$job_name" \
    --project "$PROJECT" \
    --location "$REGION" \
    --format="value(status.state)" 2>/dev/null || echo "UNKNOWN"
}

cleanup() {
  local exit_code=$?
  # Cancel/delete any non-terminal Cloud Batch job so Spot VMs never leak
  if [[ ${#SUBMITTED_JOBS[@]} -gt 0 ]]; then
    for job_name in "${SUBMITTED_JOBS[@]}"; do
      local st
      st="$(get_job_state "$job_name")"
      case "$st" in
        SUCCEEDED|FAILED|DELETION_IN_PROGRESS|UNKNOWN)
          ;;
        *)
          echo "CLEANUP: cancelling active Cloud Batch job ${job_name} (state=${st})" >&2
          gcloud batch jobs delete "$job_name" \
            --project "$PROJECT" \
            --location "$REGION" \
            --quiet >/dev/null 2>&1 || true
          ;;
      esac
    done
  fi
  if [[ "$KEEP_GCS" -eq 0 ]]; then
    gcs_rm_recursive "$GCS_SRC_URI" || true
  fi
  rm -rf "$TMP_STAGE"
  return "$exit_code"
}
trap cleanup EXIT INT TERM

# 1. Package repository tarball (plus vendored crates if cargo vendor succeeds offline)
TARBALL_TO_UPLOAD="$SOURCE_TARBALL"
if [[ -z "$TARBALL_TO_UPLOAD" ]]; then
  STAGE_SRC="$TMP_STAGE/src"
  mkdir -p "$STAGE_SRC"
  tar -C "$ROOT_DIR" \
    --exclude='./.git' \
    --exclude='./target' \
    --exclude='./.audit' \
    --exclude='./calib-out' \
    -cf - . | tar -C "$STAGE_SRC" -xf -

  if command -v cargo >/dev/null 2>&1; then
    if (cd "$STAGE_SRC" && mkdir -p .cargo && cargo vendor --locked vendor > .cargo/config.toml 2>/dev/null); then
      echo "STAGING: bundled vendored crates for 100% offline container cargo build"
    else
      rm -rf "$STAGE_SRC/vendor" "$STAGE_SRC/.cargo"
      echo "STAGING: cargo vendor unavailable; container will run cargo build --locked"
    fi
  fi

  TARBALL_TO_UPLOAD="$TMP_STAGE/src.tar.gz"
  tar -C "$STAGE_SRC" -czf "$TARBALL_TO_UPLOAD" .
fi

echo "UPLOAD_SRC: uploading source archive to ${GCS_SRC_URI}"
gcs_cp "$TARBALL_TO_UPLOAD" "$GCS_SRC_URI"

# 2. Submit all 4 Cloud Batch Spot jobs in parallel
FAMILIES=("c3-standard-4" "c3d-standard-4" "c4a-standard-4" "n1-standard-4")
TAGS=("c3" "c3d" "c4a" "n1")

for idx in "${!FAMILIES[@]}"; do
  mtype="${FAMILIES[$idx]}"
  tag="${TAGS[$idx]}"
  job_name="wrela-calib-${RUN_ID}-${tag}"
  spec_path="$OUT_DIR/job_specs/${mtype}.json"
  echo "SUBMIT_JOB: ${job_name} (${mtype}, SPOT, ${REGION})"
  gcloud batch jobs submit "$job_name" \
    --project "$PROJECT" \
    --location "$REGION" \
    --config "$spec_path" \
    --quiet >/dev/null
  SUBMITTED_JOBS+=("$job_name")
done

# 3. Poll until all 4 jobs reach terminal states (bounded by POLL_TIMEOUT_SECONDS <= 15m)
DEADLINE=$((START_EPOCH + POLL_TIMEOUT_SECONDS))
JOB_STATES=("QUEUED" "QUEUED" "QUEUED" "QUEUED")
TIMED_OUT=0

while true; do
  all_done=1
  status_line=""
  for idx in "${!SUBMITTED_JOBS[@]}"; do
    job_name="${SUBMITTED_JOBS[$idx]}"
    st="${JOB_STATES[$idx]}"
    if [[ "$st" != "SUCCEEDED" && "$st" != "FAILED" ]]; then
      st="$(get_job_state "$job_name")"
      JOB_STATES[$idx]="$st"
    fi
    status_line="${status_line} ${TAGS[$idx]}=${st}"
    if [[ "$st" != "SUCCEEDED" && "$st" != "FAILED" ]]; then
      all_done=0
    fi
  done

  now="$(date +%s)"
  elapsed=$((now - START_EPOCH))
  echo "POLL t=${elapsed}s:${status_line}"

  if [[ "$all_done" -eq 1 ]]; then
    break
  fi
  if [[ "$now" -ge "$DEADLINE" ]]; then
    echo "ERR: Cloud Batch sweep timed out after ${elapsed}s (limit=${POLL_TIMEOUT_SECONDS}s)" >&2
    TIMED_OUT=1
    break
  fi
  sleep "$POLL_INTERVAL_SECONDS"
done

# Cancel any non-terminal jobs immediately on timeout
if [[ "$TIMED_OUT" -eq 1 ]]; then
  for idx in "${!SUBMITTED_JOBS[@]}"; do
    st="${JOB_STATES[$idx]}"
    if [[ "$st" != "SUCCEEDED" && "$st" != "FAILED" ]]; then
      gcloud batch jobs delete "${SUBMITTED_JOBS[$idx]}" \
        --project "$PROJECT" \
        --location "$REGION" \
        --quiet >/dev/null 2>&1 || true
    fi
  done
fi

# 4. Download all available JSON reports to OUT_DIR/reports/
echo "DOWNLOAD_REPORTS: fetching ${GCS_REPORTS_PREFIX}/*.json -> ${OUT_DIR}/reports/"
gcs_cp "${GCS_REPORTS_PREFIX}/*.json" "${OUT_DIR}/reports/" || true

if [[ "$KEEP_GCS" -eq 0 ]]; then
  gcs_rm_recursive "$GCS_RUN_PREFIX" || true
fi

# 5. Assert ZERO orphaned VMs remain for this sweep (wait briefly for Batch teardown)
ORPHAN_VMS=""
for _ in 1 2 3 4 5 6; do
  ORPHAN_VMS="$(gcloud compute instances list \
    --project "$PROJECT" \
    --filter="(name~wrela-calib-${RUN_ID} OR labels.run-id=${RUN_ID}) AND status!=TERMINATED" \
    --format="value(name,zone,status)" 2>/dev/null || true)"
  if [[ -z "$ORPHAN_VMS" ]]; then
    break
  fi
  sleep 10
done

END_EPOCH="$(date +%s)"
WALL_SECONDS=$((END_EPOCH - START_EPOCH))
REPORT_COUNT="$(find "$OUT_DIR/reports" -maxdepth 1 -type f -name '*.json' | wc -l | tr -d ' ')"

FAILED_JOBS=0
for idx in "${!SUBMITTED_JOBS[@]}"; do
  echo "JOB_RESULT name=${SUBMITTED_JOBS[$idx]} family=${FAMILIES[$idx]} state=${JOB_STATES[$idx]}"
  if [[ "${JOB_STATES[$idx]}" != "SUCCEEDED" ]]; then
    FAILED_JOBS=$((FAILED_JOBS + 1))
  fi
done

ORPHAN_COUNT=0
if [[ -n "$ORPHAN_VMS" ]]; then
  ORPHAN_COUNT="$(printf '%s\n' "$ORPHAN_VMS" | wc -l | tr -d ' ')"
fi

echo "SWEEP_SUMMARY run_id=${RUN_ID} wall_seconds=${WALL_SECONDS} reports_downloaded=${REPORT_COUNT}/16 failed_jobs=${FAILED_JOBS} orphan_vms=${ORPHAN_COUNT}"

if [[ -n "$ORPHAN_VMS" ]]; then
  echo "ERR: orphaned non-terminated VMs detected after Batch sweep:" >&2
  echo "$ORPHAN_VMS" >&2
  exit 1
fi
if [[ "$TIMED_OUT" -eq 1 || "$FAILED_JOBS" -gt 0 ]]; then
  echo "ERR: GCP Cloud Batch calibration sweep incomplete (timed_out=${TIMED_OUT}, failed_jobs=${FAILED_JOBS}, reports=${REPORT_COUNT}/16)" >&2
  exit 1
fi
if [[ "$REPORT_COUNT" -lt 16 ]]; then
  echo "ERR: expected 16 calibration reports (4 CPUs x 2 JITs x 2 cache modes), downloaded ${REPORT_COUNT}" >&2
  exit 1
fi
