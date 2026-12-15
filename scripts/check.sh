#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
manifest=manuscript/v6-arxiv1/SHA256SUMS
shasum -a 256 -c "$manifest"
digest=$(awk '$2 ~ /\/manuscript\.tex$/ {print $1}' "$manifest")
if [[ -z "$digest" ]] || ! grep -Fq "$digest" formalization.yaml; then
  echo "The formalization source record must include the pinned TeX digest." >&2
  exit 1
fi
scripts/check-lean.sh
