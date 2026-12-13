#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
shasum -a 256 -c manuscript/v4-b/SHA256SUMS
scripts/check-lean.sh
