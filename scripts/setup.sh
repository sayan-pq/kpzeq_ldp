#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# The upstream Lake package expects a nested checkout of its Mathlib revision.
rev=6d381fc4ce64cb8b6afee6690399498ccf7abdd1
if [[ ! -e hskpz_bulk ]]; then
  git clone --no-checkout --depth 1 https://github.com/sayan-pq/hskpz_bulk.git hskpz_bulk
  git -C hskpz_bulk fetch --depth 1 origin "$rev"
  git -C hskpz_bulk checkout --detach "$rev"
fi
if [[ "$(git -C hskpz_bulk rev-parse HEAD)" != "$rev" ]]; then
  echo "Expected hskpz_bulk revision $rev" >&2
  exit 1
fi
bash hskpz_bulk/scripts/setup-mathlib.sh
lake exe cache get
