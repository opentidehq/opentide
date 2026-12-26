#!/usr/bin/env bash
# The survivors the nightly would file for this branch, before it merges: cargo-mutants on the
# committed Rust lines that changed since development, with the nightly's exclusions (the functions
# Verus proves, .cargo/mutants.toml's). Optional, never a gate
# (.agents/skills/mutants/SKILL.md, section 6). About one mutant per ten new lines; each rebuilds
# its crate and runs its tests: 5 s in opentide-core, 80 s in the connectors, over 2 minutes in the CLI.
#
#   scripts/mutants-check.sh --list            # what would run: builds nothing
#   scripts/mutants-check.sh                   # all of it, on a warm CARGO_TARGET_DIR
#   scripts/mutants-check.sh -p opentide-kql -F 'fn_a|fn_b'   # any cargo-mutants argument narrows it
#
# BASE names another base (origin/development). It mutates this checkout in place: leave it alone
# until the run ends. The outcome is in mutants.out/ and the exit code (0: none survived, 2: some did).
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
  echo "commit first: a run rewrites the files in place" >&2
  exit 1
fi
base="$(git merge-base "${BASE:-origin/development}" HEAD)"
diff="$(mktemp)"
trap 'rm -f "${diff}"' EXIT
PYTHONPATH=scripts/ci python3 - "${base}" > "${diff}" <<'PY'
import sys

import nightly_mutants as nightly

print(nightly.night_diff(sys.argv[1], "HEAD", {}, nightly.run), end="")
PY
if [ ! -s "${diff}" ]; then
  echo "no Rust line that is mutated changed since ${base}"
  exit 0
fi
listed="$(python3 scripts/ci/nightly_mutants.py exclude-args --diff "${diff}")"
proved=()
if [ -n "${listed}" ]; then mapfile -t proved <<< "${listed}"; fi

# As in the nightly: with warnings denied, a mutant that leaves a variable unused would not build
# and would count as unviable, a survivor nobody sees.
RUSTFLAGS="${RUSTFLAGS:-}"
export RUSTFLAGS="${RUSTFLAGS//-Dwarnings/}"

run=(--in-place --cap-lints false --timeout-multiplier 3 --build-timeout 600)
for arg in "$@"; do
  if [ "${arg}" = --list ]; then run=(); fi
done
cargo mutants --in-diff "${diff}" ${proved[@]+"${proved[@]}"} ${run[@]+"${run[@]}"} "$@"
