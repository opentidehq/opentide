#!/usr/bin/env bash
# Prunes the proof job's target directory before actions/cache saves it
# (#2717, ci.yml's `verify` job): keeps the third-party crates that Verus's
# Rust and the workspace's toolchain compiled, and removes every artefact of a
# workspace crate (opentide-*, xtask-verus), the incremental caches and the
# timing reports. A workspace crate is compiled, and its proofs run, on every
# run whatever the cache holds: Cargo judges a workspace crate by its sources'
# modification times, which a fresh checkout renews, and `cargo verus` proves
# every crate it is asked to. Removing them keeps a stale artefact out of the
# cache altogether, and the cache small.
#
# Usage: scripts/ci/prune-proof-target.sh <target directory>
set -euo pipefail

target="${1:?usage: prune-proof-target.sh <target directory>}"
[[ -d "${target}" ]] || exit 0

find "${target}" -type d -name cargo-timings -prune -exec rm -rf {} +
find "${target}" -type d -name incremental -prune -exec rm -rf {} +
find "${target}" \( \
    -name 'opentide-*' -o -name 'opentide_*' -o -name 'libopentide_*' \
    -o -name 'xtask-verus*' -o -name 'xtask_verus*' -o -name 'libxtask_verus*' \
  \) -prune -exec rm -rf {} +
