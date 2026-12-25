#!/usr/bin/env bash
# Runs a command with the wall clock moved SHIFT_CLOCK_DAYS days ahead (default 400):
#
#   scripts/ci/ahead.sh uv run --no-sync pytest tests/test_sdk -q --no-cov
#
# As Cargo's runner it moves the clock of the test programs only, not the compiler's:
#
#   export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="$PWD/scripts/ci/ahead.sh"
#
# Linux with glibc and a C compiler. It fails when the clock did not move: a run on
# today's clock would pass and check nothing.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export SHIFT_CLOCK_DAYS="${SHIFT_CLOCK_DAYS:-400}"

library="${CARGO_TARGET_DIR:-${here}/../../target}/shift_clock.so"
if [[ ! "${library}" -nt "${here}/shift_clock.c" ]]; then
  # Under a name of its own, then moved: test programs start side by side.
  mkdir -p "$(dirname "${library}")"
  "${CC:-cc}" -shared -fPIC -O2 -Wall -Werror -o "${library}.$$" "${here}/shift_clock.c"
  mv -f "${library}.$$" "${library}"
fi

today=$(($(date +%s) / 86400))
moved=$(($(LD_PRELOAD="${library}" date +%s) / 86400))
if ((moved - today < SHIFT_CLOCK_DAYS)); then
  echo "ahead: the clock did not move (${today} to ${moved}, in days)" >&2
  exit 1
fi

LD_PRELOAD="${library}${LD_PRELOAD:+:${LD_PRELOAD}}" exec "$@"
