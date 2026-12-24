#!/usr/bin/env bash
# Clippy (-D warnings) over every target of the workspace for the OSes the pull
# request's Linux jobs never build: Windows (x86_64-pc-windows-msvc) and macOS
# (aarch64-apple-darwin), from Linux. A `cfg`-gated item or test file that
# compiles on Linux only (dead code when a gate leaves its caller out, a
# harness-less test with no `main`, an unused import) used to surface a day later,
# in the nightly's Engine tests on those OSes.
#
# `cargo check` and clippy never link, but the C build scripts (ring) still
# compile and archive C and assembly with a toolchain for the target, which
# a Linux runner lacks. Their outputs are never read here, so stand-in compiler,
# assembler and archiver write empty files: the Rust is type-checked and linted
# for the target's cfgs, nothing is built, run or linked.
#
# Usage: scripts/ci/cross-check.sh [TARGET...]   (default: both)
# Always the facade's features changes.py's FEATURES lists (the nightly's Engine tests
# build with them; a test holds the two lists equal), whatever crates the change touches.
# tests/test_ci/test_workflows.py holds the job that runs this.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "${root}"

targets=("$@")
if [[ ${#targets[@]} -eq 0 ]]; then
  targets=(x86_64-pc-windows-msvc aarch64-apple-darwin)
fi

shim="$(mktemp -d)"
trap 'rm -rf "${shim}"' EXIT

# The compiler and assembler: an empty object where `-o`, `-Fo` or `/Fo` names one.
cat > "${shim}/stub-cc" <<'SH'
#!/bin/sh
out=
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out="$2"; shift ;;
    -Fo*) out="${1#-Fo}" ;;
    /Fo*) out="${1#/Fo}" ;;
  esac
  shift
done
[ -n "$out" ] && : > "$out"
exit 0
SH
# The archiver: an empty archive where `-out:` (lib.exe's form) or `rcs` (ar's) names one.
cat > "${shim}/stub-ar" <<'SH'
#!/bin/sh
for a in "$@"; do
  case "$a" in
    -out:*|/out:*|-OUT:*|/OUT:*) : > "${a#*:}" ;;
  esac
done
if [ "${1#*c}" != "$1" ] && [ -n "${2:-}" ]; then : > "$2"; fi
exit 0
SH
chmod +x "${shim}/stub-cc" "${shim}/stub-ar"
# ring looks for `nasm` on PATH for the Windows target.
ln -s stub-cc "${shim}/nasm"
export PATH="${shim}:${PATH}"

# No compiler wrapper: the cc crate prefixes a C compiler with `RUSTC_WRAPPER` when it
# is sccache, and sccache cannot run a stand-in that writes nothing (the compile fails).
unset RUSTC_WRAPPER CARGO_BUILD_RUSTC_WRAPPER

features="opentide/analysis,opentide/cli,opentide/connectors,opentide/lsp,opentide/plugins,opentide/queries"

# The crates built for the host (proc macros and what build scripts use) run for moments:
# optimising them, as the dev profile does, held up the first engine crate for over a minute.
host='profile.dev.package."*".opt-level=0'

for target in "${targets[@]}"; do
  rustup target add "${target}" > /dev/null
  var="${target//-/_}"
  export "CC_${var}=${shim}/stub-cc" "AR_${var}=${shim}/stub-ar"
  echo "::group::clippy --workspace --all-targets --target ${target}"
  cargo clippy --config "${host}" --workspace --all-targets --locked --target "${target}" \
    --features "${features}" -- -D warnings
  echo "::endgroup::"
done
