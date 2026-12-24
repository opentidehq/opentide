#!/usr/bin/env bash
# Engine crates must stay I/O-free (library sources only; tests may touch the filesystem).
# Every crate under crates/ is measured unless it is named below, so a new one cannot
# pass unmeasured. The root is $1 when given (the script's tests).
set -euo pipefail
root="${1:-$(cd "$(dirname "$0")/../.." && pwd)}"
# The crates whose work is I/O.
io_crates="opentide opentide-cli opentide-compile opentide-connectors opentide-dataset
  opentide-fuzz opentide-fuzz-engine opentide-lsp opentide-workspace"
fail=0
for name in $io_crates; do
  if [[ ! -d "$root/crates/$name/src" ]]; then
    echo "check-io-free.sh names $name, which has no crates/$name/src"
    fail=1
  fi
done
measured=0
for dir in "$root"/crates/*/; do
  crate="$(basename "$dir")"
  [[ -f "$dir/Cargo.toml" ]] || continue
  [[ " ${io_crates//$'\n'/ } " == *" $crate "* ]] && continue
  if [[ ! -d "$dir/src" ]]; then
    echo "$crate has no src: it was not measured"
    fail=1
    continue
  fi
  measured=$((measured + 1))
  status=0
  matches="$(grep -R --include='*.rs' -nE 'use std::fs|std::fs::' "$dir/src")" || status=$?
  case "$status" in
    0)
      echo "std::fs found in $crate/src:"
      echo "$matches"
      fail=1
      ;;
    1) ;;
    *)
      echo "grep failed ($status) on $crate/src: it was not measured"
      fail=1
      ;;
  esac
done
if [[ "$measured" -eq 0 ]]; then
  echo "no crate was measured under $root/crates"
  fail=1
fi
exit "$fail"
