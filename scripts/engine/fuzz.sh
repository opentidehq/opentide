#!/usr/bin/env bash
# Run one fuzz target with its seed corpora (fuzz/README.md, #182).
#   scripts/engine/fuzz.sh <target> [seconds]     default 300
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
target="${1:?target: kql spl esql eql kuery lucene falco cql yara exabeam yaral datadog tide protocol framing config cli serve from_node semantic lint fix index}"
seconds="${2:-300}"
seeds=()
case "$target" in
  kql|spl|esql|eql|kuery|lucene|falco|cql|yara|exabeam|yaral|datadog)
    [[ -d "$root/crates/testdata/corpus/$target" ]] && seeds+=("$root/crates/testdata/corpus/$target")
    [[ -d "$root/crates/testdata/conformance/external/$target" ]] && seeds+=("$root/crates/testdata/conformance/external/$target") ;;
  tide) seeds+=("$root/crates/testdata/objects" "$root/crates/testdata/workspaces/tide_corpus/objects") ;;
  protocol) seeds+=("$root/crates/opentide-fuzz/seeds/protocol") ;;
  framing) seeds+=("$root/crates/opentide-fuzz/seeds/framing") ;;
  config) seeds+=("$root/crates/opentide-fuzz/seeds/config") ;;
  cli) seeds+=("$root/crates/opentide-fuzz/seeds/cli") ;;
  serve) seeds+=("$root/crates/opentide-fuzz/seeds/serve") ;;
  from_node) seeds+=("$root/crates/opentide-fuzz/seeds/from_node") ;;
  semantic) seeds+=("$root/crates/opentide-fuzz/seeds/semantic") ;;
  lint) seeds+=("$root/crates/opentide-fuzz/seeds/lint") ;;
  fix) seeds+=("$root/crates/opentide-fuzz/seeds/fix") ;;
  index) seeds+=("$root/crates/opentide-fuzz/seeds/index") ;;
  *) echo "unknown target: $target" >&2; exit 2 ;;
esac
[[ -d "$root/crates/opentide-fuzz/regressions/$target" ]] && seeds+=("$root/crates/opentide-fuzz/regressions/$target")
mkdir -p "$root/fuzz/corpus/$target"
cd "$root"
# The dated nightly fuzz/NIGHTLY pins (CI's fuzz jobs install it); FUZZ_TOOLCHAIN overrides.
toolchain="${FUZZ_TOOLCHAIN:-$(cat "$root/fuzz/NIGHTLY")}"
exec cargo "+${toolchain}" fuzz run "$target" "fuzz/corpus/$target" "${seeds[@]}" -- \
  -timeout=10 -rss_limit_mb=4096 -max_total_time="$seconds"
