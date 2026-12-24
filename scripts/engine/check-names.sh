#!/usr/bin/env bash
# Names: opentide, never otide. No opentide-sql crate/package.
# Documentation that forbids those names, and the throwing createOtideClient
# stub, are allowed.
#
# The crates' sources, tests, guides and manifests, and xtask, state their own
# contracts: never "the oracle's ..." or
# "the oracle does ..." in any case (the retired Python CLI is not the spec,
# and "oracle" is kept for the vendor parsers) and never a `.py` file that is
# not in this tree (#1958). Any mention fails.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
hits="$(
  grep -RIn --exclude-dir=target --exclude-dir=.git --exclude-dir=node_modules --exclude-dir=dist \
    -E 'createOtideClient\(|opentide-sql' "$root" \
    | grep -v 'check-names' \
    | grep -vE 'not a valid|never use|never |There is no|out of scope|@deprecated|is rejected' \
    | grep -v 'export function createOtideClient' \
    | grep -v 'index.test.ts' \
    || true
)"
if [[ -n "$hits" ]]; then
  echo "$hits"
  echo "forbidden identifier found"
  exit 1
fi

# Python files of other repositories that the sources cite on purpose:
# opentidehq/specifications' reference checker for the Exabeam Query Language,
# and its tests, whose block-code cases opentide-schema runs, and the reference
# validator of the backtest budget file, which a fixture there (copied
# verbatim) names.
external_py=" scripts/exabeam_language.py test_platform_exabeam.py scripts/test_rfc_0023.py "
# Lines that name a vendor parser's oracle (Kusto's, in opentide-kql), not
# the retired Python CLI.
VENDOR_ORACLE="as the oracle probes|The oracle the lazy catalog is held to"
tracked_py="$(git -C "$root" ls-files '*.py')"
py_in_tree() {
  local name="$1" path
  [[ "$external_py" == *" $name "* ]] && return 0
  # A guide's link to a file outside its crate (`../../scripts/ci/x.py`).
  while [[ "$name" == ../* ]]; do name="${name#../}"; done
  while IFS= read -r path; do
    [[ "$path" == "$name" || "$path" == */"$name" ]] && return 0
  done <<<"$tracked_py"
  return 1
}
# Paths of the live or recorded Python baseline (see scan_paths).
LIVE_BASELINE="^xtask/(src/bench/|tests/(cmd/bench|bench\\.rs)|AGENTS\\.md)"
retired_mentions() {
  local dir="$1" hit
  # Any case: "the oracle's ...", "oracles' ...", "the Python oracle", and
  # "the oracle" with a verb or anything else after it ("the oracle did",
  # "the oracle (0.23) does", `in_the_oracles_order`). The vendor-parser
  # oracles are named by their own words: their recordings under
  # `oracles/`, and the two KQL comments in VENDOR_ORACLE.
  { grep -RHInE -i --exclude-dir=target --exclude-dir=oracles "oracle's|oracles'|python oracle|(^|[^a-z])the[ _]oracles?([^a-z/]|\$)" "$dir" || true; } \
    | grep -vE "$VENDOR_ORACLE" || true
  # A name followed by `(` is a call (pyo3's `value.py()`), not a file.
  { grep -RHInoE --exclude-dir=target --exclude-dir=oracles '[A-Za-z0-9_./-]+\.py\b\(?' "$dir" || true; } | while IFS= read -r hit; do
    [[ "$hit" == *"(" ]] && continue
    py_in_tree "${hit##*:}" || echo "$hit"
  done
}
# Where the scan reads: each crate's sources, tests, guide and manifest, the
# crates' own guide, and xtask. Left out: the vendor parsers' recordings and
# fixtures (`oracles/` folders), and the tools that hold a pinned release of
# the Python CLI as a baseline (the benchmarks' recorded medians:
# `xtask/src/bench`, its tests and xtask's guide), which name that baseline "the oracle" because it is one.
scan_paths=()
for crate in "$root"/crates/*/; do
  crate="${crate%/}"
  for path in "$crate/src" "$crate/tests" "$crate/AGENTS.md" "$crate/Cargo.toml"; do
    [[ -e "$path" ]] && scan_paths+=("$path")
  done
done
scan_paths+=("$root/crates/AGENTS.md" "$root/xtask")
failed=0
for dir in "${scan_paths[@]}"; do
  mentions="$(retired_mentions "$dir" | sed "s|^$root/||" | grep -vE "$LIVE_BASELINE" || true)"
  if [[ -n "$mentions" ]]; then
    echo "$mentions"
    echo "${dir#"$root"/}: mentions of the retired Python CLI (\"the oracle\" in any form, or a .py file not in the tree)."
    echo "  Say what the code does and the contract it keeps instead (#1958)."
    failed=1
  fi
done

# The crates' sources and xtask's say what the code does and the contract it
# keeps, not that a behaviour was copied from the retired Python CLI (#2197,
# after #1958): no `[Errno 2]`, no `requests.HTTPError`, no "match Python", no
# "Python's <behaviour>", no "the frozen Python models", no "ported from", no
# "the Python check". Statements about the plugin host, the SDK, `_native` and
# the `#[pyclass]` bindings are true and stay: say them without those phrases,
# or put the file in LINEAGE_KEPT with the reason. xtask's live Python
# baseline (LIVE_BASELINE) names the release it runs and is not read.
LINEAGE='\[Errno|requests\.[A-Za-z]*(Error|Exception)|Python'"'"'s|([Ff]rozen|[Ee]arlier|[Rr]etired|[Ff]ormer|[Oo]ld) Python|Python (CLI|port|implementation|original|keyword|private|check|ingest|pipeline)|([Mm]atch(es)?|[Mm]irror(s|ed)?|[Ss]ame as|[Ll]ike|[Aa]s) (the )?Python\b( does| did| has| had| reads| prints|\)|,|\.|$)|the Python names|(^|[^A-Za-z])[Pp]orted from|[Cc]opied from (the )?Python'
# Files that still hold such a phrase and are not swept yet. Empty since the
# last crate was swept (#2197); the mechanism stays for a file that must be
# swept later. Only ever shrink this list: a file that no longer matches must
# come off it, and a new hit anywhere else fails.
LINEAGE_PENDING=()
# Files whose match is a true statement about the SDK, with the reason.
LINEAGE_KEPT=(
  crates/opentide/src/connectors.rs # the SDK's async surfaces: Node's promises, Python's awaitables
)
lineage_paths=("$root"/crates/*/src)
[[ -d "$root/xtask/src" ]] && lineage_paths+=("$root/xtask/src")
lineage_hits="$(
  { grep -RHInE "$LINEAGE" "${lineage_paths[@]}" 2>/dev/null || true; } \
    | sed "s|^$root/||" | { grep -vE "$LIVE_BASELINE" || true; }
)"
lineage_failed=0
while IFS= read -r hit; do
  [[ -n "$hit" ]] || continue
  file="${hit%%:*}"
  allowed=0
  for known in ${LINEAGE_PENDING[@]+"${LINEAGE_PENDING[@]}"} "${LINEAGE_KEPT[@]}"; do
    if [[ "$known" == "$file" ]]; then allowed=1; break; fi
  done
  if ((!allowed)); then
    echo "$hit"
    lineage_failed=1
  fi
done <<<"$lineage_hits"
if ((lineage_failed)); then
  echo "A comment cites the retired Python CLI as the reason for a behaviour (\`[Errno\`, requests errors, \"match Python\", \"Python's ...\")."
  echo "  State the behaviour and the contract instead (#2197)."
  failed=1
fi
for known in ${LINEAGE_PENDING[@]+"${LINEAGE_PENDING[@]}"}; do
  if ! grep -qE "$LINEAGE" "$root/$known" 2>/dev/null; then
    echo "$known: no longer cites the retired Python CLI; remove it from LINEAGE_PENDING in scripts/engine/check-names.sh"
    failed=1
  fi
done
if ((failed)); then
  exit 1
fi
echo "names ok"
