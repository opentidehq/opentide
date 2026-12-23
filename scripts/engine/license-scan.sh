#!/usr/bin/env bash
# License scan: release artifacts must not contain an oracle reference
# (Microsoft Kusto.Language, a Splunk SDK, an Elastic or Lucene parser, the
# YARA-X compiler crate with its wasmtime, yara-python, VRL's Datadog search
# grammar, whose rule `multitermlookahead` no opentide grammar has, pySigma, LGPL-2.1, whose
# wheel is `pysigma-<version>` and whose loader is `sigma/collection.py`, and SentinelOne's
# `pq_lint.py` and `pq_live_cases.json` (AGPL-3.0), whose module docstring and description no
# opentide file repeats). The oracles are
# CI-only. `yara-x-parser` and `yara-x-fmt` ship; `yara-x-<version>` is the
# compiler crate's source path, which they never contain.
# Usage: license-scan.sh [--product] <file-or-dir>...  (zips, tarballs and .crate files are unpacked)
#
# --product scans what carries opentide's own package data (the `opentide`
# binaries and their WASI module `opentide-wasm32-wasip1.wasm`, the opentide-cli
# crate and @opentide/opentide, as the PyPI wheel
# always has): its `platform_sdk` explain page
# (src/opentide/data/diagnostics/platform_sdk.md, still shipped though the Rust
# `doctor` has no such check since UC-6.2) names `splunklib`, the Python module
# of the Splunk platform client, not an oracle. Every other oracle reference
# still fails it.
set -euo pipefail
pattern='kusto[._-]language|splunklib|splunk[-_]sdk|@elastic/esql|kbn-es-query|EqlBaseParser|org/apache/lucene/queryparser|yara-x-[0-9]|yara[-_]python|wasmtime|multitermlookahead|offline lint for SentinelOne PowerQuery|Live regression cases for the powerquery skill|pysigma-[0-9]|pysigma_[0-9]|sigma/collection\.py'
if [[ "${1:-}" == "--product" ]]; then
  shift
  pattern='kusto[._-]language|splunk[-_]sdk|@elastic/esql|kbn-es-query|EqlBaseParser|org/apache/lucene/queryparser|yara-x-[0-9]|yara[-_]python|wasmtime|multitermlookahead|offline lint for SentinelOne PowerQuery|Live regression cases for the powerquery skill|pysigma-[0-9]|pysigma_[0-9]|sigma/collection\.py'
fi
if [[ $# -eq 0 ]]; then
  echo "usage: $0 [--product] <file-or-dir>..."
  exit 2
fi
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

n=0
while IFS= read -r -d '' file; do
  n=$((n + 1))
  case "$file" in
    *.whl | *.zip | *.nupkg | *.vsix)
      mkdir -p "$scratch/$n" && unzip -q "$file" -d "$scratch/$n" ;;
    *.tar.gz | *.tgz | *.crate)
      mkdir -p "$scratch/$n" && tar -xzf "$file" -C "$scratch/$n" ;;
  esac
done < <(find "$@" -type f -print0)

hits="$(
  {
    find "$@" "$scratch" -type f \( -iname '*kusto*' -o -iname 'splunklib*' -o -iname 'lucene-*.jar' -o -iname 'EqlBase*' -o -iname 'yara_x*.so' -o -iname 'yara.cpython*' -o -iname 'pq_lint*' -o -iname 'pq_live_cases*' -o -iname 'pysigma*' \)
    grep -RailE "$pattern" "$@" "$scratch" || true
  } | sort -u
)"
if [[ -n "$hits" ]]; then
  echo "$hits"
  echo "an oracle reference is in the release artifacts"
  exit 1
fi
echo "no oracle references in $n artifact files"
