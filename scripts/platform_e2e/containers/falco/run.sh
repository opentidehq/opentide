#!/usr/bin/env bash
# Load every Sysdig rule opentide can generate into a real Falco.
#
#   bash scripts/platform_e2e/containers/falco/run.sh [<falco-version>...]
#
# Sysdig Secure cannot be self-hosted, but it runs Falco: this takes the
# request `opentide deploy --dry-run --platform sysdig` compiles for each rule
# of tests/, crates/testdata/ and the Falco corpus, writes it as a Falco rules
# file (with the organisation's macros and lists, and the default
# falcosecurity rules and the plugins' rules loaded first), and validates it
# with `falco --validate` in the image of each version. See falco_load.py for
# what a verdict means, pins.json for the pinned images (by digest), rules and
# plugins (by SHA-256), and known.json for the refusals that are not defects.
#
# Versions default to every one of pins.json: the latest (0.45.2, the Falco
# oracle's pin) and the oldest (0.40.0, a floor: the specifications name
# Sysdig agent versions, not a Falco one). Exit 1 when a rule fails to load on
# a version for a reason nothing explains.
#
# Environment (all optional):
#   OPENTIDE             the opentide binary (default: opentide on PATH)
#   E2E_FALCO_WORK       scratch and download cache (default: a temporary directory)
#   E2E_FALCO_REPORT     where to write the JSON report (default: <work>/falco-report.json)
#   E2E_REGISTRY         registry to pull from (docker.io)
#   E2E_PULL_ATTEMPTS, E2E_PULL_DELAY   see common.sh
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../../../.." && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"

opentide="${OPENTIDE:-opentide}"
command -v "$opentide" >/dev/null || die "no opentide binary: set OPENTIDE"
work="${E2E_FALCO_WORK:-$(mktemp -d "${TMPDIR:-/tmp}/e2e-falco.XXXXXX")}"
mkdir -p "$work"
report="${E2E_FALCO_REPORT:-$work/falco-report.json}"
registry="${E2E_REGISTRY:-docker.io}"

versions=("$@")
if [ "${#versions[@]}" = 0 ]; then
  mapfile -t versions < <(python3 -I -c 'import json,sys; print("\n".join(json.load(open(sys.argv[1]))["versions"]))' "$here/pins.json")
fi
for version in "${versions[@]}"; do
  pin="$(python3 -I -c '
import json, sys
v = json.load(open(sys.argv[1]))["versions"].get(sys.argv[2])
print("" if v is None else v["image"] + " " + v["digest"])' "$here/pins.json" "$version")"
  [ -n "$pin" ] || die "Falco $version is not in pins.json"
  read -r image digest <<<"$pin"
  # The image is pulled by digest; falco_load.py runs it from the local copy
  # under docker.io's name, so a mirror's copy is retagged to it.
  pulled="$(pull_image "$digest" "$registry/$image" "mirror.gcr.io/$image")"
  [ "$pulled" = "$image@$digest" ] || docker tag "$pulled" "$image@$digest" 2>/dev/null || true
done

log "loading the rules into Falco ${versions[*]} (work: $work)"
python3 -I "$here/falco_load.py" --opentide "$(command -v "$opentide")" --repo "$root" --work "$work" \
  --versions "$(IFS=,; echo "${versions[*]}")" --report "$report"
status=$?
log "report: $report"
exit "$status"
