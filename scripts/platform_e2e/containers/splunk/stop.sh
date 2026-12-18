#!/usr/bin/env bash
# Remove the container start.sh made (and nothing else).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"
docker rm -f -v "$e2e_prefix-splunk" >/dev/null 2>&1 || true
log "splunk container removed"
