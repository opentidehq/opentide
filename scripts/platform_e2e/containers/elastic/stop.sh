#!/usr/bin/env bash
# Remove the containers, the network and the certificates start.sh made (and nothing else).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"
docker rm -f -v "$e2e_prefix-elastic-kibana" "$e2e_prefix-elastic-es" >/dev/null 2>&1 || true
docker network rm "$e2e_prefix-elastic-net" >/dev/null 2>&1 || true
rm -rf "${TMPDIR:-/tmp}/$e2e_prefix-elastic-certs"
log "elastic containers removed"
