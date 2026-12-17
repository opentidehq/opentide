#!/usr/bin/env bash
# Remove the containers and the network start.sh made (and nothing else).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"
docker rm -f -v "$e2e_prefix-graylog" "$e2e_prefix-graylog-os" "$e2e_prefix-graylog-mongo" >/dev/null 2>&1 || true
docker network rm "$e2e_prefix-graylog-net" >/dev/null 2>&1 || true
log "graylog containers removed"
