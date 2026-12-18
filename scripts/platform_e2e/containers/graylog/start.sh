#!/usr/bin/env bash
# Start Graylog (with OpenSearch and MongoDB) for the platform end-to-end tier,
# ready for opentide, and print the environment the harness needs:
#
#   eval "$(bash scripts/platform_e2e/containers/graylog/start.sh 7.2.2)"
#
# Versions: 7.2.2 (the default) and 6.3.5, the two lines the connector and the
# Lucene oracle (scripts/engine/oracles/graylog/probes.py) are held to; 6.3 is
# the floor `graylog_version_unsupported` names.
#
# What it builds, for the version in $1:
#   - Graylog, OpenSearch 2.19.1 (security plugin off, single node) and
#     MongoDB 7.0, on one docker network; Graylog's API and the GELF HTTP
#     input are bound to 127.0.0.1 only. The images are pinned by digest in
#     images.txt (E2E_REGISTRY swaps docker.io for a mirror);
#   - a generated password secret and admin password (the user `admin`);
#   - through seed.py: users with API tokens for opentide's connector (HTTP
#     Basic `<token>:token`: two administrators, a reader and a user of the
#     documented least privilege), the index set `e2e sysmon` with the streams
#     `sysmon`, `network` and `quiet`, two HTTP notifications (the rules'
#     `soc-slack` and `pager` aliases), a lookup table, a GELF HTTP input and
#     the Sysmon-like messages of seed_data.py (ten in the last half hour and
#     ten on each of the three previous UTC days, at fixed times, for `backtest`),
#     so `query`, `validate query --live` and `backtest` have data.
#
# Environment (all optional):
#   E2E_CONTAINER_PREFIX     container and network name prefix (opentide-e2e)
#   E2E_GRAYLOG_PORT         the API on 127.0.0.1 (19000)
#   E2E_GRAYLOG_GELF_PORT    the GELF HTTP input on 127.0.0.1 (12201)
#   E2E_GRAYLOG_OS_HEAP      OpenSearch's JVM heap (768m)
#   E2E_GRAYLOG_HEAP         Graylog's JVM heap (768m)
#   E2E_REGISTRY             registry to pull from (docker.io)
#   E2E_PULL_ATTEMPTS, E2E_PULL_DELAY   see common.sh
#
# Everything but the `export` lines goes to stderr. Stop with stop.sh.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"

version="${1:-7.2.2}"
case "$version" in
  6.3.* | 7.*) ;;
  *) die "Graylog $version: only the 6.3 and 7.x lines are supported" ;;
esac
port="${E2E_GRAYLOG_PORT:-19000}"
gelf_port="${E2E_GRAYLOG_GELF_PORT:-12201}"
os_heap="${E2E_GRAYLOG_OS_HEAP:-768m}"
gl_heap="${E2E_GRAYLOG_HEAP:-768m}"
registry="${E2E_REGISTRY:-docker.io}"
net="$e2e_prefix-graylog-net"
mongo_name="$e2e_prefix-graylog-mongo"
os_name="$e2e_prefix-graylog-os"
gl_name="$e2e_prefix-graylog"
url="http://127.0.0.1:$port"

pin() { # <ref>: the image to run, from the registry, by digest
  pull_image "$(image_pin "$here/images.txt" "$1")" "$registry/$1" "mirror.gcr.io/$1"
}
mongo_image="$(pin mongo:7.0)"
os_image="$(pin opensearchproject/opensearch:2.19.1)"
gl_image="$(pin "graylog/graylog:$version")"

docker rm -f -v "$gl_name" "$os_name" "$mongo_name" >/dev/null 2>&1 || true
docker network rm "$net" >/dev/null 2>&1 || true
docker network create "$net" >/dev/null

password="e2e-$(rand_hex 10)"
secret="$(rand_hex 32)"
sha2="$(printf '%s' "$password" | sha256sum | cut -d' ' -f1)"

log "starting $mongo_name and $os_name"
docker run -d --name "$mongo_name" --network "$net" "$mongo_image" >/dev/null
docker run -d --name "$os_name" --network "$net" \
  -e discovery.type=single-node \
  -e DISABLE_SECURITY_PLUGIN=true \
  -e DISABLE_INSTALL_DEMO_CONFIG=true \
  -e OPENSEARCH_JAVA_OPTS="-Xms$os_heap -Xmx$os_heap" \
  -e action.auto_create_index=false \
  -e cluster.routing.allocation.disk.threshold_enabled=false \
  "$os_image" >/dev/null

os_green() {
  docker exec "$os_name" curl -fsS 'http://127.0.0.1:9200/_cluster/health?wait_for_status=yellow&timeout=5s' >/dev/null
}
wait_for 240 "OpenSearch" os_green

log "starting $gl_name from $gl_image"
docker run -d --name "$gl_name" --network "$net" \
  -p "127.0.0.1:$port:9000" -p "127.0.0.1:$gelf_port:12201" \
  -e GRAYLOG_PASSWORD_SECRET="$secret" \
  -e GRAYLOG_ROOT_PASSWORD_SHA2="$sha2" \
  -e GRAYLOG_HTTP_BIND_ADDRESS=0.0.0.0:9000 \
  -e GRAYLOG_HTTP_EXTERNAL_URI="$url/" \
  -e GRAYLOG_MONGODB_URI="mongodb://$mongo_name:27017/graylog" \
  -e GRAYLOG_ELASTICSEARCH_HOSTS="http://$os_name:9200" \
  -e GRAYLOG_SERVER_JAVA_OPTS="-Xms$gl_heap -Xmx$gl_heap -Dlog4j2.formatMsgNoLookups=true" \
  -e GRAYLOG_TELEMETRY_ENABLED=false \
  "$gl_image" >/dev/null

gl_alive() { curl -fsS "$url/api/system/lbstatus" | grep -q ALIVE; }
wait_for 420 "Graylog" gl_alive

actual="$(curl -fsS -u "admin:$password" "$url/api/system" |
  python3 -I -c 'import json,sys; print(json.load(sys.stdin)["version"].split("+")[0])')"
log "Graylog $actual at $url"

seeded="$(E2E_GRAYLOG_URL="$url" E2E_GRAYLOG_ADMIN_USER=admin E2E_GRAYLOG_ADMIN_PASSWORD="$password" \
  E2E_GRAYLOG_GELF_URL="http://127.0.0.1:$gelf_port/gelf" python3 -I "$here/seed.py")" ||
  die "seed.py failed (docker logs $gl_name)"
field() { printf '%s' "$seeded" | python3 -I -c "import json,sys; print(json.load(sys.stdin)['$1'])"; }

cat <<EOF
export E2E_GRAYLOG_VERSION=$actual
export E2E_GRAYLOG_URL=$url
export E2E_GRAYLOG_TOKEN=$(field token)
export E2E_GRAYLOG_TOKEN_B=$(field token_b)
export E2E_GRAYLOG_TOKEN_READER=$(field token_reader)
export E2E_GRAYLOG_TOKEN_SCOPED=$(field token_scoped)
export E2E_GRAYLOG_ADMIN_USER=admin
export E2E_GRAYLOG_ADMIN_PASSWORD=$password
export E2E_GRAYLOG_STREAM=sysmon
export E2E_GRAYLOG_STREAM_ID=$(field stream_id)
export E2E_GRAYLOG_STREAM2=network
export E2E_GRAYLOG_STREAM2_ID=$(field network_id)
export E2E_GRAYLOG_STREAM_QUIET=quiet
export E2E_GRAYLOG_STREAM_QUIET_ID=$(field quiet_id)
export E2E_GRAYLOG_INDEX_SET_ID=$(field index_set_id)
export E2E_GRAYLOG_NOTIFICATION=soc-slack
export E2E_GRAYLOG_NOTIFICATION_ID=$(field notification_id)
export E2E_GRAYLOG_NOTIFICATION2=pager
export E2E_GRAYLOG_NOTIFICATION2_ID=$(field pager_id)
export E2E_GRAYLOG_CONTAINER=$gl_name
export E2E_GRAYLOG_GELF_URL=http://127.0.0.1:$gelf_port/gelf
EOF
