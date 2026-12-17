#!/usr/bin/env bash
# Start Elasticsearch and Kibana for the platform end-to-end tier, ready for
# opentide, and print the environment the harness needs:
#
#   eval "$(bash scripts/platform_e2e/containers/elastic/start.sh 9.5.6)"
#
# What it builds, for the version in $1 (default 9.5.6; the floor is 8.19.x):
#   - Elasticsearch and Kibana from docker.elastic.co, pinned by the digests
#     in images.txt, on one docker network, bound to 127.0.0.1 only;
#   - security on (HTTP, no TLS: the Elastic connector's `ssl` only matters
#     for https) with generated passwords, and a Basic licence. ELASTIC_TRIAL=1
#     starts a 30-day trial licence instead, for a rule type that needs one
#     (machine learning, for example); no rule type the harness's Elastic target
#     deploys does;
#   - the Kibana space E2E_ELASTIC_SPACE (default `e2e`);
#   - a role, a user and an API key for opentide: Kibana `all` in that space
#     and the default one, `all` on the source and alert indices. That is
#     wider than a real least-privilege key (siemV2:all on 8.19, siemV5 plus
#     securitySolutionRulesV4 and securitySolutionAlertsV1 on 9.x, and index
#     privileges), because the feature names change with each release;
#   - the data stream `logs-e2e-default` with ECS process events (seed.py),
#     so `query`, `validate query --live` and `backtest` have data.
#
# Environment (all optional):
#   E2E_CONTAINER_PREFIX   container and network name prefix (opentide-e2e)
#   E2E_ELASTIC_ES_PORT    Elasticsearch on 127.0.0.1 (19200)
#   E2E_ELASTIC_KIBANA_PORT  Kibana on 127.0.0.1 (15601)
#   E2E_ELASTIC_SPACE      the Kibana space (e2e)
#   ELASTIC_TRIAL=1        trial licence
#   E2E_PULL_ATTEMPTS, E2E_PULL_DELAY   see common.sh
#
# Everything but the `export` lines goes to stderr. Stop with stop.sh.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"

version="${1:-9.5.6}"
es_port="${E2E_ELASTIC_ES_PORT:-19200}"
kb_port="${E2E_ELASTIC_KIBANA_PORT:-15601}"
space="${E2E_ELASTIC_SPACE:-e2e}"
net="$e2e_prefix-elastic-net"
es_name="$e2e_prefix-elastic-es"
kb_name="$e2e_prefix-elastic-kibana"
es_url="http://127.0.0.1:$es_port"
kb_url="http://127.0.0.1:$kb_port"

es_ref="docker.elastic.co/elasticsearch/elasticsearch:$version"
kb_ref="docker.elastic.co/kibana/kibana:$version"
es_image="$(pull_image "$(image_pin "$here/images.txt" "$es_ref")" "$es_ref")"
kb_image="$(pull_image "$(image_pin "$here/images.txt" "$kb_ref")" "$kb_ref")"

docker rm -f "$kb_name" "$es_name" >/dev/null 2>&1 || true
docker network rm "$net" >/dev/null 2>&1 || true
docker network create "$net" >/dev/null

elastic_password="e2e-$(rand_hex 12)"
kibana_system_password="e2e-$(rand_hex 12)"
opentide_password="e2e-$(rand_hex 12)"
# Kibana's saved objects, sessions and reports need keys of 32 characters or more.
kb_key() { rand_hex 32; }

licence=basic
[ "${ELASTIC_TRIAL:-0}" = 1 ] && licence=trial

log "starting $es_name from $es_image"
docker run -d --name "$es_name" --network "$net" -p "127.0.0.1:$es_port:9200" \
  -e discovery.type=single-node \
  -e xpack.security.enabled=true \
  -e xpack.security.http.ssl.enabled=false \
  -e xpack.license.self_generated.type="$licence" \
  -e cluster.routing.allocation.disk.threshold_enabled=false \
  -e ELASTIC_PASSWORD="$elastic_password" \
  -e ES_JAVA_OPTS="-Xms1g -Xmx1g" \
  "$es_image" >/dev/null

# es <method> <path> [json body]: Elasticsearch as the superuser, body on
# stdout; fails on an HTTP error.
es() {
  local method="$1" path="$2" body="${3:-}"
  if [ -n "$body" ]; then
    curl -fsS -u "elastic:$elastic_password" -X "$method" "$es_url$path" \
      -H 'Content-Type: application/json' -d "$body"
  else
    curl -fsS -u "elastic:$elastic_password" -X "$method" "$es_url$path"
  fi
}
# kb <method> <path> [json body]: Kibana as the superuser.
kb() {
  local method="$1" path="$2" body="${3:-}"
  if [ -n "$body" ]; then
    curl -fsS -u "elastic:$elastic_password" -X "$method" "$kb_url$path" \
      -H 'Content-Type: application/json' -H 'kbn-xsrf: true' -d "$body"
  else
    curl -fsS -u "elastic:$elastic_password" -X "$method" "$kb_url$path" \
      -H 'kbn-xsrf: true'
  fi
}

es_up() { curl -fsS -u "elastic:$elastic_password" "$es_url/_cluster/health?wait_for_status=yellow&timeout=5s"; }
wait_for 240 "Elasticsearch" es_up

# Kibana signs in to Elasticsearch as kibana_system.
es POST /_security/user/kibana_system/_password \
  "{\"password\":\"$kibana_system_password\"}" >/dev/null

log "starting $kb_name from $kb_image"
docker run -d --name "$kb_name" --network "$net" -p "127.0.0.1:$kb_port:5601" \
  -e ELASTICSEARCH_HOSTS="http://$es_name:9200" \
  -e ELASTICSEARCH_USERNAME=kibana_system \
  -e ELASTICSEARCH_PASSWORD="$kibana_system_password" \
  -e XPACK_SECURITY_ENCRYPTIONKEY="$(kb_key)" \
  -e XPACK_ENCRYPTEDSAVEDOBJECTS_ENCRYPTIONKEY="$(kb_key)" \
  -e XPACK_REPORTING_ENCRYPTIONKEY="$(kb_key)" \
  -e TELEMETRY_OPTIN=false \
  -e NODE_OPTIONS="--max-old-space-size=1536" \
  "$kb_image" >/dev/null

kb_available() {
  curl -fsS -u "elastic:$elastic_password" "$kb_url/api/status" |
    python3 -I -c 'import json,sys; sys.exit(0 if json.load(sys.stdin)["status"]["overall"]["level"]=="available" else 1)'
}
wait_for 420 "Kibana" kb_available

log "creating the space $space, the role and user for opentide"
if [ "$space" != default ]; then
  kb POST /api/spaces/space "{\"id\":\"$space\",\"name\":\"opentide e2e\"}" >/dev/null
fi
spaces="[\"default\",\"$space\"]"
[ "$space" = default ] && spaces='["default"]'
kb PUT /api/security/role/opentide_e2e "$(cat <<JSON
{
  "elasticsearch": {
    "cluster": ["monitor", "manage_own_api_key"],
    "indices": [
      {"names": ["logs-*", "e2e-*", ".alerts-security.alerts-*", ".internal.alerts-security.alerts-*",
                 ".preview.alerts-security.alerts-*", ".internal.preview.alerts-security.alerts-*",
                 ".lists-*", ".items-*", ".siem-signals-*"],
       "privileges": ["all"]}
    ]
  },
  "kibana": [{"base": ["all"], "feature": {}, "spaces": $spaces}]
}
JSON
)" >/dev/null
es POST /_security/user/opentide_e2e \
  "{\"password\":\"$opentide_password\",\"roles\":[\"opentide_e2e\"],\"full_name\":\"opentide e2e\"}" >/dev/null

# The key is created as that user, so it carries the role's privileges.
api_key="$(curl -fsS -u "opentide_e2e:$opentide_password" -X POST "$es_url/_security/api_key" \
  -H 'Content-Type: application/json' -d '{"name":"opentide-e2e"}' |
  python3 -I -c 'import json,sys; print(json.load(sys.stdin)["encoded"])')"
[ -n "$api_key" ] || die "no API key"

log "seeding logs-e2e-default"
E2E_ELASTIC_ES_URL="$es_url" E2E_ELASTIC_USER=elastic E2E_ELASTIC_PASSWORD="$elastic_password" \
  python3 -I "$here/seed.py" >&2

actual="$(es GET / | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["version"]["number"])')"
log "Elasticsearch $actual, Kibana $kb_url, space $space, licence $licence"

cat <<EOF
export E2E_ELASTIC_VERSION=$actual
export E2E_ELASTIC_KIBANA_URL=$kb_url
export E2E_ELASTIC_ES_URL=$es_url
export E2E_ELASTIC_SPACE=$space
export E2E_ELASTIC_INDEX=logs-*
export E2E_ELASTIC_API_KEY=$api_key
export E2E_ELASTIC_USER=elastic
export E2E_ELASTIC_PASSWORD=$elastic_password
export E2E_ELASTIC_SSL=false
export E2E_ELASTIC_LICENCE=$licence
EOF
