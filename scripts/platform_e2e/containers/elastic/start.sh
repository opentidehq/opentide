#!/usr/bin/env bash
# Start Elasticsearch and Kibana for the platform end-to-end tier, ready for
# opentide, and print the environment the harness needs:
#
#   eval "$(bash scripts/platform_e2e/containers/elastic/start.sh 9.5.6)"
#
# What it builds, for the version in $1 (default 9.5.6; the floor is 8.19.x):
#   - Elasticsearch and Kibana from docker.elastic.co, pinned by the digests
#     in images.txt, on one docker network, bound to 127.0.0.1 only;
#   - security on with generated passwords, over HTTP (the Elastic connector's
#     `ssl` only matters for https), and a Basic licence. ELASTIC_TRIAL=1
#     starts a 30-day trial licence instead, for what Basic lacks: machine
#     learning rules, and the alert suppression that Kibana stores on Basic but
#     does not apply. E2E_ELASTIC_TLS=1 serves both Elasticsearch and Kibana
#     over HTTPS with a certificate of a CA made here (openssl, SANs localhost,
#     127.0.0.1, the container names and the proxy step's tenant.e2e.test),
#     kept in $TMPDIR/<prefix>-elastic-certs and removed by stop.sh; the CA is
#     exported as E2E_ELASTIC_CA;
#   - the Kibana spaces E2E_ELASTIC_SPACE (default `e2e`, the release tenant's)
#     and E2E_ELASTIC_SPACE_PREVIEW (default `<space>-preview`, a second tenant's);
#   - a role, a user and an API key for opentide: Kibana `all` in those spaces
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
#   E2E_ELASTIC_SPACE      the Kibana space of the release tenant (e2e)
#   E2E_ELASTIC_SPACE_PREVIEW  the preview tenant's space (<space>-preview)
#   ELASTIC_TRIAL=1        trial licence
#   E2E_ELASTIC_TLS=1      HTTPS everywhere, with a CA made here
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
preview_space="${E2E_ELASTIC_SPACE_PREVIEW:-$space-preview}"
net="$e2e_prefix-elastic-net"
es_name="$e2e_prefix-elastic-es"
kb_name="$e2e_prefix-elastic-kibana"
tls="${E2E_ELASTIC_TLS:-0}"
scheme=http
[ "$tls" = 1 ] && scheme=https
es_url="$scheme://127.0.0.1:$es_port"
kb_url="$scheme://127.0.0.1:$kb_port"
certs="${TMPDIR:-/tmp}/$e2e_prefix-elastic-certs"
ca_file=""
# Every curl below goes through this: the CA when there is one.
curl_tls=()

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

es_tls=(-e xpack.security.http.ssl.enabled=false)
kb_tls=()
kb_hosts="http://$es_name:9200"
if [ "$tls" = 1 ]; then
  command -v openssl >/dev/null || die "E2E_ELASTIC_TLS=1 needs openssl"
  log "making a CA and a server certificate in $certs"
  rm -rf "$certs"
  mkdir -p "$certs"
  (
    cd "$certs"
    openssl req -x509 -newkey rsa:2048 -nodes -days 3 -sha256 \
      -subj "/CN=opentide e2e CA" -keyout ca.key -out ca.crt \
      -addext "basicConstraints=critical,CA:TRUE" \
      -addext "keyUsage=critical,keyCertSign,cRLSign" 2>/dev/null
    openssl req -newkey rsa:2048 -nodes -sha256 -subj "/CN=localhost" \
      -keyout server.key -out server.csr 2>/dev/null
    printf '%s\n' \
      "basicConstraints=CA:FALSE" \
      "keyUsage=digitalSignature,keyEncipherment" \
      "extendedKeyUsage=serverAuth" \
      "subjectAltName=DNS:localhost,DNS:$es_name,DNS:$kb_name,DNS:tenant.e2e.test,IP:127.0.0.1" >server.ext
    openssl x509 -req -in server.csr -CA ca.crt -CAkey ca.key -CAcreateserial -days 3 \
      -sha256 -extfile server.ext -out server.crt 2>/dev/null
    # The containers' users read the key: this is a throwaway on loopback.
    chmod 755 .
    chmod 644 ca.crt server.crt server.key
  )
  ca_file="$certs/ca.crt"
  curl_tls=(--cacert "$ca_file")
  es_tls=(
    -v "$certs:/usr/share/elasticsearch/config/certs:ro"
    -e xpack.security.http.ssl.enabled=true
    -e xpack.security.http.ssl.key=certs/server.key
    -e xpack.security.http.ssl.certificate=certs/server.crt
    -e xpack.security.http.ssl.certificate_authorities=certs/ca.crt
  )
  kb_tls=(
    -v "$certs:/usr/share/kibana/config/certs:ro"
    -e SERVER_SSL_ENABLED=true
    -e SERVER_SSL_CERTIFICATE=/usr/share/kibana/config/certs/server.crt
    -e SERVER_SSL_KEY=/usr/share/kibana/config/certs/server.key
    -e ELASTICSEARCH_SSL_CERTIFICATEAUTHORITIES=/usr/share/kibana/config/certs/ca.crt
  )
  kb_hosts="https://$es_name:9200"
fi

log "starting $es_name from $es_image"
docker run -d --name "$es_name" --network "$net" -p "127.0.0.1:$es_port:9200" \
  -e discovery.type=single-node \
  -e xpack.security.enabled=true \
  "${es_tls[@]}" \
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
    curl -fsS ${curl_tls[@]+"${curl_tls[@]}"} -u "elastic:$elastic_password" -X "$method" "$es_url$path" \
      -H 'Content-Type: application/json' -d "$body"
  else
    curl -fsS ${curl_tls[@]+"${curl_tls[@]}"} -u "elastic:$elastic_password" -X "$method" "$es_url$path"
  fi
}
# kb <method> <path> [json body]: Kibana as the superuser. Kibana can answer 503 for a while
# after its status turns available (its plugins finish starting), so a 503 is retried.
kb() {
  local method="$1" path="$2" body="${3:-}"
  if [ -n "$body" ]; then
    curl -fsS --retry 30 --retry-delay 3 ${curl_tls[@]+"${curl_tls[@]}"} -u "elastic:$elastic_password" -X "$method" "$kb_url$path" \
      -H 'Content-Type: application/json' -H 'kbn-xsrf: true' -d "$body"
  else
    curl -fsS --retry 30 --retry-delay 3 ${curl_tls[@]+"${curl_tls[@]}"} -u "elastic:$elastic_password" -X "$method" "$kb_url$path" \
      -H 'kbn-xsrf: true'
  fi
}

es_up() { curl -fsS ${curl_tls[@]+"${curl_tls[@]}"} -u "elastic:$elastic_password" "$es_url/_cluster/health?wait_for_status=yellow&timeout=5s"; }
wait_for 240 "Elasticsearch" es_up

# Kibana signs in to Elasticsearch as kibana_system.
es POST /_security/user/kibana_system/_password \
  "{\"password\":\"$kibana_system_password\"}" >/dev/null

log "starting $kb_name from $kb_image"
docker run -d --name "$kb_name" --network "$net" -p "127.0.0.1:$kb_port:5601" \
  -e ELASTICSEARCH_HOSTS="$kb_hosts" \
  ${kb_tls[@]+"${kb_tls[@]}"} \
  -e ELASTICSEARCH_USERNAME=kibana_system \
  -e ELASTICSEARCH_PASSWORD="$kibana_system_password" \
  -e XPACK_SECURITY_ENCRYPTIONKEY="$(kb_key)" \
  -e XPACK_ENCRYPTEDSAVEDOBJECTS_ENCRYPTIONKEY="$(kb_key)" \
  -e XPACK_REPORTING_ENCRYPTIONKEY="$(kb_key)" \
  -e TELEMETRY_OPTIN=false \
  -e NODE_OPTIONS="--max-old-space-size=1536" \
  "$kb_image" >/dev/null

kb_available() {
  curl -fsS ${curl_tls[@]+"${curl_tls[@]}"} -u "elastic:$elastic_password" "$kb_url/api/status" |
    python3 -I -c 'import json,sys; sys.exit(0 if json.load(sys.stdin)["status"]["overall"]["level"]=="available" else 1)'
}
wait_for 420 "Kibana" kb_available

log "creating the spaces $space and $preview_space, the role and user for opentide"
spaces='["default"'
for each in "$space" "$preview_space"; do
  if [ "$each" != default ]; then
    kb POST /api/spaces/space "{\"id\":\"$each\",\"name\":\"opentide e2e $each\"}" >/dev/null
    spaces="$spaces,\"$each\""
  fi
done
spaces="$spaces]"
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
api_key="$(curl -fsS ${curl_tls[@]+"${curl_tls[@]}"} -u "opentide_e2e:$opentide_password" -X POST "$es_url/_security/api_key" \
  -H 'Content-Type: application/json' -d '{"name":"opentide-e2e"}' |
  python3 -I -c 'import json,sys; print(json.load(sys.stdin)["encoded"])')"
[ -n "$api_key" ] || die "no API key"

log "seeding logs-e2e-default"
E2E_ELASTIC_ES_URL="$es_url" E2E_ELASTIC_CA="$ca_file" E2E_ELASTIC_USER=elastic \
  E2E_ELASTIC_PASSWORD="$elastic_password" python3 -I "$here/seed.py" >&2

actual="$(es GET / | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["version"]["number"])')"
log "Elasticsearch $actual, Kibana $kb_url, spaces $space and $preview_space, licence $licence"

cat <<EOF
export E2E_ELASTIC_VERSION=$actual
export E2E_ELASTIC_KIBANA_URL=$kb_url
export E2E_ELASTIC_ES_URL=$es_url
export E2E_ELASTIC_SPACE=$space
export E2E_ELASTIC_SPACE_PREVIEW=$preview_space
export E2E_ELASTIC_ES_CONTAINER=$es_name
export E2E_ELASTIC_KIBANA_CONTAINER=$kb_name
export E2E_ELASTIC_TLS=$tls
export E2E_ELASTIC_INDEX=logs-*
export E2E_ELASTIC_API_KEY=$api_key
export E2E_ELASTIC_USER=elastic
export E2E_ELASTIC_PASSWORD=$elastic_password
export E2E_ELASTIC_SSL=$([ "$tls" = 1 ] && echo true || echo false)
export E2E_ELASTIC_LICENCE=$licence
export E2E_ELASTIC_CA=$ca_file
EOF
