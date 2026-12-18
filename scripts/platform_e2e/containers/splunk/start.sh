#!/usr/bin/env bash
# Start Splunk Enterprise for the platform end-to-end tier, ready for opentide,
# and print the environment the harness needs:
#
#   eval "$(bash scripts/platform_e2e/containers/splunk/start.sh 10.6.1)"
#
# Versions: 10.6.1 (what scripts/engine/oracles/splunk pins) and 9.4.18 (the
# oldest supported line); the digests are in images.txt. The image is pulled
# from Docker Hub, then from mirror.gcr.io (Docker Hub answers a burst of
# pulls with 429); both serve the same manifest, so the digest holds.
#
# Starting it accepts the Splunk General Terms for this throwaway container,
# exactly as scripts/engine/oracles/splunk/start.sh and oracle.yml do. The
# port is bound to 127.0.0.1 only; the licence is the Enterprise trial.
#
# What it builds: the admin password (generated); token authentication on; a
# user `opentide` with the `admin` role and a JWT token for it (what opentide's
# `token` setup key takes); the index `e2e`, seeded with Windows-style process
# events (EventCode=4688, sourcetype e2e:process) by seed.py; the stock `search`
# app is the app opentide deploys into; a second app, `e2e_b`, is a second tenant's
# (the two-tenant steps); a role `e2e_searcher` that may search the index and write
# nothing, with a user and a token (the least-privilege steps); an analyst user
# `e2e_analyst` (a third owner of a saved search). No Enterprise Security.
#
# Environment (all optional):
#   E2E_CONTAINER_PREFIX  container name prefix (opentide-e2e)
#   E2E_SPLUNK_PORT       management port on 127.0.0.1 (18089)
#   E2E_SPLUNK_CERT=v3    replace the default server certificate (see below)
#   SPLUNK_IMAGE          use this image reference instead (no digest pin)
#   E2E_PULL_ATTEMPTS, E2E_PULL_DELAY   see common.sh
#
# Everything but the `export` lines goes to stderr. Stop with stop.sh.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../common.sh
. "$here/../common.sh"

version="${1:-10.6.1}"
port="${E2E_SPLUNK_PORT:-18089}"
name="$e2e_prefix-splunk"
base="https://127.0.0.1:$port"
app=search
app_b=e2e_b
index=e2e

if [ -n "${SPLUNK_IMAGE:-}" ]; then
  image="$(pull_image "" "$SPLUNK_IMAGE")"
else
  ref="splunk/splunk:$version"
  image="$(pull_image "$(image_pin "$here/images.txt" "$ref")" "docker.io/$ref" "mirror.gcr.io/$ref")"
fi

password="e2e-$(rand_hex 12)"
docker rm -f -v "$name" >/dev/null 2>&1 || true
log "starting $name from $image"
docker run -d --name "$name" -p "127.0.0.1:$port:8089" \
  -e SPLUNK_START_ARGS=--accept-license \
  -e SPLUNK_GENERAL_TERMS=--accept-sgt-current-at-splunk-com \
  -e SPLUNK_PASSWORD="$password" \
  "$image" >/dev/null

# sp <method> <path> [curl args...]: the REST API as admin, JSON out; fails on
# an HTTP error. The certificate is the container's own, self-signed.
sp() {
  local method="$1" path="$2"
  shift 2
  curl -fsSk -u "admin:$password" -X "$method" "$base$path" -d output_mode=json "$@"
}

# splunkd answers server/info while the image's provisioning (ansible) still
# runs and refuses writes; the container's own health check says it is done.
up() {
  sp GET /services/server/info -G &&
    [ "$(docker inspect --format '{{.State.Health.Status}}' "$name")" = healthy ]
}
wait_for 900 "splunkd" up

# Splunk 9.4's default certificate is X.509 version 1, which opentide's TLS
# stack (rustls, webpki) refuses even with `ssl = false`: "invalid peer
# certificate: UnsupportedCertVersion". E2E_SPLUNK_CERT=v3 puts a version 3
# certificate, signed by the container's own CA, in its place, so the rest of the lifecycle can run
# while that is open; the default leaves the product as shipped.
if [ "${E2E_SPLUNK_CERT:-default}" = v3 ]; then
  log "replacing the default server certificate with a version 3 one"
  certdir="$(mktemp -d)"
  # Signed by the container's own SplunkCommonCA (its key's password is
  # Splunk's documented default, `password`): the KV store, which Splunk's
  # tokens need, refuses a certificate from any other CA.
  docker cp "$name:/opt/splunk/etc/auth/ca.pem" "$certdir/ca.pem"
  docker cp "$name:/opt/splunk/etc/auth/cacert.pem" "$certdir/cacert.pem"
  openssl pkey -in "$certdir/ca.pem" -passin pass:password -out "$certdir/cakey.pem"
  openssl req -newkey rsa:2048 -nodes -keyout "$certdir/key.pem" -subj '/CN=localhost/O=e2e' \
    -out "$certdir/req.csr" 2>/dev/null
  printf 'subjectAltName=DNS:localhost,IP:127.0.0.1\nbasicConstraints=CA:FALSE\nkeyUsage=digitalSignature,keyEncipherment\nextendedKeyUsage=serverAuth,clientAuth\n' \
    >"$certdir/ext.cnf"
  openssl x509 -req -in "$certdir/req.csr" -CA "$certdir/cacert.pem" -CAkey "$certdir/cakey.pem" \
    -CAcreateserial -days 30 -sha256 -extfile "$certdir/ext.cnf" -out "$certdir/cert.pem" 2>/dev/null
  cat "$certdir/cert.pem" "$certdir/key.pem" "$certdir/cacert.pem" >"$certdir/e2e-server.pem"
  docker cp "$certdir/e2e-server.pem" "$name:/opt/splunk/etc/auth/e2e-server.pem"
  rm -rf "$certdir"
  docker exec -u root "$name" chown splunk:splunk /opt/splunk/etc/auth/e2e-server.pem
  docker exec -u root "$name" chmod 600 /opt/splunk/etc/auth/e2e-server.pem
  docker exec -u splunk "$name" bash -c "sed -i 's|^\[sslConfig\]\$|[sslConfig]\nserverCert = /opt/splunk/etc/auth/e2e-server.pem|' /opt/splunk/etc/system/local/server.conf && grep -q e2e-server.pem /opt/splunk/etc/system/local/server.conf" ||
    die "could not set the server certificate"
  docker exec -u splunk "$name" /opt/splunk/bin/splunk restart >&2
  sleep 5
  wait_for 600 "splunkd (restarted)" up
fi

# splunkd answers before it takes writes: the first one is retried.
create_index() { sp POST /services/data/indexes --data-urlencode "name=$index"; }
wait_for 120 "index $index" create_index

# Splunk refuses searches (HTTP 503) and stops indexing below 5000 MB of free
# disk. A throwaway instance on a small runner needs less.
# (The properties endpoint writes server.conf's [diskUsage] itself; the settings
# endpoint read back 1000 while the search dispatcher still held 5000.)
sp POST /services/properties/server/diskUsage -d minFreeSpace=1000 >/dev/null
# splunkd reads the setting at start: a machine with 5000 MB or more free needs
# nothing more, a smaller one (a developer's laptop) restarts splunkd so that
# searches are not refused (HTTP 503, "minimum free disk space (5000MB)").
free_mb="$(docker exec "$name" df -m --output=avail /opt/splunk/var | tail -1 | tr -d ' ')"
if [ "${free_mb:-0}" -lt 5000 ]; then
  log "only ${free_mb} MB free: restarting splunkd to apply minFreeSpace"
  docker exec -u splunk "$name" /opt/splunk/bin/splunk restart >&2
  sleep 5
  wait_for 600 "splunkd (restarted)" up
fi

sp POST /services/admin/token-auth/tokens_auth -d disabled=false >/dev/null
opentide_password="e2e-$(rand_hex 12)"
sp POST /services/authentication/users --data-urlencode "name=opentide" \
  --data-urlencode "password=$opentide_password" -d roles=admin >/dev/null
# Tokens live in the KV store, which starts after splunkd ("KVStore is not
# ready", HTTP 503): the call is retried until it takes.
token_file="$(mktemp)"
trap 'rm -f "$token_file"' EXIT
make_token() {
  sp POST /services/authorization/tokens --data-urlencode "name=opentide" \
    -d audience=opentide-e2e --data-urlencode "expires_on=+30d" |
    python3 -I -c 'import json,sys; print(json.load(sys.stdin)["entry"][0]["content"]["token"])' \
      >"$token_file"
}
wait_for 300 "the KV store (tokens)" make_token
token="$(cat "$token_file")"
[ -n "$token" ] || die "no token"
# The token must work as opentide sends it.
curl -fsSk -H "Authorization: Splunk $token" "$base/services/server/info?output_mode=json" >/dev/null ||
  die "the token is refused"

# A second app (a second tenant's), and a role that may only search: it can read
# saved searches and run one-shot searches, but not write to the app's namespace.
sp POST /services/apps/local -d name="$app_b" -d label="opentide e2e second tenant" \
  -d visible=0 -d version=1.0.0 >/dev/null
sp POST /services/authorization/roles -d name=e2e_searcher -d capabilities=search \
  -d srchIndexesAllowed="$index" -d srchIndexesDefault="$index" >/dev/null
sp POST /services/authentication/users --data-urlencode "name=e2e_searcher" \
  --data-urlencode "password=e2e-$(rand_hex 12)" -d roles=e2e_searcher >/dev/null
sp POST /services/authentication/users --data-urlencode "name=e2e_analyst" \
  --data-urlencode "password=e2e-$(rand_hex 12)" -d roles=power >/dev/null
ro_file="$(mktemp)"
make_ro_token() {
  sp POST /services/authorization/tokens --data-urlencode "name=e2e_searcher" \
    -d audience=opentide-e2e-ro --data-urlencode "expires_on=+30d" |
    python3 -I -c 'import json,sys; print(json.load(sys.stdin)["entry"][0]["content"]["token"])' \
      >"$ro_file"
}
wait_for 120 "the searcher's token" make_ro_token
token_ro="$(cat "$ro_file")"
rm -f "$ro_file"
[ -n "$token_ro" ] || die "no searcher token"

log "seeding index $index"
E2E_SPLUNK_BASE="$base" E2E_SPLUNK_PASSWORD="$password" E2E_SPLUNK_INDEX="$index" \
  python3 -I "$here/seed.py" >&2

actual="$(sp GET /services/server/info -G |
  python3 -I -c 'import json,sys; print(json.load(sys.stdin)["entry"][0]["content"]["version"])')"
log "Splunk Enterprise $actual on $base, app $app, index $index"

cat <<EOT
export E2E_SPLUNK_VERSION=$actual
export E2E_SPLUNK_URL=127.0.0.1
export E2E_SPLUNK_PORT=$port
export E2E_SPLUNK_BASE=$base
export E2E_SPLUNK_APP=$app
export E2E_SPLUNK_APP_B=$app_b
export E2E_SPLUNK_CONTAINER=$name
export E2E_SPLUNK_TOKEN_RO=$token_ro
export E2E_SPLUNK_INDEX=$index
export E2E_SPLUNK_TOKEN=$token
export E2E_SPLUNK_USER=admin
export E2E_SPLUNK_PASSWORD=$password
export E2E_SPLUNK_SSL=false
EOT
