#!/usr/bin/env bash
# Shared helpers of the container start scripts. Sourced, never run.
#
# Every start script prints its `export NAME=value` lines on stdout, for
# `eval "$(bash start.sh <version>)"`, and everything else on stderr.
#
# Environment (all optional):
#   E2E_CONTAINER_PREFIX  prefix of every container and network name
#                         (default opentide-e2e); stop.sh removes by it
#   E2E_PULL_ATTEMPTS     tries per image (default 4)
#   E2E_PULL_DELAY        first wait between tries in seconds, doubled
#                         after each failure (default 15)

# shellcheck disable=SC2034 # read by the scripts that source this file
e2e_prefix="${E2E_CONTAINER_PREFIX:-opentide-e2e}"

log() { echo "[e2e] $*" >&2; }

die() {
  log "error: $*"
  exit 1
}

# rand_hex <bytes>: that many random bytes as hex.
rand_hex() { od -An -N"$1" -tx1 /dev/urandom | tr -d ' \n'; }

# image_pin <images.txt> <ref>: the digest recorded for <ref> (repository:tag),
# or nothing.
image_pin() { awk -v ref="$2" '$1 == ref { print $2 }' "$1"; }

# pull_image <digest-or-empty> <ref>...: pull the image, trying each reference
# in turn (a registry answers a burst of pulls with 429, so the next one is a
# detour rather than a failed job), each with backoff. With a digest the image
# pulled is <ref>@<digest>, so every reference must serve that very manifest.
# Prints the reference docker runs.
pull_image() {
  local digest="$1" ref target attempts delay attempt
  shift
  attempts="${E2E_PULL_ATTEMPTS:-4}"
  # Already here (the digest names the content, whichever registry it came
  # from): no pull, no rate limit.
  if [ -n "$digest" ]; then
    for ref in "$@"; do
      if docker image inspect "$ref@$digest" >/dev/null 2>&1; then
        echo "$ref@$digest"
        return 0
      fi
    done
  fi
  for ref in "$@"; do
    target="$ref"
    [ -n "$digest" ] && target="$ref@$digest"
    delay="${E2E_PULL_DELAY:-15}"
    for attempt in $(seq 1 "$attempts"); do
      if docker pull --quiet "$target" >&2; then
        echo "$target"
        return 0
      fi
      if [ "$attempt" -lt "$attempts" ]; then
        log "pull $attempt of $target failed; retrying in ${delay}s"
        sleep "$delay"
        delay=$((delay * 2))
      fi
    done
    log "giving up on $target"
  done
  die "could not pull $*"
}

# wait_for <seconds> <description> <command...>: run the command every two
# seconds until it succeeds or the time is spent.
wait_for() {
  local limit="$1" what="$2" waited=0
  shift 2
  until "$@" >/dev/null 2>&1; do
    if [ "$waited" -ge "$limit" ]; then
      die "$what did not come up within ${limit}s"
    fi
    sleep 2
    waited=$((waited + 2))
  done
  log "$what is up (${waited}s)"
}
