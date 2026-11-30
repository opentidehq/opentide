#!/usr/bin/env bash
# Install pinned glint and gitlab-ci-verify binaries.
#
# glint lints pipeline structure offline (stages, needs, rules, required script).
# gitlab-ci-verify's Pipeline Lint API needs a GitLab project token, so CI runs
# it with --no-lint-api and uses the bundled ShellCheck on job scripts.
#
# Offline: a binary already in DEST_DIR whose SHA-256 matches is used as is, so
# a populated cache needs no network. To fill one without the release hosts,
# set OPENTIDE_GITLAB_CI_LINTERS_MIRROR to a base URL (https://..., or
# file:///some/folder for a folder on disk) that holds the two release assets
# under their release file names; each is checked against the same SHA-256 as
# a download from the release hosts. The binaries are not vendored: gitlab-ci-verify
# is GPL-3.0 and each is tens of MB.
#
# Exit codes: 0 installed, 1 a checksum or platform problem (never skipped),
# 2 usage, 3 the binaries could not be fetched (the caller may skip the lint).
set -euo pipefail

if [[ $# -ne 1 || -z "$1" ]]; then
  echo "usage: $0 DEST_DIR" >&2
  exit 2
fi

dest="$1"
mkdir -p "$dest"

case "$(uname -s)" in
  Linux) os="linux" ;;
  Darwin) os="darwin" ;;
  *)
    echo "unsupported operating system: $(uname -s)" >&2
    exit 1
    ;;
esac

case "$(uname -m)" in
  x86_64) arch="amd64" ;;
  aarch64 | arm64) arch="arm64" ;;
  *)
    echo "unsupported architecture: $(uname -m)" >&2
    exit 1
    ;;
esac

glint_version="v0.5.1"
verify_version="v2.11.8"

case "${os}-${arch}" in
  linux-amd64)
    glint_sha="66a64ff6b0bc2cdfe86ba446ef2a20e5a551fd084df1185cba6bf07fdcda4e43"
    verify_sha="7a681c7388d319f9dde6aa74bbec0a22116f850ce88a0cca35d15bf2e7c5ad9f"
    ;;
  linux-arm64)
    glint_sha="e08415b5533643f8230757450eca399ffb59f2b33d7bb1c16afa4981c397f6de"
    verify_sha="b08951da000c4786976c91dd4685f9b47850530e7a09d3d90d45f29ebdc558fb"
    ;;
  darwin-amd64)
    glint_sha="bff20ffeba2f0887abfe51c87a5d2b0a4cdad25b320e5abdb7bacff0963f07fb"
    verify_sha="d98789d2a91c2bf1ba215a79844ae5746fb6959c82d71440478035a74b1c5c58"
    ;;
  darwin-arm64)
    glint_sha="858554c540a14dc5ae6ceaf4445f52bc34f11b3835f92d119e575d39747f7839"
    verify_sha="e1e9228e6e0be6f22a468bf3af692cacf2c9ca757e98bc589bae68ae238f0e29"
    ;;
esac

# shasum first: macOS's own sha256sum (Darwin 1.0) has no -c --status, so a
# checked copy never verified there. Both print "HASH  FILE".
sha256_check() {
  local file="$1" expected="$2" actual
  if command -v shasum >/dev/null 2>&1; then
    actual="$(shasum -a 256 "$file")"
  elif command -v sha256sum >/dev/null 2>&1; then
    actual="$(sha256sum "$file")"
  else
    echo "sha256sum or shasum is required to verify downloads" >&2
    exit 1
  fi
  [[ "${actual%% *}" == "$expected" ]]
}

# A URL as a message may show it: a mirror can carry a token in its userinfo
# (`https://user:token@host/...`) or its query, and the log is read by others.
# The userinfo ends at the last `@` before the first `/`, so a password with an
# unencoded `@` (`p@ss`) is dropped whole, not cut at its first one.
redact_url() {
  local url="${1%%[?#]*}"
  printf '%s\n' "$url" | sed -E 's#^([A-Za-z][A-Za-z0-9+.-]*://)[^/]*@#\1#'
}

install_one() {
  local name="$1" url="$2" hash="$3" asset="$4"
  local path="$dest/$name"
  if [[ -x "$path" ]] && sha256_check "$path" "$hash"; then
    return 0
  fi
  if [[ -n "${OPENTIDE_GITLAB_CI_LINTERS_MIRROR:-}" ]]; then
    url="${OPENTIDE_GITLAB_CI_LINTERS_MIRROR%/}/${asset}"
  fi
  if ! curl -fsSL -o "${path}.partial" "$url"; then
    rm -f "${path}.partial"
    {
      echo "could not fetch ${name} from $(redact_url "$url")"
      echo "offline: copy a checked ${name} into ${dest}, or set"
      echo "OPENTIDE_GITLAB_CI_LINTERS_MIRROR to a URL (or file:///folder) holding ${asset}"
    } >&2
    exit 3
  fi
  if ! sha256_check "${path}.partial" "$hash"; then
    rm -f "${path}.partial"
    echo "${name}: SHA-256 of $(redact_url "$url") is not the pinned ${hash}" >&2
    exit 1
  fi
  chmod +x "${path}.partial"
  mv "${path}.partial" "$path"
}

glint_asset="glint-${glint_version}-${os}-${arch}"
verify_asset="gitlab-ci-verify_${os}-${arch}"

install_one glint \
  "https://git.k3nny.fr/k3nny/glint/releases/download/${glint_version}/${glint_asset}" \
  "$glint_sha" "$glint_asset"

install_one gitlab-ci-verify \
  "https://github.com/timo-reymann/gitlab-ci-verify/releases/download/${verify_version}/${verify_asset}" \
  "$verify_sha" "$verify_asset"
