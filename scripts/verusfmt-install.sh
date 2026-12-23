#!/usr/bin/env bash
# Install the verusfmt release xtask/verus.toml's [verusfmt] pins into DIR
# (default ~/.cache/opentide-verusfmt/<version>) and print the directory to put
# on PATH for `cargo xtask verusfmt` (#4122, .agents/skills/verus/SKILL.md).
#
#   scripts/verusfmt-install.sh [DIR]
#   export PATH="$(scripts/verusfmt-install.sh):$PATH"
#
# The release's prebuilt tarball from github.com/verus-lang/verusfmt, checked
# against the SHA-256 the pin records, then run once for its version. A
# directory that already holds the release is reused (CI caches it). Linux
# x86_64 only, the platform CI runs on; elsewhere `cargo install verusfmt
# --version <version> --locked` gives the same release. Needs curl, tar with
# xz, and python3 (3.11+, for tomllib).
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
pin() {
  python3 -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["verusfmt"][sys.argv[2]])' \
    "$root/xtask/verus.toml" "$1"
}
repository="$(pin repository)"
version="$(pin version)"
sha256="$(pin sha256)"

if [[ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]]; then
  echo "scripts/verusfmt-install.sh installs the x86_64-unknown-linux-gnu release; on $(uname -s)-$(uname -m), run: cargo install verusfmt --version $version --locked" >&2
  exit 2
fi

dir="${1:-${XDG_CACHE_HOME:-$HOME/.cache}/opentide-verusfmt/$version}"
bin="$dir/verusfmt-x86_64-unknown-linux-gnu"
if [[ ! -x "$bin/verusfmt" ]] || [[ "$("$bin/verusfmt" --version 2>/dev/null)" != "verusfmt $version" ]]; then
  echo "==> verusfmt $version" >&2
  # Replace only a directory this script made (it holds the tarball's folder)
  # or an empty one: DIR may be a path the caller already uses.
  if [[ -d "$dir" && -n "$(ls -A "$dir")" && ! -d "$bin" ]]; then
    echo "scripts/verusfmt-install.sh: $dir is not empty and holds no verusfmt release; pass an empty or new directory" >&2
    exit 2
  fi
  # Unpacked beside DIR and renamed into place, so that an interrupted
  # download leaves no half-filled DIR and two first runs at once both end well.
  mkdir -p "$(dirname "$dir")"
  staging="$(mktemp -d "$dir.XXXXXX")"
  trap 'rm -rf "$staging"' EXIT
  tarball="$staging/verusfmt.tar.xz"
  curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$tarball" \
    "$repository/releases/download/v$version/verusfmt-x86_64-unknown-linux-gnu.tar.xz"
  echo "$sha256  $tarball" | sha256sum --check --quiet
  tar -xJf "$tarball" -C "$staging"
  rm "$tarball"
  rm -rf "$dir"
  # -T: never into a DIR another run has just put there; its copy is then used.
  mv -T "$staging" "$dir" 2>/dev/null || [[ -x "$bin/verusfmt" ]]
fi
found="$("$bin/verusfmt" --version)"
if [[ "$found" != "verusfmt $version" ]]; then
  echo "scripts/verusfmt-install.sh: $bin/verusfmt prints '$found', xtask/verus.toml pins $version" >&2
  exit 1
fi
echo "$bin"
