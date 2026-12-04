#!/usr/bin/env bash
# Install the Verus release xtask/verus.toml pins into DIR (default
# ~/.cache/opentide-verus/<release>) and print the directory to put on PATH
# for `cargo xtask verify` (#2588, .agents/skills/verus/SKILL.md).
#
#   scripts/verus-install.sh [DIR]
#   export PATH="$(scripts/verus-install.sh):$PATH"
#
# Verus's documented install (its INSTALL.md): the release's prebuilt zip from
# GitHub Releases, which holds `verus`, `cargo-verus`, the verified vstd and
# Z3. The zip is checked against the SHA-256 the pin records, and its
# version.json against the pinned release and commit. Then the Rust release
# Verus runs on is installed with rustup. A directory that already holds the
# release is reused (CI caches it). Linux x86_64 only, the platform CI runs
# on; elsewhere, take the zip for your platform from the same release page.
# Needs curl, python3 (3.11+, for tomllib) and rustup.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
pin() {
  python3 -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))["verus"][sys.argv[2]])' \
    "$root/xtask/verus.toml" "$1"
}
repository="$(pin repository)"
release="$(pin release)"
commit="$(pin commit)"
rust="$(pin rust)"
sha256="$(pin sha256)"

if [[ "$(uname -s)-$(uname -m)" != "Linux-x86_64" ]]; then
  echo "scripts/verus-install.sh installs the x86-linux release; on $(uname -s)-$(uname -m), take the zip for your platform from $repository/releases/tag/release/$release" >&2
  exit 2
fi

dir="${1:-${XDG_CACHE_HOME:-$HOME/.cache}/opentide-verus/$release}"
bin="$dir/verus-x86-linux"
if [[ ! -x "$bin/cargo-verus" ]] || ! grep -q "\"$commit\"" "$bin/version.json" 2>/dev/null; then
  echo "==> Verus $release" >&2
  # Replace only a directory this script made (it holds version.json) or an
  # empty one: DIR may be a path the caller already uses for something else.
  if [[ -d "$dir" && -n "$(ls -A "$dir")" && ! -f "$bin/version.json" ]]; then
    echo "scripts/verus-install.sh: $dir is not empty and holds no Verus release; pass an empty or new directory" >&2
    exit 2
  fi
  rm -rf "$dir"
  mkdir -p "$dir"
  zip="$dir/verus-$release-x86-linux.zip"
  curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$zip" \
    "$repository/releases/download/release/$release/verus-$release-x86-linux.zip"
  echo "$sha256  $zip" | sha256sum --check --quiet
  # python3's zipfile, not unzip (not on every image); it drops the mode bits.
  python3 -m zipfile -e "$zip" "$dir"
  chmod 0755 "$bin/verus" "$bin/cargo-verus" "$bin/rust_verify" "$bin/z3"
  rm "$zip"
fi
python3 - "$bin/version.json" "$release" "$commit" <<'PY'
import json, sys
verus = json.load(open(sys.argv[1]))["verus"]
if (verus["version"], verus["commit"]) != (sys.argv[2], sys.argv[3]):
    sys.exit(f"{sys.argv[1]}: Verus {verus['version']} ({verus['commit']}), xtask/verus.toml pins {sys.argv[2]} ({sys.argv[3]})")
PY

echo "==> Rust $rust (Verus runs on it)" >&2
rustup toolchain install "$rust" --profile minimal --no-self-update >&2
echo "$bin"
