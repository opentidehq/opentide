#!/usr/bin/env bash
# Build the verusdoc post-processor of the Verus release xtask/verus.toml pins
# into DIR (default ~/.cache/opentide-verusdoc/<commit>) and print the
# directory to put on PATH for `cargo xtask verusdoc` (#4122,
# .agents/skills/verus/SKILL.md).
#
#   scripts/verusdoc-install.sh [DIR]
#   export PATH="$(scripts/verusdoc-install.sh):$PATH"
#
# Verus's rustdoc integration has two halves: its macros write each contract
# into the item's rustdoc when VERUSDOC=1 (verus_builtin_macros, in the
# release), and `verusdoc`, a small program in Verus's own repository
# (source/verusdoc/src/main.rs), rewrites the generated HTML so that they read
# as requires / ensures. The release's zip does not ship it, so it is built
# here: its one source file is fetched at the pinned commit and checked against
# the SHA-256 xtask/verus.toml's [verusdoc] records, and built with the
# manifest and lock file of xtask/verusdoc/ (Verus's own workspace manifest does
# not build alone). A directory that already holds that build is reused (CI
# caches it). Needs curl, python3 (3.11+, for tomllib) and cargo.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
pin() {
  python3 -c 'import sys, tomllib; print(tomllib.load(open(sys.argv[1], "rb"))[sys.argv[2]][sys.argv[3]])' \
    "$root/xtask/verus.toml" "$1" "$2"
}
repository="$(pin verus repository)"
commit="$(pin verus commit)"
sha256="$(pin verusdoc sha256)"
raw="${repository/https:\/\/github.com\//https://raw.githubusercontent.com/}"

dir="${1:-${XDG_CACHE_HOME:-$HOME/.cache}/opentide-verusdoc/$commit}"
stamp="$dir/pin"
want="$commit $sha256 $(sha256sum "$root/xtask/verusdoc/Cargo.lock" | cut -d' ' -f1)"
if [[ ! -x "$dir/bin/verusdoc" ]] || [[ "$(cat "$stamp" 2>/dev/null)" != "$want" ]]; then
  echo "==> verusdoc (Verus $commit)" >&2
  # Replace only a directory this script made (it holds its stamp) or an empty
  # one: DIR may be a path the caller already uses for something else.
  if [[ -d "$dir" && -n "$(ls -A "$dir")" && ! -f "$stamp" ]]; then
    echo "scripts/verusdoc-install.sh: $dir is not empty and holds no verusdoc build; pass an empty or new directory" >&2
    exit 2
  fi
  rm -rf "$dir"
  mkdir -p "$dir/src/src" "$dir/bin"
  curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$dir/src/src/main.rs" \
    "$raw/$commit/source/verusdoc/src/main.rs"
  echo "$sha256  $dir/src/src/main.rs" | sha256sum --check --quiet
  cp "$root/xtask/verusdoc/Cargo.toml" "$root/xtask/verusdoc/Cargo.lock" "$dir/src/"
  CARGO_TARGET_DIR="$dir/target" cargo build --release --locked --quiet --manifest-path "$dir/src/Cargo.toml" >&2
  cp "$dir/target/release/verusdoc" "$dir/bin/verusdoc"
  rm -rf "$dir/target"
  echo "$want" > "$stamp"
fi
echo "$dir/bin"
