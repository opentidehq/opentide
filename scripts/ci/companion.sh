#!/usr/bin/env bash
# One repository that depends on opentide, checked against a build of this one before it is
# released (nightly.yml's `companions`):
#
#   scripts/ci/companion.sh skills   <checkout>                 its coverage check
#   scripts/ci/companion.sh library  <checkout>                 `opentide validate`, as its CI runs it
#   scripts/ci/companion.sh explorer <checkout> <opentide-wasm-web-v*.zip>
#                                                               its tests, on that language server
#
# skills and library take the `opentide` on PATH. Nothing is written but in the checkout.
set -euo pipefail

name="${1:?skills, library or explorer}"
checkout="$(cd "${2:?its checkout}" && pwd)"

case "${name}" in
  skills)
    opentide --version
    "${checkout}/scripts/check-opentide-coverage.sh" --engine --next
    ;;
  library)
    opentide --version
    cd "${checkout}"
    export OPENTIDE_REPO_ROOT="${checkout}"
    opentide generate schemas
    opentide generate templates
    opentide validate --strict --queries off
    scripts/validate_queries.sh
    ;;
  explorer)
    zip="$(realpath "${3:?the opentide-wasm-web zip}")"
    # Its scripts/fetch-lsp.mjs copies the language server from this folder instead of
    # downloading the pinned release, and fails without one.
    OPENTIDE_LSP_WASM_DIR="$(mktemp -d)"
    export OPENTIDE_LSP_WASM_DIR OPENTIDE_LSP_REQUIRED=1
    unzip -q "${zip}" -d "${OPENTIDE_LSP_WASM_DIR}"
    cd "${checkout}"
    pnpm install --frozen-lockfile
    # Its fixture corpus: the library and the specifications change on days of their own.
    OPENTIDE_USE_FIXTURE=1 OPENTIDE_SKIP_CODEGEN=1 pnpm test
    ;;
  *)
    echo "::error::no companion named ${name}" >&2
    exit 2
    ;;
esac
