#!/usr/bin/env bash
# The compiler and rustdoc `cargo xtask verusdoc` runs the workspace's verified crates through
# (#4122, .agents/skills/verus/SKILL.md): `RUSTC_WORKSPACE_WRAPPER` and `RUSTDOC` of one `cargo
# doc`. Verus's macros write a function's `requires` and `ensures` into its rustdoc only when
# they run in ghost mode (`--cfg verus_keep_ghost`, VERUSDOC=1), which needs the `vstd` and
# `verus_builtin` of Verus's own build: the release's `libvstd.rlib`, whose specifications
# the crates' contracts are written in (a `vstd` cargo builds for a normal build has erased them).
# So every workspace crate is built against those four libraries in place of the ones cargo
# built. The documented crate's rustdoc runs in ghost mode with the crate attributes Verus's
# driver adds; the workspace crates it depends on are compiled by Verus's own driver
# (`rust_verify`, as `cargo verus` does for a dependency: no proof, ghost items kept, the `.vir`
# of each verified crate exported beside its rlib), because plain rustc borrow-checks ghost code
# (a spec function may use its argument twice) and refuses it, and because a crate plain rustc
# compiles has none of its spec functions: the documented crate's `#[cfg(verus_keep_ghost)] use`
# of them would not resolve (E0432). The driver treats a crate as Verus's only when the
# environment `cargo xtask verusdoc` sets marks it (`__VERUS_DRIVER_VERIFY_<package id>`, the
# names `cargo verus` sets; xtask/verus/src/doc.rs); any other it hands to rustc as it is.
# Third-party crates compile as ever.
#
# Environment: VERUS_DIR, the release's directory (the one with `libvstd.rlib`), and
# VERUSDOC_SOURCES, the workspace rustdoc reads when it is not the one cargo runs in (below).
#   cargo calls   <this> <rustc> <rustc's arguments>     (RUSTC_WORKSPACE_WRAPPER)
#   and           <this> <rustdoc's arguments>           (RUSTDOC)
set -euo pipefail
: "${VERUS_DIR:?the directory of the Verus release (libvstd.rlib)}"

# The arguments, with cargo's `--extern` of Verus's libraries replaced by the release's.
verus_externs() {
  args=()
  while [[ $# -gt 0 ]]; do
    if [[ "$1" == --extern ]]; then
      case "${2%%=*}" in
        vstd | verus_builtin | verus_builtin_macros | verus_state_machines_macros)
          shift 2
          continue
          ;;
      esac
    fi
    args+=("$1")
    shift
  done
  args+=(-L "dependency=${VERUS_DIR}"
    --extern "vstd=${VERUS_DIR}/libvstd.rlib"
    --extern "verus_builtin=${VERUS_DIR}/libverus_builtin.rlib"
    --extern "verus_builtin_macros=${VERUS_DIR}/libverus_builtin_macros.so"
    --extern "verus_state_machines_macros=${VERUS_DIR}/libverus_state_machines_macros.so")
}

# `--`: rustdoc's first argument is an option (`--edition`), which basename would read as its own.
if [[ "$(basename -- "$1")" == rustc* ]]; then
  # Cargo's probes (`rustc -vV`, `--print`) are not compiles.
  for arg in "$@"; do
    case "${arg}" in -vV | --print*) exec "$@" ;; esac
  done
  rustc="$1"
  shift
  verus_externs "$@"
  # VERUSDOC is rustdoc's alone: Verus's macros panic on the docs it has them write in a compile.
  unset VERUSDOC
  export VERUS_Z3_PATH="${VERUS_DIR}/z3"
  exec "${VERUS_DIR}/rust_verify" "${rustc}" "${args[@]}"
fi

verus_externs "$@"

# The attributes `cargo verus` has its driver put on each crate: tools Verus registers, and the
# features its expansions use.
attrs=()
for attr in 'feature(stmt_expr_attributes)' 'feature(negative_impls)' 'feature(register_tool)' \
  'feature(rustc_attrs)' 'feature(unboxed_closures)' 'feature(custom_inner_attributes)' \
  'register_tool(verus)' 'register_tool(verifier)' \
  'register_tool(verusfmt)' 'allow(internal_features)' 'allow(unused_braces)'; do
  attrs+=("-Zcrate-attr=${attr}")
done

# rustdoc evaluates every const it documents, and the ghost-mode body of a const with a contract,
# or of a `const fn` it calls, calls proof code (E0015): rustdoc alone reads those files from the copy of the workspace that
# `cargo xtask verusdoc` rewrote them in (xtask/verus/src/doc/consts.rs). Cargo names a crate's
# root from the workspace's root, where it runs rustdoc, so the copy's root is where to run it.
if [[ -n "${VERUSDOC_SOURCES:-}" ]]; then
  cd "${VERUSDOC_SOURCES}"
fi

# `--document-hidden-items`: a crate hides what is no API of it, its parser and grammar among it,
# and those are proved too.
VERUSDOC=1 RUSTC_BOOTSTRAP=1 exec rustdoc "${args[@]}" \
  --cfg verus_keep_ghost --cfg verus_keep_ghost_body "${attrs[@]}" \
  -Zunstable-options --document-hidden-items
