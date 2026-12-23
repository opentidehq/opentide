#!/usr/bin/env bash
# RUSTC_WRAPPER of the nightly's mutation testing (scripts/ci/mutants-shard.sh sets it;
# docs/internal/test-strength.md, "Every night"): runs one rustc, and the linker it starts, with
# a cap on its address space. A mutant of a `const fn` can loop while rustc evaluates it
# (`replace += with *= in SyntaxKind::set`), and the lint that stops that,
# `long_running_const_eval`, is only a warning under `cap_lints` (.cargo/mutants.toml): rustc
# then grows until the runner is killed and the shard's outcomes are lost (run 50943077015,
# shard 7, twice). Under the cap its allocation fails, the build fails, and the mutant is
# unviable. MUTANTS_RUSTC_AS_MB is the cap in MiB; unset, rustc runs uncapped.
# bash, not sh: dash, Ubuntu's sh, drops every variable whose name is not a shell name, so cargo's
# CARGO_BIN_EXE_<name> of a binary with a hyphen never reached rustc (#4123).
# A test that compiles has the tests' cap already (mutants-test-wrapper.sh), a hard limit that no
# process may raise: a lower one stays.
if [ -n "${MUTANTS_RUSTC_AS_MB:-}" ]; then
  hard="$(ulimit -H -v)"
  if [ "${hard}" = unlimited ] || [ "${hard}" -gt "$((MUTANTS_RUSTC_AS_MB * 1024))" ]; then
    exec prlimit --as="$((MUTANTS_RUSTC_AS_MB * 1024 * 1024))" -- "$@"
  fi
fi
exec "$@"
