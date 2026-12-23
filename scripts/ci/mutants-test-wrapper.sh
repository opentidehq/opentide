#!/usr/bin/env bash
# nextest's wrapper for the nightly's mutation testing (the `mutants` profile of
# .config/nextest.toml; docs/internal/test-strength.md, "Every night"): runs one
# test process with a cap on its address space, so a mutant that loops while
# allocating makes that test fail (an allocation error aborts it, a test
# failure that catches the mutant) instead of growing until the runner is
# killed. It wraps the tests only; rustc has its own (mutants-rustc-wrapper.sh).
# MUTANTS_TEST_AS_MB is the cap in MiB; unset, the tests run uncapped. A first
# argument `--as-mb=N` sets this wrapper's own cap (a test that needs more).
# bash, not sh: dash, Ubuntu's sh, drops every variable whose name is not a shell name, so cargo's
# CARGO_BIN_EXE_<name> of a binary with a hyphen never reached the test (#4123).
mb="${MUTANTS_TEST_AS_MB:-}"
case "${1:-}" in
  --as-mb=*) mb="${1#--as-mb=}"; shift ;;
esac
if [ -n "${mb}" ]; then
  exec prlimit --as="$((mb * 1024 * 1024))" -- "$@"
fi
exec "$@"
