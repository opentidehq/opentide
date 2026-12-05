#!/bin/sh
# nextest's wrapper for the nightly's mutation testing (the `mutants` profile of
# .config/nextest.toml; docs/internal/test-strength.md, "Every night"): runs one
# test process with a cap on its address space, so a mutant that loops while
# allocating makes that test fail (an allocation error aborts it, a test
# failure that catches the mutant) instead of growing until the runner is
# killed. It wraps the tests only, not cargo-mutants, cargo, rustc or the linker.
# MUTANTS_TEST_AS_MB is the cap in MiB; unset, the tests run uncapped.
if [ -n "${MUTANTS_TEST_AS_MB:-}" ]; then
  exec prlimit --as="$((MUTANTS_TEST_AS_MB * 1024 * 1024))" -- "$@"
fi
exec "$@"
