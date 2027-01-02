#!/usr/bin/env bash
# One shard of the night's mutants, time-boxed (mutants.yml's `shards` job; the
# skill's section on the nightly, `.agents/skills/mutants/SKILL.md`). A step of its own so
# that every exit is tested (tests/test_ci/test_mutants_shard.py) with a stand-in for
# cargo-mutants: the shard's outcome is the files it leaves, never a malformed
# line in the step's outputs.
#
# Reads MUTANTS_MINUTES, SHARD and RUNNER_TEMP, and the plan in `mutants-plan/`; and
# MUTANTS_KIND: `tests` (the default) or `spec`, the spec-gap night (#4122), which mutates
# the proved functions only and runs the proof ahead of the tests (mutants-spec-cargo.sh).
# Writes `mutants-shard/status` (cargo-mutants' exit status, always) and exits 0
# for the statuses that reported (0 all caught, 2 missed, 3 timeouts, 124 and 137
# the time box); a build or baseline failure (1, 4, any other) fails the shard
# with the failing tests named in the log. A survivor is never a red job. A shard of the
# spec-gap night whose proof could not run (mutants-spec-cargo.sh) fails with status 70,
# whatever cargo-mutants says: it counted those mutants as caught.
set -u
: "${MUTANTS_MINUTES:?}" "${SHARD:?}" "${RUNNER_TEMP:?}"
mkdir -p mutants-shard
status=0
export MUTANTS_PROOF_ERRORS="${RUNNER_TEMP}/mutants-proof-errors.txt"
: > "${MUTANTS_PROOF_ERRORS}"

# Memory and disk in the log every five minutes (a plain line: a step shows ten
# annotations at most): a runner that dies takes the upload with it, the log is
# what is left. It stops its own `sleep` with it.
(
  trap 'kill "${sleeper}" 2>/dev/null; exit 0' TERM
  while :; do
    sleep 300 &
    sleeper=$!
    wait "${sleeper}"
    echo "shard ${SHARD}: $(free -m | awk '/Mem:/{m = $3 " MB of " $2} /Swap:/{print "memory used " m ", swap " $3}'), $(df -h / | awk 'NR==2{print "disk free " $4}')"
  done
) &
sampler=$!

# An error before the box: stop the sampler too, or its `sleep` holds the step's output open.
die() {
  kill "${sampler}" 2>/dev/null || true
  echo "::error::$1"
  exit 1
}

# The shard's packages and its part of them (`--package`, `--shard`), as the plan
# weighed them: one argument a line.
python3 scripts/ci/nightly_mutants.py shard-args --plan mutants-plan \
  --shard "${SHARD}" > "${RUNNER_TEMP}/mutants-scope.txt" || die "the shard's scope could not be read"
mapfile -t scope < "${RUNNER_TEMP}/mutants-scope.txt"

# The functions Verus proves are not mutated by the tests' night: the proof is their check,
# not a test (#4114, #4122), and the plan left them out of its count by the same patterns. A
# shard passes those of its own packages: cargo-mutants compiles 10 MiB of them at most (#5958).
# The spec-gap night takes exactly those and no others (`--re`), under `$CARGO` of the proof
# and the tests in turn, called as cargo-mutants itself (the `cargo mutants` subcommand
# would set `$CARGO` to cargo).
kind="${MUTANTS_KIND:-tests}"
case "${kind}" in
  tests) select=() ; runner=(cargo mutants) ;;
  spec)
    select=(--select)
    # The proof of a mutant is its file's (mutants-spec-cargo.sh): the files the plan took.
    planned=mutants-plan/planned.json
    if [ -f "${planned}" ]; then
      MUTANTS_PROOF_FILES="$(python3 -c 'import json, sys; print(*json.load(open(sys.argv[1], encoding="utf-8")), sep="\n")' "${planned}")" \
        || die "the plan's files could not be read"
      export MUTANTS_PROOF_FILES
    fi
    runner=(env "CARGO=${PWD}/scripts/ci/mutants-spec-cargo.sh" "OPENTIDE_REAL_CARGO=$(command -v cargo)" cargo-mutants mutants)
    ;;
  *) die "MUTANTS_KIND ${kind} is neither tests nor spec" ;;
esac
python3 scripts/ci/nightly_mutants.py exclude-args --diff mutants-plan/mutants.diff \
  --plan mutants-plan --shard "${SHARD}" \
  ${select[@]+"${select[@]}"} > "${RUNNER_TEMP}/mutants-proved.txt" \
  || die "the proved functions could not be listed"
mapfile -t proved < "${RUNNER_TEMP}/mutants-proved.txt"
if [ "${kind}" = spec ] && [ "${#proved[@]}" -eq 0 ]; then
  # An empty `--re` selects every mutant: with nothing proved there is nothing to run.
  die "the spec-gap night found no proved function, and the plan listed mutants"
fi

# Without the step's output and summary files: a test (or a mutant of it) that
# writes a step's outputs would append to this step's, and a line that is not
# `name=value` fails the step after the box (run 47961310901, shard 14).
#
# Every rustc runs under an address-space cap (MUTANTS_RUSTC_AS_MB), as every test does
# (MUTANTS_TEST_AS_MB): a mutated `const fn` can loop in the compiler and take the runner's memory.
# One that loops without allocating would hold the shard until the box ends: a mutant's build has
# ten minutes (the slowest ordinary rebuild took 206 s; the baseline's build has no limit). No jobserver:
# one mutant runs at a time, and a build killed at its limit would keep the shared one's tokens.
mutants() {
  env -u GITHUB_OUTPUT -u GITHUB_STEP_SUMMARY -u GITHUB_ENV -u GITHUB_PATH -u GITHUB_STATE \
    "RUSTC_WRAPPER=${PWD}/scripts/ci/mutants-rustc-wrapper.sh" \
    timeout --signal=INT --kill-after=10m "$1" \
    "${runner[@]}" --in-place --in-diff mutants-plan/mutants.diff \
      "${scope[@]}" ${proved[@]+"${proved[@]}"} --shuffle --timeout-multiplier 3 --build-timeout 600 --jobserver false \
      --caught --unviable --cargo-test-arg=--profile=mutants \
      --output mutants-shard
}

mutants "${MUTANTS_MINUTES}m" || status=$?

# Exit 4 is a failing baseline: the unmutated tests failed. A test that passes
# on a second run (run 47728115977, shard 12: one stdio test, 0.03 s, in a
# baseline of 1414) must not cost the shard its night, and must not hide either:
# the build is warm, so the second baseline takes minutes, out of what is left of
# the box, and the flake is a warning naming the test. Twice red is red.
if [ "${status}" -eq 4 ]; then
  failed=""
  log=mutants-shard/mutants.out/log/baseline.log
  if [ -f "${log}" ]; then
    # `<binary> <test>` of each failed test, the colours and counters left out.
    failed=$(sed 's/\x1b\[[0-9;]*m//g' "${log}" | grep -a -E '(^|[[:space:]])FAIL[[:space:]]' \
      | awk '{print $(NF-1) " " $NF}' | sort -u | head -5)
    printf '%s\n' "${failed}" | while IFS= read -r line; do
      [ -n "${line}" ] && echo "::warning::baseline failed once: ${line}"
    done
  fi
  left=$((MUTANTS_MINUTES - SECONDS / 60))
  if [ "${left}" -gt 10 ]; then
    status=0
    # What the first baseline could not prove says nothing of the second.
    : > "${MUTANTS_PROOF_ERRORS}"
    mutants "${left}m" || status=$?
    # Passed the second time: a flake. `flaky` is in the artifact, and the
    # report files it as an issue (a warning alone is read by no one).
    if [ "${status}" -ne 4 ] && [ -n "${failed}" ]; then
      printf '%s\n' "${failed}" > mutants-shard/flaky
    fi
  fi
fi

kill "${sampler}" 2>/dev/null || true
wait "${sampler}" 2>/dev/null || true
if [ -s "${MUTANTS_PROOF_ERRORS}" ]; then
  sort -u "${MUTANTS_PROOF_ERRORS}" | head -5 | while IFS= read -r line; do echo "::error::${line}"; done
  status=70
fi
echo "${status}" > mutants-shard/status
case "${status}" in
  0 | 2 | 3) ;;
  124 | 137) echo "::notice::The ${MUTANTS_MINUTES}-minute time box ended the shard: the report counts the mutants it did not reach." ;;
  *)
    # A failed baseline: name the tests that failed, once, in the log's annotations.
    log=mutants-shard/mutants.out/log/baseline.log
    if [ -f "${log}" ]; then
      sed 's/\x1b\[[0-9;]*m//g' "${log}" | grep -a -E '(^|[[:space:]])FAIL[[:space:]]' | sort -u | head -5 \
        | while IFS= read -r line; do echo "::error::baseline: ${line}"; done
    fi
    [ -s "${MUTANTS_PROOF_ERRORS}" ] || echo "::error::cargo mutants exited ${status}"
    exit 1
    ;;
esac
exit 0
