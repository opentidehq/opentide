#!/usr/bin/env bash
# One shard of the night's mutants, time-boxed (nightly.yml's `mutants` job; the
# skill's section on the nightly, `.agents/skills/mutants/SKILL.md`). A step of its own so
# that every exit is tested (tests/test_ci/test_mutants_shard.py) with a stand-in for
# cargo-mutants: the shard's outcome is the files it leaves, never a malformed
# line in the step's outputs.
#
# Reads MUTANTS_MINUTES, SHARD and RUNNER_TEMP, and the plan in `mutants-plan/`.
# Writes `mutants-shard/status` (cargo-mutants' exit status, always) and exits 0
# for the statuses that reported (0 all caught, 2 missed, 3 timeouts, 124 and 137
# the time box); a build or baseline failure (1, 4, any other) fails the shard
# with the failing tests named in the log. A survivor is never a red job.
set -u
: "${MUTANTS_MINUTES:?}" "${SHARD:?}" "${RUNNER_TEMP:?}"
mkdir -p mutants-shard
status=0

# Memory and disk in the log every five minutes (a plain line: a step shows ten
# annotations at most): a runner that dies takes the upload with it, the log is
# what is left. It stops its own `sleep` with it.
(
  trap 'kill "${sleeper}" 2>/dev/null; exit 0' TERM
  while :; do
    sleep 300 &
    sleeper=$!
    wait "${sleeper}"
    echo "shard ${SHARD}: $(free -m | awk '/Mem:/{print "memory used " $3 " MB of " $2}'), $(df -h / | awk 'NR==2{print "disk free " $4}')"
  done
) &
sampler=$!

# The shard's packages and its part of them (`--package`, `--shard`), as the plan
# weighed them: one argument a line.
python3 scripts/ci/nightly_mutants.py shard-args --plan mutants-plan \
  --shard "${SHARD}" > "${RUNNER_TEMP}/mutants-scope.txt" || { echo "::error::the shard's scope could not be read"; exit 1; }
mapfile -t scope < "${RUNNER_TEMP}/mutants-scope.txt"

# The functions Verus proves are not mutated: the proof is their check, not a test
# (#4114, #4122), and the plan left them out of its count by the same arguments.
python3 scripts/ci/nightly_mutants.py exclude-args > "${RUNNER_TEMP}/mutants-proved.txt" \
  || { echo "::error::the proved functions could not be listed"; exit 1; }
mapfile -t proved < "${RUNNER_TEMP}/mutants-proved.txt"

# Without the step's output and summary files: a test (or a mutant of it) that
# writes the step's outputs, as `xtask fuzz select` does, would append to this
# step's, and a line that is not `name=value` fails the step after the box
# (run 47961310901, shard 14).
mutants() {
  env -u GITHUB_OUTPUT -u GITHUB_STEP_SUMMARY -u GITHUB_ENV -u GITHUB_PATH -u GITHUB_STATE \
    timeout --signal=INT --kill-after=10m "$1" \
    cargo mutants --in-place --in-diff mutants-plan/mutants.diff \
      "${scope[@]}" ${proved[@]+"${proved[@]}"} --shuffle --timeout-multiplier 3 \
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
    echo "::error::cargo mutants exited ${status}"
    exit 1
    ;;
esac
exit 0
