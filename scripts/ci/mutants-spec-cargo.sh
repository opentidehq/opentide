#!/usr/bin/env bash
# `$CARGO` for cargo-mutants in the spec-gap night (mutants.yml, kind `spec`,
# scripts/ci/nightly_mutants.py, #4122): cargo-mutants calls it where it would call cargo, with
# `check --tests`, `test --no-run` (or nextest's) to build and `test` (or `nextest run`) to test.
# The tests' phase is changed to two steps, the proof, then the tests: a mutant of a proved
# function that no longer verifies fails the first, so cargo-mutants counts it caught; one that
# still verifies runs the package's tests, and one that passes them is a survivor, a spec gap.
# Every other call goes to the real cargo untouched, so the build phases and cargo-mutants' own
# `cargo metadata` are as ever.
#
# The proof is `cargo run -p xtask-verus` (the driver apart from xtask, #2716) on the mutant's
# `--package`s: Verus compiles the mutated tree under its own Rust and proves those crates only.
# Of those it proves the file that the mutant changed or, for the baseline, each file with a mutant of
# this run, which cargo-mutants lists in `mutants.json` before it starts: a mutant changes the body of
# a proved function, whose callers know its contract alone, so no other module can refuse it. All of
# `opentide-lower` takes hours (#6232). Without that list each crate is proved whole.
#
# A proof that could not run is neither: xtask-verus exits 1 when Verus refuses the crate, and with
# another status when Verus did not start or did not finish (2: not installed, the solver or the
# compiler died, a full disk) or cargo did not build the driver (101).
# cargo-mutants reads any failure of this phase as a caught mutant, so the wrapper also writes
# the status to MUTANTS_PROOF_ERRORS, and the shard fails on it (mutants-shard.sh).
#
# Environment: OPENTIDE_REAL_CARGO, the cargo to run (default `cargo`); MUTANTS_OUT, the
# run's output folder (default: `mutants.out`, as cargo-mutants'); MUTANTS_PROOF_ERRORS, a file that
# gets one line for each proof that could not run (default: none is written).
set -u
real="${OPENTIDE_REAL_CARGO:-cargo}"

phase=other
case "${1-}" in
  test) phase=test ;;
  nextest) [ "${2-}" = run ] && phase=test ;;
esac
for arg in "$@"; do
  # Building the tests is not testing them.
  [ "${arg}" = "--no-run" ] && phase=other
done

if [ "${phase}" = test ]; then
  # Each proof's arguments, one proof a line: the crates proved whole are one, and each other one.
  packages=()
  proofs=()
  mutated=""
  list="${MUTANTS_OUT:-mutants.out}/mutants.json"
  if [ -f "${list}" ]; then
    # A list that can't be read is an error of the shard, not a caught mutant.
    mutated="$(python3 -c '
import json, sys
print(*sorted({mutant["file"] for mutant in json.load(open(sys.argv[1], encoding="utf-8"))}), sep="\n")
' "${list}")" || {
      echo "mutants-spec-cargo: ${list} could not be read" >&2
      [ -z "${MUTANTS_PROOF_ERRORS-}" ] || echo "${list} could not be read" >> "${MUTANTS_PROOF_ERRORS}"
      exit 2
    }
  fi
  for arg in "$@"; do
    case "${arg}" in
      # `name@version` when two versions of a package are in the tree.
      --package=*)
        name="${arg#--package=}"
        name="${name%%@*}"
        mapfile -t files < <(grep -e "^crates/${name}/" <<< "${mutated}")
        if [ "${#files[@]}" -eq 0 ]; then
          packages+=(-p "${name}")
          continue
        fi
        mapfile -t changed < <(git diff --name-only -- "${files[@]}")
        [ "${#changed[@]}" -eq 0 ] || files=("${changed[@]}")
        proofs+=("-p ${name}$(printf -- ' --file %s' "${files[@]}")")
        ;;
    esac
  done
  [ "${#packages[@]}" -eq 0 ] || proofs+=("${packages[*]}")
  if [ "${#proofs[@]}" -eq 0 ]; then
    echo "mutants-spec-cargo: the test phase names no --package: the shard's scope is missing" >&2
    exit 2
  fi
  # The shard's compiler flags (a linker, lints) are for the tests' build; Verus builds with its
  # own driver and the pinned Rust (`cargo verus focus` unsets what it must).
  # An unused argument in a mutant gives a warning, which is no verdict on its proof.
  for scope in "${proofs[@]}"; do
    read -ra scoped <<< "${scope}"
    proof=0
    env -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS -u RUSTC_WRAPPER -u RUSTC_WORKSPACE_WRAPPER \
      "${real}" run --locked --quiet --package xtask-verus -- --allow-warnings "${scoped[@]}" >&2 || proof=$?
    case "${proof}" in
      0) ;;
      1)
        echo "mutants-spec-cargo: the proof of ${scope} does not hold: the mutant is caught" >&2
        exit 1
        ;;
      *)
        echo "mutants-spec-cargo: the proof of ${scope} could not run (exit ${proof})" >&2
        # 130 and 143: the time box, or the mutant's own time limit, ended it. Any other signal
        # (137, out of memory) is a proof that could not run.
        if [ "${proof}" -ne 130 ] && [ "${proof}" -ne 143 ] && [ -n "${MUTANTS_PROOF_ERRORS-}" ]; then
          echo "the proof of ${scope} could not run (exit ${proof})" >> "${MUTANTS_PROOF_ERRORS}"
        fi
        exit "${proof}"
        ;;
    esac
  done
fi
exec "${real}" "$@"
