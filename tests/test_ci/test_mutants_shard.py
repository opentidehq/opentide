"""scripts/ci/mutants-shard.sh: every exit of a nightly mutants shard, with a stand-in for
cargo-mutants. A survivor is never a red job, the step's output file is never given to the
tests, and `status` is written whatever happened (run 47961310901, shard 14: a test appended a
malformed line to the step's GITHUB_OUTPUT after the time box; run 47728115977, shard 12: a
baseline failure)."""

from __future__ import annotations

import json
import os
import shutil
import stat
import subprocess
from pathlib import Path

import pytest
from tests.gate import require

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "ci" / "mutants-shard.sh"
RUSTC_WRAPPER = ROOT / "scripts" / "ci" / "mutants-rustc-wrapper.sh"
TEST_WRAPPER = ROOT / "scripts" / "ci" / "mutants-test-wrapper.sh"

FAKE_CARGO = """#!/bin/sh
# Stand-in for `cargo mutants`: records what it saw, then does what the case says.
{
  echo "GITHUB_OUTPUT=${GITHUB_OUTPUT-unset}"
  echo "GITHUB_STEP_SUMMARY=${GITHUB_STEP_SUMMARY-unset}"
  echo "RUSTC_WRAPPER=${RUSTC_WRAPPER-unset}"
  echo "ARGS=$*"
} > "$FAKE_SEEN"
# What a test that writes the step's outputs would do, were the variable set.
if [ -n "${GITHUB_OUTPUT-}" ]; then printf 'not a name=value line' >> "$GITHUB_OUTPUT"; fi
mkdir -p mutants-shard/mutants.out/log
if [ -n "${FAKE_BASELINE_LOG-}" ]; then
  printf '%s\\n' "$FAKE_BASELINE_LOG" > mutants-shard/mutants.out/log/baseline.log
fi
# A second run may behave differently: FAKE_STATUS_LATER, once a first run has happened.
if [ -n "${FAKE_STATUS_LATER-}" ] && [ -f "$FAKE_SEEN.ran" ]; then exit "$FAKE_STATUS_LATER"; fi
touch "$FAKE_SEEN.ran"
exit "${FAKE_STATUS:-0}"
"""


@pytest.fixture
def sandbox(tmp_path: Path) -> dict[str, Path]:
    work = tmp_path / "work"
    (work / "scripts" / "ci").mkdir(parents=True)
    shutil.copy(ROOT / "scripts" / "ci" / "nightly_mutants.py", work / "scripts" / "ci")
    plan = work / "mutants-plan"
    plan.mkdir()
    (plan / "shards.json").write_text(
        json.dumps(
            [{"packages": ["opentide-core"], "part": 0, "parts": 1, "mutants": 3, "seconds": 9.0}]
        ),
        encoding="utf-8",
    )
    # Of the file `prove_one_function` writes: a shard asks for the proofs of the night's files.
    (plan / "mutants.diff").write_text(
        "diff --git a/crates/opentide-core/src/lib.rs b/crates/opentide-core/src/lib.rs\n"
        "--- a/crates/opentide-core/src/lib.rs\n+++ b/crates/opentide-core/src/lib.rs\n"
        "@@ -1 +1 @@\n-pub fn one() -> u8 { 0 }\n+pub fn one() -> u8 { 1 }\n",
        encoding="utf-8",
    )
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    cargo = bin_dir / "cargo"
    cargo.write_text(FAKE_CARGO, encoding="utf-8")
    cargo.chmod(cargo.stat().st_mode | stat.S_IXUSR)
    return {"work": work, "bin": bin_dir, "tmp": tmp_path}


def run_shard(
    sandbox: dict[str, Path], status: int, **extra: str
) -> tuple[subprocess.CompletedProcess[str], dict[str, Path]]:
    work, tmp = sandbox["work"], sandbox["tmp"]
    outputs = tmp / "github_output"
    outputs.write_text("", encoding="utf-8")
    seen = tmp / "seen"
    env = {
        "PATH": f"{sandbox['bin']}{os.pathsep}{os.environ['PATH']}",
        "HOME": str(tmp),
        "RUNNER_TEMP": str(tmp),
        "MUTANTS_MINUTES": "1",
        "SHARD": "0",
        "GITHUB_OUTPUT": str(outputs),
        "GITHUB_STEP_SUMMARY": str(tmp / "summary"),
        "FAKE_SEEN": str(seen),
        "FAKE_STATUS": str(status),
        **extra,
    }
    done = subprocess.run(
        ["bash", str(SCRIPT)],
        cwd=work,
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    return done, {"outputs": outputs, "seen": seen, "status": work / "mutants-shard" / "status"}


@pytest.mark.parametrize("status", [0, 2, 3, 124, 137])
def test_a_shard_that_reported_is_green_and_leaves_its_status(
    sandbox: dict[str, Path], status: int
) -> None:
    done, files = run_shard(sandbox, status)
    assert done.returncode == 0, done.stdout + done.stderr
    assert files["status"].read_text(encoding="utf-8").strip() == str(status)


def test_the_time_box_is_a_notice_not_an_error(sandbox: dict[str, Path]) -> None:
    done, _ = run_shard(sandbox, 124)
    assert "::notice::The 1-minute time box ended the shard" in done.stdout
    assert "::error" not in done.stdout


@pytest.mark.parametrize("status", [1, 4, 70])
def test_a_build_or_baseline_failure_fails_the_shard_and_still_leaves_its_status(
    sandbox: dict[str, Path], status: int
) -> None:
    log = "\x1b[31;1m        FAIL\x1b[0m [   0.030s] opentide-cli::mcp_stdio a_test\nnoise"
    done, files = run_shard(sandbox, status, FAKE_BASELINE_LOG=log)
    assert done.returncode == 1
    assert f"::error::cargo mutants exited {status}" in done.stdout
    assert "::error::baseline: " in done.stdout and "a_test" in done.stdout
    assert files["status"].read_text(encoding="utf-8").strip() == str(status)


@pytest.mark.parametrize("status", [0, 2, 3, 4, 124, 137])
def test_the_tests_never_see_the_steps_output_files(sandbox: dict[str, Path], status: int) -> None:
    """Whatever the exit, nothing a mutated test does reaches the step's GITHUB_OUTPUT."""
    done, files = run_shard(sandbox, status)
    seen = files["seen"].read_text(encoding="utf-8")
    assert "GITHUB_OUTPUT=unset" in seen and "GITHUB_STEP_SUMMARY=unset" in seen
    assert files["outputs"].read_text(encoding="utf-8") == "", done.stdout


def test_the_shard_runs_cargo_mutants_on_the_plans_scope(sandbox: dict[str, Path]) -> None:
    _, files = run_shard(sandbox, 0)
    seen = files["seen"].read_text(encoding="utf-8")
    assert "--package opentide-core" in seen and "--profile=mutants" in seen
    assert "--in-diff mutants-plan/mutants.diff" in seen


def test_every_rustc_runs_under_the_memory_cap(sandbox: dict[str, Path]) -> None:
    _, files = run_shard(sandbox, 0)
    seen = files["seen"].read_text(encoding="utf-8")
    assert f"RUSTC_WRAPPER={sandbox['work']}/scripts/ci/mutants-rustc-wrapper.sh" in seen
    # A loop that allocates little never meets the cap: the build has a time limit too.
    assert "--build-timeout 600" in seen and "--jobserver false" in seen


def run_rustc(tmp_path: Path, source: str, cap: str | None) -> subprocess.CompletedProcess[str]:
    """rustc on `source` under the wrapper, with the lints capped as `cap_lints` caps them."""
    file = tmp_path / "lib.rs"
    file.write_text(source, encoding="utf-8")
    env = {key: value for key, value in os.environ.items() if key != "MUTANTS_RUSTC_AS_MB"}
    if cap is not None:
        env["MUTANTS_RUSTC_AS_MB"] = cap
    args = ["--crate-type=lib", "--emit=metadata", "--cap-lints=warn", "--out-dir", str(tmp_path)]
    return subprocess.run(
        [str(RUSTC_WRAPPER), "rustc", *args, str(file)],
        # Outside the checkout: its rust-toolchain.toml names a toolchain that the job of these
        # tests does not install; the runner's default one is there.
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        check=False,
        timeout=100,
    )


def rustc_runs(cwd: Path) -> bool:
    """Whether `rustc` is there and has its toolchain (rustup's proxy alone is not enough)."""
    if shutil.which("rustc") is None or shutil.which("prlimit") is None:
        return False
    probe = subprocess.run(["rustc", "-vV"], cwd=cwd, capture_output=True, check=False, timeout=60)
    return probe.returncode == 0


def test_a_const_fn_that_never_ends_fails_its_build_under_the_cap(tmp_path: Path) -> None:
    """Run 50943077015, shard 7: rustc evaluated a mutated loop until the runner died. The
    borrows are what grows: rustc keeps a record of every place a constant borrowed."""
    require(
        rustc_runs(tmp_path),
        "prlimit and a rustc with its toolchain",
        jobs=("ci.yml:lint",),
    )
    loop = (
        "const fn len(kinds: &[u8]) -> usize { kinds.len() }\n"
        "const fn n() -> usize {\n"
        "    let mut i = 0;\n"
        "    while i < len(&[0; 9]) { let one = 1; i STEP *(&one); }\n"
        "    i\n"
        "}\n"
        "pub const N: usize = n();\n"
    )
    # The cap bounds the time too: rustc fills what it is given. It starts under 512 MB.
    for cap in ("640", None):
        done = run_rustc(tmp_path, loop.replace("STEP", "+="), cap)
        assert done.returncode == 0, done.stderr
    done = run_rustc(tmp_path, loop.replace("STEP", "*="), "640")
    assert done.returncode != 0 and "memory allocation" in done.stderr, done.stderr


def test_the_wrapper_keeps_a_lower_cap(tmp_path: Path) -> None:
    """A test under its own cap that starts rustc: raising a hard limit is refused."""
    require(shutil.which("prlimit"), "prlimit", jobs=("ci.yml:lint",))
    limit = ["prlimit", f"--as={512 * 1024 * 1024}", "--", str(RUSTC_WRAPPER)]
    for cap, expected in (("1024", 512 * 1024), ("256", 256 * 1024)):
        done = subprocess.run(
            [*limit, "sh", "-c", "ulimit -H -v"],
            env={**os.environ, "MUTANTS_RUSTC_AS_MB": cap},
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        assert done.stdout.strip() == str(expected), done.stderr


@pytest.mark.parametrize("cap", [None, "1024"])
@pytest.mark.parametrize("wrapper", [RUSTC_WRAPPER, TEST_WRAPPER], ids=lambda path: path.stem)
def test_the_wrappers_keep_a_variable_named_after_a_binary_with_a_hyphen(
    wrapper: Path, cap: str | None
) -> None:
    """Run 51216601945, seven shards: cargo gives rustc `CARGO_BIN_EXE_opentide-cli`, dash drops
    a variable with such a name, and the baseline did not compile."""
    require(shutil.which("prlimit"), "prlimit", jobs=("ci.yml:lint",))
    name = "CARGO_BIN_EXE_opentide-cli"
    caps = ("MUTANTS_RUSTC_AS_MB", "MUTANTS_TEST_AS_MB")
    env = {key: value for key, value in os.environ.items() if key not in caps}
    env |= {name: "/target/debug/opentide-cli"} | (dict.fromkeys(caps, cap) if cap else {})
    done = subprocess.run(
        [str(wrapper), "env"], env=env, capture_output=True, text=True, check=True, timeout=60
    )
    assert f"{name}=/target/debug/opentide-cli" in done.stdout.splitlines()


def test_a_baseline_that_fails_once_and_passes_is_a_warning_naming_the_test(
    sandbox: dict[str, Path],
) -> None:
    log = "        FAIL [   0.030s] opentide-cli::mcp_stdio flaky_one"
    done, files = run_shard(
        sandbox, 4, FAKE_BASELINE_LOG=log, FAKE_STATUS_LATER="2", MUTANTS_MINUTES="100"
    )
    assert done.returncode == 0, done.stdout
    assert "::warning::baseline failed once: " in done.stdout and "flaky_one" in done.stdout
    assert "::error" not in done.stdout
    assert files["status"].read_text(encoding="utf-8").strip() == "2"
    # The flake reaches the report (nightly_mutants.py lists and files it): `<binary> <test>`.
    flaky = sandbox["work"] / "mutants-shard" / "flaky"
    assert flaky.read_text(encoding="utf-8") == "opentide-cli::mcp_stdio flaky_one\n"


def test_a_baseline_that_fails_twice_is_red(sandbox: dict[str, Path]) -> None:
    log = "        FAIL [   0.030s] opentide-cli::mcp_stdio broken_one"
    done, files = run_shard(
        sandbox, 4, FAKE_BASELINE_LOG=log, FAKE_STATUS_LATER="4", MUTANTS_MINUTES="100"
    )
    assert done.returncode == 1
    assert "::error::cargo mutants exited 4" in done.stdout and "broken_one" in done.stdout
    assert files["status"].read_text(encoding="utf-8").strip() == "4"
    assert not (sandbox["work"] / "mutants-shard" / "flaky").exists()


def test_no_second_baseline_when_the_box_is_spent(sandbox: dict[str, Path]) -> None:
    done, files = run_shard(sandbox, 4, MUTANTS_MINUTES="5", FAKE_STATUS_LATER="0")
    assert done.returncode == 1 and files["status"].read_text(encoding="utf-8").strip() == "4"


def test_the_proved_functions_are_excluded_from_what_cargo_mutants_runs(
    sandbox: dict[str, Path],
) -> None:
    """A `#[verus_spec]` function is held by its proof (#4116): the shard passes the exclusions
    the sources give, and a function with no proof stays mutated."""
    work = sandbox["work"]
    (work / "xtask").mkdir()
    (work / "xtask" / "verus.toml").write_text(
        '[crates]\nverified = [\n  "opentide-core",\n]\n', encoding="utf-8"
    )
    source = work / "crates" / "opentide-core" / "src"
    source.mkdir(parents=True)
    (source / "lib.rs").write_text(
        "#[verus_spec(r => ensures r == 1)]\npub fn one() -> u8 { 1 }\n\n"
        "pub fn plain() -> u8 { 2 }\n",
        encoding="utf-8",
    )
    (source / "elsewhere.rs").write_text("#[verus_verify]\nfn two() {}\n", encoding="utf-8")
    done, files = run_shard(sandbox, 0)
    assert done.returncode == 0, done.stdout + done.stderr
    seen = files["seen"].read_text(encoding="utf-8")
    assert "elsewhere" not in seen  # not in the night's diff (#5448)
    assert "--exclude-re" in seen and "src/lib\\.rs:" in seen
    assert "one" in seen.split("--exclude-re", 1)[1]
    assert "plain" not in seen


def test_a_workspace_without_proofs_passes_no_exclusion(sandbox: dict[str, Path]) -> None:
    _, files = run_shard(sandbox, 0)
    assert "--exclude-re" not in files["seen"].read_text(encoding="utf-8")


FAKE_MUTANTS = """#!/bin/sh
# Stand-in for the `cargo-mutants` binary the spec-gap night runs directly (so that `$CARGO` is
# the proof-then-tests wrapper): records what it saw.
{
  echo "CARGO=${CARGO-unset}"
  echo "REAL=${OPENTIDE_REAL_CARGO-unset}"
  echo "RUSTC_WRAPPER=${RUSTC_WRAPPER-unset}"
  echo "ARGS=$*"
} > "$FAKE_SEEN"
mkdir -p mutants-shard/mutants.out/log
exit "${FAKE_STATUS:-0}"
"""


def prove_one_function(work: Path) -> None:
    (work / "xtask").mkdir()
    (work / "xtask" / "verus.toml").write_text(
        '[crates]\nverified = [\n  "opentide-core",\n]\n', encoding="utf-8"
    )
    source = work / "crates" / "opentide-core" / "src"
    source.mkdir(parents=True)
    (source / "lib.rs").write_text(
        "#[verus_spec(r => ensures r == 1)]\npub fn one() -> u8 { 1 }\n\n"
        "pub fn plain() -> u8 { 2 }\n",
        encoding="utf-8",
    )


def test_the_spec_gap_night_mutates_only_the_proved_functions_under_the_proof_wrapper(
    sandbox: dict[str, Path],
) -> None:
    """MUTANTS_KIND=spec (#4122): the proved functions are selected (`--re`), not excluded, and
    cargo-mutants is called as itself with `$CARGO` the wrapper that proves before it tests."""
    work = sandbox["work"]
    prove_one_function(work)
    fake = sandbox["bin"] / "cargo-mutants"
    fake.write_text(FAKE_MUTANTS, encoding="utf-8")
    fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
    done, files = run_shard(sandbox, 2, MUTANTS_KIND="spec")
    assert done.returncode == 0, done.stdout + done.stderr
    seen = files["seen"].read_text(encoding="utf-8")
    assert f"CARGO={work}/scripts/ci/mutants-spec-cargo.sh" in seen
    assert f"REAL={sandbox['bin']}/cargo" in seen
    assert f"RUSTC_WRAPPER={work}/scripts/ci/mutants-rustc-wrapper.sh" in seen
    assert seen.count("ARGS=mutants --in-place") == 1
    assert "--re " in seen and "--exclude-re" not in seen
    assert "one" in seen.split("--re ", 1)[1] and "plain" not in seen
    assert "--package opentide-core" in seen
    assert files["status"].read_text(encoding="utf-8").strip() == "2"


def test_the_spec_gap_night_with_nothing_proved_is_an_error_not_every_mutant(
    sandbox: dict[str, Path],
) -> None:
    """An empty `--re` would select every mutant of the diff."""
    done, files = run_shard(sandbox, 0, MUTANTS_KIND="spec")
    assert done.returncode == 1
    assert "no proved function" in done.stdout
    assert not files["seen"].exists()


def test_an_unknown_kind_is_an_error(sandbox: dict[str, Path]) -> None:
    done, _ = run_shard(sandbox, 0, MUTANTS_KIND="other")
    assert done.returncode == 1 and "neither tests nor spec" in done.stdout


SPEC_CARGO = ROOT / "scripts" / "ci" / "mutants-spec-cargo.sh"

FAKE_PROOF = """#!/bin/sh
# Stand-in for cargo under the proof-then-tests wrapper: `run` is the proof.
echo "$*" >> "$FAKE_SEEN"
[ "$1" = run ] && exit "${FAKE_PROOF_STATUS:-0}"
exit 0
"""


@pytest.mark.parametrize(
    ("proof", "says", "recorded"),
    [
        (0, "", False),
        (1, "does not hold: the mutant is caught", False),
        (2, "could not run (exit 2)", True),
        (101, "could not run (exit 101)", True),
        (137, "could not run (exit 137)", True),
        (143, "could not run (exit 143)", False),
    ],
)
def test_only_a_proof_that_does_not_hold_catches_a_mutant(
    tmp_path: Path, proof: int, says: str, recorded: bool
) -> None:
    """Run 51480787614, shards 9 and 11: "xtask-verus has no verified modules" (exit 2) was
    told as a proof that does not hold. Past the baseline it would count as a caught mutant."""
    cargo = tmp_path / "cargo"
    cargo.write_text(FAKE_PROOF, encoding="utf-8")
    cargo.chmod(cargo.stat().st_mode | stat.S_IXUSR)
    seen, errors = tmp_path / "seen", tmp_path / "errors"
    done = subprocess.run(
        ["bash", str(SPEC_CARGO), "nextest", "run", "--package=opentide-core@1.4.1"],
        env={
            **os.environ,
            "OPENTIDE_REAL_CARGO": str(cargo),
            "FAKE_SEEN": str(seen),
            "FAKE_PROOF_STATUS": str(proof),
            "MUTANTS_PROOF_ERRORS": str(errors),
        },
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert done.returncode == proof, done.stderr
    assert says in done.stderr and ("caught" in done.stderr) == (proof == 1)
    assert errors.exists() == recorded
    if recorded:
        assert "-p opentide-core could not run" in errors.read_text(encoding="utf-8")
    calls = seen.read_text(encoding="utf-8").splitlines()
    assert calls[0].endswith("--package xtask-verus -- --allow-warnings -p opentide-core")
    # The tests run only after a proof that holds.
    assert len(calls) == (2 if proof == 0 else 1)


def test_a_mutant_is_proved_by_its_file_and_the_baseline_by_the_shards_files(
    tmp_path: Path,
) -> None:
    """All of opentide-lower takes hours to prove, and a shard has 100 minutes (#6232)."""
    cargo = tmp_path / "cargo"
    cargo.write_text(FAKE_PROOF, encoding="utf-8")
    cargo.chmod(cargo.stat().st_mode | stat.S_IXUSR)
    one, two = "crates/opentide-lower/src/a.rs", "crates/opentide-lower/src/b/mod.rs"
    for file in (one, two):
        (tmp_path / file).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / file).write_text("fn f() {}\n", encoding="utf-8")
    out = tmp_path / "out"
    out.mkdir()
    listed = [{"file": file, "name": name} for file, name in ((two, "a"), (one, "b"), (two, "c"))]
    (out / "mutants.json").write_text(json.dumps(listed), encoding="utf-8")
    git = ["git", "-C", str(tmp_path), "-c", "user.name=t", "-c", "user.email=t@example.com"]
    subprocess.run([*git, "init", "-q"], check=True)
    subprocess.run([*git, "add", "crates"], check=True)
    subprocess.run([*git, "commit", "-qm", "base"], check=True)

    def proofs(*packages: str) -> list[str]:
        seen = tmp_path / "seen"
        seen.unlink(missing_ok=True)
        subprocess.run(
            ["bash", str(SPEC_CARGO), "nextest", "run", *(f"--package={p}" for p in packages)],
            cwd=tmp_path,
            env={
                **os.environ,
                "OPENTIDE_REAL_CARGO": str(cargo),
                "FAKE_SEEN": str(seen),
                "MUTANTS_OUT": str(out),
            },
            check=True,
            timeout=60,
        )
        calls = seen.read_text(encoding="utf-8").splitlines()
        assert calls[-1].startswith("nextest run")
        return [call.split("--allow-warnings ")[1] for call in calls[:-1]]

    both = f"-p opentide-lower --file {one} --file {two}"
    assert proofs("opentide-lower@1.5.2") == [both]
    # A crate whose files are not named is proved whole, in a run of its own.
    assert proofs("opentide-core", "opentide-lower", "opentide-mir") == [
        both,
        "-p opentide-core -p opentide-mir",
    ]
    (tmp_path / two).write_text("fn f() { g() }\n", encoding="utf-8")
    assert proofs("opentide-lower") == [f"-p opentide-lower --file {two}"]


def test_a_shard_tells_the_proof_wrapper_where_its_mutants_are_listed(
    sandbox: dict[str, Path],
) -> None:
    work = sandbox["work"]
    prove_one_function(work)
    fake = sandbox["bin"] / "cargo-mutants"
    fake.write_text(
        FAKE_MUTANTS.replace("exit ", 'echo "$MUTANTS_OUT" > "$FAKE_SEEN.out"\nexit '),
        encoding="utf-8",
    )
    fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
    done, files = run_shard(sandbox, 0, MUTANTS_KIND="spec")
    assert done.returncode == 0, done.stdout + done.stderr
    told = files["seen"].with_name("seen.out").read_text(encoding="utf-8").strip()
    assert told == f"{work}/mutants-shard/mutants.out"


def test_a_list_of_mutants_that_cannot_be_read_catches_none(tmp_path: Path) -> None:
    (tmp_path / "mutants.json").write_text("{", encoding="utf-8")
    errors = tmp_path / "errors"
    done = subprocess.run(
        ["bash", str(SPEC_CARGO), "test", "--package=opentide-core"],
        env={**os.environ, "MUTANTS_OUT": str(tmp_path), "MUTANTS_PROOF_ERRORS": str(errors)},
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert done.returncode == 2 and "could not be read" in errors.read_text(encoding="utf-8")


def test_a_shard_whose_proof_could_not_run_is_red_and_does_not_report(
    sandbox: dict[str, Path],
) -> None:
    """cargo-mutants counts such a mutant as caught and exits 0: the shard says otherwise."""
    prove_one_function(sandbox["work"])
    fake = sandbox["bin"] / "cargo-mutants"
    line = "the proof of -p opentide-core could not run (exit 2)"
    fake.write_text(
        FAKE_MUTANTS.replace(
            "exit ", f'[ -z "${{FAKE_ERROR-}}" ] || echo "{line}" >> "$MUTANTS_PROOF_ERRORS"\nexit '
        ),
        encoding="utf-8",
    )
    fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
    done, files = run_shard(sandbox, 0, MUTANTS_KIND="spec", FAKE_ERROR="1")
    assert done.returncode == 1
    assert f"::error::{line}" in done.stdout and "cargo mutants exited" not in done.stdout
    assert files["status"].read_text(encoding="utf-8").strip() == "70"
    # The next run of the same shard starts from no error.
    done, files = run_shard(sandbox, 0, MUTANTS_KIND="spec")
    assert done.returncode == 0, done.stdout + done.stderr
    assert files["status"].read_text(encoding="utf-8").strip() == "0"


def test_a_proof_that_could_not_run_once_does_not_redden_a_second_baseline_that_passes(
    sandbox: dict[str, Path],
) -> None:
    """The first baseline's failure to prove is retried like a test's, with its record gone."""
    prove_one_function(sandbox["work"])
    fake = sandbox["bin"] / "cargo-mutants"
    fake.write_text(
        FAKE_MUTANTS.replace(
            "exit ",
            '[ -f "$FAKE_SEEN.ran" ] && exit 2\ntouch "$FAKE_SEEN.ran"\n'
            'echo "the proof could not run" >> "$MUTANTS_PROOF_ERRORS"\nexit ',
        ),
        encoding="utf-8",
    )
    fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
    done, files = run_shard(sandbox, 4, MUTANTS_KIND="spec", MUTANTS_MINUTES="100")
    assert done.returncode == 0, done.stdout + done.stderr
    assert files["status"].read_text(encoding="utf-8").strip() == "2"
