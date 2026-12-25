"""scripts/ci/slow_tests.py: the tests a pull request leaves to the push, listed by their time."""

from __future__ import annotations

import importlib.util
import io
import json
import re
import sys
import tomllib
import zipfile
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "slow_tests", ROOT / "scripts" / "ci" / "slow_tests.py"
)
assert _SPEC is not None and _SPEC.loader is not None
slow_tests: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("slow_tests", slow_tests)
_SPEC.loader.exec_module(slow_tests)

A = ("a::t", "slow")
B = ("a", "tests::quick")
SNAPSHOTS = ("opentide-cli::cli_snapshots", "generate")
CONFIG = f"[profile.pr]\n{slow_tests.BEGIN}\ndefault-filter = 'all()'\n{slow_tests.END}\n# after\n"


def runs(**seconds: tuple[float, ...]) -> list[dict[tuple[str, str], float]]:
    """Pushes, newest first, from the seconds of A (`a`), B (`b`) and SNAPSHOTS (`s`) in each."""
    tests = {"a": A, "b": B, "s": SNAPSHOTS}
    return [
        {tests[key]: push for key, push in zip(seconds, pushes, strict=True)}
        for pushes in zip(*seconds.values(), strict=True)
    ]


def junit(tests: dict[tuple[str, str], float]) -> str:
    cases = "".join(
        f'<testcase classname="{binary}" name="{name}" time="{seconds}"/>'
        for (binary, name), seconds in tests.items()
    )
    return f"<testsuites><testsuite>{cases}</testsuite></testsuites>"


def test_the_median_decides_and_a_listed_test_stays_until_it_is_fast() -> None:
    measured = runs(a=(30, 10, 9), b=(30, 9.9, 9), s=(60, 60, 60))
    # The snapshots stay on the pull request, however slow.
    assert slow_tests.slow_tests(measured, listed=()) == [A]
    assert slow_tests.slow_tests(measured, listed={B}) == [B, A]
    assert slow_tests.slow_tests(runs(b=(6.9, 6, 7)), listed={B}) == []
    assert slow_tests.slow_tests(runs(b=(7, 6, 7)), listed={B}) == [B]


def test_a_test_the_newest_push_does_not_have_is_dropped_and_a_new_one_counts() -> None:
    assert slow_tests.slow_tests([{A: 20}, {A: 20, B: 20}, {B: 20}], listed={B}) == [A]


def test_the_list_is_a_filterset_that_leaves_out_those_tests_alone() -> None:
    written = slow_tests.with_list(CONFIG, [A, B])
    assert written.endswith(f"{slow_tests.END}\n# after\n")
    kept = slow_tests.shard_weights.parse_filter(
        tomllib.loads(written)["profile"]["pr"]["default-filter"]
    )
    assert not kept(*A) and not kept(*B)
    # The whole name, in that binary.
    assert kept("a::t", "slower") and kept("a::t", "tests::quick") and kept("a", "slow")
    # Written again, nothing moves.
    assert slow_tests.with_list(written, [B, A]) == written
    assert "all()" in slow_tests.with_list(written, [])


def test_a_configuration_or_a_name_it_cannot_write_is_refused() -> None:
    with pytest.raises(SystemExit):
        slow_tests.with_list("[profile.pr]\n", [A])
    with pytest.raises(SystemExit):
        slow_tests.filterset([("a", "name with (")])


def test_a_test_crosses_when_every_push_says_so() -> None:
    def in_pull_request(binary: str, name: str) -> bool:
        return (binary, name) != B

    found = slow_tests.crossed(runs(a=(10, 12, 30), b=(6, 1, 2), s=(60, 60, 60)), in_pull_request)
    assert found.slow == {A: 12}
    assert found.fast == {B: 2}
    once = slow_tests.crossed(runs(a=(9.9, 12, 30), b=(7, 1, 2)), in_pull_request)
    assert once == slow_tests.Crossed({}, {})


@pytest.mark.parametrize(("seconds", "warns"), [(300.0, False), (301.0, True)])
def test_the_check_names_a_slow_test_and_warns_past_what_is_spared(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    seconds: float,
    warns: bool,
) -> None:
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    monkeypatch.setattr(slow_tests.shard_weights, "pull_request_filter", lambda: lambda *_: True)
    assert slow_tests.check(runs(a=(seconds,) * 3)) == 0
    assert f"| `a::t slow` | {seconds:.0f} |" in summary.read_text(encoding="utf-8")
    assert ("::warning::" in capsys.readouterr().out) == warns


def test_the_reports_come_from_the_last_pushes_and_too_few_compare_nothing(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    packed = io.BytesIO()
    with zipfile.ZipFile(packed, "w") as archive:
        archive.writestr("junit.xml", junit({A: 20}))
    pushes = [1, 2, 3, 4, 5]

    def gh(*args: str) -> bytes:
        path = args[1]
        if "/workflows/ci.yml/runs?" in path:
            assert "branch=development" in path and "event=push" in path
            return json.dumps(pushes).encode()
        if path.endswith("/zip"):
            return packed.getvalue()
        shards = [
            {"id": 7, "name": "nextest-junit-1", "expired": False},
            {"id": 8, "name": "cargo-timings-1", "expired": False},
            {"id": 9, "name": "nextest-junit-2", "expired": path.count("/runs/5/") > 0},
        ]
        return json.dumps(shards).encode()

    monkeypatch.delenv("BASE_BRANCH", raising=False)
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    monkeypatch.setattr(slow_tests.shard_weights, "pull_request_filter", lambda: lambda *_: True)
    assert slow_tests.fetch(gh, "o/r", "development", 5) == [{A: 20.0}] * 5
    assert slow_tests.main(["--check"], gh) == 0
    pushes.pop()
    capsys.readouterr()
    assert slow_tests.main(["--check"], gh) == 0
    assert "::warning::4 pushes with test reports, of 5 needed" in capsys.readouterr().out
    # No list is made from too few.
    assert slow_tests.main(["--write"], gh) == 1


def test_the_committed_list_is_the_scripts_own() -> None:
    """Edited by hand, the list would lose the edit the next time it is made."""
    config = slow_tests.CONFIG.read_text(encoding="utf-8")
    written = tomllib.loads(config)["profile"]["pr"]["default-filter"]
    slow = [
        (binary, name)
        for binary, names in re.findall(r"binary_id\(=([^)]+)\) & test\(/\^\((.*)\)\$/\)", written)
        for name in names.split("|")
    ]
    assert slow
    assert slow_tests.with_list(config, slow) == config
    assert not any(slow_tests.is_kept(test) for test in slow)
