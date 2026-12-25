"""scripts/ci/shard_weights.py: the Rust test shards' weights, from a JUnit report and the
build's cargo timings."""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType

import pytest

_SPEC = importlib.util.spec_from_file_location(
    "shard_weights", Path(__file__).resolve().parents[2] / "scripts" / "ci" / "shard_weights.py"
)
assert _SPEC is not None and _SPEC.loader is not None
weights: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("shard_weights", weights)
_SPEC.loader.exec_module(weights)

JUNIT = """<testsuites>
  <testsuite name="opentide-kql">
    <testcase classname="opentide-kql" name="a" time="8"/>
    <testcase classname="opentide-kql::corpus" name="b" time="8"/>
    <testcase classname="opentide-kql::long_runs" name="slow" time="300"/>
  </testsuite>
  <testsuite name="opentide-cli">
    <testcase classname="opentide-cli::cli_snapshots" name="generated" time="60"/>
    <testcase classname="opentide-cli" name="c" time="16"/>
  </testsuite>
</testsuites>"""

UNITS = [
    {"name": "opentide-kql", "target": ' opentide_kql "lib" (test)', "duration": 120.0},
    {"name": "opentide-kql", "target": ' corpus "test" (test)', "duration": 120.0},
    {"name": "opentide-kql", "target": "", "duration": 999.0},
    {"name": "opentide-cli", "target": ' cli_snapshots "test" (test)', "duration": 240.0},
]
TIMING = f"<script>\nconst UNIT_DATA = {json.dumps(UNITS)};\n</script>"


@pytest.mark.parametrize(
    ("filterset", "binary", "name", "kept"),
    [
        ("binary_id(a::t)", "a::t", "x", True),
        ("binary_id(a::t)", "a::tt", "x", False),
        ("binary_id(a*)", "a::t", "x", True),
        ("binary_id(/::t$/)", "a::t", "x", True),
        ("test(mid)", "a", "in_the_middle", True),
        ("test(=mid)", "a", "in_the_middle", False),
        ("test(=mid)", "a", "mid", True),
        ("test(/^m(i|a)d$/)", "a", "mad", True),
        (r"test(/^a\/b$/)", "a", "a/b", True),
        # `not` holds one term, `&` binds tighter than `|`.
        ("not test(=x) & binary_id(a)", "b", "y", False),
        ("not (test(=x) & binary_id(a))", "b", "x", True),
        ("test(=x) | test(=y) & binary_id(a)", "b", "x", True),
        ("(test(=x) | test(=y)) & binary_id(a)", "b", "x", False),
        ("\n  not (\n    test(=x)\n    | test(=y)\n)\n", "b", "z", True),
    ],
)
def test_a_filterset_reads_as_nextest_does(
    filterset: str, binary: str, name: str, kept: bool
) -> None:
    assert weights.parse_filter(filterset)(binary, name) is kept


@pytest.mark.parametrize(
    "filterset", ["", "package(a)", "(test(=x)", "test(=x) test(=y)", "test(=x) &", "test(=x))"]
)
def test_a_filterset_it_cannot_read_is_refused(filterset: str) -> None:
    with pytest.raises(SystemExit):
        weights.parse_filter(filterset)


def test_a_filter_leaves_the_slow_tests_out() -> None:
    kept = weights.parse_filter("not (binary_id(=opentide-kql::long_runs) & test(/^(slow)$/))")
    seconds = weights.test_seconds([JUNIT], kept)
    # 16 s over 8 threads, but no shorter than the longest test.
    assert seconds["opentide-kql"] == 8
    assert seconds["opentide-cli"] == 60


def test_only_test_targets_count_on_four_cores() -> None:
    assert weights.compile_seconds(TIMING) == {"opentide-kql": 60.0, "opentide-cli": 60.0}


def test_a_split_crate_is_weighed_by_its_binaries() -> None:
    assert weights.compile_seconds(TIMING, weights.whole) == {
        "opentide-kql": 30.0,
        "opentide-kql::corpus": 30.0,
        "opentide-cli::cli_snapshots": 60.0,
    }
    seconds = weights.test_seconds([JUNIT], weights.every_test, weights.whole)
    assert seconds["opentide-cli::cli_snapshots"] == 60 and seconds["opentide-cli"] == 16
    # The two scripts split the same crates.
    committed = json.loads(
        (Path(__file__).resolve().parents[2] / "scripts" / "ci" / "shard-weights.json").read_text(
            encoding="utf-8"
        )
    )
    assert {b.split("::")[0] for b in committed["binary_push"]} == set(weights.SPLIT)


def test_a_weight_is_compile_and_tests_in_minutes() -> None:
    kept = weights.parse_filter("not binary_id(opentide-kql::long_runs)")
    assert weights.weights([JUNIT], TIMING, kept) == {"opentide-cli": 2.0, "opentide-kql": 1.13}
    # A push runs the slow tests too, and its reports are one a shard.
    halves = [JUNIT.replace("opentide-cli", "gone"), JUNIT.replace("opentide-kql", "gone")]
    push = weights.weights(halves, TIMING, weights.every_test)
    assert push["opentide-kql"] == 6.0 and push["opentide-cli"] == 2.0


def test_a_report_without_unit_data_is_refused() -> None:
    with pytest.raises(SystemExit):
        weights.compile_seconds("<html></html>")


def test_main_prints_the_weights(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    kept = weights.parse_filter("not binary_id(opentide-kql::long_runs)")
    monkeypatch.setattr(weights, "pull_request_filter", lambda: kept)
    (tmp_path / "junit.xml").write_text(JUNIT, encoding="utf-8")
    (tmp_path / "timing.html").write_text(TIMING, encoding="utf-8")
    assert weights.main([str(tmp_path / "junit.xml"), str(tmp_path / "timing.html")]) == 0
    printed_tables = json.loads(capsys.readouterr().out)
    assert printed_tables["minutes"]["opentide-kql"] == 1.13
    assert printed_tables["push"]["opentide-kql"] == 6.0


def test_the_committed_weights_cover_the_heaviest_crates() -> None:
    committed = json.loads(
        (Path(__file__).resolve().parents[2] / "scripts" / "ci" / "shard-weights.json").read_text(
            encoding="utf-8"
        )
    )
    assert {"opentide-cli", "opentide-fuzz"} <= set(committed["minutes"])
    # A push runs what a pull request runs, and more.
    assert committed["minutes"].keys() == committed["push"].keys()
    assert all(0 <= least <= committed["push"][c] for c, least in committed["minutes"].items())
