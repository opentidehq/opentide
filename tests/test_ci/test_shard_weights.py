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
    {"name": "opentide-kql", "target": " (test)", "duration": 120.0},
    {"name": "opentide-kql", "target": ' "corpus" (test)', "duration": 120.0},
    {"name": "opentide-kql", "target": "", "duration": 999.0},
    {"name": "opentide-cli", "target": ' "cli_snapshots" (test)', "duration": 240.0},
]
TIMING = f"<script>\nconst UNIT_DATA = {json.dumps(UNITS)};\n</script>"


def test_slow_tests_are_left_out_except_the_kept_snapshots() -> None:
    seconds = weights.test_seconds(JUNIT)
    # 16 s over 8 threads, but no shorter than the longest test.
    assert seconds["opentide-kql"] == 8
    # The generated snapshot cases stay in the pull request's run.
    assert seconds["opentide-cli"] == 60


def test_only_test_targets_count_on_four_cores() -> None:
    assert weights.compile_seconds(TIMING) == {"opentide-kql": 60.0, "opentide-cli": 60.0}


def test_a_weight_is_compile_and_tests_in_minutes() -> None:
    assert weights.weights(JUNIT, TIMING) == {"opentide-cli": 2.0, "opentide-kql": 1.13}


def test_a_report_without_unit_data_is_refused() -> None:
    with pytest.raises(SystemExit):
        weights.compile_seconds("<html></html>")


def test_main_prints_the_weights(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    (tmp_path / "junit.xml").write_text(JUNIT, encoding="utf-8")
    (tmp_path / "timing.html").write_text(TIMING, encoding="utf-8")
    assert weights.main([str(tmp_path / "junit.xml"), str(tmp_path / "timing.html")]) == 0
    assert json.loads(capsys.readouterr().out)["minutes"]["opentide-cli"] == 2.0


def test_the_committed_weights_cover_the_heaviest_crates() -> None:
    committed = json.loads(
        (Path(__file__).resolve().parents[2] / "scripts" / "ci" / "shard-weights.json").read_text(
            encoding="utf-8"
        )
    )["minutes"]
    assert {"opentide-cli", "opentide-fuzz"} <= set(committed)
    assert all(minutes >= 0 for minutes in committed.values())
