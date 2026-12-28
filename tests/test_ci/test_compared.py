"""scripts/ci/compared.py and minimums.toml: a check that compared too little fails (#4762).

Every oracle ci-oracle.sh can run, and every oracle script a workflow runs, states how much it
compared; minimums.toml holds the least of each, and every entry is used.
"""

from __future__ import annotations

import ast
import importlib.util
import re
import subprocess
import sys
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
ORACLES = ROOT / "scripts" / "engine" / "oracles"
COMPARED = ROOT / "scripts" / "ci" / "compared.py"
CI_ORACLE = (ROOT / "scripts" / "engine" / "ci-oracle.sh").read_text(encoding="utf-8")


def load(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


compared = load("compared_under_test", COMPARED)
oracle = load("oracle_under_test", ORACLES / "oracle.py")
short = load("short_under_test", ORACLES / "short.py")


def minimums_file(tmp_path: Path) -> Path:
    path = tmp_path / "minimums.toml"
    path.write_text('"oracle.x" = 10 # 12\n', encoding="utf-8")
    return path


def test_a_count_at_its_minimum_passes_and_is_stated(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    compared.compared("oracle.x", 10, minimums_file(tmp_path))
    assert capsys.readouterr().out == "compared oracle.x: 10 (minimum 10)\n"


@pytest.mark.parametrize(("check", "count"), [("oracle.x", 9), ("oracle.x", 0), ("unknown", 99)])
def test_too_few_or_no_entry_fails(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], check: str, count: int
) -> None:
    with pytest.raises(SystemExit) as failed:
        compared.compared(check, count, minimums_file(tmp_path))
    assert failed.value.code == 1
    assert "::error::" in capsys.readouterr().out


def test_the_command_exits_as_the_call_does() -> None:
    def run(count: str) -> int:
        command = [sys.executable, str(COMPARED), "oracle.kql", count]
        return subprocess.run(command, capture_output=True, check=False).returncode

    assert run("100000") == 0
    assert run("1") == 1


def languages() -> set[str]:
    """Every oracle ci-oracle.sh can run: its case labels."""
    body = CI_ORACLE.split('case "$language" in', 1)[1].split("esac", 1)[0]
    labels = re.findall(r"^ {4}([a-z_| ]+)\)", body, re.MULTILINE)
    return {name.strip() for label in labels for name in label.split("|")}


def scripts() -> set[Path]:
    """The oracle scripts that compare: those a workflow or ci-oracle.sh runs, and the two run
    by hand."""
    ran = CI_ORACLE + "".join(
        path.read_text(encoding="utf-8") for path in (ROOT / ".github/workflows").glob("*.yml")
    )
    named = set(
        re.findall(r"(?:python3?\s+|\$root/)\"?(?:\$root/)?(scripts/engine/oracles/\S+?\.py)", ran)
    )
    by_hand = {"graylog/probes.py", "elasticsearch/kql_verdicts.py"}
    return {ROOT / name for name in named} | {ORACLES / name for name in by_hand}


def calls(path: Path) -> list[ast.Call]:
    """The calls of `compared` in *path*: code, so not one in a comment or a string."""
    return [
        node
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8")))
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "compared"
    ]


def literal_checks(path: Path) -> set[str]:
    first = [call.args[0] for call in calls(path)]
    return {a.value for a in first if isinstance(a, ast.Constant) and isinstance(a.value, str)}


def test_every_oracle_of_ci_oracle_has_a_minimum_and_states_its_count() -> None:
    found = languages()
    assert {"kql", "spl", "lucene", "regexp", "carbon_black"} <= found
    for language in found - {"regexp"}:
        assert language in oracle.REFERENCE, f"{language}: not oracle.py's"
        assert f"oracle.{language}" in compared.minimums(), language
    assert "count_compared(language, queries, reference)" in (ORACLES / "oracle.py").read_text(
        encoding="utf-8"
    )
    assert literal_checks(ORACLES / "elastic" / "regexp.py") == {"oracle.regexp"}


def test_spl_counts_the_refusals_that_its_probes_are_held_to() -> None:
    probes = ROOT / "crates" / "opentide-spl" / "tests" / "oracle_probes.rs"
    held = re.findall(r"codes::(SPL_\w+),", probes.read_text(encoding="utf-8"))
    assert {code.lower() for code in held} == oracle.REJECT["spl"]


def test_every_oracle_script_a_workflow_runs_states_its_count() -> None:
    found = scripts()
    assert len(found) >= 10, found
    for script in found:
        assert calls(script), script.name


def test_every_entry_is_used_and_every_check_has_one() -> None:
    used = {name for language in oracle.REFERENCE for name in oracle.sources(language)}
    used |= {f"oracle.{language}.short" for language in short.LANGUAGES}
    for script in scripts():
        used |= literal_checks(script)
    # The lowerings' Rust tests name theirs for the language of their file.
    lowerings = ROOT / "crates" / "opentide-lower" / "tests" / "languages"
    used |= {
        f"lower.elastic.{path.stem}"
        for path in lowerings.glob("*.rs")
        if path.stem != "main" and "elastic_rules(" in path.read_text(encoding="utf-8")
    }
    assert used == set(compared.minimums())
    assert all(minimum > 0 for minimum in compared.minimums().values())


def queries(*ids: str) -> list:
    return [oracle.Query(ident, "q", False) for ident in ids]


def test_each_source_of_a_language_is_held_apart(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    said: list[tuple[str, int]] = []
    monkeypatch.setattr(oracle, "compared", lambda check, count: said.append((check, count)))
    monkeypatch.setenv("OPENTIDE_DETECTION_RULES", "d")
    monkeypatch.delenv("OPENTIDE_SIGMA_RULES", raising=False)
    found = queries("crates/a", "detection-rules:b", "detection-rules:c", "crates/silent")
    # A query the reference gave no verdict on was not compared.
    reference = {q.id: [] for q in found[:3]}
    oracle.count_compared("esql", found, reference)
    assert said == [("oracle.esql", 1), ("oracle.esql.detection-rules", 2)]


def test_rules_that_are_not_toml_are_skipped_only_to_a_stated_few(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    rules = tmp_path / "rules"
    rules.mkdir()
    (rules / "good.toml").write_text(
        '[rule]\ntype = "eql"\nquery = "any where true"\n', encoding="utf-8"
    )
    for n in range(oracle.UNPARSED_RULES_ALLOWED):
        (rules / f"bad{n}.toml").write_text("not = [toml", encoding="utf-8")
    monkeypatch.setenv("OPENTIDE_DETECTION_RULES", str(tmp_path))
    assert len(oracle.detection_rules("eql")) == 1
    (rules / "one-more.toml").write_text("not = [toml", encoding="utf-8")
    with pytest.raises(SystemExit, match="not TOML this can read"):
        oracle.detection_rules("eql")
