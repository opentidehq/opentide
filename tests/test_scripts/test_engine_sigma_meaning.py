"""The causes of scripts/engine/oracles/sigma/meaning.py: what explains a difference, and the list.

The comparison itself needs pySigma, which the suite does not install: oracle.yml runs it.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest

SIGMA = Path(__file__).resolve().parents[2] / "scripts/engine/oracles/sigma"
SPEC = importlib.util.spec_from_file_location("sigma_meaning_repairs", SIGMA / "repairs.py")
assert SPEC is not None and SPEC.loader is not None
repairs = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(repairs)


def test_an_empty_text_of_like_is_also_asked_for_with_the_colon() -> None:
    assert repairs.empty_like('any where a like~ ("-", "")') == (
        'any where (a like~ ("-", "") or a : "")'
    )
    assert repairs.empty_like('any where a like~ ("-", "x")') == 'any where a like~ ("-", "x")'


def test_two_fields_are_compared_without_letter_case() -> None:
    assert repairs.cased_fields("where `a`==`b.c` and CONTAINS(`a`,`b`)") == (
        "where to_lower(`a`)==to_lower(`b.c`) and CONTAINS(to_lower(`a`), to_lower(`b`))"
    )


def test_a_number_is_a_text_where_its_field_is_compared_with_one() -> None:
    query = 'where `a1`==777 or to_lower(`a1`)=="u+s" or `b`==7'
    assert repairs.one_type(query) == 'where `a1`=="777" or to_lower(`a1`)=="u+s" or `b`==7'
    assert repairs.one_type('where `s` in (401, 200) or `s` like "*2*"') == (
        'where `s` in ("401", "200") or `s` like "*2*"'
    )


def test_events_have_the_types_that_the_query_compares_with() -> None:
    types = repairs.types_of([("port", [80, "80"]), ("on", [True]), ("name", ["x"])])
    events = [{"port": "80", "on": "TRUE", "name": 7, "other": "1"}]
    assert repairs.typed(types, events) == [{"port": 80, "on": True, "name": "7", "other": "1"}]


def test_the_list_names_only_repairs_that_are_there() -> None:
    listed = repairs.read_list(SIGMA / "meaning.toml")
    assert set(listed) == {"eql", "esql"}


@pytest.mark.parametrize(
    "entry",
    [
        'id = "no-such-repair"\nbackend = "eql"\nreason = "r"',
        'id = "typed"\nbackend = "eql"\nreason = ""',
        'id = "typed"\nbackend = "eql"',
    ],
)
def test_an_entry_without_a_repair_or_a_reason_is_refused(tmp_path: Path, entry: str) -> None:
    path = tmp_path / "meaning.toml"
    path.write_text(f"[[difference]]\n{entry}\n", encoding="utf-8")
    with pytest.raises(ValueError, match=r"meaning\.toml"):
        repairs.read_list(path)


def test_an_entry_that_explains_nothing_is_reported() -> None:
    listed = {"eql": ["typed", "empty-like"]}
    assert repairs.unused(listed, {("eql", "typed")}) == ["empty-like of eql"]
