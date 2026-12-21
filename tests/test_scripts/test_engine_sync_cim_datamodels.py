"""The documentation-typed data models of scripts/engine/sync_cim_datamodels.py (DOC_MODELS).

The pure parts (rows from a DOC_MODELS table, the name-only `models` list, the
rendered TOML) run here without a pytest-splunk-addon checkout.
"""

from __future__ import annotations

import importlib.util
import re
import tomllib
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "engine" / "sync_cim_datamodels.py"

PAGE = "https://docs.splunk.com/Documentation/ES/latest/User/Fake"


@pytest.fixture(scope="module")
def sync() -> ModuleType:
    spec = importlib.util.spec_from_file_location("sync_cim_datamodels", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


MODEL = "UEBA"  # a name-only model of OPEN_MODEL_NAMES: DOC_MODELS may only type those
SOURCE = "typed from the Splunk Enterprise Security manual, Fake page"


def fake(complete: bool = True, model: str = MODEL) -> dict:
    """Alpha > Beta > Gamma and Zed. Beta is listed when `complete`, else implied."""
    datasets = [
        {
            "lineage": "Alpha.Beta.Gamma",
            "fields": ["g1", "g2"],
            "citation": PAGE + "#gamma",
            "values": {"g1": ["x", "y"]},
            "docs": "Gamma, documented.",
        },
        {
            "lineage": "Zed",
            "fields": ["z1"],
            "tags": ["zed", "tag2"],
            "citation": PAGE + "#zed",
        },
        {"lineage": "Alpha", "fields": ["a1"], "tags": ["alpha"], "citation": PAGE},
    ]
    if complete:
        datasets.append({"lineage": "Alpha.Beta", "fields": ["b1"], "citation": PAGE + "#beta"})
    return {"model": model, "source": SOURCE, "complete": complete, "datasets": datasets}


def one(lineage: str, **extra: object) -> dict:
    """A model with a single dataset, for the rejection tests."""
    dataset = {"lineage": lineage, "fields": ["f"], "citation": PAGE, **extra}
    return {"model": MODEL, "source": SOURCE, "complete": False, "datasets": [dataset]}


def test_doc_models_pins_the_three_typed_models(sync: ModuleType) -> None:
    assert [
        (m["model"], m["complete"], [d["lineage"] for d in m["datasets"]]) for m in sync.DOC_MODELS
    ] == [
        (
            "Splunk_Audit",
            True,
            [
                "Datamodel_Acceleration",
                "Modular_Actions",
                "Modular_Actions.Modular_Action_Invocations",
                "Scheduler_Activity",
                "Search_Activity",
                "View_Activity",
                "Web_Service_Errors",
            ],
        ),
        ("Assets_And_Identities", False, ["All_Assets", "All_Identities"]),
        ("Incident_Management", False, ["Notable_Events"]),
    ]
    assert sync.open_model_names(sync.DOC_MODELS) == [
        "Domain_Analysis",
        "Identity_Management",
        "Splunk_CIM_Validation",
        "Threat_Intelligence",
        "UEBA",
    ]


def test_rows_of_a_fake_model(sync: ModuleType) -> None:
    rows = sync.doc_rows([fake(complete=False)], set())
    assert rows == [
        {
            "name": "UEBA.Alpha",
            "model": "UEBA",
            "prefix": "Alpha",
            "lineage": "Alpha",
            "docs": "Alpha dataset of the UEBA data model.",
            "complete": False,
            "fields": ["a1"],
            "values": {},
            "tags": ["alpha"],
            "citation": PAGE,
            "source": SOURCE,
        },
        {
            "name": "UEBA.Beta",
            "model": "UEBA",
            "prefix": "Alpha",
            "lineage": "Alpha.Beta",
            "docs": "Beta dataset of the UEBA data model.",
            "complete": False,
            "fields": [],
            "values": {},
            "tags": [],
            "citation": PAGE + "#gamma",
        },
        {
            "name": "UEBA.Gamma",
            "model": "UEBA",
            "prefix": "Alpha",
            "lineage": "Alpha.Beta.Gamma",
            "docs": "Gamma, documented.",
            "complete": False,
            "fields": ["g1", "g2"],
            "values": {"g1": ["x", "y"]},
            "tags": [],
            "citation": PAGE + "#gamma",
        },
        {
            "name": "UEBA.Zed",
            "model": "UEBA",
            "prefix": "Zed",
            "lineage": "Zed",
            "docs": "Zed dataset of the UEBA data model.",
            "complete": False,
            "fields": ["z1"],
            "values": {},
            "tags": ["zed", "tag2"],
            "citation": PAGE + "#zed",
        },
    ]


def test_fields_are_kept_as_typed(sync: ModuleType) -> None:
    rows = sync.doc_rows([fake()], set())
    assert rows[0]["fields"] == ["a1"]  # no tag, no base fields, no asset enrichment


def test_complete_applies_to_every_dataset(sync: ModuleType) -> None:
    assert [r["complete"] for r in sync.doc_rows([fake(complete=True)], set())] == [True] * 4
    assert [r["complete"] for r in sync.doc_rows([fake(complete=False)], set())] == [False] * 4


def test_explicit_dataset_wins_over_an_implied_one(sync: ModuleType) -> None:
    model = fake(complete=False)
    model["datasets"].append({"lineage": "Alpha.Beta", "fields": ["b1"], "citation": PAGE + "#b"})
    beta = [r for r in sync.doc_rows([model], set()) if r["lineage"] == "Alpha.Beta"]
    assert len(beta) == 1
    assert beta[0]["fields"] == ["b1"]
    assert beta[0]["citation"] == PAGE + "#b"


def lineages(sync: ModuleType, datasets: list[str]) -> list[str]:
    model = {
        "model": MODEL,
        "source": SOURCE,
        "complete": False,
        "datasets": [{"lineage": d, "fields": [], "citation": PAGE} for d in datasets],
    }
    return [r["lineage"] for r in sync.doc_rows([model], set())]


def test_rows_sort_by_root_then_depth_then_lineage(sync: ModuleType) -> None:
    # Listed in an order no single key term reproduces. Per root: depth, then
    # lexical. A.BB (depth 1) precedes A.B.C (depth 2) though "A.B.C" < "A.BB";
    # A.B < A.BB < A.Z although A.Z is listed first; root A precedes root Q
    # although Q is listed first and has depth 0 like A.
    order = lineages(sync, ["Q", "A.Z", "A.BB", "A.B.C"])
    assert order == ["A", "A.B", "A.BB", "A.Z", "A.B.C", "Q"]


def test_root_term_of_the_sort_key(sync: ModuleType) -> None:
    # Without the root term the key is (depth, lineage): Q.R would precede A.B.C.
    assert lineages(sync, ["Q.R", "A.B.C"]) == ["A", "A.B", "A.B.C", "Q", "Q.R"]


def test_depth_term_of_the_sort_key(sync: ModuleType) -> None:
    # Without the depth term the key is (root, lineage): A.B.C would precede A.BB.
    assert lineages(sync, ["A.B.C", "A.BB"]) == ["A", "A.B", "A.BB", "A.B.C"]


def test_lineage_term_of_the_sort_key(sync: ModuleType) -> None:
    # Without the lineage term siblings keep their listed order.
    assert lineages(sync, ["A.Z", "A.M", "A.B"]) == ["A", "A.B", "A.M", "A.Z"]


def test_only_the_first_row_of_a_model_carries_the_source(sync: ModuleType) -> None:
    second = {**fake(model="Threat_Intelligence"), "source": "other source"}
    rows = sync.doc_rows([fake(), second], set())
    assert [(r["model"], r.get("source")) for r in rows if "source" in r] == [
        ("UEBA", SOURCE),
        ("Threat_Intelligence", "other source"),
    ]


def test_models_list_drops_typed_models_in_order(sync: ModuleType) -> None:
    typed = [fake(model="Splunk_Audit"), fake(model="Domain_Analysis")]
    assert sync.open_model_names(typed) == [
        "Assets_And_Identities",
        "Identity_Management",
        "Incident_Management",
        "Splunk_CIM_Validation",
        "Threat_Intelligence",
        "UEBA",
    ]


def test_models_list_drops_a_model_by_casefold(sync: ModuleType) -> None:
    names = sync.open_model_names([fake(model="ueba")])
    assert "UEBA" not in names
    assert len(names) == len(sync.OPEN_MODEL_NAMES) - 1


def test_models_list_keeps_a_model_with_no_datasets(sync: ModuleType) -> None:
    empty = {**fake(), "datasets": []}
    assert sync.open_model_names([empty]) == sync.OPEN_MODEL_NAMES


def test_render_without_doc_models_has_no_second_source(sync: ModuleType) -> None:
    text = sync.render([], "src", sync.OPEN_MODEL_NAMES)
    assert "typed by hand" not in text
    assert text == text.rstrip("\n") + "\n"
    assert text.splitlines()[-1] == "models = " + sync.toml_list(sync.OPEN_MODEL_NAMES)


def test_render_records_provenance_per_model(sync: ModuleType) -> None:
    typed = [fake(), {**fake(model="Threat_Intelligence"), "source": "other source"}]
    rows = sync.doc_rows(typed, set())
    text = sync.render(rows, "src", sync.open_model_names(typed))
    lines = text.splitlines()
    for model, source in (("UEBA", SOURCE), ("Threat_Intelligence", "other source")):
        comment = f"# {model}: {source}"
        assert lines.count(comment) == 1
        assert lines[lines.index(comment) + 1] == "[[datamodels]]"
        assert lines[lines.index(comment) + 2] == f'name = "{model}.Alpha"'
    assert "# A `# <Model>: <source>` comment marks a model typed by hand from Splunk's" in lines
    parsed = tomllib.loads(text)
    assert parsed["models"] == [
        "Assets_And_Identities",
        "Domain_Analysis",
        "Identity_Management",
        "Incident_Management",
        "Splunk_Audit",
        "Splunk_CIM_Validation",
    ]
    names = [d["name"] for d in parsed["datamodels"]]
    assert names == [
        f"{m}.{n}"
        for m in ("UEBA", "Threat_Intelligence")
        for n in ("Alpha", "Beta", "Gamma", "Zed")
    ]
    gamma = parsed["datamodels"][2]
    assert gamma["values"] == {"g1": ["x", "y"]}
    assert gamma["complete"] is True
    assert parsed["datamodels"][3]["tags"] == ["zed", "tag2"]
    assert [d.get("source") for d in parsed["datamodels"]] == [None] * 8  # comments, not keys


def test_check_strip_drops_only_the_commit_line(sync: ModuleType) -> None:
    typed = [fake()]
    rows = sync.doc_rows(typed, set())
    names = sync.open_model_names(typed)
    a = sync.render(rows, "splunk/pytest-splunk-addon@aaaa", names)
    b = sync.render(rows, "splunk/pytest-splunk-addon@bbbb", names)
    assert a != b
    assert sync.strip_commit_line(a) == sync.strip_commit_line(b)
    stripped = sync.strip_commit_line(a)
    assert "splunk/pytest-splunk-addon@aaaa" not in stripped
    assert f"# UEBA: {SOURCE}" in stripped
    assert 'name = "UEBA.Gamma"' in stripped
    # A changed row or a changed model comment is still a difference.
    edited = [fake()]
    edited[0]["datasets"][0]["fields"] = ["g1", "g2", "g3"]
    c = sync.render(sync.doc_rows(edited, set()), "splunk/pytest-splunk-addon@aaaa", names)
    assert sync.strip_commit_line(c) != stripped
    moved = [{**fake(), "source": "another page"}]
    d = sync.render(sync.doc_rows(moved, set()), "splunk/pytest-splunk-addon@aaaa", names)
    assert sync.strip_commit_line(d) != stripped


def test_error_model_also_from_another_source(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: UEBA is also a pytest-splunk-addon"):
        sync.doc_rows([fake()], {"UEBA"})


def test_error_model_also_from_another_source_by_casefold(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: UEBA is also a pytest-splunk-addon"):
        sync.doc_rows([fake()], {"ueba"})
    with pytest.raises(SystemExit, match="DOC_MODELS: UEBA is also a pytest-splunk-addon"):
        sync.doc_rows([fake()], {"UEBA".swapcase()})


def test_error_model_listed_twice(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: UEBA is listed twice"):
        sync.doc_rows([fake(), fake()], set())


def test_error_model_listed_twice_by_casefold(sync: ModuleType) -> None:
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: ueba is listed twice \(model names compare case-insensitively\)",
    ):
        sync.doc_rows([fake(), fake(model="ueba")], set())


def test_error_model_not_name_only(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: Fake_Model is not in OPEN_MODEL_NAMES"):
        sync.doc_rows([fake(model="Fake_Model")], set())


def test_a_model_name_matches_open_model_names_by_casefold(sync: ModuleType) -> None:
    assert len(sync.doc_rows([fake(model="ueba")], set())) == 4


@pytest.mark.parametrize("model", ["", "Has.Dot", "Has Space", "Üeba", "UEBA\n"])
def test_error_model_name_shape(sync: ModuleType, model: str) -> None:
    with pytest.raises(
        SystemExit, match=r"DOC_MODELS: model name .* must match \^\[A-Za-z0-9_\]\+\$"
    ):
        sync.doc_rows([fake(model=model)], set())


def test_error_empty_source(sync: ModuleType) -> None:
    for source in ("", "   "):
        with pytest.raises(SystemExit, match="DOC_MODELS: UEBA has an empty source"):
            sync.doc_rows([{**fake(), "source": source}], set())


CONTROLS = ["\n", "\r", "\x00", "\x1f", "\x7f", "\t"]


@pytest.mark.parametrize("char", CONTROLS)
def test_error_control_character_in_source(sync: ModuleType, char: str) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: UEBA source has a control character"):
        sync.doc_rows([{**fake(), "source": f"page{char}name"}], set())


@pytest.mark.parametrize("char", CONTROLS)
def test_error_control_character_in_docs(sync: ModuleType, char: str) -> None:
    with pytest.raises(SystemExit, match=r"DOC_MODELS: UEBA.Alpha docs has a control character"):
        sync.doc_rows([one("Alpha", docs=f"one{char}two")], set())


def test_printable_edges_are_not_control_characters(sync: ModuleType) -> None:
    # U+0020 and U+007E bracket the allowed range; non-ASCII text is fine.
    model = {**one("Alpha", docs=" ~ é"), "source": " ~ é"}
    assert sync.doc_rows([model], set())[0]["docs"] == " ~ é"


def test_error_no_datasets(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: UEBA has no datasets"):
        sync.doc_rows([{**fake(), "datasets": []}], set())


def test_error_duplicate_lineage(sync: ModuleType) -> None:
    model = fake()
    model["datasets"].append({"lineage": "Zed", "fields": [], "citation": PAGE})
    with pytest.raises(SystemExit, match=r"DOC_MODELS: UEBA lists Zed twice"):
        sync.doc_rows([model], set())


@pytest.mark.parametrize("lineage", ["", ".A", "A.", "A..B", "A.B-C", "A.B C", "A\u00e9"])
def test_error_lineage_segment_shape(sync: ModuleType, lineage: str) -> None:
    message = (
        rf"DOC_MODELS: UEBA lineage {re.escape(repr(lineage))} has a segment "
        r"that does not match \[A-Za-z0-9_\]\+"
    )
    with pytest.raises(SystemExit, match=message):
        sync.doc_rows([one(lineage)], set())


def test_error_same_object_name_in_two_lineages(sync: ModuleType) -> None:
    model = one("Alpha.Dup")
    model["datasets"].append({"lineage": "Zed.dup", "fields": [], "citation": PAGE})
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: UEBA has two datasets named dup \(Alpha.Dup and Zed.dup\)",
    ):
        sync.doc_rows([model], set())


def test_error_same_object_name_with_an_implied_ancestor(sync: ModuleType) -> None:
    model = one("Alpha.Beta.Gamma")
    model["datasets"].append({"lineage": "Beta", "fields": [], "citation": PAGE})
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: UEBA has two datasets named Beta \(Beta and Alpha.Beta\)",
    ):
        sync.doc_rows([model], set())


def test_error_tags_on_a_non_root(sync: ModuleType) -> None:
    model = fake()
    model["datasets"][0]["tags"] = ["nope"]
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: UEBA.Alpha.Beta.Gamma has tags but is not a root dataset",
    ):
        sync.doc_rows([model], set())


def test_empty_tags_on_a_non_root_are_fine(sync: ModuleType) -> None:
    model = fake()
    model["datasets"][0]["tags"] = []
    assert len(sync.doc_rows([model], set())) == 4


def test_error_missing_citation(sync: ModuleType) -> None:
    for citation in ("", "  "):
        model = fake()
        model["datasets"][1]["citation"] = citation
        with pytest.raises(SystemExit, match=r"DOC_MODELS: UEBA.Zed has no citation"):
            sync.doc_rows([model], set())


def test_error_values_key_not_in_fields(sync: ModuleType) -> None:
    model = one("Alpha", values={"other": ["x"]})
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: UEBA.Alpha has values for other, which is not in its fields",
    ):
        sync.doc_rows([model], set())


def test_error_field_listed_twice(sync: ModuleType) -> None:
    model = one("Alpha", fields=["a", "b", "a"])
    with pytest.raises(SystemExit, match=r"DOC_MODELS: UEBA.Alpha lists field a twice"):
        sync.doc_rows([model], set())


def test_error_complete_model_with_an_unlisted_ancestor(sync: ModuleType) -> None:
    model = fake(complete=False)
    model["complete"] = True
    with pytest.raises(
        SystemExit,
        match=(
            r"DOC_MODELS: UEBA is complete but Alpha.Beta.Gamma implies Alpha.Beta, "
            r"which is not listed"
        ),
    ):
        sync.doc_rows([model], set())


def test_error_complete_model_with_an_unlisted_root(sync: ModuleType) -> None:
    model = {**one("Alpha.Beta"), "complete": True}
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: UEBA is complete but Alpha.Beta implies Alpha, which is not listed",
    ):
        sync.doc_rows([model], set())


def test_a_complete_model_with_every_ancestor_listed_is_fine(sync: ModuleType) -> None:
    assert len(sync.doc_rows([fake(complete=True)], set())) == 4
