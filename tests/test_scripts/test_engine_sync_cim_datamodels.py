"""The documentation-typed data models of scripts/engine/sync_cim_datamodels.py (DOC_MODELS).

The pure parts (rows from a DOC_MODELS table, the name-only `models` list, the
rendered TOML) run here without a pytest-splunk-addon checkout.
"""

from __future__ import annotations

import importlib.util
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


def fake(complete: bool = True) -> dict:
    return {
        "model": "Fake_Model",
        "source": "typed from the Splunk Enterprise Security manual, Fake page",
        "complete": complete,
        "datasets": [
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
        ],
    }


def test_doc_models_ships_empty(sync: ModuleType) -> None:
    assert sync.DOC_MODELS == []
    assert sync.open_model_names(sync.DOC_MODELS) == sync.OPEN_MODEL_NAMES


def test_rows_of_a_fake_model(sync: ModuleType) -> None:
    rows = sync.doc_rows([fake()], set())
    source = "typed from the Splunk Enterprise Security manual, Fake page"
    assert rows == [
        {
            "name": "Fake_Model.Alpha",
            "model": "Fake_Model",
            "prefix": "Alpha",
            "lineage": "Alpha",
            "docs": "Alpha dataset of the Fake_Model data model.",
            "complete": True,
            "fields": ["a1"],
            "values": {},
            "tags": ["alpha"],
            "citation": PAGE,
            "source": source,
        },
        {
            "name": "Fake_Model.Beta",
            "model": "Fake_Model",
            "prefix": "Alpha",
            "lineage": "Alpha.Beta",
            "docs": "Beta dataset of the Fake_Model data model.",
            "complete": True,
            "fields": [],
            "values": {},
            "tags": [],
            "citation": PAGE + "#gamma",
        },
        {
            "name": "Fake_Model.Gamma",
            "model": "Fake_Model",
            "prefix": "Alpha",
            "lineage": "Alpha.Beta.Gamma",
            "docs": "Gamma, documented.",
            "complete": True,
            "fields": ["g1", "g2"],
            "values": {"g1": ["x", "y"]},
            "tags": [],
            "citation": PAGE + "#gamma",
        },
        {
            "name": "Fake_Model.Zed",
            "model": "Fake_Model",
            "prefix": "Zed",
            "lineage": "Zed",
            "docs": "Zed dataset of the Fake_Model data model.",
            "complete": True,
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
    rows = sync.doc_rows([fake(complete=False)], set())
    assert [r["complete"] for r in rows] == [False, False, False, False]


def test_explicit_dataset_wins_over_an_implied_one(sync: ModuleType) -> None:
    model = fake()
    model["datasets"].append({"lineage": "Alpha.Beta", "fields": ["b1"], "citation": PAGE + "#b"})
    beta = [r for r in sync.doc_rows([model], set()) if r["lineage"] == "Alpha.Beta"]
    assert len(beta) == 1
    assert beta[0]["fields"] == ["b1"]
    assert beta[0]["citation"] == PAGE + "#b"


def test_only_the_first_row_of_a_model_carries_the_source(sync: ModuleType) -> None:
    second = {**fake(), "model": "Second", "source": "other source"}
    rows = sync.doc_rows([fake(), second], set())
    assert [(r["model"], r.get("source")) for r in rows if "source" in r] == [
        ("Fake_Model", "typed from the Splunk Enterprise Security manual, Fake page"),
        ("Second", "other source"),
    ]


def test_models_list_drops_typed_models_in_order(sync: ModuleType) -> None:
    typed = [
        {**fake(), "model": "Splunk_Audit"},
        {**fake(), "model": "Domain_Analysis"},
    ]
    assert sync.open_model_names(typed) == [
        "Assets_And_Identities",
        "Identity_Management",
        "Incident_Management",
        "Splunk_CIM_Validation",
        "Threat_Intelligence",
        "UEBA",
    ]


def test_models_list_keeps_a_model_with_no_datasets(sync: ModuleType) -> None:
    empty = {**fake(), "model": "UEBA", "datasets": []}
    assert sync.open_model_names([empty]) == sync.OPEN_MODEL_NAMES


def test_models_list_ignores_a_model_that_is_not_name_only(sync: ModuleType) -> None:
    assert sync.open_model_names([fake()]) == sync.OPEN_MODEL_NAMES


def test_render_without_doc_models_has_no_second_source(sync: ModuleType) -> None:
    text = sync.render([], "src")
    assert "typed by hand" not in text
    assert text == text.rstrip("\n") + "\n"
    assert text.splitlines()[-1] == "models = " + sync.toml_list(sync.OPEN_MODEL_NAMES)


def test_render_records_provenance_per_model(sync: ModuleType) -> None:
    typed = [{**fake(), "model": "UEBA"}]
    rows = sync.doc_rows(typed, set())
    text = sync.render(rows, "src", sync.open_model_names(typed))
    lines = text.splitlines()
    comment = "# UEBA: typed from the Splunk Enterprise Security manual, Fake page"
    assert lines.count(comment) == 1
    assert lines[lines.index(comment) + 1] == "[[datamodels]]"
    assert lines[lines.index(comment) + 2] == 'name = "UEBA.Alpha"'
    assert "# A `# <Model>: <source>` comment marks a model typed by hand from Splunk's" in lines
    parsed = tomllib.loads(text)
    assert parsed["models"] == [
        "Assets_And_Identities",
        "Domain_Analysis",
        "Identity_Management",
        "Incident_Management",
        "Splunk_Audit",
        "Splunk_CIM_Validation",
        "Threat_Intelligence",
    ]
    assert [d["name"] for d in parsed["datamodels"]] == [
        "UEBA.Alpha",
        "UEBA.Beta",
        "UEBA.Gamma",
        "UEBA.Zed",
    ]
    assert parsed["datamodels"][2]["values"] == {"g1": ["x", "y"]}
    assert parsed["datamodels"][3]["tags"] == ["zed", "tag2"]


def test_error_model_also_from_another_source(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: Fake_Model is also a pytest-splunk-addon"):
        sync.doc_rows([fake()], {"Fake_Model"})


def test_error_model_listed_twice(sync: ModuleType) -> None:
    with pytest.raises(SystemExit, match="DOC_MODELS: Fake_Model is listed twice"):
        sync.doc_rows([fake(), fake()], set())


def test_error_empty_source(sync: ModuleType) -> None:
    for source in ("", "   "):
        with pytest.raises(SystemExit, match="DOC_MODELS: Fake_Model has an empty source"):
            sync.doc_rows([{**fake(), "source": source}], set())


def test_error_duplicate_lineage(sync: ModuleType) -> None:
    model = fake()
    model["datasets"].append({"lineage": "Zed", "fields": [], "citation": PAGE})
    with pytest.raises(SystemExit, match=r"DOC_MODELS: Fake_Model lists Zed twice"):
        sync.doc_rows([model], set())


def test_error_tags_on_a_non_root(sync: ModuleType) -> None:
    model = fake()
    model["datasets"][0]["tags"] = ["nope"]
    with pytest.raises(
        SystemExit,
        match=r"DOC_MODELS: Fake_Model.Alpha.Beta.Gamma has tags but is not a root dataset",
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
        with pytest.raises(SystemExit, match=r"DOC_MODELS: Fake_Model.Zed has no citation"):
            sync.doc_rows([model], set())
