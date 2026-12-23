"""HarfangLab 6.3's overlay in scripts/engine/sync_sigma_catalog.py (#4197 to #4200).

The overlay's reader and its merge into coretide's catalogue are pure: they run here on a small
catalogue, without coretide or SigmaHQ checkouts, and the committed overlay is checked against the
committed `harfanglab.toml` the generator wrote from it.
"""

from __future__ import annotations

import importlib.util
import tomllib
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "engine" / "sync_sigma_catalog.py"
OVERLAY = ROOT / "scripts" / "engine" / "harfanglab_sigma_6_3.toml"
CATALOG = ROOT / "data" / "catalogs" / "sigma" / "harfanglab.toml"


@pytest.fixture(scope="module")
def sync() -> ModuleType:
    pytest.importorskip("yaml")
    spec = importlib.util.spec_from_file_location("sync_sigma_catalog", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def coretide() -> dict:
    """Two products, three categories (one with no field list), two modifiers."""
    return {
        "products": ["windows", "linux"],
        "categories": {"windows": ["process_creation", "dns_query"], "linux": ["process_creation"]},
        "fields": {
            ("windows", "process_creation"): [("Image", "image")],
            ("linux", "process_creation"): [("Image", "image")],
        },
        "modifiers": [("contains", "c")],
    }


def overlay(**tables: list[dict]) -> dict[str, list[dict]]:
    base: dict[str, list[dict]] = {
        "categories": [],
        "fields": [],
        "category_fields": [],
        "removed_fields": [],
        "field_sets": [],
        "set_fields": [],
        "summaries": [],
        "modifiers": [],
        "refused_modifiers": [],
    }
    base.update(tables)
    return base


def write(tmp_path: Path, text: str) -> Path:
    path = tmp_path / "overlay.toml"
    path.write_text(text, encoding="utf-8")
    return path


def test_categories_and_fields_are_appended_per_product(sync: ModuleType) -> None:
    merged = sync.merge_harfanglab(
        coretide(),
        overlay(
            categories=[
                {"product": "windows", "name": "wmi_event", "summary": "A WMI event."},
                {"product": "linux", "name": "fs", "summary": "S.", "documented": False},
            ],
            fields=[
                {"product": "windows", "category": "wmi_event", "name": "Q", "summary": "q"},
                {
                    "product": "linux",
                    "category": "process_creation",
                    "name": "Stdin",
                    "summary": "i",
                },
            ],
        ),
    )
    assert merged["categories"]["windows"] == [
        ("process_creation", "A process was created.", True),
        ("dns_query", "A DNS name was queried.", True),
        ("wmi_event", "A WMI event.", True),
    ]
    assert merged["categories"]["linux"] == [
        ("process_creation", "A process was created.", True),
        ("fs", "S.", False),
    ]
    assert merged["fields"][("windows", "wmi_event")] == [("Q", "q")]
    assert merged["fields"][("linux", "process_creation")] == [("Image", "image"), ("Stdin", "i")]
    # coretide's own lists are not changed in place.
    assert coretide()["fields"][("linux", "process_creation")] == [("Image", "image")]
    assert merged["modifiers"] == [("contains", "c")]


def test_a_modifier_is_appended_after_coretides(sync: ModuleType) -> None:
    merged = sync.merge_harfanglab(
        coretide(), overlay(modifiers=[{"name": "version", "summary": "v"}])
    )
    assert merged["modifiers"] == [("contains", "c"), ("version", "v")]
    with pytest.raises(sync.SourceChanged, match="modifier contains is already listed"):
        sync.merge_harfanglab(coretide(), overlay(modifiers=[{"name": "contains", "summary": "x"}]))


def test_a_star_attaches_a_family_to_every_category_with_a_field_list(sync: ModuleType) -> None:
    sets = [
        {"name": "agent", "summary": "a", "prefixes": ["Agent"], "categories": ["*"]},
        {"name": "dns", "summary": "d", "categories": ["windows/process_creation"]},
    ]
    merged = sync.merge_harfanglab(coretide(), overlay(field_sets=sets))
    assert merged["attached"] == {
        ("windows", "process_creation"): ["agent", "dns"],
        ("linux", "process_creation"): ["agent"],
    }
    assert ("windows", "dns_query") not in merged["attached"]


def test_a_refused_modifier_leaves_the_list(sync: ModuleType) -> None:
    """A modifier coretide lists that the tenant refuses (#4196) is dropped, in place."""
    listed = coretide()
    listed["modifiers"] = [("contains", "c"), ("windash", "w"), ("re", "r")]
    merged = sync.merge_harfanglab(
        listed, overlay(refused_modifiers=[{"name": "windash", "issue": 4196}])
    )
    assert merged["modifiers"] == [("contains", "c"), ("re", "r")]
    with pytest.raises(sync.SourceChanged, match="refused modifier nosuch is not listed"):
        sync.merge_harfanglab(
            coretide(), overlay(refused_modifiers=[{"name": "nosuch", "issue": 4196}])
        )


def test_removed_listed_and_family_fields_take_their_summaries(sync: ModuleType) -> None:
    merged = sync.merge_harfanglab(
        coretide(),
        overlay(
            removed_fields=[
                {"product": "linux", "category": "process_creation", "name": "Image", "reason": "r"}
            ],
            category_fields=[
                {"product": "windows", "category": "process_creation", "fields": ["Stdin", "Tty"]}
            ],
            field_sets=[
                {
                    "name": "agent",
                    "summary": "a",
                    "categories": ["windows/dns_query", "windows/process_creation"],
                    "fields": ["AgentId", "Tty"],
                }
            ],
            summaries=[
                {"name": "AgentId", "summary": "agent id"},
                {"name": "Stdin", "summary": "input"},
                {"name": "Tty", "summary": "terminal"},
            ],
        ),
    )
    # A removed field is gone from coretide's list.
    assert merged["fields"][("linux", "process_creation")] == []
    assert merged["fields"][("windows", "process_creation")] == [
        ("Image", "image"),
        ("Stdin", "input"),
        ("Tty", "terminal"),
    ]
    # A family with listed members attaches to a pair that has no field of its own.
    assert merged["attached"] == {
        ("windows", "dns_query"): ["agent"],
        ("windows", "process_creation"): ["agent"],
    }
    assert merged["set_fields"] == [
        {"set": "agent", "name": "AgentId", "summary": "agent id"},
        {"set": "agent", "name": "Tty", "summary": "terminal"},
    ]
    assert coretide()["fields"][("linux", "process_creation")] == [("Image", "image")]


@pytest.mark.parametrize(
    ("tables", "message"),
    [
        (
            {"categories": [{"product": "macos", "name": "x", "summary": "x"}]},
            "macos is no HarfangLab product",
        ),
        (
            {"categories": [{"product": "windows", "name": "dns_query", "summary": "x"}]},
            "windows/dns_query is already a category",
        ),
        (
            {
                "fields": [
                    {"product": "linux", "category": "dns_query", "name": "Q", "summary": "q"}
                ]
            },
            "which is no category",
        ),
        (
            {
                "fields": [
                    {
                        "product": "windows",
                        "category": "process_creation",
                        "name": "Image",
                        "summary": "i",
                    }
                ]
            },
            "has Image",
        ),
        (
            {"field_sets": [{"name": "s", "summary": "s", "categories": ["windows/nope"]}]},
            "windows/nope is no category",
        ),
        (
            {"field_sets": [{"name": "s", "summary": "s", "categories": ["windows/dns_query"]}]},
            "windows/dns_query lists no field",
        ),
        (
            {
                "field_sets": [
                    {"name": "s", "summary": "s", "categories": []},
                    {"name": "s", "summary": "t", "categories": []},
                ]
            },
            "named twice",
        ),
        (
            {
                "field_sets": [
                    {"name": "s", "summary": "s", "categories": ["*", "linux/process_creation"]}
                ]
            },
            "s twice on",
        ),
        (
            {"set_fields": [{"set": "nope", "name": "A", "summary": "a"}]},
            "nope is no field set",
        ),
        (
            {
                "removed_fields": [
                    {
                        "product": "windows",
                        "category": "process_creation",
                        "name": "X",
                        "reason": "r",
                    }
                ]
            },
            "removed field X is no field of",
        ),
        (
            {
                "category_fields": [{"product": "linux", "category": "dns_query", "fields": ["Q"]}],
                "summaries": [{"name": "Q", "summary": "q"}],
            },
            "which is no category",
        ),
        (
            {
                "category_fields": [
                    {"product": "windows", "category": "process_creation", "fields": ["Image"]}
                ],
                "summaries": [{"name": "Image", "summary": "i"}],
            },
            "has Image",
        ),
        (
            {"category_fields": [{"product": "windows", "category": "dns_query", "fields": ["Q"]}]},
            "Q of windows/dns_query has no",
        ),
        (
            {
                "field_sets": [{"name": "s", "summary": "s", "categories": [], "fields": ["A"]}],
            },
            "A of s has no",
        ),
        (
            {"summaries": [{"name": "A", "summary": "a"}, {"name": "A", "summary": "b"}]},
            "summary of A twice",
        ),
        (
            {"summaries": [{"name": "A", "summary": "a"}]},
            r"summaries no field uses: \['A'\]",
        ),
        (
            {
                "field_sets": [{"name": "s", "summary": "s", "categories": []}],
                "set_fields": [
                    {"set": "s", "name": "A", "summary": "a"},
                    {"set": "s", "name": "A", "summary": "b"},
                ],
            },
            "lists a member twice",
        ),
    ],
)
def test_an_overlay_that_contradicts_the_catalogue_stops_the_run(
    sync: ModuleType, tables: dict[str, list[dict]], message: str
) -> None:
    with pytest.raises(sync.SourceChanged, match=message):
        sync.merge_harfanglab(coretide(), overlay(**tables))


def test_the_reader_checks_each_tables_keys(sync: ModuleType, tmp_path: Path) -> None:
    read = sync.read_overlay
    empty = read(write(tmp_path, ""))
    assert empty == overlay()
    with pytest.raises(sync.SourceChanged, match=r"unknown tables \['modifierz'\]"):
        read(write(tmp_path, '[[modifierz]]\nname = "x"\n'))
    with pytest.raises(sync.SourceChanged, match="lacks"):
        read(write(tmp_path, '[[categories]]\nproduct = "windows"\nname = "x"\n'))
    with pytest.raises(sync.SourceChanged, match=r"has \['typo'\]"):
        read(
            write(tmp_path, '[[categories]]\nproduct = "w"\nname = "x"\nsummary = "s"\ntypo = 1\n')
        )


def test_the_committed_catalogue_carries_the_committed_overlay(sync: ModuleType) -> None:
    """What `harfanglab.toml` holds of the overlay, without a coretide checkout."""
    extra = sync.read_overlay(OVERLAY)
    catalog = tomllib.loads(CATALOG.read_text(encoding="utf-8"))
    categories = {(c["product"], c["name"]): c for c in catalog["categories"]}
    for row in extra["categories"]:
        written = categories[(row["product"], row["name"])]
        assert written["summary"] == row["summary"]
        assert written.get("documented", True) == row.get("documented", True)
    fields = {(f["product"], f["category"], f["name"]): f["summary"] for f in catalog["fields"]}
    for row in extra["fields"]:
        assert fields[(row["product"], row["category"], row["name"])] == row["summary"]
    assert [(s["name"], s["summary"], s["prefixes"]) for s in catalog["field_sets"]] == [
        (s["name"], s["summary"], s.get("prefixes", [])) for s in extra["field_sets"]
    ]
    written = [(m["name"], m["summary"]) for m in catalog["modifiers"]]
    assert written[-len(extra["modifiers"]) :] == [
        (m["name"], m["summary"]) for m in extra["modifiers"]
    ]
    refused = {m["name"] for m in extra["refused_modifiers"]}
    assert refused, "the overlay refuses the modifiers of #4196"
    assert refused.isdisjoint(m["name"] for m in catalog["modifiers"])
    # Each category names exactly the families whose `categories` name it, in overlay order.
    for key, category in categories.items():
        pair = "/".join(key)
        expected = [s["name"] for s in extra["field_sets"] if pair in s["categories"]]
        assert category.get("field_sets", []) == expected, key
    # Every member of a family, and every field a category lists, is written with the summary
    # of its `[[summaries]]` row.
    summaries = {s["name"]: s["summary"] for s in extra["summaries"]}
    members = [(m["set"], m["name"], m["summary"]) for m in catalog["set_fields"]]
    assert members == [
        (s["name"], name, summaries[name]) for s in extra["field_sets"] for name in s["fields"]
    ]
    for row in extra["category_fields"]:
        for name in row["fields"]:
            assert fields[(row["product"], row["category"], name)] == summaries[name]
    for row in extra["removed_fields"]:
        assert (row["product"], row["category"], row["name"]) not in fields
