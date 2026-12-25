"""The table schemas scripts/engine/sync_azure_monitor_tables.py reads (#5168).

A small Azure-Sentinel folder stands in for the checkout.
"""

from __future__ import annotations

import importlib.util
import json
import sys
import tomllib
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "engine" / "sync_azure_monitor_tables.py"
COMMIT = "0123456789abcdef0123456789abcdef01234567"
DOCS = "MicrosoftDocs/azure-monitor-docs articles"


@pytest.fixture
def sync(monkeypatch: pytest.MonkeyPatch) -> ModuleType:
    spec = importlib.util.spec_from_file_location("sync_azure_monitor_tables", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    monkeypatch.setattr(module, "head", lambda _repo: COMMIT)
    return module


def add_schema(sentinel: Path, table: str, columns: dict[str, str]) -> None:
    folder = sentinel / "Sample Data" / "Tables" / table
    folder.mkdir(parents=True)
    # Microsoft's files start with a byte order mark.
    text = json.dumps({"table": table, "columns": columns})
    (folder / "metadata.json").write_text(text, encoding="utf-8-sig")


@pytest.fixture
def catalog(sync: ModuleType, tmp_path: Path) -> Path:
    path = tmp_path / "tables.toml"
    payload = {
        "sources": [{"source": DOCS, "commit": "f" * 40, "license": "CC-BY-4.0"}],
        "generator": sync.GENERATOR,
        "tables": [
            {
                "name": "Known",
                "docs": "A table.",
                "citation": "https://example.com/known",
                "columns": [{"name": "UserId", "type": "string", "description": "The user."}],
            },
            {"name": "Open", "docs": "Any column.", "citation": "https://example.com/open"},
        ],
    }
    path.write_text(sync.dump(payload), encoding="utf-8")
    return path


def columns(path: Path, table: str) -> list[dict] | None:
    tables = tomllib.loads(path.read_text(encoding="utf-8"))["tables"]
    return next(t for t in tables if t["name"] == table).get("columns")


def run(sync: ModuleType, monkeypatch: pytest.MonkeyPatch, *args: str | Path) -> int:
    monkeypatch.setattr(sys, "argv", ["sync", *map(str, args)])
    return sync.main()


def test_the_schemas_add_columns_and_change_none(
    sync: ModuleType, monkeypatch: pytest.MonkeyPatch, tmp_path: Path, catalog: Path
) -> None:
    sentinel = tmp_path / "sentinel"
    known = {"UserId_": "String", "UserId": "dynamic", "TenantId": "string", "Type": "string"}
    add_schema(sentinel, "Known", known)
    add_schema(sentinel, "Open", {"Extra": "string"})
    add_schema(sentinel, "Unlisted", {"Extra": "string"})
    args = ("--catalog", catalog, "--sentinel", sentinel, "--out", catalog)

    assert run(sync, monkeypatch, *args, "--check") == 1
    assert run(sync, monkeypatch, *args) == 0

    # The reference's own type and text win, and the engine's columns stay out.
    assert columns(catalog, "Known") == [
        {"name": "UserId", "type": "string", "description": "The user."},
        {"name": "UserId_", "type": "string"},
    ]
    assert columns(catalog, "Open") is None
    text = catalog.read_text(encoding="utf-8")
    assert "Unlisted" not in text
    assert f"# {DOCS}@{'f' * 40} (CC-BY-4.0)" in text
    assert f"# Azure/Azure-Sentinel Sample Data/Tables@{COMMIT} (MIT)" in text
    assert run(sync, monkeypatch, *args, "--check") == 0


def test_a_checkout_without_the_schemas_is_an_error(sync: ModuleType, tmp_path: Path) -> None:
    with pytest.raises(SystemExit, match="no table schemas"):
        sync.schema_columns(tmp_path)


def test_an_unknown_type_is_an_error(sync: ModuleType, tmp_path: Path) -> None:
    add_schema(tmp_path, "Known", {"Odd": "tensor"})
    with pytest.raises(SystemExit, match="Odd has unknown type 'tensor'"):
        sync.schema_columns(tmp_path)


def test_the_catalog_alone_is_not_enough(
    sync: ModuleType, monkeypatch: pytest.MonkeyPatch, catalog: Path
) -> None:
    with pytest.raises(SystemExit):
        run(sync, monkeypatch, "--catalog", catalog)
