"""``Workspace.sysdig_tenants`` and ``Workspace.sysdig_snapshot`` (#3452): the snapshot
``opentide sync sysdig`` writes, read as data through the facade. The files here are
synthetic, in sysdig-1.1's format."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from opentide import OpentideError, Workspace

FOLDER = Path(".opentide/catalogs/sysdig")


def _write(root: Path, tenant: str, files: dict[str, object]) -> None:
    folder = root / FOLDER / tenant
    folder.mkdir(parents=True, exist_ok=True)
    for name, value in files.items():
        (folder / name).write_text(
            json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )


def _workspace(tmp_path: Path) -> Path:
    (tmp_path / ".opentide").mkdir()
    (tmp_path / "objects").mkdir()
    return tmp_path


SNAPSHOT = {
    "meta.json": {
        "taken": "2026-12-10T00:00:00Z",
        "tenant": "eu3",
        "url": "https://sysdig.invalid",
    },
    "policies.json": [
        {"enabled": True, "id": 12, "managed": False, "name": "Runtime", "type": "falco"},
        {"enabled": False, "id": 40, "managed": True, "name": "Okta", "type": "okta"},
    ],
    "rules.json": [{"ids": [3, 4], "name": "Shell", "source": "syscall", "tunings": [4]}],
    "macros.json": [
        {
            "appends": [8],
            "condition": "container.id != host",
            "entries": [
                {"condition": "container.id != host", "id": 7},
                {"condition": "", "id": 8},
            ],
            "ids": [7, 8],
            "managed": [7],
            "name": "container",
        }
    ],
    "lists.json": [
        {
            "appends": [],
            "entries": [{"id": 9, "items": ["bash", "sh"]}],
            "ids": [9],
            "items": ["bash", "sh"],
            "managed": [],
            "name": "shells",
        }
    ],
}


def test_a_snapshot_reads_back_as_the_sync_wrote_it(tmp_path: Path) -> None:
    root = _workspace(tmp_path)
    _write(root, "eu3", SNAPSHOT)
    ws = Workspace.open(root)
    assert ws.sysdig_tenants() == ["eu3"]
    snapshot = ws.sysdig_snapshot("eu3")
    assert snapshot is not None
    assert snapshot["meta"] == SNAPSHOT["meta.json"]
    assert snapshot["policies"] == SNAPSHOT["policies.json"]
    assert snapshot["rules"] == SNAPSHOT["rules.json"]
    assert snapshot["macros"] == SNAPSHOT["macros.json"]
    assert snapshot["lists"] == SNAPSHOT["lists.json"]


def test_a_snapshot_taken_before_entry_ids_reads_with_empty_lists(tmp_path: Path) -> None:
    root = _workspace(tmp_path)
    older = {
        **SNAPSHOT,
        "macros.json": [{"condition": "container.id != host", "name": "container"}],
        "lists.json": [{"items": ["bash", "sh"], "name": "shells"}],
    }
    _write(root, "eu3", older)
    snapshot = Workspace.open(root).sysdig_snapshot("eu3")
    assert snapshot is not None
    empty = {"appends": [], "entries": [], "ids": [], "managed": []}
    assert snapshot["macros"] == [{**older["macros.json"][0], **empty}]
    assert snapshot["lists"] == [{**older["lists.json"][0], **empty}]


def test_a_tenant_without_a_snapshot_is_none(tmp_path: Path) -> None:
    ws = Workspace.open(_workspace(tmp_path))
    assert ws.sysdig_tenants() == []
    assert ws.sysdig_snapshot("eu3") is None


def test_a_broken_file_and_a_bad_name_are_refused_with_their_codes(tmp_path: Path) -> None:
    root = _workspace(tmp_path)
    _write(root, "eu3", {**SNAPSHOT, "policies.json": {"not": "a list"}})
    ws = Workspace.open(root)
    with pytest.raises(OpentideError) as raised:
        ws.sysdig_snapshot("eu3")
    assert raised.value.code == "sysdig_snapshot_invalid"
    assert "policies.json" in str(raised.value)
    with pytest.raises(OpentideError) as raised:
        ws.sysdig_snapshot("../eu3")
    assert raised.value.code == "usage_invalid_value"
