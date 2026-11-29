"""tide_corpus fixtures shared by CLI, MCP, and packaging suites.

Registered as a pytest plugin from the root ``conftest.py`` so every suite can
exercise the real corpus instead of mocking the registry.
"""

from __future__ import annotations

import shutil
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

import pytest

if sys.version_info >= (3, 11):
    import tomllib
else:  # pragma: no cover - Python 3.10
    import tomli as tomllib

ROOT = Path(__file__).resolve().parents[1]
TIDE_CORPUS_ROOT = ROOT / "tests/fixtures/tide_corpus/current"
TIDE_CORPUS_MANIFEST = ROOT / "tests/fixtures/tide_corpus/manifest.toml"

CORPUS_RULE_UUIDS = {
    "sentinel": "00000000-0000-4000-8003-000000000001",
    "microsoft_defender": "00000000-0000-4000-8003-000000000002",
    "splunk": "00000000-0000-4000-8003-000000000003",
    "sentinel_one": "00000000-0000-4000-8003-000000000004",
    "carbon_black_cloud": "00000000-0000-4000-8003-000000000005",
    "crowdstrike": "00000000-0000-4000-8003-000000000006",
    "harfanglab": "00000000-0000-4000-8003-000000000007",
    "elastic": "00000000-0000-4000-8003-000000000009",
    "sysdig": "00000000-0000-4000-8003-0000005d1a90",
}
#: Rules deploy skips because they sit in subfolders (#312). One shares a
#: top-level file name, which a lookup by file name would resolve wrongly.
SUBFOLDER_RULE_UUIDS = {
    "team-a/rule-0101-subfolder.yaml": "00000000-0000-4000-8003-000000000101",
    "team-a/deep/rule-0001-sentinel-kql.yaml": "00000000-0000-4000-8003-000000000102",
}
#: A top-level rule no run strategy deploys: ``DESIGN`` maps to the ``INERT`` strategy.
INERT_RULE_UUID = "00000000-0000-4000-8003-000000000103"
CORPUS_THREAT_UUID = "00000000-0000-4000-8001-000000000001"
CORPUS_OBJECTIVE_UUID = "00000000-0000-4000-8002-000000000001"
CORPUS_TECHNIQUE = "T1059"
CORPUS_ACTOR = "att&ck::G0006"


def materialise_corpus(dest: Path) -> Path:
    """Copy tide_corpus (already in the current layout) into *dest*."""
    shutil.copytree(TIDE_CORPUS_ROOT, dest)
    return dest


def write_rule_variant(rules: Path, relative: str, uuid: str, *, status: str = "STAGING") -> Path:
    """Write the corpus Sentinel rule to *rules*/*relative* under a new identity."""
    source = TIDE_CORPUS_ROOT / "objects/rules/rule-0001-sentinel-kql.yaml"
    text = (
        source.read_text(encoding="utf-8")
        .replace(CORPUS_RULE_UUIDS["sentinel"], uuid)
        .replace("name: Sentinel KQL Rule", f"name: Sentinel KQL Rule {uuid[-3:]}")
        .replace("status: STAGING", f"status: {status}")
    )
    path = rules / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def add_unplanned_rules(rules: Path) -> None:
    """Add the rules a PREVIEW+RELEASE ``--all`` run leaves out: in subfolders, and ``INERT``."""
    for relative, uuid in SUBFOLDER_RULE_UUIDS.items():
        write_rule_variant(rules, relative, uuid)
    write_rule_variant(rules, "rule-0103-design.yaml", INERT_RULE_UUID, status="DESIGN")


def corpus_env(repo: Path) -> dict[str, str]:
    """Environment overrides that point opentide at a materialised corpus."""
    return {
        "OPENTIDE_REPO_ROOT": str(repo),
        "OPENTIDE_TIDE_WORKSPACE": str(repo),
    }


@pytest.fixture
def tide_corpus_root() -> Path:
    return TIDE_CORPUS_ROOT


@pytest.fixture
def tide_corpus_repo(
    tide_corpus_root: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> Iterator[Path]:
    """Copy tide_corpus into an isolated repo and wire opentide path env vars."""
    dest = materialise_corpus(tmp_path / "corpus")
    monkeypatch.setenv("OPENTIDE_REPO_ROOT", str(dest))
    monkeypatch.setenv("OPENTIDE_TIDE_WORKSPACE", str(dest))
    monkeypatch.delenv("DEPLOYMENT_PLAN", raising=False)
    monkeypatch.setenv("CI", "true")
    yield dest


@pytest.fixture
def corpus_rule_uuids() -> dict[str, str]:
    return dict(CORPUS_RULE_UUIDS)


def load_corpus_manifest() -> dict[str, Any]:
    return tomllib.loads(TIDE_CORPUS_MANIFEST.read_text(encoding="utf-8"))


def manifest_slices(*, status: str | None = None) -> list[dict[str, Any]]:
    manifest = load_corpus_manifest()
    slices = manifest.get("slices", [])
    if status is None:
        return slices
    return [slice_info for slice_info in slices if slice_info.get("status") == status]
