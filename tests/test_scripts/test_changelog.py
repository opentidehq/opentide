"""``changelog.py``: fragments, one file per change, folded into ``## [Unreleased]`` (#2028)."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
REPOSITORY = "https://github.com/opentidehq/opentide"


def _script() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "changelog_under_test", ROOT / "scripts" / "build" / "changelog.py"
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


# The script reads the published crates with tomllib (Python 3.11 and later);
# on 3.10 it skips that one check, as its docstring says.
NEEDS_TOMLLIB = pytest.mark.skipif(
    sys.version_info < (3, 11), reason="the published-crate check reads Cargo.toml with tomllib"
)


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="")
    return path


LINKS = (
    f"[Unreleased]: {REPOSITORY}/compare/v1.2.0...HEAD\n[1.2.0]: {REPOSITORY}/releases/tag/v1.2.0\n"
)


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    """A tree with an empty ``[Unreleased]`` in both changelogs and two publishable crates."""
    _write(
        tmp_path / "CHANGELOG.md",
        "# Changelog\n\n## [Unreleased]\n\n## [1.2.0] — 2026-11-02\n\nMinor.\n\n### Added\n\n"
        f"- **Old.** o.\n\n{LINKS}",
    )
    _write(
        tmp_path / "crates" / "CHANGELOG.md",
        "# Changelog\n\n## [Unreleased]\n\n## [1.2.0] - 2026-11-02\n\nMinor.\n\n### Added\n\n"
        f"#### `opentide`\n\n- **Old.** o.\n\n{LINKS}",
    )
    _write(
        tmp_path / "Cargo.toml",
        '[workspace]\nmembers = ["crates/opentide", "crates/opentide-kql", "xtask"]\n',
    )
    for name, publish in (("opentide", True), ("opentide-kql", True), ("xtask", False)):
        member = "xtask" if name == "xtask" else f"crates/{name}"
        flag = "" if publish else "publish = false\n"
        _write(tmp_path / member / "Cargo.toml", f'[package]\nname = "{name}"\n{flag}')
    return tmp_path


def _fragment(repo: Path, name: str, text: str, *, engine: bool = False) -> Path:
    folder = "crates/changelog.d" if engine else "changelog.d"
    return _write(repo / folder / name, text)


def _unreleased(repo: Path, changelog: str = "CHANGELOG.md") -> str:
    text = (repo / changelog).read_text(encoding="utf-8")
    return text.split("## [Unreleased]\n", 1)[1].split("\n## [1.2.0]", 1)[0]


# --- the fold ----------------------------------------------------------------------------


def test_fragments_fold_into_an_empty_unreleased_in_the_parts_order(repo: Path) -> None:
    script = _script()
    _fragment(repo, "2030-b.fixed.md", "- **B is fixed.** b ([#2030](x)).\n")
    _fragment(repo, "2028-a.added.md", "- **A exists.** a ([#2028](x)).\n  - nested\n")
    _fragment(repo, "2031-c.breaking.md", "- **C is gone.** c.\n")
    assert len(script.fold(repo)) == 3
    assert _unreleased(repo) == (
        "\n### Breaking\n\n- **C is gone.** c.\n\n"
        "### Added\n\n- **A exists.** a ([#2028](x)).\n  - nested\n\n"
        "### Fixed\n\n- **B is fixed.** b ([#2030](x)).\n"
    )
    assert not list((repo / "changelog.d").glob("*.md"))
    # The released section and the links are untouched.
    text = (repo / "CHANGELOG.md").read_text(encoding="utf-8")
    assert "## [1.2.0] — 2026-11-02\n\nMinor.\n\n### Added\n\n- **Old.** o.\n\n[Unreleased]" in text


def test_a_fold_adds_to_the_entries_already_under_unreleased(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "## [Unreleased]\n",
            "## [Unreleased]\n\n### Added\n\n- **Written by hand.** h.\n\n"
            "### Fixed\n\n- **F0.** f.\n",
        ),
        encoding="utf-8",
    )
    _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    _fragment(repo, "2-b.changed.md", "- **Shifts.** s.\n")
    script.fold(repo)
    assert _unreleased(repo) == (
        "\n### Added\n\n- **Written by hand.** h.\n- **New.** n.\n\n"
        "### Changed\n\n- **Shifts.** s.\n\n"
        "### Fixed\n\n- **F0.** f.\n"
    )


def test_fragments_fold_in_file_name_order_with_numbers_as_numbers(repo: Path) -> None:
    script = _script()
    _fragment(repo, "2028-b.added.md", "- **Second.** 2.\n")
    _fragment(repo, "999-a.added.md", "- **First.** 1.\n")
    script.fold(repo)
    assert _unreleased(repo) == "\n### Added\n\n- **First.** 1.\n- **Second.** 2.\n"


def test_upgrade_steps_are_numbered_again_across_old_and_new(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "## [Unreleased]\n",
            "## [Unreleased]\n\n### Upgrade\n\n1. If you A, do a.\n2. If you B, do b.\n",
        ),
        encoding="utf-8",
    )
    _fragment(repo, "1-x.upgrade.md", "1. If you C, do c:\n   `opentide c`\n")
    _fragment(repo, "2-y.upgrade.md", "1. If you D, do d.\n")
    script.fold(repo)
    assert _unreleased(repo) == (
        "\n### Upgrade\n\n1. If you A, do a.\n2. If you B, do b.\n"
        "3. If you C, do c:\n   `opentide c`\n4. If you D, do d.\n"
    )


def test_the_crates_changelog_groups_entries_by_crate(repo: Path) -> None:
    script = _script()
    changelog = repo / "crates" / "CHANGELOG.md"
    changelog.write_text(
        changelog.read_text(encoding="utf-8").replace(
            "## [Unreleased]\n",
            "## [Unreleased]\n\n### Added\n\n#### `opentide-kql`\n\n- **K0.** k.\n\n"
            "#### `opentide`\n\n- **O0.** o.\n",
        ),
        encoding="utf-8",
    )
    _fragment(repo, "1-a.added.md", "#### `opentide`\n- **O1.** o.\n", engine=True)
    _fragment(
        repo,
        "2-b.added.md",
        "#### `opentide-kql`\n- **K1.** k.\n#### Across crates\n- **Z.** z.\n",
        engine=True,
    )
    _fragment(repo, "3-c.upgrade.md", "#### `opentide`\n- If you call x, call y.\n", engine=True)
    script.fold(repo)
    assert _unreleased(repo, "crates/CHANGELOG.md") == (
        "\n### Upgrade\n\n#### `opentide`\n\n- If you call x, call y.\n\n"
        "### Added\n\n#### `opentide-kql`\n\n- **K0.** k.\n- **K1.** k.\n\n"
        "#### `opentide`\n\n- **O0.** o.\n- **O1.** o.\n\n"
        "#### Across crates\n\n- **Z.** z.\n"
    )


def test_a_changelog_with_crlf_endings_keeps_them(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n"))
    _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    script.fold(repo)
    data = path.read_bytes()
    assert b"\r\n" in data and b"\n" not in data.replace(b"\r\n", b"")
    assert b"### Added\r\n\r\n- **New.** n.\r\n" in data


def test_an_entry_already_under_unreleased_is_refused_not_added_twice(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "## [Unreleased]\n", "## [Unreleased]\n\n### Added\n\n- **New.** n.\n"
        ),
        encoding="utf-8",
    )
    fragment = _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    before = path.read_text(encoding="utf-8")
    with pytest.raises(script.ChangelogError, match="already in"):
        script.fold(repo)
    assert fragment.exists()
    assert path.read_text(encoding="utf-8") == before


def test_an_upgrade_step_of_an_older_release_is_not_a_duplicate(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "### Added\n\n- **Old.** o.", "### Upgrade\n\n1. Run `opentide setup ci github --yes`."
        ),
        encoding="utf-8",
    )
    _fragment(repo, "1-a.upgrade.md", "1. Run `opentide setup ci github --yes`.\n")
    script.fold(repo)
    assert "1. Run `opentide setup ci github --yes`." in _unreleased(repo)


def test_two_parts_with_one_heading_are_refused_not_merged_silently(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "## [Unreleased]\n",
            "## [Unreleased]\n\n### Fixed\n\n- **A.** a.\n\n### Fixed\n\n- **B.** b.\n",
        ),
        encoding="utf-8",
    )
    _fragment(repo, "1-a.fixed.md", "- **C.** c.\n")
    with pytest.raises(script.ChangelogError, match="two ### Fixed parts"):
        script.fold(repo)


def test_a_heading_with_trailing_spaces_is_the_same_part(repo: Path) -> None:
    script = _script()
    path = repo / "CHANGELOG.md"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "## [Unreleased]\n", "## [Unreleased]\n\n### Added  \n\n- **A.** a.\n"
        ),
        encoding="utf-8",
    )
    _fragment(repo, "1-b.added.md", "- **B.** b.\n")
    script.fold(repo)
    assert _unreleased(repo) == "\n### Added\n\n- **A.** a.\n- **B.** b.\n"


def test_the_same_entry_in_two_fragments_is_refused(repo: Path) -> None:
    script = _script()
    _fragment(repo, "1-a.added.md", "- **Same.** s.\n")
    _fragment(repo, "2-b.added.md", "- **Same.** s.\n")
    with pytest.raises(script.ChangelogError, match="already in"):
        script.fold(repo)


def test_a_fragment_that_is_not_utf8_is_named_not_a_traceback(repo: Path) -> None:
    script = _script()
    path = repo / "changelog.d" / "5-bad.added.md"
    path.parent.mkdir(parents=True)
    path.write_bytes(b"- **\xff**\n")
    assert script.problems(repo) == ["changelog.d/5-bad.added.md: not UTF-8 text"]
    with pytest.raises(script.ChangelogError, match="not UTF-8"):
        script.fold(repo)


def test_a_failed_write_leaves_no_truncated_changelog(
    repo: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    script = _script()
    _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    before = (repo / "CHANGELOG.md").read_bytes()

    def broken(self: Path, target: object) -> Path:
        raise OSError("disk full")

    monkeypatch.setattr(Path, "replace", broken)
    with pytest.raises(OSError, match="disk full"):
        script.fold(repo)
    assert (repo / "CHANGELOG.md").read_bytes() == before
    assert (repo / "changelog.d" / "1-a.added.md").exists()


def test_a_dry_run_changes_nothing(repo: Path) -> None:
    script = _script()
    path = _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    before = (repo / "CHANGELOG.md").read_text(encoding="utf-8")
    assert script.fold(repo, dry_run=True) == [path]
    assert path.exists()
    assert (repo / "CHANGELOG.md").read_text(encoding="utf-8") == before


def test_folding_twice_is_folding_once(repo: Path) -> None:
    script = _script()
    _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    script.fold(repo)
    after = (repo / "CHANGELOG.md").read_text(encoding="utf-8")
    assert script.fold(repo) == []
    assert (repo / "CHANGELOG.md").read_text(encoding="utf-8") == after


def test_a_malformed_fragment_stops_the_fold_before_anything_is_written(repo: Path) -> None:
    script = _script()
    good = _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    _fragment(repo, "2-b.fixed.md", "no list item\n")
    before = (repo / "CHANGELOG.md").read_text(encoding="utf-8")
    with pytest.raises(script.ChangelogError, match=r"2-b\.fixed\.md"):
        script.fold(repo)
    assert good.exists()
    assert (repo / "CHANGELOG.md").read_text(encoding="utf-8") == before


def test_a_changelog_without_unreleased_cannot_be_folded_into(repo: Path) -> None:
    script = _script()
    (repo / "CHANGELOG.md").write_text("# Changelog\n", encoding="utf-8")
    _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    with pytest.raises(script.ChangelogError, match="Unreleased"):
        script.fold(repo)


def test_the_unreleased_preview_holds_the_fragments_without_folding_them(repo: Path) -> None:
    script = _script()
    path = _fragment(repo, "1-a.added.md", "- **New.** n.\n")
    preview = script.unreleased_with_fragments(repo, script.PRODUCTS[0])
    assert preview == "### Added\n\n- **New.** n."
    assert path.exists()


# --- the check ---------------------------------------------------------------------------


def _problems(repo: Path) -> list[str]:
    return _script().problems(repo)


def test_well_formed_fragments_pass(repo: Path) -> None:
    _fragment(repo, "2028-a.added.md", "- **A.** a.\n  - nested\n")
    _fragment(repo, "2028-a.upgrade.md", "1. If you X, do y.\n")
    _fragment(repo, "README.md", "How to write one.\n")
    _fragment(repo, "2028-b.fixed.md", "#### `opentide-kql`\n- **B.** b.\n", engine=True)
    _fragment(repo, "2028-c.upgrade.md", "#### Across crates\n- If you X, do y.\n", engine=True)
    assert _problems(repo) == []


@pytest.mark.parametrize(
    ("name", "text", "message"),
    [
        ("notes.md", "- **A.** a.\n", "name it <slug>.<category>.md"),
        ("1-a.tweaked.md", "- **A.** a.\n", "name it <slug>.<category>.md"),
        ("A-b.added.md", "- **A.** a.\n", "name it <slug>.<category>.md"),
        ("1-a.added.txt", "- **A.** a.\n", "name it <slug>.<category>.md"),
        ("1-a.added.md", "", "end with exactly one newline"),
        ("1-a.added.md", "- **A.** a.", "end with exactly one newline"),
        ("1-a.added.md", "- **A.** a.\n\n", "end with exactly one newline"),
        ("1-a.added.md", "- **A.** a.\n\n- **B.** b.\n", "no blank lines"),
        ("1-a.added.md", "- **A.** a. \n", "trailing whitespace"),
        ("1-a.added.md", "- **A.** a.\r\n", "carriage returns"),
        ("1-a.added.md", "- A without a lead.\n", "Bold lead"),
        ("1-a.added.md", "text\n", "Bold lead"),
        ("1-a.added.md", "### Added\n- **A.** a.\n", "no headings"),
        ("1-a.upgrade.md", "- If you X, do y.\n", "numbered"),
        ("1-a.added.md", "  - **C.** c.\n", "the first line is an entry"),
        ("1-a.upgrade.md", "1. If you X:\n  - nested\n", "indent a nested line by 3 spaces"),
        ("1-a.added.md", "- **A.** a.\n nested\n", "indent a nested line by 2 spaces"),
    ],
)
def test_a_malformed_fragment_is_named_with_its_problem(
    repo: Path, name: str, text: str, message: str
) -> None:
    _fragment(repo, name, text)
    (problem,) = _problems(repo)
    assert f"changelog.d/{name}" in problem
    assert message in problem


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("- **A.** a.\n", "start with #### `<crate>`"),
        ("#### Problems\n- **A.** a.\n", "start with #### `<crate>`"),
        pytest.param(
            "#### `xtask`\n- **A.** a.\n",
            "names no crate the workspace publishes",
            marks=NEEDS_TOMLLIB,
        ),
        pytest.param(
            "#### `no-such-crate`\n- **A.** a.\n",
            "names no crate the workspace publishes",
            marks=NEEDS_TOMLLIB,
        ),
        ("#### `opentide`\n- no lead\n", "Bold lead"),
        ("#### `opentide`\n- **A.** a.\n#### Themes\n- **B.** b.\n", "names no published crate"),
        ("#### `opentide`\n", "holds no entry"),
        ("#### `opentide`\n- **A.** a.\n#### Across crates\n", "holds no entry"),
    ],
)
def test_a_crates_fragment_names_a_published_crate(repo: Path, text: str, message: str) -> None:
    _fragment(repo, "1-a.added.md", text, engine=True)
    (problem,) = _problems(repo)
    assert "crates/changelog.d/1-a.added.md" in problem
    assert message in problem
