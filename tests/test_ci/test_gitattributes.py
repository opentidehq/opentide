"""The line-ending rules that keep a Windows checkout byte-identical to Linux's.

A Windows runner checks files out with `core.autocrlf=true`: every text file nothing
listed in `.gitattributes` became CRLF, and tests that read a fixture by bytes or
compare a generated file with its committed text failed there only, a night after
the merge (the numeric-status fixtures and YAML.md, #3301). Two rules close the class:
a global `eol=lf`, and `-text` for every file that holds a CR on purpose.
"""

from __future__ import annotations

import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def git(*args: str, stdin: str = "") -> str:
    return subprocess.run(
        ["git", *args],
        cwd=ROOT,
        input=stdin,
        capture_output=True,
        text=True,
        check=True,
    ).stdout


def test_every_text_file_is_checked_out_with_lf_whatever_autocrlf_says() -> None:
    lines = (ROOT / ".gitattributes").read_text(encoding="utf-8").splitlines()
    assert "* text=auto eol=lf" in lines
    # The catch-all comes first: a later, narrower rule overrides it, never the reverse.
    first = next(line for line in lines if line and not line.startswith("#"))
    assert first == "* text=auto eol=lf"
    for path in ("src/opentide/__init__.py", "docs/README.md", "tests/fixtures/graylog/README.md"):
        assert git("check-attr", "eol", "--", path).strip().endswith(": lf"), path


def test_a_tracked_file_holding_a_carriage_return_is_bytes_not_text() -> None:
    """A file committed with a CR in it is compared or fed byte for byte: `-text`, so no
    checkout and no `git add` rewrites it."""
    eol = git("ls-files", "--eol").splitlines()
    with_cr = [line.split("\t", 1)[1] for line in eol if line.split()[0] in {"i/crlf", "i/mixed"}]
    assert with_cr, "the fuzz seeds with a CR are expected: update this test if they are gone"
    attrs = git("check-attr", "--stdin", "text", stdin="\n".join(with_cr) + "\n")
    not_bytes = [line for line in attrs.splitlines() if not line.endswith(": unset")]
    assert not not_bytes, not_bytes
