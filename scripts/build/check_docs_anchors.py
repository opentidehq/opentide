#!/usr/bin/env python3
"""Every `#anchor` link of docs/ leads to a heading, and every `moved:` entry to where its text went.

A page that is split keeps its old addresses: its frontmatter maps each heading that left to the
page that has it now (`moved:`), and opentide.org sends a reader of the old address there.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

SKIPPED = ("internal", "engine", "fumadocs")
FENCE = re.compile(r"\s*(`{3,}|~{3,})")
HEADING = re.compile(r"#{1,6} (.*)")
LINK = re.compile(r"(?<!!)\[[^\]]*\]\(([^)\s]+)\)")
MOVED = re.compile(r"  ([^:\s]+): (/docs/\S+)")


def slug(heading: str) -> str:
    """The anchor GitHub and the site give `heading`."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading).replace("`", "").strip().lower()
    return re.sub(r"[^\w\- ]", "", text).replace(" ", "-")


def prose(text: str) -> list[str]:
    """The lines of `text` outside its code fences."""
    lines: list[str] = []
    fence = ""
    for line in text.split("\n"):
        mark = FENCE.match(line)
        if mark and not fence:
            fence = mark[1]
        elif mark and line.strip().startswith(fence) and not line.strip().strip("`~"):
            fence = ""
        elif not fence:
            lines.append(line)
    return lines


def anchors(text: str) -> set[str]:
    """The anchors of a page: its headings', numbered when repeated, and its `moved:` keys."""
    seen: dict[str, int] = {}
    found: set[str] = set()
    for line in prose(text):
        if match := HEADING.match(line):
            name = slug(match[1])
            count = seen[name] = seen.get(name, -1) + 1
            found.add(name if count == 0 else f"{name}-{count}")
    return found


def moved(text: str) -> dict[str, str]:
    """The `moved:` map of a page's frontmatter."""
    head = text.split("\n---\n", 1)[0]
    _, _, after = head.partition("\nmoved:\n")
    entries: dict[str, str] = {}
    for line in after.split("\n"):
        if not (match := MOVED.fullmatch(line)):
            break
        entries[match[1]] = match[2]
    return entries


def problems(docs: Path) -> list[str]:
    """One line for each link or `moved:` entry of `docs` that leads to no heading."""
    pages = {
        path.relative_to(docs).as_posix(): path.read_text(encoding="utf-8")
        for path in sorted(docs.rglob("*.md"))
        if path.relative_to(docs).parts[0] not in SKIPPED
    }
    known = {name: anchors(text) for name, text in pages.items()}
    # The site gives each diagnostic code a page, from the bold codes of the generated reference.
    known.get("cli/diagnostics.md", set()).update(
        re.findall(r"[a-z0-9]+(?:_[a-z0-9]+)*", pages.get("cli/diagnostics.md", ""))
    )
    found: list[str] = []
    for name, text in pages.items():
        for target in LINK.findall("\n".join(prose(text))):
            path, _, anchor = target.partition("#")
            if not anchor or path.startswith(("http", "/", "mailto:")):
                continue
            resolved = ((docs / name).parent / path).resolve() if path else (docs / name).resolve()
            if not resolved.is_relative_to(docs.resolve()):
                continue
            page = resolved.relative_to(docs.resolve()).as_posix()
            if page in known and anchor not in known[page]:
                found.append(f"{name}: {target} leads to no heading")
        for anchor, target in moved(text).items():
            path, _, there = target.removeprefix("/docs/").partition("#")
            page = f"{path.strip('/')}.md"
            page = page if page in known else f"{path.strip('/')}/index.md"
            if anchor in known[name]:
                found.append(f"{name}: moved: {anchor} is still a heading of the page")
            if page not in known or (there and there not in known[page]):
                found.append(f"{name}: moved: {anchor} leads to no heading at {target}")
    return found


if __name__ == "__main__":
    found = problems(Path(sys.argv[1]))
    for problem in found:
        print(problem, file=sys.stderr)
    sys.exit(1 if found else 0)
