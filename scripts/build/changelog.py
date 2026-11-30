"""``changelog.py``: changelog fragments, one file per change, folded at release.

Every pull request used to edit the same spot of ``CHANGELOG.md`` and
``crates/CHANGELOG.md``, so each merge made every other open pull request
conflict. A change now adds one file instead (#2028)::

    changelog.d/<slug>.<category>.md          opentide's CHANGELOG.md
    crates/changelog.d/<slug>.<category>.md   the language server's crates/CHANGELOG.md

``<slug>`` is lower-case words joined by hyphens, led by the issue number (``2028-fragments``):
two pull requests then never pick one name. ``<category>`` is a Keep a Changelog part (and
``upgrade`` or ``breaking``, the two parts opentide adds): ``upgrade``, ``breaking``, ``added``,
``changed``, ``deprecated``, ``removed``, ``fixed`` or ``security``. A change in two parts is two
files. A fragment holds the entries as the changelog will: bold-lead list items for the root file,
and for the crates' file the same under a ``#### `<crate>``` (or ``#### Across crates``) heading::

    uv run python scripts/build/changelog.py check        # every fragment is well formed
    uv run python scripts/build/changelog.py fold         # into ## [Unreleased], files deleted

``fold`` is the first thing the release's notes PR does (the release-management skill, Step 1):
each fragment's entries go to the end of their part under ``## [Unreleased]``, in the parts' fixed
order, in file-name order, and the fragment is deleted. ``release.py check`` refuses a release
while any fragment is left. Entries written straight under ``## [Unreleased]`` keep working: fold
adds to what is there. Standard library only (``tomllib``, Python 3.11 and later, for ``check``'s
crate names).
"""

from __future__ import annotations

import argparse
import re
import sys
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path

try:
    import tomllib
except ImportError:  # Python 3.10: the crate names are not checked
    tomllib = None

ROOT = Path(__file__).resolve().parents[2]

#: The parts of a version, in the order the release-notes skill sets: Keep a Changelog's six
#: types after opentide's two.
CATEGORIES = (
    "upgrade",
    "breaking",
    "added",
    "changed",
    "deprecated",
    "removed",
    "fixed",
    "security",
)
ACROSS = "Across crates"

_NAME = re.compile(r"^(?P<slug>[a-z0-9][a-z0-9-]*)\.(?P<category>[a-z]+)\.md$")
_CRATE_HEADING = re.compile(r"^#### `([a-z0-9_-]+)`$")
_STEP = re.compile(r"^(\d+)\. ")
_LEAD = "- **"
_HEADING = re.compile(r"^### (.+?)\s*$")
_LINK = re.compile(r"^\[[^\]]+\]: ")


class ChangelogError(Exception):
    """A changelog the fold cannot read, or a fragment it must not fold."""


@dataclass(frozen=True)
class Product:
    """One changelog and the folder of its fragments."""

    name: str
    changelog: str
    fragments: str
    grouped: bool  # the entries sit under ``#### `crate``` headings


PRODUCTS = (
    Product("opentide", "CHANGELOG.md", "changelog.d", grouped=False),
    Product("the language server", "crates/CHANGELOG.md", "crates/changelog.d", grouped=True),
)


@dataclass(frozen=True)
class Fragment:
    """A fragment file: its path, part and text."""

    path: Path
    category: str
    text: str


def _natural(name: str) -> list[object]:
    """``2028-a`` after ``999-a``: digit runs compare as numbers."""
    return [int(part) if part.isdigit() else part for part in re.split(r"(\d+)", name)]


def fragment_paths(root: Path, product: Product) -> list[Path]:
    """The fragment files of ``product`` (everything but the README), in fold order."""
    folder = root / product.fragments
    if not folder.is_dir():
        return []
    found = [p for p in folder.iterdir() if p.is_file() and p.name != "README.md"]
    return sorted(found, key=lambda p: _natural(p.name))


def published_crates(root: Path) -> set[str] | None:
    """The workspace's crates that reach crates.io, or None when no TOML reader is installed."""
    if tomllib is None:
        return None
    workspace = tomllib.loads((root / "Cargo.toml").read_text(encoding="utf-8"))
    names: set[str] = set()
    for member in workspace["workspace"]["members"]:
        manifest = root / member / "Cargo.toml"
        if not manifest.is_file():
            continue
        package = tomllib.loads(manifest.read_text(encoding="utf-8"))["package"]
        if package.get("publish", True) is not False:
            names.add(package["name"])
    return names


def fragment_problems(
    product: Product, path: Path, text: str, published: set[str] | None
) -> list[str]:
    """What is wrong with one fragment; empty when it folds."""
    where = path.as_posix()
    match = _NAME.match(path.name)
    if match is None or match.group("category") not in CATEGORIES:
        return [
            f"{where}: name it <slug>.<category>.md, the slug lower-case words and hyphens "
            f"(2028-fragments), the category one of {', '.join(CATEGORIES)}"
        ]
    category = match.group("category")
    found: list[str] = []
    if not text.endswith("\n") or text.endswith("\n\n") or not text.strip():
        return [f"{where}: it must hold entries and end with exactly one newline"]
    if "\r" in text or "\t" in text:
        return [f"{where}: no carriage returns or tabs: LF line endings, spaces"]
    lines = text.split("\n")[:-1]
    for number, line in enumerate(lines, start=1):
        if not line.strip():
            found.append(f"{where}:{number}: no blank lines: an entry's list is one block")
        elif line != line.rstrip():
            found.append(f"{where}:{number}: trailing whitespace")
    if found:
        return found
    if product.grouped:
        crate = _CRATE_HEADING.match(lines[0])
        if lines[0] != f"#### {ACROSS}" and crate is None:
            return [f"{where}:1: start with #### `<crate>` or #### {ACROSS}"]
        if crate is not None and published is not None and crate.group(1) not in published:
            return [f"{where}:1: {lines[0]!r} names no crate the workspace publishes"]
    first_entry = 2 if product.grouped else 1
    if lines[first_entry - 1 : first_entry] and lines[first_entry - 1].startswith(" "):
        found.append(f"{where}:{first_entry}: the first line is an entry, not an indented one")
    nested = "   " if (category == "upgrade" and not product.grouped) else "  "
    previous = ""
    for number, line in enumerate(lines, start=1):
        top_level = not line.startswith(" ")
        if not top_level:
            if not line.startswith(nested):
                found.append(
                    f"{where}:{number}: indent a nested line by {len(nested)} spaces "
                    "(three under a numbered Upgrade step)"
                )
            previous = line
            continue
        if product.grouped and previous.startswith("#### ") and line.startswith("#### "):
            found.append(f"{where}:{number - 1}: {previous!r} holds no entry")
        previous = line
        if product.grouped and line.startswith("#### "):
            crate = _CRATE_HEADING.match(line)
            if line != f"#### {ACROSS}" and (
                crate is None or (published is not None and crate.group(1) not in published)
            ):
                found.append(f"{where}:{number}: {line!r} names no published crate")
            continue
        if line.startswith("#"):
            found.append(f"{where}:{number}: no headings: the part is the file name's")
        elif not product.grouped and category == "upgrade":
            if _STEP.match(line) is None:
                found.append(f"{where}:{number}: an Upgrade step is numbered: '1. If you …'")
        elif product.grouped and category == "upgrade":
            if not line.startswith("- "):
                found.append(f"{where}:{number}: an Upgrade entry is a list item: '- If you …'")
        elif not line.startswith(_LEAD) or "**" not in line[len(_LEAD) :]:
            found.append(f"{where}:{number}: an entry starts '- **Bold lead.** …'")
    if product.grouped and lines[-1].startswith("#### "):
        found.append(f"{where}:{len(lines)}: {lines[-1]!r} holds no entry")
    return found


def problems(root: Path) -> list[str]:
    """Every problem of every fragment under ``root``."""
    found: list[str] = []
    for product in PRODUCTS:
        published = published_crates(root) if product.grouped else None
        for path in fragment_paths(root, product):
            relative = path.relative_to(root)
            try:
                text = path.read_bytes().decode("utf-8")  # LF or CRLF, as written
            except UnicodeDecodeError:
                found.append(f"{relative.as_posix()}: not UTF-8 text")
                continue
            found.extend(fragment_problems(product, relative, text, published))
    return found


def read_fragments(root: Path, product: Product) -> list[Fragment]:
    """The fragments of ``product``, refusing one that would not fold."""
    published = published_crates(root) if product.grouped else None
    fragments: list[Fragment] = []
    for path in fragment_paths(root, product):
        try:
            text = path.read_bytes().decode("utf-8")
        except UnicodeDecodeError as exc:
            raise ChangelogError(f"{path.relative_to(root).as_posix()}: not UTF-8 text") from exc
        found = fragment_problems(product, path.relative_to(root), text, published)
        if found:
            raise ChangelogError("\n".join(found))
        category = _NAME.match(path.name)
        assert category is not None
        fragments.append(Fragment(path, category.group("category"), text))
    return fragments


# --- the fold ---------------------------------------------------------------------------


def _unreleased_span(lines: Sequence[str]) -> tuple[int, int]:
    """``## [Unreleased]``'s line, and where its section ends (the next version or the links)."""
    start = next(
        (i for i, line in enumerate(lines) if re.fullmatch(r"## \[Unreleased\]\s*", line)), None
    )
    if start is None:
        raise ChangelogError("no ## [Unreleased] heading to fold into")
    end = next(
        (
            i
            for i in range(start + 1, len(lines))
            if lines[i].startswith("## ") or _LINK.match(lines[i])
        ),
        len(lines),
    )
    return start, end


def _entry(line: str) -> str | None:
    """The text of a list item at the top level (a step without its number), else None: what
    two entries must not share inside ``## [Unreleased]``."""
    if line.startswith(" ") or not line.strip():
        return None
    if line.startswith(_LEAD):
        return line
    step = _STEP.match(line)
    return line[step.end() :] if step else None


def _trim(lines: list[str]) -> list[str]:
    while lines and not lines[0].strip():
        lines = lines[1:]
    while lines and not lines[-1].strip():
        lines = lines[:-1]
    return lines


def _renumber(lines: list[str]) -> list[str]:
    """The top-level numbered steps of ``lines`` counted from 1 again."""
    step = 0
    out: list[str] = []
    for line in lines:
        match = _STEP.match(line)
        if match:
            step += 1
            line = f"{step}. {line[match.end() :]}"
        out.append(line)
    return out


def _groups(body: list[str]) -> list[tuple[str, list[str]]]:
    """A part of the crates' changelog as (``#### heading``, entry lines) in file order."""
    groups: list[tuple[str, list[str]]] = []
    for line in body:
        if line.startswith("#### "):
            groups.append((line, []))
        elif groups:
            groups[-1][1].append(line)
        elif line.strip():
            raise ChangelogError(f"text before the first #### crate heading: {line[:60]!r}")
    return [(heading, _trim(entries)) for heading, entries in groups]


def _add_grouped(body: list[str], fragment: Sequence[str]) -> list[str]:
    groups = _groups(body)
    for heading, entries in _groups(list(fragment)):
        for index, (known, held) in enumerate(groups):
            if known == heading:
                groups[index] = (known, held + entries)
                break
        else:
            groups.append((heading, entries))
    out: list[str] = []
    for heading, entries in groups:
        if out:
            out.append("")
        out.extend([heading, "", *entries])
    return out


def fold_text(product: Product, changelog: str, fragments: Iterable[Fragment]) -> str:
    """``changelog`` with each fragment's entries added to the end of its part of
    ``## [Unreleased]``."""
    lines = changelog.split("\n")
    start, end = _unreleased_span(lines)
    section = lines[start + 1 : end]
    first = next((i for i, line in enumerate(section) if _HEADING.match(line)), len(section))
    preamble, rest = section[:first], section[first:]
    blocks: list[tuple[str, list[str]]] = []
    for line in rest:
        heading = _HEADING.match(line)
        if heading:
            blocks.append((f"### {heading.group(1)}", []))
        else:
            blocks[-1][1].append(line)
    order = [heading for heading, _ in blocks]
    for heading in order:
        if order.count(heading) > 1:
            raise ChangelogError(f"## [Unreleased] has two {heading} parts: merge them first")
    bodies = {heading: _trim(body) for heading, body in blocks}

    def rank(heading: str) -> int:
        match = _HEADING.match(heading)
        name = match.group(1).lower() if match else ""
        return CATEGORIES.index(name) if name in CATEGORIES else len(CATEGORIES)

    held = {_entry(line) for body in bodies.values() for line in body if _entry(line)}
    for fragment in sorted(fragments, key=lambda f: CATEGORIES.index(f.category)):
        heading = f"### {fragment.category.capitalize()}"
        entries = fragment.text.rstrip("\n").split("\n")
        for line in entries:
            if (key := _entry(line)) is None:
                continue
            if key in held:
                raise ChangelogError(
                    f"{fragment.path.name}: {line[:60]!r} is already in ## [Unreleased] or in "
                    "another fragment (a fold that stopped halfway, or one change written "
                    "twice): delete the copy"
                )
            held.add(key)
        if heading not in bodies:
            bodies[heading] = []
            wanted = CATEGORIES.index(fragment.category)
            at = next((i for i, known in enumerate(order) if rank(known) > wanted), len(order))
            order.insert(at, heading)
        if product.grouped:
            bodies[heading] = _add_grouped(bodies[heading], entries)
        else:
            bodies[heading] = bodies[heading] + entries
    folded: list[str] = _trim(preamble)
    if folded:
        folded.append("")
    for heading in order:
        body = bodies[heading]
        if not product.grouped and heading == "### Upgrade":
            body = _renumber(body)
        folded.extend([heading, "", *body, ""])
    section_out = ["", *folded] if folded else [""]
    if section_out[-1] != "":
        section_out.append("")
    return "\n".join([*lines[: start + 1], *section_out, *lines[end:]])


def fold(root: Path, *, dry_run: bool = False) -> list[Path]:
    """Fold every product's fragments into its changelog and delete them; the files folded."""
    plans: list[tuple[Path, str, list[Fragment]]] = []
    for product in PRODUCTS:
        fragments = read_fragments(root, product)
        if not fragments:
            continue
        path = root / product.changelog
        raw = path.read_bytes().decode("utf-8")
        crlf = "\r\n" in raw  # a file keeps the line endings it has
        text = fold_text(product, raw.replace("\r\n", "\n"), fragments)
        plans.append((path, text.replace("\n", "\r\n") if crlf else text, fragments))
    done: list[Path] = []
    for path, text, fragments in plans:
        if not dry_run:
            temporary = path.with_name(path.name + ".fold")
            temporary.write_bytes(text.encode("utf-8"))
            temporary.replace(path)  # never a truncated changelog
        for fragment in fragments:
            if not dry_run:
                fragment.path.unlink()
            done.append(fragment.path)
    return done


def unreleased_with_fragments(root: Path, product: Product) -> str | None:
    """``## [Unreleased]``'s body as the fold would leave it: the section a candidate's notes
    quote, with the fragments not yet folded. None without that heading."""
    text = (root / product.changelog).read_text(encoding="utf-8")
    folded = fold_text(product, text, read_fragments(root, product))
    lines = folded.split("\n")
    start, end = _unreleased_span(lines)
    return "\n".join(lines[start + 1 : end]).strip()


def pending(root: Path) -> list[str]:
    """The fragment files still to fold, as paths relative to ``root``."""
    return [
        path.relative_to(root).as_posix()
        for product in PRODUCTS
        for path in fragment_paths(root, product)
    ]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check", help="every fragment is well formed")
    folding = commands.add_parser("fold", help="fold the fragments into ## [Unreleased]")
    folding.add_argument("--dry-run", action="store_true", help="name the files, change nothing")
    args = parser.parse_args(argv)
    try:
        if args.command == "check":
            found = problems(ROOT)
            for problem in found:
                print(f"error: {problem}", file=sys.stderr)
            if not found:
                print(f"{len(pending(ROOT))} changelog fragment(s), all well formed")
            return 1 if found else 0
        done = fold(ROOT, dry_run=args.dry_run)
    except (OSError, ChangelogError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    verb = "would fold" if args.dry_run else "folded"
    for path in done:
        print(f"{verb} {path.relative_to(ROOT).as_posix()}")
    if not done:
        print("no fragments to fold")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
