#!/usr/bin/env python3
"""Generate the Datadog source-pipeline catalogue and the template-variable catalogue.

Two catalogues of ``data/catalogs/datadog/``, in ADR 0013's form:

``sources.toml`` reads a checkout of DataDog/integrations-core (BSD-3-Clause): the 204
integration pipelines ``*/assets/logs/<id>.yaml`` (the 204 ``*_tests.yaml`` files beside them are
their test samples and are not read). Each pipeline is one ``[[sources]]`` row: the ``source:``
values its filter selects (``source:nginx``, ``source:(a OR b)``) and the attribute paths the
pipeline sets: its facets' paths, the targets of its processors (a remapper, a parser, a
builder; a tag target is no attribute) and the names its grok rules extract. Facts only: no
sample, no grok rule and no facet label is copied.

``template_variables.toml`` reads a checkout of DataDog/documentation (BSD-3-Clause), the
"Variables" page of the security notifications
(``hugo/content/en/security/notifications/variables.md``): the template variables and the
conditional variables of its two tables, and the helper functions its prose shows; and the
monitors' page (``hugo/content/en/monitors/notify/variables.md``), whose conditional table adds
``is_alert``, ``is_recovery``, ``is_priority`` and the rest, and whose ``{{else}}`` it shows.
Facts only:
Datadog's descriptions are not copied.

Usage:
    python scripts/engine/sync_datadog_sources.py --integrations ../integrations-core \\
        --docs ../documentation [--check]
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data" / "catalogs" / "datadog"

INTEGRATIONS = "DataDog/integrations-core"
INTEGRATIONS_COMMIT = "379bf522c3e5b8332e29bc2d20c097f054ac7326"
DOCS = "DataDog/documentation"
DOCS_COMMIT = "12f7b8d3cc0cea32358affe1ec0fe99fb09e13b0"
VARIABLES_PAGE = "hugo/content/en/security/notifications/variables.md"
# The monitors' notification variables page: the same template language, with more conditionals
# (`is_alert`, `is_recovery`, ...). A security rule's message and a monitor's share one engine, so
# a conditional either page documents is one the catalogue knows.
MONITORS_PAGE = "hugo/content/en/monitors/notify/variables.md"
PAGES = {"security": VARIABLES_PAGE, "monitors": MONITORS_PAGE}

# The helpers the page's prose shows (`{{eval "..."}}`, `{{local_time ...}}`,
# `{{urlencode ...}}`, `{{{{raw}}}}`). The run fails if the page stops showing one.
HELPERS = {
    "eval": 'eval "',
    "local_time": "local_time ",
    "urlencode": "urlencode ",
    "raw": "{{{{raw}}}}",
}

SOURCE_TERM = re.compile(r"(?<![\w.@-])source:(\([^)]*\)|[^\s()]+)")
SOURCE_NAME = re.compile(r"[A-Za-z0-9][\w.\-]*")
# A grok matcher with a name: `%{word:http.method}`, `%{date("..."):date_access}`,
# `%{data::keyvalue}` has none. The name's first character is a letter or an underscore.
GROK_NAME = re.compile(r"%\{\w+(?:\((?:[^()\"]|\"(?:[^\"\\]|\\.)*\")*\))?:([A-Za-z_][\w.\-]*)")


def toml_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def head_commit(source: Path) -> str | None:
    try:
        out = subprocess.run(
            ["git", "-C", str(source), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.stdout.strip()


def note_commit(path: Path, pinned: str) -> str:
    commit = head_commit(path) or pinned
    if commit != pinned:
        print(
            f"note: {path} is at {commit}, not the pinned {pinned}; "
            "update the pin when the new output is reviewed",
            file=sys.stderr,
        )
    return commit


def sources_of(query: str) -> list[str]:
    """The `source:` values a pipeline filter selects, in order."""
    names: list[str] = []
    for term in SOURCE_TERM.findall(query):
        values = SOURCE_NAME.findall(term.replace("OR", " ")) if term.startswith("(") else [term]
        names.extend(v for v in values if SOURCE_NAME.fullmatch(v))
    return names


def walk(processors: list[dict[str, object]]):
    for processor in processors:
        yield processor
        if processor.get("type") == "pipeline":
            yield from walk(processor.get("processors") or [])  # type: ignore[arg-type]


def attributes_of(document: dict[str, object]) -> set[str]:
    found: set[str] = set()
    for facet in document.get("facets") or []:  # type: ignore[union-attr]
        path = str(facet.get("path", "")).strip()
        if path and not path.startswith("@") and facet.get("source", "log") == "log":
            found.add(path)
    pipeline = document.get("pipeline") or {}
    for processor in walk(pipeline.get("processors") or []):  # type: ignore[union-attr]
        target = processor.get("target")
        if isinstance(target, str) and target and processor.get("targetType") != "tag":
            found.add(target.removeprefix("@"))
        grok = processor.get("grok")
        if isinstance(grok, dict):
            for rules in (grok.get("supportRules"), grok.get("matchRules")):
                if isinstance(rules, str):
                    found.update(GROK_NAME.findall(rules))
    return {a for a in found if re.fullmatch(r"[A-Za-z_][\w.\-]*", a)}


def read_sources(integrations: Path) -> list[dict[str, object]]:
    rows: list[dict[str, object]] = []
    seen: dict[str, str] = {}
    for path in sorted(integrations.glob("*/assets/logs/*.yaml")):
        if path.name.endswith("_tests.yaml"):
            continue
        document = yaml.safe_load(path.read_text(encoding="utf-8"))
        if not isinstance(document, dict) or "pipeline" not in document:
            raise SystemExit(f"{path}: not a pipeline file; read it before the catalogue does")
        pipeline_id = str(document["id"])
        query = str((document["pipeline"].get("filter") or {}).get("query", ""))
        names = sources_of(query) or [pipeline_id]
        for name in names:
            if name in seen:
                raise SystemExit(f"source {name!r} is selected by {seen[name]} and {pipeline_id}")
            seen[name] = pipeline_id
        rows.append(
            {
                "integration": path.parts[-4],
                "id": pipeline_id,
                "names": names,
                "attributes": sorted(attributes_of(document)),
            }
        )
    return rows


def render_sources(rows: list[dict[str, object]], commit: str) -> str:
    out = [
        "# Generated by scripts/engine/sync_datadog_sources.py. Do not edit.",
        f"# Source: {INTEGRATIONS}@{commit}, */assets/logs/<id>.yaml",
        "# BSD-3-Clause (LICENSE-BSD-3-Clause-integrations-core.txt, NOTICE). Facts only: the",
        "# source values and attribute paths of each pipeline; no sample or grok rule is copied.",
        "",
    ]
    for row in rows:
        names = ", ".join(toml_string(n) for n in row["names"])  # type: ignore[union-attr]
        attributes = ",\n".join(f"    {toml_string(a)}" for a in row["attributes"])  # type: ignore[union-attr]
        out.append("[[sources]]")
        out.append(f"integration = {toml_string(str(row['integration']))}")
        out.append(f"names = [{names}]")
        out.append(f"attributes = [\n{attributes}\n]" if attributes else "attributes = []")
        out.append("")
    return "\n".join(out)


def table_rows(text: str, heading: str, page: str) -> list[str]:
    """The first column of the table under the `## heading`, backticks and braces kept."""
    section = text.split(f"\n## {heading}\n", 1)
    if len(section) != 2:
        raise SystemExit(f"{page}: no '## {heading}' section")
    cells: list[str] = []
    for line in section[1].split("\n## ", 1)[0].splitlines():
        if line.startswith("| `{{"):
            cells.append(line.split("|")[1].strip().strip("`"))
    if not cells:
        raise SystemExit(f"{page}: no variable table under '## {heading}'")
    return cells


def read_variables(docs: Path) -> list[dict[str, object]]:
    texts = {name: (docs / page).read_text(encoding="utf-8") for name, page in PAGES.items()}
    rows: dict[tuple[str, str], dict[str, object]] = {}

    def add(name: str, kind: str, page: str, parameter: str = "") -> None:
        row = rows.setdefault(
            (name, kind), {"name": name, "kind": kind, "parameter": parameter, "pages": []}
        )
        if page not in row["pages"]:  # type: ignore[operator]
            row["pages"].append(page)  # type: ignore[union-attr]

    security = texts["security"]
    for cell in table_rows(security, "Template Variables", VARIABLES_PAGE):
        name = cell.removeprefix("{{").removesuffix("}}")
        if "<" in name:
            # `events_matched_per_query.<name_of_the_query>`: a variable per query name.
            add(name.split("<")[0].rstrip("."), "variable", "security", "query")
        else:
            add(name, "variable", "security")
    for page, heading in (
        ("security", "Conditional variables"),
        ("monitors", "Conditional variables"),
    ):
        for cell in table_rows(texts[page], heading, PAGES[page]):
            # `{{#is_priority 'value'}}`: the opening tag's name, without its arguments.
            name = cell.removeprefix("{{").removesuffix("}}").split()[0]
            add(name, "conditional", page)
    if "{{else}}" not in texts["monitors"]:
        raise SystemExit(f"{MONITORS_PAGE}: the page no longer shows `{{{{else}}}}`")
    add("else", "conditional", "monitors")
    for name, needle in HELPERS.items():
        shown = [page for page, text in texts.items() if needle in text]
        if "security" not in shown:
            raise SystemExit(f"{VARIABLES_PAGE}: the page no longer shows the {name} helper")
        for page in shown:
            add(name, "helper", page)
    return list(rows.values())


def render_variables(rows: list[dict[str, object]], commit: str) -> str:
    out = [
        "# Generated by scripts/engine/sync_datadog_sources.py. Do not edit.",
        f"# Source: {DOCS}@{commit}, {VARIABLES_PAGE} and {MONITORS_PAGE}",
        "# BSD-3-Clause (LICENSE-BSD-3-Clause.txt, NOTICE). Facts only: no description is copied.",
        "#",
        "# kind: `variable` (`{{severity}}`), `conditional` (`{{#is_match ...}}`: a prefix",
        "# `#` opens and `^` negates; `{{/name}}` closes) or `helper` (`{{eval ...}}`).",
        "# `parameter` is `query` for a variable that ends in a query name",
        "# (`events_matched_per_query.<name>`).",
        "# `pages` are the notification pages that document it: `security` (a Cloud SIEM rule's",
        "# message) and `monitors` (a monitor's, which adds `is_alert`, `is_recovery`, ...).",
        "# `else` is the monitors page's `{{else}}`.",
        "# The `{{@attribute}}` and `{{tag.name}}` forms are syntax, not rows.",
        "",
    ]
    for row in rows:
        out.append("[[variables]]")
        out.append(f"name = {toml_string(row['name'])}")
        out.append(f"kind = {toml_string(row['kind'])}")
        if row["parameter"]:
            out.append(f"parameter = {toml_string(row['parameter'])}")
        pages = ", ".join(toml_string(page) for page in row["pages"])  # type: ignore[union-attr]
        out.append(f"pages = [{pages}]")
        out.append("")
    return "\n".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--integrations", type=Path, required=True, help="an integrations-core checkout"
    )
    parser.add_argument("--docs", type=Path, required=True, help="a DataDog/documentation checkout")
    parser.add_argument("--check", action="store_true", help="fail if the output would change")
    args = parser.parse_args()
    outputs = {
        "sources.toml": render_sources(
            read_sources(args.integrations), note_commit(args.integrations, INTEGRATIONS_COMMIT)
        ),
        "template_variables.toml": render_variables(
            read_variables(args.docs), note_commit(args.docs, DOCS_COMMIT)
        ),
    }
    stale = False
    for name, text in outputs.items():
        target = OUT / name
        if args.check:
            current = target.read_text(encoding="utf-8") if target.exists() else ""
            if current != text:
                print(f"{target.relative_to(ROOT)} is stale: re-run the sync", file=sys.stderr)
                stale = True
            continue
        OUT.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        print(f"wrote {target.relative_to(ROOT)}")
    return 1 if stale else 0


if __name__ == "__main__":
    raise SystemExit(main())
