"""Print the built-in action catalog of the reference mapping as RFC 0026's Appendix C table.

    uv run python scripts/splunk_lab/catalog_doc.py [--json]

`--json` prints the same rows for the design page.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).parent))
from mapping import CATALOG, COMMON

TRIGGERED_ALERTS = {
    "label": "Add to Triggered Alerts",
    "stem": "alert.track = 1",
    "params": [("severity", "medium", "alert.severity"), ("expires", "24h", "alert.expires")],
}


def shown(value: Any) -> str:
    if value is True or value is False:
        return "true" if value else "false"
    if value in ("", None, [], {}):
        return '""'
    return str(value)


def rows() -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = [
        {
            "action": "triggered_alerts",
            "label": TRIGGERED_ALERTS["label"],
            "layer": "core",
            "stem": TRIGGERED_ALERTS["stem"],
            "since": None,
            "params": [
                {
                    "name": n,
                    "default": d,
                    "setting": s,
                    "required": False,
                    "scope": "search",
                    "since": None,
                }
                for n, d, s in TRIGGERED_ALERTS["params"]
            ],
        }
    ]
    for name, entry in CATALOG.items():
        stem = f"action.{name}.param." if entry["custom"] else f"action.{name}."
        out.append(
            {
                "action": name,
                "label": entry["label"],
                "layer": "es" if entry.get("es") else "core",
                "stem": stem + "*",
                "since": entry.get("since"),
                "params": [
                    {
                        "name": key,
                        "default": shown(spec["default"]),
                        "allowed": spec["allowed"],
                        "type": spec["type"],
                        "required": spec["required"],
                        "scope": spec["scope"],
                        "since": spec["since"],
                    }
                    for key, spec in entry["params"].items()
                ],
            }
        )
    return out


def markdown() -> str:
    lines = [
        "| Action | Splunk Web label | Settings | Parameters (`*` required, default in parentheses)"
        " | Tenant-scope parameters |",
        "|---|---|---|---|---|",
    ]
    for row in rows():

        def cell(p: dict[str, Any]) -> str:
            star = "*" if p["required"] else ""
            since = f", {p['since']}+" if p["since"] else ""
            return f"`{p['name']}`{star} ({p['default']}{since})"

        own = [cell(p) for p in row["params"] if p["scope"] == "search"] or ["none"]
        server = [cell(p) for p in row["params"] if p["scope"] != "search"] or ["none"]
        name = f"`{row['action']}`" + (" (ES)" if row["layer"] == "es" else "")
        name += f", {row['since']}+" if row["since"] else ""
        cells = [name, row["label"], f"`{row['stem']}`", ", ".join(own), ", ".join(server)]
        lines.append("| " + " | ".join(cells) + " |")
    common = ", ".join(f"`{k}`" for k in COMMON)
    lines += [
        "",
        f"Every action except `triggered_alerts` also takes {common} at `action.<name>.<key>`;"
        " they are tenant-scope.",
    ]
    return "\n".join(lines)


if __name__ == "__main__":
    print(json.dumps(rows(), indent=1) if "--json" in sys.argv else markdown())
