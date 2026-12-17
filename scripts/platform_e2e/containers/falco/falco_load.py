#!/usr/bin/env python3
"""Load every Sysdig rule opentide can generate into a real Falco (stdlib only).

Sysdig Secure runs Falco but cannot be self-hosted, so the nightly tier checks
what opentide would send against Falco itself. For each Tide rule that has a
`configurations.sysdig` block under tests/, crates/testdata/ (and the
conditions of crates/testdata/corpus/falco, wrapped in rules), this

  1. asks opentide for the request a deploy would send: `opentide --json deploy
     --dry-run --platform sysdig --file <rule>` and its `payloads.sysdig`
     (the `/api/secure/rules` body, with the block's macros and lists already
     expanded into the condition), once per tenant;
  2. writes it as a Falco rules file, as the body says it: a rule (`rule`,
     `desc`, `condition`, `output`, `priority`, `source`, `tags`, `exceptions`),
     or, for a tuning (`details.append`), a rule with `override: append`; the
     organisation's `[[macros]]` and `[[lists]]` of the workspace's
     `platforms/sysdig.toml` (what `deploy` creates around the rules) come
     first. Files are JSON, which Falco's YAML reader takes;
  3. runs `falco --validate` (`-V`) in the image of each version of pins.json,
     one process per case, with the default falcosecurity rules files loaded
     first, the plugin rules files after them and the plugins of pins.json
     configured, as the oracle in scripts/engine/oracles/falco/ does.

A case is `loaded`, `failed` (Falco's errors are kept), `skipped` (its Sysdig
`source` has no open-source Falco plugin: azure_platformlogs, azure_entra,
windows, guardduty) or `refused` (opentide's own compile refused it, which no
deploy would send). Cases under `/invalid/` directories are held against the
other way round: a failure there is expected and never fails the run. A refusal
by Falco is explained, and not a finding, when opentide's own `validate` refuses
the rule too, when it is one of the documented differences (a macro, list, rule
or event a Sysdig tenant may define, which opentide warns of), when opentide
warns `falco_newer_syntax` and the Falco is the oldest, or when known.json lists
it (a Sysdig-only field that Falco OSS cannot know). The exit status is 1 when
any other case failed on any version.

Usage:
    python3 -I falco_load.py --opentide <binary> --repo <opentide checkout> \\
        --work <dir> [--versions 0.45.2,0.40.0] [--report report.json]
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import urllib.request
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_text(encoding="utf-8"))

PRIORITY = {
    "emergency": "EMERGENCY",
    "alert": "ALERT",
    "critical": "CRITICAL",
    "error": "ERROR",
    "warning": "WARNING",
    "notice": "NOTICE",
    "info": "INFORMATIONAL",
    "debug": "DEBUG",
}
SOURCES: dict[str, str] = {k: v for k, v in PINS["sysdig_sources"].items() if not k.startswith("_")}
#: Where the Sysdig rules of the repository are (relative to its root).
SEARCH = ("tests", "crates/testdata")
SKIP_DIRS = {".git", "target", "node_modules", ".venv"}
#: The tenant file a loose rule is dry-run with (the golden fixtures' `lab`).
DEFAULT_TOML = "tests/golden/fixtures/deploy-tenants/.opentide/configurations/platforms/sysdig.toml"
CORPUS_FALCO = "crates/testdata/corpus/falco"
SYSDIG_BLOCK = re.compile(r"^  sysdig:\s*$", re.MULTILINE)


def log(message: str) -> None:
    print(f"[falco] {message}", file=sys.stderr)


# ----------------------------------------------------------------- pins


def fetch(url: str, sha256: str, cache: Path) -> Path:
    """`url` cached by its digest; a download that does not match is an error."""
    target = cache / sha256
    if target.is_file():
        return target
    with urllib.request.urlopen(url, timeout=120) as response:
        data = response.read()
    got = hashlib.sha256(data).hexdigest()
    if got != sha256:
        raise SystemExit(f"{url}: sha256 {got}, pinned {sha256}")
    cache.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return target


def prepare_plugins(scratch: Path, cache: Path, plugin_set: str) -> tuple[Path, list[str]]:
    """Unpack the plugins of a set of pins.json into `scratch/plugins`, and copy their
    rules files into `scratch/plugin-rules`; returns the directory and the
    rules files' names, in order."""
    plugins = scratch / "plugins"
    rules = scratch / "plugin-rules"
    plugins.mkdir(parents=True)
    rules.mkdir(parents=True)
    names: list[str] = []
    for name, plugin in PINS["plugin_sets"][plugin_set].items():
        archive = fetch(plugin["url"], plugin["sha256"], cache)
        with tarfile.open(fileobj=io.BytesIO(archive.read_bytes())) as tar:
            member = tar.getmember(plugin["library"])
            extracted = tar.extractfile(member)
            if extracted is None:
                raise SystemExit(f"{plugin['url']}: no {plugin['library']}")
            (plugins / plugin["library"]).write_bytes(extracted.read())
        if plugin["rules"]:
            file = plugin["rules"]
            shutil.copyfile(fetch(file["url"], file["sha256"], cache), rules / file["name"])
            names.append(file["name"])
        log(f"plugin {name} {plugin['version']} ({plugin_set})")
    return scratch, names


def plugin_config(plugin_set: str) -> str:
    """A config.d file loading every plugin (JSON, which Falco's YAML takes)."""
    sets = {k: v for k, v in PINS["plugin_sets"][plugin_set].items() if not k.startswith("_")}
    load = list(sets)
    entries: list[dict[str, Any]] = []
    for name, plugin in sets.items():
        entry: dict[str, Any] = {
            "name": name,
            "library_path": f"/e2e/plugins/{plugin['library']}",
            "init_config": "",
        }
        if name == "k8saudit":
            entry["open_params"] = "http://:9765/k8s-audit"
        elif plugin["source"]:
            entry["open_params"] = "/tmp/none"
        entries.append(entry)
    return json.dumps({"load_plugins": load, "plugins": entries}, indent=2) + "\n"


# ----------------------------------------------------------------- generate


def workspaces(repo: Path) -> dict[Path, list[Path]]:
    """Every rule file with a Sysdig block, under the directory that holds the
    `.opentide` of its workspace (or the rule's own directory for a loose
    file)."""
    found: dict[Path, list[Path]] = {}
    for base in SEARCH:
        for dirpath, dirnames, filenames in os.walk(repo / base):
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
            for filename in filenames:
                if not filename.endswith((".yaml", ".yml")):
                    continue
                path = Path(dirpath) / filename
                if "/.opentide/" in str(path) or "/cassettes/" in str(path):
                    continue
                try:
                    text = path.read_text(encoding="utf-8")
                except (UnicodeDecodeError, OSError):
                    continue
                if "configurations:" not in text or not SYSDIG_BLOCK.search(text):
                    continue
                root = next((p for p in path.parents if (p / ".opentide").is_dir()), path.parent)
                if root == repo:
                    root = path.parent
                found.setdefault(root, []).append(path)
    return found


def block_yaml(value: Any, indent: int = 0) -> str:
    """`value` as block-style YAML (strings as JSON strings, which are YAML
    double-quoted scalars). Not JSON: opentide's `validate` skips the query
    check of a rule written in flow style (see the report)."""
    pad = "  " * indent
    if isinstance(value, dict):
        lines = []
        for key, item in value.items():
            if isinstance(item, (dict, list)) and item:
                lines.append(f"{pad}{key}:\n{block_yaml(item, indent + 1)}")
            else:
                lines.append(f"{pad}{key}: {block_yaml(item)}")
        return "\n".join(lines)
    if isinstance(value, list):
        return "\n".join(
            f"{pad}- {block_yaml(item).lstrip()}"
            if not isinstance(item, (dict, list))
            else f"{pad}-\n{block_yaml(item, indent + 1)}"
            for item in value
        )
    return json.dumps(value) if not isinstance(value, dict) and value != {} else "{}"


def corpus_rules(repo: Path, out: Path) -> list[Path]:
    """Each valid condition of the Falco corpus as a Tide rule (the generator
    only sees rules): `crates/testdata/corpus/falco/*__valid.falco`, but the
    appended fragments, which are no condition on their own."""
    rules = out / "objects" / "rules"
    rules.mkdir(parents=True)
    made: list[Path] = []
    for index, path in enumerate(sorted((repo / CORPUS_FALCO).glob("*__valid.falco"))):
        if path.name.startswith("append_fragment"):
            continue
        lines = [
            ln for ln in path.read_text(encoding="utf-8").splitlines() if not ln.startswith("#")
        ]
        condition = "\n".join(lines).strip()
        rule = {
            "name": f"Corpus {path.stem}",
            "metadata": {
                "uuid": f"00000000-0000-4000-8777-{index:012d}",
                "schema": "rule::1.0",
                "version": 1,
                "created": "2026-01-01",
                "modified": "2026-01-02",
                "tlp": "clear",
                "author": "opentide e2e",
            },
            "description": f"The Falco corpus condition {path.name}.",
            "response": {"alert_severity": "Medium"},
            "configurations": {
                "sysdig": {
                    "enabled": True,
                    "schema": "platform::sysdig::1.0",
                    "status": "STAGING",
                    "condition": condition,
                }
            },
        }
        target = rules / f"{path.stem}.yaml"
        target.write_text(block_yaml(rule) + "\n", encoding="utf-8")
        made.append(target)
    return made


def definitions(toml_path: Path, tenant: str) -> list[dict[str, Any]]:
    """The organisation's Falco lists and macros that `deploy` creates on `tenant`
    (`[[lists]]`, `[[macros]]` of platforms/sysdig.toml), as Falco items."""
    if not toml_path.is_file():
        return []
    data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    items: list[dict[str, Any]] = []
    for kind in ("lists", "macros"):
        for entry in data.get(kind, []):
            if entry.get("enabled", True) is False:
                continue
            tenants = entry.get("tenants")
            if tenants and tenant not in tenants:
                continue
            if kind == "lists":
                item: dict[str, Any] = {"list": entry["name"], "items": entry.get("items", [])}
                if entry.get("append"):
                    item["override"] = {"items": "append"}
            else:
                item = {"macro": entry["name"], "condition": entry["condition"].strip()}
                if entry.get("append"):
                    item["override"] = {"condition": "append"}
            items.append(item)
    return items


def falco_rule(body: dict[str, Any]) -> dict[str, Any]:
    """The Falco rule a `/api/secure/rules` body stands for."""
    details = body["details"]
    condition = (details.get("condition") or {}).get("condition")
    exceptions = details.get("exceptions")
    if details.get("append"):
        rule: dict[str, Any] = {"rule": body["name"], "override": {}}
        if condition:
            rule["condition"] = condition
            rule["override"]["condition"] = "append"
        if exceptions:
            rule["exceptions"] = exceptions
            rule["override"]["exceptions"] = "append"
        return rule
    rule = {
        "rule": body["name"],
        "desc": body.get("description") or body["name"],
        "condition": condition,
        "output": details["output"],
        "priority": PRIORITY[details["priority"]],
        "source": SOURCES.get(details["source"], details["source"]),
        "tags": body.get("tags") or [],
    }
    if exceptions:
        rule["exceptions"] = exceptions
    return rule


def dry_run(opentide: str, workspace: Path, rule: Path) -> tuple[int, dict[str, Any]]:
    env = {
        **os.environ,
        "SYSDIG_SECURE_API_TOKEN": "e2e",
        "NO_COLOR": "1",
        "OPENTIDE_REPO_ROOT": str(workspace),
    }
    done = subprocess.run(
        [
            opentide,
            "--json",
            "deploy",
            "--dry-run",
            "--platform",
            "sysdig",
            "--strategy",
            "PREVIEW",
            "--strategy",
            "RELEASE",
            "--wide",
            "--keep-deprecated",
            "--file",
            str(rule.relative_to(workspace)),
        ],
        cwd=workspace,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    try:
        return done.returncode, json.loads(done.stdout)
    except json.JSONDecodeError:
        return done.returncode, {"message": (done.stdout + done.stderr)[:500]}


def validate(opentide: str, workspace: Path, rule: Path) -> dict[str, list[str]]:
    """What opentide says about the rule: the codes of its Falco and Sysdig
    findings (`falco_*`, `sysdig_*`) by severity, from `validate` (the errors
    that fail CI) and `lint` (the warnings, `falco_unknown_event` among them)."""
    env = {
        **os.environ,
        "SYSDIG_SECURE_API_TOKEN": "e2e",
        "NO_COLOR": "1",
        "OPENTIDE_REPO_ROOT": str(workspace),
    }
    found: dict[str, list[str]] = {"errors": [], "warnings": []}
    for command in ("validate", "lint"):
        done = subprocess.run(
            [opentide, "--json", command, "--file", str(rule.relative_to(workspace))],
            cwd=workspace,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        try:
            doc = json.loads(done.stdout)
        except json.JSONDecodeError:
            continue
        issues = doc.get("findings") or []
        report = doc.get("report") or {}
        issues = issues + (report.get("issues") or []) + (report.get("warnings") or [])
        for issue in issues:
            code = issue.get("code", "")
            if code.startswith(("falco_", "sysdig_")):
                found["errors" if issue.get("severity") == "error" else "warnings"].append(code)
    return found


def generate(opentide: str, repo: Path, work: Path) -> list[dict[str, Any]]:
    """Every case: its id, the rule file it came from, and either the Falco
    items to load or why there are none."""
    groups = workspaces(repo)
    corpus = work / "corpus-ws"
    corpus_files = corpus_rules(repo, corpus)
    if corpus_files:
        groups[corpus] = corpus_files
    default_toml = repo / DEFAULT_TOML
    cases: list[dict[str, Any]] = []
    for root, files in sorted(groups.items()):
        # A scratch workspace per group: its configuration, never its state.
        ws = (
            work
            / "ws"
            / re.sub(
                r"[^A-Za-z0-9]+", "_", str(root.relative_to(repo) if repo in root.parents else root)
            )
        )
        (ws / ".opentide" / "configurations").mkdir(parents=True)
        if (root / ".opentide" / "configurations").is_dir():
            shutil.copytree(
                root / ".opentide" / "configurations",
                ws / ".opentide" / "configurations",
                dirs_exist_ok=True,
            )
        toml_path = ws / ".opentide" / "configurations" / "platforms" / "sysdig.toml"
        if not toml_path.is_file():
            toml_path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(default_toml, toml_path)
        (ws / "objects" / "rules").mkdir(parents=True)
        for file in files:
            shutil.copyfile(file, ws / "objects" / "rules" / file.name)
        for file in sorted(files):
            label = (
                str(file.relative_to(repo)) if repo in file.parents else str(file.relative_to(work))
            )
            target = ws / "objects" / "rules" / file.name
            code, doc = dry_run(opentide, ws, target)
            payloads = (doc.get("payloads") or {}).get("sysdig") or []
            base = {
                "file": label,
                "invalid_group": "/invalid/" in label,
                "opentide": validate(opentide, ws, target),
            }
            if code != 0 or not payloads:
                reason = (
                    (doc.get("failure") or {}).get("message")
                    or doc.get("message")
                    or "no request compiled"
                )
                if code == 0:
                    reason = (
                        "no request is sent for the rule ("
                        + str(doc.get("message", ""))[:120]
                        + ")"
                    )
                cases.append(
                    {**base, "id": label, "status": "refused", "detail": str(reason)[:400]}
                )
                continue
            for payload in payloads:
                for tenant, body in (payload.get("bodies") or {}).items():
                    if body is None:
                        continue
                    source = body["details"].get("source", "syscall")
                    items = [*definitions(toml_path, tenant), falco_rule(body)]
                    case = {
                        **base,
                        "id": f"{label}@{tenant}",
                        "tenant": tenant,
                        "name": body["name"],
                        "tuning": bool(body["details"].get("append")),
                        "sysdig_source": source,
                        "falco_source": SOURCES.get(source),
                        "items": items,
                    }
                    if not body["details"].get("append") and source not in SOURCES:
                        case["status"] = "skipped"
                        case["detail"] = f"source {source}: no open-source Falco plugin"
                    cases.append(case)
    return cases


# ----------------------------------------------------------------- falco


def run_falco(
    version: str,
    cases: list[dict[str, Any]],
    work: Path,
    plugins: Path,
    rule_names: list[str],
    cache: Path,
) -> dict[str, Any]:
    """`falco --validate` on every case with items, in the image of `version`;
    the verdicts by case index."""
    pin = PINS["versions"][version]
    image = f"{pin['image']}@{pin['digest']}"
    scratch = Path(tempfile.mkdtemp(prefix=f"falco-{version}-", dir=work))
    (scratch / "cases").mkdir()
    defaults = ""
    for file in pin["default_rules"]:
        shutil.copyfile(fetch(file["url"], file["sha256"], cache), scratch / file["name"])
        defaults += f" -V /w/{file['name']}"
    for name in rule_names:
        shutil.copyfile(plugins / "plugin-rules" / name, scratch / name)
        defaults += f" -V /w/{name}"
    (scratch / "plugins.yaml").write_text(plugin_config(pin["plugin_set"]), encoding="utf-8")
    ids: list[str] = []
    for index, case in enumerate(cases):
        if "items" not in case or case.get("status") == "skipped":
            continue
        cid = f"c{index:04d}"
        ids.append(cid)
        (scratch / "cases" / f"{cid}.yaml").write_text(
            json.dumps(case["items"], indent=1) + "\n", encoding="utf-8"
        )
    (scratch / "ids.txt").write_text("\n".join(ids) + "\n", encoding="utf-8")
    (scratch / "run.sh").write_text(
        "mkdir -p /tmp/out\n"
        'xargs -n 1 -P "$JOBS" sh -c \'falco -o json_output=true'
        + defaults
        + ' -V "/w/cases/$1.yaml" > "/tmp/out/$1" 2>/tmp/out/$1.err; exit 0\' _ < /w/ids.txt\n'
        "for id in $(cat /w/ids.txt); do\n"
        '  printf "@@%s\\n" "$id"; cat "/tmp/out/$id"; printf "\\n"\n'
        "done\n",
        encoding="utf-8",
    )
    jobs = str(os.cpu_count() or 1)
    out = subprocess.run(
        [
            "docker",
            "run",
            "--rm",
            "--network",
            "none",
            "-e",
            f"JOBS={jobs}",
            "-v",
            f"{scratch}:/w:ro",
            "-v",
            f"{plugins / 'plugins'}:/e2e/plugins:ro",
            "-v",
            f"{scratch / 'plugins.yaml'}:/etc/falco/config.d/zz-e2e-plugins.yaml:ro",
            "--entrypoint",
            "sh",
            image,
            "/w/run.sh",
        ],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    verdicts: dict[str, Any] = {}
    for chunk in out.split("@@")[1:]:
        head, _, body = chunk.partition("\n")
        line = next((ln for ln in body.splitlines() if ln.startswith("{")), None)
        if line is None:
            verdicts[head] = {
                "loaded": False,
                "errors": [{"code": "NO_OUTPUT", "message": body.strip()[:600]}],
                "warnings": [],
            }
            continue
        results = json.loads(line)["falco_load_results"]
        ours = next((r for r in results if r["name"].endswith(f"/{head}.yaml")), None)
        errors = [
            {"code": e["code"], "message": e["message"], "file": Path(r["name"]).name}
            for r in results
            for e in r["errors"]
        ]
        verdicts[head] = {
            "loaded": all(r["successful"] for r in results),
            "errors": errors,
            "warnings": [
                {"code": w["code"], "message": w["message"]}
                for w in (ours or {}).get("warnings", [])
            ],
        }
    return {f"c{index:04d}": verdicts.get(f"c{index:04d}") for index in range(len(cases))}


# ----------------------------------------------------------------- verdicts

#: A Falco refusal that opentide's own warning accounts for: a name or event a
#: Sysdig tenant may define (docs/engine/FALCO.md, "Known differences").
DOCUMENTED = (
    ("Undefined macro", "falco_unknown_macro"),
    ("Undefined list", "falco_unknown_list"),
    ("but no rule by that name already exists", "falco_unknown_rule"),
    ("unknown event type", "falco_unknown_event"),
)
KNOWN = json.loads((HERE / "known.json").read_text(encoding="utf-8"))["cases"]


def explain(case: dict[str, Any], verdict: dict[str, Any], version: str) -> str | None:
    """Why a refusal by Falco is not a finding, or None when it is one."""
    errors = case["opentide"]["errors"]
    warnings = case["opentide"]["warnings"]
    messages = " ".join(e["message"] for e in verdict["errors"])
    if errors:
        return "opentide validate refuses it too: " + ", ".join(sorted(set(errors)))
    for needle, code in DOCUMENTED:
        if needle in messages and code in warnings:
            return f"documented difference: opentide warns {code}"
    oldest = PINS["versions"][version]["role"].startswith("oldest")
    if "falco_newer_syntax" in warnings and oldest:
        return "opentide warns falco_newer_syntax: the syntax needs a newer libsinsp"
    if oldest and re.search(r"Undefined (macro|list)", messages):
        return (
            "skew: a macro or list of newer falcosecurity default rules, absent from the oldest's"
        )
    for known in KNOWN:
        if known["case"] in case["id"] and version in known.get("versions", [version]):
            return "known: " + known["reason"]
    return None


# ----------------------------------------------------------------- main


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--opentide", required=True, help="the opentide binary")
    parser.add_argument("--repo", type=Path, required=True, help="the opentide checkout")
    parser.add_argument("--work", type=Path, required=True, help="a scratch directory (created)")
    parser.add_argument(
        "--versions", help="Falco versions, comma-separated (default: every one of pins.json)"
    )
    parser.add_argument("--report", type=Path, help="write every verdict as JSON")
    parser.add_argument("--cache", type=Path, help="download cache (default: <work>/cache)")
    args = parser.parse_args()
    repo = args.repo.resolve()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    cache = (args.cache or work / "cache").resolve()
    run = Path(tempfile.mkdtemp(prefix="run-", dir=work))
    versions = args.versions.split(",") if args.versions else list(PINS["versions"])

    cases = generate(args.opentide, repo, run)
    runnable = [c for c in cases if "items" in c and c.get("status") != "skipped"]
    log(
        f"{len(cases)} cases: {len(runnable)} to load, "
        f"{sum(c.get('status') == 'skipped' for c in cases)} skipped (no plugin), "
        f"{sum(c.get('status') == 'refused' for c in cases)} refused by opentide"
    )
    prepared: dict[str, tuple[Path, list[str]]] = {}
    report: dict[str, Any] = {"versions": {}, "cases": []}
    failed_any = False
    for version in versions:
        pin = PINS["versions"][version]
        log(f"Falco {version} (libs {pin['libs']}, {pin['role']})")
        plugin_set = pin["plugin_set"]
        if plugin_set not in prepared:
            prepared[plugin_set] = prepare_plugins(run / f"pl-{plugin_set}", cache, plugin_set)
        plugins, rule_names = prepared[plugin_set]
        verdicts = run_falco(version, cases, run, plugins, rule_names, cache)
        summary = {"loaded": 0, "failed": 0, "failed_expected": 0, "skipped": 0, "refused": 0}
        for index, case in enumerate(cases):
            verdict = verdicts[f"c{index:04d}"]
            if case.get("status") in ("skipped", "refused"):
                summary[case["status"]] += 1
                state = case["status"]
            elif verdict and verdict["loaded"]:
                summary["loaded"] += 1
                state = "loaded"
            else:
                state = "failed"
                why = (
                    explain(case, verdict or {"errors": []}, version)
                    if not case["invalid_group"]
                    else "invalid fixture"
                )
                summary["failed_expected" if why else "failed"] += 1
                if verdict is not None:
                    verdict["explained"] = why
                if not why:
                    failed_any = True
                    first = (verdict or {"errors": [{"message": "no verdict"}]})["errors"][:2]
                    print(
                        f"FAIL Falco {version}: {case['id']} ({case.get('name')}): "
                        + "; ".join(e["message"] for e in first),
                        file=sys.stderr,
                    )
            entry = next((r for r in report["cases"] if r["id"] == case["id"]), None)
            if entry is None:
                entry = {k: v for k, v in case.items() if k != "items"}
                entry["falco"] = {}
                report["cases"].append(entry)
            entry["falco"][version] = {"state": state, **(verdict or {})}
        report["versions"][version] = {
            **summary,
            "libs": pin["libs"],
            "role": pin["role"],
            "cases": len(cases),
        }
        log(f"Falco {version}: " + ", ".join(f"{k} {v}" for k, v in summary.items()))
        by_source: dict[str, dict[str, int]] = {}
        invalid = [0, 0]
        for index, case in enumerate(cases):
            row = report["cases"][index]["falco"][version]["state"]
            if case["invalid_group"]:
                invalid[0] += 1
                invalid[1] += row == "failed"
                continue
            plugin = case.get("falco_source") or case.get("sysdig_source") or "-"
            by_source.setdefault(plugin, {}).setdefault(row, 0)
            by_source[plugin][row] += 1
        for plugin, states in sorted(by_source.items()):
            log(f"  {plugin:15} " + ", ".join(f"{k} {v}" for k, v in sorted(states.items())))
        log(f"  invalid fixtures: Falco refused {invalid[1]} of {invalid[0]}")
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 1 if failed_any else 0


if __name__ == "__main__":
    raise SystemExit(main())
