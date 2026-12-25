---
title: "Tutorial: your first detection"
description: Build a complete threat → objective → rule chain, validate it, fix an error, and dry-run a deploy — end to end.
---

# Tutorial: your first detection

The [quickstart](./quickstart.md) runs commands against an existing repo. This tutorial is different: you will **author a real detection chain from nothing** and take it through the whole lifecycle. By the end you will have a threat, an objective, and a Sentinel rule that reference each other, pass validation, and are ready to deploy.

Budget 15–20 minutes. You need Python 3.11+ and `opentide` installed — see [Installation](./installation.md).

<Callout type="info">
Everything here mirrors the conformance [fixtures](https://github.com/opentidehq/specifications/blob/main/fixtures/valid). If you get stuck, those files are known-good references.
</Callout>

## 1. Scaffold a repository

```bash
opentide setup --yes \
  --name "Tutorial Detections" \
  --org "Example Corp" \
  --platform sentinel \
  --path ./tutorial-detections

cd tutorial-detections
export OPENTIDE_REPO_ROOT="$PWD"
```

You now have `objects/{threats,objectives,rules}/`, a `.opentide/` config directory, and platform scaffolding. See [Repository setup](./repository-setup.md) for what each piece is.

`--org` also wrote `.opentide/configurations/organisation.toml`, the only place `opentide new` takes `metadata.organisation` from. The objects below name uuid `00000000-0000-4000-8000-000000000099`; to have `new` write the same, put it in that file's `uuid`.

## 2. Generate the framework artifacts

Generate the editor's schemas and templates, the docs and the exports. Validation does not need them (`opentide validate` checks objects against the models compiled into opentide); the editor reads the schemas and snippets, and `opentide new` would generate what it needs on first use:

```bash
opentide generate
```

On the new, empty repository:

```text illustrative
✓ docs · 4 files · 0.1s · docs/
✓ exports · 3 files · 0.0s · .opentide/exports/
✓ vocabularies · 0 files · 0.0s
✓ templates · 5 files · 0.0s · .opentide/templates/
✓ schemas · 8 files · 0.5s · .opentide/
✓ snippets · 1 file · 0.0s · .vscode/
✓ Generated 21 files in 0.6s · 6 phases
```

Once the threat, objective and rule of the next steps exist, `docs` writes a page for each of them too (7 files, 24 in all).

This is the output with `--no-color`, in a pipe or in CI: one line per finished phase, with the files it wrote, how long it took and where they went, then the outcome line. At a terminal the phases draw as a live checklist with a spinner on the running one. Phase lines go to stderr and the outcome line to stdout, so `opentide generate > log.txt` keeps the phases on your terminal. Artifacts land in `.opentide/templates/`, `.opentide/schemas/`, and the IDE router at `.opentide/schemas/opentide.schema.json`.

Install the opentide VS Code extension (`opentide.opentide-vscode`, which bundles opentide) with `code --install-extension opentide.opentide-vscode`; `opentide setup vscode` recommends it to your team in `.vscode/extensions.json`. With it, VS Code checks the YAML under `objects/` as you type, against the schema revision each object names in `metadata.schema`.

## 3. Author the threat

Create `objects/threats/simulated-actor.yaml`:

```yaml
name: Simulated Actor
criticality: High
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  schema: threat::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
threat:
  description: Simulated threat actor exercising credential access
  severity: Substantial incident
  impact:
    - Data Breach
  leverage:
    - Information Gathering
  viability: Likely
  terrain: Endpoint workstations and user devices.
  surface:
    - OS::Windows::Desktop
  mitre_attack:
    - T1059
  actors:
    - name: att&ck::G0006
```

`threat.impact` and `threat.leverage` are lists with one vocabulary name per item. Add another `- …` line for each extra name; a single string, or several names joined with `;`, fails validation.

`threat.actors` is a list of **objects**. `name` is a scoped actors-vocabulary ID (`att&ck::G0006` is APT1). Optional `sighting` and `references` record why that actor is attributed. `opentide generate` enriches `name` when it writes the objects export.

<Callout type="warn">
Generate real UUIDs for your own content (`uuidgen`; PowerShell `[guid]::NewGuid()`). The zero-padded UUIDs here match the fixtures so the tutorial is easy to follow — never hand-copy UUIDs into real objects.
</Callout>

## 4. Author the objective

The objective covers the threat (by UUID) and declares the signals that satisfy it. Create `objects/objectives/credential-access-objective.yaml`:

```yaml
name: Credential Access Objective
metadata:
  uuid: 00000000-0000-4000-8002-000000000001
  schema: objective::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
objective:
  priority: High
  type: Threat
  description: Detect credential access techniques
  composition:
    strategy: Combined
    description: Compose signals for credential access detection
  threats:
    - 00000000-0000-4000-8001-000000000001   # the threat from step 3
  signals:
    - name: Suspicious logon signal
      uuid: 00000000-0000-4000-8099-000000000001
      description: Suspicious authentication activity
      severity: Medium
      methodology: Statistical
      entities: [Host::Hostname]
      data:
        availability: Complete
        requirements: Security event logs
```

## 5. Author the rule

The rule implements the objective (via `detection_model`) and carries a Sentinel query. Create `objects/rules/sentinel-kql-rule.yaml`:

```yaml
name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
description: Detects credential access via suspicious process creation
status: STAGING
severity: High
techniques: [T1059]
detection_model: 00000000-0000-4000-8002-000000000001   # the objective from step 4
response:
  alert_severity: High
configurations:
  sentinel:
    enabled: true
    name: Sentinel KQL Rule
    status: STAGING
    query: |
      SecurityEvent
      | where EventID == 4688
      | take 1
    scheduling:
      frequency: PT1H
      lookback: PT2H
    alert:
      title: Sentinel KQL Rule
      suppression: false
    grouping:
      event: SingleAlert
      alert:
        enabled: false
```

Validation accepts a Sentinel block without `grouping`, but a deploy needs `grouping.event` and `grouping.alert`, so the rule sets both. See the [Sentinel platform contract](/docs/specifications/specs/platforms/sentinel-1.0/).

## 6. Validate

```bash
opentide validate --strict
opentide lint --strict
```

On success the CLI logs that all content passed validation (exit `0`). Filenames must match `slugify(name)` (for example `sentinel-kql-rule.yaml`) and recommended `metadata.author` / `metadata.organisation` must be present. For a machine-readable report:

```bash
opentide --json validate
```

```json output-of="opentide --json validate"
{
  "checks": {
    "id-uniqueness": { "check": "id-uniqueness", "status": "passed" },
    "uuid-format": { "check": "uuid-format", "status": "passed" },
    "schema": { "check": "schema", "status": "passed" },
    "configuration": { "check": "configuration", "status": "passed" },
    "queries": { "check": "queries", "status": "passed" }
  },
  "report": {
    "ok": true,
    "issues": [],
    "warnings": [],
    "stats": { "objects_checked": 3, "wall_ms": "..." }
  },
  "workspace": "...",
  "ok": true,
  "status": "passed",
  "message": "Validation passed"
}
```

See [`validate`](../cli/validate.md).

## 7. Break it on purpose

Understanding failure output is half the job. Change the rule's `detection_model` to a UUID that does not exist:

```yaml
detection_model: 00000000-0000-4000-8002-DEADBEEF0000
```

Re-run:

```bash
opentide validate
```

Each finding prints as a code frame: its code, the file, line and column, the line itself with the value underlined, and what to do. A dangling `detection_model` is an `invalid_ref` from the cross-object reference check (not the threat chaining check). The process exits `1`, and the last line counts the errors (`✗ 1 error in 1 file · 3 objects checked · 1 query · 0.9s`):

```text output-of="opentide validate" exit=1 state=dangling-reference
error[invalid_ref]: Unknown objective or signal reference "00000000-0000-4000-8002-DEADBEEF0000"
   ╭─▶ objects/rules/sentinel-kql-rule.yaml:17:18
   │
16 │ techniques: [T1059]
17 │ detection_model: 00000000-0000-4000-8002-DEADBEEF0000   # the objective from step 4
   │                  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━ no object has this id
   │
   ╰─ help: opentide info objectives lists the ones that exist
```

`opentide explain invalid_ref` says what the code means and how to fix it. With `--json`, the same finding is in `report.issues` with `line`, `column`, `help` and `explain`. This is the **dangling reference** anti-pattern from the [object model](./concepts/object-model.md#anti-patterns-to-avoid). Restore the correct UUID and validation passes again.

## 8. Check the coverage graph

```bash
opentide info
opentide --json info --technique T1059 coverage
```

`info` reports the package version, your object counts, and each platform's deploy/validate capabilities. The coverage query returns the same payload plus a `coverage` object listing the rules that cover T1059, trimmed here to that key. Your rule lists T1059 in its own `techniques`, so it is under `own`; a rule that lists none would still count, under `inherited`, through its objective's or threat's techniques:

```json output-of="opentide --json info --technique T1059 coverage"
{
  "coverage": {
    "technique": "T1059",
    "rules": ["00000000-0000-4000-8003-000000000001"],
    "count": 1,
    "own": ["00000000-0000-4000-8003-000000000001"],
    "inherited": [],
    "matched_techniques": ["T1059"]
  }
}
```

Coverage counts rules only; the objective and threat your rule links to are not listed. To see the chain itself, use the Mermaid diagram in [`generate docs`](../cli/generate.md) output or the MCP `get_chaining` tool. See [`info`](../cli/info.md).

## 9. Validate the query and dry-run the deploy

Sentinel supports query validation. A bare `validate query` checks the KQL offline, with the analysis engine that ships with opentide: no tenant, no credentials. A typo such as `wher` would print a code frame at the query line and exit `1`:

```bash
opentide validate query --platform sentinel
```

```text output-of="opentide validate query --platform sentinel"
✓ 1 query valid
```

`--live` sends the catalogue queries to Azure Monitor. That needs tenant credentials; the Sentinel connector is part of opentide, with no SDK to install. Then dry-run the deploy. The rule's status is `STAGING`, one of the default statuses, which maps to the `PREVIEW` strategy, so a `PREVIEW` run deploys it. `--all` reads every rule file instead of only the ones the last commit changed:

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```text output-of="opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all"
Deploy plan · strategy PREVIEW · 1 platform, 0 tenants · dry run, nothing is sent

sentinel · 0 tenants
  + create or update  Sentinel KQL Rule  …000000000001  status STAGING

Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete
  help: add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
warning: sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop
dry run, nothing sent
```

`--dry-run` selects the rules without touching the platform. In CI, the pull request job runs `--strategy PREVIEW` and the default-branch job `--strategy RELEASE`; see [Statuses, strategies and tenants](./concepts/statuses-and-strategies.md). This scaffold still has `[[tenants]]` commented out, so the dry-run warns that a real deploy would stop and leaves Sentinel out of `deployed` until you uncomment a tenant. The plan lists each rule with what a deploy would do to it: Sentinel writes a rule by its UUID, so opentide cannot tell a create from an update without asking Sentinel and says `create or update`. `opentide --json deploy --platform sentinel --dry-run --strategy PREVIEW --all` returns the selected rules, the tenants each would reach, and a payload preview for each rule (see [`deploy` output](../cli/deploy-results.md#output)). A real deploy needs [credentials](./configuration.md#credentials); remove `--dry-run` when you are ready.

## 10. Generate documentation

```bash
opentide generate docs
```

This renders wiki-style markdown for each object under `docs/rules`, `docs/objectives`, and `docs/threats`, including a Mermaid diagram of the chain you just built. See [`generate docs`](../cli/generate.md).

## What you built

```mermaid
flowchart LR
  Rule["Sentinel KQL Rule<br/>rule::1.0 · STAGING"] -->|detection_model| Objective["Credential Access<br/>objective::1.0"]
  Objective -->|threats| Threat["Simulated Actor<br/>threat::1.0"]
```

## Next steps

- [Detection-as-code](./workflows/detection-as-code.md) — the daily authoring and review loop.
- [CI/CD](./workflows/ci-cd.md) — gate this validation on every pull request.
- [Configuration](./configuration.md) — real credentials, statuses, and promotion.
- [Troubleshooting](./troubleshooting.md) — when a step above does not behave.
