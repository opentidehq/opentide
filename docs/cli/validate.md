---
title: opentide validate
description: Object validation (schema, UUIDs, uniqueness, configuration, queries) and platform query validation.
---

# opentide validate

Validates detection objects and their queries: does the catalogue deploy? `validate` reports what a platform or opentide would reject. Style that would not stop a deploy (a slow query shape, a missing recommended key) is [`opentide lint`](./lint.md)'s.

## Object validation (default)

```bash
opentide validate
opentide validate --strict
opentide validate --file objects/rules/example.yaml
opentide validate --uuid <uuid> --uuid <uuid2>
opentide validate --type rule
opentide validate --check schema
opentide validate --fix
opentide validate --fix --dry-run
opentide validate --watch
opentide validate --queries warn
opentide validate --queries off
opentide validate --check queries
```

### Options

| Flag | Purpose |
|------|---------|
| `--check` | Run a single check: `id-uniqueness`, `uuid-format`, `schema`, `configuration`, `cve`, `sharing-config`, `queries` |
| `--queries` | How the `queries` check reports a query the platform would reject: `error` (the default), `warn` (a warning: the run passes unless `--strict`) or `off` (queries are not checked). See [Queries](#queries) |
| `--file` | Validate one YAML file — repo-relative path, absolute path, or bare file name (see [Selecting a file](#selecting-a-file)). Repeatable: each `--file` adds a file to the scope |
| `--uuid` | Validate specific UUIDs (repeatable) |
| `--type` | Filter by object type (repeatable) |
| `--strict` | Treat warnings as failures (exit `1`), except `platform_not_enabled`, and fail a full run that finds no detection objects ([Which workspace was checked](#which-workspace-was-checked)) |
| `--allow-empty` | With `--strict` (refused without it): pass a full run that finds no detection objects in a workspace. A folder that is not a workspace still fails. The commit hook `opentide setup hooks` writes passes it, so a new repository commits before its first object |
| `--fix` | Apply every safe fix, then validate again (see [Fixing typos](#fixing-typos---fix)) |
| `--dry-run` | With `--fix`: print the edits as a unified diff and change nothing |
| `--watch` | Validate again each time an object file is saved, until Ctrl-C (see [Watching](#watching---watch)) |
| `--format` | `text` (code frames, the default), `sarif` (SARIF 2.1.0 for code scanning) or `codequality` (GitLab Code Quality). See [Reports and CI annotations](#reports-and-ci-annotations) |
| `--output` | Write the `--format` report to this file and still print the code frames. Without it the report is all of stdout. Required with `--json`. Needs `--format sarif` or `codequality`: with `text` it exits `2` |

`--strict` fails warning runs with exit `1`. Without it, warnings are reported in output and the process still exits `0`. One warning is an exception, which `--strict` reports without failing: `platform_not_enabled` (see [Platforms this workspace has not enabled](#platforms-this-workspace-has-not-enabled)). The Microsoft Defender advisories `microsoft_defender_no_entities` and `microsoft_defender_impacted_asset_identifier` fail it like any other warning, and the limits Graph enforces on an alert, `microsoft_defender_custom_details_limit` and `microsoft_defender_placeholder_limit`, are errors. Validation failures in `--json` mode include the complete report before the process exits.

`configuration` runs by default on a full run. It checks every merged configuration file the CLI reads (`paths.toml`, `deployment.toml`, `visibility.toml`, `documentation.toml`, and each built-in `platforms/<id>.toml`) against its [model](../sdk/configuration.md), so a misspelt key fails `validate` instead of the next `deploy` or `generate docs`. Each issue's `context.file` names the file and `field_path` the key, for example `unknown_key` at `promotion.enabeld` in `deployment.toml`. A `visibility.toml` log source is one dataset, named by its `name`; a 0.20.0 dataset key (`tables = [...]`, `ecs`) fails with a message that says what to do instead ([upgrading from 0.20.0](../usage/configuration.md#upgrading-from-0200)). A platform file's `[[modifiers]]` are read as a deploy reads them: a 1.2.0 `modifications` table is [`modifier_legacy_syntax`](./diagnostics.md#modifier_legacy_syntax), any other fault [`modifier_invalid`](./diagnostics.md#modifier_invalid), and the `schema` check reports a rule a modifier leaves invalid on one tenant as [`modifier_invalid_block`](./diagnostics.md#modifier_invalid_block) ([Modifiers](../usage/configuration.md#modifiers)). A malformed `[[responders]]` entry and an undeclared visibility asset are warnings, as the loaders skip them; a run narrowed with `--file`, `--uuid` or `--type` skips this check unless `--check configuration` asks for it. Values are never printed.

`sharing-config` is off unless you pass `--check sharing-config`. It checks the merged `sharing.toml`: required MISP fields, block names, unknown keys, `max_tlp`, organisation UUIDs, object types, and a `sharing/` configuration directory. `opentide share push` runs the same check. A literal API key is a warning and is never printed.

Without `--json`, each issue and warning prints as a code frame, grouped by file and ordered by line: `severity[code]: message`, the path with `:line:column`, the line from the file, highlighted, with the value underlined (a line longer than 400 characters is shown in part around the value, with `…` where it goes on), and `help` and `note` lines. One line then counts them: `✓ 3 objects valid · 0.9s`, or `✗ 2 errors in 1 file · 3 objects checked · 0.9s` on stderr. A note (a finding worth knowing that is not wrong) prints only with the global [`--verbose`](./global-options.md): without it the line still counts the notes and is followed by the same command with `--verbose`. `--json` and the reports always include notes, `validate query` prints them the same way, and `--watch` shows every finding. A typo in a vocabulary value:

```text illustrative
error[vocab_unknown]: "clearr" is not a TLP value
  ╭─▶ objects/rules/sentinel-kql-rule.yaml:8:8
  │
7 │   modified: 2026-01-02
8 │   tlp: clearr
  │        ━━━━━━ not in tlp::1.0
  │
  ╰─ help: did you mean "clear"?

✗ 1 error in 1 file · 3 objects checked · 0.9s
→ opentide explain vocab_unknown · how to fix it
→ opentide validate · check again
```

The sample is illustrative because the outcome line carries the run time. A failed run ends with what to run next, the page of the first finding's code and `validate` again; `--json` lists them under `next_actions`. A value that differs from an allowed one only in case or in its separators (`AMBER`, `localised_incident`) gets a `safe` fix. On a terminal, a long message wraps between words and a long path is shortened in the middle with `…`. Paths are relative to the current directory when you run inside it, otherwise to the workspace; in a terminal they are links your editor opens (`OPENTIDE_LINKS=file|vscode|cursor|none` picks the scheme). `opentide explain <code>` prints what a code means and how to fix it; [Diagnostic codes](./diagnostics.md) lists them all.

One cause is one finding: a dangling reference such as `detection_model` is reported as `invalid_ref` only, not also as `vocab_unknown`.

### Reports and CI annotations

```bash
opentide validate --strict --format sarif --output opentide-reports/validate.sarif
opentide validate --format codequality > gl-code-quality-report.json
```

`--format sarif` writes SARIF 2.1.0: one run whose rules are the [diagnostic codes](./diagnostics.md), each with its `opentide explain` page as help, and one result per finding with its region (columns count Unicode code points), the object's UUID as its logical location and, for a vocabulary typo, its fix. `--format codequality` writes the Code Climate JSON GitLab reads from `artifacts:reports:codequality`. Paths are relative to the CI checkout when opentide runs in CI, else to the workspace. A finding that names no file is left out of both. The exit code is the same as without `--format`.

In a GitHub Actions or Azure Pipelines job, each finding is also written to stdout as an annotation (`::error file=…,line=…,col=…,title=<code>::<message>`, or `##vso[task.logissue …]`), and the outcome line and a table of findings go to the job summary; GitLab gets the summary as `opentide-reports/summary.md`. `--json` turns these off. See [CI/CD](../usage/workflows/ci-cd.md#annotations-summaries-and-reports).

### Diagnostic fields

Each entry of `report.issues` and `report.warnings` keeps its keys (`yaml_line` stays zero-based, `file_path` stays absolute) and gains:

| Key | Value |
|-----|-------|
| `path` | The file, relative to the workspace, with `/` separators. `null` when no file is at fault |
| `line` | One-based line of what the frame points at. `null` when unknown. Not always `yaml_line + 1`: for a block value (a mapping or a list) it is the line of the key, where `yaml_line` is the block's first child; for a missing field it is the key of the mapping the field belongs in |
| `column`, `end_column` | One-based columns of the value (of the key, for a block, a missing field or an unknown key); `end_column` is just past the last character, on `end_line`. Columns count Unicode code points (`🔥` is one column), not UTF-16 code units. Best effort, `null` when unknown |
| `end_line` | One-based line of the span's last character: the span runs from (`line`, `column`) up to (`end_line`, `end_column`). Equal to `line` for a span on one line, which is every finding but a `queries` finding over several lines of a query (a block scalar). A span whose last character is a line break (a KQL bracket left open at the end of a line) ends on that line. `null` when `line` is |
| `help` | What to do, in prose (`did you mean "clear"?`), or `null` |
| `fix` | `null`, or `{ "safe": bool, "edits": [{ "line", "column", "end_line", "end_column", "replacement" }] }`: replace the text from (`line`, `column`) up to (`end_line`, `end_column`). Every suggested value gets a fix. `safe` is `true` only when the two values spell the same word (they differ in case, spaces, `-` or `_`) and neither has a digit, so an ATT&CK id, a UUID or `clearr` → `clear` is left for a person or an agent to confirm. A reference fix is never safe |
| `explain` | `opentide explain <code>` |

`summary` counts `objects`, `errors`, `warnings`, `files` (files with an error), `warning_files` (files with a warning) and `fixable` (the values `--fix` would replace). A run that fails on its findings has `failure.code` `issues_found`.

### Fixing typos: `--fix`

`--fix` applies the fixes whose `safe` is `true` (see [Diagnostic fields](#diagnostic-fields)), such as `clear` for `tlp: Clear` or `Data Breach` for `Data-Breach`, and never one whose `safe` is `false`: `clear` for `clearr`, an ATT&CK id, a reference (`invalid_ref`). A person or an agent decides those. When a run finds safe fixes, its outcome line counts them (`2 fixable with --fix`) and its next step is the same command with `--fix`, also in `next_actions`.

```bash
opentide validate --fix --dry-run
opentide validate --fix
```

`--fix --dry-run` prints the edits as a unified diff, then the findings no safe fix resolves, and writes nothing. The files are unchanged, so the run exits `1` while they have errors. With `tlp: Clear` in the tutorial rule:

```text output-of="opentide validate --fix --dry-run" exit=1 state=vocabulary-case
--- a/objects/rules/sentinel-kql-rule.yaml
+++ b/objects/rules/sentinel-kql-rule.yaml
@@ -5,7 +5,7 @@
   version: 1
   created: 2026-01-01
   modified: 2026-01-02
-  tlp: Clear
+  tlp: clear
   author: Tutorial Author
   organisation:
     uuid: 00000000-0000-4000-8000-000000000099
→ opentide validate --fix · apply 1 safe fix
```

`--fix` writes the safe fixes, validates again and prints a `fixed:` line per value, then the findings that are left. Only the replaced value changes in each file: comments, quoting, key order, indentation and line endings stay as they were. Each edit is checked against the file as it is now, not as validation read it. The text it replaces must still be one the fix is safe for, so a value you saved over the typo in the meantime is kept. The file must still parse and differ in that value alone. Otherwise the edit is left out and its finding stays. Each file is written to a temporary file beside it and moved into place, so a write that fails (a full disk, a quota) leaves the original whole. A file that changed between the check and the write is left alone, with a warning. A second run has nothing to apply. The outcome line says what it fixed and what is left:

```text illustrative
fixed: objects/rules/sentinel-kql-rule.yaml:8:8 "Clear" → "clear"
fixed: objects/threats/simulated-actor.yaml:9:8 "Clear" → "clear"

error[invalid_ref]: Unknown objective or signal reference "00000000-0000-4000-8002-DEADBEEF0000"
   ╭─▶ objects/rules/sentinel-kql-rule.yaml:17:18
   │
16 │ techniques: [T1059]
17 │ detection_model: 00000000-0000-4000-8002-DEADBEEF0000   # the objective from step 4
   │                  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━ no object has this id
   │
   ╰─ help: opentide info objectives lists the ones that exist

✗ 1 error in 1 file · fixed 2 values in 2 files · 3 objects checked · 1.8s
```

The sample is illustrative because it carries the run time. When nothing is left, the line is `✓ Fixed 2 values in 2 files · 3 objects valid · 1.8s` and the run exits `0`. When a file cannot be written, a `warning:` line names it and the outcome line says `could not write 1 fix`. `--fix` honours `--file`, `--uuid`, `--type` and `--check`: it fixes what that run found.

With `--json` the document is the second run's, so `report` holds what is left, and it gains `fixed` and `summary.fixed`:

```bash
opentide --json validate --fix
```

```json output-of="opentide --json validate --fix" state=vocabulary-case
{
  "fixed": [
    {
      "path": "objects/rules/sentinel-kql-rule.yaml",
      "line": 8,
      "code": "vocab_unknown",
      "before": "Clear",
      "after": "clear"
    }
  ],
  "ok": true,
  "summary": { "objects": 3, "errors": 0, "fixable": 0, "fixed": 1 }
}
```

Under `--dry-run` the document is the first run's, with `would_fix` (the same entries) and `diff` (the text above) instead of `fixed`.

### Watching: `--watch`

```bash
opentide validate --watch
```

`--watch` validates once, then looks at the modification times of the object files every 0.5 seconds and validates again after a save. A save that keeps the UUIDs in the file re-checks that file alone. Every object is re-checked instead, since other objects' findings may change with it, when a file is added or removed, when a UUID or reference in it changes, and when its object enters or leaves the catalogue: the file stops or starts parsing, or loses its `uuid`. Each run reports the whole workspace, findings from files it did not re-check included.

In a terminal the findings and the outcome line are redrawn in place, with a footer naming the file it re-checked and how to stop. In plain output (a pipe, `NO_COLOR`, `TERM=dumb`, CI) each run prints the findings it produced and one outcome line, and nothing is redrawn. Ctrl-C stops it with exit `0`. `--watch` honours `--file`, `--uuid`, `--type`, `--check` and `--strict`; with a narrowed scope every run re-checks that scope. It cannot be combined with `--fix` or `--format` (exit `2`, `failure.code` `usage_error`).

`--watch` never ends, so it is refused where nobody watches: under `--json`, a coding agent or `OPENTIDE_OUTPUT=agent`. It exits `2` at once with `failure.code` `usage_watch_needs_tty`, and the next step is `opentide validate`.

Filename conventions and recommended metadata are **not** schema errors — use [`opentide lint`](./lint.md).

### One JSON shape for every invocation

`--json` emits the same document whichever way you invoke validation. The full
report is always under `report`, and `checks` always maps a check name to that
check's verdict. Passing `--check` narrows `checks` to the one check you asked
for and adds `check` naming it; it does **not** move the report.

```bash
opentide --json validate --check schema
```

```json output-of="opentide --json validate --check schema"
{
  "checks": {
    "schema": { "check": "schema", "status": "passed" }
  },
  "report": {
    "ok": true,
    "issues": []
  },
  "check": "schema",
  "workspace": "...",
  "ok": true,
  "status": "passed"
}
```

So one expression reads the issue list regardless of invocation:

```bash
opentide --json validate                  | jq '.report.issues'
opentide --json validate --check schema   | jq '.report.issues'
```

!!! warning "Changed in 0.13.0"

    `--check` previously returned a different document from a bare `validate`:
    the report was placed under `issues` (so the list was at `issues.issues`)
    and a legacy `errors` map, keyed by UUID, was emitted alongside it. Neither
    appeared on a bare run, so a consumer could not parse both the same way.
    Both paths now emit the shape above. Read `report.issues` instead of
    `issues.issues`, and replace `errors` with `report.issues`, which carries
    the same failures with their field paths, codes and line numbers.

### Which workspace was checked

Run from anywhere inside the detection workspace: the CLI walks up to it (see [Repository root resolution](./global-options.md#repository-root-resolution)). The JSON payload names the directory it read objects from under `workspace`.

An empty catalogue is not an error by default. A full run that checked no objects still passes with exit `0`, but says where it looked:

```text illustrative
✓ Validation passed, but no detection objects were found under ./
```

With `--strict` it fails, with exit `1` and `failure.code` `issues_found`, so a CI job or hook pointed at the wrong folder, or run outside the workspace, does not pass every commit:

```text illustrative
✗ Validation failed: no detection objects were found under ./, and --strict requires at least one
```

A run narrowed by `--check` is not an empty catalogue, and keeps exit `0`; one narrowed by `--file`, `--uuid` or `--type` that matches nothing fails with `scope_no_match` (`file_not_found` for a `--file` path that does not exist), with or without `--strict`. The failed run's next step is `opentide new rule`, or `opentide setup` where there is no workspace. `--watch --strict` shows such a pass as failed, and `--format` without `--output` prints the reason on stderr. A repository just scaffolded by `opentide setup` has no object yet. The commit hook setup writes runs `validate --strict --allow-empty`, so the scaffold commits; the CI pipelines it writes run `validate --strict`, so their validate jobs fail until the first object is added, which is the point: an empty workspace in CI is a misconfigured job. The SDKs' `validate(strict=True)` report findings only, and an empty workspace has none.

The directory is relative to the one you run in (`./`, `./detections`, `../`), or absolute when it is elsewhere.

If that path is not your workspace, `cd` into it or pass `--repo`.

### Files in subfolders

An object is a `.yaml` or `.yml` file placed directly in its folder (`objects/rules/rule.yaml`). A file in a subfolder (`objects/rules/team-a/rule.yaml`) is not an object: `validate` does not index or check it, and neither do `share`, `lint`, `deploy`, docs or exports. `validate` reports each such file once as a `nested_object_file` warning at its path:

```text illustrative
objects/rules/team-a/rule.yaml is in a subfolder of objects/rules and is not an object instance: it is not indexed, validated, shared, documented or deployed (opentide reads only files directly in objects/rules; see https://github.com/opentidehq/opentide/issues/584)
```

Move the file up into its object folder to make it an object. `--strict` fails on this warning. Through 0.17.2 `validate`, `share`, `lint`, docs and exports read subfolders too, while `deploy` skipped them.

### Selecting a file

`--file` matches like this:

| Target | Matches |
|--------|---------|
| Repo-relative path (`objects/rules/rule.yaml`, `./objects/rules/rule.yaml`) | That file only. It is resolved from the working directory and from the repository root, so it also works from outside the repo or with `--repo`. |
| Absolute path | That file only. |
| Bare file name (`rule.yaml`) | Every object file with that name, in any object folder. |

A path never falls back to its file name. A path with no file on disk fails with `file_not_found` (the path is in `context.targets`); a path that exists but names no object file fails with `scope_no_match`. A path to a file in a subfolder names no object: it fails with `scope_no_match` and the file's `nested_object_file` warning.

Every `--file` target must select at least one object. A target that matches nothing fails the run with a `scope_no_match` issue (`file_not_found` when the path does not exist) naming that target (`context.targets`), even when the other targets matched and validated cleanly. Through 0.14.2 the run failed only when no target matched at all, so a mistyped or quoted path beside a valid one passed without being validated.

Every issue reports the `file_path` of the object it concerns, so issues from two files that share a name stay apart when a bare file name selects both.

### Unparseable object files

An object file that is not valid YAML is reported as a `yaml_parse` issue against that path (exit `1`, and a complete report in `--json` mode) instead of raising a parser traceback. The message and the frame name the line and column where the parser stopped, and a note says what it was reading and where that started (`while parsing a flow sequence that starts at line 8, column 8`). It is reported once: `validate` does not also log it. The file is not indexed, so no other check can see it — the issue is emitted regardless of `--check`.

### Schema identifier

The `schema` check validates each object against the revision its `metadata.schema` names, so `rule::1.0` and `rule::1.1` rules validate side by side. An object without `metadata.schema` fails with `schema_missing` at that field. An identifier that names another object type (a rule declaring `threat::1.0`) fails with `schema_validation` at that field. So does an identifier that is not registered (`rule::9.9`, `RULE::1.1`), and the object is then also checked against the newest revision of its type, without the unknown-key check, so its other findings still show: `metadata.schema: unknown schema identifier: "rule::9.9"; checked against rule::1.1, the newest rule revision, without the unknown-key check`. Through 0.15.0 an object without `metadata.schema` was checked against the newest revision of its type, and a rule declaring another type's identifier was checked as that type.

### Vendor rule ids

`rule_id`, `rule_id_bundle` and `rule_id::<tenant>` are not keys of any platform block. A rule that still carries one fails the `schema` check with `external_id_in_rule` at that field. Vendor ids belong in [deployment state](../usage/concepts/deployment-state.md); move them with [`opentide deploy migrate-state`](./deploy.md#deploy-migrate-state). A full-workspace run also checks every `*.json` under `.opentide/states/deployment/`, including orphan shards whose rule was deleted, and fails each unusable one with its `deployment_state_*` code (a non-canonical file name, a second file for the same rule, or a tenant key with surrounding spaces included). A run narrowed with `--file`, `--uuid` or `--type` checks the shards of the selected rules only. A rule without a shard is fine.

### Platforms this workspace has not enabled

A rule may carry a block for a platform this workspace has not enabled, for example a rule imported from a repository that deploys to Splunk. The block is still validated against that platform's model: an empty `query`, an unknown key, or a missing required field fails, and so does a key that is not a platform (`configurations.splnk`). A well-formed block passes with one `platform_not_enabled` warning per disabled platform, at `configurations.<platform>`:

```text illustrative
warning[platform_not_enabled]: this block will not deploy while splunk is disabled in this workspace
   ╭─▶ objects/rules/imported.yaml:24:3
   │
23 │ configurations:
24 │   splunk:
   │   ━━━━━━
   │
   ╰─ help: enable splunk with 'opentide setup platforms --splunk'

✓ 3 objects valid · 1 query · 1 warning · 0.9s
```

In `--json` mode a line naming it is in `warnings`, and the structured finding (with `context.platform`) is in `report.warnings`. The warning does not fail `--strict`, which the generated commit hook and CI run, so an imported rule can be committed before its platform is enabled. [Deploy](./deploy.md) and live `validate query` skip a disabled platform until `opentide setup platforms` enables it, whatever the block's own `enabled` says.

### Exclusions

The `schema` check holds each block's [`exclusions`](../usage/concepts/exclusions.md), and the entries of [`exclusions.toml`](../usage/configuration.md#exclusions) against the rules they target. What the file gets wrong on its own (its shape, `exclusion_targets`, `exclusion_missing_expiry`, a name twice, a `field`) is the `configuration` check's:

| Code | Severity | When |
|------|----------|------|
| `exclusion_invalid` | error | An entry's shape is wrong: a missing or unknown key, a condition without exactly one operator, both or neither of `match` and `raw`, a `cidr` network with host bits or a `/0`, `false_positive` (a `rule::1.x` has no list it names an entry of), or the form before exclusions 1.0 (`query`, `tenant`) |
| `exclusion_field` | error | A condition's `field` is not a field name of the block's language |
| `exclusion_duplicate` | error | Two entries of a block, or of `exclusions.toml`, have one `name`, or an entry of the file that targets a block has the name of one of its own, or, beside an entry, a Sysdig block's own exception has a name that starts with `opentide_` |
| `exclusion_targets` | error | An entry of `exclusions.toml` has neither `rules` nor `flags` in its `conditions` |
| `exclusion_unknown_tenant` | error | `tenants` names a tenant the enabled platform does not configure |
| `exclusion_missing_expiry` | error | An entry with `tenants`, or any entry of `exclusions.toml`, has no `expires` |
| `exclusion_lifetime` | error | The `expires` of an entry added or changed since the merge base with the default branch (on a push to that branch, since the commit before the push) is more than `max_lifetime` (365 days by default) after the head commit's date. With no base, every entry is compared with today, as a warning |
| `exclusion_unsupported` | error | An enabled, unexpired entry is on a platform that compiles none |
| `exclusion_adds_alerts` | error | An enabled, unexpired entry is on a rule whose form does not show that it can only remove alerts ([which rules take one](../usage/concepts/exclusions.md#which-rules-take-an-exclusion)) |
| `exclusion_operator_unsupported` | error | An operator or a value the platform cannot compile, or not without case ([per platform](../usage/concepts/exclusions.md#what-each-platform-compiles)) |
| `exclusion_let` | error | A `let` has no usable name or value, two values for one tenant, or a name the query declares |
| `exclusion_not_a_filter` | error | `raw` does more than remove rows, or is not of the platform's form |
| `exclusion_query` | error | The query with its exclusions fails the platform's offline check, and the query alone does not |
| `exclusion_expiring` | warning | `expires` is within `warn_before` (14 days by default) |
| `exclusion_expired` | warning | `expires` is past |
| `exclusion_field_unknown` | warning | A condition's `field` is not in the platform's catalogue, where opentide has one ([what is looked up](diagnostics.md#exclusion_field_unknown)) |
| `exclusion_unused` | warning | An entry of `exclusions.toml` targets no rule block |

`exclusion_not_a_filter`, `exclusion_operator_unsupported`, `exclusion_query` and the clash with a `let` of the query need the compiled query: they are reported for rules a deploy would compile, once the run has no other error, and not by the editor. A date never fails a run: the two warnings pass `--strict` too.

### What a platform compiler needs

A rule that validates must deploy. Some of a platform's requirements are not in its schema: Sentinel builds no alert rule without `grouping.alert`, without `scheduling.frequency` and `scheduling.lookback` unless `scheduling.nrt` is true, or with `alert.suppression: true`. The `schema` check therefore compiles each rule for every enabled platform that opentide compiles offline (Sentinel, Elastic and Sysdig), exactly as `deploy --dry-run` does, and fails a rule the compiler rejects with the dry run's code, message and help (`compile_missing_field`, `compile_invalid_value`, `compile_empty_block`, ...):

```text illustrative
error[compile_missing_field]: configurations.sentinel.grouping.alert is missing
   ╭─▶ objects/rules/lsass-access.yaml:41:5
   │
41 │     grouping:
   │     ━━━━━━━━
   │
   ╰─ help: Sentinel deploy requires incident grouping (grouping.alert.enabled)
```

`field_path` names the key at fault; when the key is missing, the frame is the nearest block the file has, and `context.platform` names the platform. Only a rule a deploy would compile is compiled: its block's status deploys (`PREVIEW`, `RELEASE`, `UNIVERSAL` or `DISABLEMENT` strategy), and its platform is enabled. A `DESIGN` (inert) rule, a `REMOVED` rule and a block for a disabled platform are not. Rules are compiled once the run has no other error, so a malformed rule, or one that names an object that failed to load, is reported once, for its cause.

### CVE check

`opentide validate --check cve` looks up each `threat.cve` identifier on [CIRCL Vulnerability-Lookup](https://vulnerability.circl.lu) (`GET /api/vulnerability/{id}`). Unknown IDs (empty JSON body) fail the check. Links in generated docs use the same aggregator: `https://vulnerability.circl.lu/vuln/{id}`.

Accepted identifiers:

- CVE (`CVE-2024-3094`)
- GitHub Security Advisories (`GHSA-rxwq-x6h5-x525`)
- GCVE, including GNA 0 which maps to CVE (`GCVE-0-2024-3094` is stored as `CVE-2024-3094`)

The check no longer scrapes NVD through `mitrecve`. If Vulnerability-Lookup is unreachable, those identifiers are reported in one `cve_lookup_unavailable` warning per threat rather than as invalid (a warning, which fails `--strict`). Each identifier is asked once per run; `[cve] base_url` and `timeout` in `documentation.toml` choose the instance and how long to wait (a positive number of seconds), and `--proxy` the proxy. A `[cve]` setting of the wrong type fails the run with exit `1`, naming it.

### Queries

```bash
opentide validate
opentide validate --queries warn
opentide validate --queries off
opentide validate --check queries --file objects/rules/example.yaml
```

The `queries` check is one of the default checks. It reads every query the selected objects carry (each platform block's `query`, and hunts) and checks it offline with the analysis engine, in its own language: the check [`validate query`](#offline-the-analysis-engine) runs, inside `validate`. `--check queries` runs it alone. It honours `--file`, `--uuid`, `--type`, `--strict`, `--watch` and `--fix` (no query finding has a safe fix).

It reports the engine's errors: a query the platform would reject (`kql_parse_error`, `spl_unknown_command`, `esql_unavailable`, ...), or one that deploys other than it reads, as a `//` comment in a folded (`>`) query that comments out the lines after it (`query_folded_comment`). They join `report.issues` at their place in the file and print as code frames with the rest; `context` names the `language`, the `platform` and the engine's `position`. The engine's warnings and notes (slow query shapes, deprecated commands) are style, which [`opentide lint`](./lint.md#queries) reports. `summary.queries` counts the queries checked, and the outcome line says it: `✓ 6 objects valid · 4 queries · 1.2s`.

`--queries` sets how a rejected query is reported:

| `--queries` | A rejected query | The run |
|-------------|------------------|---------|
| `error` (default) | An error in `report.issues` | Fails (exit `1`) |
| `warn` | A warning in `report.warnings`, with `context.reported_as_warning` and a frame note | Passes, unless `--strict` |
| `off` | Not checked: `checks` and `summary` have no `queries` entry | The other checks decide |

`warn` is for a catalogue that has to keep validating while its queries are fixed; `off` validates everything but the queries. `--queries` with `--check` other than `queries` exits `2`, as does `--check queries --queries off`: the run would ignore the one or contradict the other. A failed run's `validate · check again` step keeps the mode.

A query `opentide new` wrote as a placeholder (`...`, marked `# opentide:placeholder`) is not sent to the engine, so the file validates as [`opentide new`](./new.md) promises; [`opentide lint`](./lint.md#placeholders) reports each placeholder, and `lint --strict` in CI fails until it is replaced.

When the engine does not load, the check reports one `engine_unavailable` error and the run fails, whatever `--queries` says but `off`: the check never skips. The engine ships with `pip install opentide`; there is no extra to install.

### Default checks

When no `--check` is specified, the pipeline runs:

- `id-uniqueness`
- `uuid-format`
- `schema` (includes vocabulary, cross-object references and [what a platform compiler needs](#what-a-platform-compiler-needs))
- `configuration` (the merged files under `.opentide/configurations/`, against their models)
- `queries` (every query, offline, with the analysis engine; `--queries off` leaves it out)

CVE lookup is **opt-in**: pass `--check cve`. It is not part of the default CLI pipeline so offline `opentide validate` stays deterministic.

## Query validation

```bash
opentide validate query
opentide validate query --platform splunk --changed
opentide validate query --file objects/rules/example.yaml --queries warn
opentide validate query --file hunting/lsass.kql
opentide validate query --platform sentinel --live
opentide validate query --platform splunk --live --changed
opentide validate query --platform splunk --live --file objects/rules/example.yaml
opentide validate query --platform splunk --live --strategy RELEASE --wide
```

`validate query` checks queries in two ways. **Offline**, the default, the analysis engine that ships with opentide parses each query in its platform's language: no tenant, no credentials, no network. It is the `queries` check of `opentide validate`, on its own, with a query file allowed. **`--live`** sends one platform's rule queries to its tenants.

| Flag | Purpose |
|------|---------|
| `--platform` | The platform whose queries to check. Offline, default: every platform the engine parses. Required with `--live` (exit `2`, `failure.argument` `--platform`, without it) |
| `--live` | Check the queries on the platform's tenants (needs credentials) |
| `--changed` | Check only the rule files this run changed: the pull or merge request, the push, or outside CI the last commit (see [Which rules are checked](#which-rules-are-checked)) |
| `--file` | Check only this rule file: a path or a bare file name, matched as in [object validation](#selecting-a-file). A file with a query extension (`.kql`, `.spl`, `.esql`, `.eql`, `.kuery`, `.lucene`, `.falco`, `.cql`, `.s1ql`, `.yar`, `.yara`, `.exabeam`, `.yaral`, `.yl2`, `.datadog`, `.sigma`) is one query in that language, checked offline (Sigma under the standard dialect, or the HarfangLab dialect with `--platform harfanglab`, which also reads `.yml` and `.yaml` files as Sigma: those are Tide's suffixes everywhere else); with `--platform datadog --live`, `.datadog` files alone are checked on the tenants' Logs Search ([below](#datadog-live-validation)). Repeatable |
| `--uuid` | Check only the rule with this UUID. Repeatable |
| `--position` | Offline: where a `--file` query will sit. `search` (the default): as a query file or a hunt. `rule`: as the `--platform`'s rule block checks its query, so a `.cql` file is a Next-Gen SIEM correlation rule (`cql_correlate_aggregate`), a `.exabeam` file a sequence filter (`exabeam_advanced_in_rule`) and a `.datadog` file a detection rule's query; a `.yaral` file the rule a Google SecOps block assembles (its `meta` deploy's), a `.kql` file under `--platform sentinel` a scheduled analytics rule (`kql_rule_union_star`, `kql_rule_search_star`, `kql_rule_too_long`); other languages check a rule's query as a search. `rule` needs `--platform` (exit `2`, `failure.code` `usage_missing_option`, `failure.argument` `--platform`, without it). A rule block's own query is always checked as a rule, so `--position` without a query file, or with `--live`, exits `2` (`failure.argument` `--position`) |
| `--queries` | Offline: how a rejected query is reported, `error` (the default) or `warn`, as in [`validate`](#queries). `off` exits `2`: it would check nothing. Refused with `--live` |
| `--strict` | Offline: fail on warnings too (with `--queries warn`). Refused with `--live` |
| `--strategy` | `--live`: check only the rules a run with this strategy deploys, on the tenants that accept it: `PREVIEW` or `RELEASE`, repeatable. Default: both |
| `--wide` | `--live`: ignore each rule's status: check every status except `DISABLEMENT` and `DELETION`, `INERT` included |
| `--check-timeout` | `--live`: seconds each query may wait for the tenant's answer before its check fails, a positive number. Default: `OPENTIDE_QUERY_CHECK_TIMEOUT`, else `120`. See [Slow queries and timeouts](#slow-queries-and-timeouts) |

`--strategy`, `--wide` and `--check-timeout` apply to tenants, so offline they exit `2` (`usage_error`); so do a query file with `--live`, which sends rule queries (except `.datadog` files on their own with `--platform datadog`, which Logs Search checks), and a query file with `--changed`. `--queries` and `--strict`, typed before `query`, carry over: `opentide validate --queries warn query` is `opentide validate query --queries warn`. Through 0.18.0 a bare `validate query` refused and named `--live`; it now runs the offline check.

### Offline: the analysis engine

The engine is [opentidehq/language-server](https://github.com/opentidehq/language-server), compiled into the opentide package that `pip install opentide` installs; there is no extra and no second package. It reads every rule file directly in the rules folder, or those `--changed`, `--file` and `--uuid` select, and checks every query of the platform's block and every hunt (`response.procedure.searches[]`) whose `system` is the platform, as a search, whatever the rule's status or whether the platform is enabled. Hunts on SentinelOne, HarfangLab, Sysdig and Bitdefender have no offline check:

| Platform | Language and profile |
|----------|----------------------|
| `sentinel` | KQL, Sentinel tables |
| `microsoft_defender` | KQL, Defender tables; the block's entities, actions, custom details and alert `{{Column}}` placeholders against the columns the query returns (`microsoft_defender_column_not_in_output`, `microsoft_defender_required_columns`; `microsoft_defender_column_type` is a lint warning and `microsoft_defender_unprojected_output` a lint note), when the engine can infer them |
| `splunk` | SPL; with the workspace's search macros (the `[[macros]]` of `platforms/splunk.toml`, or a tenant snapshot), each backtick call resolved for the tenants the rule deploys to and expanded before the check (`splunk_macro_unknown`, `splunk_macro_arity`, `splunk_macro_expansion`, ...: [Splunk's search macros](../usage/concepts/platforms.md#splunks-search-macros)), and each macro's definition parsed on its own (`splunk_macro_definition`) |
| `elastic` | ES\|QL, EQL, Kibana KQL or Lucene, by the block's `type` and `language`; in ES\|QL, the query inside `KQL("…")` as KQL and inside `QSTR("…")` as Lucene; ES\|QL against the lowest `setup.version` of the block's tenants. A `system: elastic` hunt in the `language` it names (`kuery`, `lucene`, `eql` or `esql`); without one, or with an unknown one, it is not checked (`opentide validate` reports the unknown one, [`search_language`](./diagnostics.md#search_language)) |
| `sentinel_one` | S1QL 2.0, the `rule` profile: the single-event `query` and each correlation `sub_queries[].query` (the length cap and the leading `!` advice, `s1ql_subquery_too_long` and `s1ql_subquery_leading_not`, apply to sub-queries only); `.s1ql` files. A `system: sentinel_one` hunt is a PowerQuery pipeline, checked under the `search` profile: its commands, stages and functions (`s1ql_unknown_command`, `s1ql_sort_direction`, ...) as well as its filters |
| `carbon_black_cloud` | Lucene, Carbon Black dialect |
| `sysdig` | Falco: the block's `condition`, its `exceptions`, and the macros and lists of the block (and of the Falco default rules) it names; with a tenant snapshot ([`opentide sync sysdig`](./sync.md)), the names check against the block and the snapshots of the tenants it deploys to instead of the Falco defaults, and one a tenant lacks is an error ([Sysdig policies](./lsp.md#sysdig-policies)) |
| `crowdstrike` | CQL, with the Next-Gen SIEM correlation-rule checks (`cql_correlate_aggregate`): the block's `query`; a `system: crowdstrike` hunt and a `.cql` file as plain LogScale, without them, `--platform crowdstrike` or not; a `.cql` file with `--position rule` as the block's query |
| `harfanglab` | YARA, HarfangLab profile: the block's `yara.signature` or the rule its decomposed form assembles, and `.yar` and `.yara` files. Sigma, HarfangLab dialect: the block's `sigma`, assembled into the one document deploy sends, and `.sigma`, `.yml` and `.yaml` files: a `.yml` or `.yaml` file is Sigma here only when it reads as Sigma (a top-level `detection` and `logsource`, `correlation` or `filter`) and names no Tide schema, and any other is still a rule file |
| `bitdefender` | YARA, Bitdefender profile: the block's `yara.signature`, and `.yar` and `.yara` files |
| `graylog` | Lucene, Graylog dialect: the block's query |
| `exabeam` | The Exabeam Query Language: each sequence's filter under the `rule` profile, where Search's advanced operators (SELECT, GROUP-BY, pipes) are refused (`exabeam_advanced_in_rule`); a `system: exabeam` hunt and a `.exabeam` file under the `search` profile, `--platform exabeam` or not; a `.exabeam` file with `--position rule` under the `rule` profile |
| `google_secops` | YARA-L 2.0: the block's sections as the one rule deploy assembles, and `.yaral` and `.yl2` files |
| `datadog` | The Datadog search syntax: each `queries[].query` under the `rule` profile, where full-text `*:term` is an error (`datadog_full_text_in_rule`) and a calculated field `#name` a warning (`datadog_calculated_field_in_rule`); a `system: datadog` hunt and a `.datadog` file under the `search` profile; a `.datadog` file with `--position rule` under the `rule` profile |

Google SecOps's YARA-L is checked offline by the analysis engine, the block's sections as the one rule deploy assembles (yara-l-1.0's `yaral_*` codes), and a `.yaral` or `.yl2` file with `--file`. `--live` sends each rule's assembled text to `verifyRuleText`, Google's compiler, which resolves the instance's reference lists and data tables and creates nothing. An `ERROR` diagnostic fails the rule as `google_secops_compile_error`, a `WARNING` is `google_secops_compile_warning`, each placed on the section key and line it falls in (`configurations.google_secops.events line 3, column 5`), and a block `run_frequency` Google does not allow for the rule is `google_secops_run_frequency_not_allowed`.

SentinelOne's S1QL 2.0, the language of a STAR rule body, is checked offline too: `--platform sentinel_one` checks each rule's `single_event.query` and `sub_queries[].query`, and a `.s1ql` file with `--file` (a rule body, whatever `--position` says). A `system: sentinel_one` hunt is checked as the PowerQuery pipeline it is. `--live` still runs the query on the tenant as PowerQuery. Sysdig, CrowdStrike, HarfangLab and Bitdefender are validated only offline: `--platform sysdig --live`, `--platform crowdstrike --live`, `--platform harfanglab --live` and `--platform bitdefender --live` report `supported: false`, because Sysdig Secure has no rule preview, opentide calls no CrowdStrike query check, HarfangLab has no YARA dry run and GravityZone has no rule check (see [Supported platforms](#supported-platforms)). `--platform harfanglab` checks YARA as YARA-X 1.x compiles it, under the HarfangLab profile, which also refuses syntax only YARA-X has (`yara_x_only_syntax`): `yara.signature`, the rule the decomposed form assembles, and a `.yar` or `.yara` file. The offline CQL check never reads the tenant: a field, saved search, lookup file or repository is never reported unknown, only a field that is a near miss of a known one (`cql_unknown_field` for an ECS field where the query reads CrowdStrike Parsing Standard data, `cql_event_field_near_miss` for a field of the Falcon event it pins).

Each finding prints as a code frame at its place in the rule file, with the query coloured as your editor colours it when you run it at a terminal, then one outcome line. On a line longer than 400 characters (a query written on one line), the frame shows 400 characters around the finding, with `…` where the line goes on, and a message longer than 500 characters is cut the same way. A rule file that is not UTF-8 or not YAML is an error (`yaml_parse`), never a file silently passed over. A finding's code (`kql_unknown_table`, `spl_parse_error`, `esql_unavailable`, ...) has an `opentide explain` page and its help line links the language's reference. The sample is illustrative, because it needs a rule with a broken query:

```text illustrative
error[kql_unknown_operator]: unknown tabular operator 'wher'
   ╭─▶ objects/rules/sentinel-kql-rule.yaml:31:23
   │
30 │     query: |
31 │       SecurityEvent | wher EventID == 4688
   │                       ━━━━━━━━━━━━━━━━━━━━
   │
   ╰─ help: did you mean 'where'?

✗ 1 error in 1 file · 3 queries checked
→ opentide explain kql_unknown_operator · how to fix it
→ opentide validate query · check again
```

It reports the engine's errors, as `validate` does: they fail the run with exit `1` (`failure.code` `issues_found`), or, with `--queries warn`, print as warnings and exit `0` unless `--strict`. The engine's warnings and notes, such as a slow query shape (`kql_where_not_first`, `spl_wildcard`), are style: [`opentide lint`](./lint.md#queries) reports them. The one kind of warning this command reports is a Splunk macro call the workspace cannot resolve while the tenant may hold the macro (`splunk_macro_unknown`, and `splunk_macro_arity` when only the bundled catalogue knows the name): a warning in every mode, which fails the run only under `--strict`. A passing run ends `✓ 3 queries valid`; one under `--queries warn` with rejected queries `! 2 warnings in 1 file · 3 queries checked`. With no query to check, the result is `skipped` with exit `0`. When the engine does not load, the run fails with exit `1` and `failure.code` `engine_unavailable`: it never skips.

A query file (`--file hunting/lsass.kql`) holds one query in the language its extension names, in any case (`.KQL` too). With `--platform` it is checked under that platform's dialect (`--platform microsoft_defender` knows Defender's tables, `--platform graylog` reads Graylog's Lucene) and `platform` names it, but it stays a file: a `.cql` file is plain LogScale and a `.exabeam` file a search, unless `--position rule` says it is the platform's rule query; without, with the language alone, and `platform` is empty. `field_path` is empty for it, and given alone it checks no rule. A query file that does not exist, or whose language the `--platform` does not use (a `.kql` file with `--platform splunk`), exits `2`; one that is not UTF-8 or holds no query fails with exit `1`.

`--json` reports `mode` `offline`, `queries_validated`, one entry per query under `queries` (`path`, `platform`, `language`, `field_path`, `line`, `column`, `errors`), every finding under `diagnostics` with the [diagnostic fields](#diagnostic-fields), `engine` (the engine version), and `summary` (`queries`, `files`, `errors`, `warnings`, `notes`, `error_files`, `warning_files`).

`opentide validate` checks the queries together with the objects. Your editor shows the engine's findings as you type: see [`opentide lsp`](./lsp.md).

### `--live`

`--live` sends the catalogue queries to the platform's tenants, so it needs
tenant credentials. Each query goes through the platform's
[`opentide query`](./query.md) runner, as deploy would send it (with the
tenant's exclusions, each SentinelOne correlation
sub-query on its own), and is checked one way per platform:

| Platform | Live check |
|----------|------------|
| `sentinel`, `microsoft_defender`, `sentinel_one` | A search for one row over the last minute. Defender also fails a query whose output lacks the columns a custom detection needs |
| `splunk` | Splunk's `search/parser`, with macros and lookups: no search job runs |
| `carbon_black_cloud` | Carbon Black's `search_validation`: no process search runs |
| `elastic` | A Kibana preview of the compiled rule (see [below](#elastic-live-validation-and-deploy)) |
| `harfanglab` | A dry run of each Sigma rule's create; YARA rules are left out (see [below](#harfanglab-live-validation)) |

No check saves a search or creates a rule. A rejected query is logged with the
tenant's reason and fails the run; the other rules are still checked. The vendor SDKs ship with `pip install opentide`; there are no
extras. If an SDK will not import, the environment is damaged and the command
fails with the remedy rather than a `ModuleNotFoundError` traceback: the `advice`
field in `--json`, a `help: reinstall opentide: pip install --force-reinstall
opentide` line under the `error:` line otherwise.
Only the requested platform's engine is
loaded — validating Sentinel never imports the CrowdStrike or HarfangLab
modules. A platform with no `[[tenants]]` entry fails the same way, before the
client is built, and names the file to edit.

A tenant the check cannot reach (a refused connection, a DNS or TLS failure, a
connect timeout, a proxy that will not connect, or three queries in a row with no
answer; see [Slow queries and timeouts](#slow-queries-and-timeouts)) fails the check with exit `1`, not a
traceback. On Splunk, SentinelOne, Elastic, Carbon Black Cloud and Microsoft
Defender, `--json` names the `tenant` and the `host` that failed, and `message`
carries the network error; Sentinel does too, where it used to report only a rejected query. The human output prints the same message as an `error:` line,
with the `advice` as a `help:` line under it. Up to four tenants of a platform are checked at once (Elastic's
and Google SecOps' one at a time), each one query at a time, and reported in the configuration's order: a tenant's
log lines (`validating_query`, `valid_query`, `query_validation_warning`, `query_rejected`, `query_check_timed_out` and `tenant_check_refused` among them) come out once it and every tenant before it
have finished, so a slow tenant holds back the lines of those after it. The check stops at the
first tenant that cannot be reached, including one whose every query timed out before three did: the tenants not yet started are not
checked, those running are stopped, and nothing is reported for any tenant after it. The sample is illustrative, because it needs a
configured tenant:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "supported": true,
  "tenant": "Production",
  "host": "splunk.example.com:8089",
  "advice": "check the 'Production' tenant in .opentide/configurations/platforms/splunk.toml and the network path to splunk.example.com:8089; behind a proxy, pass opentide --proxy",
  "ok": false,
  "status": "failed",
  "message": "Cannot reach splunk tenant 'Production' at splunk.example.com:8089: <urlopen error [Errno 111] Connection refused>"
}
```

A tenant that refuses the check itself fails as the tenant's failure, not as rejected queries: Elastic's `401` or `403` (or a missing preview privilege), Splunk's `401` or `403` (on the parser, or on the `server/info` read before it), SentinelOne's PowerQuery `401` or `403`, Defender's `403` (the app registration lacks ThreatHunting.Read.All), Carbon Black Cloud's `401` or `403`, Exabeam's `401` or `403`, Graylog's `401`, a Google SecOps instance that refuses or cannot load the credentials, and a sign-in the platform refuses (Entra ID's, for Sentinel and Defender). Its other rules are not sent, and the platform's next tenant is still checked. `--json` names the first such `tenant` and its `host` (`refused_tenants` lists them all when there are several, and names them beside a later tenant that cannot be reached); `message` says `<platform> tenant '<name>' refused the check: <reason>`, and `advice` names the tenant's credentials in its configuration file. Every refusal is also logged on stderr as it comes. `queries_validated` and `queries_rejected` count every query checked, on any tenant (a refused tenant's queries before its refusal included), and are absent when none was; `check_timeout`, `timed_out` and `warnings` are reported as for a run every tenant answered. A refusal Log Analytics or Graylog answers with `403` still fails only that query, as `Queries rejected`: it can be scoped to one table or stream. Through 0.28.1 every refusal was reported as `Queries rejected`, with every query counted as checked.

#### A `403` from Log Analytics or Graylog

Log Analytics (the query API Sentinel's `--live` sends to; Defender's goes through Microsoft Graph, whose `403` already fails the tenant) and Graylog answer a refusal of the caller's access with HTTP `403`, and in both the same status covers a whole-tenant refusal and one scoped to a single table or stream:

- Log Analytics answers with the error code `InsufficientAccessError` whether the identity has no access to the workspace or only lacks the `microsoft.operationalinsights/workspaces/query/<table>/read` action of the table the query reads (table-level access, [Manage table-level access in a Log Analytics workspace](https://learn.microsoft.com/azure/azure-monitor/logs/manage-table-access); [Log Analytics API errors](https://learn.microsoft.com/azure/azure-monitor/logs/api/errors)). Microsoft documents no distinct code for the table case.
- Graylog answers with a plain-text message (for example `Not authorized to access resource id <stream id>` or `User <name> is missing permission <permission>`), which its documentation does not define as a stable contract, so it is no reliable signal either.

opentide therefore does not guess: a `403` from either platform fails only that query, as `Queries rejected` (code `query_rejected`), with the platform's own message in the rejection, and the other rules are still checked. A tenant whose credentials are refused outright is still reported as the tenant's failure: a sign-in Entra ID refuses (for Sentinel) and a Graylog `401` stop the check and name the tenant. If every query on a Log Analytics or Graylog tenant is rejected with `403`, read it as the identity lacking access to the workspace or the streams: grant it the Log Analytics Reader role on the workspace (or the table-level action above), or read access to the streams the rules name and the search permissions (Graylog's log names the missing one, for example `searches:relative`), and run the check again.

### Rejected queries

A tenant that refuses a query as invalid (a Splunk parser error, a Log Analytics syntax error) fails that query's check, and the other rules are still checked. The reason is logged on stderr as `query_rejected`, and the run exits `1` with `failure.code` `query_rejected` ([`opentide explain query_rejected`](./diagnostics.md#query_rejected)). `--json` lists each rejected check under `rejected`: the `rule` uuid and `name`, the `platform` and `tenant`, the rule's `file` and the `line` of its `query` key (`null` when the rule has no file), and the platform's own `message` (`errors` holds the same text as a list). A check that got no answer is under `timed_out` instead, and when every failed check is one, `failure.code` is `query_check_timeout`. A check the tenant answered with a server error or a rate limit is under `unverified` ([Server errors and rate limits](#server-errors-and-rate-limits)). Only a `4xx` about the query, or an answer that carries a query error, is a rejection.

In CI each rejected query is also an annotation on its rule file, `::error file=rules/example.yaml,line=14::` on GitHub Actions and the equivalent on Azure Pipelines, and a row of the job summary (`Rule`, `Tenant`, `Reason`). The annotation carries the platform's message, not the tenant's name. The sample is illustrative:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "status": "failed",
  "message": "Queries rejected on splunk · 3 checked on 1 tenant",
  "rejected": [
    {
      "rule": "00000000-0000-4000-8046-000000000002",
      "name": "Splunk unknown command rule",
      "tenant": "lab",
      "platform": "splunk",
      "file": "rules/unknown-command.yaml",
      "line": 14,
      "status": "failed",
      "errors": ["Splunk refused the query: Unknown search command 'badcommand'."],
      "warnings": [],
      "message": "Splunk refused the query: Unknown search command 'badcommand'."
    }
  ],
  "failure": { "code": "query_rejected" }
}
```

A tenant whose credential variable is not set fails before any query is sent, with `failure.code` `credential_unset`; one that cannot be reached is `tenant_unreachable`, and one that refuses the check itself, `authentication_failed` (above). A run that stops on a tenant keeps the queries it rejected before: `rejected` lists them, with the tenant's code in `failure.code`. Through 1.0.0-rc.3 all of them were `command_failed`; that code remains for a setup that cannot be used, a cancelled run and a crash.

A rule file that does not parse as YAML, or holds a list or a string instead of one mapping, stops the run before any tenant is asked, with `failure.code` `yaml_parse`: the message starts with `path:line:column`, `diagnostics` holds the finding `validate` reports for the file, and the text modes draw it as a code frame, as `deploy` does.

A run whose tenants rejected a query, or that stopped on a tenant, ends its step without a tick: the checklist row is `✗`, never `✓`, above the `error:` line.

### Slow queries and timeouts

Each query may take `--check-timeout` seconds on a tenant (default: `OPENTIDE_QUERY_CHECK_TIMEOUT`, else `120`). The value is a positive number of seconds; anything else (`0`, `-5`, `abc`, `inf`) exits `2` with `failure.code` `usage_invalid_value`, naming `--check-timeout` or the variable as `failure.argument`, before any query is sent. On Splunk, Carbon Black Cloud, Defender and Elastic it bounds each request to the tenant; on SentinelOne the PowerQuery, polled until then; on Sentinel the search, which Log Analytics runs for at most 600 seconds.

A query that gets no answer in that time fails its own check, and the other rules are still checked. Three things count as no answer: the tenant took the request and sent nothing back in time (a read timeout), a gateway or proxy in front of the tenant answered for it with HTTP 502, 503 or 504 (or with a page that is not the API's after 30 seconds or more), or an asynchronous search was still running at the deadline. The rejection is logged as `query_check_timed_out` with the timeout and how to raise it. The run's message counts them (`error: Queries rejected on splunk · 403 checked on 1 tenant · 1 with no answer within 120s`) and `--json` lists them under `timed_out`, each with `code` `query_check_timeout`, beside `check_timeout` and an `advice` line. The exit code is `1`; when every failed check timed out, `failure.code` is `query_check_timeout` ([`opentide explain query_check_timeout`](./diagnostics.md#query_check_timeout)). The sample is illustrative:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "status": "failed",
  "message": "Queries rejected on splunk · 403 checked on 1 tenant · 1 with no answer within 120s",
  "check_timeout": 120.0,
  "timed_out": [
    {
      "rule": "00000000-0000-4000-8000-000000000042",
      "name": "Rare parent process",
      "tenant": "Default",
      "status": "failed",
      "code": "query_check_timeout",
      "errors": ["no answer within the 120s check timeout (no complete answer from https://splunk.example.com:8089 within 120s). Raise it with --check-timeout or OPENTIDE_QUERY_CHECK_TIMEOUT, or make the query cheaper"],
      "warnings": []
    }
  ],
  "advice": "raise the check timeout with --check-timeout or OPENTIDE_QUERY_CHECK_TIMEOUT, or make the queries cheaper",
  "failure": { "code": "query_check_timeout" }
}
```

A tenant that answers none of three queries in a row is reported unreachable, and the run stops there as for any unreachable tenant (above): `message` says `3 queries in a row got no answer within the 120s check timeout`, and `advice` names `--check-timeout` first, in case the tenant is up and only slow. A connect timeout, a DNS, TLS or proxy failure is reported unreachable at once. A tenant that answered none of its requests, every one timing out, is reported unreachable after its last rule even with fewer than three timeouts: a connection that opens but never completes its TLS handshake, behind a proxy or a load balancer, looks like a read timeout. Through 0.20.1 one read timeout reported the tenant unreachable (`Cannot reach splunk tenant … The read operation timed out`) and left every later rule unchecked.

Splunk's gateway page names its status: `Splunk at https://splunk.example.com:443 answered with an HTML page (HTTP 504), not its REST API (page title: '504 Gateway Time-out'). HTTP 504 Gateway Timeout is what a gateway or proxy in front of the tenant answers when the tenant does not answer it in time, …`. Only an HTML page answered with another status, quickly, still points at the tenant's `url` and `port`. Every platform reports the status and the page title of an answer that is not JSON, instead of a JSON parse error.

### Server errors and rate limits

A server error (HTTP `5xx`), a `408` or `429` still there after the retries, or a `200` that is not the platform's answer (a gateway's page, an empty object), says nothing about the query. That check is **unverified**: neither a pass nor a rejection. It is logged on stderr as `query_unverified`, and the other rules are still checked. The message names the status and, on Sentinel and Defender, the platform's `error.code`: `Log Analytics answered HTTP 503 (ServiceUnavailable) on <tenant>: Unexpected Error`.

A run whose only failures are unverified checks exits `2`, like a check that could not run, with `failure.code` `query_unverified` ([`opentide explain query_unverified`](./diagnostics.md#query_unverified)). A rejected query or a timeout wins: the run exits `1` with `query_rejected` or `query_check_timeout`, and `unverified` still lists the unverified checks. `--json` lists each under `unverified`, with `status` `unverified`, `code` `query_unverified` and the message in `errors`, beside an `advice` line when the run has no other. Rerun the check: nothing in the rule is at fault.

The checks that only read a query are sent again on a `408`, a `429` or a gateway's `502`, `503` or `504`, up to three times, honouring `Retry-After`: a Log Analytics query (Sentinel), an advanced hunting query (Defender), the Splunk parser, Carbon Black Cloud's search validation, Graylog's query check, and Elastic's Elasticsearch searches. A `500` is not sent again, and neither is a request that timed out. Through 1.2.0 a query `POST` was sent once, and any answer other than `200` from Log Analytics, Graph, the Splunk parser or Graylog counted as a rejection (exit `1`).

```json illustrative
{
  "platform": "sentinel",
  "mode": "live",
  "status": "failed",
  "message": "Queries unverified on sentinel · 2 checked on 1 tenant · 1 unverified",
  "unverified": [
    {
      "rule": "00000000-0000-4000-8000-000000000042",
      "name": "Rare parent process",
      "tenant": "lab",
      "status": "unverified",
      "errors": ["Log Analytics answered HTTP 503 (ServiceUnavailable) on lab: Unexpected Error"],
      "warnings": [],
      "code": "query_unverified"
    }
  ],
  "advice": "the tenant answered with a server error or a rate limit, which says nothing about the query: run the check again",
  "failure": { "code": "query_unverified" }
}
```

### Which rules are checked

A live check sends each rule's query to the tenants a deploy would send the rule to. By default it reads every rule file directly in the rules folder, and checks each rule whose status maps to a strategy a `PREVIEW` or `RELEASE` run deploys: `PREVIEW`, `RELEASE` and `UNIVERSAL`. Rules whose status maps to `DISABLEMENT` or `DELETION` send no query: they are disabled or deleted, not deployed active. `--wide` drops the strategy filter, so `INERT` rules are checked too, on every tenant accepting the run's strategies.

`--strategy PREVIEW` or `--strategy RELEASE` narrows the check to the rules that run deploys, on the tenants that accept it. See [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md).

Three flags narrow the rule files and leave the rest alone:

- `--changed` reads the rule files a deploy of the same run reads. On a pull or merge request: the diff from the request's merge base. On any other GitHub Actions, GitLab CI or Azure Pipelines run: the pushed commit's diff. Outside CI: the last commit. A repository's first commit has no parent, so every file it holds counts as added. The [generated pipelines](../usage/workflows/ci-cd.md) pass `--changed`, so a pull request that edits one rule sends that rule's queries, not the whole catalogue's. A changed rule in `PRODUCTION` status is checked on the pull request, on the tenants that accept `RELEASE`, before it merges. When no changed rule has a block for the platform, the result is `skipped` with exit `0`. Outside CI, a repository with no commit yet has no last commit, so no rule changed: the result is `skipped` too, with a warning saying so. Outside CI the scope is the rule files the last commit changed, read from disk as they are now: a rule file in the rules folder that you edited or created, and that commit did not touch, is not read, and the run warns `N uncommitted object files are not in scope (…); commit them or pass --file`. On a push, `OPENTIDE_PUSH_BASE` names the commit the diff starts at ([CI/CD](../usage/workflows/ci-cd.md#which-commits-an-azure-push-deploys)); a wrong value exits `2`.
- `--file` and `--uuid` select rules by file or UUID. Each target must select a rule file directly in the rules folder. A target that selects none fails the run with exit `1` before any query is sent, and `--json` lists it under `unmatched`. `--changed` cannot be combined with either (exit `2`).

`--json` names the narrowing in `scope`: `changed` or `selected`.

Through 0.16.1 the generated pipelines passed none of these flags, so every run sent every rule's queries: on a catalogue of a few hundred Splunk rules, the check took most of an hour.

### Which tenants are checked

A rule is checked on the tenants a deploy sends it to: those whose `strategies` accept a run strategy that deploys the strategy its status maps to. A rule in `DEVELOPMENT` (`PREVIEW`) is checked on the tenants accepting `PREVIEW`; one in `PRODUCTION` (`RELEASE`) on those accepting `RELEASE`. A `manual` tenant is checked only for the rules that list it under `tenants`, and a rule's `tenants` list limits it to those tenants.

When an explicit `--strategy` leaves every rule without a tenant (for example, only `PREVIEW` rules under `--strategy RELEASE`), nothing needed checking: the result is `skipped` with exit `0`. Exit `2` is kept for rules that reach no configured tenant at all, where the check could never run.

Through 0.16.1 a live check without `--plan` reached every tenant a rule could reach, whatever the tenant's `deployment` class. Since 0.17.0 it follows deploy: a `PREVIEW` rule is not checked on a tenant that only accepts `RELEASE`. The pull request that moves the rule to a `RELEASE` status checks it there, before that change merges. On a push in CI that the production deploy will promote (a run with `RELEASE` among its strategies, `--changed`, promotion enabled in `deployment.toml`), each changed rule the promotion rewrites is checked with its promoted status, so on the tenants accepting `RELEASE`, as the deploy will send it. With `--debug` or `OPENTIDE_DEBUG=1`, as for the deploy, the preview promotes the whole rules folder. The `promotion_previewed` log line counts them; nothing is written.

A passing run ends with `✓ 4 queries valid on 2 tenants`; a failing one with `error: Queries rejected on sentinel · 4 checked on 2 tenants`, below the rejections the validator logged. `--json` reports the run's strategies and how many queries each tenant received, and the totals in `summary`. The sample is illustrative, because a live run needs tenant credentials:

```json illustrative
{
  "platform": "sentinel",
  "mode": "live",
  "status": "passed",
  "message": "4 queries valid on 2 tenants",
  "strategies": ["PREVIEW", "RELEASE"],
  "queries_validated": 4,
  "queries_per_tenant": { "Staging": 2, "Production": 2 },
  "summary": { "queries": 4, "tenants": 2 }
}
```

A run that sends no query never reports `passed`. When there are rules for
the platform but none of them resolves to a configured tenant, the command
reports `skipped`, names the reason in `message` and `advice`, and exits `2`,
the same code the generated CI credential guard uses for a check that did not
run. Through 0.14.2 that case printed `Query validation passed` with zero
queries sent, which made the generated pipeline's live gate a no-op. With no
rules for the platform at all, the result is still `skipped` with exit `0`:
there is nothing to check.

`--plan` and `DEPLOYMENT_PLAN` were removed in 0.17.0; either fails with exit `2` and names the `--strategy` to use.

### Supported platforms

Live query validation works on **eleven platforms**; the offline engine on fourteen, eleven of them the same:

| Platform | `--live` | Offline | Backtest |
|----------|:--------:|:-------:|:--------:|
| `sentinel` (KQL) | ✅ | ✅ | available (replayed) |
| `microsoft_defender` (KQL) | ✅ | ✅ | available (replayed) |
| `elastic` (Kuery, Lucene, EQL, ES\|QL) | ✅ | ✅ | available (native) |
| `splunk` (SPL) | ✅ | ✅ | available (replayed) |
| `sentinel_one` (S1QL) | ✅ | ✅ | available (estimated) |
| `carbon_black_cloud` (Lucene) | ✅ | ✅ | available (estimated) |
| `sysdig` (Falco) | ❌ `supported: false` | ✅ | no |
| `crowdstrike` (CQL) | ❌ `supported: false` | ✅ | available (replayed) |
| `harfanglab` (Sigma, YARA) | ✅ Sigma rules only | ✅ | no |
| `bitdefender` (YARA) | ❌ `supported: false` | ✅ YARA | no |
| `graylog` (Lucene, Graylog dialect) | ✅ | ✅ | available (replayed) |
| `exabeam` (Exabeam Query Language) | ✅ the filter, through Search | ✅ | available (replayed) |
| `google_secops` (YARA-L 2.0) | ✅ `verifyRuleText` | ✅ YARA-L | available (native) |
| `datadog` (Datadog search syntax) | ✅ the whole rule, through `rules/validation` | ✅ | available (estimated) |

### Exabeam live validation

`opentide validate query --platform exabeam --live` sends each sequence query of each rule, on each tenant deploy would send it to, as the `filter` of `POST /search/v2/events`, with `fields: ["*"]`, `limit: 1` and the last 15 minutes, the window the console's "Test Last 15 mins" uses. A `200` passes, the row count information only; a `400` fails the sequence with Exabeam's message; any other answer fails it too, never a pass. Each sequence is its own check, labelled `sequence 1`, `sequence 2`… when the rule has several. The condition, windows, grouping and outcomes are not checked on the tenant: no Exabeam API previews a rule. The API key needs **Search, Analyze and Export**.

### Datadog live validation

`opentide validate query --platform datadog --live` compiles each rule for each tenant deploy would send it to, notification aliases resolved, and sends the body to `POST /api/v2/security_monitoring/rules/validation`, Datadog's own rule check, which creates nothing. A `2xx` passes; a `400` fails the rule with each entry of Datadog's `errors[]` as `datadog_rule_invalid`; a rule that does not compile for the tenant (an alias it lacks, `datadog_notification_alias`) fails with the compiler's reason. Any other answer, or a rate limit that outlasts its waits, fails that rule only, never a pass. The application key needs `security_monitoring_rules_write` for the rule check.

`opentide validate query --platform datadog --live --file hunt.datadog` checks each `.datadog` file as a search, the way Log Explorer judges it, not wrapped in a rule: `POST /api/v2/logs/events/search` with the file's query (its surrounding blank lines dropped), the minute before now and `page.limit: 1`, on every Datadog tenant in turn, one search after another. A `200` passes, whatever it found; a `400` fails the file with Datadog's reasons (`query_rejected`, the file at line `1` in `rejected` and in the CI annotations, the file's path as the check's `rule` and `name`). A `403` or `401` fails the tenant (`authentication_failed`, with what a `403` means on Datadog: the application key's scopes, and Cloud SIEM activated), and the next tenant is checked. The application key needs `logs_read_data`. Only `.datadog` files go to Logs Search: a `.datadog` file with a rule file, `--uuid` or `--changed`, or another language's file, exits `2` (`usage_error`, `failure.argument` `--file`). Through 1.2 every query file was checked offline only. The same search check serves the SDK's `Connection.validate_query`.

A rule's `system: datadog` hunts (`response.procedure.searches`) are checked the same way, on Logs Search, after the rule and on each tenant its own check reaches: each hunt with a query is one of the rule's checks (`rule` its UUID, `name` its name), labelled `hunt <n>` by its place in `searches`, at the line of its `query` key in `rejected` and the CI annotations, and counted in `queries_validated` and `queries_per_tenant`. A hunt another system runs, one with no query and `opentide new`'s `...` stand-in are not sent. A rule's hunts are checked when the rule itself is: a hunt in a rule with no `datadog` block, or one no Datadog tenant takes, is checked offline only. A tenant that refuses a hunt's search fails as it does for the rule's check. Through 1.2 a `system: datadog` hunt was checked offline only.

### HarfangLab live validation

`opentide validate query --platform harfanglab --live` sends each Sigma rule to each tenant deploy would send it to, as a dry run of its create (`POST /api/data/threat_intelligence/SigmaRule/` with `dry_run: true`): the tenant compiles the rule and stores nothing. The rule is sent disabled, under an id made for the check and never its own, so the copy deployed there is never touched. A rule the tenant refuses fails with HarfangLab's message. An answer that says nothing about the rule leaves it unchecked, and the run exits `2`.

HarfangLab 6.3.25 is the version known to honour the dry run. The check does not trust the version: until a tenant has accepted a rule and stored nothing, opentide reads the check's id before and after each request. If the tenant stored the rule, the run stops, fails, and names the tenant and the id of the disabled rule for you to delete.

**YARA rules are not checked on the tenant.** HarfangLab ignores the dry run on a YARA file and would store it, so opentide never sends one. A run with both kinds checks the Sigma rules, warns how many YARA rules it left out, and gives that number as `rules_not_checked` in `--json`. A run of YARA rules alone is `skipped` with `supported: false`, and exits `0`. YARA is checked offline, without `--live`.

The API token needs the permission to create Sigma rules, as a deploy does ([doctor](./doctor.md#tenant-setup)).

### Elastic live validation and deploy

`opentide validate query --platform elastic --live` checks each rule against the tenant. It does not parse Kuery, Lucene, EQL, or ES|QL in-process.

- It emits configuration advisories as warnings. Each carries the stable code of the Elastic platform specification (`code` in the log record, which is also its event name), the same code the language server shows in the editor:

  | Code | Raised when |
  |------|-------------|
  | `lookback_zero` | `scheduling.lookback` is `0` (`0m`, `0s`, `PT0S`) |
  | `lookback_long` | `scheduling.lookback` exceeds `1h`. It is additional overlap added to `interval`, not the total window |
  | `threshold_lookback` | A `threshold` rule has `scheduling.lookback` above `scheduling.interval` |
  | `esql_metadata_id` | A non-aggregating ES\|QL query (no `STATS` step; `INLINE STATS` keeps rows) has no `METADATA _id`. Comments and strings do not count |
  | `risk_band` | An explicit `risk` score falls outside the RFC 0007 band for the rule's severity (`low` `0–21`, `medium` `22–47`, `high` `48–73`, `critical` `74–100`) |
  | `eql_maxspan_window` | An EQL `sequence` `maxspan` (`ms`, `s`, `m`, `h` or `d`, read from the `sequence` header) exceeds `scheduling.interval + scheduling.lookback` |
  | `eql_maxspan_lookback` | The `maxspan` fits that window but exceeds `scheduling.lookback`. A sequence gets one of the two EQL codes, never both |
  | `technique_not_enterprise` | The rule references a non-Enterprise (Mobile or ICS) ATT&CK technique, which is left out of the compiled `threat` |

  The three look-back codes are independent, so a threshold rule with a look-back over `1h` raises `lookback_long` and `threshold_lookback`. Each log record also carries `legacy_event`, the event name the code replaced (`elastic_lookback_zero_warning`, `elastic_lookback_long_warning`, `elastic_esql_metadata_id_warning`, `elastic_risk_score_band_warning`, `elastic_eql_maxspan_window_warning`, `skipping_non_enterprise_technique`). It is removed in the release after next. The tenant `setup.suppression = false` with a rule that configures `suppression` is a separate warning, `suppression_omitted_basic_license`.
- It runs the Elasticsearch and Kibana checks below, and asks Elasticsearch to parse each Lucene query of the rule (`language: lucene`, and an indicator match's `threat.language: lucene`): `POST <sources>/_validate/query?explain=true` with a `query_string` query, on the rule's sources (`*` when it names none). Kibana's preview raises no error for a Lucene syntax error such as `process.name:(`, so the rule fails with Elasticsearch's reason instead (`query_rejected`). Sources with no index yet leave the syntax unchecked, which is a warning; a `401` or `403` fails the tenant. A deploy does not send it.
- It posts the compiled rule to Kibana `rules/preview` with `invocationCount: 1` and a UTC `timeframeEnd`. The preview creates no rule, but it writes any alerts it raises to `.preview.alerts-security.alerts-<space>`, as a preview in Kibana does; Kibana cleans that index up itself. Entries in `logs[].errors` fail the rule. `logs[].warnings`, including a missing index, are warnings. HTTP 400 is a schema error, and any other non-200 response fails that rule. HTTP 401 or 403, or a missing preview-index privilege, fails that tenant and the remaining rules on it are skipped.

The same Elasticsearch and Kibana checks run before every `opentide deploy` to Elastic, against `elasticsearch_url` and Kibana with the tenant API key:

- ES|QL is sent to `POST _query` with `| LIMIT 0` appended. A `parsing_exception` fails the rule, including a query Kibana would still accept on create (for example `WHER`). On `verification_exception`, the `FROM` sources (not a trailing `METADATA` clause) are resolved. An empty resolution deploys with a warning; a resolution that finds indices fails the rule.
- When `data_view_id` is set, `GET /api/data_views/data_view/{id}` resolves its index pattern. A data view that cannot be read (for example `404`) fails the rule: `data_view_id` must name an existing data view, and opentide never creates one.
- Aggregation fields (`suppression.group_by`, `threshold.field`, `threshold.cardinality.field`, `new_terms.fields`) are checked with `_field_caps`. Each field must exist and be aggregatable, and a `_field_caps` call that fails fails the rule. For ES|QL, `group_by` must be one of the pre-flight columns. Empty indices deploy with a warning. A rule with no explicit source skips the check with a warning.
- Custom timestamp fields (`overrides.timestamp`, `eql.timestamp_field`) are checked with `_field_caps`. Missing indices or fields not yet mapped emit a warning; a failed `_field_caps` call or a field mapped with a non-date type (anything other than `date` or `date_nanos`) fails the rule.
- Indicator match (`threat_match`) mapping fields (`threat.mapping`) are checked against `threat.index` and the rule's event sources via `_field_caps`. Unonboarded indices or fields not yet mapped emit a warning; a failed `_field_caps` call or a field mapped with a non-searchable type fails the rule.

A rule that fails is not created or updated, and the command exits `1`. Later rules are still checked. An index pattern that matches nothing still deploys, with a warning.

Bitdefender (GravityZone has no dry run; its YARA is checked offline), CrowdStrike (CQL, checked offline only) and Sysdig (Falco, which has no rule preview) return unsupported for `--live` — never fake validation. The fields on each `configurations` block, required and optional, are the [platform specs](/docs/specifications/specs/platforms/). [Platforms](../usage/concepts/platforms.md#platform-block-schemas) links each one.

The result is a normal failure envelope, so `--json` shape does not change between
supported and unsupported platforms (an illustration: the docs check never runs `--live`):

```bash
opentide --json validate query --platform crowdstrike --live
```

```json illustrative
{
  "platform": "crowdstrike",
  "valid": null,
  "supported": false,
  "ok": false,
  "status": "failed",
  "message": "query validation not supported for crowdstrike"
}
```

The process exits `1`.

## SDK equivalent

```python
from opentide import Workspace

validation = Workspace.open(".").validate()
print(not validation.failed, len(validation.report["issues"]))
```

See [SDK workspace](../sdk/workspace.md#validate).

## Source

`crates/opentide-cli/src/commands/validate.rs`, `crates/opentide-cli/src/commands/validate_query.rs`, `crates/opentide-cli/src/commands/validate_live.rs`, `crates/opentide-workspace/` (the checks)
