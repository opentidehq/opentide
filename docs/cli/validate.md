---
title: opentide validate
description: Object validation (schema, UUIDs, uniqueness, configuration, queries) and platform query validation.
moved:
  --live: /docs/cli/validate-query/#--live
  a-403-from-log-analytics-or-graylog: /docs/cli/validate-query/#a-403-from-log-analytics-or-graylog
  datadog-live-validation: /docs/usage/platforms/datadog/#datadog-live-validation
  elastic-live-validation-and-deploy: /docs/usage/platforms/elastic/#elastic-live-validation-and-deploy
  exabeam-live-validation: /docs/usage/platforms/exabeam/#exabeam-live-validation
  harfanglab-live-validation: /docs/usage/platforms/harfanglab/#harfanglab-live-validation
  offline-the-analysis-engine: /docs/cli/validate-query/#offline-the-analysis-engine
  query-validation: /docs/cli/validate-query/#query-validation
  rejected-queries: /docs/cli/validate-query/#rejected-queries
  server-errors-and-rate-limits: /docs/cli/validate-query/#server-errors-and-rate-limits
  slow-queries-and-timeouts: /docs/cli/validate-query/#slow-queries-and-timeouts
  supported-platforms: /docs/cli/validate-query/#supported-platforms
  which-rules-are-checked: /docs/cli/validate-query/#which-rules-are-checked
  which-tenants-are-checked: /docs/cli/validate-query/#which-tenants-are-checked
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

In a GitHub Actions or Azure Pipelines job, each finding is also written to stdout as an annotation (`::error file=…,line=…,col=…,title=<code>::<message>`, or `##vso[task.logissue …]`), and the outcome line and a table of findings go to the job summary; GitLab gets the summary as `opentide-reports/summary.md`. `--json` turns these off. See [CI/CD](../usage/workflows/ci-cd-options.md#annotations-summaries-and-reports).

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

`rule_id`, `rule_id_bundle` and `rule_id::<tenant>` are not keys of any platform block. A rule that still carries one fails the `schema` check with `external_id_in_rule` at that field. Vendor ids belong in [deployment state](../usage/concepts/deployment-state.md); move them with [`opentide deploy migrate-state`](./deploy-state.md#deploy-migrate-state). A full-workspace run also checks every `*.json` under `.opentide/states/deployment/`, including orphan shards whose rule was deleted, and fails each unusable one with its `deployment_state_*` code (a non-canonical file name, a second file for the same rule, or a tenant key with surrounding spaces included). A run narrowed with `--file`, `--uuid` or `--type` checks the shards of the selected rules only. A rule without a shard is fine.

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
| `exclusion_lifetime` | error | `expires` is more than `max_lifetime` (365 days by default) after the HEAD commit's date (today without a commit) |
| `exclusion_unsupported` | error | An enabled, unexpired entry is on a platform that compiles none |
| `exclusion_adds_alerts` | error | An enabled, unexpired entry is on a rule whose form does not show that it can only remove alerts ([which rules take one](../usage/concepts/exclusions.md#which-rules-take-an-exclusion)) |
| `exclusion_operator_unsupported` | error | An operator or a value the platform cannot compile, or not without case ([per platform](../usage/concepts/exclusions.md#what-each-platform-compiles)) |
| `exclusion_let` | error | A `let` has no usable name or value, two values for one tenant, or a name the query declares |
| `exclusion_not_a_filter` | error | `raw` does more than remove rows, or is not of the platform's form |
| `exclusion_query` | error | The query with its exclusions fails the platform's offline check, and the query alone does not |
| `exclusion_expiring` | warning | `expires` is within `warn_before` (14 days by default) |
| `exclusion_expired` | warning | `expires` is past |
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

The `queries` check is one of the default checks. It reads every query the selected objects carry (each platform block's `query`, and hunts) and checks it offline with the analysis engine, in its own language: the check [`validate query`](./validate-query.md#offline-the-analysis-engine) runs, inside `validate`. `--check queries` runs it alone. It honours `--file`, `--uuid`, `--type`, `--strict`, `--watch` and `--fix` (no query finding has a safe fix).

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

## SDK equivalent

```python
from opentide import Workspace

validation = Workspace.open(".").validate()
print(not validation.failed, len(validation.report["issues"]))
```

See [SDK workspace](../sdk/workspace.md#validate).

## Source

`crates/opentide-cli/src/commands/validate.rs`, `crates/opentide-cli/src/commands/validate_query.rs`, `crates/opentide-cli/src/commands/validate_live.rs`, `crates/opentide-workspace/` (the checks)
