---
title: opentide validate
description: Check that your threats, objectives and rules are correct and will deploy.
moved:
  --live: /docs/cli/validate-query/#check-on-your-tenants-with---live
  a-403-from-log-analytics-or-graylog: /docs/cli/validate-query/#a-403-from-log-analytics-or-graylog
  datadog-live-validation: /docs/usage/platforms/datadog/#on-your-tenant
  elastic-live-validation-and-deploy: /docs/usage/platforms/elastic/#elastic-live-validation-and-deploy
  exabeam-live-validation: /docs/usage/platforms/exabeam/#on-your-tenant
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

`validate` checks your objects and their queries, so you learn what a platform would reject before you deploy. Style that would not stop a deploy is the job of [`opentide lint`](./lint.md).

## Run it

Run it from anywhere inside your workspace. It needs no credentials.

```bash
opentide validate
```

A passing run prints one line, such as `✓ 3 objects valid · 0.9s`. A failing run shows each problem in its file, with what to run next. This sample is illustrative:

```text illustrative
error[vocab_unknown]: "clearr" is not a TLP value
  ╭─▶ objects/rules/ci-key-used-outside-ci.yaml:8:8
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

The most common variations:

```bash
# Fail on warnings too (use this in CI)
opentide validate --strict
# Check one file
opentide validate --file objects/rules/example.yaml
# Fix safe typos
opentide validate --fix
```

## Exit codes

| Exit | Meaning |
|------|---------|
| `0` | Passed. Warnings are listed but do not fail the run |
| `1` | Findings (`failure.code` `issues_found`), or warnings under `--strict` |
| `2` | The command line is wrong, such as two flags that contradict each other |

`--strict` lets through [`platform_not_enabled`](#platforms-this-workspace-has-not-enabled), and `leql_catalogue_not_synced`, which only says that a LEQL check did not run.

## Options

| Flag | What it does |
|------|--------------|
| `--check <name>` | Run one [check](#what-gets-checked) only |
| `--file <path>` | Check one file. Repeatable. See [Selecting a file](#selecting-a-file) |
| `--uuid <uuid>` | Check one object. Repeatable |
| `--type <type>` | Check only `rule`, `threat` or `objective`. Repeatable |
| `--strict` | Fail on warnings, and fail a full run that finds no objects |
| `--allow-empty` | With `--strict`: pass a workspace that has no objects yet |
| `--queries <mode>` | Report rejected queries as `error` (default), `warn` or `off`. See [Queries](#queries) |
| `--fix` | [Apply safe fixes](#fix-typos-with---fix), then validate again |
| `--dry-run` | With `--fix`: print the edits and change nothing |
| `--watch` | [Validate again on each save](#watch-files-while-you-edit) |
| `--format <name>` | `text` (default), `sarif` or `codequality`. See [Reports](#reports-and-ci-annotations) |
| `--output <file>` | Write the report to a file and still print the findings |

`--allow-empty` is refused without `--strict`. It still fails on a folder that is not a workspace.

## What gets checked

| Check | What it verifies | Runs by default |
|-------|------------------|:---------------:|
| `id-uniqueness` | No two objects share a UUID | yes |
| `uuid-format` | UUIDs are well formed | yes |
| `schema` | Each object matches its schema, vocabularies and references | yes |
| `configuration` | The files under `.opentide/configurations/` | yes |
| `queries` | Every query, offline, in its own language | yes |
| `cve` | Each `threat.cve` identifier exists | no |
| `sharing-config` | `sharing.toml`, before a `share push` | no |

One cause is one finding. A broken `detection_model` reference is reported as `invalid_ref` only.

### Queries

The `queries` check reads every query and hunt in the selected objects. It reports queries the platform would reject, such as `kql_parse_error` or `spl_unknown_command`. It also reports a `//` comment in a folded (`>`) query that hides the lines after it (`query_folded_comment`).

It needs no tenant and nothing extra to install. It is the same check as [`validate query`](./validate-query.md). Slow or deprecated query styles are [`lint`](./lint.md#queries) findings.

```bash
opentide validate --check queries --file objects/rules/example.yaml
```

| `--queries` | A rejected query | The run |
|-------------|------------------|---------|
| `error` (default) | An error | Fails with exit `1` |
| `warn` | A warning | Passes, unless `--strict` |
| `off` | Not checked | The other checks decide |

Use `warn` while you fix an existing catalogue. `--queries` with another `--check`, or `--check queries --queries off`, exits `2`.

A placeholder query (`...`) written by [`opentide new`](./new.md) is not checked here. [`lint`](./lint.md#placeholders) reports it.

If the query checker cannot load, the run fails with `engine_unavailable` in every mode but `off`.

### What a platform compiler needs

Some platform requirements are not in the schema. So for Sentinel, Elastic and Sysdig, `validate` also compiles each rule, exactly as `deploy --dry-run` does.

A rule the compiler rejects fails with the same code, such as `compile_missing_field`:

```text illustrative
error[compile_missing_field]: configurations.sentinel.grouping.alert is missing
   ╭─▶ objects/rules/lsass-access.yaml:41:5
   │
41 │     grouping:
   │     ━━━━━━━━
   │
   ╰─ help: Sentinel deploy requires incident grouping (grouping.alert.enabled)
```

Only rules a deploy would compile are compiled:

- The platform is enabled.
- The status deploys (`PREVIEW`, `RELEASE`, `UNIVERSAL` or `DISABLEMENT` strategy). `DESIGN` and `REMOVED` rules are skipped.
- The run has no other error.

Microsoft Defender adds findings of its own. `microsoft_defender_no_entities` and `microsoft_defender_impacted_asset_identifier` are warnings. `microsoft_defender_custom_details_limit` and `microsoft_defender_placeholder_limit` are errors.

### Configuration files

The `configuration` check reads `paths.toml`, `deployment.toml`, `visibility.toml`, `documentation.toml` and each `platforms/<id>.toml`. It catches a misspelt key before the next `deploy` or `generate docs`, such as `unknown_key` at `promotion.enabeld`. Values are never printed.

A run narrowed with `--file`, `--uuid` or `--type` skips it, unless you pass `--check configuration`.

<details>
<summary>Modifier, responder and visibility findings</summary>

- Platform `[[modifiers]]` are read as a deploy reads them. An old `modifications` table is [`modifier_legacy_syntax`](./diagnostics.md#modifier_legacy_syntax).
- Any other modifier fault is [`modifier_invalid`](./diagnostics.md#modifier_invalid).
- A rule that a modifier leaves invalid on a tenant is [`modifier_invalid_block`](./diagnostics.md#modifier_invalid_block), from the `schema` check.
- A malformed `[[responders]]` entry and an undeclared visibility asset are warnings.
- A `visibility.toml` log source is one dataset, named by its `name`.

See [Modifiers](../usage/configuration.md#modifiers).

</details>

### Sharing configuration

`opentide validate --check sharing-config` checks `sharing.toml`, as `opentide share push` does. It covers required MISP fields, block names, unknown keys, `max_tlp`, organisation UUIDs, object types and a `sharing/` directory.

A literal API key is a warning and is never printed.

### CVE check

The CVE check is opt-in, so that a plain `validate` works offline.

```bash
opentide validate --check cve
```

It looks up each identifier on [CIRCL Vulnerability-Lookup](https://vulnerability.circl.lu). An unknown identifier fails. It accepts:

- CVE (`CVE-2024-3094`)
- GitHub Security Advisories (`GHSA-rxwq-x6h5-x525`)
- GCVE (`GCVE-0-2024-3094` is stored as `CVE-2024-3094`)

If the service is unreachable, you get one `cve_lookup_unavailable` warning per threat, which fails `--strict`. Set `[cve] base_url` and `timeout` (seconds) in `documentation.toml`, and pass `--proxy` for a proxy. A setting of the wrong type fails with exit `1`.

### Exclusions

The `schema` check verifies each rule's [exclusions](../usage/concepts/exclusions.md) and the entries of [`exclusions.toml`](../usage/configuration.md#exclusions). The `configuration` check covers faults in the file itself. Expiry dates only warn, even under `--strict`.

<details>
<summary>Exclusion codes</summary>

| Code | What is wrong |
|------|---------------|
| `exclusion_invalid` | An entry has the wrong shape, such as a missing key or two operators |
| `exclusion_field` | `field` is not a field name in the query language |
| `exclusion_duplicate` | Two entries share a `name` |
| `exclusion_targets` | An `exclusions.toml` entry names neither `rules` nor `flags` |
| `exclusion_unknown_tenant` | `tenants` names a tenant the platform does not configure |
| `exclusion_missing_expiry` | A tenant entry, or any `exclusions.toml` entry, has no `expires` |
| `exclusion_lifetime` | An `expires` you add or change is further away than `max_lifetime` (365 days by default) |
| `exclusion_unsupported` | The platform cannot compile exclusions |
| `exclusion_adds_alerts` | The rule's form cannot show that the entry only removes alerts |
| `exclusion_operator_unsupported` | The platform cannot compile this operator or value without case |
| `exclusion_let` | A `let` has no usable name or value, or clashes |
| `exclusion_not_a_filter` | `raw` does more than remove rows |
| `exclusion_query` | The query fails only once the exclusions are added |
| `exclusion_field_unknown` | Warning: opentide's catalogue of the platform does not have this `field` ([what is looked up](./diagnostics.md#exclusion_field_unknown)) |
| `exclusion_expiring` | Warning: `expires` is within `warn_before` (14 days) |
| `exclusion_expired` | Warning: `expires` is past |
| `exclusion_unused` | Warning: an `exclusions.toml` entry targets no rule |

- Beside an entry, a Sysdig block's own exception name may not start with `opentide_` (`exclusion_duplicate`).
- `max_lifetime` counts from the date of the head commit. With no base branch to compare with, every entry is compared with today, as a warning.
- `exclusion_invalid` also covers a `cidr` with host bits or `/0`, both or neither of `match` and `raw`, and `false_positive`.
- `exclusion_not_a_filter`, `exclusion_operator_unsupported`, `exclusion_query` and `let` clashes need the compiled query, so they come once the rule has no other error.

See [which rules take an exclusion](../usage/concepts/exclusions.md#which-rules-take-an-exclusion) and [what each platform compiles](../usage/concepts/exclusions.md#what-each-platform-compiles).

</details>

### Schema identifier

Each object is checked against the revision its `metadata.schema` names, so different revisions pass side by side.

| `metadata.schema` | Result |
|-------------------|--------|
| Missing | `schema_missing` |
| Names another object type | `schema_validation` |
| Not registered, such as `rule::9.9` | `schema_validation`, then checked against the newest revision without the unknown-key check |

### Platforms this workspace has not enabled

A rule may have a block for a platform you have not enabled, such as an imported Splunk rule. The block is still validated. A valid one passes with a `platform_not_enabled` warning:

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

The warning does not fail `--strict`. [`deploy`](./deploy.md) and live `validate query` skip the platform until you enable it. A key that is not a platform (`configurations.splnk`) fails.

### Vendor rule ids

`rule_id`, `rule_id_bundle` and `rule_id::<tenant>` are not allowed in a rule (`external_id_in_rule`). Vendor ids live in [deployment state](../usage/concepts/deployment-state.md). Move them with [`opentide deploy migrate-state`](./deploy-state.md#deploy-migrate-state).

A full run also checks the files in `.opentide/states/deployment/`, including those of deleted rules. A broken one fails with a `deployment_state_*` code.

## Fix typos with `--fix`

`--fix` corrects values that differ from an allowed one only in case, spaces, `-` or `_`. It changes `Clear` to `clear`, or `Data-Breach` to `Data Breach`.

It never guesses. A value like `clearr`, an ATT&CK id or a broken reference is left for you.

Preview first:

```bash
opentide validate --fix --dry-run
opentide validate --fix
```

The preview prints the edits as a diff and writes nothing. It exits `1` while errors remain:

```text output-of="opentide validate --fix --dry-run" exit=1 state=vocabulary-case
--- a/objects/rules/ci-key-used-outside-ci.yaml
+++ b/objects/rules/ci-key-used-outside-ci.yaml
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

A real run prints a `fixed:` line per value, then the findings that are left:

```text illustrative
fixed: objects/rules/ci-key-used-outside-ci.yaml:8:8 "Clear" → "clear"

✓ Fixed 1 value in 1 file · 3 objects valid · 1.8s
```

Only the value changes: comments, quoting, key order, indentation and line endings stay. `--fix` honours `--file`, `--uuid`, `--type` and `--check`.

<details>
<summary>What --fix does when a file is busy or cannot be written</summary>

- If you saved over the value while it ran, your value is kept.
- A file that no longer parses, or would change in any other way, is left alone.
- Each file is written to a temporary file and moved into place, so a failed write keeps the original.
- A file that cannot be written gets a `warning:` line, and the run says `could not write 1 fix`.

</details>

With `--json`, `report` holds what is left, and the document gains `fixed`:

```bash
opentide --json validate --fix
```

```json output-of="opentide --json validate --fix" state=vocabulary-case
{
  "fixed": [
    {
      "path": "objects/rules/ci-key-used-outside-ci.yaml",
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

Under `--dry-run`, you get `would_fix` and `diff` instead of `fixed`.

## Watch files while you edit

```bash
opentide validate --watch
```

The command checks again each time you save an object file. Stop it with Ctrl-C (exit `0`). It reports the whole workspace on each run.

- It honours `--file`, `--uuid`, `--type`, `--check` and `--strict`.
- It cannot be combined with `--fix` or `--format` (`usage_error`, exit `2`).
- It is refused with `--json`, under a coding agent or with `OPENTIDE_OUTPUT=agent` (`usage_watch_needs_tty`, exit `2`).

<details>
<summary>What gets re-checked</summary>

A save that keeps the file's UUIDs re-checks that file only. Everything is re-checked when a file is added or removed, a UUID or reference changes, or a file stops or starts parsing.

In a terminal the output is redrawn in place. In a pipe or CI, each run prints its findings and one outcome line.

</details>

## Find out which files are checked

### Which workspace was checked

The CLI walks up from your folder to the [workspace root](./global-options.md#repository-root-resolution). The `--json` document names it under `workspace`. If it is the wrong one, `cd` into yours or pass `--repo`.

A full run that finds no objects passes, but says where it looked:

```text illustrative
✓ Validation passed, but no detection objects were found under ./
```

With `--strict` it fails with exit `1`, so a CI job pointed at the wrong folder cannot pass. The commit hook from `opentide setup` adds `--allow-empty`. The CI pipelines it writes do not, so they fail until you add your first object.

A run narrowed with `--file`, `--uuid` or `--type` that matches nothing fails with `scope_no_match`, or `file_not_found`.

### Selecting a file

| `--file` value | What it selects |
|----------------|-----------------|
| Relative path (`objects/rules/rule.yaml`) | That file, resolved from your folder or the workspace root |
| Absolute path | That file |
| Bare file name (`rule.yaml`) | Every object file with that name |

Every `--file` value must select an object. If one does not, the run fails, even when the others pass. A path that does not exist is `file_not_found`; a path that is not an object file is `scope_no_match`.

### Files in subfolders

Only files directly in an object folder are objects. `objects/rules/team-a/rule.yaml` is not checked, documented or deployed.

You get a `nested_object_file` warning, which fails `--strict`. Move the file up to make it an object.

### Files that are not valid YAML

A broken file is a `yaml_parse` error with the line and column where reading stopped. It is reported whatever `--check` you pass, and no other check sees the file.

## Read a finding

Each finding shows `severity[code]: message`, the path with `:line:column`, and the line itself. `help` and `note` lines follow. Run `opentide explain <code>` to learn what a code means, or see [Diagnostic codes](./diagnostics.md).

- Notes are not problems. They print only with [`--verbose`](./global-options.md), but `--json` and reports always include them.
- Paths are relative to your folder, or else to the workspace.
- In a terminal, paths are links. `OPENTIDE_LINKS=file|vscode|cursor|none` picks what opens them.

## Reports and CI annotations

```bash
opentide validate --strict --format sarif --output opentide-reports/validate.sarif
opentide validate --format codequality > gl-code-quality-report.json
```

| `--format` | Use it for |
|------------|------------|
| `sarif` | SARIF 2.1.0, for code scanning |
| `codequality` | GitLab `artifacts:reports:codequality` |

- Without `--output`, the report is all of stdout. With `--json`, `--output` is required.
- `--output` with `--format text` exits `2`.
- The exit code is the same as without `--format`.
- Findings that name no file are left out of the report.

In GitHub Actions and Azure Pipelines, each finding is also an annotation, and a table goes to the job summary.

GitLab gets `opentide-reports/summary.md`. `--json` turns both off. See [Annotations, summaries and reports](../usage/workflows/ci-cd-options.md#annotations-summaries-and-reports).

<details>
<summary>What a SARIF report holds</summary>

One run, with a rule per [diagnostic code](./diagnostics.md) and a result per finding. Each result has its region (columns count Unicode code points), the object's UUID and, for a typo, its fix.

</details>

## Use the JSON output

`--json` returns the same document whether or not you pass `--check`. The findings are always under `report`, and `checks` maps each check to its verdict.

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

```bash
opentide --json validate | jq '.report.issues'
```

### Diagnostic fields

Each entry of `report.issues` and `report.warnings` has these keys:

| Key | Value |
|-----|-------|
| `path` | File, relative to the workspace. `null` if no file is at fault |
| `file_path` | The same file, absolute |
| `line`, `column` | One-based start of the value. `null` if unknown |
| `end_line`, `end_column` | One-based end. `end_column` is just past the last character |
| `yaml_line` | Zero-based line |
| `help` | What to do, or `null` |
| `fix` | `null`, or `{ safe, edits }` |
| `explain` | The `opentide explain` command for the code |

- Columns count Unicode code points, so `🔥` is one column.
- For a block value or a missing field, `line` points at the key, so it can differ from `yaml_line + 1`.
- `edits` is a list of `{ line, column, end_line, end_column, replacement }`.
- `summary` counts `objects`, `errors`, `warnings`, `files`, `warning_files` and `fixable`. A query run adds `queries`.

From Python, use `Workspace.open(".").validate()`: see [SDK workspace](../sdk/workspace.md#validate).

## Related

- [`opentide validate query`](./validate-query.md): check queries, offline or on your tenants
- [`opentide lint`](./lint.md): style and conventions
- [Diagnostic codes](./diagnostics.md)
- [CI/CD](../usage/workflows/ci-cd.md)
