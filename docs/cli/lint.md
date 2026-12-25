---
title: opentide lint
description: Keep your catalogue tidy with checks for file names, metadata, placeholders, techniques and query style.
moved:
  allow-one-finding: /docs/cli/lint-toml/#allow-one-finding
  level-per-code: /docs/cli/lint-toml/#level-per-code
  groups: /docs/cli/lint-toml/#groups
  levels-for-some-objects: /docs/cli/lint-toml/#levels-for-some-objects
  see-what-applies: /docs/cli/lint-toml/#see-what-applies
  filename-convention: /docs/cli/lint-toml/#filename-convention
  a-convention-per-object-kind: /docs/cli/lint-toml/#a-convention-per-object-kind
  templates-follow-required: /docs/cli/lint-toml/#templates-follow-required
---

# opentide lint

`lint` checks your conventions: file names, recommended metadata, leftover placeholders, techniques ATT&CK removed and query style. [`opentide validate`](./validate.md) decides whether your objects deploy; `lint` never replaces it.

## Run it

```bash
opentide lint
```

A clean catalogue prints one line. This is the [tutorial](../usage/tutorial.md) repository:

```text output-of="opentide lint"
✓ 3 files clean
```

The most common variations:

```bash
# Rename files to match their names, replace removed techniques
opentide lint --fix
# Fail CI on new problems only
opentide lint --strict --changed
```

## Exit codes

| Exit | Meaning |
|------|---------|
| `0` | Done. Without `--strict`, findings do not fail the run |
| `1` | With `--strict`, an error or warning is left (`failure.code` `issues_found`), or the run failed |
| `2` | Bad flags or a bad `lint.toml` |

Advisories and notes never fail the run.

## Checks

All six run by default, unless [`lint.toml`](./lint-toml.md) turns one off.

| `--check` | What it reports | Fixed by `--fix` |
|-----------|-----------------|:----------------:|
| `filenames` | A file name that does not match the object's name ([convention](./lint-toml.md#filename-convention)) | yes |
| `metadata` | A missing required `metadata` key (note), or `reviewed` before `modified` (warning) | |
| `recommended` | A missing recommended field: a rule's `configurations` and `response` (note) | |
| `placeholders` | A value [`opentide new`](./new.md) filled in and you have not replaced | |
| `queries` | Slow or deprecated query styles, a KQL name nothing reads, two rules that [run the same query](./lint-rules.md#query_copied), and risky Elastic settings | |
| `rules` | A [technique ATT&CK removed](#techniques-attck-removed) (advisory), a rule that [names no false positive](./lint-rules.md#false_positives_empty) (note), or an [allow comment](./lint-toml.md#allow-one-finding) that gives no reason, names an unknown code, or covers nothing | techniques |

The editor reports the same `recommended_field_missing` finding. `reviewed_before_modified` applies to `rule::1.1` only.

Only files directly in `objects/threats/`, `objects/objectives/` and `objects/rules/` are read, or the folders set in [`paths.toml`](../usage/configuration.md). A file in a subfolder gets a `nested_object_file` warning and is not checked.

## Options

| Flag | What it does |
|------|--------------|
| `--check <name>` | Run only this check, even if disabled. Repeatable |
| `--changed` | Lint [only the files this run changed](#lint-only-what-changed) |
| `--file <path>` | Lint one object file or [query file](#query-files). Repeatable. Not with `--changed` |
| `--fix` | Rename files safely, and replace techniques ATT&CK removed. Running it twice changes nothing more |
| `--strict` | Exit `1` if an error or warning is left |
| `--plan <path>` | Lint nothing: print [the level of each lint](./lint-toml.md#see-what-applies) on one object |
| `--format <name>` | `text` (default), `sarif` or `codequality` |
| `--output <file>` | Write the report to a file. Required with `--json`; needs `sarif` or `codequality` |

The report formats work as for [`validate`](./validate.md#reports-and-ci-annotations).

## Lint only what changed

If an old catalogue has many findings, gate only new work and clear the backlog later:

```bash
opentide lint --strict --changed
```

`--changed` reads the same diff as [`validate query --changed`](./validate-query.md#which-rules-are-checked):

- On a pull or merge request, the changes against the target branch.
- On other CI runs, the pushed commits.
- On your machine, the last commit. Uncommitted files are not linted, and you get a warning.

When nothing changed, the run passes with `No changed object file to lint`. Without a git checkout, or in a clone too shallow for the diff, it fails with exit `1`.

`--file` matches paths as [`validate --file`](./validate.md#selecting-a-file) does. A target that selects no object file fails with exit `1`, and `--json` lists it under `unmatched`.

A narrowed run reports the same findings on a file as a full run would. For an [undeclared table](#undeclared-tables), it lists the other rules that read it too. `--fix` renames only the selected files. The JSON result has `scope` (`changed` or `selected`).

### Query files

A `--file` with a query extension is linted as one query:

```bash
opentide lint --file hunting/lsass.kql
```

The extensions are those of [`validate query --file`](./validate-query.md#check-a-query-file). Lint reports its warnings and notes; errors are `validate`'s job. An unreadable or non-UTF-8 query file fails with exit `1`.

## Read the findings

Each finding shows `severity[code]: message`, the file, and the line. An `info` finding prints as `note`, an `advisory` one as `advisory`. This sample is illustrative:

```text illustrative
warning[filename_mismatch]: Filename 'Secrets read with a stolen cloud key.yaml' does not match slugify(name)='secrets-read-with-a-stolen-cloud-key'
  ╭─▶ objects/threats/Secrets read with a stolen cloud key.yaml
  ╰─ help: rename it to objects/threats/secrets-read-with-a-stolen-cloud-key.yaml

note[metadata_recommended]: Recommended metadata missing: author, organisation
  ╭─▶ objects/threats/Secrets read with a stolen cloud key.yaml:2:1
  │
1 │ name: Secrets read with a stolen cloud key
2 │ metadata:
  │ ━━━━━━━━
  │
  ╰─ help: add the missing keys under metadata

! 2 findings in 1 file · 1 warning, 1 note
→ opentide lint --fix · rename 1 file to match their names
```

- An advisory is worth reading and is yours to decide. It is shown like a warning, and in CI annotated as one, but never fails `--strict`.
- Notes are not problems. Their frames print only with [`--verbose`](./global-options.md). `--json` and reports always include them.
- Notes alone keep the `✓`, such as `✓ 6 notes in 6 files`, while the JSON `status` stays `issues`.
- A renamed file gets `note: renamed from <old path>`, a replaced technique `note: replaced T1562.001 with T1685`, and the count ends `· 1 fixed`.
- In GitHub Actions and Azure Pipelines, findings are also annotations. Azure has no level for notes.

### JSON findings

`--json` returns `findings`, `count`, `fixed` and `allowed`. `summary` counts `files`, `findings`, `fixed` and `allowed`.

| Key | Value |
|-----|-------|
| `check` | The check's name |
| `group` | The code's [group](./lint-toml.md#groups) |
| `severity` | `error`, `warning`, `advisory` or `info` |
| `level_from` | The setting its level comes from, such as `default` or `[codes] evasion` |
| `path` | File, relative to the workspace |
| `uuid` | `metadata.uuid`, or `null` |
| `code`, `message` | What is wrong. `opentide explain <code>` describes it |
| `field_path` | The key concerned, or `[]` |
| `line`, `column`, `end_line`, `end_column` | One-based span, `end_column` exclusive. `null` if unknown |
| `yaml_line` | Zero-based line, or `null` for the whole file |
| `help` | What to do, then the address of the lint's [page](./lint-rules.md). `null` for a renamed file |
| `fix` | The edits `--fix` would make in the file, or `null`. A rename is not an edit: see `expected` |
| `explain` | The `opentide explain` command |
| `assumes` | What the finding takes for granted, if anything |
| `places` | Only on an [undeclared table](#undeclared-tables): every place that reads it, each with `path`, `uuid`, `platform`, `field_path` and its span |

`allowed` lists the findings that [a comment allows](./lint-toml.md#allow-one-finding). Each has the keys above, its `reason`, and `comment_line`, the one-based line of the comment.

`skipped` lists what the run could not judge, such as an override whose condition it cannot read yet, with the reason. In text, `--verbose` prints it.

`lint` asks no tenant, so it lists `query_slow_measured` there too: once per `platform`, with the number of `blocks`. [`validate query --live`](./validate-query.md#slow-queries-and-timeouts) and [`backtest`](./backtest.md#output) report it.

A filename mismatch adds `expected`, the path the file should have. Under `--fix`, a finding it can fix has `fixed`, and a renamed file has `from`. `fixed` is `false` if a file already exists at `expected`, or if the edit could not be made.

<details>
<summary>Default severity of each finding</summary>

| Finding | `severity` |
|---------|------------|
| The file is not YAML, or not a mapping | `error` |
| The object has no `name` | `error` |
| File name does not match `style` or `pattern` | `warning` |
| A required `metadata` key is missing | `info` |
| `reviewed_before_modified` | `warning` |
| `recommended_field_missing` | `info` |
| `placeholder` | `warning` |
| Query or Elastic block warning, `query_copied` included | `warning` |
| Query note, `name_unused` included | `info` |
| `technique_removed` | `advisory` |
| `false_positives_empty` | `info` |
| `allow_reason_missing`, `allow_code_unknown` | `warning` |
| `allow_unused` | `info` |

To fail CI on a missing author, raise `metadata`'s `severity` to `warning` or `error`.

</details>

## Configuration

[`lint.toml`](./lint-toml.md) sets the level of each lint, turns lints off, and holds the file name convention and the required metadata. An [allow comment](./lint-toml.md#allow-one-finding) drops one finding in one file.

## Placeholders

`opentide new` fills required values with stand-ins so the file is valid at once. Each such line ends in `# opentide:placeholder`, and `lint` warns until you replace the value and delete the comment.

```text illustrative
warning[placeholder]: mitre_attack[0] holds a placeholder value written by opentide new
   ╭─▶ objects/threats/credential-dumping.yaml:30:7
   │
29 │   mitre_attack:
30 │     - T1548  # opentide:placeholder
   │       ━━━━━
   │
   ╰─ help: replace the value, then delete the '# opentide:placeholder' comment
```

The commit hook (`validate --strict --allow-empty`) lets a draft through. The CI pipeline also runs `lint --strict`, which does not. Until you replace it, a placeholder is exported like a real choice, such as in the ATT&CK coverage layer.

## Queries

The `queries` check reports query styles that would deploy but work badly: slow shapes (`kql_where_not_first`, `spl_wildcard`), deprecated commands, or Elastic settings that miss events (`lookback_zero`, `risk_band`). Queries a platform would reject are [`validate`](./validate.md#queries)'s job.

```text illustrative
warning[kql_where_not_first]: `where` is not the first operator after the table reference; filter before later operators
   ╭─▶ objects/rules/example.yaml:33:9
   │
32 │       | summarize count() by Account
33 │       | where Account != ""
   │         ━━━━━━━━━━━━━━━━━━━
   │
   ╰─ help: https://opentide.org/docs/cli/lint-rules/kql_where_not_first/
```

#### Undeclared tables

A table nobody declared needs one fix, however many rules read it. So `lint` reports it once, with the rules that read it. This sample is illustrative:

```text illustrative
warning[kql_unknown_table]: 'Firewall_CL' is not a table opentide knows; if the workspace holds it, declare it in visibility.toml
   ╭─▶ objects/rules/blocked-egress.yaml:18:9
   │
18 │         Firewall_CL
   │         ━━━━━━━━━━━
   │
   ├─ also: objects/rules/port-scan.yaml:21:9
   ╰─ help: declare it once: a [[logsources]] entry with name = "Firewall_CL" and system = "sentinel" in visibility.toml
```

- This covers `kql_unknown_table`, `kql_table_not_declared`, `spl_dataset_not_declared` and `elastic_dataset_not_declared`.
- `kql_unknown_table` is a note until the workspace has a [`visibility.toml`](../usage/configuration.md#the-datasets-a-log-source-fills), then a warning. An empty file counts.
- Each rule keeps its own level. The finding takes the highest one, and leaves out a rule where the lint is `off` or a comment allows it.
- The editor and the MCP server look at one rule, so they show the table in each rule, at that rule's level.

A placeholder query is left to the `placeholders` check. If the query checker cannot load, `lint` exits `1` with `engine_unavailable`.

### Techniques ATT&CK removed

A rule, threat or objective that names a technique ATT&CK has removed drops off a current coverage map. `--fix` writes the replacement when ATT&CK gives exactly one:

```text illustrative
advisory[technique_removed]: ATT&CK removed T1562.001 (Impair Defenses: Disable or Modify Tools): use T1685 (Disable or Modify Tools)
   ╭─▶ objects/threats/tampering.yaml:30:7
   │
30 │     - T1562.001
   │       ━━━━━━━━━
   │
   ╰─ help: replace it with T1685
```

If the object already names the replacement, delete the old technique yourself. Pinned to an older ATT&CK version? Set `technique_removed = "off"` under `[codes]` in [`lint.toml`](./lint-toml.md#level-per-code).

## Related

- [`opentide validate`](./validate.md)
- [`opentide new`](./new.md)
- [Configuration](../usage/configuration.md)
- [Configure lints](./lint-toml.md)
- [Lint rules](./lint-rules.md)
- [Diagnostic codes](./diagnostics.md)
