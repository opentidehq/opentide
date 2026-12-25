---
title: opentide lint
description: Keep your catalogue tidy with checks for file names, metadata, placeholders, techniques and query style.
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

All six run by default, unless [`lint.toml`](#configuration) turns one off.

| `--check` | What it reports | Fixed by `--fix` |
|-----------|-----------------|:----------------:|
| `filenames` | A file name that does not match the object's name ([convention](#filename-convention)) | yes |
| `metadata` | A missing required `metadata` key (note), or `reviewed` before `modified` (warning) | |
| `recommended` | A missing recommended field: a rule's `configurations` and `response` (note) | |
| `placeholders` | A value [`opentide new`](./new.md) filled in and you have not replaced | |
| `queries` | Slow or deprecated query styles, a KQL name nothing reads, two rules that [run the same query](./diagnostics.md#query_copied), and risky Elastic settings | |
| `rules` | A [technique ATT&CK removed](#techniques-attck-removed) (advisory), a rule that [names no false positive](./diagnostics.md#false_positives_empty) (note), or an [allow comment](#allow-one-finding) that gives no reason, names an unknown code, or covers nothing | techniques |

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
| `--plan <path>` | Lint nothing: print [the level of each lint](#see-what-applies) on one object |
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
| `group` | The code's [group](#groups) |
| `severity` | `error`, `warning`, `advisory` or `info` |
| `level_from` | The setting its level comes from, such as `default` or `[codes] evasion` |
| `path` | File, relative to the workspace |
| `uuid` | `metadata.uuid`, or `null` |
| `code`, `message` | What is wrong. `opentide explain <code>` describes it |
| `field_path` | The key concerned, or `[]` |
| `line`, `column`, `end_line`, `end_column` | One-based span, `end_column` exclusive. `null` if unknown |
| `yaml_line` | Zero-based line, or `null` for the whole file |
| `help` | What to do, or `null` |
| `fix` | The edits `--fix` would make in the file, or `null`. A rename is not an edit: see `expected` |
| `explain` | The `opentide explain` command |
| `assumes` | What the finding takes for granted, if anything |
| `places` | Only on an [undeclared table](#undeclared-tables): every place that reads it, each with `path`, `uuid`, `platform`, `field_path` and its span |

`allowed` lists the findings that [a comment allows](#allow-one-finding). Each has the keys above, its `reason`, and `comment_line`, the one-based line of the comment.

`skipped` lists what the run could not judge, such as an override whose condition it cannot read yet, with the reason. In text, `--verbose` prints it.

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

## Allow one finding

When a finding is right in general and wrong for one rule, accept it in the file, with the reason:

```yaml illustrative
configurations:
  sentinel:
    query: |  # opentide:allow kql_unscoped_search -- the host can appear in any table
      search "HOST-0042"
      | where TimeGenerated > ago(1h)
```

The finding leaves the report and the editor, and no longer fails `--strict`. The run counts it (`✓ 1 file clean · 1 allowed`). `--verbose` and `--json` list it with its reason, and SARIF has it as a suppressed result.

Write the comment in one of three places:

| Place | It covers |
|-------|-----------|
| At the end of a line | That line |
| Alone on a line | The next line that is neither blank nor a comment |
| On the key that holds a query | The whole query |

- Name several codes with commas: `# opentide:allow kql_unscoped_search, kql_leading_wildcard -- <reason>`. A [group](#groups) is not accepted.
- A comment without a reason allows nothing, and is `allow_reason_missing`. A misspelt code is `allow_code_unknown`.
- `allow_unused` tells you when the finding is gone, so you can delete the comment. It is not reported when the lint did not run, or while the query has an error.
- A finding about something absent is at the nearest key: `metadata` for a missing author, the first line for a missing `response`. One about the file's name is at `name`, and `--fix` does not rename a file whose comment allows it.
- Only a comment of the YAML file counts. A `#` inside the query is part of the query, so an allow comment is never deployed.
- An error of [`validate`](./validate.md) cannot be allowed.

In the editor, the quick fix **Allow `<code>` with a comment** writes it, and leaves the reason to you.

To silence a code everywhere, or for some objects, set its [level](#level-per-code) instead. To forbid comments on a code, set `allow = false` in an [override](#levels-for-some-objects).

## Configuration

Override the defaults in `.opentide/configurations/lint.toml`. Only the keys you set change. These are the defaults:

```toml
# Bundled defaults
[filenames]
enabled = true
style = "slug"

[metadata]
enabled = true
required = ["author", "organisation"]

[recommended]
enabled = true

[placeholders]
enabled = true

[queries]
enabled = true

[rules]
enabled = true
```

| Key | Tables | What it sets |
|-----|--------|--------------|
| `enabled` | Every check | `false` skips the check, unless `--check` names it |
| `severity` | Every check | `error`, `warning`, `advisory` or `info` for all its findings |
| `codes` | `[codes]`, `[<check>.codes]` | A [level per code](#level-per-code) or group |
| `max_runtime` | `[queries]` | A duration such as `"60s"`. No check reads it yet |
| `overrides` | `[[overrides]]` | [Levels for some objects only](#levels-for-some-objects) |
| `style`, `pattern` | `[filenames]` | The [filename convention](#filename-convention) |
| `style`, `pattern` | `[filenames.<kind>]` | A [convention for one kind](#a-convention-per-object-kind) |
| `required` | `[metadata]` | The `metadata` keys every object must fill |

- `required` replaces the default list. `[]` asks for no key.
- It takes `uuid`, `schema`, `version`, `created`, `modified`, `tlp`, `author`, `contributors`, `organisation` and `reviewed`.
- A key is missing when absent, `null`, blank or an empty list. `organisation` needs a `name`.
- Each object is asked only for keys its schema accepts, so `reviewed` applies to `rule::1.1` only.
- Turning `filenames` off also drops the unreadable-file and missing-`name` findings.
- `[tests]` takes the same keys. No lint is under it yet.
- The editor and the MCP server give each finding the level `lint` gives it.

For example, to require only authors and treat a missing one as an error:

```toml title=".opentide/configurations/lint.toml"
[metadata]
required = ["author"]
severity = "error"
```

A wrong value or a misspelt key stops the run with exit `2` and names it. This sample is illustrative:

```text illustrative
error: lint.toml [metadata].required: unknown metadata field(s) "owner". Known fields: uuid, schema, version, created, modified, tlp, author, contributors, organisation, reviewed
```

### Level per code

`severity` moves a whole check. `[codes]` moves one code, or a group of them, and leaves the others:

```toml title=".opentide/configurations/lint.toml"
[codes]
# Every lint of the group
performance = "advisory"
# Raised: --strict fails on it
kql_unknown_table = "error"
# Dropped
kql_wildcard_table = "off"
```

| Level | `--strict` fails | In the editor |
|-------|:----------------:|---------------|
| `error` | yes | Error |
| `warning` | yes | Warning |
| `advisory` | | Information |
| `info` | | Hint |
| `off` | | Nothing |

- A code wins over its group, and both win over the check's `severity`.
- `[queries.codes]` and the other `[<check>.codes]` tables still work, for codes of that check only. One file sets a code in one place.
- A code that does not exist is refused with a suggestion.
- `off` hides the finding and drops it from counts. `filename_mismatch = "off"` also stops `--fix` renaming.
- A code that only `validate` reports is accepted with a warning and changes nothing. `validate` does not read these levels: a query error stays an error.
- Retired codes, such as `filename_slug` and `missing_author`, are accepted, do nothing, and warn with their replacement.

#### Groups

| Group | Asks |
|-------|------|
| `reliability` | Can the rule fire, on every event it should? |
| `evasion` | Could an attacker slip past it? |
| `performance` | Does it do more work than it needs? |
| `noise` | Does it match more than its author meant? |
| `triage` | Does the alert help whoever gets it? |
| `tests` | Does the rule have tests? |
| `hygiene` | Is the file complete, current and in its place? |
| `portability` | Will it still mean the same elsewhere, or after an upgrade? |

### Levels for some objects

An `[[overrides]]` entry sets levels for the objects its `conditions` describe:

```toml title=".opentide/configurations/lint.toml"
[[overrides]]
name = "drafts"
conditions = { status = ["DEVELOPMENT"] }
codes = { performance = "off" }

[[overrides]]
name = "severe-in-production"
conditions = { severity = ["High", "Critical"], status = ["PRODUCTION"] }
codes = { evasion = "error" }
```

- Every key of `conditions` must match, and one value of its list is enough: `kinds`, `paths`, `objective_priority`, `platforms`, `tenants`, `severity`, `status`, `flags` and `uses`.
- A finding in one platform block is judged by that block. A finding on the whole object needs one block that meets every condition.
- A path pattern starts at the workspace root. `*` stays in one folder, `**` crosses folders, and a bracket is a bracket.
- When several entries match, the last one that sets the code decides.
- An entry in your file replaces the one of the same `name` in a shared configuration folder.
- `uses` matches nothing yet: opentide does not read what a query does. `lint --verbose` says so.
- `tenants` applies to nothing in the browser editor, which does not know where a rule deploys.
- `allow = false` marks a level nobody may lift in the object's own file: an [allow comment](#allow-one-finding) does nothing there.

### See what applies

`--plan` prints each lint that can report something on one object, its level, and the setting that decided:

```text illustrative
Encoded PowerShell on sentinel (High, PRODUCTION)
  kql_unknown_table                  error     [codes] kql_unknown_table
  kql_join_summarize_before_project  advisory  [codes] performance
  filename_mismatch                  warning   default
```

A rule gets a list for each of its platform blocks. `--json` has the same under `blocks`.

### Filename convention

`style` chooses the file name (without `.yaml` or `.yml`) that `lint` expects from the object's `name`:

| `style` | Expected for `Secrets read with a stolen cloud key` | On a mismatch |
|---------|--------------------------------|---------------|
| `slug` (default) | `secrets-read-with-a-stolen-cloud-key` | `filename_mismatch`, fixed by `--fix` |
| `name` | `Secrets read with a stolen cloud key` | `filename_mismatch`, fixed by `--fix` |
| `none` | Anything | Nothing |

`pattern` is an optional regular expression the whole name must match (Python's `re.fullmatch`). It combines with `style`:

```toml title=".opentide/configurations/lint.toml"
[filenames]
style = "name"
pattern = '^\[(SEN|XDR)\]\[[^\]]+\].+\[[^\]]+\]$'
```

A name that misses the pattern is `filename_pattern`, which `--fix` cannot repair. The finding's help shows the pattern.

`--fix` appends `-{uuid[:8]}` when another object already has the expected name, ignoring case.

<details>
<summary>Characters, reserved names and debug files</summary>

- `slug` keeps letters and digits in lower case and turns other runs into `-`.
- `name` removes `< > : " / \ | ? *`, control characters, and leading or trailing spaces and dots. Case counts.
- A name with nothing left, such as `???`, is not compared.
- A Windows device name such as `CON`, `NUL` or `COM1` gets a `_` in front: `_con` or `_CON`.
- A debug fixture (`*.debug.yaml`) is linted without `.debug`, which `--fix` keeps. It never collides with the object it copies.

</details>

#### A convention per object kind

`[filenames.threats]`, `[filenames.objectives]` and `[filenames.rules]` override `style` and `pattern` for one folder. Unset keys come from `[filenames]`.

```toml title=".opentide/configurations/lint.toml"
[filenames]
style = "slug"

[filenames.rules]
style = "name"
# The whole name must match, so a prefix ends in .+
pattern = '^\[(SEN|XDR)\]\[.+'
```

These tables take only `style` and `pattern`. Another kind, such as `[filenames.hunts]`, exits `2`.

[`generate docs`](./generate.md) always names pages `slugify(name)`, whatever your `style`. [`opentide new`](./new.md) names new files by your `style` (`none` keeps the slug).

### Templates follow `required`

[`opentide generate templates`](./generate.md) writes each `required` key uncommented in templates and snippets. Regenerate them after changing `required`. With the defaults:

```yaml
  author:
  #contributors:
    #-
  organisation:
    uuid:
    name:
```

Fill in the keys. An empty `organisation` fails `validate`, which needs its `uuid` and `name`.

### Placeholders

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

### Queries

The `queries` check reports query styles that would deploy but work badly: slow shapes (`kql_where_not_first`, `spl_wildcard`), deprecated commands, or Elastic settings that miss events (`lookback_zero`, `risk_band`). Queries a platform would reject are [`validate`](./validate.md#queries)'s job.

```text illustrative
warning[kql_where_not_first]: `where` is not the first operator after the table reference; filter before later operators
   ╭─▶ objects/rules/example.yaml:33:9
   │
32 │       | summarize count() by Account
33 │       | where Account != ""
   │         ━━━━━━━━━━━━━━━━━━━
   │
   ╰─ help: the KQL reference: https://learn.microsoft.com/kusto/query/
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

If the object already names the replacement, delete the old technique yourself. Pinned to an older ATT&CK version? Set `technique_removed = "off"` under `[codes]`.

## Related

- [`opentide validate`](./validate.md)
- [`opentide new`](./new.md)
- [Configuration](../usage/configuration.md)
- [Diagnostic codes](./diagnostics.md)
