---
title: opentide lint
description: Keep your catalogue tidy with checks for file names, metadata, placeholders and query style.
---

# opentide lint

`lint` checks your conventions: file names, recommended metadata, leftover placeholders and query style. [`opentide validate`](./validate.md) decides whether your objects deploy; `lint` never replaces it.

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
# Rename files to match their names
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

Notes never fail the run.

## Checks

All five run by default, unless [`lint.toml`](#configuration) turns one off.

| `--check` | What it reports | Fixed by `--fix` |
|-----------|-----------------|:----------------:|
| `filenames` | A file name that does not match the object's name ([convention](#filename-convention)) | yes |
| `metadata` | A missing required `metadata` key (note), or `reviewed` before `modified` (warning) | |
| `recommended` | A missing recommended field: a rule's `configurations` and `response` (note) | |
| `placeholders` | A value [`opentide new`](./new.md) filled in and you have not replaced | |
| `queries` | Slow or deprecated query styles and risky Elastic settings | |

The editor reports the same `recommended_field_missing` finding. `reviewed_before_modified` applies to `rule::1.1` only.

Only files directly in `objects/threats/`, `objects/objectives/` and `objects/rules/` are read, or the folders set in [`paths.toml`](../usage/configuration.md). A file in a subfolder gets a `nested_object_file` warning and is not checked.

## Options

| Flag | What it does |
|------|--------------|
| `--check <name>` | Run only this check, even if disabled. Repeatable |
| `--changed` | Lint [only the files this run changed](#lint-only-what-changed) |
| `--file <path>` | Lint one object file or [query file](#query-files). Repeatable. Not with `--changed` |
| `--fix` | Rename files safely. Running it twice changes nothing more |
| `--strict` | Exit `1` if an error or warning is left |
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

A narrowed run reports the same findings on a file as a full run would. `--fix` renames only the selected files. The JSON result has `scope` (`changed` or `selected`).

### Query files

A `--file` with a query extension is linted as one query:

```bash
opentide lint --file hunting/lsass.kql
```

The extensions are those of [`validate query --file`](./validate-query.md#check-a-query-file). Lint reports its warnings and notes; errors are `validate`'s job. An unreadable or non-UTF-8 query file fails with exit `1`.

## Read the findings

Each finding shows `severity[code]: message`, the file, and the line. An `info` finding prints as `note`. This sample is illustrative:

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

- Notes are not problems. Their frames print only with [`--verbose`](./global-options.md). `--json` and reports always include them.
- Notes alone keep the `✓`, such as `✓ 6 notes in 6 files`, while the JSON `status` stays `issues`.
- A renamed file gets `note: renamed from <old path>`, and the count ends `· 1 fixed`.
- In GitHub Actions and Azure Pipelines, findings are also annotations. Azure has no level for notes.

### JSON findings

`--json` returns `findings`, `count` and `fixed`. `summary` counts `files`, `findings` and `fixed`.

| Key | Value |
|-----|-------|
| `check` | The check's name |
| `severity` | `error`, `warning` or `info` |
| `path` | File, relative to the workspace |
| `uuid` | `metadata.uuid`, or `null` |
| `code`, `message` | What is wrong. `opentide explain <code>` describes it |
| `field_path` | The key concerned, or `[]` |
| `line`, `column`, `end_line`, `end_column` | One-based span, `end_column` exclusive. `null` if unknown |
| `yaml_line` | Zero-based line, or `null` for the whole file |
| `help` | What to do, or `null` |
| `fix` | Always `null`: `--fix` renames files instead |
| `explain` | The `opentide explain` command |

A filename mismatch adds `expected`, the path the file should have. Under `--fix` it adds `fixed`, and `from` when renamed. `fixed` is `false` if a file already exists at `expected`.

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
| Query or Elastic block warning | `warning` |
| Query note | `info` |

To fail CI on a missing author, raise `metadata`'s `severity` to `warning` or `error`.

</details>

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
```

| Key | Tables | What it sets |
|-----|--------|--------------|
| `enabled` | Every check | `false` skips the check, unless `--check` names it |
| `severity` | Every check | `error`, `warning` or `info` for all its findings |
| `codes` | `[<check>.codes]` | A [severity per code](#severity-per-code), or `off` |
| `style`, `pattern` | `[filenames]` | The [filename convention](#filename-convention) |
| `style`, `pattern` | `[filenames.<kind>]` | A [convention for one kind](#a-convention-per-object-kind) |
| `required` | `[metadata]` | The `metadata` keys every object must fill |

- `required` replaces the default list. `[]` asks for no key.
- It takes `uuid`, `schema`, `version`, `created`, `modified`, `tlp`, `author`, `contributors`, `organisation` and `reviewed`.
- A key is missing when absent, `null`, blank or an empty list. `organisation` needs a `name`.
- Each object is asked only for keys its schema accepts, so `reviewed` applies to `rule::1.1` only.
- Turning `filenames` off also drops the unreadable-file and missing-`name` findings.
- The editor follows the `severity` of `[filenames]`, `[metadata]` and `[recommended]`.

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

### Severity per code

`severity` moves a whole check. A `codes` table moves one code and leaves the others:

```toml
[queries.codes]
# A note: --strict no longer fails on it
kql_join_summarize_before_project = "info"
# Raised: --strict fails on it
kql_unknown_table = "error"
# Dropped
kql_wildcard_table = "off"
```

A code's value wins over the check's `severity`. Put each code under the check that reports it:

| Table | Codes |
|-------|-------|
| `[filenames.codes]` | `filename_mismatch`, `filename_pattern`, `name_missing`, `yaml_parse`, `nested_object_file` |
| `[metadata.codes]` | `metadata_recommended`, `reviewed_before_modified` |
| `[recommended.codes]` | `recommended_field_missing` |
| `[placeholders.codes]` | `placeholder` |
| `[queries.codes]` | Query codes such as `kql_*`, `spl_*`, `lookback_zero` |

- A code that does not exist, or sits under the wrong check, is refused with a suggestion.
- `off` hides the finding and drops it from counts. `filename_mismatch = "off"` also stops `--fix` renaming.
- Query errors belong to `validate`, so `[queries.codes]` cannot change them. `validate` does not read `lint.toml` severities.
- Retired codes (`filename_slug`, `missing_author`, `missing_organisation`, `crowdstrike_unsupported`, `yara_x_incompatible`) are accepted, do nothing, and warn with their replacement.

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

A placeholder query is left to the `placeholders` check. If the query checker cannot load, `lint` exits `1` with `engine_unavailable`.

## Related

- [`opentide validate`](./validate.md)
- [`opentide new`](./new.md)
- [Configuration](../usage/configuration.md)
- [Diagnostic codes](./diagnostics.md)
