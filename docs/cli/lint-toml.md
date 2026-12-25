---
title: Configure lints
description: Choose which lints matter to your team, for which rules, and allow a single finding.
---

# Configure lints

`.opentide/configurations/lint.toml` decides which [lints](./lint-rules.md) matter to your team. Without the file, the defaults apply.

| To | Write |
|----|-------|
| Change the level of a lint, or turn it off | [`[codes]`](#level-per-code) |
| Be stricter on critical rules in production | [`[[overrides]]`](#levels-for-some-objects) |
| Accept one finding in one file | [An allow comment](#allow-one-finding) |
| See which level applies to a rule | [`opentide lint --plan`](#see-what-applies) |

## The file

Only the keys you set change. These are the defaults:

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
| `max_runtime` | `[queries]` | A duration such as `"60s"`. [`query_slow_measured`](./lint-rules.md#query_slow_measured) reports a query that ran longer on a tenant |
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

## Level per code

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

### Groups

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

## Levels for some objects

An `[[overrides]]` entry sets levels for the objects its `conditions` describe. Here drafts are left alone, and critical rules in production must pass:

```toml title=".opentide/configurations/lint.toml"
[[overrides]]
name = "drafts"
conditions = { status = ["DEVELOPMENT"] }
codes = { performance = "off" }

[[overrides]]
name = "critical-in-production"
conditions = { severity = ["Critical"], status = ["PRODUCTION"] }
codes = { evasion = "error", reliability = "error" }
allow = false
```

- Every key of `conditions` must match, and one value of its list is enough: `kinds`, `paths`, `objective_priority`, `platforms`, `tenants`, `severity`, `status`, `flags` and `uses`.
- A finding in one platform block is judged by that block. A finding on the whole object needs one block that meets every condition.
- A path pattern starts at the workspace root. `*` stays in one folder, `**` crosses folders, and a bracket is a bracket.
- When several entries match, the last one that sets the code decides.
- An entry in your file replaces the one of the same `name` in a shared configuration folder.
- `uses` matches nothing yet: opentide does not read what a query does. `lint --verbose` says so.
- `tenants` applies to nothing in the browser editor, which does not know where a rule deploys.
- `allow = false` marks a level nobody may lift in the object's own file: an [allow comment](#allow-one-finding) does nothing there.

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

- Name several codes with commas: `# opentide:allow kql_unscoped_search, kql_where_not_first -- <reason>`. A [group](#groups) is not accepted.
- A comment without a reason allows nothing, and is `allow_reason_missing`. A misspelt code is `allow_code_unknown`.
- `allow_unused` tells you when the finding is gone, so you can delete the comment. It is not reported when the lint did not run, or while the query has an error.
- A finding about something absent is at the nearest key: `metadata` for a missing author, the first line for a missing `response`. One about the file's name is at `name`, and `--fix` does not rename a file whose comment allows it.
- Only a comment of the YAML file counts. A `#` inside the query is part of the query, so an allow comment is never deployed.
- An error of [`validate`](./validate.md) cannot be allowed.

In the editor, the quick fix **Allow `<code>` with a comment** writes it, and leaves the reason to you.

To silence a code everywhere, or for some objects, set its [level](#level-per-code) instead. To forbid comments on a code, set `allow = false` in an [override](#levels-for-some-objects).

## See what applies

`--plan` prints each lint that can report something on one object, its level, and the setting that decided:

```text illustrative
Encoded PowerShell on sentinel (High, PRODUCTION)
  kql_unknown_table                  error     [codes] kql_unknown_table
  kql_join_summarize_before_project  advisory  [codes] performance
  filename_mismatch                  warning   default
```

A rule gets a list for each of its platform blocks. `--json` has the same under `blocks`.

## Filename convention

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

### A convention per object kind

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

## Templates follow `required`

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

## Related

- [`opentide lint`](./lint.md)
- [Lint rules](./lint-rules.md)
- [Configuration](../usage/configuration.md)
