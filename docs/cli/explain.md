---
title: opentide explain
description: Find out what a diagnostic code means, or what a query or a rule really does.
---

# opentide explain

`opentide explain` answers two questions: what does this error code mean, and what does this query do? It reads no workspace for codes and needs no network.

## Explain a code

Every finding from `validate`, `lint`, `doctor` and the language server has a `code`. So does every failed command (`failure.code`, see [failure codes](./json-output.md#failure-codes)).

```bash
opentide explain vocab_unknown
opentide explain
opentide --json explain vocab_unknown
```

```text output-of="opentide explain vocab_unknown"
# vocab_unknown

A value is not in the vocabulary its field uses.

Severity: error. Reported by `opentide validate` (schema check).

## Example
```

The page says what the code means, shows an example, and how to fix it. In a terminal it is rendered as Markdown. Piped, in CI or under an agent, you get the Markdown source.

`code` is matched in any case. With `--json`, you get the code, its meaning and the page:

```json output-of="opentide --json explain vocab_unknown"
{
  "code": "vocab_unknown",
  "meaning": "A value is not in the vocabulary its field uses.",
  "markdown": "...",
  "ok": true,
  "status": "completed",
  "message": "A value is not in the vocabulary its field uses.",
  "command": "explain",
  "exit_code": 0
}
```

A lint's page also says why it matters, when to ignore it, and gives a query it reports beside one it does not. The same pages are in [Lint rules](./lint-rules.md) and [Diagnostic codes](./diagnostics.md), in the MCP [`explain`](../mcp/tools.md#explain) tool and behind the links of findings in your editor or a SARIF report. [Shell completion](./global-options.md#shell-completion) completes codes.

## List every code

Without a code, `explain` prints one line per code, sorted, then the count:

```bash
opentide explain
```

```text output-of="opentide explain"
analysis_engine                               The analysis engine loads: the Rust module compiled into opentide (`opentide._native`) behind the `queries` checks of `opentide validate` and `opentide lint`, `opentide validate query` and `opentide lsp`.
api_key_literal                               A `sharing.toml` block holds its API key as a literal.
```

With `--json`, `codes` is a list of `{code, meaning}` and `summary.codes` counts them. The list is left out of this sample:

```bash
opentide --json explain
```

```json output-of="opentide --json explain"
{
  "codes": "...",
  "ok": true,
  "status": "completed",
  "command": "explain",
  "exit_code": 0
}
```

## An unknown code

An unknown code exits `2` with `usage_invalid_choice`. `failure.suggestion` holds the closest code, when one is close:

```bash
opentide explain vocab_unknwn
```

```text output-of="opentide explain vocab_unknwn" exit=2
error: No diagnostic code "vocab_unknwn". Run 'opentide explain' to list them.
  help: did you mean "vocab_unknown"?
```

## A query or a rule

A query means more than its text says. An operator may ignore case, a platform may cut off results, and rules start a few minutes late. `opentide explain query` writes all of that out, without contacting a tenant.

```bash
opentide explain query --platform sentinel "SigninLogs | where ResultType != 0"
opentide explain query --query-file hunt.cql
opentide explain query --file objects/rules/ci-key-used-outside-ci.yaml
opentide --json explain query --rule 00000000-0000-4000-8003-000000000001
```

| Option | What to give |
|--------|--------------|
| `QUERY` | A query. `-` reads it from stdin |
| `--query-file` | A file with a query. Its extension sets the language |
| `--rule`, `--file` | A rule by UUID or path, explained as deploy sends it on each platform |
| `--platform` | The query's platform and language. For a rule, explain only this block |
| `--language` | The query's language, on a platform with several |
| `--tenant` | The tenant whose modifiers, exclusions and Splunk macros apply |

For a rule:

```bash
opentide explain query --file objects/rules/ci-key-used-outside-ci.yaml
```

```text output-of="opentide explain query --file objects/rules/ci-key-used-outside-ci.yaml"
CI key used outside CI

sentinel · kql

Limits that the query does not write
  schedule delay: "5m", the engine's, which cannot be changed
  cap n: 149, the engine's, which cannot be changed

What it does
  rows of AWSCloudTrail
  where
    EventName = "GetSecretValue"
  where
    UserIdentityUserName starts with "ci-" (any case of a to z)
  group by UserIdentityUserName, SourceIpAddress
    Reads = count()
  where
    Reads > 3
  alert
    schedule: {every: 15m, lookback: 1h, delay: 5m by engine}
    unit: row
```

The sample is shortened: the full answer also shows how empty columns and the address filter are read.

### Read the answer

What the query does not show comes first. A part appears only when it has something to say:

| Part | `--json` key | What it lists |
|------|--------------|---------------|
| Not known | `open` | What the vendor does not document, and the result depends on |
| Not computed | `not_computed` | Calls the query alone cannot answer, such as random numbers or an unknown saved search |
| Limits that the query does not write | `limits` | Platform defaults and fixed limits |
| Left out of the module | `left_out` | Parts of the query that change no result |
| Not said of the rule | `missing` | What the explanation does not say about the rule |

With `--json`, each entry of `queries` also has the `query`, `platform`, `language` and `module`. The `module` is the query translated into the [detection MIR](https://github.com/opentidehq/specifications/blob/main/specs/mir.md), a small common language. A query that cannot be translated has `module: null` and a `reason`. Positions count from 1, in characters of `query`.

It explains KQL, SPL, CQL, S1QL, PowerQuery, ES|QL, EQL, Kibana KQL, Lucene, Exabeam, Datadog, YARA-L, Falco and Sigma. It does not explain YARA rules, which read files rather than events.

### See the exclusions

A rule's [exclusions](../usage/concepts/exclusions.md) show as filters, each by name, including those in `exclusions.toml`. You see the ones that apply today. Pass `--tenant` for one tenant's.

With an exclusion named `build-agents`, part of the answer looks like this (not captured output):

```text illustrative
What it does
  rows of SecurityEvent
  set Computer = coalesce(Computer, "")
  where
    EventID = 4688
  where, by the exclusion build-agents
    not (Computer = "BUILD-01" (any case of a to z))
```

<details>
<summary>Exclusions in the JSON document</summary>

- `exclusions` lists each one with its `name` and `from` (`rule` or `workspace`).
- `query` is as the author wrote it. `sent` is what deploy sends, with exclusions applied.
- `sent` is `null` for Sysdig, where exclusions are exceptions beside the condition. It is also `null` for Elastic rules that are not `esql`, where they are `filters`.
- In the module, an exclusion's filter has `"from": "rule"` and its name in `via`, and no position.
- Findings in `open`, `not_computed` and `limits` that come from an exclusion name it in `exclusion`.

</details>

## Exit codes

| Code | When |
|------|------|
| `0` | The page, list or explanation was printed |
| `1` | No query could be explained: it does not parse, or its language is not supported |
| `2` | The code does not exist, or an `explain query` option is refused |

## Related

- [Lint rules](./lint-rules.md)
- [Diagnostic codes](./diagnostics.md)
- [`opentide validate`](./validate.md)
- [JSON output](./json-output.md)
