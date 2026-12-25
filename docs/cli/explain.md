---
title: opentide explain
description: What a diagnostic code means, and what a query or a rule does.
---

# opentide explain

`opentide explain` prints the page for one diagnostic code: what it means, an example, and how to fix it. Every finding `opentide validate`, `opentide lint`, `opentide doctor` and the language server report carries a `code`, and so does every failed command (`failure.code`, see [JSON output](./json-output.md#failure-codes)). With no code it lists them all.

`opentide explain query` says what a query or a rule does ([below](#a-query-or-a-rule)).

```bash
opentide explain vocab_unknown
opentide explain
opentide --json explain vocab_unknown
```

| Argument | Meaning |
|----------|---------|
| `[code]` | A diagnostic code, such as `vocab_unknown`, in any case. Omit it to list every code. |

The pages are bundled with opentide, its own under `src/opentide/data/diagnostics/` and those of the analysis engine's query codes, so `explain` reads no workspace and needs no network. The [Diagnostic codes](./diagnostics.md) reference is generated from the same pages, and each finding's help links to its section there: a SARIF report's rule help, and the language server's `codeDescription.href` (`https://opentide.org/docs/cli/diagnostics/#<code>`). The MCP server offers the same pages as its [`explain`](../mcp/tools.md) tool. [Shell completion](./global-options.md#shell-completion) completes the codes.

## One code

At a terminal the page is rendered as Markdown. Piped, in CI or under an agent it is the Markdown itself:

```text output-of="opentide explain vocab_unknown"
# vocab_unknown

A value is not in the vocabulary its field uses.

Severity: error. Reported by `opentide validate` (schema check).

## Example
```

With `--json`, the document carries the code, its one-line meaning and the whole page:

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

## Every code

Without a code, `explain` prints one line per code with its meaning, sorted by code, and ends with the count:

```bash
opentide explain
```

```text output-of="opentide explain"
analysis_engine                               The analysis engine loads: the Rust module compiled into opentide (`opentide._native`) behind the `queries` checks of `opentide validate` and `opentide lint`, `opentide validate query` and `opentide lsp`.
api_key_literal                               A `sharing.toml` block holds its API key as a literal.
```

With `--json` the codes are `codes`, a list of `{code, meaning}` in the same order (elided below), and `summary.codes` counts them:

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

A code opentide does not know is a usage error: `explain` exits `2` with `failure.code` `usage_invalid_choice`, `failure.argument` `code`, and the closest code in `failure.suggestion` when one is close:

```bash
opentide explain vocab_unknwn
```

```text output-of="opentide explain vocab_unknwn" exit=2
error: No diagnostic code "vocab_unknwn". Run 'opentide explain' to list them.
  help: did you mean "vocab_unknown"?
```

## A query or a rule

A query means more than it says: an operator ignores case, a missing field passes or fails a test, the engine cuts the result at a limit, and the platform waits a few minutes before each run. `opentide explain query` writes all of that out, from the query's module in the [detection MIR](https://github.com/opentidehq/specifications/blob/main/specs/mir.md), a small language that every query language is translated into. It contacts no tenant.

```bash
opentide explain query --platform sentinel "SigninLogs | where ResultType != 0"
opentide explain query --query-file hunt.cql
opentide explain query --file objects/rules/sentinel-kql-rule.yaml
opentide --json explain query --rule 00000000-0000-4000-8003-000000000001
```

| Option | Meaning |
|--------|---------|
| `QUERY` | A query; `-` reads it from stdin |
| `--query-file` | A file with a query, in the language of its extension |
| `--rule`, `--file` | A rule, by its UUID or its path. It is explained as deploy sends it, on each platform it configures |
| `--platform` | The platform of the query, which also says its language; for a rule, only this platform's block |
| `--language` | The language of a query, on a platform with several |
| `--tenant` | The tenant whose modifiers, exclusions and Splunk macros the rule gets |

```bash
opentide explain query --file objects/rules/sentinel-kql-rule.yaml
```

```text output-of="opentide explain query --file objects/rules/sentinel-kql-rule.yaml"
Sentinel KQL Rule

sentinel · kql

Limits that the query does not write
  schedule delay: "5m", the engine's, which cannot be changed

What it does
  rows of SecurityEvent
  where
    EventID = 4688
  keep the first 1, which the engine picks
  alert
    schedule: {every: 1h, lookback: 2h, delay: 5m by engine}
    unit: run
```

What the query does not show comes first, each part only when it has something to say:

| Part | `--json` | What it lists |
|------|----------|---------------|
| Not known | `open` | What the vendor does not document, and the result depends on |
| Not computed | `not_computed` | Calls whose answer the query alone does not give: a random number, a saved search that is not in the workspace, a function opentide does not translate |
| Limits that the query does not write | `limits` | Defaults and fixed limits of the platform |
| Left out of the module | `left_out` | Parts of the query that change no result |
| Not said of the rule | `missing` | What of the rule the module does not say |

### Exclusions

A rule's [exclusions](../usage/concepts/platforms.md#exclusions) are filters of what it does, each by its name, those of `exclusions.toml` included. They are the ones that apply today; pass `--tenant` for those of some tenants only.

```text
What it does
  rows of SecurityEvent
  set Computer = coalesce(Computer, "")
  where
    EventID = 4688
  where, by the exclusion build-agents
    not (Computer = "BUILD-01" (any case of a to z))
```

With `--json`, `exclusions` lists them, each with its `name` and where it is `from` (`rule` or `workspace`). `query` is the query as its author wrote it, and `sent` is the text that deploy sends, with the exclusions in it. A Sysdig rule's exclusions are exceptions beside its condition, so its `sent` is `null`. In the module, an exclusion's filter has `"from": "rule"` and its name in `via`, and no position, since `query` does not hold it. What `open`, `not_computed` and `limits` find in an exclusion has the name in `exclusion`.

Elastic rules that take exclusions in their `filters` are the exception: those are listed under `missing`.

With `--json`, each entry of `queries` also has the `query`, its `platform` and `language`, and the whole `module`. A query without a module has `module: null` and the `reason`. Positions are 1-based, in characters of `query`.

Every query language of opentide's platforms is explained: KQL, SPL, CQL, S1QL, PowerQuery, ES|QL, EQL, Kibana KQL, Lucene, Exabeam, Datadog, YARA-L, Falco and Sigma. YARA rules read a file and not events, so they are not.

## Exit codes

| Code | When |
|------|------|
| `0` | The page, the list or the explanation was printed |
| `1` | No query has a module: it does not parse, or opentide does not explain its language |
| `2` | The code is not a diagnostic code, or an option of `explain query` is refused |

## Source

`crates/opentide-cli/src/commands/explain.rs`, `crates/opentide-cli/src/commands/explain_query.rs`, `crates/opentide-cli/src/explain.rs`, and the pages in `src/opentide/data/diagnostics/`, from which `cargo xtask codegen` renders [Diagnostic codes](./diagnostics.md).
