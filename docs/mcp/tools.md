---
title: MCP tools
description: Look up each tool an agent can call, with its parameters, its answer and when it reaches a tenant.
---

# MCP tools

These are the tools the opentide MCP server gives your agent. Every call answers for the files as they are on disk at that moment.

## All tools

| Tool | What it does | Reaches a tenant |
|------|--------------|------------------|
| [`search`](#search) | Find objects by text, UUID or ATT&CK technique | No |
| [`get_chaining`](#get_chaining) | Show how threats, objectives and rules connect | No |
| [`coverage`](#coverage) | Which rules detect a technique | No |
| [`graph`](#graph) | Where the catalogue has gaps | No |
| [`validate_rule`](#validate_rule) | Check one rule | No |
| [`validation_report`](#validation_report) | Check the workspace, a file or an object | No |
| [`explain`](#explain) | Explain a diagnostic code | No |
| [`validate_query`](#validate_query) | Check a query | With `live: true` |
| [`explain_query`](#explain_query) | Say what a query or rule does | No |
| [`run_query`](#run_query) | Run a query and return rows | With `live: true` |
| [`backtest_rule`](#backtest_rule) | Count the alerts a rule would raise | With `live: true` |
| [`deploy_rule`](#deploy_rule) | Preview or deploy a rule | With `dry_run: false` |
| [`deployment_status`](#deployment_status) | Where a rule is deployed | No |
| [`list_exclusions`](#list_exclusions) | List exclusions | No |
| [`explain_exclusions`](#explain_exclusions) | Show the query deploy would send with exclusions | No |

<details>
<summary>Behaviour hints a host uses to ask for approval</summary>

Every tool has a `title` and MCP `annotations`. All are read-only, not destructive, idempotent and closed-world, except:

| Tool | `readOnlyHint` | `destructiveHint` | `idempotentHint` | `openWorldHint` |
|------|:-:|:-:|:-:|:-:|
| `validate_query` | true | false | true | true |
| `run_query` | false | false | false | true |
| `backtest_rule` | false | false | false | true |
| `deploy_rule` | false | true | false | true |

`run_query` is not read-only because an Elastic `kuery` runs a rule preview that writes alerts to the preview index.

</details>

## How answers work

### Next actions

`validate_rule`, `validation_report` and `validate_query` add `next_actions`, the calls worth making next. The list is empty when there is nothing to do.

```json
{
  "tool": "explain",
  "arguments": { "code": "vocab_unknown" },
  "command": "opentide explain vocab_unknown",
  "reason": "what vocab_unknown means and how to fix it"
}
```

`command` is the same step as a command line, for an agent with a shell.

### Failures and `isError`

A tool that could not do what you asked sets `isError: true`, and still returns `status`, `message` and `error`. A verdict you may not like is a normal answer.

| Tool | `isError: true` when | A normal answer |
|------|----------------------|-----------------|
| `validate_query` | Nothing was checked: unsupported platform, refused argument, or a live check that could not finish | A valid or invalid query, or a live check every tenant answered |
| `explain_query` | Nothing was explained: refused argument, unknown rule, or no query has a module | The explanation, even if one of a rule's queries has no module |
| `run_query` | The call did not run, or any tenant failed | `status: "completed"` |
| `deploy_rule` | `action: "error"`: missing rule or block, or the deploy failed | A dry run (failing rules included) or a deploy that went through |
| `validation_report` | `queries` has another value | The report, whatever it finds |
| `validate_rule` | The rule is not in the catalogue | The rule's findings |
| Other tools | Malformed call, unknown tool, no workspace, or a text argument of 4 GiB or more | A lookup that finds nothing (`found: false`) |

## search

Start here when you do not know a UUID.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `query` | string | Required | Text or UUID. `""` matches everything the filters allow |
| `type` | string | `""` | `rule`, `threat` or `objective`. Other values are refused |
| `platform` | string | `""` | Exact platform key: `sentinel` never matches `sentinel_one` |
| `status` | string | `""` | A status of one of the rule's platform blocks |
| `technique` | string | `""` | ATT&CK id, case-insensitive |
| `actor` | string | `""` | Threat actor, such as `att&ck::G0006` or `G0006` |

```jsonc
// call
{ "query": "key", "type": "objective", "technique": "T1555.006" }

// answer
[
  { "uuid": "00000000-0000-4000-8002-000000000001", "type": "objective", "title": "Stolen CI key in use", "status": null }
]
```

- The answer is always a list of `{uuid, type, title, status}`. An unknown UUID gives `[]`.
- A rule's `status` lists its blocks' statuses, such as `"PRODUCTION, STAGING"`. It is `null` for other objects.
- `technique` looks in `techniques`, `tags.techniques`, `tags.attack` and `threat.att&ck`.
- For the full object, read `opentide://rules/{uuid}` (or `threats`, `objectives`).

## get_chaining

Shows what belongs together before you edit: threat → objective → rule, plus threat-to-threat links.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `uuid` | string | Required | An object's UUID. A signal UUID gives its objective |
| `depth` | integer, 0 or more | `1` | Hops to follow in each direction. `0` is the object alone |

```jsonc
// call
{ "uuid": "00000000-0000-4000-8002-000000000001" }

// answer
{
  "uuid": "00000000-0000-4000-8002-000000000001",
  "found": true,
  "type": "objective",
  "graph": {
    "threats": ["00000000-0000-4000-8001-000000000001"],
    "objectives": ["00000000-0000-4000-8002-000000000001"],
    "rules": ["00000000-0000-4000-8003-000000000001"]
  },
  "lineage": { "threats": ["…"], "objectives": ["…"], "rules": ["…"] },
  "chaining_index": {}
}
```

- With depth `1`, an objective shows its threats and the rules whose `detection_model` is that objective. Sibling rules are two hops away.
- When there is more beyond the depth, the answer adds `"truncated": true` and a `hint`.
- An unknown UUID gives `{"uuid": "…", "found": false, "graph": {}}`.

<details>
<summary>Threat chaining, signals and depth rules</summary>

- For a threat with `threat.chaining`, `graph` is `{relation: [threat UUIDs]}`, such as `{"sequence::precedes": ["…"]}`. `lineage` still lists the objects.
- `chaining_index` maps each returned threat that chains to its relations. It is `{}` when none does.
- A rule whose `detection_model` is a signal belongs to the signal's objective. Asking for a signal UUID adds `resolved_from: {"type": "signal", "uuid": "…"}`.
- `uuid` is matched ignoring case and surrounding spaces.
- `depth: 0` gives `graph: {}`, and `lineage` holds only the object.
- A negative or non-integer depth fails with `argument depth must be 0 or more, not -1`.

</details>

## coverage

Answers "what do we detect for T1555?" and "where are our gaps?".

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `technique` | string | `""` | Coverage for one technique. Empty returns the whole matrix |
| `tactic` | string | `""` | Echoed as `tactic_filter`. It does **not** filter anything |

```jsonc
// call
{ "technique": "T1555" }

// answer
{
  "technique": "T1555",
  "covered": true,
  "matched_techniques": ["T1555", "T1555.006"],
  "rules": ["00000000-0000-4000-8003-000000000001", "00000000-0000-4000-8003-000000000002"],
  "own_rules": ["00000000-0000-4000-8003-000000000001"],
  "inherited_rules": ["00000000-0000-4000-8003-000000000002"],
  "rule_coverage": [ … ]
}
```

A rule covers the techniques in its own `techniques` (`own_rules`). It also covers those it inherits from its objective, or from the objective's threats when the objective lists none (`inherited_rules`). This is how `opentide info coverage` counts too.

A parent technique includes its sub-techniques. `T1555.006` does not match a rule tagged only `T1555`.

Without `technique`, you get the matrix:

```jsonc
{
  "technique_count": 12,
  "matrix": { "T1555.006": ["…01", "…02"], "T1003": ["…02"] },
  "own_matrix": { "T1555.006": ["…01"] },
  "rule_coverage": [],
  "tactic_filter": null
}
```

`own_matrix` lists only rules that name the technique themselves.

<details>
<summary>rule_coverage: indirect coverage</summary>

```json
{
  "rule": "00000000-0000-4000-8003-000000000002",
  "direct": "00000000-0000-4000-8002-000000000101",
  "scope": null,
  "indirect": [
    {
      "objective": "00000000-0000-4000-8002-000000000104",
      "reason": "shares",
      "partial": true,
      "via": ["00000000-0000-4000-8099-000000000101"],
      "threats": ["00000000-0000-4000-8001-000000000101"]
    }
  ]
}
```

See [indirect coverage](../usage/concepts/indirect-coverage.md).

| Key | Meaning |
|-----|---------|
| `direct` | The objective the rule implements |
| `scope` | The signal a signal-level `detection_model` narrows that to, else `null` |
| `indirect` | Other objectives that include a signal the rule implements |
| `reason` | `owns` (defines a signal the rule implements) or `shares` (only reuses it) |
| `partial` | Always `true`: only the signals in `via` are covered |
| `threats` | The indirect objective's threats, covered in part |

Indirect coverage adds no rule to `rules` and no technique. Do not report an indirect objective as the rule's objective. A rule with no objective has no entry.

In the matrix, `rule_coverage` holds only rules that cover another objective. Ask for a `technique` to get every rule's entry.

</details>

## graph

Answers "which threats have nothing in production?" across the whole catalogue, as counts and gap lists.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `detail` | string | `"summary"` | Only `summary` is offered |

```jsonc
// answer, shortened
{
  "counts": { "threats": 3, "objectives": 2, "rules": 11, "signals": 1, "chained_threats": 2, "actors": 1 },
  "release_statuses": ["PRODUCTION"],
  "rule_blocks_by_status": { "PRODUCTION": 1, "STAGING": 10 },
  "rule_blocks_by_platform": { "sentinel": { "STAGING": 2 }, "splunk": { "PRODUCTION": 1, "STAGING": 1 } },
  "threats_without_objectives": {
    "count": 1,
    "items": [{ "uuid": "00000000-0000-4000-8001-0000000000a3", "type": "threat", "title": "Threat no objective covers", "status": null }]
  },
  "threats_without_rules": { "count": 1, "items": [ … ] },
  "threats_without_production_rules": { "count": 0, "items": [] },
  "objectives_without_rules": { "count": 1, "items": [ … ] },
  "threats_indirectly_covered": { "count": 0, "items": [] },
  "objectives_indirectly_covered": { "count": 0, "items": [] }
}
```

- A threat is covered when an objective lists it, and a rule counts for the objective (or signal) its `detection_model` names.
- A rule is in production when a block has a status that a release run deploys (`release_statuses`). Disable and delete statuses do not count.
- Each threat appears in the first gap that applies: no objective, then no rule, then nothing in production.
- `count` is the full number. `items` holds at most 25.
- The `_indirectly_covered` lists are objects without rules that a shared signal covers in part.

An invalid `deployment.toml` fails the call, as does another `detail`.

## validate_rule

Checks one rule against its schema and the objects it refers to.

| Parameter | Type | What it does |
|-----------|------|--------------|
| `uuid` | string, required | Rule UUID |

```json
{
  "valid": true,
  "errors": [],
  "warnings": [],
  "issues": [],
  "next_actions": [
    {
      "tool": "deploy_rule",
      "arguments": { "uuid": "00000000-0000-4000-8003-000000000001", "platform": "sentinel", "dry_run": true },
      "command": "opentide --json deploy --dry-run --strategy PREVIEW --all --platform sentinel",
      "reason": "preview the sentinel deployment; nothing is sent"
    }
  ]
}
```

- `errors` and `warnings` are strings. `issues` are the same findings with [diagnostic fields](#diagnostic-fields).
- A failing rule points to `explain`, then to `validate_rule` again.
- The suggested `command` previews every rule those strategies deploy. Use `--uuid <uuid>` in place of `--all` to preview this one.

## validation_report

The main check after every edit. Call it until `ok` is `true`.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `file` | string | `""` | One file. A bare file name matches every object file with that name |
| `uuid` | string | `""` | One object |
| `object_type` | string | `""` | `rule`, `threat` or `objective`. Other values are refused |
| `queries` | string | `"error"` | How a query the platform would reject is reported: `error`, `warn` or `off` |

Rule queries are checked offline. Query style findings come from [`opentide lint`](../cli/lint.md), not from here.

The answer has `ok`, `issues`, `warnings`, `stats` (with `queries_checked`) and `next_actions`:

```jsonc
// call
{ "file": "objects/rules/ci-key-used-outside-ci.yaml" }

// answer, one issue shown
{
  "ok": false,
  "issues": [
    {
      "code": "vocab_unknown",
      "severity": "error",
      "object_uuid": "00000000-0000-4000-8003-000000000001",
      "object_type": "rule",
      "file_path": "/work/detections/objects/rules/ci-key-used-outside-ci.yaml",
      "yaml_line": 7,
      "field_path": ["metadata", "tlp"],
      "message": "Value \"clearr\" is not a valid \"tlp::1.0\" vocabulary entry",
      "suggestion": "clear",
      "context": { "vocab": "tlp::1.0", "value": "clearr" },
      "path": "objects/rules/ci-key-used-outside-ci.yaml",
      "line": 8, "column": 8, "end_line": 8, "end_column": 14,
      "help": "did you mean \"clear\"?",
      "fix": { "safe": false, "edits": [{ "line": 8, "column": 8, "end_line": 8, "end_column": 14, "replacement": "clear" }] },
      "explain": "opentide explain vocab_unknown"
    }
  ],
  "warnings": [],
  "stats": { "objects_checked": 1 },
  "next_actions": [ … ]
}
```

`next_actions` points to `explain` for the first error, then back to `validation_report`. When a fix is safe, it suggests `opentide --json validate --fix`, which applies safe fixes and checks again.

A broken reference is one issue, `invalid_ref`, with the value in `context.value`.

### Diagnostic fields

| Field | Meaning |
|-------|---------|
| `path` | Relative to the workspace. `file_path` is absolute |
| `line` | Starts at 1. `yaml_line` starts at 0 |
| `column`, `end_column` | Start at 1, in Unicode characters. `end_column` is one past the end. `null` when unknown |
| `end_line` | Line of the last character. `null` when `line` is |
| `object_uuid` | The object at fault, or `""` |
| `help` | A suggestion in prose, or `null` |
| `fix` | `{safe, edits}`, or `null`. Each edit replaces the text between its two positions |
| `explain` | The command that explains the code |

Apply a fix as it is only when `safe` is `true`. That means it differs only in case, spaces, `-` or `_`, with no digits. Check other fixes against `help` first.

## explain

Explains a diagnostic code, as [`opentide explain`](../cli/explain.md) does.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `code` | string | `""` | An issue's `code`. Empty lists every code |

```jsonc
// call
{ "code": "vocab_unknown" }

// answer
{ "found": true, "code": "vocab_unknown", "meaning": "A value is not in the vocabulary its field uses.", "markdown": "# vocab_unknown\n\n…" }
```

For a lint, `markdown` is its page of [Lint rules](../cli/lint-rules.md), with an example it reports and one it does not.

An unknown code gives `found: false` with the closest code in `suggestion`. An empty `code` gives `{"found": true, "codes": [{"code", "meaning"}, …]}`.

## validate_query

Checks a query offline. With `live: true` it checks your **catalogue's rules** on the tenants instead, so ask a person first.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `query` | string | Required | The query to check offline. The live check ignores it |
| `platform` | string | Required | Picks the language and the product's rules |
| `live` | boolean | `false` | Check the catalogue rules on the tenants |
| `language` | string | `""` | Elastic: `esql`, `eql`, `kuery` (default) or `lucene`. HarfangLab: `yara` (default) or `sigma` |
| `position` | string | `"search"` | `search` for a free query, `rule` for [a rule's query](#checking-a-rules-query) |
| `stack` | string | `""` | Elastic ES\|QL only: the version to run on, such as `9.5`, or `serverless` |

```jsonc
// answer, offline
{
  "supported": true,
  "mode": "offline",
  "platform": "sentinel",
  "language": "kql",
  "valid": false,
  "status": "failed",
  "message": "1 error(s) in the kql query",
  "errors": [
    {
      "code": "kql_unknown_operator",
      "severity": "error",
      "message": "unknown tabular operator 'wher'",
      "line": 1, "column": 17, "end_line": 1, "end_column": 37,
      "suggestion": "where",
      "reference": "https://learn.microsoft.com/kusto/query/",
      "explain": "opentide explain kql_unknown_operator"
    }
  ],
  "warnings": [],
  "diagnostics": [ … ],
  "engine": { "engine": "1.0.0" },
  "next_actions": [ … ]
}
```

- `diagnostics` lists every finding, each at the level [`lint.toml`](../cli/lint.md) gives it: `error`, `warning`, `advisory` or `note`. One that is `off` is left out. Lints, such as slow query shapes, leave `valid` true at any level.
- Tables declared in [`visibility.toml`](../usage/configuration.md#the-datasets-a-log-source-fills) are known. Once a platform declares one, an undeclared table warns (`kql_table_not_declared`).
- An empty `query`, an unknown `language` or a bad `stack` gives `status: "failed"` and `valid: null`.

### Checking a rule's query

Pass `position: "rule"` while drafting a rule. The query is then checked as the rule block would check it:

| Platform | With `position: "rule"` |
|----------|-------------------------|
| `crowdstrike` | A Next-Gen SIEM correlation rule |
| `exabeam` | A sequence filter, with no `SELECT` or pipes |
| `datadog` | A detection rule's query |
| `google_secops` | The YARA-L rule the block assembles |
| `sentinel` | A scheduled analytics rule |

`sentinel_one` is always checked as a rule body. Check a hunt's PowerQuery with `validate_rule`. `position: "rule"` cannot be combined with `live: true`.

### The live check

The tenant check works for `carbon_black_cloud`, `datadog`, `elastic`, `exabeam`, `google_secops`, `graylog`, `harfanglab`, `microsoft_defender`, `sentinel`, `sentinel_one` and `splunk`. HarfangLab checks Sigma rules only, and counts YARA rules in `rules_not_checked`.

Other platforms answer `supported: false`. Every platform can be checked offline.

```json
{ "valid": null, "supported": false, "mode": "unsupported", "message": "query validation not supported for …", "errors": [] }
```

The answer is the document of `opentide --json validate query --live`, with `valid` added when every tenant answered. A tenant that is unreachable, refuses the credential or times out leaves `valid` out and fails the call.

On Datadog, check one search file with `opentide validate query --platform datadog --live --file <file>.datadog`.

## explain_query

Says what a query or rule does: unwritten limits, undocumented vendor behaviour and its full meaning. It contacts no tenant. See [explaining a query or rule](../cli/explain.md#a-query-or-a-rule).

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `query` | string | `""` | The query. Pass it with `platform` |
| `platform` | string | `""` | The query's product. With `rule`, only this block |
| `language` | string | `""` | On a platform with several languages |
| `rule` | string | `""` | A rule's UUID or name, instead of `query` |
| `tenant` | string | `""` | With `rule`: apply that tenant's modifiers and exclusions |

```json
{ "query": "SigninLogs | where rand() > 0.5", "platform": "sentinel" }
```

The answer has `rule` and `queries`. Each entry has `platform`, `language`, `label`, `query`, `sent`, `exclusions`, `reason`, `open`, `not_computed`, `limits`, `left_out`, `missing` and `module`. A query that cannot be explained has `module: null` and a `reason`. `sent` is what deploy sends, with exclusions applied.

## run_query

Runs a read-only query on your tenants, as [`opentide query`](../cli/query.md) does. `live: true` uses your credentials, so ask a person first.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `query` | string | Required | The query. Empty when you pass `rule` |
| `platform` | string | Required | Platform key |
| `tenant` | string | `""` | One name, several comma-separated, or `all`. Empty if there is only one |
| `live` | boolean | `false` | Send the query. Without it nothing is sent |
| `rule` | string | `""` | Run the query this rule (UUID) deploys |
| `since` | string | `"24h"` | Look-back, such as `15m`, `7d` or `PT1H` |
| `limit` | integer | `100` | Rows per tenant, at most 5000 |
| `language` | string | `""` | Elastic only: `esql`, `eql`, `lucene` or `kuery` |
| `index` | string | `""` | Elastic index patterns (comma-separated), or a CrowdStrike repository |

Without `live: true` the call refuses, and `next_actions` shows the live call:

```json
{
  "supported": true,
  "status": "failed",
  "platform": "sentinel",
  "message": "run_query sends the query to the tenant. Pass live: true.",
  "query_preview": "SecurityEvent | take 10",
  "next_actions": [ … ]
}
```

A live answer has `status`, `message`, `window`, `tenants`, `row_count` and `results`. Each result has `tenant`, `status` (`ok` or `failed`), `columns`, `rows`, `row_count`, `truncated`, `partial`, `warnings`, and `error` and `detail` on failure.

## backtest_rule

Counts the alerts a rule would have raised over a past window, so an agent can tune it. It is [`opentide backtest`](../cli/backtest.md) as a tool, and shares its cache and limits. `live: true` queries your data, so ask a person first.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `uuid`, `file` | string | `""` | The rule. Give exactly one |
| `platform` | string | `""` | Only this platform |
| `tenant` | string | `""` | Only these tenants, comma-separated |
| `window` | string | `""` | `1d` to `90d`. Empty uses `[backtest] window` |
| `as_deployed` | boolean | `false` | Measure the deployed version |
| `exclusions` | boolean | `false` | Add [what each exclusion removed](../cli/backtest.md#what-each-exclusion-removes). One more measurement each |
| `samples` | integer | `0` | Add up to 20 grouping keys, the noisiest entities |
| `plan` | boolean | `false` | Only say what would be measured. Contacts nothing |
| `live` | boolean | `false` | Measure |

Without `live` or `plan`, the call refuses (`usage_missing_option`, `argument: "live"`), and still returns the plan:

```json
{
  "supported": true,
  "mode": "plan",
  "status": "failed",
  "code": "usage_missing_option",
  "argument": "live",
  "message": "backtest_rule queries your tenant's data. This is the plan; pass live: true to measure.",
  "next_actions": [ … ]
}
```

A measured answer is the command's JSON with `supported`, `mode` and `exit_code` added ([the fields](../cli/json-output.md#the-backtest-document)). A rule over budget is still a normal answer: check `status` and `failure` (`backtest_over_budget` or `backtest_unmeasured`).

<details>
<summary>Errors, cancellation and limits</summary>

| Code | When |
|------|------|
| `usage_missing_option`, `usage_error` | Not exactly one rule |
| `usage_invalid_value` | `window` is not whole days, or `samples` is negative |
| `operation_unsupported` | No platform has a backtest. The tool is then not listed |

- The command's own codes, such as an unknown rule or a bad `backtest.toml`, come through unchanged.
- `samples` over 20 is capped, and the answer says `samples_capped`.
- A cancelled run is `interrupted` and a failed call (`exit_code` `2`, or `130`).
- `job_may_remain` means a job may still run on a tenant. Its name is in the server's log.

</details>

## deploy_rule

Previews a rule's deployment. A real deploy needs `dry_run: false` and credentials, so keep the default unless a person asks.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `uuid` | string | Required | Rule UUID |
| `platform` | string | Optional | Needed only when the rule has several platform blocks |
| `dry_run` | boolean | `true` | Preview. `false` creates or replaces the rule on the tenant |

```jsonc
// call
{ "uuid": "00000000-0000-4000-8003-000000000001", "platform": "sentinel", "dry_run": true }

// answer, shortened
{
  "action": "dry-run",
  "tenant": null,
  "rule_id": "00000000-0000-4000-8003-000000000001",
  "status": "STAGING",
  "dry_run": true,
  "platform": "sentinel",
  "message": "Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete",
  "plan": { "sentinel": ["00000000-0000-4000-8003-000000000001"] },
  "changes": [{ "platform": "sentinel", "tenant": null, "name": "CI key used outside CI", "action": "upsert" }],
  "payloads": { "sentinel": [{ "api_request": { "kind": "Scheduled", "properties": {} } }] }
}
```

`status` is the rule block's status. The answer also has the fields of [`deploy --dry-run`](../cli/deploy-results.md#payloads), plus `would_deploy` and `deploy_status`.

- A rule that would fail is still previewed: its `changes` row has `fails: true`, and `diagnostics` says why.
- When nothing would deploy, `would_deploy` is `false` and `message` says why.
- A missing block or status, or an undefined status, is `action: "error"`, with or without `dry_run`.

### A real deploy

A real deploy reads each rule back from the tenant, which can add up to 30 seconds. A rule not kept as sent is a `deploy_unverified` warning. A repeat can create the rule twice when no deployment state was recorded.

A refused or failed deploy answers like this, and `message` gives the cause:

```json
{
  "action": "error",
  "rule_id": "00000000-0000-4000-8003-000000000001",
  "status": "failed",
  "dry_run": false,
  "platform": "sentinel",
  "message": "Deployment to sentinel failed on CI key used outside CI: sentinel tenant 'lab' setup: azure_client_secret names the environment variable AZURE_CLIENT_SECRET, which is unset",
  "error": "deployment_failed"
}
```

## deployment_status

Says where a rule is deployed, from its [deployment state](../usage/concepts/deployment-state.md).

| Parameter | Type | What it does |
|-----------|------|--------------|
| `uuid` | string, required | Rule UUID |

```json
{
  "found": true,
  "uuid": "00000000-0000-4000-8003-000000000001",
  "platforms": {
    "sentinel_one": { "deployed": true, "rule_id": "12345", "external_ids": { "contoso": "12345" }, "tenants": [] },
    "sentinel": { "deployed": true, "rule_id": null, "external_ids": {}, "tenants": ["contoso"], "note": "…" }
  }
}
```

- `external_ids` maps tenant to the vendor's id, for the platforms that keep vendor ids. `rule_id` is set when exactly one tenant has one.
- Other platforms record nothing. `deployed` then only means the rule block names `tenants`, and `note` says so. Ask the tenant with `validate_query` or `run_query` and `live: true`.
- A state file that cannot be read adds `state_error`.

## list_exclusions

Lists the [exclusions](../usage/concepts/exclusions.md) in your rules and `exclusions.toml`, as [`exclusions list`](../cli/exclusions.md#list) does.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `rule` | string | `""` | Only entries for this rule (UUID or name) |
| `tenant` | string | `""` | Only entries that reach this tenant |
| `owner` | string | `""` | Only this owner's |
| `expiring` | integer | None | Only enabled entries ending within this many days |
| `expired` | boolean | `false` | Only entries past `expires`. Not with `expiring` |

The answer is `{exclusions, warnings}`. A list that cannot be read is a warning, and a faulty file is `{error, code}`.

## explain_exclusions

Shows one rule's exclusions on one tenant and the query deploy would send, as [`exclusions explain`](../cli/exclusions.md#explain) does.

| Parameter | Type | Default | What it does |
|-----------|------|---------|--------------|
| `rule` | string | Required | UUID or name |
| `tenant` | string | Required | The tenant |
| `platform` | string | `""` | Only this platform |

The answer is `{uuid, rule, tenant, platforms}`. Read each platform's `lands` and `takes` before you write an entry: they say [where the filter acts and which fields it may use](../cli/exclusions.md#explain). A platform whose entries cannot be compiled has `error`. An unknown rule or tenant gives `{error, code}`.

## Agent workflows

### Add a detection for a technique

```python
search(query="T1555.006")                   # find the objective
get_chaining(uuid=<objective>)            # its threats and rules
# write objects/rules/<name>.yaml from opentide://templates/rule, with detection_model=<objective>
validation_report(file=<new rule file>)   # apply fixes, explain(code) the rest, repeat until ok
deploy_rule(uuid=<new rule>, platform="sentinel", dry_run=true)
# a person reviews, merges and deploys
```

### Audit coverage

```python
graph()                                   # gaps across the catalogue
coverage()                                # technique → rules matrix
coverage(technique="T1555.006")             # one technique
search(technique=<gap>)                   # confirm nothing exists, then propose a rule
```

### Fix a broken reference

```python
validation_report(object_type="rule")     # find the invalid_ref
get_chaining(uuid=<rule>)                 # inspect related objects
# correct the UUID, then run validation_report again
```

## Agent guidelines

1. Call `validation_report` before suggesting edits, and after each edit until `ok` is `true`.
2. Apply `fix.edits` rather than guessing. Only `safe: true` edits need no review.
3. Keep `deploy_rule` on `dry_run: true`. A real deploy needs a person's approval, and people review and merge changes.
4. Ask a person before any `live: true` call.
5. Never claim a query is validated for an unsupported platform.
6. Do not expect `coverage(tactic=…)` to filter results.

## When something looks wrong

| You see | What to do |
|---------|------------|
| Empty or unexpected results | Check that the server's `OPENTIDE_REPO_ROOT` is your workspace ([configuration](./configuration.md)) |
| `workspace_not_found` | The server has no workspace. Set `OPENTIDE_REPO_ROOT` |
| A resource returns `{"error": "… not found"}` | The UUID or object type is wrong. Confirm with `search` |
| `validate_query` refuses | The `query` is empty or an argument is invalid |

## Related

- [MCP server](./index.md)
- [MCP resources](./resources.md)
- [MCP configuration](./configuration.md)
- [`opentide mcp`](../cli/mcp.md)
