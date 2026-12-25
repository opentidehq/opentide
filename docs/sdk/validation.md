---
title: Query checks
description: "Check one query offline, or on a tenant, from Python."
---

# Query checks

Use these two calls to check one query on its own. To check every query in a workspace, use [`Workspace.validate`](./workspace.md#validate) or [`Workspace.lint`](./workspace.md#lint).

## Check a query offline

`opentide.analysis.check_query` needs no tenant and no vendor SDK:

```python
from opentide.analysis import check_query

findings = check_query("SecurityEvent | wher EventID == 4688", language="kql", platform="sentinel")
for finding in findings:
    print(finding.code, finding.severity, finding.line, finding.column, finding.message)
```

Lines and columns start at 1 and count Unicode characters. `end_column` is one past the end.

It reads these languages:

| Platform | Language |
|----------|----------|
| Sentinel, Microsoft Defender | KQL (`kql`) |
| Splunk | SPL |
| Elastic | ES\|QL, EQL, Kibana KQL, Lucene |
| Carbon Black Cloud, Graylog | Lucene |
| CrowdStrike | CQL (`cql`) |
| Sysdig | Falco conditions |
| HarfangLab, Bitdefender | YARA (`yara`) |
| Exabeam | Exabeam Query Language (`exabeam`) |
| Google SecOps | YARA-L 2.0 (`yaral`) |

### Check it as a rule's query

By default the query is checked as a search (`position="search"`). Pass `position="rule"` to check it as the platform's rule block would:

```python
check_query(query, language="cql", platform="crowdstrike", position="rule")
```

For CrowdStrike that means a Next-Gen SIEM correlation rule. For Exabeam it means a sequence filter.

`position="rule"` needs a `platform`, and raises `ValueError` without one.

If a language cannot be checked, the call raises `opentide.analysis.EngineUnavailableError`. It never passes silently.

<details>
<summary>The same check from Rust</summary>

Use `opentide::analysis::analyze_query_at(&QueryRequest::new(language, text).with_platform(Some(...)), QueryPosition::Rule)`.

A rule without a platform is not checked. The answer is one error, `query_position_needs_platform`, and `validate_position` says so before the call.

</details>

## Check a query on a tenant

`Connection.validate_query` runs the query on one tenant, as `opentide validate query --live` does. See [tenant operations](./workspace.md#tenant-operations).

- CrowdStrike, Sysdig and Bitdefender have no tenant check. They raise `operation_unsupported`.
- On HarfangLab, the query is a whole Sigma document, sent as a dry run. Other text is refused and not sent.

## Pick the right call

| Call | Where it checks |
|------|-----------------|
| `opentide.analysis.check_query` | Offline, in your process |
| `Connection.validate_query` | On a configured tenant |
| [`opentide validate query`](../cli/validate.md) | Offline by default, on the tenant with `--live` |
| MCP [`validate_query`](../mcp/tools.md#validate_query) | Offline by default, on the tenant with `live: true` |

## Related

- [Workspace](./workspace.md)
- [Migrating to Workspace](./migration.md)
