---
title: Carbon Black Cloud
description: Connect Carbon Black Cloud, write a watchlist rule in Lucene, and deploy it with opentide.
---

# Carbon Black Cloud

A `carbon_black_cloud` block becomes a report on a watchlist in Carbon Black Cloud Enterprise EDR. The report holds one indicator (IOC): your Lucene process search.

## At a glance

| Topic | Carbon Black Cloud |
|-------|--------------------|
| `--platform` | `carbon_black_cloud` |
| Query language | Lucene |
| Offline query check | yes |
| Live query check (`--live`) | yes |
| `opentide query` | yes |
| Backtest | available (estimated) |
| Exclusions | available (inline) |

## Connect a tenant

Create the watchlist in the console first: deploy never creates one. Then run:

```bash
opentide setup platforms --carbon-black-cloud --yes
```

This writes `.opentide/configurations/platforms/carbon_black_cloud.toml` with a commented example. Add a tenant for the organization you deploy to:

```toml title=".opentide/configurations/platforms/carbon_black_cloud.toml"
[[tenants]]
name = "prod"

[tenants.setup]
ssl = true
url = "$CBC_URL"
org_key = "$CBC_ORG_KEY"
token = "$CBC_TOKEN"
watchlist = "opentide"
```

Every rule needs a watchlist, from its block or from the tenant. Without one, the dry run fails.

The API token needs access to:

| To | Access |
|----|--------|
| Deploy | Read watchlists and reports, change them, and delete reports |
| Run `opentide query` or a backtest | Process search (`org.search.events` read) |
| Check a query with `--live` | Process search validation |

Check the connection with `opentide doctor --live`.

<Callout type="warn" title="One watchlist per tenant of an organization">
Two tenants with the same `url` and `org_key` must not use the same watchlist. A pull request run on staging would overwrite the production report. opentide refuses this with `carbon_black_tenant_watchlist_shared`.
</Callout>

## Write a rule

Add a `carbon_black_cloud` block to a [rule](../concepts/object-model.md):

```yaml title="objects/rules/shadow-copy-deletion.yaml"
configurations:
  carbon_black_cloud:
    schema: platform::carbon_black_cloud::1.0
    status: STAGING
    query: |
      process_name:vssadmin.exe
      AND process_cmdline:delete
      AND process_cmdline:shadows
```

Then run `opentide validate`. The lines of the query are joined with spaces before it is sent.

| Key | What to set |
|-----|-------------|
| `query` | Required. A Lucene process search using Carbon Black's [search fields](https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-fields/) |
| `watchlist` | A watchlist name. Default: the tenant's `watchlist` |
| `tags` | Extra report tags |
| `organizations` | Accepted, but it does not filter anything. Use `tenants` to choose tenants |

The report takes the rule's `name` as its title and the rule's description. Its severity comes from `response.alert_severity`:

| Informational | Low | Medium | High | Critical |
|---------------|-----|--------|------|----------|
| 1 | 3 | 6 | 8 | 10 |

A rule with no `response` gets 3. The report is also tagged with the block's `status`, the `detection_model` id and that objective's ATT&CK techniques.

Every key is in the [Carbon Black Cloud block specification](/docs/specifications/specs/platforms/carbon-black-cloud-1.0/).

## What opentide checks

### Offline

`opentide validate` checks the block's query and hunts with `system: carbon_black_cloud` in Carbon Black's Lucene dialect. For a `.lucene` file, add `--platform carbon_black_cloud`, or it is read as Elastic's dialect.

| Problem | Code | Level |
|---------|------|-------|
| The query does not parse | `lucene_parse_error` | error |
| `and`, `or` or `not` in lower case | `lucene_lowercase_operator` | warning |
| A word with no field after a field value | `lucene_bare_term` | warning |
| Elasticsearch syntax that Carbon Black reads as plain text | `lucene_elasticsearch_only` | warning |
| A field name that looks like a typo of a known one | `cbc_unknown_field` | warning |
| Two rules with the same name on the same watchlist | [`carbon_black_report_collision`](../../cli/diagnostics.md#carbon_black_report_collision) | error |

### Live

`opentide validate query --platform carbon_black_cloud --live` asks Carbon Black to parse the block's query. It runs no search.

An organization with no data can answer that any query is valid.

To see the matching processes, run the query with [`opentide query --platform carbon_black_cloud`](../../cli/query.md).

## Deploy

Run `opentide deploy --dry-run --strategy PREVIEW` to see each request first. What happens depends on the [strategy](../concepts/statuses-and-strategies.md) your rule's status maps to.

| Strategy | On Carbon Black Cloud |
|-------------|-----------------------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | The rule's report is created, or replaced with the rule's content |
| `DISABLEMENT` or `DELETION` | The report is deleted: Carbon Black has no disabled state |

### Carbon Black Cloud reports

Each rule has its own report. A report belongs to a rule when it has both the rule's name as its title and the rule's IOC.

- An update replaces the report's IOC, description, tags and severity. Changes made in the console are lost.
- A report with the same title but without the rule's IOC is never changed or deleted. Deploy creates the rule's own report beside it and warns `carbon_black_report_name_shared`. Both alert until you delete the other one.
- A dry run shows only the rule's own report.
- `deploy --prune` cannot remove reports. Before you delete a rule file, deploy it with a `DELETION` status, or remove the report from the watchlist by hand.

### Drift

[`opentide drift`](../../cli/drift.md) can report states you do not expect:

- A report with the rule's title but not its query reads `missing`.
- A disabled rule whose report still exists reads `lingering`.
- A `watchlist` set from a `$NAME` variable makes the rule `unreadable`. Write the name in the file.

### When a deploy fails

- **The watchlist refuses a new report.** Deploy deletes the report again. If that delete fails, the message gives the report id: delete it in the console.
- **A create gets no clear answer.** The rule fails, and the next deploy creates the report again. If the console then shows a second report of that title on no watchlist, delete it.

<details>
<summary>Renaming or disabling a rule in a pull request</summary>

A pull or merge request run, or a push without the `RELEASE` strategy, protects reports on a tenant that production uses:

- It does not edit or delete a report under another title, such as the old title after a rename.
- When a report under the new name exists, it updates it. Otherwise, if another report holds the rule's IOC, it writes nothing and the row is `skipped`.
- It does not delete the report of a disabled rule.

It warns `deployment_state_shard_kept` and names the reports it left. The production run after merge writes the new report and removes the old one.

The exception is a rule that production does not deploy: a rename moves its report. A pull request run does this only when the [inflight record](../../cli/deploy-state.md#pull-request-runs-the-inflight-id-record) shows that the copy belongs to this change alone.

</details>

<details>
<summary>Upgrading from opentide 1.3 or earlier</summary>

Those releases let rules share a report, named by a `report` key.

- A block that still sets `report` fails with [`carbon_black_report_removed`](../../cli/diagnostics.md#carbon_black_report_removed). Run `opentide migrate carbon-black-report --apply` ([migrate](../../cli/migrate.md#migrate-carbon-black-report)).
- Every deploy of a rule removes its IOC from any other report on its watchlist, and deletes a report left empty. The row warns `report_ioc_removed` or `report_auto_deleted`.
- A retired rule's own report is deleted (`report_deleted_with_rule`).
- If the tenant refuses one of these removals, the rule fails with `tenant_refused` and names each report. The next deploy tries again.

</details>

## Backtest

[`opentide backtest`](../../cli/backtest.md) estimates alert counts from process searches over up to 30 days of events. See [Alert budgets](../concepts/alert-budgets.md#platforms).

## Good to know

- [Exclusions](../concepts/exclusions.md) on Carbon Black cannot compare strings with `is`, `contains`, `starts_with` or `ends_with`. Use `raw` with a Lucene expression instead. Numbers, booleans and `cidr` on network connection fields work.
- An `opentide query` search that outlives `--timeout` still runs to the end on the tenant.

## Related

- [Exclusions](../concepts/exclusions.md)
- [`opentide deploy`](../../cli/deploy.md)
- [`opentide query`](../../cli/query.md)
- [CI/CD](../workflows/ci-cd.md)
