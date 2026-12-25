---
title: Graylog
description: Connect a Graylog server, write an event definition and see what opentide checks and deploys.
---

# Graylog

A `graylog` block becomes a Filter & Aggregation event definition on Graylog 6.3 or later. Its query uses the Graylog search syntax, a form of Lucene.

| At a glance | Graylog |
|-------------|---------|
| `--platform` id | `graylog` |
| Query language | Lucene (Graylog dialect) |
| Offline check | yes |
| Live check (`--live`) | yes |
| `opentide query` | yes |
| Backtest | available (replayed) |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --graylog --yes
```

This writes `.opentide/configurations/platforms/graylog.toml` with a commented example. A tenant is one Graylog server; fill in yours:

```toml title=".opentide/configurations/platforms/graylog.toml"
[platform]
enabled = true

[[tenants]]
name = "graylog-prod"
strategies = ["PREVIEW", "RELEASE"]

[tenants.setup]
url = "https://graylog.example.com"
token = "$GRAYLOG_TOKEN"
streams = ["sysmon"]

[tenants.setup.stream_ids]
sysmon = "65f0c0ffee0123456789abcd"

[tenants.setup.notification_ids]
soc-slack = "65f0c0ffee0123456789abcf"
```

| Key | What to set |
|-----|-------------|
| `url` | The base URL of the Graylog web interface |
| `token` | A `$NAME` variable holding an access token |
| `stream_ids`, `notification_ids` | Aliases your rules use, each mapped to a 24-hex Graylog id |
| `streams` | Optional. Default streams for rules that name none |
| `tags` | Optional. Tags added to every definition (Graylog 7.2 or later) |
| `allow_leading_wildcard` | Optional. Copy the server's `allow_leading_wildcard_searches`. Default `false` |

A literal token, an unknown key or a bad id makes the configuration fail to load.

The token's user needs:

- `eventdefinitions:create`, `read`, `edit` and `delete`, with `read` on every definition
- `streams:read` on every stream a rule names
- `eventnotifications:read`, optional, so deploy can check notification ids

Check the token with `opentide doctor --live`.

<Callout type="warn" title="Update old Graylog servers">
Versions below 6.3.12, 7.0.16 and 7.1.12 have an access-token revocation flaw ([GHSA-j769-9gv9-65gr](https://github.com/Graylog2/graylog2-server/security/advisories/GHSA-j769-9gv9-65gr)). Deploy warns with `graylog_version_vulnerable`.
</Callout>

## Write a rule

A filter needs only a query:

```yaml title="objects/rules/office-mshta.yaml"
configurations:
  graylog:
    schema: platform::graylog::1.0
    status: STAGING
    query: EventID:1 AND ParentImage:/.*\\(winword|excel|powerpnt)\.exe/ AND Image:/.*\\mshta\.exe/
```

Add `aggregation` to count matches instead:

```yaml
    schedule: {every: 5m, window: 15m}
    aggregation:
      group_by: source
      condition: count() >= 3
    notifications: soc-slack
```

| Key | What it sets |
|-----|--------------|
| `query` | Required. The search |
| `streams`, `stream_categories` | Where to search. `streams` takes aliases; default: the tenant's `streams` |
| `schedule` | `every` (default `5m`) or a Quartz `cron`, and `window`, the time range searched |
| `aggregation` | `condition`, and optional `group_by` |
| `event_fields`, `event_key` | Fields to put on the event, and which of them form its key |
| `notifications` | Aliases from `notification_ids` |
| `priority` | `Informational` to `Critical`. Default: from `response.alert_severity`, else `Medium` |
| `alert` | `false` fires plain events instead of alerts |

The [Graylog specification](/docs/specifications/specs/platforms/graylog-1.0/) lists every key, including `event_limit`, `grace_period`, `backlog`, `summary` and `remediation`.

### Write an aggregation condition

Combine comparisons with `AND`, `OR`, `NOT` and parentheses, such as `count() >= 3 OR card(User) >= 2`. Compare with `>`, `>=`, `<`, `<=` or `==`.

The functions are `avg`, `card`, `count`, `latest`, `max`, `min`, `percentage`, `percentile`, `stddev`, `sum`, `sumofsquares` and `variance`.

### Add fields to the event

| Value in `event_fields` | What the event gets |
|-------------------------|---------------------|
| A field name, such as `User` | That field of the matching message |
| A string with `${`, such as `${source.User}` | A Graylog template. `source` means the matching message |
| `{template: "…"}` | Constant text or a template |
| `{lookup: {table: …, key_field: …}}` | A lookup-table value |

## What opentide checks

### Offline

`opentide validate` checks the block and reads the query as Graylog would. Block problems have `graylog_*` codes, and `opentide explain <code>` describes each.

Graylog has traps that a plain Lucene check would miss:

| Code | Problem and fix |
|------|-----------------|
| `graylog_leading_wildcard` | A term starts with `*` or `?`. Use a regex with a leading `.*`, or allow it on the server and tenant |
| `graylog_regex_unsupported` | `(?i)`, other `(?…)` groups, `\b` and backreferences do not work |
| `graylog_regex_operator` | Warning: an unescaped `#`, `&`, `@`, `<`, `>` or `~` is a regex operator |
| `graylog_regex_quote` | Warning: paired `"` in a regex are dropped |
| `graylog_open_range` | A range bound of `*` is refused. Write `field:>=1` |
| `graylog_double_backslash` | Warning: four backslashes match two |
| `graylog_analyzed_field` | Warning: a regex, wildcard or range on `message` matches single words only |
| `lucene_lowercase_operator` | Warning: `and`, `or`, `not` in lower case are searched as words |

Words with no operator between them are joined with `OR`.

<Callout type="info" title="Matching is case-sensitive">
Only `message`, `full_message` and `source` ignore case, and Graylog has no flag for other fields. To ignore case, add a pipeline that writes lower-case copies of the fields, and query those.
</Callout>

Three more warnings cover the block:

- `graylog_overlapping_window`: a filter's `window` is longer than `every`, so a message alerts twice.
- `graylog_all_streams`: no streams are set, so the rule searches everything the token can read.
- `graylog_title_duplicate`: two rules have one title.

To tell opentide about your own fields, [declare them in a log source](../configuration.md#the-datasets-a-log-source-fills).

### On your tenant

```bash
opentide validate query --platform graylog --live
```

Each query is sent to Graylog's own query validation on each tenant. A `403` fails only that query (`query_rejected`): it can be limited to one stream.

## Deploy

`PREVIEW`, `RELEASE` and `UNIVERSAL` all create a scheduled definition with its notifications. Use a [modifier](../configuration.md#modifiers) or a staging server to keep previews quiet. `DISABLEMENT` unschedules the definition and `DELETION` removes it.

- **Checked first.** A query Graylog cannot run is not saved (`graylog_query_invalid`). Graylog refuses a bare `*`; write `_exists_:source` to match every message.
- **Notifications.** Deploy fails a rule that names a notification Graylog does not have. Without `eventnotifications:read` it warns `graylog_notification_unchecked`.
- **Rule ids.** Commit the [deployment state](../concepts/deployment-state.md).
- **The marker.** Deploy tags each definition `opentide.<uuid>`, or before 7.2 ends its description with `opentide: <uuid>`. A rule with no id is found by it, so keep it.
- **Protected definitions.** An immutable definition is not changed (`graylog_definition_immutable`), nor one deleted that others depend on (`graylog_definition_in_use`).

### Older Graylog versions

| Version | Left out |
|---------|----------|
| 6.3 and 7.0 | `summary`, `tags`; `Informational` priority becomes `Low` |
| 7.1 | `tags` |
| 7.2 and later | Nothing |

Deploy warns when your block sets something the server cannot take (`graylog_field_unsupported_version`, `graylog_priority_collapsed`). Before 7.2, the ATT&CK ids go into the description and an `attack_techniques` event field.

## Backtest

The backtest replays the query over past messages. It cannot replay `stream_categories`, and of aggregations only one `count()` comparison. See [what cannot be backtested](../concepts/alert-budgets.md#what-cannot-be-backtested).

## Good to know

<details>
<summary>Errors</summary>

| Code | What happened, and what to do |
|------|-------------------------------|
| `graylog_tenant_unauthorized` | Wrong token (`401`). The tenant stops |
| `graylog_tenant_unreachable` | No answer. The tenant stops |
| `graylog_version_unsupported` | Below 6.3, or no version reported |
| `graylog_forbidden` | `403` on a rule, most often a missing `streams:read` |
| `graylog_alias_unknown` | A stream or notification alias the tenant does not define |
| `graylog_rule_lookup_failed` | The token cannot read every definition, or there are over 5,000. Nothing is created |
| `graylog_rule_duplicated` | Several definitions carry the marker. Keep one |
| `graylog_create_unconfirmed` | A create got no answer. Run deploy again; it adopts the definition if it exists |
| `graylog_definition_invalid` | Graylog refused a field |
| `graylog_definition_recreated` | The recorded definition was gone, so deploy created it again |

</details>

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [`opentide query`](../../cli/query.md)
- [Graylog specification](/docs/specifications/specs/platforms/graylog-1.0/)
