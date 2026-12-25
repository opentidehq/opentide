---
title: Rapid7 SIEM (beta)
description: Write a Rapid7 custom detection rule in LEQL and see what opentide checks and compiles. opentide does not deploy to Rapid7 yet.
---

# Rapid7 SIEM (beta)

A `rapid7` block is one custom detection rule of Rapid7 SIEM (InsightIDR): one LEQL query, what a match does, and an optional threshold over a window.

**Beta.** opentide's Rapid7 support is written from Rapid7's published sources alone. No request has been sent to a Rapid7 organisation. **opentide does not deploy to Rapid7 yet**: `opentide deploy` leaves `rapid7` rules out and says so.

| At a glance | Rapid7 |
|-------------|--------|
| `--platform` id | `rapid7` |
| Query language | LEQL |
| Offline check | the block and its query, by `opentide validate` |
| Deploy | no |
| Live check (`--live`) | no |
| `opentide query` | no |
| Backtest | no |
| Exclusions | no |

## Configure a tenant

```bash
opentide setup platforms --rapid7 --yes
```

This writes `.opentide/configurations/platforms/rapid7.toml` with a commented example:

```toml title=".opentide/configurations/platforms/rapid7.toml"
[platform]
enabled = true

[[tenants]]
name = "rapid7-eu"
strategies = ["RELEASE"]

[tenants.setup]
region = "eu"
api_key = "$RAPID7_API_KEY"
```

`region` is your organisation's: `us`, `us2`, `us3`, `eu`, `ca`, `au`, `ap`, `aps2` or `me1`. `aps2` and `me1` have no Log Search host. `api_key` is an organisation API key with rule write rights, always a `$NAME` placeholder.

## Write a rule

```yaml
configurations:
  rapid7:
    schema: platform::rapid7::1.0
    status: STAGING
    action: investigation
    priority: critical
    recommendation: Block the source address at the VPN gateway.
    query: |
      from(event_type = ingress_auth)
      where(result ISTARTS-WITH "FAILED" AND service = "VPN")
    threshold:
      min: 20
      max: 100
      within: 10m
      group_by: [source_ip]
      count_by: [account]
```

| Key | What it takes |
|-----|---------------|
| `query` | Required. `from(event_type = …)` then one `where(…)` |
| `action` | `alert` (default), `investigation`, `notable` or `assess`. An `assess` rule switches itself off after 7 days |
| `priority` | `info`, `low`, `medium`, `high` or `critical`, else derived from `response.alert_severity`. None with `notable` and `assess`; never `info` with `investigation` |
| `recommendation` | Advice shown on each detection |
| `threshold` | `min` and/or `max` (1 to 5000), `within` (minutes or hours, at most `24h`), `group_by` (up to 3 keys), `count_by` (1 key) |

`opentide validate` reports each mistake under its own code (`opentide explain rapid7_window`). It does not yet check `group_by` and `count_by` keys against Rapid7's event types.

## What a deploy will send

`opentide validate` compiles each rule into the create request's body, offline. The rule's `name`, `description` and `techniques` (its own and those of its `detection_model`) go with it, and the last line of the description is `opentide: <uuid>`, by which opentide will find its own rules. In a status that previews, `alert` and `investigation` become `notable`.

## Not verified on a tenant

Each of these is settled by one recorded call:

1. Whether Rapid7 stores and answers the query in another form than it was sent.
2. Whether `POST /rules/update` takes `threshold` as an object, and clears it with `null`.
3. Whether a sub-technique reads back nested under its parent.
4. Whether an update with a stale `old_value` is refused.
5. Whether a rule created through the API reads every log of its event type.
6. Whether obsoleted rules are listed, and whether they count against the quota.
7. Whether `POST /rules/_search` with `rule_set IN [CDR]` finds every custom rule.
8. Whether a log's `event_type` in Log Search uses the rule's event-type names.
9. Whether Log Search answers a statement it cannot parse with `400`.
10. What `NOT` does with an event that lacks the key.
