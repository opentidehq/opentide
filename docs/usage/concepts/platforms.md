---
title: Platforms
description: What opentide can do on each security platform, and the page that shows how to connect it.
moved:
  crowdstrike-the-offline-cql-checks: /docs/usage/platforms/crowdstrike/#crowdstrike-the-offline-cql-checks
  datadog-cloud-siem: /docs/usage/platforms/datadog/#datadog-cloud-siem
  graylog: /docs/usage/platforms/graylog/#graylog
  splunks-advanced-table: /docs/usage/platforms/splunk/#splunks-advanced-table
  splunks-saved-search: /docs/usage/platforms/splunk/#splunks-saved-search
  splunks-search-macros: /docs/usage/platforms/splunk/#splunks-search-macros
  query-validation-policy: /docs/usage/concepts/platforms/#what-the-columns-mean
  platform-block-schemas: /docs/usage/concepts/platforms/#every-field-of-a-block
  attck-techniques: /docs/cli/deploy-results/#attck-techniques
---

# Platforms

Every platform is part of opentide: there is nothing else to install. Open your platform's page to connect it and write rules for it.

## Capability matrix

| Platform | `--platform` | Deploy | Live check | Offline check | [Query](../../cli/query.md) | Language | [Backtest](../../cli/backtest.md) | [Exclusions](./exclusions.md) |
|----------|--------------|:------:|:----------:|:-------------:|:-----:|----------|----------|------------|
| [Microsoft Sentinel](../platforms/sentinel.md) | `sentinel` | yes | yes | yes | yes | KQL | available (replayed) | available (inline) |
| [Microsoft Defender](../platforms/microsoft-defender.md) | `microsoft_defender` | yes | yes | yes | yes | KQL | available (replayed) | available (inline) |
| [Elastic Security](../platforms/elastic.md) | `elastic` | yes | yes | yes | yes | ES\|QL, EQL, Kibana KQL, Lucene | available (native) | available (inline) |
| [Splunk Enterprise Security](../platforms/splunk.md) | `splunk` | yes | yes | yes | yes | SPL | available (replayed) | available (inline) |
| [SentinelOne](../platforms/sentinel-one.md) | `sentinel_one` | yes | yes | yes | yes | S1QL, PowerQuery | available (estimated) | available (inline) |
| [Carbon Black Cloud](../platforms/carbon-black-cloud.md) | `carbon_black_cloud` | yes | yes | yes | yes | Lucene | available (estimated) | available (inline) |
| [CrowdStrike Falcon](../platforms/crowdstrike.md) | `crowdstrike` | yes | no | yes | yes | CQL | available (replayed) | available (inline) |
| [HarfangLab](../platforms/harfanglab.md) | `harfanglab` | yes | yes (Sigma) | yes | yes | Sigma, YARA | no | available (inline) |
| [Sysdig Secure](../platforms/sysdig.md) | `sysdig` | yes | no | yes | no | Falco | no | available (native) |
| [Bitdefender GravityZone](../platforms/bitdefender.md) | `bitdefender` | yes | no | yes | no | YARA | no | no |
| [Graylog](../platforms/graylog.md) | `graylog` | yes | yes | yes | yes | Lucene | available (replayed) | available (inline) |
| [Exabeam New-Scale SIEM](../platforms/exabeam.md) | `exabeam` | yes | yes | yes | yes | Exabeam Query Language | available (replayed) | available (inline) |
| [Google Security Operations](../platforms/google-secops.md) | `google_secops` | yes | yes | yes | yes | YARA-L 2.0 | available (native) | available (inline) |
| [Datadog Cloud SIEM](../platforms/datadog.md) | `datadog` | yes | yes | yes | yes | Datadog search | available (estimated) | available (inline) |
| [Rapid7 SIEM (beta)](../platforms/rapid7.md) | `rapid7` | no | no | no | no | LEQL | no | no (target: inline) |

### What the columns mean

- **Deploy**: opentide creates, updates, disables and deletes rules there.
- **Offline check**: opentide reads the query itself, on your machine. No tenant or credentials.
- **Live check**: `opentide validate query --live` asks the tenant whether the query is right. Where the answer is no, opentide says `supported: false`.
- **Query**: [`opentide query`](../../cli/query.md) runs a search and prints the results.
- **Backtest**: opentide counts the alerts a rule would have raised in the past. [How close the count is](./alert-budgets.md) depends on the platform: `native` and `replayed` run the rule itself, `estimated` is an approximation.
- **Exclusions**: expected matches a rule leaves out. `inline` puts them in the query, `native` uses the platform's own exceptions.

To read the same facts from a script, run `opentide --json info`.

## Turn a platform on

```bash
opentide setup platforms --sentinel --yes
```

This writes `.opentide/configurations/platforms/sentinel.toml`, where your tenants go. opentide deploys only to the platforms you turned on. [Configuration](../configuration.md) covers credentials and the settings all platforms share.

## Give each platform a staging tenant

A tenant is one instance of a platform: a workspace, an organisation, a console. With two, a new rule goes to staging from its pull request, and to production after the merge. When a pull request closes without merging, opentide [removes its staging copy](../../cli/deploy-cleanup.md#deploy-retire-staging).

[Statuses, strategies and tenants](./statuses-and-strategies.md) shows the settings.

### Two tenants of one backend

Do you have only one instance? Give it two tenants in the platform file: one that accepts `PREVIEW` for pull requests, one that accepts `RELEASE` for production.

A pull request can then **update** the production rule, which is how you tune a rule against production's logs. It never deletes or replaces it: such a row is `skipped` with `deployment_state_shard_kept`, and the production run deletes the rule after the merge.

Deploy to one of the two per run: `--strategy PREVIEW` in a pull request, `--strategy RELEASE` after the merge. On Sysdig, give both tenants the same `api_token`: with two, each fails on the other's tunings and definitions.

<details>
<summary>How opentide knows that two tenants are one backend</summary>

It compares these `setup` values:

| Platform | Compared |
|---|---|
| Microsoft Sentinel | `azure_subscription_id`, `resource_group`, `workspace_name` |
| Microsoft Defender | `tenant_id` |
| Splunk | `url` (its host), `port`, `app` (not for search macros) |
| SentinelOne | `url`, `account_id`, `site_id` |
| CrowdStrike | `customer_id` |
| HarfangLab, Graylog | `url` |
| Carbon Black Cloud | `url`, `org_key` |
| Elastic | `url`, `space` |
| Sysdig | `url`, `api_token` |
| Bitdefender | `url`, `api_key` |
| Exabeam | `region` or `api_url`, `client_id` |
| Google SecOps | `instance` |
| Datadog | `site` or `api_url`, `api_key` |

When the values cannot tell, opentide assumes one backend, and the message says the tenants *may reach* the same one. This happens in two cases:

- A value names a variable that the job does not set, as a production secret often is in a staging job.
- Only a credential differs (`api_token`, `api_key`, `client_id`), because one organisation can issue several.

If yours are separate, give the staging job the address values of the production tenant, not its secrets. Give each tenant its own variable names too: two backends that both read `$SYSDIG_SECURE_API_TOKEN` look like one. An address is compared as written, so an IP address and a host name count as two.

Each tenant of a [platform plugin](../../sdk/platforms.md#platform-plugins) is a backend of its own.

</details>

## Every field of a block

Your platform's page shows the common fields. The specifications list [every field of every block](/docs/specifications/specs/platforms/), required and optional.

## Add a platform of your own

A Python package can add one. See [platform plugins](../../sdk/platforms.md#platform-plugins). In CI, only the production job creates a plugin's rules.
