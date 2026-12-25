---
title: Platforms API
description: "Add a detection platform with a Python plugin, or deploy one compiled rule to a built-in platform."
---

# Platforms API

The built-in platforms work from every SDK and the command line, with no extra install. Read this page to add a platform of your own, or to deploy one rule from your own code.

## Platform plugins

A platform plugin is a Python package that adds a detection platform opentide does not ship. It has an `opentide.platforms` entry point named after the platform, pointing at a `PlatformPlugin`.

A complete sample, the platform `acme`, is in [`tests/fixtures/plugin_platform/`](https://github.com/opentidehq/opentide/tree/development/tests/fixtures/plugin_platform).

<Steps>

<Step>

### Write the plugin

A plugin's `configuration_model` is a pydantic model, so depend on `opentide[plugins]`. Without pydantic, the plugin fails to load and the message names the extra.

Override only what your platform supports. A method you leave out is a capability it does not have, and opentide answers `supported: false` for it. Never override one to report a success you did not get.

```python
from pydantic import BaseModel, ConfigDict, Field

from opentide.plugins import (
    DeployRequest,
    DeployResult,
    LiveCheck,
    PlatformPlugin,
    PlatformRefused,
    QueryRequest,
    QueryResult,
    Tenant,
)


class AcmeConfig(BaseModel):
    """A rule's configurations.acme block."""

    model_config = ConfigDict(extra="forbid")

    status: str | None = None
    query: str
    severity: int = Field(ge=1, le=5)


class AcmePlatform(PlatformPlugin):
    configuration_model = AcmeConfig

    def deploy(self, tenant: Tenant, request: DeployRequest) -> DeployResult:
        block = request.body["configuration"]
        if request.operation == "create":
            # create the rule from block["query"]; the platform answers its id
            ...
            return DeployResult(remote_id="acme-rule-17")
        # update, disable or delete the rule request.remote_id names
        ...
        return DeployResult(remote_id=request.remote_id)

    def validate_query(self, tenant: Tenant, request: QueryRequest) -> LiveCheck:
        # ask the tenant whether request.text runs
        ...
        return LiveCheck()

    def run_query(self, tenant: Tenant, request: QueryRequest) -> QueryResult:
        # search request.start to request.end, at most request.limit rows
        ...
        return QueryResult(rows=[{"host": "ws-1", "process": "cmd.exe"}])
```

</Step>

<Step>

### Register the entry point

```toml
[project.entry-points."opentide.platforms"]
acme = "acme_opentide:AcmePlatform"
```

The name is the platform's identifier: lower case letters, digits and `_`, starting with a letter. It keys the platform's block under `configurations` and names its configuration file.

The entry point can name a `PlatformPlugin` subclass (built with no arguments), an instance, or a function that returns one. A plugin cannot take a built-in platform's name.

</Step>

<Step>

### Configure the workspace

Install the package where opentide runs. Then enable the platform and add its tenants (instances of the platform):

```toml title=".opentide/configurations/platforms/acme.toml"
[platform]
enabled = true
name = "Acme"

[[tenants]]
name = "lab"
[tenants.setup]
url = "$ACME_URL"
token = "$ACME_TOKEN"
```

Put your platform's own keys in `[tenants.setup]`: your deployer gets that table and the tenant's name. An unknown key elsewhere in the file stops every command that reads it.

Rules configure it under `configurations.acme`. `opentide validate` checks that block with your `configuration_model`, or your own `check_configuration`. A problem shows as `schema_validation`, such as `acme: expected an integer`.

</Step>

<Step>

### Run it

Use the entry point's name as `--platform`:

```bash
opentide validate
# or --uuid, --file in place of --all; --dry-run sends nothing
opentide deploy --platform <plugin> --strategy PREVIEW --all
opentide validate query --live --platform <plugin>
opentide query --platform <plugin> --since 1h 'process | head'
```

`query --rule` and `query --file` read built-in platforms' blocks only. On a plugin's platform, pass the query as `QUERY` or `--query-file`, or the run fails with `usage_invalid_value`.

</Step>

</Steps>

### What a plugin receives

| Type | Fields |
|------|--------|
| `Tenant` | `platform`, `name`, `setup`, `lists`, `verify_tls` (its `ssl`), `timeout` (seconds) |
| `DeployRequest` | `rule_id` (the rule's UUID), `operation`, `remote_id`, `body` |
| `QueryRequest` | `text`, `language`, `start`, `end`, `limit`, `index`, `data_view`, `timeout` |

- `setup` is the `[tenants.setup]` table with every `$NAME` resolved. Never log its values.
- `lists` holds the tenant's lists of strings.
- `operation` is `create`, `update`, `disable` or `delete`. `remote_id` is the id an earlier `create` returned.
- `body` is `{"rule": <the rule>, "configuration": <its platform block>}`, with the tenant's `[[modifiers]]` applied.
- `language` is `--language`, or the block's `language` for a live check. `start` and `end` are UTC, such as `2026-11-01T00:00:00.000Z`.

### What it returns

| Method | Returns | Fails with |
|--------|---------|------------|
| `deploy` | `DeployResult(remote_id, operation)` | `PlatformRefused(message, detail)` or `PlatformAuthenticationError` |
| `validate_query` | `LiveCheck(errors, warnings, result)` | `PlatformRefused` for a refused query |
| `run_query` | `QueryResult(rows, columns, truncated, partial, warnings, ...)` | As `deploy` |
| `check_configuration` | A list of `ConfigurationFinding(path, message, warning)` | |

- `errors` in a `LiveCheck` fail the query even though the tenant ran it.
- `rows` holds at most `limit` rows, each a dict in column order.
- A finding's `path` is inside the platform block.
- Any other exception fails the call. In a query it fails that tenant only. In a deploy it stops the run.

`validate query --live` checks each rule's `configurations.<platform>.query`.

### Deployment

A plugin platform deploys like the platforms that keep vendor ids:

- `--strategy` is required, and the block's `status` decides whether a run sends the rule.
- `PREVIEW` and `RELEASE`, tenants' `strategies`, `--wide` and `--keep-deprecated` work as usual.
- `--dry-run` shows the plan and the block each tenant would receive.

Ids are stored in the rule's [deployment state](../usage/concepts/deployment-state.md), `.opentide/states/deployment/<uuid>.json`, under `platforms.<plugin>.<tenant>`.

| Stored id | Your plugin receives |
|-----------|----------------------|
| None | `create`. The `remote_id` you return is recorded |
| Yes | `update`, `disable` or `delete`, with that id. After a `delete`, the id is forgotten |

- `create` must return a `remote_id`, or the rule fails. A platform that addresses rules by UUID returns `request.rule_id`.
- An `update` that returns another id replaces the stored one.
- A `disable` or `delete` with no stored id is skipped with `external_id_missing`.
- In CI, only the production job can `create` (`deployment_state_unpersisted` otherwise). `--persist-state-externally` lifts this if your pipeline commits the state itself.

### Where plugins do not load

Plugins load only when opentide runs from its Python package. The native `opentide-cli` binary and the npm package cannot import Python.

There, `--platform` takes built-in platforms only, and `validate` warns about each enabled platform that is not built in:

```text
acme is not a built-in platform: if it is a platform plugin (an opentide.platforms entry point), it loads only when opentide runs from its Python package (pip install opentide, then opentide ...); this command line cannot check its configuration or reach its tenants
```

From the Python package, `validate` also warns about an enabled platform no plugin provides, and about a plugin that failed to load.

## Deploy one rule, per platform

`Connection.deploy(rule_id, operation, body)` exists in the [Python](./workspace.md#deploy-one-rule), [Rust](./rust.md#query-check-and-deploy-on-tenants) and [TypeScript](./typescript.md#tenant-operations) SDKs. What you pass is the same in all three.

Take `body` from a [deploy plan](./workspace.md#plan-a-deploy), compiled for the same tenant. `rule_id` is the rule's identifier on the platform, which a deploy keeps in deployment state. To run a whole deploy with plan, state and retirements, run `opentide deploy` instead.

| Platform | What to pass as `body` |
|----------|------------------------|
| Microsoft Defender, SentinelOne, CrowdStrike | The `body` of the plan's first request |
| HarfangLab | `{"kind": ..., "rule": <the first request's body>}` |
| Splunk | The saved search's settings and `search`. `rule_id` is its name |
| Carbon Black Cloud | The report's fields |
| Elastic | `{"payload": <the Kibana rule>, "block": <the rule's elastic block>}` |

For the other platforms, pass the plan's `api_request`. A plan lists each rule under `plan.document["payloads"][platform]`, with its `api_request`.

For Microsoft Defender, SentinelOne, CrowdStrike, HarfangLab, Splunk and Carbon Black Cloud, the plan lists requests as `{"method", "url", "body"}`. Values known only at send time are placeholders.

### Splunk and Carbon Black Cloud

The Carbon Black Cloud report fields are `uuid`, `name`, `description`, `query`, `tags`, `severity`, `watchlist` and `report`. For Splunk and Carbon Black Cloud, the plan shows what the tenant receives, and `deploy` builds that from the body.

### Microsoft Defender

opentide keeps no id. Pass the rule's UUID or `opentide-<uuid>`. Either addresses `opentide-<uuid>`.

### Elastic

The plan compiles the body for its first Elastic tenant, with that tenant's modifiers, `setup`, `tags`, `index` and `suppression`. Another tenant needs its own.

- The rule is checked against Elasticsearch first (the block's sources, else the tenant's `index`).
- `create` and `update` both create, replace or, if the rule type changed, recreate it.
- `disable` writes it disabled.
- The Kibana rule's `rule_id` must match the request's, or nothing is sent.
- A bare Kibana rule (no `block`) skips those checks and warns `elastic_checks_skipped`.

### HarfangLab

The `kind` is `Sigma` or `YARA`, from the block's `sigma` or `yara` key. It picks the endpoint.

A delete passes the kind alone: `{"kind": "YARA"}`. A body with no kind fails with `harfanglab_request_invalid`, and nothing is sent.

### Google SecOps

A plan payload carries the rule's `text`, `run_state`, `run_frequency` and `sections`, and the deploy sends them.

A PREVIEW rule deploys without alerting. A body with the `text` alone gets RELEASE's run state. A `disable` always disables.

### Graylog

Plan bodies are compiled for Graylog 7.2, with `tags`. The tenant's version is read first:

| Tenant version | What `deploy` does |
|----------------|--------------------|
| 7.2 or later | Sends the body |
| 6.3 to 7.1 | Deletes only. Other operations fail with `graylog_field_unsupported_version` |
| Below 6.3 | Refuses |

`opentide deploy` compiles for the tenant's version, so use it there. A version that does not revoke access tokens reliably adds the warning `graylog_version_vulnerable`.

### Sysdig

A rule is added to runtime policies, and a disabled or deleted one is taken out of them.

Pass the plan entry's `policies` (Sysdig policy ids, as integers or decimal text). Without them, the tenant's `[tenants.setup.policies]` for the rule's source are used. A policy name fails with `sysdig_policy_id` before any write.

### Splunk's renamed copies

A description that ends with `opentide rule <uuid>` (the plan's does) triggers a cleanup after the write:

- opentide lists the app's saved searches.
- It deletes others with the same last line, owned by `nobody` or by your token's user.
- Each deletion warns `splunk_renamed_search_deleted`, with the old name.
- A failed listing or delete fails the rule with `splunk_renamed_search_not_deleted`.

These steps are not in the plan, since only the tenant knows its saved searches.

<details>
<summary>Deleting and name clashes on Splunk</summary>

- A delete with the body `{"description": ...}` runs the same cleanup.
- It leaves the named search, with `splunk_saved_search_not_the_rules`, when that search's description names another rule or none.
- A delete without a body deletes the named search alone.
- A write fails with `splunk_saved_search_name_taken` when the named search's description names no rule, since a person made it.

</details>

### Read the outcome

`warnings` lists what went wrong without failing the deploy, such as a rule created again because the tenant lost it. Each has a `code`, `message` and `raised`. `raised` is `false` when it only reports what was done, such as `splunk_alert_deleted`.

`events` lists what was done, each with a `name` and `fields`:

| Platform | Events |
|----------|--------|
| Bitdefender | `bitdefender_rule_created`, `bitdefender_rule_deleted` |
| Sysdig | `sysdig_rule_created` |
| Google SecOps | `google_secops_rule_created` |
| Exabeam | `exabeam_rule_created`, `_updated`, `_disabled`, `_deleted` |
| Graylog | `graylog_definition_created`, `_updated`, `_deleted` |
| Elastic | `elastic_rule_created`, `_updated`, `_recreated`, `_deleted` |

The events carry the new `rule_id` (Graylog: `definition_id`). Other platforms report none yet.

## Capability matrix

See [Platforms](../usage/concepts/platforms.md) for what each platform can do and the fields its block needs. The [platform specs](/docs/specifications/specs/platforms/) are the contract, and [Models](./models.md#platform-configuration-models) lists the Python classes.

## Related

- [Workspace](./workspace.md)
- [Models](./models.md)
- [Platforms](../usage/concepts/platforms.md)
