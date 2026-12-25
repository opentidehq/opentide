---
title: Configuration
description: Set up platforms, tenants, statuses and checks with the TOML files in .opentide/configurations/.
---

# Configuration

opentide ships with defaults. You change them with TOML files in `.opentide/configurations/`, and write only the keys you want to change.

## The files

| File | What it sets | When you need it |
|------|--------------|------------------|
| [`platforms/<platform>.toml`](#platform-files) | Which platforms are on, their tenants and modifiers | Before you deploy or query |
| [`deployment.toml`](#statuses-and-deployment) | Statuses, promotion, bulk limit, responder teams | To change how rules move to production |
| [`visibility.toml`](#log-sources-and-assets) | Your log sources, assets and external detectors | To check queries against your own tables |
| [`lint.toml`](#lint) | Lint checks, required metadata, file names | To match your house style |
| [`backtest.toml`](#backtest-budget) | How many alerts a rule may raise | To gate noisy rules |
| [`exclusions.toml`](#exclusions) | Exclusions shared by many rules | To leave out a scanner or service account everywhere |
| [`drift.toml`](#the-drift-policy) | Whether the repository or the tenant wins | To fix drift automatically |
| [`sharing.toml`](#sharing-destinations) | MISP instances to publish to | To share objects |
| [`documentation.toml`](#documentation-pages) | What `generate docs` writes | To change the generated pages |
| [`organisation.toml`](#organisation) | Your organisation's id and name | Written by `setup --org` |
| [`paths.toml`](#paths) | Where objects and output folders are | If your layout differs |

`opentide setup` creates the platform files. You add the others when you need them. The package also ships a `resources.toml`, which you do not set.

```text
.opentide/configurations/
├── deployment.toml
├── visibility.toml
└── platforms/
    ├── sentinel.toml
    └── splunk.toml
```

## Rules for every file

### Check your files

```bash
opentide validate --check configuration
```

A misspelt key or a wrong value fails every command that reads the file. The message names the file and key, such as `platforms/sentinel.toml: tenants.0.strategis: unknown key`. Values are never printed.

Your editor can complete and check these files with [`opentide lsp`](../cli/lsp.md#configuration-files).

`global.toml`, `schema.toml` and `systems/` are no longer read. They fail with `retired_configuration_file`, which names the replacement.

<Callout type="warn">
Do not add vocabulary files here. [Vocabularies](/docs/specifications/specs/vocabularies/format/) cannot be extended locally: propose a missing value [upstream](https://github.com/opentidehq/specifications). For your own teams and statuses, use `deployment.toml`.
</Callout>

### How configuration is layered

Later layers win:

1. The package defaults.
2. The bundled platform files.
3. Your `.opentide/configurations/`.
4. A parent folder's `.opentide/configurations/`, for a workspace nested inside another.

Tables merge key by key. A single value or a list **replaces** the earlier one, so repeat every entry of a list you change.

<details>
<summary>Exceptions, and the parent folder</summary>

Some lists merge by `name` instead:

| List | An entry with the same name |
|------|-----------------------------|
| `[[misp]]` in `sharing.toml` | Is updated key by key. Lists inside it are replaced |
| `[[overrides]]` and `[[exceptions]]` in `backtest.toml` | Is replaced whole, in place |
| `[[exclusions]]` in `exclusions.toml` | Is replaced whole, in place |

The parent is the `.opentide/configurations/` folder directly above your workspace folder. It wins over yours, also under `--repo`. An invalid file there stops the command and names the parent's path.

A folder listed in `GIT_CEILING_DIRECTORIES` is never read as a parent.

</details>

## Platform files

Each platform has one file, `platforms/<platform>.toml`. `opentide setup platforms` writes it with a commented example that lists the keys the platform takes.

### Enabling a platform

```toml
# .opentide/configurations/platforms/sentinel.toml
[platform]
enabled = true
```

A platform is used only when it is enabled. See what opentide loaded:

```bash
opentide info --platform sentinel
```

The [platforms page](./concepts/platforms.md) lists the identifiers and what each platform supports.

### Credentials

Add a tenant (one instance of a platform) with a `[[tenants]]` entry. Name an environment variable for each secret.

```toml
# .opentide/configurations/platforms/sentinel.toml
[platform]
enabled = true

[[tenants]]
name = "Primary"
description = "Production Sentinel workspace"
strategies = ["RELEASE"]

[tenants.setup]
resource_group = "rg-soc"
workspace_name = "soc-sentinel"
workspace_id = "$AZURE_WORKSPACE_ID"
azure_tenant_id = "$AZURE_TENANT_ID"
azure_subscription_id = "$AZURE_SUBSCRIPTION_ID"
azure_client_id = "$AZURE_CLIENT_ID"
azure_client_secret = "$AZURE_CLIENT_SECRET"
```

Set the variables in your shell, or as [CI secrets](./workflows/ci-cd.md#secrets). Never commit a secret. `opentide doctor` shows which variables are unset, and `opentide doctor --live` signs in to each tenant.

A value is read from the environment only when the whole value is `$NAME` or `${NAME}`. Anything else is used as written, such as the secret `$uP3r-S3cret!`.

<details>
<summary>A variable name with other characters</summary>

A name is letters, digits and underscores. A value such as `$AZ-SECRET` is still read from a variable of exactly that name, with a warning. Rename it: a later release will use the value as written.

</details>

#### A read-only credential for backtests

A `[tenants.backtest]` table holds a second credential, used only by backtests. CI then needs no write access to measure a rule.

```toml
[tenants.backtest]
azure_client_id = "$AZURE_RO_CLIENT_ID"
azure_client_secret = "$AZURE_RO_CLIENT_SECRET"
```

- **Credential keys only.** URLs and workspace ids still come from `[tenants.setup]`.
- **Variables only.** A literal value is refused (`backtest_invalid_value`), and any other key is `backtest_unknown_key`.
- **A whole credential.** It is not merged with the `setup` credential. An incomplete one is an error that names the missing key.
- **Optional.** Without it, or with an empty table, the backtest uses the `setup` credential.

<details>
<summary>Which keys go together, and what a refused credential does</summary>

| Platform | The table holds |
|----------|-----------------|
| Sentinel, Microsoft Defender | A client id and a client secret, or a client id and one OpenID Connect token source |
| CrowdStrike, Exabeam | `client_id` and `client_secret` |
| Datadog | `api_key` and `app_key` |
| Others | The one secret key |

On Sentinel and Defender the table's own `auth` applies, else the one in `setup`.

- Elastic's rule preview runs with this credential. On HTTP 403 the rule is replayed instead, and the result says so.
- Where there is no replay (Kibana KQL, EQL sequences), the result is `unsupported`.
- HTTP 401 gives `unreachable`.
- An unset variable is named, and that tenant is not measured.

`native_jobs = true` (Datadog only, default `false`) lets a backtest run a historical job. That creates an object, so it needs a credential that may write.

</details>

#### Microsoft Entra ID: a client secret or OpenID Connect

A Sentinel or Defender tenant signs in with an app registration. `auth` says how it proves who it is:

| `auth` | What you set |
|--------|--------------|
| `client_secret` (default) | The app's client secret |
| `oidc` | An OpenID Connect token from your CI or cluster, so no secret is stored |

A key that belongs to the other choice is an error. With `oidc`, set exactly one token source:

| Keys | Use it in |
|------|-----------|
| `oidc_request_url` and `oidc_request_token` | GitHub Actions. The job needs `permissions: id-token: write` |
| `federated_token` | GitLab `id_tokens`, or any job that receives a token |
| `federated_token_file` | Kubernetes workload identity (`AZURE_FEDERATED_TOKEN_FILE`) |

`oidc_audience` is optional. It defaults to `api://AzureADTokenExchange` for a requested token.

Sentinel keys start with `azure_` (`azure_oidc_request_url`), except `auth`. Defender keys are written as above.

<Tabs items={['Sentinel', 'Microsoft Defender']} groupId="entra">
<Tab value="Sentinel">

```toml
[tenants.setup]
resource_group = "rg-soc"
workspace_name = "soc-sentinel"
workspace_id = "$AZURE_WORKSPACE_ID"
azure_tenant_id = "$AZURE_TENANT_ID"
azure_subscription_id = "$AZURE_SUBSCRIPTION_ID"
azure_client_id = "$AZURE_CLIENT_ID"
auth = "oidc"
azure_oidc_request_url = "$ACTIONS_ID_TOKEN_REQUEST_URL"
azure_oidc_request_token = "$ACTIONS_ID_TOKEN_REQUEST_TOKEN"
```

</Tab>
<Tab value="Microsoft Defender">

```toml
[tenants.setup]
tenant_id = "$AZURE_TENANT_ID"
client_id = "$AZURE_CLIENT_ID"
auth = "oidc"
oidc_request_url = "$ACTIONS_ID_TOKEN_REQUEST_URL"
oidc_request_token = "$ACTIONS_ID_TOKEN_REQUEST_TOKEN"
```

</Tab>
</Tabs>

Then add a **federated credential** to the app: Entra admin center, your app, *Certificates & secrets*, *Federated credentials*. Its audience is `api://AzureADTokenExchange`, and the app keeps the same roles and API permissions.

For GitHub Actions the issuer is `https://token.actions.githubusercontent.com`. The subject must match the job exactly, so add one per kind of job:

| Job | Subject |
|-----|---------|
| A branch | `repo:<owner>/<repo>:ref:refs/heads/main` |
| A pull request | `repo:<owner>/<repo>:pull_request` |
| A job with `environment:` | `repo:<owner>/<repo>:environment:<name>` |

If Entra refuses the token (for example `AADSTS70025`: no federated credential), check the issuer, subject and audience. An organisation can change the `sub` claim, so check a real token.

<details>
<summary>How the tokens are used</summary>

opentide exchanges the token for an access token over the tenant's own connection (`ssl`, CA bundle, proxy). The GitHub request URL must be `https`. The access token is kept until shortly before it expires, and a renewed token file is picked up then.

</details>

#### TLS verification

opentide verifies each tenant's certificate. For a certificate your machine does not trust, [trust its CA](./workflows/ci-cd-options.md#behind-a-proxy-or-a-private-ca) if you can.

```toml
[tenants.setup]
ssl = false
url = "$SPLUNK_URL"
port = "8089"
app = "search"
token = "$SPLUNK_TOKEN"
```

`ssl = false` applies to that tenant only, sign-in included. It takes `true` or `false`, or a variable holding `true`/`false`, `yes`/`no`, `on`/`off` or `1`/`0`. Another value, or an unset variable, fails and names the tenant.

### Which tenants a rule reaches

A tenant takes the runs named in `strategies`: `PREVIEW` (pull requests), `RELEASE` (your default branch), or both.

```toml
[[tenants]]
name = "Test"
strategies = ["PREVIEW"]

[[tenants]]
name = "Primary"
strategies = ["RELEASE"]
```

- Omit `strategies` to accept both. A single string such as `"PREVIEW"` also works.
- `manual = true` keeps a tenant to the rules that list it under `tenants`.
- Names are unique in the file and have no leading or trailing space ([`tenant_duplicate_name`](../cli/diagnostics.md#tenant_duplicate_name), [`tenant_name_padded`](../cli/diagnostics.md#tenant_name_padded)). Names that differ by case are different tenants.

### Modifiers

A modifier changes a rule's block for some rules or tenants at deploy time, without editing the rule.

```toml
# .opentide/configurations/platforms/sentinel.toml
[[modifiers]]
name = "Staging"
description = "Staging rules raise informational alerts, marked in their title"
[modifiers.conditions]
status = ["STAGING"]
[modifiers.set]
alert.severity = "Informational"
[modifiers.prefix]
alert.title = "[Staging] "
```

`[modifiers.conditions]` picks the rules. Every condition you give must hold:

| Condition | Holds when |
|-----------|------------|
| `status` | The block's status is listed |
| `tenants` | The tenant's name is listed |
| `flags` | One of the block's `flags` is listed |
| `default = true` | Always. Use it alone |

The other tables make the edits. Keys follow the block: `alert.title` is the `title` under `alert`.

| Table | What it does |
|-------|--------------|
| `set` | Writes the value |
| `fill` | Writes it only where the field is absent or `null`. An empty string counts as a value |
| `prefix`, `suffix` | Adds text before or after a free-text field |
| `unset` | Removes a field: `<field> = true`. A required field cannot be removed |

Modifiers apply in file order. Run `opentide validate` before you deploy: it checks every rule as each tenant receives it.

<details>
<summary>What is checked, and the errors you can get</summary>

`validate`, your editor and `deploy` check every path and value. `deploy` sends nothing while a modifier is wrong. These are errors ([`modifier_invalid`](../cli/diagnostics.md#modifier_invalid)):

- An unknown status, tenant or field, or a value of the wrong type
- An empty list or table, or a modifier with no `conditions` or no edit
- `default` beside another condition
- A `prefix` on a field that is not free text
- Two edits of one field in one modifier
- An edit of `status`, `enabled`, `flags`, `tenants` or `schema`

A value is written as given, so `NONE` is the word NONE.

`validate` also fails with [`modifier_invalid_block`](../cli/diagnostics.md#modifier_invalid_block) when a modifier leaves a rule invalid on one tenant. `deploy` does not repeat that check.

Field paths of a plugin platform are not checked.

</details>

#### Splunk's modifiers

A `savedsearches.conf` key that no block field sets goes under [`advanced`](./platforms/splunk.md#splunks-advanced-table), quoted. `actions.allowed` narrows the tenant's `actions_enabled`, and `[]` means none.

```toml
# .opentide/configurations/platforms/splunk.toml
[[modifiers]]
name = "Defaults"
[modifiers.conditions]
default = true
[modifiers.fill]
scheduling.expires = "2h"
advanced."request.ui_dispatch_app" = "SplunkEnterpriseSecuritySuite"

[[modifiers]]
name = "Development"
[modifiers.conditions]
status = ["DEVELOPMENT"]
[modifiers.set]
actions.allowed = []
trigger.severity = 1
```

<details>
<summary>Rewrite a `modifications` table (opentide 1.2.0 and earlier)</summary>

The old table is refused with [`modifier_legacy_syntax`](../cli/diagnostics.md#modifier_legacy_syntax), and nothing deploys until you rewrite it.

| Before | Now |
|--------|-----|
| `[modifiers.modifications]` `alert.severity = "Low"` | `[modifiers.set]` `alert.severity = "Low"` |
| `alert.title = "prefix::[Staging] "` | `[modifiers.prefix]` `alert.title = "[Staging] "` |
| `name = "suffix:: (test)"` | `[modifiers.suffix]` `name = " (test)"` |
| `field = "NONE"`, or a `null` | `[modifiers.unset]` `field = true` |
| Splunk `"alert.expires" = "7d"` | `[modifiers.set]` `advanced."alert.expires"`, or `scheduling.expires` |
| Splunk `default = true` modifier | `[modifiers.fill]` on the same paths |
| Splunk `allowed_actions = ["notable"]` or `false` | `[modifiers.set]` `actions.allowed = ["notable"]` or `[]` |

</details>

## Statuses and deployment

`deployment.toml` sets your rule statuses and what a deploy may do.

### Deployment statuses and strategies

Each platform block in a rule has a `status`. The status maps to a **strategy**, which decides what deploy does. The defaults:

| Status | Strategy | What deploy does |
|--------|----------|------------------|
| `DESIGN` | `INERT` | Nothing |
| `DEVELOPMENT`, `IMPROVING`, `STAGING`, `ACCEPTANCE` | `PREVIEW` | Deploys on a `--strategy PREVIEW` run |
| `PRODUCTION` | `RELEASE` | Deploys on a `--strategy RELEASE` run |
| `DISABLED` | `DISABLEMENT` | Disables the rule on a `RELEASE` run |
| `REMOVED` | `DELETION` | Deletes the rule on a `RELEASE` run |

A fifth strategy, `UNIVERSAL`, deploys on both runs. The names are yours to change, and no order between statuses is enforced. See [Statuses, strategies and tenants](./concepts/statuses-and-strategies.md).

To add a status, list **all** of them: your `[[statuses]]` replace the default list.

```toml
# .opentide/configurations/deployment.toml
[[statuses]]
name = "DEVELOPMENT"
description = "Being built"
strategy = "PREVIEW"

[[statuses]]
name = "PILOT"
description = "Limited rollout to a pilot workspace"
strategy = "PREVIEW"

[[statuses]]
name = "PRODUCTION"
description = "Live"
strategy = "RELEASE"
```

`promotion_target` and every modifier condition must name a status in your list.

### Promotion

Promotion moves merged rules to production for you.

```toml
[promotion]
enabled = true
promotion_target = "PRODUCTION"
```

This is the default. A `RELEASE` run on your default branch rewrites each changed rule's status straight to `promotion_target`, then deploys it. Rules already in a `RELEASE`, `DISABLEMENT` or `DELETION` status are left alone.

`opentide setup --no-promotion` or `--promotion-target <STATUS>` writes this table. [When a run promotes](./concepts/statuses-and-strategies.md) has the details.

### Bulk changes

A deploy that would create, update, disable or delete more rules than this on one tenant stops before it sends anything.

```toml
[deployment]
max_changed_rules = 50
```

The default is `50`, and `0` turns the limit off. To go ahead once, use `--allow-bulk` or `OPENTIDE_ALLOW_BULK=1` ([Bulk changes](../cli/deploy.md#bulk-changes)).

### Responder teams

Declare your alert handling teams to limit what `response.responders` accepts. With none declared, any value is allowed.

```toml
default_responders = "soc-tier2"

[[responders]]
name = "soc-tier2"
description = "Tier 2 analysts"
```

Keep `default_responders` above every `[[...]]` table, or TOML reads it as part of that table.

## Log sources and assets

`visibility.toml` declares what your environment collects: assets, log sources and external detectors. A rule's signals name its log sources.

### The datasets a log source fills

A log source is **one dataset**, and its `name` is that dataset. Query checks then know your own tables.

```toml
# .opentide/configurations/visibility.toml
[[logsources]]
name = "Contoso_Audit_CL"
description = "Administrative audit events from the Contoso connector."
system = "sentinel"

[logsources.columns]
TimeGenerated = { type = "datetime" }
Actor_s = { type = "string", description = "UPN of the account that made the change" }
```

| `system` | `name` is | Matched in a query against |
|----------|-----------|----------------------------|
| `sentinel`, `microsoft_defender` | A KQL table or workspace function | Tables a query reads, including `union` and `join` |
| `splunk` | A sourcetype | `sourcetype=` |
| `elastic` | An index pattern or data stream | `index` and ES\|QL `FROM` |
| `graylog` | Any label | Nothing. Only its `columns` are used |

- `name`, `description` and `system` are required. `tenants`, `assets`, `references` and `columns` are optional.
- A name is unique per `system`.
- `*` matches any run of characters, as in `*_CL` or `logs-azure.*`. Splunk names ignore case.
- A signal names a log source as `<name>`, `<system>::<name>` or `<system>::<tenant>::<name>`.
- Splunk indexes and macros and Elastic data views cannot be declared.

**Declaring is opt-in per system.** Once a system has one log source, names you did not declare are reported. A system with none is not checked.

The CLI reads the file on each run. The editor reads it as you type, and offers a quick fix that declares a missing dataset.

<details>
<summary>How an unknown or undeclared name is reported</summary>

| A KQL name that is | Reported as |
|--------------------|-------------|
| Declared | Nothing |
| A documented table you did not declare | [`kql_table_not_declared`](../cli/lint-rules.md#kql_table_not_declared) warning, once `sentinel` or Defender has a log source |
| A near miss of a known or declared table | [`kql_table_misspelt`](../cli/diagnostics.md#kql_table_misspelt) under `sentinel`: error once it has a log source or if only the case differs, warning otherwise; [`kql_unknown_table`](../cli/lint-rules.md#kql_unknown_table) error under `microsoft_defender` |
| Any other unknown name | [`kql_unknown_table`](../cli/lint-rules.md#kql_unknown_table): warning under `sentinel` (a note while there is no `visibility.toml`), error under `microsoft_defender` |

A near miss differs by one or two characters, or only in case, `_`, `-` or spaces. `_CL` tables are never treated as near misses. With nothing declared, a name that starts in lowercase is checked only if it ends in `_CL`.

In Splunk and Elastic, an undeclared name is a warning: [`spl_dataset_not_declared`](../cli/lint-rules.md#spl_dataset_not_declared) or [`elastic_dataset_not_declared`](../cli/lint-rules.md#elastic_dataset_not_declared).

`opentide validate --queries warn` reports query errors as warnings while you fix them.

</details>

#### Columns

`columns` tells the checks a dataset's fields. Each entry has a `type` and an optional `description`. Quote a name with a dot, such as `"process.name"`.

| `system` | Types |
|----------|-------|
| `sentinel`, `microsoft_defender` | `bool`, `datetime`, `decimal`, `dynamic`, `guid`, `int`, `long`, `real`, `string`, `timespan` |
| `splunk` | `string`, `number`, `boolean` |
| `graylog` | `boolean`, `byte`, `date`, `double`, `float`, `geo_point`, `integer`, `ip`, `keyword`, `long`, `short`, `text` |
| `elastic` | `binary`, `boolean`, `byte`, `constant_keyword`, `date`, `date_nanos`, `double`, `flattened`, `float`, `geo_point`, `half_float`, `integer`, `ip`, `keyword`, `long`, `match_only_text`, `nested`, `object`, `scaled_float`, `short`, `text`, `unsigned_long`, `version`, `wildcard` |

Columns on a name with `*` apply to every dataset it matches.

<details>
<summary>What declared columns change on each platform</summary>

- **KQL:** a near miss of a column is `kql_unknown_column`, and a wrong operator for its type is `kql_type_mismatch`. On a documented table, your columns add to or replace the known ones.
- **Elastic:** `ecs_unknown_field` is not reported for them, and `ecs_type_mismatch` uses your type. A declared `event.category` or `event.type` gets no value check.
- **Splunk:** columns appear in hover and completion but are not checked.
- **Graylog:** columns of every `graylog` log source count, and [`graylog_schema_field`](../cli/lint-rules.md#graylog_schema_field) is not reported for them. Names match exactly. `text` fields are [analysed](../cli/lint-rules.md#graylog_analyzed_field), others are not, but `message` and `full_message` always are. The first declaration of a name wins.

A table declared without `columns` is known by name only.

</details>

#### One source, several tables

A source such as Windows Security that fills two tables needs two `[[logsources]]` entries. The signal names both:

```yaml
data:
  logsources:
    - SecurityEvent
    - WindowsEvent
```

#### Upgrading from 0.20.0

The dataset lists `tables`, `indexes`, `sourcetypes`, `macros`, `indices`, `data_views` and `ecs` now fail validation.

<Steps>
<Step>

### Split each entry

Write one `[[logsources]]` per table, sourcetype or index pattern, and name it after that dataset. Copy the other keys.

```toml
# before
[[logsources]]
name = "Custom tables"
description = "Custom connector tables"
system = "sentinel"
tables = ["Contoso_Audit_CL", "Fabrikam_Proxy_CL"]

# after
[[logsources]]
name = "Contoso_Audit_CL"
description = "Custom connector tables"
system = "sentinel"

[[logsources]]
name = "Fabrikam_Proxy_CL"
description = "Custom connector tables"
system = "sentinel"
```

</Step>
<Step>

### Remove and rename

Delete `indexes`, `macros`, `data_views` and `ecs`. In each signal's `data.logsources`, replace the old names with the new ones.

</Step>
</Steps>

## Lint

`lint.toml` tunes [`opentide lint`](../cli/lint.md). [Configure lints](../cli/lint-toml.md) describes every key.

```toml
# .opentide/configurations/lint.toml
[metadata]
# replaces the default ["author", "organisation"]
required = ["author"]
severity = "warning"

[filenames]
# `opentide lint --check filenames` still runs it
enabled = false

[filenames.rules]
# the file name must be the rule's name, and match the pattern
style = "name"
pattern = '^\[(SEN|XDR)\]\[.+'

[queries.codes]
# error, warning, info or off
kql_join_summarize_before_project = "info"
kql_unknown_table = "error"
```

- Each check table takes `enabled`, `severity` and a `codes` table ([level per code](../cli/lint-toml.md#level-per-code)), and `[[overrides]]` set levels for some objects only.
- `style` is `slug` (default), `name` or `none`. Set it per object kind too ([file names](../cli/lint-toml.md#filename-convention)).
- Generated templates leave required metadata keys uncommented.

The editor reports what `validate` reports. File name and metadata advice come from `lint` only.

## Backtest budget

`backtest.toml` says how many alerts a day a rule may raise. [`opentide backtest`](../cli/backtest.md) measures changed rules against it. [Alert budgets](./concepts/alert-budgets.md) explains how to adopt it.

By default it only measures and reports. One key makes a breach fail the run:

```toml
# .opentide/configurations/backtest.toml
[budget]
breach = "error"
```

`opentide deploy` never reads this file.

A fuller file, with a stricter limit for severe rules and a time-limited exception:

```toml
[backtest]
window = "14d"
max_queries_per_rule = 200
timeout = "30m"
max_exception_days = 90

[budget]
daily_mean = 5
daily_peak = 25
breach = "error"

[[overrides]]
name = "precise-high"
conditions = { severity = ["High", "Critical"] }
daily_mean = 2
daily_peak = 10

[[exceptions]]
name = "DET-1432"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 60
daily_peak = 150
reason = "Noisy by design during the Entra ID migration."
owner = "soc-detection"
expires = 2027-01-15
```

| `[backtest]` key | Default | Limits |
|------------------|---------|--------|
| `window` | `14d` | Whole UTC days, `1d` to `90d` |
| `max_queries_per_rule` | `200` | At least 1 |
| `timeout` | `30m` | A whole number with `m`, `h` or `d` |
| `max_exception_days` | `90` | 1 to 365 |

| `[budget]` key | Default | Meaning |
|----------------|---------|---------|
| `daily_mean` | `5` | Mean alerts a day |
| `daily_peak` | `25` | Alerts on the busiest UTC day, a whole number |
| `max_increase` | not set | Alerts a day a change may add |
| `breach` | `warning` | What a breach does |
| `unmeasured` | as `breach` | What an incomplete or unreachable result does |
| `estimated_breach` | as `breach` | What an over-budget estimate does, never above `breach` |
| `grandfather` | `true` | A rule already over budget may change if it gets no worse |

A level is `"error"`, `"warning"`, `"info"` or `"off"`.

- **`[[overrides]]`** takes a `name`, `conditions` and at least one budget key. Conditions are `platforms`, `tenants`, `severity`, `status` and `flags`.
- **`[[exceptions]]`** takes `name`, `rule`, `reason`, `owner`, `expires` and at least one budget key. `tenants` is optional. It applies through its `expires` day.

`severity` is `Informational`, `Low`, `Medium`, `High` or `Critical`.

<details>
<summary>Which budget a rule gets</summary>

1. It starts from `[budget]`.
2. Each matching `[[overrides]]` applies in file order, so a later one wins. Put broad ones first.
3. The rule's exception then applies, if not expired. One that lists the tenant beats one for every tenant.
4. `unmeasured` and `estimated_breach` that nothing set follow the final `breach`.

A condition matches when every key matches, and a key matches on any of its values. Empty `conditions` is an error.

The report names the source of each key in `budget.from`. An expired exception adds the note `exception_expired`.

A later layer replaces an override or exception with the same `name` whole. An inherited one cannot be removed.

</details>

<details>
<summary>What `validate` checks in this file</summary>

| Code | When |
|------|------|
| `backtest_unknown_key` | A table or key the file does not have |
| `backtest_invalid_value` | Invalid TOML, a wrong type or a value out of range |
| `backtest_missing_key` | An override without `name` or `conditions`, or an exception without `name` or `rule` |
| `backtest_empty_conditions` | An override with empty conditions or no budget key |
| `backtest_duplicate_name` | Two overrides or two exceptions share a name |
| `backtest_exception_incomplete` | An exception without `reason`, `owner`, `expires` or a budget key |
| `backtest_exception_too_long` | `expires` is more than `max_exception_days` away |
| `backtest_exception_expired` | Warning: the exception has expired |
| `backtest_unknown_selector` | A condition names something that does not exist |
| `backtest_peak_below_mean` | A resolved `daily_peak` is below `daily_mean` |
| `backtest_exception_overlap` | Two exceptions for one rule cover the same tenants |
| `backtest_exception_stale` | Warning: the rule or tenant an exception names is not there |

The last four also need your rules and tenants, so only `opentide validate` reports them, not the editor. Dates are compared with today in UTC.

</details>

## Exclusions

`exclusions.toml` holds [exclusions](./concepts/exclusions.md) shared by many rules. One rule's own exclusions stay in the rule.

```toml
# .opentide/configurations/exclusions.toml
[settings]
# the furthest an `expires` may be
max_lifetime = "365d"
# when `validate` starts warning that an entry expires
warn_before = "14d"

[[exclusions]]
name = "fabrikam-scanner"
reason = "The vulnerability scanner probes every host weekly."
owner = "fabrikam-soc"
ticket = "FAB-3121"
expires = 2027-03-31

[exclusions.conditions]
flags = ["network-scan"]

[[exclusions.match.sentinel]]
field = "SourceIP"
cidr = "10.20.0.0/24"
```

`name`, `reason`, `owner` and `expires` are required. `ticket` and `enabled` are optional.

`match` is written per platform, because field names differ. The entry applies only to the platforms it names, and takes the same keys as a rule exclusion's `match`.

`conditions` picks the rules. All that you give must hold, and you need `rules` or `flags`:

| Condition | Holds when |
|-----------|------------|
| `rules` | The rule's `metadata.uuid` is listed |
| `flags` | The block has one of these `flags` |
| `tenants` | The tenant is listed |
| `status` | The block's `status` is listed |

<details>
<summary>Errors and layering</summary>

- A rule that could alert **more** with the entry fails as `exclusion_adds_alerts`. Narrow `rules` or `flags` ([which rules take one](./concepts/exclusions.md#which-rules-take-an-exclusion)).
- A name used by both the rule and this file is `exclusion_duplicate`.
- Bitdefender, HarfangLab YARA and Elastic `machine_learning` rules take no exclusions. They fail as `exclusion_unsupported` before anything is sent.
- `[settings]` merge key by key across layers. Entries merge by `name`, whole.
- While the file has an error, no query that takes exclusions is compiled.

A change here changes no rule file. A deploy of changes still includes the rules whose [exclusions differ](../cli/deploy-results.md#exclusions).

</details>

## The drift policy

`drift.toml` decides who wins when a tenant differs from your repository. [`opentide drift`](../cli/drift.md) reports the direction, and `drift fix` applies it.

```toml
# .opentide/configurations/drift.toml
default = "report"
inflight_max_age = 14

# the repository wins for every rule
[[policy]]
kind = "rule"
direction = "tenant"

# except a Splunk search tuned by hand in production
[[policy]]
kind = "rule"
platform = "splunk"
tenant = "splunk-prod"
fields = ["search"]
direction = "repository"
```

| `direction` | Meaning |
|-------------|---------|
| `report` | Only report the difference. The default |
| `tenant` | The repository is right: update the tenant |
| `repository` | The tenant is right: update the repository |

| Key | Meaning |
|-----|---------|
| `default` | Direction when no policy matches |
| `inflight_max_age` | Days before an inflight record is stale, at least 1. Default `14` |
| `policy.kind` | Required: `rule`, `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name` or `splunk_search_macro` |
| `policy.direction` | Required |
| `policy.platform` | Narrow to a platform identifier, in lower case |
| `policy.tenant` | Narrow to a tenant name |
| `policy.fields` | Narrow to fields, such as `queries[0].query` |

The most specific policy wins: `fields`, then `tenant`, then `platform`, then `kind`. The file is optional, and `drift fix --to tenant|repository` overrides it for one run.

Any fault is `drift_policy_invalid`, with line and column. `drift` then stops with exit `2` before it reads a tenant.

<details>
<summary>Field patterns, overlaps and other limits</summary>

- In `fields`, `[]` matches any list index and `*` any key (`action.*`). A pattern also covers everything below it. `fields = []` and empty patterns are refused.
- A missing or extra object has no field, so `fields` policies never match it.
- Two policies of the same specificity that could match one difference are an error.
- `sysdig_policy_name` takes `repository` only. The `sysdig_` kinds belong to `sysdig`.
- Tenant names are not checked against platform files.
- A later layer's `[[policy]]` list replaces the earlier one whole. Each layer is checked on its own.

</details>

## Sharing destinations

`sharing.toml` lists the MISP instances [`opentide share`](../cli/share.md) publishes to. Each instance is one `[[misp]]` block.

```toml
# .opentide/configurations/sharing.toml
[[misp]]
name = "misp-internal"
enabled = true
url = "https://misp.example.org"
api_key = "${MISP_API_KEY}"
max_tlp = "amber"
```

| Key | Meaning |
|-----|---------|
| `name`, `url`, `api_key` | Required. Name the key as a variable |
| `max_tlp` | Required: the highest TLP shared (`clear`, `green`, `amber`, `amber+strict`, `red`) |
| `enabled` | Default `false` |
| `object_types` | Default: threats, objectives and rules |
| `rule_statuses` | Default `["PRODUCTION"]` |
| `organisation_uuid` | The MISP organisation of the events |
| `publish` | Publish events after writing them. Default `false` |
| `verify_ssl` | Default `true` |

A `sharing/` folder is not read (`sharing_directory`).

## Documentation pages

`documentation.toml` tunes [`opentide generate docs`](../cli/generate.md).

```toml
# .opentide/configurations/documentation.toml
folder_index_pages = true

[flavor]
default = "github"

[cve]
retrieve_details = false
```

`[flavor] default` applies only when opentide cannot tell the flavor from CI or your git remote. `retrieve_details = false` writes CVE links without calling [Vulnerability-Lookup](https://vulnerability.circl.lu).

## Organisation

`organisation.toml` is the organisation `opentide new` writes into new objects. `opentide setup --org "Example Corp"` creates it.

```toml
# .opentide/configurations/organisation.toml
uuid = "6f0a3d6e-52a1-4c43-9a3e-0d8f1c2b7e11"
name = "Example Corp"
```

`setup` generates a random `uuid`: replace it with your organisation's own. `share push` uses it as the MISP organisation when a target sets no `organisation_uuid`.

Existing objects keep what they were written with. Without a valid file, `new` leaves the organisation out and warns.

## Paths

`paths.toml` moves the folders opentide reads and writes. Most repositories never need it.

```toml
# .opentide/configurations/paths.toml
[paths.objects]
rule = "detections/rules/"
```

The defaults are `objects/threats/`, `objects/objectives/`, `objects/rules/`, `docs/` and `.opentide/` ([workspace spec](/docs/specifications/specs/workspace/)).

## Timeouts and retries

These are fixed behaviour, listed so you can explain a slow or failed run.

### Timeouts and answer limits

A request to a tenant times out after 120 seconds. `--timeout` changes it for `opentide query`, and `--check-timeout` for `validate --live`.

Proxies are set on the command line or in the environment: see [Proxy](../cli/global-options.md#proxy).

<details>
<summary>Exact limits</summary>

- The timeout applies to connecting, to waiting for the answer, and to each read.
- A whole request may take the connect timeout plus four timeouts: 10 minutes by default. Past that it fails as `tenant_timeout`.
- HarfangLab, Graylog and Exabeam calls with longer timeouts keep theirs.
- An answer over 64 MiB fails as `tenant_answer_invalid`.
- Under `opentide serve` in the editor's WASI build, a request ends after twice its timeout and 5 seconds.

</details>

### Retries

opentide retries only what is safe to send twice, up to three times. None of this has a setting.

- A connection that could not be made is retried for any request. A refused certificate is not.
- Reads, `PUT` and `DELETE` are retried after HTTP 408, 429, 502, 503 or 504.
- `POST` and `PATCH` are sent once, so a rule is never created twice.
- A request that timed out is not sent again.

<details>
<summary>Waits and platform differences</summary>

Waits are 0.5, 1 and 2 seconds, or what `Retry-After` asks, at most 120 seconds. The last answer is reported.

Sysdig's rule update (`PUT`) is sent once. Bitdefender, Exabeam, Google SecOps and Datadog follow their own [rate limits](./concepts/platforms.md). Datadog waits as `X-RateLimit-Reset` says, resends at most three times, and sends `PUT` once.

</details>

## Related

- [Statuses, strategies and tenants](./concepts/statuses-and-strategies.md)
- [Platforms](./concepts/platforms.md)
- [Repository setup](./repository-setup.md)
- [Configuration spec](/docs/specifications/specs/configuration/)
