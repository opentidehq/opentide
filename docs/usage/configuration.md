---
title: Configuration
description: What lives in .opentide/configurations/ — enabling platforms, credentials, deployment statuses, promotion, and visibility.
---

# Configuration

opentide ships sensible defaults inside the package. Your repository customises them under `.opentide/configurations/`. This guide is the practical tour of that directory; the normative merge rules live in the [Configuration spec](/docs/specifications/specs/configuration/).

## How configuration is layered

opentide deep-merges configuration from several sources. Later layers win; nested tables merge, scalars replace.

```mermaid
flowchart LR
  bundled["1 · Package defaults<br/>(bundled in the wheel)"] --> platforms["2 · Bundled platform configs"]
  platforms --> client["3 · Your workspace<br/>.opentide/configurations/"]
  client --> parent["4 · Parent instance<br/>(nested workspaces)"]
```

The parent instance is the `.opentide/configurations/` folder directly above your workspace's folder (`../.opentide/configurations/`). When there is one, its files are layered last, so on a key both set, the parent wins; a workspace whose parent folder has no `.opentide/configurations/` reads layers 1 to 3 alone. An invalid file in the parent stops a command as one of your own does, and names the parent's path. Every command reads it, `--repo` included. A folder `GIT_CEILING_DIRECTORIES` lists is never read as a parent.

You only ever edit **layer 3** — your workspace. You override just the keys you care about; everything else falls through to the package defaults.

```
.opentide/configurations/
├── paths.toml              # workspace directory layout
├── deployment.toml         # statuses, promotion + the bulk-change guard
├── visibility.toml         # what is exposed/deployed
├── documentation.toml      # `opentide generate docs` settings
├── drift.toml              # the direction in which `opentide drift` findings are resolved
├── lint.toml               # `opentide lint` checks and required metadata
├── backtest.toml           # the alert budget: limits, overrides, exceptions
├── exclusions.toml         # exclusions shared by the rules they target
├── organisation.toml       # the organisation `opentide new` writes (from `setup --org`)
└── platforms/
    ├── sentinel.toml
    └── splunk.toml
```

<Callout type="warn">
Do not put vocabulary files here, and do not try to extend a vocabulary locally. Vocabularies are canonical in the [specifications](/docs/specifications/specs/vocabularies/format/) and are **not** locally extensible: a missing entry is added upstream, never injected from your repository.

`threat.surface` is covered by that rule like every other vocabulary. Earlier releases harvested an extra surface value from a `visibility.toml` asset that named a technology, so an instance could effectively invent one; that no longer happens, and it was never a supported mechanism. A technology the catalogue does not yet name is [proposed upstream](https://github.com/opentidehq/specifications) — which is what makes a surface value mean the same thing in every opentide instance. Where a local system needs naming, the asset itself is the place for it.

Two fields are deliberately **not** vocabularies, because their values are per-organisation rather than shared: `response.responders` (your alert handling teams) and `configurations.<platform>.status` (your deployment statuses). Both are *configuration enums* — you declare the allowed values in `deployment.toml`, the generated schema offers them in your editor, and `validate` holds authored objects to them. Declaring none leaves the field unconstrained.
</Callout>

## Enabling a platform

A platform is loaded only when it is enabled in your workspace config. Create one file per platform under `platforms/`:

```toml
# .opentide/configurations/platforms/sentinel.toml
[platform]
enabled = true
```

Confirm what the engine actually loaded:

```bash
opentide info
opentide --json info --platform sentinel
```

See [Platforms](./concepts/platforms.md) for the capability matrix and the exact `--platform` identifiers.

## Credentials

Deploying rules or running live query checks needs platform credentials. Keep secrets out of the repo — reference environment variables from the platform TOML and inject them at runtime (locally via a `.env` you never commit, in CI via secrets).

```toml
# .opentide/configurations/platforms/sentinel.toml
[platform]
enabled = true

[[tenants]]
name = "Primary"
description = "Production Sentinel workspace"
strategies = ["RELEASE"]   # omit to accept PREVIEW and RELEASE

[tenants.setup]
resource_group = "rg-soc"
workspace_name = "soc-sentinel"
workspace_id = "$AZURE_WORKSPACE_ID"
azure_tenant_id = "$AZURE_TENANT_ID"
azure_subscription_id = "$AZURE_SUBSCRIPTION_ID"
azure_client_id = "$AZURE_CLIENT_ID"
azure_client_secret = "$AZURE_CLIENT_SECRET"
```

A `setup` value that is `$NAME` or `${NAME}` as a whole, `NAME` being letters, digits and underscores, is read from that environment variable. Any other value is used as written, one that starts with `$` (a secret such as `$uP3r-S3cret!`) included. Releases through 0.21.0 read any value that starts with `$` from the variable named by the rest; when a variable of exactly that name is set (`$AZ-SECRET` and a variable `AZ-SECRET`), it is still read, with a warning to rename it: a later release will use the value as written.

### A read-only credential for backtests

A backtest should not need a deploy credential in CI. A tenant may carry a `[tenants.backtest]` table holding a separate credential that replaces the tenant's `setup` credentials for backtests, and for backtests alone. A deploy, a query and a drift run never read it.

```toml
[[tenants]]
name = "Primary"

[tenants.setup]
resource_group = "rg-soc"
workspace_name = "soc-sentinel"
workspace_id = "$AZURE_WORKSPACE_ID"
azure_tenant_id = "$AZURE_TENANT_ID"
azure_subscription_id = "$AZURE_SUBSCRIPTION_ID"
azure_client_id = "$AZURE_CLIENT_ID"
azure_client_secret = "$AZURE_CLIENT_SECRET"

[tenants.backtest]
azure_client_id = "$AZURE_RO_CLIENT_ID"
azure_client_secret = "$AZURE_RO_CLIENT_SECRET"
```

- **The keys are the platform's own credential keys**, such as `api_token`, `api_key`, `client_secret` or `azure_client_secret`, each a `$NAME` or `${NAME}` placeholder. A literal value is refused (`backtest_invalid_value`), and the message names the key, never the value. A key that is not a credential (`url`, `workspace_id`) is `backtest_unknown_key`: those stay the `setup`'s.
- **The table supplies the credential; it is not merged with the `setup`'s.** On Sentinel and Microsoft Defender it holds the whole credential for its `auth` mode (the table's own `auth`, else the `setup`'s): a client id and a client secret, or a client id and one OpenID Connect token source. The `setup`'s secret, token and audience are never used for a backtest, so a deploy token cannot sign in a read-only run. An incomplete credential is an error naming the missing key, and so is a table that sets only a client or tenant id. CrowdStrike and Exabeam take `client_id` and `client_secret` together, and Datadog `api_key` and `app_key` together; elsewhere the one secret key is replaced. The settings (URLs, workspace ids, region) stay the `setup`'s. A tenant with no table, or an empty one, uses its `setup` credentials.
- **A read-only credential is recommended, not required, and is never assumed.** With one, CI holds no write scope. Elastic's rule preview is tried with whichever credential the backtest has: a tenant that refuses it for privilege (HTTP 403) is replayed instead, and the result's fidelity says so; a rule with no replay (on Elastic, Kibana KQL and EQL sequences) is `unsupported`, with the reason; a credential the tenant does not accept (HTTP 401) is `unreachable`. Datadog's historical job creates an object, so it runs only with `native_jobs`.
- **`native_jobs`** (Datadog only, default `false`) lets a backtest run a Datadog historical job, the one write a backtest may make. It needs a credential that may write, so it has no effect beside a read-only one. On any other platform it is `backtest_unknown_key`, naming the platform; a value that is not a boolean is `backtest_invalid_value`.
- **An unset variable** is reported by name: a backtest of that tenant does not run and lists the variables to set.

<Callout type="info">
Exact connection keys differ per platform. The commented `[[tenants]]` template that `opentide setup platforms` writes into `.opentide/configurations/platforms/<name>.toml` lists the keys a platform expects; `opentide info --platform <name>` shows the tenants it configures. Never commit real secrets — see [CI/CD](./workflows/ci-cd.md#secrets) for injecting them in pipelines.
</Callout>

If you sit behind an outbound proxy, pass it on the command, or set `OPENTIDE_PROXY`. Either wins over `HTTP_PROXY` and `HTTPS_PROXY`; omitting both leaves those variables as they are. Hosts listed in `NO_PROXY` are still reached directly, so an internal tenant can bypass the proxy that a cloud tenant needs ([global options](../cli/global-options.md#proxy)).

The proxy of a request is, in this order: `--proxy`, `OPENTIDE_PROXY`, the variable of the request's scheme (`https_proxy` for an `https://` tenant, `http_proxy` for an `http://` one), then `all_proxy`. Of each variable the lower-case spelling is read first, then the upper-case one (`https_proxy`, then `HTTPS_PROXY`), as curl reads them. `no_proxy`, else `NO_PROXY`, is a comma-separated list of hosts reached directly: `*` for every host, a host name or an IP address, an address range in CIDR notation (`10.0.0.0/8` covers `10.1.2.3`), or a domain (`example.com` and `.example.com` both cover `api.example.com`). An entry with a port (`splunk.internal:8089`, `[fd00::7]:8089`) covers that host on that port only, as curl and Go read it; a URL without a port has its scheme's (443 for `https://`, 80 for `http://`). A proxy written without a scheme (`proxy.internal:8080`) is an HTTP proxy. Requests use HTTP/2 when the tenant or its gateway offers it during the TLS handshake, else HTTP/1.1. The same retirement covers platform tenant config, not only `[cve].proxy`: a `proxy` key under `[tenants.setup]` or in `deployment.toml` `[proxy]` fails the command and names `opentide --proxy`.

```bash
opentide --proxy http://user:pass@proxy.internal:8080 validate --strict
```

### Microsoft Entra ID: a client secret or OpenID Connect

A Sentinel or Microsoft Defender tenant signs in to Entra ID with its app registration, and `auth` chooses how it proves who it is. Both are supported equally; pick the one your pipeline can offer.

| `auth` | The tenant proves itself with | Keys (Sentinel, with `azure_` before each; Defender as written) |
|--------|-------------------------------|------|
| `client_secret` (the default) | The app registration's client secret | `client_secret` |
| `oidc` | An OpenID Connect token an identity provider issues, so no secret is stored (workload identity federation) | exactly one of `federated_token`, `federated_token_file`, or `oidc_request_url` with `oidc_request_token`; `oidc_audience` is optional |

Leave `auth` out and a tenant signs in with its secret, as before. A key of the other choice is an error (`opentide validate` names it), so a tenant never has two credentials in play.

For `auth = "oidc"`, the token comes from where your CI system or platform puts it:

| Key | Where the token is | Typical use |
|-----|--------------------|-------------|
| `oidc_request_url` and `oidc_request_token` | GitHub Actions' OIDC endpoint. opentide requests a token from it at every sign-in, for the audience `api://AzureADTokenExchange` unless `oidc_audience` says another | GitHub Actions, set from the job's `ACTIONS_ID_TOKEN_REQUEST_URL` and `ACTIONS_ID_TOKEN_REQUEST_TOKEN`; the job needs `permissions: id-token: write` |
| `federated_token` | The token itself, in a variable | GitLab CI's `id_tokens`, or any identity provider that hands your job a token |
| `federated_token_file` | A file that holds the token, read again at every sign-in | Kubernetes workload identity (`AZURE_FEDERATED_TOKEN_FILE`) |

```toml
# .opentide/configurations/platforms/sentinel.toml, in a GitHub Actions job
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

```toml
# .opentide/configurations/platforms/microsoft_defender.toml
[tenants.setup]
tenant_id = "$AZURE_TENANT_ID"
client_id = "$AZURE_CLIENT_ID"
auth = "oidc"
oidc_request_url = "$ACTIONS_ID_TOKEN_REQUEST_URL"
oidc_request_token = "$ACTIONS_ID_TOKEN_REQUEST_TOKEN"
```

The identity ids are not secrets. opentide exchanges the token for an access token the same way for every platform, over the tenant's own client (its `ssl` setting, CA bundle and proxy). The GitHub request URL must be `https`, because the request token is sent to it. The access token is kept until shortly before it expires, as with a secret; the OpenID Connect token is requested or read again only when a new access token is needed, so a renewed file is picked up.

On the Entra side, add a **federated credential** to the app registration the tenant names (Entra admin center, the app, *Certificates & secrets*, *Federated credentials*), with the identity provider's issuer, the subject your job presents and the audience `api://AzureADTokenExchange`. For GitHub Actions the issuer is `https://token.actions.githubusercontent.com` and the subject is `repo:<owner>/<repo>:ref:refs/heads/main` for a branch, `repo:<owner>/<repo>:pull_request` for a pull request, or `repo:<owner>/<repo>:environment:<name>` for a job with an `environment:`. A federated credential matches an exact subject, so add one per subject a job can present (Entra's flexible federated credentials can match a claims expression instead; see Microsoft's documentation), and check the token's real `sub` claim before you add them (an organisation can customise it). The app registration needs the same role assignments and API permissions it needs with a secret: nothing about the permissions changes with `auth`. When Entra refuses the token (`AADSTS70025`, for one, means the app has no federated credential), the error says to check the credential's issuer, subject and audience.

### TLS verification

Each tenant's `ssl` decides whether opentide verifies that tenant's TLS certificate. It defaults to `true`. Set `ssl = false` for a tenant whose certificate your machine does not trust, such as an on-premises Splunk with a self-signed certificate; prefer trusting its CA (see [CI/CD → Behind a proxy or a private CA](./workflows/ci-cd.md#behind-a-proxy-or-a-private-ca)) and keeping `ssl = true`. The setting is per tenant and covers every request opentide makes to that tenant, sign-in included (the Entra ID token request for Sentinel and Defender, the OAuth token for CrowdStrike), so one run can reach a cloud tenant with verification and an internal one without.

```toml
[[tenants]]
name = "On-premises"
[tenants.setup]
ssl = false            # or "$SPLUNK_SSL", set to true or false
url = "$SPLUNK_URL"
port = "8089"
app = "search"
token = "$SPLUNK_TOKEN"
```

`ssl` takes `true` or `false`; from an environment variable, `true`/`false`, `yes`/`no`, `on`/`off` or `1`/`0` in any case. Any other value fails to load and names the tenant. An `ssl = "$VAR"` whose variable is unset fails before the first request, naming the tenant and the variable.

### Timeouts and answer limits

Each request to a tenant has a timeout: 120 seconds, or `--timeout` for `opentide query`, `--check-timeout` for `validate --live`. It waits that long to connect, then that long again for the answer to start, and each read of the answer's body must bring data within it. A request also has an overall deadline: the connect timeout plus four timeouts, 10 minutes by default, 75 minutes with `--timeout 900`. A platform call with a longer timeout of its own (HarfangLab, Graylog, Exabeam) uses that one instead. An answer that keeps sending a little at a time stops at the deadline: the request fails as a timeout (`tenant_timeout`) whose message names the deadline: `… sent no complete answer within 600s`. An answer whose body is larger than 64 MiB fails the request (`tenant_answer_invalid`, `the answer's body (… bytes) is larger than 64 MiB`) before or while it is read, so it never fills the memory. Neither limit has a setting. Under `opentide serve` (the WASI build, where the editor makes the requests), a request ends instead after twice its timeout and 5 seconds, and the 64 MiB cap holds on the body the editor answers with.

### Retries

Every platform retries a request the same way, and only when sending it twice is safe. A request whose connection could not be made (DNS, refused, the proxy, the connect timeout) never reached the tenant and is sent again whatever its method. A certificate the tenant's TLS settings refuse (untrusted, expired, for another host) is reported at once: it would be refused again. A `GET`, `HEAD`, `OPTIONS`, `PUT` or `DELETE` is also sent again after an HTTP 408, 429, 502, 503 or 504, except Sysdig's `PUT`, which updates a rule with the version the tenant held and is sent once. A request the tenant did not answer within its timeout is not sent again. A `POST` or `PATCH`, which creates rules and starts searches, is sent once: the tenant may have acted on a request its gateway answered with an error, so deploy never creates a rule twice. Up to three retries, waiting 0.5, 1 and 2 seconds, or what a 429 or 503 asks in `Retry-After` (seconds or a date, at most 120 seconds). When the retries run out, the last answer is reported. Bitdefender GravityZone, Exabeam, Google Security Operations and Datadog Cloud SIEM wait out their own rate limits instead ([Platforms](./concepts/platforms.md)). Datadog waits the seconds a 429's `X-RateLimit-Reset` gives, three resends at most and never more than 120 seconds; its reads and deletes follow the policy above for connections and gateway errors, and its `POST` and `PUT` (which carries the rule's `version`) are sent once. There is no setting for it.

## Deployment statuses and strategies

Every rule's platform block `status` must match a status defined in the merged `deployment.toml` (the rule's root `status` is informational: deploy and promotion read each platform block's `status`). That is the only constraint — statuses are a configurable set, not a fixed lifecycle, and opentide does not enforce an order between them. Each status maps to a **strategy**, and the strategy alone decides what deploy does. opentide ships this default set; none of these names is special:

| Default status | Strategy | What it does |
|--------|----------|--------------|
| `DESIGN` | `INERT` | Functional design only — never deployed |
| `DEVELOPMENT` | `PREVIEW` | Under technical implementation |
| `IMPROVING` | `PREVIEW` | Qualified, being refined |
| `STAGING` | `PREVIEW` | Deployed to staging for operational testing |
| `ACCEPTANCE` | `PREVIEW` | Production-ready; analyst validating alert + playbook |
| `PRODUCTION` | `RELEASE` | Live production deployment |
| `DISABLED` | `DISABLEMENT` | Present but inactive |
| `REMOVED` | `DELETION` | Removed from platforms |

`INERT` never deploys. A `PREVIEW` run (`opentide deploy --strategy PREVIEW`, the pull or merge request job) deploys `PREVIEW` rules. A `RELEASE` run (`--strategy RELEASE`, the default-branch job) deploys `RELEASE` rules and disables or deletes `DISABLEMENT` and `DELETION` ones. Both deploy `UNIVERSAL` rules. Each rule goes to the tenants whose `strategies` accept the run's strategy. [Statuses, strategies and tenants](./concepts/statuses-and-strategies.md) explains this with worked examples.

You can add or rename statuses by overriding `deployment.toml`:

```toml
# .opentide/configurations/deployment.toml
[[statuses]]
name = "PILOT"
description = "Limited rollout to a pilot workspace"
strategy = "PREVIEW"
```

A `PREVIEW` run deploys a `PILOT` rule, exactly as it deploys a `DEVELOPMENT` one.

Full field contract: [Deployment spec](/docs/specifications/specs/deployment/).

### Which tenants a rule reaches

A tenant's `name` must be the only one of its platform file and have no white space at either end: otherwise every command that reads the platform files refuses the configuration ([`tenant_duplicate_name`](../cli/diagnostics.md#tenant_duplicate_name), [`tenant_name_padded`](../cli/diagnostics.md#tenant_name_padded)). Two names that differ by letter case are two tenants.

A tenant in a platform file lists the strategies it accepts, `PREVIEW`, `RELEASE`, or both (the default when `strategies` is omitted). `strategies = "PREVIEW"` means the one strategy, as `strategies = ["PREVIEW"]` does; any other value, or a name that is not `PREVIEW` or `RELEASE`, fails when the configuration loads, naming the file and key. `manual = true` keeps a tenant to the rules that name it under their block's `tenants`.

```toml
# .opentide/configurations/platforms/sentinel.toml
[[tenants]]
name = "Test"
strategies = ["PREVIEW"]

[[tenants]]
name = "Primary"
strategies = ["RELEASE"]
```

## Modifiers

A platform file's `[[modifiers]]` change a rule's block for the tenants a deploy sends it to, without editing the rule: a lower severity in staging, a title prefix on a test tenant, no Splunk actions for a noisy rule. Each modifier has a guard, `conditions`, and one or more tables of edits.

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

**Conditions.** `status` (the rule's status), `tenants` (the tenant's name) and `flags` (one of the rule's block `flags`) are lists, and a modifier applies when every condition it gives holds. `default = true`, alone, applies the modifier to every rule on every tenant. A status or tenant the configuration does not define, an empty list, `default` beside another condition, and a modifier with no `conditions` are errors.

**Edits.** Each table's keys are paths into the platform's block, written as TOML nests them: `alert.title` is the `title` of the block's `alert`.

| Table | What it does |
|-------|--------------|
| `set` | Writes the value. |
| `fill` | Writes the value only where the block has none: the field is absent or `null`. An empty string is a value. |
| `prefix`, `suffix` | Adds text before or after a free-text field; an unset field reads as empty. |
| `unset` | Removes the field: `<field> = true`. A field the block requires cannot be unset. |

A value is written as given: the text `x::long` is that text, `NONE` is the word NONE. Every path and value is checked against the block's model by `opentide validate` and the language server, and again by `opentide deploy`, which refuses to send anything while a modifier is wrong. An unknown field (the message lists the block's fields), a value of the wrong type or outside its choices, a `prefix` on a field that is not free text, two edits of one field in one modifier, an empty table, and a modifier with no edit are errors. `status`, `enabled`, `flags`, `tenants` and `schema` decide where a rule goes and cannot be edited. Modifiers apply in file order, each one's edits to what the ones before it left.

`opentide validate` also checks each rule's block as each tenant receives it, after that tenant's modifiers: a modifier that leaves a valid rule invalid on a tenant (a `frequency` longer than the `lookback` there) fails with [`modifier_invalid_block`](../cli/diagnostics.md#modifier_invalid_block), which names the tenant and the modifiers applied. A deploy does not repeat this check: run `validate` before it.

A plugin platform's block has no model for opentide to read, so its paths are not checked; the guard and the operations' rules still are.

### Splunk's modifiers

Splunk's own settings are block fields like any other: `scheduling.timerange.latest`, `trigger.severity`. A `savedsearches.conf` key that no field sets goes under [`advanced`](./concepts/platforms.md#splunks-advanced-table), quoted, and `actions.allowed` narrows the tenant's `actions_enabled` (`[]` for none):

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

### The `modifications` table (removed)

Through 1.2.0 a modifier held one `modifications` table of dotted keys, with `prefix::` and `suffix::` markers in the value. It is refused with [`modifier_legacy_syntax`](../cli/diagnostics.md#modifier_legacy_syntax), which names the rewrite; nothing deploys until the file is rewritten:

| Before | Now |
|--------|-----|
| `[modifiers.modifications]` `alert.severity = "Low"` | `[modifiers.set]` `alert.severity = "Low"` |
| `alert.title = "prefix::[Staging] "` | `[modifiers.prefix]` `alert.title = "[Staging] "` |
| `name = "suffix:: (test)"` | `[modifiers.suffix]` `name = " (test)"` |
| `field = "NONE"`, or a `null` | `[modifiers.unset]` `field = true` |
| Splunk: `"alert.expires" = "7d"` | `[modifiers.set]` `advanced."alert.expires" = "7d"`, or the field that sets the key: `scheduling.expires = "7d"` |
| Splunk: a `default = true` modifier, which filled the keys the rule left unset | `[modifiers.fill]` on the same paths |
| Splunk: `allowed_actions = ["notable"]`, or `false` | `[modifiers.set]` `actions.allowed = ["notable"]`, or `[]` |

Any other mistake in a modifier is reported as [`modifier_invalid`](../cli/diagnostics.md#modifier_invalid).

## Bulk changes

`[deployment]` holds what a deploy does on its own. Today that is one key, `max_changed_rules`: the most rules one deploy may create, update, disable or delete on one tenant. A deploy over it stops before it sends anything, so a migration or reformat that changes every rule file does not reach a tenant unnoticed. The default is 50, and `0` turns the guard off.

```toml
# .opentide/configurations/deployment.toml
[deployment]
max_changed_rules = 50
```

`opentide deploy --allow-bulk` or `OPENTIDE_ALLOW_BULK=1` goes on anyway, and `--all` is exempt, except for its `--prune` retirements; see [Bulk changes](../cli/deploy.md#bulk-changes).

## Promotion

Promotion rewrites a rule's status directly to `promotion_target` — it is a single jump, not a step through intermediate statuses.

```toml
# .opentide/configurations/deployment.toml
[promotion]
enabled = true
promotion_target = "PRODUCTION"
```

`opentide setup --no-promotion` or `--promotion-target <STATUS>` writes this table, with or without `--ci`; see [setup](../cli/setup.md#default-callback-flags).

There is no separate promote command. Edit a rule's `status` in YAML for deliberate changes. When promotion is enabled, the default-branch `opentide deploy --strategy RELEASE` job applies the promotion target to each changed rule whose status maps to a strategy other than `RELEASE`, `DISABLEMENT`, or `DELETION`, then deploys it. See [`deploy`](../cli/deploy.md) and the [detection-as-code workflow](./workflows/detection-as-code.md#status-and-deployment-strategy).

## Deployment plans (removed)

opentide 0.17.0 removed deployment plans: `--plan`, `DEPLOYMENT_PLAN`, and the tenant `deployment` key fail with a message naming the replacement. A run now names the strategy it deploys with `--strategy`, and a tenant lists the strategies it accepts. The [migration table](./concepts/statuses-and-strategies.md#moving-from-deployment-plans-016-and-earlier) maps each old value.

## Unknown keys are errors

Each file is checked against its model when a command reads it, after your file is merged onto the package default (`drift.toml` has none: it is checked as `drift_policy_invalid`, below). A misspelt key, a value of the wrong type, or a strategy outside the enum fails the command and names the file and key, for example `deployment.toml is invalid: promotion.enabeld: unknown key`. The value itself is never printed, so a credential in a tenant `setup` table stays out of logs. The JSON Schema of each file, for editor completion and hover, is generated from the same models; see [Configuration models](../sdk/configuration.md).

## The drift policy

`.opentide/configurations/drift.toml` (contract `drift.policy::1.0`) sets, ahead of a run, the direction in which a finding of [`opentide drift`](../cli/drift.md) is resolved: `tenant` (the repository is right, and the tenant is realigned with it), `repository` (the tenant is right, and the workspace is updated to hold what it holds) or `report` (the finding is only reported, the default). The file is optional: without it, `default = "report"` and there are no rules.

```toml
default = "report"                 # report | tenant | repository
inflight_max_age = 14              # days after which an inflight shard is stale

[[policy]]
kind = "rule"                      # the repository wins for every rule …
direction = "tenant"

[[policy]]
kind = "rule"                      # … except a Splunk search tuned by hand in production
platform = "splunk"
tenant = "splunk-prod"
fields = ["search"]
direction = "repository"

[[policy]]
kind = "sysdig_policy_name"
direction = "repository"
```

| Key | Type | Required | Meaning |
|-----|------|:--------:|---------|
| `default` | string | no | `report`, `tenant` or `repository`: the direction of a difference no rule matches. Default `report` |
| `inflight_max_age` | integer | no | Days after which an inflight shard is stale, at least 1. Default 14 |
| `[[policy]]` | array of tables | no | The rules |
| `policy.kind` | string | yes | An object kind: `rule`, `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name` or `splunk_search_macro` |
| `policy.platform` | string | no | A platform identifier. Narrows the rule |
| `policy.tenant` | string | no | A tenant name. Narrows the rule |
| `policy.fields` | array of strings | no | Path patterns, as a difference's `path` is written (`queries[0].query`, `properties.enabled`): `[]` matches any one list index and `*` any one key (`action.*`). A pattern covers a path it matches and everything below it, so `fields = ["queries"]` takes `queries[0].query`. Narrows the rule |
| `policy.direction` | string | yes | `report`, `tenant` or `repository` |

- **The most specific rule wins.** Each difference takes the direction of the most specific rule that matches it. Specificity, highest first: `fields`, then `tenant`, then `platform`, then `kind` alone, then `default`. A rule is as specific as the highest of the narrowing keys it sets. A rule with `fields` matches only a difference that has a path, so a missing, lingering or not deployed object, which carries no field, takes the direction of the kind, platform and tenant. A rule of `report` is a rule like any other: it wins over the less specific ones and gives the difference no direction.
- **Rules must not overlap.** Two rules of the same specificity that could match one difference are an error, whatever their directions: the same `kind`; each of `platform` and `tenant` unset in either rule or equal in both; and, for rules with `fields`, a pattern of one and a pattern of the other that both cover some path (`items[]` and `items[0]`, `a.*` and `a.b`, `queries` and `queries[0].query`). Rules of different specificity may overlap, which is how an exception is written.
- **`platform` is a platform identifier**, as `--platform` takes it (lower case: `splunk`, not `Splunk`), a plugin platform included. A kind other than `rule` (`sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name`) belongs to `sysdig` and cannot name another platform. A tenant name is not checked against the platform files. `kind`, `platform` and `tenant` do not take an empty string. `fields` must name at least one pattern (`fields = []` is refused), and no pattern may be empty: `fields = [""]` would cover every path.
- **One direction for a kind.** `sysdig_policy_name` is `repository` only, because opentide never renames a policy, so a rule that sets `tenant` for it is an error. A `default` that a kind does not support is not: that kind's findings have no direction.
- **Where it applies.** `opentide drift` prints each difference's `direction` under the policy (`null` for `report`), and `opentide drift fix` resolves each finding by it. `opentide drift fix --to tenant|repository` sets the direction for the whole run, whatever the file's rules say; the file's `inflight_max_age` still applies, and a policy with a fault still stops the run. `inflight_max_age` is the days after which `opentide drift` treats an inflight shard as stale.
- **Layering.** The file is layered like every configuration file: a table merges key by key and an array replaces what was there, so a later layer's `default` and `inflight_max_age` replace the earlier ones and its `[[policy]]` list replaces the earlier list whole; a layer that sets no `policy` keeps the earlier list. Every check runs on each layer's file on its own, so an overlap or a bad value in a file a later layer overrides is still an error. There is no package default: without any `drift.toml`, `default = "report"` and there are no rules. A fault is reported at the file it is in.

A file that cannot be read (its permissions, bytes that are not UTF-8), TOML that does not parse (reported at its line and column), an unknown key, a `direction` or `default` outside the three words, a rule without `kind` or `direction`, an unknown kind or platform, an `inflight_max_age` below 1, a `fields` entry that is not a path pattern, and two overlapping rules are all `drift_policy_invalid`, never `config_parse`, and each is reported at its line and column. [`opentide validate`](../cli/validate.md) reports it in its `configuration` check, and so do `opentide validate --watch` and the editor (`opentide lsp start`, in an open `drift.toml`); `opentide drift` and `opentide drift fix` stop with exit `2` before they read a tenant. See [`drift_policy_invalid`](../cli/diagnostics.md).

## Visibility and documentation

- `visibility.toml` declares the assets, log sources and external detectors of your environment; a rule's signals name its log sources. It is validated by a generated `visibility` schema.
- `documentation.toml` tunes `opentide generate docs` output (which folders, which sections). CVE links and optional API enrichment use [CIRCL Vulnerability-Lookup](https://vulnerability.circl.lu); see [`generate docs`](../cli/generate.md).

### The datasets a log source fills

A log source is **one dataset**, and its `name` is that dataset: the KQL table (or workspace function) for `sentinel` and `microsoft_defender`, the sourcetype for `splunk`, the index pattern or data stream for `elastic`. (A `graylog` log source is the exception: its `name` is a label and only its columns count.) The query checks (`opentide validate`, `opentide validate query`, `opentide lint`, `opentide lsp start` and `opentide tui`) then know that name, so a custom table is not reported as unknown, and a log source can list the dataset's columns so the checks know them too.

| `system` | `name` declares | What it matches in a query |
|----------|-----------------|----------------------------|
| `sentinel`, `microsoft_defender` | a KQL table or workspace function | The names a KQL query reads: a pipeline's first source, a `union` leg, a `join` or `lookup` right side |
| `splunk` | a sourcetype | `sourcetype=` |
| `elastic` | an index pattern or data stream | A rule's `index`, a threat match's `index`, ES\|QL `FROM` |
| `graylog` | any label, such as the stream it fills | Nothing: a Graylog query names no dataset, so only the log source's `columns` are used |
| any other | nothing | — |

```toml
# .opentide/configurations/visibility.toml
[[logsources]]
name = "Contoso_Audit_CL"
description = "Administrative audit events from the Contoso connector."
system = "sentinel"
tenants = ["Production"]

[logsources.columns]
TimeGenerated = { type = "datetime" }
Actor_s = { type = "string", description = "UPN of the account that made the change" }

[[logsources]]
name = "*_CL"
description = "Every custom table."
system = "sentinel"

[[logsources]]
name = "WinEventLog:Security"          # splunk: the sourcetype
description = "Security event log of the domain controllers."
system = "splunk"

[[logsources]]
name = "logs-endpoint.events.*"        # elastic: the index pattern
description = "Elastic Defend endpoint data."
system = "elastic"

[logsources.columns]
"process.name" = { type = "keyword" }

[[logsources]]
name = "Windows events"                # graylog: the stream it fills, matched by no query
description = "Windows events written by the enrichment pipeline."
system = "graylog"

[logsources.columns]
vendor_threat_score = { type = "long", description = "Score the enrichment pipeline adds" }
vendor_raw_message = { type = "text", description = "Unparsed vendor message" }
```

- **Keys.** A log source takes `name`, `description` and `system` (required), and `tenants`, `assets`, `references` and `columns`. Any other key fails validation. `name` cannot be empty and is unique per `system`; the same name may appear under two systems (`DeviceEvents` under `sentinel` and `microsoft_defender`).
- **Signals** name a log source in `data.logsources` as `<name>`, `<system>::<name>` or `<system>::<tenant>::<name>`; a bare name two systems declare refers to both.
- **Patterns.** `*` matches any run of characters (`*_CL`, `logs-azure.*`). KQL and Elastic names match case-sensitively, Splunk names regardless of case. Splunk indexes and macros and Elastic data views are not declarable.
- **Opt-in per system.** A system with at least one log source is checked against its names; a system with none is checked as if nothing were declared. The bundled `visibility.toml` declares no log source.
- **Nothing is generated:** the analysis engine reads `.opentide/configurations/visibility.toml` itself. The language server (`opentide lsp start`, or `opentide-lsp` on its own) reads it again whenever it changes, in the editor before you save or on disk, and checks the open documents again; each CLI run reads it afresh. A quick fix on an undeclared name appends a new log source with that `name`, the system and an empty `description` for you to fill; it never edits another log source.

How a KQL source name is reported:

| The name is | Opted in | Report |
|---|---|---|
| declared | yes | nothing |
| known to the engine's catalog, not declared | yes | [`kql_table_not_declared`](../cli/diagnostics.md#kql_table_not_declared), warning |
| known to the engine's catalog | no | nothing |
| unknown to the catalog, not declared, a near miss of a known or declared table (one edit for a name of up to seven characters, two for a longer one; a match that differs only in case, `_`, `-` or spaces counts) and not a `_CL` table | either | [`kql_table_misspelt`](../cli/diagnostics.md#kql_table_misspelt), an error under `sentinel`, with the table to use; `microsoft_defender` reports [`kql_unknown_table`](../cli/diagnostics.md#kql_unknown_table), also an error, with the same suggestion |
| any other name unknown to the catalog, not declared | either | [`kql_unknown_table`](../cli/diagnostics.md#kql_unknown_table): a warning under `sentinel`, an error under `microsoft_defender` |

A typo that passed `validate` as a warning before (`SecurityEvnt`) therefore fails it under `sentinel`. Correct the name; if the workspace really holds that table or function, declare it as a log source, or run `opentide validate --queries warn` to report it as a warning. Under opt-in a name is checked whatever its case; without, a name that starts with a lowercase letter is checked only when it ends in `_CL`, as it may be a workspace function. Under opt-in, a Splunk sourcetype that is not declared is [`spl_dataset_not_declared`](../cli/diagnostics.md#spl_dataset_not_declared), and an Elastic index pattern that is not declared is [`elastic_dataset_not_declared`](../cli/diagnostics.md#elastic_dataset_not_declared), both warnings; neither has an unknown-dataset error.

#### Columns

`columns` is a table keyed by column name, as the platform spells it (quote a name with a dot: `"process.name"`). Each value takes a `type` from the system's type set and an optional `description`; any other key fails validation, and so does `columns` on a system with no type set. Columns on a name with `*` apply to every dataset the name matches.

| `system` | Types |
|----------|-------|
| `sentinel`, `microsoft_defender` | KQL scalar types: `bool`, `datetime`, `decimal`, `dynamic`, `guid`, `int`, `long`, `real`, `string`, `timespan` |
| `splunk` | `string`, `number`, `boolean` |
| `graylog` | OpenSearch field types: `boolean`, `byte`, `date`, `double`, `float`, `geo_point`, `integer`, `ip`, `keyword`, `long`, `short`, `text` |
| `elastic` | Elasticsearch field types: `binary`, `boolean`, `byte`, `constant_keyword`, `date`, `date_nanos`, `double`, `flattened`, `float`, `geo_point`, `half_float`, `integer`, `ip`, `keyword`, `long`, `match_only_text`, `nested`, `object`, `scaled_float`, `short`, `text`, `unsigned_long`, `version`, `wildcard` |

- KQL: a declared table with `columns` is checked like a documented table: a near miss of a declared column is `kql_unknown_column`, an operator the declared type does not support is `kql_type_mismatch`, and hover and completion show the declared columns. On a table the engine's catalog also knows, the declared columns extend the catalog's, and a declared column with a catalog column's name replaces its type and description. A table declared without `columns` is known by name only.
- Elastic: declared columns are fields the index pattern maps, so `ecs_unknown_field` is not reported for them and `ecs_type_mismatch` uses their declared type; a declared `event.category` or `event.type` gets no `ecs_unknown_value` or `ecs_unexpected_event_type`.
- Splunk: declared columns are offered in hover and completion where the engine has them, and are not checked.
- Graylog: the declared fields of every `graylog` log source are fields of the site, whatever the log source's `name`. [`graylog_schema_field`](../cli/diagnostics.md#graylog_schema_field) is not reported for a declared name; the match is exact and case-sensitive, so declaring `Source_IP` does not silence a near miss on `source_ip`. A declared field's type decides [`graylog_analyzed_field`](../cli/diagnostics.md#graylog_analyzed_field): `text` is analysed, any other type is not, even where the Graylog Schema types that name as `text`; `message` and `full_message` stay analysed. Hover shows a declared field as declared (type, log source, description) in place of a schema field of the same name, and completion offers it once. When several log sources declare one name, the first (in file order) wins: its type and description are used.

#### One source, several tables

A log source is one dataset, so a source such as "Windows Security" that fills two tables is two `[[logsources]]` entries, each with its own `columns`. A signal's `data.logsources` names both:

```toml
[[logsources]]
name = "SecurityEvent"
description = "Windows Security events"
system = "sentinel"

[[logsources]]
name = "WindowsEvent"
description = "Windows Security events"
system = "sentinel"
```

```yaml
data:
  logsources:
    - SecurityEvent
    - WindowsEvent
```

#### Upgrading from 0.20.0

opentide 0.20.0 let one log source list datasets under `tables`, `indexes`, `sourcetypes`, `macros`, `indices`, `data_views` and `ecs`. `visibility::1.0` is corrected in place, and those keys now fail validation, each with a message that says what to do instead. Rewrite `visibility.toml` with one `[[logsources]]` per table, sourcetype or index pattern, named after it (copy the entry's `description`, `system`, `tenants`, `assets` and `references`), remove `indexes`, `macros`, `data_views` and `ecs`, and update the signals' `data.logsources` that named the old entry to the new names:

```toml
# 0.20.0
[[logsources]]
name = "Custom tables"
description = "Custom connector tables"
system = "sentinel"
tables = ["Contoso_Audit_CL", "Fabrikam_Proxy_CL"]

# 0.20.1
[[logsources]]
name = "Contoso_Audit_CL"
description = "Custom connector tables"
system = "sentinel"

[[logsources]]
name = "Fabrikam_Proxy_CL"
description = "Custom connector tables"
system = "sentinel"
```

## Lint

`lint.toml` tunes [`opentide lint`](../cli/lint.md#configuration): switch a check off, change the severity of its findings, choose which `metadata` keys every object must fill, or keep your own [file naming convention](../cli/lint.md#filename-convention). Generated templates leave those keys uncommented, so a new object and the lint check agree.

```toml
# .opentide/configurations/lint.toml
[metadata]
required = ["author"]   # replaces the default ["author", "organisation"]
severity = "warning"

[filenames]
enabled = false         # `opentide lint --check filenames` still runs it
style = "slug"          # the file stem is slugify(name) (default); "name" or "none"

[filenames.rules]       # rules only; also [filenames.threats] and [filenames.objectives]
style = "name"          # the file stem is the rule's name
pattern = '^\[(SEN|XDR)\]\[.+'   # the whole stem must match this regular expression

[queries.codes]         # one code's severity, over the check's: error, warning, info or off
kql_join_summarize_before_project = "info"   # a note: `lint --strict` no longer fails on it
kql_unknown_table = "error"
```

A `codes` table under any check sets one finding code's severity (or `off`), so one inherited warning can be tamed without silencing its neighbours: see [Severity per code](../cli/lint.md#severity-per-code). A `[filenames.<kind>]` table sets `style` and `pattern` for one kind of object; a key it leaves unset comes from `[filenames]`. See [A convention per object kind](../cli/lint.md#a-convention-per-object-kind).

The editor (`opentide lsp start`) reports what `opentide validate` reports; the file-name and metadata recommendations are `opentide lint`'s alone.

## Backtest budget

For what a budget is, how overrides and exceptions combine, and how to adopt the gate, read [Alert budgets and backtesting](./concepts/alert-budgets.md); this section is the reference.

`backtest.toml` is the SOC's alert budget: how many alerts a day a rule may raise, over which window, and which rules and tenants get their own limits. `opentide validate` checks the file, and [`opentide backtest`](../cli/backtest.md) measures a changed rule against it. The bundled default measures and reports, and fails nothing. Turning the gate on is one key:

```toml
# .opentide/configurations/backtest.toml
[budget]
breach = "error"
```

The whole file, every key at its default where the comment says so:

```toml
[backtest]
window = "14d"                 # default; whole UTC days, "1d" to "90d"
max_queries_per_rule = 200     # default; at least 1
timeout = "30m"                # default; a positive whole number and m, h or d
max_exception_days = 90        # default; 1 to 365: the furthest an exception may expire

[budget]                       # every rule on every tenant, unless an override says otherwise
daily_mean = 5                 # default; mean alerts a day, a finite number from 0
daily_peak = 25                # default; alerts on the busiest UTC day, a whole number from 0
max_increase = 2               # not set by default; alerts a day a change may add over the base
breach = "error"               # default "warning"; "error" | "warning" | "info" | "off"
# unmeasured = "error"         # default: as breach; incomplete or unreachable results
estimated_breach = "warning"   # default: as breach; an over-budget estimate, never above breach
grandfather = true             # default; a rule already over budget may change if it gets no worse

[[overrides]]                  # applied top to bottom; each sets only the keys it names
name = "precise-high"
conditions = { severity = ["High", "Critical"] }
daily_mean = 2
daily_peak = 10

[[exceptions]]                 # a reviewed budget for one rule, with an end
name = "DET-1432"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]    # optional; every tenant when absent
daily_mean = 60
daily_peak = 150
reason = "Noisy by design during the Entra ID migration; automated triage closes 95%."
owner = "soc-detection"
expires = 2027-01-15           # the last day it applies
```

| Table | Keys |
|-------|------|
| `[backtest]` | `window`, `max_queries_per_rule`, `timeout`, `max_exception_days` |
| `[budget]` | `daily_mean`, `daily_peak`, `max_increase`, `breach`, `unmeasured`, `estimated_breach`, `grandfather` |
| `[[overrides]]` | `name`, `conditions` (`platforms`, `tenants`, `severity`, `status`, `flags`), and at least one budget key |
| `[[exceptions]]` | `name`, `rule`, `tenants`, `reason`, `owner`, `expires`, and at least one budget key |

A level is `"error"`, `"warning"`, `"info"` or `"off"` (lower case). A condition matches when every key it sets matches, and a key matches when any of its values does; an empty `conditions` is an error, not a match-all, because `[budget]` is the match-all. `severity` takes `Informational`, `Low`, `Medium`, `High` or `Critical`, exactly.

**Layers.** `backtest.toml` follows the [layering above](#how-configuration-is-layered), with one difference from the other files: `[backtest]` and `[budget]` merge key by key, and `[[overrides]]` and `[[exceptions]]` merge by `name`, *whole*. An entry whose name an earlier layer (the bundled file, or a parent instance's) already has replaces that entry in its place, so a layer never inherits half of a budget or a stale `reason`; a new name goes after the earlier layers' entries. An inherited entry cannot be removed, only replaced. Unlike [`sharing.toml`](../cli/share.md), the keys of a replaced entry are not merged. `opentide deploy` never reads the file: the budget is a review gate, not a deploy gate.

**Which budget applies.** Each rule on each tenant gets one budget, and the report records where each key came from (`budget.from`):

1. It starts from `[budget]`.
2. Every `[[overrides]]` entry whose `conditions` match applies, **in file order**. Each sets only the keys it names, and when two matching entries set the same key the later wins. Put broad overrides first and specific ones last. With `precise-high` (severity `High`, mean 2) before `emea-splunk` (platform `splunk`, tenant `splunk-soc-emea`, mean 10), a High-severity Splunk rule on `splunk-soc-emea` gets a mean of 10, because `emea-splunk` comes after; swap the two and severity wins.
3. The rule's exception for that tenant applies, if it has not expired, the same way. An exception that lists the tenant beats one for every tenant; if it has expired, the one for every tenant applies.
4. `unmeasured` and `estimated_breach` that no step set follow the resolved `breach`, and `estimated_breach` is lowered to `breach` if it is higher (its source is then `as breach`). A value a step set stays, so `unmeasured = "error"` in `[budget]` does not follow a later override's `breach = "off"`.

The source of each key is `[budget]`, `override <name>`, `exception <name>` or `as breach`. `severity`, `status` and `flags` are read from the rule as the head of the change has it, and `severity` is what deploy sends (`response.alert_severity`). The result depends only on the file, the rule and the tenant, never on the order rules or tenants are read.

An exception with `expires` before today does not apply, and the result carries the note `exception_expired`; on its `expires` day it still applies.

**What `validate` checks.** The first table needs only the file; the second needs the workspace's rules and tenants. The first appears in `opentide validate`'s `configuration` check and in the editor; the second in `opentide validate` only:

| Code | When |
|------|------|
| `backtest_unknown_key` | A table or key the file does not have |
| `backtest_invalid_value` | Not valid TOML, or a value of the wrong type or out of range |
| `backtest_missing_key` | An override without `name` or `conditions`; an exception without `name` or `rule` |
| `backtest_empty_conditions` | An override with empty `conditions`, or an empty list in them, or no budget key |
| `backtest_duplicate_name` | Two overrides, or two exceptions, with one `name` in one file |
| `backtest_exception_incomplete` | An exception without `reason`, `owner` or `expires`, or without a budget key |
| `backtest_exception_too_long` | `expires` more than `max_exception_days` after today (UTC) |
| `backtest_exception_expired` (warning) | `expires` is before today (UTC): the exception no longer applies |

| Code | When |
|------|------|
| `backtest_unknown_selector` | A condition names a platform, tenant, status or severity that does not exist |
| `backtest_peak_below_mean` | The budget resolved for some rule and tenant has `daily_peak` below `daily_mean`; the message names the override or exception that set the larger mean |
| `backtest_exception_overlap` | Two exceptions for one rule both list a tenant, or both list none, whatever their expiry dates |
| `backtest_exception_stale` (warning) | An exception names a rule absent from the catalogue, or a tenant the rule does not deploy to: it applies to nothing |

These run once the file itself reads without an error. The budget is resolved once for each distinct set of overrides and exception that reaches a rule and tenant, so a file with no overrides and no exceptions costs one resolution however many rules there are.

`expires` is the last day an exception applies: one that expires today is not expired, and one that expires exactly `max_exception_days` from today is allowed. The dates are checked against the current date, never a commit date, so a file does not turn red on a day nobody changed it; an expired exception only warns. `opentide explain <code>` describes each one.

## Exclusions

`exclusions.toml` (contract `exclusions.policy::1.0`) holds the [exclusions](concepts/exclusions.md) that are not one rule's: a scanner or a service account that every rule with a flag should leave out. The file is optional. A rule's own `exclusions` stay in its block.

```toml
# .opentide/configurations/exclusions.toml
schema = "exclusions.policy::1.0"   # optional

[settings]
max_lifetime = "365d"   # the furthest an `expires` may be
warn_before = "14d"     # when `validate` starts warning that an entry expires

[[exclusions]]
name = "fabrikam-scanner"
reason = "The vulnerability scanner probes every host weekly."
owner = "fabrikam-soc"
ticket = "FAB-3121"
expires = 2027-03-31

[exclusions.conditions]
tenants = ["fabrikam"]
flags = ["network-scan"]

[[exclusions.match.sentinel]]
field = "SourceIP"
cidr = "10.20.0.0/24"

[[exclusions.match.microsoft_defender]]
field = "RemoteIP"
cidr = "10.20.0.0/24"
```

An entry has a `name`, `reason`, `owner` and `expires`, all required, and may have `ticket` and `enabled`. It has no `raw`, `let` or `tenants` of its own. `match` is a table by platform, because field names differ between platforms, and each of its conditions takes the keys of a rule exclusion's `match`. The entry applies to the platforms `match` names, and only to them.

`conditions` picks the rules, as a [modifier](#modifiers)'s guard does. Each is a non-empty list, and all of those given must hold:

| Condition | Holds when |
|-----------|------------|
| `rules` | the rule's `metadata.uuid` is listed |
| `flags` | the block's `flags` share an item with the list |
| `tenants` | the tenant is listed; each name is a tenant of a platform of `match` |
| `status` | the block's `status` is listed |

An entry needs `rules` or `flags`: there is no exclusion for every rule of a platform.

Every rule an entry reaches has to [take it](concepts/exclusions.md#which-rules-take-an-exclusion): on a rule that could then alert more, the entry is `exclusion_adds_alerts`, and `rules` or `flags` have to leave the rule out.

A rule on a tenant gets its own entries, then the file's, each sorted by `name`. A name used in both places for one rule and platform is `exclusion_duplicate`. The plan and `--json` say `source: "workspace"` for an entry of the file. Only Microsoft Sentinel, Microsoft Defender, Splunk, SentinelOne, CrowdStrike, Graylog, Carbon Black Cloud, Elastic Security, Google SecOps, Exabeam, Datadog and Sysdig compile exclusions: an entry that applies to a block of another platform fails that rule (`exclusion_unsupported`) before anything is sent.

The file [layers](#how-configuration-is-layered) as `backtest.toml` does: `[settings]` merges key by key, and `[[exclusions]]` merge by `name`, *whole*. A parent instance's entry with the name of a workspace's replaces it in its place.

A change to the file changes no rule file, so a deploy of the changes also takes each rule whose entries differ; see [`deploy`](../cli/deploy.md#exclusions). [`opentide validate`](../cli/validate.md#exclusions) checks the file. While it has an error, no query that takes exclusions is compiled.

## Organisation

`opentide setup --org "Example Corp"` writes `organisation.toml`, the `{uuid, name}` that `opentide new` puts in `metadata.organisation`. The organisation is configured once per repository, in this file, and `new` carries it. The uuid is a fresh UUID v4: replace it with your organisation's own, which `opentide share push` uses as the MISP organisation when a target sets no `organisation_uuid`.

```toml
# .opentide/configurations/organisation.toml
uuid = "6f0a3d6e-52a1-4c43-9a3e-0d8f1c2b7e11"
name = "Example Corp"
```

`new` takes the organisation from this file only, never from objects already written. Edit the file, or run `setup --org` again, and every later `new` uses the result; objects already written keep what they were written with. With no file, or one without a valid `uuid` and `name`, `new` leaves `metadata.organisation` out and warns, saying to run `opentide setup --org "<name>"` or what is wrong with the file. Running `setup` without `--org` leaves the file alone; with `--org` it changes the `name` and keeps the `uuid`, and a `uuid` that is not a UUID is left as written, with a warning.

## Paths

`paths.toml` overrides the default workspace layout (where `objects/`, `docs/`, and `.opentide/` live). Most repos never touch it; the defaults are described in the [Workspace spec](/docs/specifications/specs/workspace/).

## Related

- [Configuration spec](/docs/specifications/specs/configuration/) — normative merge order and file contract.
- [Repository setup](./repository-setup.md) — how `opentide setup` scaffolds this directory.
- [Troubleshooting](./troubleshooting.md) — "unknown status", "platform not loaded", and other config errors.
