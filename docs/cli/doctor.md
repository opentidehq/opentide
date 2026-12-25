---
title: opentide doctor
description: Check your install, workspace and tenants, and get the command that fixes each problem.
---

# opentide doctor

`doctor` is one checklist for your installation, workspace, editor setup and tenants. Run it first when something does not work.

```bash
opentide doctor
```

It prints one line per check, and a fix under the line when something needs doing:

```text illustrative
✓ opentide 1.5.2 · opentide_version
○ Not checked: --offline · opentide_latest
✓ Workspace ./ has .opentide/ (found from the current directory) · workspace
✓ 1 configuration file loads · configuration
✓ Templates match the installed version · templates_fresh
✓ Enabled: sentinel (backtest replayed) · platforms_enabled
○ sentinel: no tenant configured · credentials
  → add a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
✓ 11 checks passed · 6 skipped
```

`✓` passed, `!` is a warning, `✗` failed and `○` was skipped. A skip means the check did not apply or was not asked for.

## Options

```bash
opentide doctor --offline
opentide doctor --live
opentide --json doctor
```

| Option | What it does |
|--------|--------------|
| `--offline` | Skips the network checks |
| `--live` | Also signs in to each tenant whose credentials are set |

`--live` with `--offline` is refused (exit `2`). The [global options](./global-options.md) apply: `--repo` picks the workspace and `--proxy` the proxy.

## Exit codes

| Exit | When |
|-----:|------|
| `0` | No check failed. Warnings and skips do not count |
| `1` | A check failed (`failure.code` is `doctor_checks_failed`) |
| `2` | A usage error, such as `--live` with `--offline` |

## Checks

Each check has a stable code. A check repeated per platform or tenant also has a subject, such as `sentinel/prod`.

A check that itself crashes fails with `The check itself failed`. Run with `--debug` to log the traceback.

### Installation and workspace

| Code | Checks | Problem reported |
|------|--------|------------------|
| `opentide_version` | The installed version | None |
| `opentide_latest` | Whether PyPI has a newer release | Warns if so, or if PyPI does not answer |
| `workspace` | Which folder is the workspace, and why | Fails when there is none, or a named folder does not exist. Warns on `objects/` without `.opentide/` |
| `git` | `git` is on your `PATH` | Warns when missing |
| `git_repository` | The repository and its default branch | Warns outside a repository, or when `origin/HEAD` is not set |
| `configuration` | The [configuration files](../usage/configuration.md) load | Fails, naming the file and line |
| `platforms_enabled` | Which platforms are on | Warns when none is |
| `analysis_engine` | The query engine loads | Fails when it does not |

When `configuration` fails, the checks that need the configuration are skipped, so one broken file is reported once.

### Generated files and editors

| Code | Checks | Problem reported |
|------|--------|------------------|
| `templates_fresh` | Templates match what this version writes | Warns when missing or different |
| `schemas_fresh` | Schemas match your objects and configuration | Warns when missing or different |
| `lsp_catalog` | A committed [language server](./lsp.md) catalog is current | Warns when stale or unreadable |
| `vscode_settings` | VS Code recommends the opentide extension, without old schema mappings | Warns on old mappings, a missing recommendation or invalid JSON |
| `vscode_snippets` | The snippet file exists | Skips when it does not |
| `mcp_config` | A host runs `opentide mcp start` | Warns when no configuration has it, or its command is not on `PATH` |

`opentide generate` fixes stale templates, schemas and snippets. `mcp_config` passes when at least one host runs opentide, or VS Code recommends the extension.

### Tenants and network

| Code | Checks | Problem reported |
|------|--------|------------------|
| `credentials` | Every `$VARIABLE` a tenant names is set | Warns when unset or empty. Never fails |
| `connectivity` | With `--live`, each tenant answers | Fails when it refuses or does not answer |
| `tenant_setup` | With `--live`, what the setup names exists on the tenant | [Sysdig and HarfangLab only](#tenant-setup) |
| `proxy` | The proxy accepts a connection | Fails when it does not |
| `gitlab_resource_group` | The GitLab [production queue order](#gitlab-resource-group) | Warns only |

A missing local variable is only a warning, because CI usually holds the secrets.

## Connectivity

`opentide doctor --live` signs in to each tenant as [`deploy`](./deploy.md) does, then makes **one read-only request**. Nothing is written.

| What happens | Result |
|--------------|--------|
| Sign-in and request succeed | `pass` |
| A variable is unset | `skip`: the tenant is not contacted |
| The tenant refuses the credentials | `fail` (`authentication_failed`) |
| No answer, or the connection fails | `fail` (`tenant_unreachable`, `tenant_timeout` or `tenant_gateway`) |
| Any other error answer | `fail` (`tenant_refused`, with the HTTP status) |
| Bitdefender | `skip`: it has no read-only request |

A failed tenant makes `doctor` exit `1`. A skipped one never does. Ctrl-C stops the run with exit `130`.

Requests use the tenant's `ssl` and CA settings, your proxy, and the platform's timeout and retries.

<details>
<summary>The request made for each platform</summary>

| Platform | Sign-in | Read-only request |
|----------|---------|-------------------|
| `sentinel` | Entra ID: client secret, or OpenID Connect token (`auth = "oidc"`) | `GET` the workspace's analytics rules (first page) |
| `microsoft_defender` | Entra ID: client secret, or OpenID Connect token (`auth = "oidc"`) | `GET` the first page of custom detection rules |
| `splunk` | None: the token | `GET /services/server/info` |
| `sentinel_one` | None: the API token | `GET` one STAR rule (`cloud-detection/rules?limit=1`) |
| `crowdstrike` | OAuth2 token | `GET` one correlation rule id (`limit=1`) |
| `harfanglab` | None: the API token | `GET` one Sigma rule (`limit=1`), then the [tenant setup](#tenant-setup) reads |
| `carbon_black_cloud` | None: the API token | `GET` the organisation's watchlists |
| `elastic` | None: the API key | `GET` one detection rule from Kibana (`per_page=1`) |
| `sysdig` | None: the API token | `GET /api/v2/policies`, and once more for tenant setup |
| `graylog` | None: the API token | `GET` an event definition no tenant has; Graylog's 404 passes |
| `exabeam` | OAuth2 token | `GET` the correlation rules named `opentide` |
| `google_secops` | Google OAuth2 token | `GET` one rule of the instance (`pageSize=1`) |
| `datadog` | None: the API and application keys | `GET` one detection rule (`page[size]=1`) |
| `bitdefender` | None | Not checked |

- **Graylog:** the token needs `eventdefinitions:read` on all definitions, as `deploy` does. A token meant only for `query` or `backtest` fails here.
- **CrowdStrike:** a sign-in answered with 429, 500, 502, 503 or 504 is not blamed on your credentials.
- **Google SecOps:** with no `credentials`, no `GOOGLE_APPLICATION_CREDENTIALS`, no gcloud file and no metadata server, the tenant is skipped. A value that is set but unusable fails. The metadata server is asked directly, never through the proxy, within 3 seconds.

</details>

## Tenant setup

After a tenant connects, `doctor --live` checks, read-only, what its setup names. Run `opentide explain <code>` to see how to fix a finding.

### Sysdig policies

Each policy in `[[tenants.setup.policies]]` is checked, and so is the policy type each rule needs.

| Code | Result | Meaning |
|------|--------|---------|
| `sysdig_policy_missing` | `fail` | The policy is not on the tenant |
| `sysdig_policy_managed` | `fail` | Sysdig manages it, so no custom rule joins it |
| `sysdig_policy_required` | `fail` | No listed policy has the type a rule needs |
| `sysdig_policy_disabled` | `warn` | Rules deploy into it but raise no event |
| `sysdig_policy_renamed` | `warn` | The tenant calls it something else |

A tenant that passes here is not refused by `deploy` for these reasons.

### HarfangLab token and sources

`doctor` checks what the API token may do and that each source exists. It never writes.

| Code | Result | Meaning |
|------|--------|---------|
| `harfanglab_yara_unreadable` | `warn` | The token may not read YARA files. Fine if you deploy Sigma only |
| `harfanglab_write_unconfirmed` | `warn` | The tenant did not confirm the token may create rules |
| `harfanglab_source_missing` | `fail` | A source id in the setup does not exist |
| `harfanglab_source_unchecked` | `warn` | The source could not be read |

The token's role needs to read, create, update and delete Sigma rules and YARA files, and read telemetry for `opentide query`. On HarfangLab 6.3 the create permission is "YARA, Sigma EDR, IOC & driver block list engines" under "Threat intelligence", "View & edit".

<details>
<summary>Exact HarfangLab requests and answers</summary>

- One YARA file is read. `401` or `403` is `harfanglab_yara_unreadable`. Another status outside `2xx` fails the check.
- `OPTIONS` on the Sigma rules and YARA files endpoints confirms write access when `actions` lists a `POST`. A `5xx` or `401` fails the check. The YARA endpoint is skipped when YARA files cannot be read.
- Sources are read for `sigma_source_id` and `yara_source_id` (else `source_id`). A JSON `404` is `harfanglab_source_missing`, and the message says when the id is a source of the other kind.
- With the deprecated `source_id`, a source of the other kind is only a warning.

</details>

## GitLab resource group

The generated GitLab pipeline deploys production in a resource group. GitLab runs a group's jobs in any order by default. An older push can then fail, and its rules stay undeployed.

The check warns when the group's `process_mode` is not `oldest_first`. Only the API can set it, with a token that has the `api` scope and the Maintainer role:

```bash
curl --request PUT --header "PRIVATE-TOKEN: <token>" \
  "https://gitlab.example.com/api/v4/projects/<id>/resource_groups/opentide-production?process_mode=oldest_first"
```

The check appears only when your `.gitlab-ci.yml` is the one `setup ci gitlab` writes. To read the setting, it needs `OPENTIDE_GITLAB_TOKEN` with the `read_api` scope. It never changes anything.

<details>
<summary>Why the check is skipped, and how the project is found</summary>

- It is skipped under `--offline`, without a token, with no project to read, or before the group exists (after the first production job).
- A `skip` that never goes away usually means the token cannot see the project.
- A refused token or no answer is a warning, never a failure.
- The project comes from the `origin` remote. `OPENTIDE_GITLAB_PROJECT` (id or full path) replaces the path, not the host.
- The token is never sent unencrypted to another host, so an `http://` origin is read only on `localhost`.
- A GitLab served under a sub-path is not found.
- Where a tenant accepts both strategies, the group is `opentide-deploy` ([CI/CD](../usage/workflows/ci-cd-deploys.md#tenants-that-accept-both-strategies)).

</details>

## Secrets and network

`doctor` never prints a secret. It names variables and whether they are set. A proxy is shown without its user and password.

A proxy password with an unencoded `/`, `#`, `?` or `\` cannot be parsed, and every command refuses it. Encode those characters as `%2F`, `%23`, `%3F` and `%5C`, and `@` as `%40`.

`opentide_latest` and the proxy check each wait 3 seconds, and honour your [proxy settings](./global-options.md#proxy).

## JSON output

`--json` adds `checks` to the [usual document](./json-output.md). `status` is `pass`, `warn`, `fail` or `skip`, and `fix` is `null` when there is nothing to do.

```json illustrative
{
  "checks": [
    {"code": "credentials", "status": "warn", "message": "sentinel/prod: 1 of 2 variables unset: AZURE_CLIENT_SECRET", "fix": "set AZURE_CLIENT_SECRET in the environment (or a .env file you load)", "subject": "sentinel/prod"}
  ],
  "summary": {"checks": 17, "passed": 11, "warnings": 1, "failed": 0, "skipped": 5}
}
```

With `--quiet`, only the outcome line prints.

In the VS Code extension, `doctor` cannot start `git`, so it reads the repository itself. Network checks fail there unless you pass `--offline`.

## Related

- [Troubleshooting](../usage/troubleshooting.md)
- [Configuration](../usage/configuration.md)
- [Global options](./global-options.md)
