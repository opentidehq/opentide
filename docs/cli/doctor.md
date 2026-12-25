---
title: opentide doctor
description: One checklist for the installation, the workspace and its integrations, with a stable code, a status and a fix for every check.
---

# opentide doctor

Check the installation, the workspace and its integrations in one run. Each check prints a status, what it found and, when something needs doing, the command that fixes it.

```bash
opentide doctor
opentide doctor --offline
opentide doctor --live
opentide --json doctor
```

| Option | Purpose |
|--------|---------|
| `--offline` | Skip the network checks (`opentide_latest`, `proxy` reachability and `gitlab_resource_group`) |
| `--live` | Reach each tenant whose credentials are set: the `connectivity` check. Refused with `--offline` (exit `2`) |

The [global options](./global-options.md) apply: `--repo` picks the workspace to check, and `--proxy` is the proxy the network checks use.

## Checks

Every check has a code that keeps its meaning. A check that repeats per platform or tenant carries a `subject` (`sentinel`, `sentinel/prod`).

| Code | Checks | `fail` | `warn` | `skip` |
|------|--------|--------|--------|--------|
| `python_version` | The running Python | Older than 3.11 | | |
| `opentide_version` | The installed opentide version | | | |
| `opentide_latest` | Whether PyPI has a newer release | | A newer release exists, or PyPI did not answer | `--offline` |
| `workspace` | Where the workspace is and why: `.opentide/` or `objects/`, found from the current directory or set by `--repo` / `OPENTIDE_REPO_ROOT` | Neither folder is there, or the folder `OPENTIDE_REPO_ROOT` or `OPENTIDE_TIDE_WORKSPACE` names does not exist or is not a directory (other commands exit `2` on it; a `--repo` naming no folder exits `2` here too) | `objects/` without `.opentide/` | |
| `git` | git is on `PATH` | | git is missing | |
| `git_repository` | The workspace is in a repository, and its default branch (`origin/HEAD`) | | Not a repository, or `origin/HEAD` is not set | |
| `configuration` | The workspace configuration TOMLs (`.opentide/configurations/`, and a parent instance's) load | One does not parse: the message names the file and line | | |
| `templates_fresh` | Every template this version generates exists and matches what it would write, with the metadata keys `lint.toml` requires rendered live as `generate templates` does | | A template is missing or differs, or `lint.toml` holds a value opentide rejects | |
| `schemas_fresh` | Every schema this version generates exists and matches what `generate schemas` would write now: the schemas follow the workspace's objects (the names a rule's `detection_model` offers), visibility, statuses and enabled platforms, so a changed object or configuration makes them stale too. Line endings and a byte order mark do not count. When the workspace does not open, only the presence of each schema is checked, and the message says so | | A schema is missing or differs | |
| `lsp_catalog` | No catalog is committed, or the committed copy (`.opentide/lsp/catalogs/generated/`, which no program reads: the language server generates its own) comes from this opentide version and matches what `generate schemas` would write now (`fields.json`, `deprecations.json`) | | The committed copy does not parse, comes from another version, is missing a file or differs | No workspace |
| `platforms_enabled` | Which platforms are enabled | | None is | |
| `platform_sdk` | Each enabled platform's SDK imports | It does not | | |
| `analysis_engine` | The analysis engine compiled into opentide loads, and the language-server version it was built from: what `validate`, `validate query`, `lint` and `opentide lsp` run | It does not | | |
| `credentials` | Per configured tenant of an enabled platform, whether every `$VARIABLE` its setup names is set | | A variable is unset or empty | The platform has no tenant |
| `connectivity` | With `--live`, each tenant whose credential variables are all set can be reached with them ([Connectivity](#connectivity)) | A tenant with its credentials set refuses them or does not answer | | A tenant without its credentials, a platform with no read-only request, or no `--live` |
| `tenant_setup` | With `--live`, after a tenant's `connectivity` passed, what its setup names is on the tenant, for a platform that checks it: Sysdig's runtime policies, and a HarfangLab token's YARA read and write permission ([Tenant setup](#tenant-setup)). No row for another platform, or a tenant not reached | A policy is missing, of a type no custom rule joins, or Sysdig-managed; or the checks could not read the tenant (HarfangLab: the YARA read answered another status than `2xx`, `401` or `403`, such as `404` or `429`; or an `OPTIONS` request answered `5xx` or `401`) | A policy is disabled; a HarfangLab token may not read YARA files, or its write permission is not confirmed | |
| `proxy` | The proxy opentide's requests go through accepts a connection: the one an `https://` request uses, chosen as every command chooses it ([proxy precedence](../usage/workflows/ci-cd-options.md#behind-a-proxy-or-a-private-ca)), else the `http://` one | It does not | | No proxy is set, or `--offline` |
| `gitlab_resource_group` | Only when the workspace's `.gitlab-ci.yml` is the one `setup ci gitlab` writes (it has `resource_group: opentide-production`, or `opentide-deploy` where the deploy jobs share one group): the production resource group's process mode, read from GitLab ([GitLab resource group](#gitlab-resource-group)) | | `process_mode` is not `oldest_first`; the token is refused; GitLab does not answer | `--offline`, no `OPENTIDE_GITLAB_TOKEN`, no project to read, or the group does not exist yet |
| `vscode_settings` | `.vscode/extensions.json` recommends the opentide VS Code extension under both its ids (`opentide.opentide-vscode`, `opentidehq.opentide`), and `.vscode/settings.json` maps no object files to opentide's schemas in `yaml.schemas` | | `settings.json` maps objects to opentide's schemas (a YAML extension would report them a second time), `extensions.json` does not recommend the extension or names only one of its ids, or either is not valid JSON | No `.vscode/extensions.json`, or it lists either id under `unwantedRecommendations` |
| `vscode_snippets` | The snippet file `opentide generate snippets` writes exists | | | It does not |
| `mcp_config` | An MCP configuration from `opentide setup mcp` runs `opentide mcp start`, with the command on `PATH` (Claude Desktop's counts when its `OPENTIDE_REPO_ROOT` is this workspace); or `.vscode/extensions.json` recommends the opentide extension, which provides the server to VS Code (with both, the message says so) | | No file has such a server, or the command is not on `PATH` | No configuration, and the extension is not recommended |

`credentials` only reports: a variable that is unset is a `warn`, never a `fail`, because most people hold no tenant secret locally (the CI runner does). Its message names the tenant and the variables.

`skip` marks an optional integration that is not set up, or a check that did not run. It never changes the exit code.

`doctor` runs neither `python_version` nor `platform_sdk`, which opentide 0.28.1 listed: the command line does not run on Python, and its platforms are its own connectors, which import no Python SDK. Their rows are left out of the checklist, `checks` and the summary counts.

When `configuration` fails, the checks that read the configuration (`templates_fresh`, `schemas_fresh`, `platforms_enabled`, `platform_sdk`, `credentials`, `connectivity`, `vscode_settings`, `vscode_snippets`) are skipped with `Not checked: the configuration does not load`, so one broken file is reported once, where it is.

`mcp_config` passes when at least one host runs opentide. A file that lists only other servers, such as a Claude Code `.mcp.json`, is named in the message but is not a warning.

A check that raises an unexpected error fails under its own codes with `The check itself failed (<exception type>)`. The exception's text is left out, since it can quote what the check was reading; `--debug` logs the traceback.

### Secrets

`doctor` never prints a secret. `credentials` names the variables a tenant's setup refers to and whether each is set, never a value, and never a value written into the TOML. A proxy is shown as `scheme://host:port`, without its user and password, even when the password holds an unencoded `@` or `:`. A password with an unencoded `/`, `#`, `?` or `\` cannot be told apart from the host (a URL parser would read part of it as the host), so such a URL is not shown at all: it is `<unparseable proxy URL>`, the `proxy` check fails with ``The proxy URL cannot be parsed: an `@` follows a `/`, `?`, `#` or `\` …``, and every command refuses it. Percent-encode those characters (`%2F`, `%23`, `%3F`, `%5C`, `%40` for `@`).

### In the VS Code extension

The extension runs the WASI build of opentide, which cannot start another program. There the `git` check passes when git is on `PATH` and says `git found; version not checked (no subprocesses under WASI)`, and `git_repository` reads the repository itself (its top level, origin's default branch, the current branch), so it reports what it reports elsewhere. The network checks fail with "this command needs the network" unless `--offline` skips them.

### GitLab resource group

The generated GitLab pipeline runs `deploy_production` in `resource_group: opentide-production`. A resource group is `unordered` by default, so two queued production jobs can run newest first, and GitLab's **Prevent outdated deployment jobs** setting then fails the older one: that push's rules are not deployed until it is retried or touched again. Only the API can set the group's `process_mode` to `oldest_first`; nothing in the pipeline file can. The `gitlab_resource_group` check reads it with `GET /projects/:id/resource_groups/opentide-production` and warns when it is not `oldest_first`, with the call that sets it.

It runs only where it can, and is never a `fail`:

| Needs | Where from |
|-------|------------|
| The generated pipeline | `.gitlab-ci.yml` in the workspace with `resource_group: opentide-production`, or `resource_group: opentide-deploy` where a tenant accepts both strategies ([CI/CD](../usage/workflows/ci-cd-deploys.md#tenants-that-accept-both-strategies)); the check reads that group. Any other project's checklist has no `gitlab_resource_group` row |
| A token | `OPENTIDE_GITLAB_TOKEN`, with the `read_api` scope. Without it the row is a `skip` that says so. It is sent in the `PRIVATE-TOKEN` header and printed nowhere |
| The project | The project path of the `origin` remote (`https://`, `ssh://` and `git@host:path` URLs), on the host `origin` names, over `https://`. An `http://` origin is read only when its host is this machine: the token is never sent unencrypted to another host, so such an origin names no project (set the origin to the `https://` or SSH URL; `OPENTIDE_GITLAB_PROJECT` does not change the host). This machine is `localhost`, `127.0.0.1` and `[::1]`; a request to it never goes through a proxy, so the token is not handed to one. The API of a GitLab at a sub-path is not found this way. `OPENTIDE_GITLAB_PROJECT` (the numeric id or the full path) replaces the path |

The group exists only after the first production job has run, so before that GitLab answers 404 and the check is a `skip` that names the fix for after it. GitLab also answers 404 for a project the token cannot see, so a `skip` that never goes away means checking the token's access. The check never changes the group: `doctor` and `setup ci` write no GitLab setting. The fix is yours to run, once, with a token that can change the project (the `api` scope, Maintainer):

```bash
curl --request PUT --header "PRIVATE-TOKEN: <token>" \
  "https://gitlab.example.com/api/v4/projects/<id>/resource_groups/opentide-production?process_mode=oldest_first"
```

### Connectivity

`credentials` says whether a tenant's variables are set, not whether the tenant answers with them. `opentide doctor --live` adds that, as the `connectivity` check, one line per tenant (`subject` `sentinel/prod`). It reads the same list `credentials` does, so it only reaches a tenant `credentials` found ready.

For each tenant whose credential variables are all set, `doctor --live` opens the tenant the way [`deploy`](./deploy.md) does: the credentials resolved from the environment, then the platform's sign-in where it has one (Microsoft Entra ID for Sentinel and Microsoft Defender, OAuth2 for CrowdStrike, Exabeam and Google SecOps). It then makes **one read-only request** that needs the credentials. It writes nothing to the tenant.

| Outcome | `status` | Message |
|---------|----------|---------|
| The sign-in and the request succeed | `pass` | `sentinel/prod: reached with its credentials` |
| A variable the tenant's setup names is unset | `skip` | `sentinel/prod: not reached, credentials not set: AZURE_CLIENT_SECRET`. The tenant is not contacted |
| The tenant refuses the credentials (HTTP 401 or 403, or a sign-in the platform's token endpoint refuses with 400, 401 or 403) | `fail` | `sentinel/prod: could not be reached (authentication_failed): …`. No answer body is quoted |
| A token endpoint answers 429 or 500, or a gateway's 502, 503 or 504 | `fail` | `tenant_refused` or `tenant_gateway`, not `authentication_failed`: the credentials are not blamed for a rate limit or an outage (CrowdStrike) |
| The tenant does not answer, or the connection fails | `fail` | The error's code (`tenant_unreachable`, `tenant_timeout`, `tenant_gateway`) and message, naming the tenant and its address (`scheme://host:port`, never a path or a credential) |
| The tenant answers anything else that is not a success | `fail` | `tenant_refused`, with the HTTP status |
| The platform has no read-only request opentide can make (Bitdefender) | `skip` | `…: not supported by doctor --live: <platform> has no read-only request to make`. Checked before the variables, so it is never told to set one |
| Google SecOps names no `credentials`, `GOOGLE_APPLICATION_CREDENTIALS` is unset, there is no gcloud credentials file and the metadata server does not answer | `skip` | `…: not reached, … names no credentials and none are set up`. `credentials` reports it as a `warn`. A `credentials` value or `GOOGLE_APPLICATION_CREDENTIALS` that is set but unusable still fails |
| No `--live` | `skip` | `Not checked: --live not set` |

Ctrl-C stops a request in flight at once, as it does for `deploy`; the tenants not yet reached are `skip`, and the run ends interrupted (exit `130`).

A failing tenant fails the check, and `doctor` exits `1`. A tenant that is skipped never changes the exit code. A platform with no tenant, or none enabled, is one `skip` line.

The requests go through the tenant's own HTTP client, as a deploy's do: its `ssl` setting, CA bundle, the run's `--proxy` and `no_proxy`, and the platform's timeout and retries (Sentinel's ARM session 60 s, Elastic 30 s, 120 s otherwise). The one exception is Google's metadata server, asked only for a Google SecOps tenant that names no `credentials` and finds none locally: it is asked **direct**, never through the proxy, and within 3 seconds, as Google's own libraries ask it. Only an answer that carries `Metadata-Flavor: Google` is a metadata server's; a transport error, a timeout or any other answer (a proxy's 502, a resolver's page) means no credentials, and the tenant is skipped. A tenant that never answers is therefore reported after its timeout, not after the 3 seconds the `opentide_latest` and `proxy` checks wait.

### Tenant setup

After a tenant's `connectivity` passed, `doctor --live` checks what its setup names against the tenant, reading only, as the `tenant_setup` check (one line per tenant, `subject` `sysdig/eu3`). Sysdig and HarfangLab have such checks. Sysdig's (sysdig-1.1, Tenant setup): from one `GET /api/v2/policies`, each policy of the setup's `[[tenants.setup.policies]]`

| Finding | `status` |
|---------|----------|
| is on the tenant, else `sysdig_policy_missing` | `fail` |
| is not Sysdig-managed (`isDefault`, or a `templateId` other than 0), else `sysdig_policy_managed` | `fail` |
| is enabled, else `sysdig_policy_disabled`: a rule deploys into it, but raises no event there | `warn` |
| carries its `name` label's name on the tenant, else `sysdig_policy_renamed` (a `description` is never compared) | `warn` |
| and, for each event source of the workspace's Sysdig rules whose block names no `policies`, a listed policy of the type that source joins (`falco` for `syscall`) is on the tenant, else `sysdig_policy_required` | `fail` |

When the checks cannot read the tenant's policies (an answer that is no list), the line fails with that error's code, and `connectivity` still passes: the tenant was reached. The message names every finding with its code (`sysdig/eu3: sysdig_policy_missing: policy 102 is not on the tenant; …`), and `opentide explain <code>` says how to fix each. With none, the line passes. These are the checks [`deploy`](./deploy.md) makes before it writes a Sysdig rule, so a tenant that passes here is not refused by them there.

HarfangLab's check is the API token's access, read without writing. `connectivity` reads one Sigma rule. `tenant_setup` reads one YARA file (`GET /api/data/threat_intelligence/YaraFile/?limit=1`): a refusal (`401`, `403`) is the warning `harfanglab_yara_unreadable`, not a failure, since a workspace may deploy Sigma rules alone; any other status that is not `2xx` (`404`, or `429` once the retries are spent) fails `tenant_setup`. The read comes first; then it sends an `OPTIONS` request to the Sigma rules endpoint (`/api/data/threat_intelligence/SigmaRule/`) and to the YARA files endpoint (skipped when the YARA files could not be read). An answer whose `actions` list a `POST` confirms the token may create rules of that kind. A `2xx` answer without it, or another status such as `403`, `405` or `429` (`OPTIONS answered HTTP 405`), is the warning `harfanglab_write_unconfirmed`, one for each kind: a tenant may not list its actions, and `deploy` is what finds out (a token that may not write is refused there with HTTP 403). A server error (`5xx`) or a refused token (`401`) on `OPTIONS` fails `tenant_setup`: the setup could not be checked. A write is never sent to check, since a write would change the tenant.

Last, `tenant_setup` checks each source the tenant setup names ([#4217](https://github.com/opentidehq/opentide/issues/4217)): the Sigma source (`sigma_source_id`, else `source_id`) at `GET /api/data/threat_intelligence/SigmaSource/{id}/`, and the YARA source (`yara_source_id`, else `source_id`) at `GET /api/data/threat_intelligence/YaraSource/{id}/`. The YARA source is not read when the YARA files could not be read, and a kind with no source is not read at all (`validate` reports it). A JSON `404` with a `detail` is the error `harfanglab_source_missing`, which fails `tenant_setup`: a deploy of that kind would be refused. HarfangLab answers the same way for a source of the other kind, so doctor then reads the id at the other endpoint, and the finding says when it is a source of the other kind (`yara_source_id = "…" names no YARA source on the tenant: …; it is a Sigma source, which sigma_source_id names`). When the key is the deprecated `source_id`, which stands for both kinds, a source of the other kind is a warning instead, naming the key to set: a workspace of the other kind alone deploys with it. Any other answer, such as `401`, `403`, a `404` that is not JSON or a server error, is the warning `harfanglab_source_unchecked`, never a pass: what a token without permission is answered is not yet recorded.

The token's user needs a HarfangLab role that may, for both Sigma rules and YARA files, read them (`doctor --live`, drift), create and update them (`deploy`) and delete them (a deletion, `deploy --prune`), and read the telemetry for `opentide query`. On HarfangLab 6.3 the console names the permission to create rules "YARA, Sigma EDR, IOC & driver block list engines", under "Threat intelligence", in "View & edit"; a role with read access alone passes `connectivity` and warns at `tenant_setup`, and a role on Sigma rules alone warns that the YARA files cannot be read.

The sign-in and the request for each platform:

| Platform | Sign-in | Read-only request |
|----------|---------|-------------------|
| `sentinel` | Entra ID client credentials: the client secret, or an OpenID Connect token (`auth = "oidc"`) | `GET` the workspace's analytics rules (first page) |
| `microsoft_defender` | Entra ID client credentials: the client secret, or an OpenID Connect token (`auth = "oidc"`) | `GET` the first page of custom detection rules |
| `splunk` | None: the token | `GET /services/server/info` |
| `sentinel_one` | None: the API token | `GET` one STAR rule (`cloud-detection/rules?limit=1`) |
| `crowdstrike` | OAuth2 token | `GET` one correlation rule id (`limit=1`) |
| `harfanglab` | None: the API token | `GET` one Sigma rule (`limit=1`); then, for `tenant_setup`, `GET` one YARA file, `OPTIONS` on the Sigma rules endpoint, `OPTIONS` on the YARA files endpoint, and `GET` each source the tenant setup names |
| `carbon_black_cloud` | None: the API token | `GET` the organisation's watchlists |
| `elastic` | None: the API key | `GET` one detection rule from Kibana (`per_page=1`) |
| `sysdig` | None: the API token | `GET /api/v2/policies`; then, for `tenant_setup`, the same listing once more |
| `graylog` | None: the API token | `GET` an event definition no tenant has (`/api/events/definitions/000000000000000000000000`). Graylog's own 404 for it passes: the token's user may read every definition. A 403 fails: the user may read none, or only some, and `deploy` needs `eventdefinitions:read` on all, so a token meant only for `query` or `backtest` fails here |
| `exabeam` | OAuth2 token | `GET` the correlation rules named `opentide` |
| `google_secops` | Google OAuth2 token | `GET` one rule of the instance (`pageSize=1`) |
| `datadog` | None: the API and application keys | `GET` one detection rule (`page[size]=1`) |
| `bitdefender` | None | Not checked: the connector only sends rule writes, so there is no read-only request to make (`skip`) |

`--live` and `--offline` contradict each other: together they exit `2` (`usage_error`).

### Network

`opentide_latest` asks `https://pypi.org/pypi/opentide/json`, and `proxy` opens a TCP connection to the proxy, each with a 3-second timeout. Both use the proxy every command would use, and honour `no_proxy` (else `NO_PROXY`); when it sends PyPI direct the `proxy` check says `pypi.org bypasses it (NO_PROXY)`. Offline, `opentide_latest` is a warning, not a failure; `--offline` skips both.

A failed check says what went wrong: for `opentide_latest`, the HTTP client's error (`Cannot reach pypi tenant 'pypi.org' at …: …`), PyPI's status (`PyPI answered HTTP 503`) or an answer without a version; for `proxy`, the operating system's error (`Connection refused (os error 111)`) or `cannot resolve <host>: …`. Versions are ordered as PEP 440 orders them.

## Exit codes

| Exit | When |
|-----:|------|
| `0` | No check failed. Warnings and skips do not change it |
| `1` | At least one check failed, a tenant `--live` could not reach included; `failure.code` is `doctor_checks_failed` |
| `2` | A usage error, such as `--live` with `--offline` |

## Output

One line per check, its fix under it, then the outcome line. `✓` is a pass, `!` a warning, `✗` a failure and `○` a skip (`ok`, `!`, `x` and `o` on a stream that cannot encode them). Paths are relative to the current directory, `./` being the directory itself. A tutorial workspace with no tenant, editor settings or MCP configuration yet, outside git, run from inside the workspace, prints:

```text illustrative
✓ Python 3.13.16 · python_version
✓ opentide 0.18.0 · opentide_version
○ Not checked: --offline · opentide_latest
✓ Workspace ./ has .opentide/ (found from the current directory) · workspace
✓ git 2.43.0 · git
! ./ is not in a git repository · git_repository
  → git init ./
✓ 1 configuration file loads · configuration
✓ Templates match the installed version · templates_fresh
✓ Schemas match the installed version (6) · schemas_fresh
✓ Enabled: sentinel · platforms_enabled
✓ sentinel: azure.identity, azure.monitor.query, requests import · platform_sdk
○ sentinel: no tenant configured · credentials
  → add a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
○ No proxy set (--proxy, OPENTIDE_PROXY, https_proxy, http_proxy, all_proxy) · proxy
○ No .vscode/extensions.json: VS Code does not suggest opentide.opentide-vscode · vscode_settings
  → code --install-extension opentide.opentide-vscode (or opentide setup vscode, to recommend it to the team)
○ No snippets at .vscode/model-templates.code-snippets · vscode_snippets
  → opentide generate snippets
○ No MCP configuration: agents in editors cannot call opentide tools · mcp_config
  → opentide setup mcp --vscode (or --cursor, --claude-code, --claude-desktop, --generic)
! 1 warning · 9 passed, 6 skipped
```

With `--quiet`, only the outcome line prints.

### JSON

`--json` adds `checks` to the [envelope](./json-output.md), in the order above:

```json illustrative
{
  "checks": [
    {"code": "python_version", "status": "pass", "message": "Python 3.13.16", "fix": null, "subject": null},
    {"code": "credentials", "status": "warn", "message": "sentinel/prod: 1 of 2 variables unset: AZURE_CLIENT_SECRET", "fix": "set AZURE_CLIENT_SECRET in the environment (or a .env file you load)", "subject": "sentinel/prod"}
  ],
  "summary": {"checks": 15, "passed": 9, "warnings": 2, "failed": 0, "skipped": 4}
}
```

`status` is `pass`, `warn`, `fail` or `skip`; `fix` is `null` when there is nothing to do.

## Source

`crates/opentide-cli/src/commands/doctor.rs`, `crates/opentide-cli/src/commands/doctor_network.rs`
