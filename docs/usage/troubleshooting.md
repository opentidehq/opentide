---
title: Troubleshooting
description: Find the error or symptom you see, and how to fix it.
---

# Troubleshooting

Find the message or symptom you see below. Each entry says why it happens and how to fix it.

Start with `opentide doctor`. It checks your install, workspace and tenant credentials, and prints the command that fixes each problem.

```bash
opentide doctor
opentide doctor --offline
```

For a finding or failure code, `opentide explain <code>` prints its page.

## Install and workspace

### `opentide`: command not found

The `opentide` command is not on your `PATH`. Activate your virtual environment, or install the package:

```bash
pip install 'opentide==1.5.1'
```

For an agent or editor, point the host at that environment's `opentide` binary ([MCP configuration](../mcp/configuration.md)).

### `Validation passed, but no detection objects were found`

opentide read another folder than the one that holds your `objects/`. Run it inside your repository, or name the folder:

```bash
opentide --repo /path/to/detections validate --strict
```

Check `OPENTIDE_REPO_ROOT` too: if it is set, it wins over the current directory ([how the root is found](../cli/global-options.md#repository-root-resolution)). With `--strict`, a run that finds nothing fails.

### `engine_unavailable`: the analysis engine does not load

```text illustrative
error: The opentide analysis engine does not load: No module named 'opentide._native'
  help: reinstall opentide: pip install --force-reinstall opentide
```

Your install is damaged or incomplete, so query checks cannot run. Reinstall opentide.

On a system with no prebuilt wheel, such as Alpine Linux, pip compiles opentide. That needs a Rust toolchain and a C compiler ([Installation](./installation.md#the-analysis-engine-and-the-language-server)).

### `Could not fetch skills catalogue from opentidehq/skills@main`

`opentide setup skills` reads its list from GitHub and could not reach it. The message says why, such as no connection or HTTP 429. Check your network, then retry:

```bash
opentide setup skills discover --refresh
opentide setup skills --generic --yes
```

### `usage_needs_input`: a command refuses to prompt

Under `--json`, without a terminal, or under a coding agent, nobody can answer a prompt. Pass `--yes` and the choices as flags:

```bash
opentide --json setup --yes --platform sentinel --ci github
```

## Validation

### `unknown schema identifier` or `schema_missing`

`metadata.schema` is missing or names no schema. Use `threat::1.0`, `objective::1.0`, `rule::1.0` or `rule::1.1` ([Schema revisions](./concepts/schema-revision.md)).

### `metadata.reviewed` is rejected

Only `rule::1.1` has this field. Set `schema: rule::1.1` on the rule, then run `opentide generate` so your editor knows the field.

### `must be a YAML list of … vocabulary names`

`threat.impact` and `threat.leverage` are lists. Give every name its own item, and keep all of them:

```yaml
threat:
  impact:
    - Data Breach
    - Identity Theft
  leverage:
    - Elevation of privilege
    - Repudiation
```

The message `packs several vocabulary names into one string` means the same for one list item.

### `duplicate_id`: two objects share a UUID

Every `metadata.uuid` must be unique, and a copied file keeps the old one. Give one object a new UUID:

```bash
uuidgen
```

In PowerShell, use `[guid]::NewGuid()`.

### `invalid_ref`: a reference points at nothing

A `detection_model` or `objective.threats` entry names a UUID that no object has. Fix the UUID, or restore the deleted file.

### A status `is not a configured status`

The rule's `status`, or a platform block's `status`, is not in `deployment.toml`. Use a configured status, or [add your own](./configuration.md#deployment-statuses-and-strategies).

### A query fails with `kql_unknown_column`, `kql_type_mismatch` or `spl_unknown_datamodel_field`

The query checks know the documented tables and fields, and yours does not match. Fix the name the finding suggests.

For your own tables, [declare them as log sources](./configuration.md#the-datasets-a-log-source-fills) in `visibility.toml`. While you fix queries, `opentide validate --queries warn` reports them as warnings.

### `compile_missing_field`: the rule lacks a key its platform needs

`validate` compiles each rule as a deploy would. Add the key the finding names, such as `grouping.alert` on a Sentinel rule ([what each platform needs](../cli/validate.md#what-a-platform-compiler-needs)).

### A technique is rejected

The id is not in the ATT&CK catalogue opentide uses. Fix the id, and run `opentide generate schemas` so your editor offers the current list.

Techniques MITRE revoked, such as T1562.001 and T1070.001, stay valid. T1574.002 is not valid: use T1574.001.

### A technique fails only under `configurations.sentinel.alert.techniques`

Microsoft Sentinel follows ATT&CK v18, which is older than the list the rest of your objects use. The finding (`sentinel_attack_technique`) names the v18 id to use instead.

```text
'T1685' is not an ATT&CK v18 technique or sub-technique id, which is what Sentinel is aligned to; T1685 (Disable or Modify Tools) is newer than ATT&CK v18: use T1562 or T1562.001 or T1562.006, which it replaced. Its sub-techniques map to ATT&CK v18 as T1685.001 → T1562.002, T1685.002 → T1562.008, T1685.003 → T1562.011, T1685.004 → T1562.012, T1685.005 → T1070.001, T1685.006 → T1070.002, T1685.007 → T1562
```

- An id with no v18 equivalent, such as T1696, has to be left out of the block.
- A retired id names its replacement (`T1086`: use `T1059.001`), or says it has none (`T1064`).
- A block that sets no techniques gets the objective's, mapped to v18 ([Sentinel techniques](./platforms/sentinel.md#sentinel-techniques)).

### `microsoft_defender_entity_identifier`: too many identifiers

Microsoft Defender maps at most four fields to one entity. Split the mapping in two:

```yaml
entities:
  hosts:
    - device_id: DeviceId
      name: DeviceName
      dns_domain: DeviceDnsDomain
    - netbios_name: DeviceNetBiosName
      nt_domain: DeviceNtDomain
```

Defender also refuses more than 20 custom details, more than three `{{Column}}` columns in a title or description, and a lookback over 30 days. `validate` reports each.

### `nested_object_file`: a file is skipped

The file sits in a subfolder of `objects/rules/`, `objects/objectives/` or `objects/threats/`. Move it up: files in subfolders are never validated, deployed or shared.

### Warnings fail CI but pass on your machine

Your pipeline runs with `--strict` and you do not. Run `opentide validate --strict` to see the same result ([exit codes](../cli/exit-codes.md)).

## Configuration files

### `<file>.toml is invalid: …: unknown key`

A key is misspelt, unknown, or has the wrong type, such as `schedule_offset = "5"` instead of `5`. Run `opentide validate` to list every bad key, then fix or remove each one.

`documentation.toml` has no `skip_vocabularies`, `model_cover_pages` or `[titles]`: delete them.

### `visibility.toml is invalid: … tables was removed in 0.20.1`

A log source now describes one dataset, named by its `name`. Write one `[[logsources]]` per table ([how to rewrite it](./configuration.md#upgrading-from-0200)).

### `the tenant key 'deployment' was removed in 0.17.0`

A tenant now lists the strategies it accepts. Replace the line the message names:

| Old line | New line |
|----------|----------|
| `deployment = "STAGING"` | `strategies = ["PREVIEW"]` |
| `deployment = "PRODUCTION"` | `strategies = ["RELEASE"]` |
| `deployment = "ALWAYS"` | Delete it: a tenant accepts both by default |
| `deployment = "MANUAL"` | `manual = true` |

### `--plan was removed` or `DEPLOYMENT_PLAN`

A run now names a [strategy](./concepts/statuses-and-strategies.md):

| Old | New |
|-----|-----|
| `--plan STAGING` | `--strategy PREVIEW` |
| `--plan PRODUCTION` | `--strategy RELEASE` |
| `--plan FULL`, or no plan | `--strategy PREVIEW --strategy RELEASE --all` |

Unset `DEPLOYMENT_PLAN` in your CI variables, and [regenerate the pipeline](#a-pipeline-written-by-an-older-release-fails).

## Deployment

### A platform you configured is not loaded

A platform is loaded only when its file says so. Check the result with `opentide info --platform sentinel`.

```toml
# .opentide/configurations/platforms/sentinel.toml
[platform]
enabled = true
```

### `has no tenants configured`

`setup` enables a platform but leaves its `[[tenants]]` example commented out. Uncomment it in `.opentide/configurations/platforms/<platform>.toml` and fill it in.

A real deploy and a `--live` check stop without a tenant. A `--dry-run` still previews.

### A changed rule was not deployed

The run says why, for example `Skipped: No rule has a status PREVIEW deploys`. Check three things:

1. **The status.** It must map to the strategy you ran. `INERT` statuses, such as `DESIGN`, never deploy.
2. **The tenant.** It must accept that strategy. A `manual` tenant takes only rules that list it.
3. **The files read.** Outside CI, `deploy` reads only the last commit: commit the rule, or pass `--all`.

A rule with no platform block is skipped too. To see which tenants each rule reaches, run:

```bash
opentide --json deploy --dry-run --strategy PREVIEW
```

Add `--debug` to log why each rule was skipped. See [Statuses, strategies and tenants](./concepts/statuses-and-strategies.md).

### `--strategy "STAGING" is not a deployable strategy`

`STAGING` and `PRODUCTION` are status names. Pass `--strategy PREVIEW` or `--strategy RELEASE`.

### Deploy fails with an authentication error

A credential is missing or wrong. Check that the variables your platform file names are set in your shell or CI secrets.

`opentide doctor --live` signs in to each tenant and reads once, without writing ([Credentials](./configuration.md#credentials)).

### `microsoft_defender_rule_conflict`

Another rule in the tenant has the same name or alert title, often one an earlier opentide release or a person created. Delete it in the Defender portal, or rename both its name and its alert title, then deploy again.

A disabled rule still reserves both.

### `the checkout is shallow`, or `No Source Commit Found`

The CI job fetched too little git history to work out what changed. Fetch all of it: `fetch-depth: 0` on GitHub, `GIT_DEPTH: "0"` on GitLab, `fetchDepth: 0` on Azure.

### `deploy metadata` fails with "not implemented"

This command is reserved and deploys nothing. It exits `2`, so remove it from your pipeline.

```bash
opentide deploy metadata --platform splunk
```

```text output-of="opentide deploy metadata --platform splunk" exit=2
error: Metadata deployment is not implemented for splunk
```

## Tenant connections

### A `--live` check fails before it reaches the tenant

The cause is the credentials, the network or the proxy. Run `opentide doctor --live`.

### `supported: false` for a platform

CrowdStrike, Sysdig and Bitdefender have no tenant check, and neither do HarfangLab YARA rules. Drop `--live` to check them offline ([query checks by platform](./concepts/platforms.md#query-validation-policy)).

### Splunk `answered with an HTML page`

A proxy, not Splunk, answered. Reach an internal Splunk directly by adding its host to `NO_PROXY`:

```bash
export NO_PROXY=splunk.internal.example
```

Cloud tenants still go through the proxy. If the message says a gateway timed out instead, see [slow queries](../cli/validate-query.md#slow-queries-and-timeouts).

### A tenant's certificate is refused

Your machine does not trust the tenant's certificate. Trust its CA ([private CA](./workflows/ci-cd-options.md#behind-a-proxy-or-a-private-ca)). As a last resort, set [`ssl = false`](./configuration.md#tls-verification) on that tenant.

<Callout type="warn">
`ssl = false` turns off certificate checks, so anyone on the network path can read that tenant's credentials.
</Callout>

### `ssl is unset ($VAR)` or `ssl must be true or false`

The tenant's `ssl` names a variable that is unset, or holds something else. Set it to `true` or `false`.

## Pipelines, hooks and editors

### A pipeline written by an older release fails

Generated pipeline files stay as they were written until you regenerate them:

```bash
opentide setup ci github --yes
```

Use `gitlab` or `azure` for those. The file is replaced whole, so hand edits outside the [user-owned region](./workflows/ci-cd-options.md#your-own-jobs-the-user-owned-region) are lost. Review `git diff` before you commit.

Regenerate if you see any of these:

| Where | Symptom |
|-------|---------|
| GitLab | `'deploy_staging' job needs 'generate' job, but it was not added to the pipeline` |
| GitLab | A job pushes to a host called `${{CI_SERVER_HOST}}` |
| GitLab | Deploy runs although a `validate query` job failed, or an empty `document` job is rejected |
| Azure | `No pool was specified` |
| Azure | The inflight job says nothing changed and never commits |
| GitHub | The production deploy is skipped |
| Any | The inflight prune job exits `128` |
| Any | Live query validation sends every rule and takes close to an hour |

Do not add `--strategy PREVIEW` to the query check: it then skips changed rules that have a `RELEASE` status.

### An inflight job pushed unreviewed changes to the default branch

Pipelines written before 0.4.0 could push a pull request's commits to the default branch. Regenerate them, then review the history:

```bash
git log --first-parent --format='%h %s' origin/main
```

Look for a pull request's own commits directly below `ci: update inflight preview shards`, with no merge commit.

### GitLab write-back push is refused, or fails on the certificate

The production and inflight jobs push with `CI_JOB_TOKEN` over HTTPS by default.

| Message | Fix |
|---------|-----|
| `You are not allowed to upload code` | Allow the job token to push: **Settings > CI/CD > Job token permissions** |
| `unable to get local issuer certificate` | Set `GIT_SSL_CAINFO: $CI_SERVER_TLS_CA_FILE` |

You can also push over SSH: set `OPENTIDE_PUSH_URL` and the File variables `OPENTIDE_PUSH_SSH_KEY` and `OPENTIDE_PUSH_SSH_KNOWN_HOSTS` ([write-back credentials](./workflows/ci-cd-deploys.md#gitlab-write-back-credentials)). A `url.….insteadOf` rewrite of `origin` has no effect.

### Azure never runs the staging deploy on a pull request

Azure Repos ignores the pipeline's `pr:` setting. Add a build validation policy on your default branch.

### The pre-commit hook passes, but broken YAML is committed

The hook checked another repository, the one `OPENTIDE_REPO_ROOT` names. Write the hook again, so it checks the folder you commit from:

```bash
opentide setup hooks --yes
```

### The editor says `Matches multiple schemas`, or flags valid rules

Old `.vscode` settings still map YAML files to opentide schemas. Remove the mappings, then install the recommended opentide extension and reload:

```bash
opentide setup vscode --settings --no-generate
```

### MCP `validate_query` or `run_query` refuses

`validate_query` refuses an empty query. `run_query` sends nothing until you pass `live: true` ([MCP tools](../mcp/tools.md#run_query)).

## Unexpected errors

### opentide stops with `error[internal]`

This is a bug in opentide, not a mistake in your input. The run exits `1` and prints a link that opens a pre-filled GitHub issue.

```text illustrative
error[internal]: RuntimeError: index exploded
  note: crash log, with credentials and tenant names redacted: /home/me/.local/state/opentide/crash-20261023T110335102704Z-648.log
  help: this is a bug in opentide; report it: https://github.com/opentidehq/opentide/issues/new?title=Crash+in+opentide+info&body=…
  help: add --debug to see the traceback
```

Read the crash log before you attach it: a value opentide cannot recognise as a secret stays in it. Add `--debug` or set `OPENTIDE_DEBUG=1` to print the traceback.

<details>
<summary>What the crash log holds, where it is, and what is removed</summary>

The log holds the version, the command line, the `OPENTIDE_*` and proxy variables, and the traceback. The issue link holds only versions, the operating system and the command's name.

It is written to a private folder outside your repository, and the last ten are kept:

| System | Folder |
|--------|--------|
| Linux and other Unix | `$XDG_STATE_HOME/opentide`, or `~/.local/state/opentide` |
| macOS | `~/Library/Logs/opentide` |
| Windows | `%LOCALAPPDATA%\opentide\logs` |

Before writing, opentide removes:

- Credentials in proxy and other URLs
- `Authorization` and `Proxy-Authorization` header values
- Well-known token formats
- Values of variables, options and `key=value` pairs named like a secret
- Secrets, tenant names, URLs, hosts and ids from the platform files and `sharing.toml`

Under `--json`, the document carries `failure.code` `internal` and `failure.crash_log`.

</details>

## Still stuck?

Run again with `OPENTIDE_DEBUG=1`. If it looks like a bug, [open an issue](https://github.com/opentidehq/opentide/issues).

## Related

- [`opentide doctor`](../cli/doctor.md)
- [Configuration](./configuration.md)
- [Diagnostic codes](../cli/diagnostics.md)
- [Exit codes](../cli/exit-codes.md)
