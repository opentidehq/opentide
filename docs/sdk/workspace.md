---
title: Workspace
description: "Read, check and deploy your detection repository from Python with opentide.Workspace."
---

# Workspace

A `Workspace` is your detection repository, opened once. Keep it and call as many methods on it as you need.

## Open a workspace

Pass the repository folder (the one with `.opentide/` and `objects/`), or a folder inside it:

```python
from opentide import Workspace

ws = Workspace.open(".")
print(ws.root, ws.info()["counts"])
```

Opening reads every object file once, so it is the slow step. The methods after it are synchronous, and release the GIL, so threads can share one `Workspace`.

- A path that is not a folder raises `usage_invalid_value`.
- `cwd` sets the folder that paths in findings are shown from. The default is the workspace.

### Open one held in memory

Use `from_files` for an editor's unsaved files or a test. Keys are paths relative to the root, values are file text. It reads and writes nothing on disk.

```python
from opentide import Workspace

ws = Workspace.from_files(
    "/ws",
    {
        "objects/rules/example.yaml": (
            "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  schema: rule::1.1\n"
        ),
    },
)
names = [rule["name"] for rule in ws.rules()]
names  # ["Example"]
```

## Validate

`validate` runs every check of `opentide validate`:

```python
from opentide import Workspace

ws = Workspace.open(".")
validation = ws.validate(types=["rule"], strict=True)
for finding in validation.report["issues"] + validation.report["warnings"]:
    print(f"{finding['path']}:{finding['line']}: {finding['message']}")
print(validation.summary["objects"], "objects checked;", "failed" if validation.failed else "passed")

uuids = ws.validate(check="uuid-format")
list(uuids.checks)  # ["uuid-format"]
```

The options are the command's flags: `check` (one check), `files`, `uuids`, `types`, `strict` and `queries` (`"error"`, `"warn"` or `"off"`).

The result has:

- `checks`, `report` and `summary`, as `validate --json` writes them,
- `failed`, `warned` and `exit_code`.

Each finding in `report["issues"]` and `report["warnings"]` has a `code`, `severity`, `path`, `line`, `column`, `field_path`, `suggestion` and `fix`. Lines and columns start at 1.

## Lint

`lint` runs `opentide lint`, without `--fix`:

```python
from opentide import Workspace

ws = Workspace.open(".")
report = ws.lint(checks=["filenames", "metadata"])
for finding in report.findings:
    print(finding["code"], finding["path"])
print(report.status, report.exit_code)
```

| Option | What it does |
|--------|--------------|
| `checks` | The checks to run. Without it, the ones `lint.toml` enables |
| `files` | Lint only these object files |
| `strict` | Fail on a warning too |

The report has `findings`, `allowed` (the findings that [a comment](../cli/lint-toml.md#allow-one-finding) allows, each with its `reason`) and `summary` as `lint --json` writes them, plus `status` (`completed`, `issues` or `failed`), `message` and `exit_code`.

## List the objects

`rules`, `objectives` and `threats` return one row per object:

```python
from opentide import Workspace

ws = Workspace.open(".")
for rule in ws.rules():
    print(rule["uuid"], rule["name"], rule["techniques"]["own"], [p["id"] for p in rule["platforms"]])
print(len(ws.objectives()), "objectives,", len(ws.threats()), "threats")
```

A row has `uuid`, `type`, `schema`, `name`, `path`, `techniques` (own and inherited), `tactics`, `actors` and `platforms`. It also has `tlp`, `author`, `created` and `modified`.

For a rule's full content as a typed object, use the [models](./models.md).

## Read the catalogue and coverage

`info`, `catalog` and `coverage` return the data of `opentide info`, `info catalog` and `info coverage`:

```python
from opentide import Workspace

ws = Workspace.open(".")
info = ws.info()
print(f"{info['counts']['rules']} rules, {info['load_errors']} load errors")
catalogue = ws.catalog()
print(len(catalogue["objects"]), "objects,", len(catalogue["edges"]), "edges")
coverage = ws.coverage("T1555.006")
print(f"{coverage['count']} rules cover {coverage['technique']}")
```

`info()["platforms"]` names the environment variables each tenant reads and whether each is set. It never shows their values. Pass `environment={...}` to look them up there instead.

## Read a Sysdig tenant's snapshot

[`opentide sync sysdig`](../cli/sync.md) saves what a Sysdig tenant holds. Read it back like this:

```python
from opentide import Workspace

ws = Workspace.open(".")
for tenant in ws.sysdig_tenants():
    snapshot = ws.sysdig_snapshot(tenant)
    # removed since sysdig_tenants() listed it
    if snapshot is None:
        continue
    custom = [policy for policy in snapshot["policies"] if not policy["managed"]]
    print(f"{tenant}: {len(custom)} custom policies, {len(snapshot['rules'])} rule names")
```

`sysdig_snapshot` returns `None` for a tenant without one. A file that the sync did not write raises `sysdig_snapshot_invalid`.

<details>
<summary>What a snapshot holds</summary>

| Key | Content |
|-----|---------|
| `meta` | `tenant`, `url`, `taken`. The `url` never carries a user, password, query or fragment |
| `policies` | `id`, `name`, `type`, `managed`, `enabled` |
| `rules` | Per rule name: `ids`, `tunings`, `source` |
| `macros` | `name`, `condition` |
| `lists` | `name`, `items` |

</details>

## Plan a deploy

`deploy_plan` is `opentide deploy --dry-run`. Nothing is sent or written.

```python
from opentide import Workspace

ws = Workspace.open(".")
plan = ws.deploy_plan(strategies=["PREVIEW"])
print(plan.ok, plan.document["strategies"], list(plan.document["plan"]))
print(plan.summary)
```

| Option | What it does |
|--------|--------------|
| `strategies` | `PREVIEW`, `RELEASE` or both. Default: `RELEASE` |
| `uuids`, `files` | Plan these rules only. Without them, every rule file |
| `platform` | One platform. An unknown name raises `usage_invalid_choice` |
| `keep_deprecated` | `True` includes rules to disable or delete, `False` leaves them out |
| `environment` | Where tenants' `$NAME` credentials are looked up. Default: the process's |

- `document` is the `result` of `deploy --dry-run --json`. Each rule's `api_request` is [what a real run would send](../cli/deploy-results.md#payloads).
- `summary` holds the counts, and `ok` says whether the dry run completed.
- `document["warnings"]` lists what would stop a real run, such as an unset variable.

## Run a command

`run_json(argv)` runs any `opentide` command in your process and returns its `--json` document:

```python
from opentide import Workspace, run_json

tree = run_json(["commands"])
tree["program"]  # "opentide"

ws = Workspace.open(".")
docs = ws.run_json(["generate", "docs"])
print(docs["ok"], docs["command"])
```

- A command that fails still returns its document, with `ok` false and `failure["code"]`.
- It reads the process's environment and working directory, and writes nothing to its output streams.
- `ws.run_json` adds `--repo` for the workspace.

A real deploy goes this way too: `["deploy", "--strategy", "RELEASE", "--all"]`. The [CLI reference](../cli/index.md) lists every command.

## Tenant operations

A `Connection` talks to one tenant (one instance of a platform). It runs queries, checks them live, [backtests rules](./backtest.md) and deploys one rule.

### Configure a tenant

`ws.tenants(platform)` returns the tenants your workspace configures, in file order:

```toml title=".opentide/configurations/platforms/sentinel_one.toml"
[[tenants]]
name = "soc"
[tenants.setup]
url = "$S1_URL"
api_token = "$S1_API_TOKEN"
account_id = 42
```

A platform with no tenants gives an empty list. A platform name that is neither built in nor a plugin's raises `usage_invalid_choice`.

You can also write one in code: `TenantConfig("sentinel_one", "soc", {"url": ..., "api_token": "$S1_API_TOKEN"})`.

### Connect and run a query

`Connection.open(tenant)` reads the tenant's credentials and settings. It sends nothing. An unset `$NAME` raises `credential_unset`, naming the variable.

`query` and `validate_query` are `async`, and one connection serves many at once:

```python
import asyncio

from opentide import Connection, Workspace

ws = Workspace.open(".")
tenant = ws.tenants("sentinel_one")[0]
tenant.name  # "soc"
connection = Connection.open(tenant)
connection.capabilities.live_validation  # True


async def hunt():
    check, found = await asyncio.gather(
        connection.validate_query("event.type = 'Process Creation'"),
        connection.query("event.type = 'Process Creation'", limit=10),
    )
    print(check.errors, found.columns, found.truncated)
    return found.rows


rows = asyncio.run(hunt())
len(rows)  # 2
```

`query` returns a `QueryResult`: `columns`, `rows`, `truncated`, `partial`, `warnings`, `vendor_query_id`, `sent` and `language`. It saves nothing on the tenant.

| Option | What it does |
|--------|--------------|
| `start`, `end` | The window. Default: the 24 hours before now |
| `limit` | Most rows returned: 1 to 5000, default 100 |
| `language` | Such as `kql`, `esql` or `s1ql`. Empty takes the platform's first |
| `index` | Elastic indices, a HarfangLab telemetry source or a CrowdStrike repository |
| `timeout` | Seconds a long-running (asynchronous) search may run. Default 120 |

`start` and `end` take datetimes (one without a time zone is UTC) or strings such as `"2026-11-12T09:00:00Z"`. Anything else raises `usage_invalid_value`.

`validate_query` takes the same options. It searches for one row over the last minute and returns a `LiveCheck`. Its `errors` say why an accepted query still fails validation, such as a column Defender requires.

### Deploy one rule

`deploy(rule_id, operation, body)` creates, updates, disables or deletes one rule:

```python
outcome = asyncio.run(connection.deploy("1900000000000000001", "delete"))
outcome.operation  # "delete"
```

- `body` is the request that `opentide deploy` compiles for this tenant, sent as its bytes.
- A delete takes no body. The other operations raise `usage_invalid_value` without one. An empty body is sent as it is.
- The `DeployOutcome` has the platform's rule identifier, `warnings` and `events`.

`rule_id` and `body` differ per platform. Read [deploy one rule, per platform](./platforms.md#deploy-one-rule-per-platform) before you use it. For a whole deploy run, use `ws.run_json(["deploy", ...])`.

### When a tenant cannot or will not

A platform that cannot do an operation raises `operation_unsupported`. CrowdStrike, Sysdig and Bitdefender cannot check a query live, and Sysdig runs no queries.

A tenant that refuses a query raises `tenant_refused`, with the vendor's words in `detail`:

```python
from opentide import OpentideError

try:
    asyncio.run(connection.query("event.type = 'Process Creation' | syntax"))
except OpentideError as error:
    print(error.code, error.detail)  # tenant_refused Syntax error at 3
```

### Stop an operation

- Cancel the `asyncio` task that awaits it. A search is also stopped on the tenant where the API allows it (CrowdStrike).
- Or call `connection.canceller().cancel()` from a signal handler or another thread. The running operation and every later one raise `interrupted`.

### TLS, proxies and timeouts

Each connection uses its tenant's own TLS, CA bundle, proxy and timeout settings. `Connection.open` takes these options:

| Option | What it does |
|--------|--------------|
| `environment` | Replaces the process's environment for credentials, CA bundles and proxies |
| `proxy` | A proxy URL, used before the environment's |
| `timeout` | Seconds the tenant may take to answer a read, in a query or live check. Default 120 |

A deploy waits as long as `opentide deploy` does.

<details>
<summary>Certificates and Google SecOps credentials</summary>

TLS trusts the system's certificate store. The process's `SSL_CERT_FILE` and `SSL_CERT_DIR` replace it, read once per process whatever `environment` says. CA bundles that `environment` names (`SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`) are added.

With `environment`, Google SecOps's Application Default Credentials are read from it too: `GOOGLE_APPLICATION_CREDENTIALS`, gcloud's well-known file (`CLOUDSDK_CONFIG`, else under `HOME`) and `GCE_METADATA_HOST`. An `environment` that names none of them leaves only the metadata server.

</details>

## Errors

A call that cannot run raises `OpentideError`. Match on `error.code`, which is stable, not on the message.

```python
from opentide import OpentideError, run_json

try:
    run_json(["--version"])
except OpentideError as error:
    print(error.code)  # no_json_document
```

Findings about your workspace are not errors. They are in the report.

### Codes

| Code | When |
|------|------|
| `configuration_invalid`, `config_parse` and the like | A configuration file fails its check |
| `io_error` | A file cannot be read or written |
| `usage_invalid_choice`, `usage_invalid_value` | An option or value the command line would refuse |
| `no_json_document` | The command `run_json` ran writes no document, such as `--version` |

Tenant operations add these:

| Group | Codes |
|-------|-------|
| Cannot reach or log in | `tenant_unreachable`, `tenant_timeout`, `tenant_gateway`, `authentication_failed` |
| Bad setup | `tenant_setup_invalid`, `credential_unset` |
| The query or answer | `tenant_refused`, `tenant_answer_invalid`, `query_timed_out`, `query_inconclusive` |
| Not run | `operation_unsupported`, `interrupted`, `connector_crashed`, `runtime_unavailable` |

`query_inconclusive` means a 5xx, or a 408 or 429 that the retries did not clear.

If the compiled core does not load, the first call raises `opentide.analysis.EngineUnavailableError`. Fix it with `pip install --force-reinstall opentide`.

### When a deploy fails

A failed deploy always raises. The error says what it stops:

| Field | Content |
|-------|---------|
| `scope` | `"rule"`: only this rule failed. `"tenant"`: the tenant cannot take any rule |
| `status` | The HTTP status, when the tenant gave one |
| `detail` | The vendor's own words, when the tenant gave a reason |
| `fields` | `platform`, `tenant`, `address` and `detail`, in that order |
| `partial` | What was done before the failure, or `None` |
| `more_failures` | Further failures of the same rule, each an `OpentideError` |

<Callout type="warn" title="Record the id in partial">
`partial.remote_id` is the id of a rule the tenant created and then refused. Record it, or the next run creates a second rule. Only Sysdig, Exabeam, Bitdefender and Google SecOps report it for now.
</Callout>

For any other error, `scope`, `status` and `partial` are `None`, and `fields` and `more_failures` are empty. Errors pickle and copy with every field, so a process pool can pass them back.

<details>
<summary>SentinelOne deploy codes and left-over backtest jobs</summary>

| Code | When |
|------|------|
| `sentinel_one_rule_invalid` | The tenant answered 400 |
| `sentinel_one_unauthorized` | The tenant answered 401 |
| `sentinel_one_rule_not_found` | The tenant answered 404 |
| `sentinel_one_request_failed` | Any other status |
| `deployment_id_invalid` | A stored id is not a number |

A failed backtest can leave a Datadog historical job on the tenant. The error then has `job_may_remain` true and names the jobs in `jobs`. Delete them on the tenant, or they keep running.

</details>

## Asynchronous use

Tenant operations are `async`. Everything else is synchronous.

To validate a large workspace without blocking your event loop, run it in a thread: `await asyncio.to_thread(ws.validate)`.

## Stability

The SDK follows the [Rust SDK's promise](./rust.md#stability). The documents follow the [JSON output](../cli/json-output.md) contract, which only grows.

## Related

- [Deploy one rule, per platform](./platforms.md#deploy-one-rule-per-platform)
- [Backtest a rule](./backtest.md)
- [Query checks](./validation.md)
