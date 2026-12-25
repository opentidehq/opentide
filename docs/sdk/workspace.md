---
title: Workspace
description: opentide.Workspace — open a Tide workspace once, then validate and lint it, list its objects, read its catalogue and coverage, plan a deploy, run any command for its JSON document, and query, check and deploy on its tenants with async methods.
---

# Workspace

`opentide.Workspace` is a Tide workspace: its configuration, resolved once, and every object file, read and parsed once into one index. Opening is the expensive step; each method then reads the index, so keep the `Workspace` and call as many methods on it as you need. Every `Workspace` method runs synchronously and releases the GIL while it runs, so threads can share one `Workspace`. The operations on a tenant, which wait on the network, are `async` methods of a [`Connection`](#tenant-operations).

## Open a workspace

`Workspace.open` takes the repository's folder (the one with `.opentide/` and `objects/`), or a folder inside it. A path that is not a folder raises `usage_invalid_value`, as the command line's `--repo` refuses it. `cwd` is the folder paths in findings are shown from; by default, the workspace's own.

```python
from opentide import Workspace

ws = Workspace.open(".")
print(ws.root, ws.info()["counts"])
```

`Workspace.from_files` opens a workspace held in memory, for an editor's buffers or a test: each key is a path relative to the root, each value the file's text. Nothing is read from or written to the disk.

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

`validate` runs every check of `opentide validate` and returns a `Validation`: `checks`, `report` and `summary` as `validate --json` writes them, with `failed`, `warned` and the command's `exit_code`. Each finding of `report["issues"]` and `report["warnings"]` has its `code`, `severity`, `path`, 1-based `line` and `column`, `field_path`, `suggestion` and `fix`.

The options are the command's flags: `check` (one check), `files`, `uuids`, `types`, `strict` and `queries` (`"error"`, `"warn"` or `"off"`).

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

## Lint

`lint` runs `opentide lint` (the checks `lint.toml` enables, or those you name in `checks`) without `--fix`: its `findings` and `summary` are those of `lint --json`, with the `status` (`completed`, `issues` or `failed`), the `message` and the `exit_code`. `files` narrows it to those object files (`--file`), and `strict=True` fails it on a warning too (`--strict`).

```python
from opentide import Workspace

ws = Workspace.open(".")
report = ws.lint(checks=["filenames", "metadata"])
for finding in report.findings:
    print(finding["code"], finding["path"])
print(report.status, report.exit_code)
```

## List the objects

`rules`, `objectives` and `threats` return their rows of the catalogue, in the order the index met them: `uuid`, `type`, `schema`, `name`, `path`, `techniques` (own and inherited), `tactics`, `actors`, `platforms`, and the metadata (`tlp`, `author`, `created`, `modified`).

```python
from opentide import Workspace

ws = Workspace.open(".")
for rule in ws.rules():
    print(rule["uuid"], rule["name"], rule["techniques"]["own"], [p["id"] for p in rule["platforms"]])
print(len(ws.objectives()), "objectives,", len(ws.threats()), "threats")
```

For a rule's full YAML as a typed object, read it with the [models](./models.md): `DetectionRule.model_validate(...)`.

## Read the catalogue and coverage

`info`, `catalog` and `coverage` return the data of `opentide info`, `info catalog` and `info coverage`.

```python
from opentide import Workspace

ws = Workspace.open(".")
info = ws.info()
print(f"{info['counts']['rules']} rules, {info['load_errors']} load errors")
catalogue = ws.catalog()
print(len(catalogue["objects"]), "objects,", len(catalogue["edges"]), "edges")
coverage = ws.coverage("T1059")
print(f"{coverage['count']} rules cover {coverage['technique']}")
```

A tenant in `info()["platforms"]` names the environment variables it reads and whether each is set in this process, never their values; `info(environment={...})` looks them up in that environment instead, as `Connection.open` takes one.

## Read a Sysdig tenant's snapshot

`sysdig_tenants` lists the tenants that [`opentide sync sysdig`](../cli/sync.md) wrote a snapshot of (the folders that hold a `meta.json`), and `sysdig_snapshot` returns one, as the sync wrote it (sysdig-1.1): `meta` (`tenant`, `url`, `taken`; `url` without a user, password, query or fragment, even in a `meta.json` that has them), `policies` (`id`, `name`, `type`, `managed`, `enabled`), `rules` (per name: `ids`, `tunings`, `source`), `macros` (`name`, `condition`) and `lists` (`name`, `items`). It is `None` for a tenant without one. A file that is not what a sync writes raises `OpentideError` `sysdig_snapshot_invalid`.

```python
from opentide import Workspace

ws = Workspace.open(".")
for tenant in ws.sysdig_tenants():
    snapshot = ws.sysdig_snapshot(tenant)
    if snapshot is None:  # removed since sysdig_tenants() listed it
        continue
    custom = [policy for policy in snapshot["policies"] if not policy["managed"]]
    print(f"{tenant}: {len(custom)} custom policies, {len(snapshot['rules'])} rule names")
```

## Plan a deploy

`deploy_plan` is `opentide deploy --dry-run`: the rules the strategies select (`RELEASE` when you name none), the tenants each reaches and the requests a real run would send (each rule's `api_request`, as [`deploy --dry-run`](../cli/deploy-results.md#payloads) shows it). Nothing is sent and nothing is written. Without `uuids` or `files` it plans every rule file (`--all`); `platform` plans for one platform (a name that is neither a built-in platform nor a loaded plugin's raises `usage_invalid_choice`), and `keep_deprecated` is `--keep-deprecated` (`True`) or `--drop-deprecated` (`False`). `environment` is where the tenants' `$NAME` credentials are looked up to say which are unset, as `Connection.open` takes one; without it, the process's.

```python
from opentide import Workspace

ws = Workspace.open(".")
plan = ws.deploy_plan(strategies=["PREVIEW"])
print(plan.ok, plan.document["strategies"], list(plan.document["plan"]))
print(plan.summary)
```

`document` is the `result` of `deploy --dry-run --json`; `summary` its counts; `ok` whether the dry run completed. What would stop a real run (a platform without tenants, an unset variable) is in `document["warnings"]`.

## Run a command

`run_json(argv)` runs one `opentide` command in this process and returns its `--json` document: the envelope (`ok`, `command`, `failure`, and the result's keys) or, for `commands`, the command tree. A command that fails still returns its document, with `ok` false and `failure["code"]`. It reads the process's environment and working directory as the command line does, and writes nothing to the process's streams. `Workspace.run_json` runs it on the workspace (`--repo <root>`).

```python
from opentide import Workspace, run_json

tree = run_json(["commands"])
tree["program"]  # "opentide"

ws = Workspace.open(".")
docs = ws.run_json(["generate", "docs"])
print(docs["ok"], docs["command"])
```

Every command is reachable this way, the deploy itself included (`["deploy", "--strategy", "RELEASE", "--all"]`). The [CLI reference](../cli/index.md) lists them, and [JSON output](../cli/json-output.md) their documents.

## Errors

A call that cannot run raises `opentide.OpentideError`, whose `code` is stable: `configuration_invalid` or the configuration check's own code (`config_parse`, ...), `io_error`, `usage_invalid_choice` for an option the command line would refuse, `usage_invalid_value` for a value it would refuse, `no_json_document` when `run_json`'s command writes no document (`--version`), and the [tenant operations](#tenant-operations)' codes. Match on the code, not the message; `detail` holds the vendor's own words when a tenant gave a reason. A failed deploy always raises, never returns an outcome, and its error also says what it stops: `scope` is `"rule"` (the tenant refused or could not take this rule; its other rules can deploy) or `"tenant"` (the tenant cannot take any rule: unreachable, refused credentials), `status` is the HTTP status the tenant answered with when it gave one, and `fields` locates the failure (`platform`, `tenant`, `address`, `detail`, in order). `partial` is what the deploy did before failing, when you must keep it: a `DeployOutcome` whose `remote_id` is the id the tenant gave the rule (a rule created, then refused; record it), with the warnings and events raised first, or `None` (only Sysdig's, Exabeam's, Bitdefender's and Google SecOps's for now). SentinelOne's refusals have codes of their own: `sentinel_one_rule_invalid` (400), `sentinel_one_unauthorized` (401, the tenant's), `sentinel_one_rule_not_found` (404), `sentinel_one_request_failed` (any other status), and `deployment_id_invalid` for a stored id that is not a number. `more_failures` lists the rule's further failures, in order, each an `OpentideError` of the same scope, when the deploy failed more than once (a Google SecOps rule whose text and then its deployment could not be written). Any other error's `scope`, `status` and `partial` are `None` and its `fields` and `more_failures` empty. An `OpentideError` pickles and copies with every field, so a process pool hands it back to its caller whole. A failed backtest that left a Datadog historical job on the tenant names it: `jobs` lists the job names and `job_may_remain` is true (delete them on the tenant, or they run on); any other error's `jobs` is empty. Findings about the workspace are not errors: they are in the report.

```python
from opentide import OpentideError, run_json

try:
    run_json(["--version"])
except OpentideError as error:
    print(error.code)  # no_json_document
```

When the compiled core does not load (a damaged install), the first call raises `opentide.analysis.EngineUnavailableError`; reinstall with `pip install --force-reinstall opentide`.

## Tenant operations

A `Connection` is one tenant's client: it runs a query (`opentide query`), checks a query live (`opentide validate query --live`) and deploys one compiled rule, through the same platform connectors as the command line. `Workspace.tenants(platform)` returns the tenants the workspace configures, in file order, each a `TenantConfig` (none for a platform it configures no tenant for; a name that is neither a built-in platform nor a loaded plugin's raises `usage_invalid_choice`):

```toml
# .opentide/configurations/platforms/sentinel_one.toml
[[tenants]]
name = "soc"
[tenants.setup]
url = "$S1_URL"
api_token = "$S1_API_TOKEN"
account_id = 42
```

`Connection.open(tenant)` resolves the tenant's `$NAME` credentials (an unset one raises `credential_unset`, naming the variable) and builds its client from that tenant's own settings: TLS, CA bundle, proxy, timeout. It sends nothing. TLS roots are the system's store, which the process's `SSL_CERT_FILE` and `SSL_CERT_DIR` replace (read once per process, whatever `environment` says), plus the CA bundles `environment` names (`SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`). `environment` replaces the process's environment for the credentials (Google SecOps's Application Default Credentials too: `GOOGLE_APPLICATION_CREDENTIALS`, gcloud's well-known file (`CLOUDSDK_CONFIG`, else under `HOME`), `GCE_METADATA_HOST`; an `environment` that names none of them leaves Google SecOps the metadata server), CA bundles and proxies, `proxy` comes before the environment's, and `timeout` is how long, in seconds, the tenant may take to answer a read in a query or a live check (a deploy waits as long as `opentide deploy` does). `capabilities` says what the platform's connector can do. A tenant can also be configured in code: `TenantConfig("sentinel_one", "soc", {"url": ..., "api_token": "$S1_API_TOKEN"})`.

`query`, `validate_query` and `deploy` are `async`. Each runs on the Rust core's tokio runtime, started on the first operation, without the GIL while the `asyncio` event loop awaits it, so one connection serves many operations at once:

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

`query` searches the 24 hours before now unless given `start` and `end` (datetimes, a naive one taken as UTC, or RFC 3339 strings such as `"2026-11-12T09:00:00Z"`; anything else raises `usage_invalid_value`), returns at most `limit` rows (100 by default, 1 to 5000 as `opentide query --limit` takes it) as a `QueryResult` (`columns`, `rows`, `truncated`, `partial`, `warnings`, `vendor_query_id`, `sent`, `language`) and saves nothing on the tenant. `language` is the query's (`kql`, `esql`, `s1ql`; empty takes the platform's first), `index` the Elastic indices, the HarfangLab telemetry source or the CrowdStrike repository, and `timeout` how long, in seconds, an asynchronous search may run. `validate_query` takes the same options and searches for one row over the minute before now; it returns a `LiveCheck` for a query the tenant accepts, whose `errors` are why validation still fails it (Defender's required columns).

`deploy(rule_id, operation, body)` creates, updates, disables or deletes one rule on the tenant, sending `body` (the request `opentide deploy` compiles for this tenant) as its bytes, and returns a `DeployOutcome` with the platform's identifier of the rule and the deploy's `warnings`. `rule_id` is the rule's identifier on the platform, which a deploy keeps in its deployment state (on Microsoft Defender, which keeps none, the rule's uuid or `opentide-<uuid>`: either addresses `opentide-<uuid>`); a deletion takes no body (`deploy(rule_id, "delete")`), and the other operations raise `usage_invalid_value` without one (`None`; an empty body is sent as it is). Sysdig adds a rule to its runtime policies, and takes a disabled or deleted rule out of them: `deploy(..., policies=...)`, Sysdig policy ids as integers or decimal text (pass the plan entry's `policies`, which a block that names its own carries), else the tenant setup's `[tenants.setup.policies]` for the policy type of the rule's source, as `opentide deploy` chooses them. A policy name, the sysdig-1.0 form, fails the rule with `sysdig_policy_id` before any write. A Google SecOps payload from `deploy_plan` carries, beside the rule's `text`, the `run_state` of its status strategy (a PREVIEW rule deploys without alerting), its `run_frequency` and its `sections`, which the deploy sends; a body with the text alone deploys under RELEASE's run state, and a `disable` always disables. Graylog bodies from `deploy_plan` are compiled for Graylog 7.2, and every one carries `tags` (opentide always tags its definitions), which only 7.2 takes. The tenant's version is read first: below 6.3 it is refused; below 7.2, a create, update or disable is refused before any write with the code `graylog_field_unsupported_version`, so through the SDK such a tenant takes deletions only, and `opentide deploy`, which compiles for the tenant's version, deploys the rest. A body that fits is sent in the shape the version takes. A HarfangLab body names the rule's kind, `{"kind": "Sigma" or "YARA", "rule": <the compiled rule>}`, and a delete's names the kind alone (`{"kind": "YARA"}`; an empty one fails): a tenant takes both kinds, and the kind, the rule block's `sigma` or `yara` key, picks the endpoint. A body that names no kind fails the rule with `harfanglab_request_invalid` before any call. `deploy_plan` shows a rule on Microsoft Defender, SentinelOne, CrowdStrike, HarfangLab, Splunk or Carbon Black Cloud as the requests a deploy sends to the plan entry's `tenant`, each `{"method", "url", "body"}`, with placeholders for values known only at send time ([deploy](../cli/deploy-results.md#payloads)): for Microsoft Defender, SentinelOne and CrowdStrike, the body `deploy` takes is the first request's `body`, and for HarfangLab it is `{"kind": ..., "rule": <the first request's body>}`. Splunk's body is the saved search's settings and `search`, under `rule_id`, its name, and Carbon Black's the report's fields (`uuid`, `name`, `description`, `query`, `tags`, `severity`, `watchlist`, `report`): for these two the plan shows what the tenant receives, which `deploy` builds from that body. When a Splunk body's `description` ends with the line `opentide rule <uuid>`, as the one `opentide deploy` compiles does, the write is followed by one listing of the tenant app's saved searches and a delete of each other one that `nobody`, or the user the token signs in as, owns, and whose description ends with the same line, the copies an earlier name of the rule left, each reported by the warning `splunk_renamed_search_deleted` (not raised; its message the old name). A delete does the same after it when its body is `{"description": ...}`, and leaves the named saved search, with the warning `splunk_saved_search_not_the_rules`, when that one's description names another rule or none; a write whose `description` names the rule fails with `splunk_saved_search_name_taken` when the named saved search's description names no rule, since a person made it; it deletes the named saved search alone without a body. A listing or delete that fails fails the rule with `splunk_renamed_search_not_deleted`; neither the listing nor those deletes are in the plan, since only the tenant knows its saved searches. An Elastic body is `{"payload": <the Kibana rule>, "block": <the rule's elastic block>}`, as `opentide deploy` sends it and `deploy_plan` holds it, compiled for the entry's `tenant` (the first Elastic tenant the plan reaches) as `opentide deploy` compiles it, with that tenant's modifiers and `setup`, so another tenant with other modifiers, `tags`, `index` or `suppression` gets another Kibana rule: the rule is checked against Elasticsearch (the block's sources, else the tenant's `index`), then created, replaced or, when its type changes, created again, so `create` and `update` do the same, and `disable` writes it disabled; the Kibana rule's `rule_id` must be the request's, else the rule fails and nothing is sent; a bare Kibana rule deploys without those checks, which read the block, and says so with the warning `elastic_checks_skipped` (not raised). A tenant whose Graylog version does not revoke access tokens reliably adds the outcome's `graylog_version_vulnerable` warning: `DeployOutcome.warnings` lists what a deploy raised without failing, each a `DeployWarning` with the `code` `opentide deploy` logs and a `message`, such as a rule created again because the tenant lost it, and `raised`, whether it raises the run's warnings (`False` for Splunk's `splunk_alert_deleted`, which only says what was done). `DeployOutcome.events` lists what the deploy did, each a `DeployEvent` with its `name` and `fields`, as `opentide deploy` logs them at info level; it is empty for now on every platform but Bitdefender (`bitdefender_rule_created`, with the new `rule_id`, and `bitdefender_rule_deleted`), Sysdig (`sysdig_rule_created`, with the new `rule_id`), Exabeam (`exabeam_rule_created`, `_updated`, `_disabled`, `_deleted`, with the `rule_id`), Graylog (`graylog_definition_created`, `_updated`, `_deleted`, with the `definition_id`) Google SecOps (`google_secops_rule_created`, with the new `rule_id`) and Elastic (`elastic_rule_created`, `_updated`, `_recreated`, `_deleted`, with the `rule_id`). A whole deploy run, with its plan, deployment state and retirements, is `ws.run_json(["deploy", ...])`.

```python
outcome = asyncio.run(connection.deploy("1900000000000000001", "delete"))
outcome.operation  # "delete"
```

Cancelling the task that awaits an operation stops it, and a search it stops waiting for is stopped on the tenant where the API allows it (CrowdStrike). `connection.canceller()` returns a `Canceller` that stops the connection's operations from elsewhere, a signal handler or another thread: the running one, and every later one, raises `interrupted`.

A platform that cannot do an operation raises `operation_unsupported`, never a faked result: CrowdStrike, Sysdig and Bitdefender cannot check a query live, and Sysdig runs no queries. A tenant that refuses a query raises `tenant_refused`, with the vendor's words in `detail`:

```python
from opentide import OpentideError

try:
    asyncio.run(connection.query("event.type = 'Process Creation' | syntax"))
except OpentideError as error:
    print(error.code, error.detail)  # tenant_refused Syntax error at 3
```

The other codes are `tenant_unreachable`, `tenant_timeout`, `query_timed_out`, `query_inconclusive`, `authentication_failed`, `tenant_gateway`, `tenant_answer_invalid`, `tenant_setup_invalid`, `credential_unset`, `connector_crashed`, `interrupted` and `runtime_unavailable`; [the Rust SDK](./rust.md#query-check-and-deploy-on-tenants) has the same operations.

## Asynchronous use

The tenant operations are `async`; every other method is synchronous and releases the GIL while it runs. An `asyncio` application that validates a large workspace without blocking its event loop runs the call in a thread, which the released GIL makes cheap: `await asyncio.to_thread(ws.validate)`.

## Stability

The SDK follows the [Rust SDK](./rust.md#stability)'s promise: the documents follow the command line's JSON contract ([JSON output](../cli/json-output.md)), which only grows.
