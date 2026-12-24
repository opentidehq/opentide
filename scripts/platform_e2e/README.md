# Platform lifecycle E2E (nightly)

Drives the real `opentide` binary through a rule's whole life against a tenant, and then through
what goes wrong around it, for the three platforms the project runs itself: **Elastic**, **Splunk**
and **Graylog**, each in a container (Elastic 8.19 and 9.5, Splunk 9.4 and 10.6, Graylog 6.3 and
7.2). It is the nightly end-to-end tier (issue #735). A target is one module that brings a tenant up
and answers a handful of questions about it; the shared steps (`lifecycle.py` and the
`scenarios_*.py` mixins) know no vendor. There is no stand-in tenant (the cassettes test the
connectors), no Falco (Sysdig's engine) and no real SaaS tenant: nothing here needs a secret.

Stdlib only, Python 3.12+, no virtual environment: run it as `python3 -I`, like the engine's
oracles (`scripts/engine/oracles/`).

```bash
# a debug build of the binary (the console script of crates/opentide-cli)
export OPENTIDE_BIN=/path/to/target/debug/opentide-cli

python3 -I scripts/platform_e2e/run.py --list
E2E_START_CONTAINERS=1 python3 -I scripts/platform_e2e/run.py --target elastic-9.5   # Docker
E2E_START_CONTAINERS=1 python3 -I scripts/platform_e2e/run.py --target graylog-7.2 \
    --bulk-rules 200 --cycles 3 --report e2e.json
python3 -I scripts/platform_e2e/run.py --target graylog-7.2 --step proxy        # one step
python3 -I scripts/platform_e2e/report.py --reports . --summary summary.md        # the tables

python3 -I -m unittest discover -s scripts/platform_e2e/tests   # the harness's own tests
```

| Option / variable | Meaning |
|---|---|
| `--target NAME` | A target or a group to run ([Groups](#groups)); repeatable; `all` runs every registered target. `--list` shows them, their groups and whether each can run here. |
| `--rules N` | Rules of the main lifecycle (default 6, at least 5: each step's role needs its own rule). |
| `--bulk-rules N` / `E2E_BULK_RULES` | Rules of the stress run (default 60: over `max_changed_rules`, 50; the nightly runs 200). |
| `--cycles N` / `E2E_CYCLES` | Rounds of the `cycles` step (default 3; 0 skips it). |
| `--step NAME` | Run only this step and the steps it needs (repeatable), to debug one. The others are `skipped`. |
| `--report FILE` | The JSON report ([The report](#the-report)). A summary is printed on stdout either way. |
| `--keep-workspace` | Keep each run's temporary repositories (the path is in the log). |
| `OPENTIDE_BIN` | The binary under test (else `opentide` on `PATH`). Never built by the harness. |
| `OPENTIDE_E2E_REQUIRED=1` | A target whose prerequisites are missing fails the run (the workflow sets it); otherwise it is reported `skipped`. |
| `E2E_START_CONTAINERS=1`, `E2E_CONTAINER_PREFIX`, `E2E_<PRODUCT>_PORT` | See [Container targets](#container-targets). |

Exit status: `0` every step of every target passed, was skipped or is a listed known failure; `1` a
step failed, a listed known failure passed (its entry is stale), a target could not be attached, or
(under `OPENTIDE_E2E_REQUIRED=1`) a target was skipped; `2` usage.

## The lifecycle

`lifecycle.py` runs the steps of `PLAN` in order. The main steps work on one git-initialised
temporary workspace (`.opentide/configurations/platforms/<platform>.toml`, `deployment.toml`, rules
in `objects/rules/<uuid>.yaml`; every change is committed, because `deploy` without `--all` reads the
files of the last commit). The scenario steps each take a **scratch workspace of their own**
(`Lifecycle.scenario(tag, toml=None, rules=N)`), name their rules under a sub-prefix of the run's
(`<prefix>-<tag>`) and delete them from the tenant before they end, asserting the count is back to 0.
A step whose capability the session lacks, or whose predecessor failed, is `skipped` with the
reason, never faked. Assertions are on the `--json` fields (`results[].action`, `changes[]`,
`findings[].state`, `failure.code`, exit codes, the deployment state) and on the tenant's own answer
(`Session.read`, `Session.count`), never on wording.

| Step | Capability | What it proves |
|---|---|---|
| `validate` | | `validate --platform P` offline passes on N generated rules |
| `validate_query_live` | `live_validate` | `validate query --live` reaches the tenant |
| `review` | | `deploy --dry-run` plans N creations and sends nothing (the tenant holds none) |
| `deploy` | | N rules created; every result row `deployed`, ids recorded in the deployment state |
| `confirm` | | an independent read of each rule matches what was sent (name, query, enabled, the state's vendor id) |
| `confirm_drift` | `drift` | `drift` reports every rule `in_sync` |
| `idempotence` | | redeploy creates nothing, keeps the ids; with `unchanged` it reports `unchanged` |
| `update` | | query and severity changed in a third of the rules; deployed as `update`, the tenant shows the new query |
| `update_drift` | `drift` | in sync after the update |
| `drift_detect` | `drift`, `drift_fix` | a rule edited on the tenant is `drifted` (exit 1, `drift_found`) |
| `drift_fix` | `drift_fix` | `drift fix --to tenant --yes` applies, drift is in sync again |
| `drift_missing` | `drift`, `tamper_delete` | a rule deleted on the tenant is `missing`; with `recreates_lost` the fix recreates it, without it `drift fix` fails the rule without duplicating it and the lifecycle recovers by hand |
| *extra steps* | per step | the target's own ([Extra steps](#extra-steps)) |
| `drift_reports` | `drift` | `drift --format markdown` and `--format json` with `--output` write files consistent with `--json`; `--allow-drift` exits 0 with drift present; `--kind rule` narrows; `--tenant <unknown>` is a usage error (exit 2, `usage_invalid_value`) |
| `cycles` | | `--cycles` rounds of update, redeploy, drift on the main rules: each round one update per rule, the tenant shows the round's query, drift in sync, no duplicate, the ids stay; the seconds of each round are recorded |
| `doctor_live` | `doctor_live` | `doctor --live` reports connectivity `pass`; with wrong credentials it fails cleanly (`doctor_checks_failed`, the connectivity check `fail`) |
| `wrong_credentials` | `wrong_credentials` | every variable of `Session.credential_env` changed: deploy exits 1 with `failure.code` `authentication_failed` naming the tenant, rows `not_attempted` or `failed`, the HTTP status 401 or 403 named, nothing written to the tenant; `validate query --live` is `authentication_failed`; drift is `not_reached`, never a false `in_sync` |
| `tenant_unreachable` | `unreachable` | the tenant on a closed port: `validate query --live` is `tenant_unreachable`, deploy exits 1 with `failure.code` `tenant_unreachable` naming the tenant and nothing written, drift `not_reached`, `doctor --live` fails the connectivity check |
| `partial_failure` | `rejects_bad_rule` | a batch of good rules and one the vendor rejects (`Session.bad_query`): the good ones land on the tenant, the bad one is reported `failed` with its error, the exit code is 1 (`issues_found`), drift shows the bad one `not_deployed` |
| `state_loss` | `state_loss` | the deployment state lost (`git reset --hard HEAD~1`): drift says `not_deployed`; `deploy replay-state <commit>` rebuilds the shards byte for byte and drift is in sync again; the state dropped without replay and a redeploy: what the documentation says (a platform that adopts by marker adopts each rule under its id; another that keeps ids creates a second rule; the others create none) |
| `migrate_state` | `migrate_state` | a rule carrying a vendor id (`rule_id`): `validate` and `deploy` refuse it (`external_id_in_rule`, exit 1, the other rules still deploy); `deploy migrate-state` moves it into the shard (a platform that keeps ids) or reports it `unused` (the others), a second run has nothing left, and a redeploy does not create a duplicate |
| `concurrent_disjoint` | `concurrency` | two `deploy` processes at once on disjoint rules: both exit 0, every rule exactly once |
| `concurrent_same` | `concurrency` | two `deploy` processes at once on the same new rules: no duplicate on the tenant (counted by prefix), and each recorded id is the tenant's |
| `mcp` | `mcp` | `opentide mcp start` over stdio: the tools list, `deploy_rule` (dry run and real), `deployment_status`, `validate_query`, `run_query` against the tenant, matching what the CLI said; no stray byte on stdout |
| `proxy` | `proxy` | deploy, drift, query, `validate query --live` and `doctor --live` through a real Squid container (`--proxy`): the proxy's access log shows the tenant's requests; without `--proxy` the same run cannot find the tenant |
| `query` | `query` | `opentide query` against the tenant returns rows |
| `backtest` | `backtest` | `opentide backtest` reaches the tenant and sends queries (fidelity and status are recorded, not pinned) |
| `disable` | `disable` | status `DISABLED` (strategy `RELEASE`) disables on the tenant (`enabled` false) |
| `disable_drift` | `drift` | drift agrees with the disabled rule |
| `delete` | `delete` | status `REMOVED` deletes on the tenant (`present` false) |
| `delete_drift` | `drift` | drift agrees with the deletion |
| `prune` | `prune` | `deploy --prune` after a rule file was removed retires the rule on the tenant (`retired`) |
| `stress_bulk` | | over `max_changed_rules` a deploy is refused (exit 2, `deploy_bulk_refused`, `--allow-bulk`), nothing is written; with `--allow-bulk` all `--bulk-rules` are created; seconds and rules a second recorded |
| `stress_readback` | | every bulk rule is read back from the tenant (the product's pagination is exercised), the count equals the bulk size, `drift` finds every one in sync |
| `stress_update` | | the bulk rules updated in one `--allow-bulk` deploy, the tenant shows each new query, no duplicate |
| `stress_delete` | `delete` | the bulk rules deleted in one deploy (status `REMOVED`), the tenant holds none |
| `cleanup` | | `Session.cleanup(prefix)` ran in a `finally`; afterwards the count of the run's rules is 0 |

Every `deploy` of every step is also read for its read-back (RFC 0034, `Lifecycle.run`): each result
row it wrote (status `deployed`, action create, update, upsert, disable or delete) must carry
`verified: true`; a row that is `unverified` or `unreadable` fails the step with its `differences` or
`verify_reason`. The step's `details.verification` records how many rules were written and verified.
Dry runs, `--no-verify`, `replay-state` and `migrate-state` are not checked.

Roles in the main rule set: the first third is updated, rule 1 disabled, rule 2 deleted, rule 3
pruned, the last one tampered with. Scenario rules use indexes from 7000, stress rules from 5000.

## The report

`--report` writes `{"schema": "opentide.platform-e2e::1", "bulk_rules", "cycles", "targets": [...]}`.
A target is `{target, status (passed|failed|skipped), reason, prefix, seconds, notes, summary,
steps[]}`; a step is `{name, status, reason, seconds, checks, failures[], commands[], details}`.
`commands[]` holds every `opentide` run of the step (argv, exit code, seconds, stdout and stderr, cut
to 6000 bytes). Every failed check is kept, so one report shows every mismatch of a step.
`details.timings` holds the volume steps' phases (`{label: {seconds, rules, per_second}}`).

`report.py` reads the reports of the jobs and writes two Markdown documents: `--summary FILE`
(appended; the workflow points it at `$GITHUB_STEP_SUMMARY`: per target the step table with seconds,
the slowest steps, the volume and repetition timings, each failure with its checks) and `--markdown
FILE` (the issue's body: the same without the tables of passing steps, cut to fit GitHub's limit).

## Writing a target

One module in `targets/` with a `TARGETS = [YourTarget()]` list; the registry (`targets/__init__.py`)
imports every module, nothing is registered by hand. A target subclasses `harness.Target` and its
`attach` yields a `harness.Session`.

```text
Target.prerequisites() -> str | None
    Why this target cannot run here, or None when it can. Checked before attach: Docker
    missing, a binary absent. A target that cannot run is reported skipped with this text and
    fails the run only when OPENTIDE_E2E_REQUIRED=1.

Target.attach(context: AttachContext) -> ContextManager[Session]
    Bring the tenant up (or attach to one), yield its Session, tear it down on exit. Must clean
    up what it started when the body raises, and must not leave a process behind
    (context.stack unwinds in reverse order).
    AttachContext: workdir (a scratch directory), rules (the --rules count), log(msg), stack.
```

A `Session` is a tenant attached for one run. Everything on it talks to the *tenant*: the checks on
what `opentide` did read the tenant through `read`, which must not go through `opentide`.

```text
Attributes
    platform        the platform id of --platform and configurations.<platform>
    tenant          the tenant's name in platform_toml (default "lab")
    capabilities    the opt-in capabilities the platform has (below)
    lacks           default-on capabilities the platform cannot do (below)
    env             environment variables opentide runs with: the credentials the toml names as
                    $NAME
    platform_toml   text of .opentide/configurations/platforms/<platform>.toml: the platform
                    enabled, one tenant "lab" taking PREVIEW and RELEASE runs, its setup pointing
                    at the tenant. Credentials as $NAME, never as values.
    query_for_test  the text `opentide query` is run with (capability "query")
    bad_query       a query the product refuses on deploy though the offline engine accepts it
                    (capability "rejects_bad_rule"); "" otherwise
    proxy_skips     {"query" | "validate": reason}: a command the `proxy` step must not run through
                    the proxy because of a defect the tier found (the reason names the issue)
    extra_files     path (relative to the workspace root) -> text, written into the workspace

make_rule(prefix, index, revision=0) -> RuleSpec
    The rule number `index` of the run `prefix`, at `revision`. The name starts with `prefix`
    (which is how cleanup finds the run's rules); the query passes the platform's offline
    `queries` check; revision + 1 is "the rule after an update".
render_rule(rule) -> str
    The rule file's YAML (rule::1.0) for `rule`, its platform block at rule.status. The
    scenarios edit this text (a vendor id key in the platform block, `  <platform>:` line).
read(rule) -> Observed
    The rule as the tenant holds it, found by name through the vendor's API (not by an id
    opentide recorded: a rule created twice must show). Observed(present, enabled, query, name,
    severity, vendor_id, raw); fields the vendor does not say stay None and are not compared.
count(prefix) -> int
    How many rules on the tenant have a name starting with prefix (duplicates counted). Must
    page through the whole answer: the stress steps count hundreds.
tamper(rule, mode="edit" | "delete")
cleanup(prefix)
    Delete everything the run made (and every sub-prefix). Always called, in a finally;
    idempotent.

Optional
    credential_env (property)       the variables `wrong_credentials` changes (default: all of env)
    unreachable_toml(port) -> str   platform_toml aimed at 127.0.0.1:port (default: closed_port_toml)
    proxied_toml(host) -> str       platform_toml naming the tenant `host` (default: renamed_host_toml)
    request_log() -> list | None    what the tenant received, for a failed step's report
    extra_steps() -> list[ExtraStep]
    notes() -> dict                 facts for the report (URL, image)
    normalise_query(query)          the query as the tenant holds it (default: trimmed)
    updated(rule) -> RuleSpec       the next revision of a rule (default: make_rule at +1)
```

`closed_port_toml` rewrites every `http(s)://host[:port]` of the toml to `127.0.0.1:<port>` (and a
separate `port = N` line, as Splunk's setup has), and `renamed_host_toml` renames the host:
override `unreachable_toml` or `proxied_toml` only for a setup that names its address another way.

### Capabilities

A step whose capability the session lacks is skipped. Opt-in capabilities are claimed in
`Session.capabilities` only when the tenant does it: a capability that is claimed and fails is a
finding, one that is not claimed is a skipped step.

| Capability | Claim it when |
|---|---|
| `live_validate` | `validate query --live` reaches the tenant (the tenant check is not `supported: false`) |
| `query` / `backtest` | `opentide query` / `opentide backtest` run on the platform (`query_for_test` is set for `query`) |
| `drift` / `drift_fix` | `opentide drift` reads the platform back / `drift fix --to tenant` realigns a rule (needs `tamper`) |
| `disable` / `delete` | a `DISABLEMENT` / `DELETION` status acts on the tenant |
| `prune` | `deploy --prune` retires a rule whose file is gone |
| `unchanged` | a redeploy of a held rule reports `unchanged` (the deploy reads before it writes) |
| `keeps_ids` | the platform assigns ids, recorded in `.opentide/states/deployment/<uuid>.json`; the lifecycle then checks the id is stable across redeploys and equals what the tenant holds, and the state steps expect a lost state to be visible |
| `adopts_by_marker` | a rule with no recorded id is looked up by its opentide marker before a create; the `state_loss` step then expects a deploy without its state to adopt each rule, under its id, and create none |
| `tamper_delete` | `tamper(rule, "delete")` works |
| `recreates_lost` | a deploy creates again a rule the tenant lost; without it the rule fails and the id is dropped by hand |
| `prune_by_diff` | the platform keeps no state (Elastic, Splunk): `deploy --prune` finds a deleted rule file only in the run's diff, so the `prune` step deploys without `--all` |
| `rejects_bad_rule` | the product refuses `bad_query` on deploy (Graylog does: `graylog_query_invalid`; a product that stores any text does not) |

Default-on (every session has them unless `lacks` names them, with a comment saying why):
`doctor_live`, `mcp`, `proxy`, `wrong_credentials`, `unreachable`, `state_loss`, `migrate_state`,
`concurrency`. They need no more than a tenant and its credentials.

`Session.actions` names what `opentide` reports for a rule it creates or updates: `create` and
`update` where the platform reads before it writes, `upsert` in the dry run's plan for Elastic
(whose result rows then say `create` or `update`) and in every row for Splunk. Override the keys
(`plan_create`, `plan_update`, `create`, `update`) that differ.

### Extra steps

`ExtraStep(name, run, needs=("confirm",), capability=None)`: `run(lifecycle)` gets the `Lifecycle`
and uses the same helpers as the shared steps: `run(*args)` (one `--json` run, recorded),
`deploy(*args)`, `drift(*args)`, `expect(cond, message, **detail)` (a failed check fails the step
at its end), `require(...)` (stops it), `note(**details)`, `timed(label, **facts)` (records a
timing), `scenario(tag, rules=N)` (a scratch workspace, cleaned up), `workspace`
(`write_rule`, `commit`, `shard`, `bound_id`, `drop_state`), `session`, `prefix`. An extra step
runs after the shared drift steps, with the main rules deployed; it must leave only rules named
with the run's prefix.

### Helpers

* `http_call(method, url, body, headers)` is a urllib client that never uses a proxy: the
  independent reads use it.
* `mcp_client.McpClient` speaks newline-delimited JSON-RPC to `opentide mcp start` over its pipes.
* `proxy.running(...)` starts the pinned Squid container (`proxy.py`).

## Targets today

| Target | Tenant | Extra steps |
|---|---|---|
| `elastic-8.19`, `elastic-9.5` | Elasticsearch and Kibana in containers (`containers/elastic`), Kibana KQL rules in the space `e2e` | `elastic_rule_types` (an ES\|QL and an EQL rule: created as their type, in sync, deleted), `live_rejects_bad_query` |
| `splunk-9.4`, `splunk-10.6` | Splunk Enterprise in a container (`containers/splunk`), saved searches of the `search` app | `live_rejects_bad_query` |
| `graylog-6.3`, `graylog-7.2` | Graylog, OpenSearch and MongoDB in containers (`containers/graylog`), Filter & Aggregation event definitions on the stream `sysmon` | `graylog_aggregation` (group by, a count condition and a notification), `live_rejects_bad_query` |

## Groups

`run.py --target <group>` runs every member; the workflow names its jobs' targets this way. A
target is in a group when its `groups` attribute names it (`containers` and the product,
`elastic`, `splunk`, `graylog`); nothing else is registered (`targets/__init__.py`). `plan.py` is
the same expansion for the workflow.

## Known failures

A defect this tier finds in the product is not fixed here, and must not make every night red. The
target lists it:

```python
known_failures = {
    "confirm_drift": "Graylog 6.3 returns no tags on an event definition, so a freshly deployed rule "
    "is reported drifted: https://github.com/opentidehq/opentide/issues/NNNN",
}
```

A listed step that **fails** is reported `known_failure` (its failures stay in the report, the run
passes); a listed step that **passes** is reported `fixed_known_failure` and **fails the run**, so
that the entry is removed the day the defect is fixed (as the oracles' stale exceptions are). A
listed step that is skipped is left alone, and a name that is no step of the lifecycle or of the
target's extras is a `ValueError` (the target is reported unable to run). The nightly's issue
lists known failures apart from what fails.

## Container targets

`targets/{elastic,splunk,graylog}_container.py` run the lifecycle against the product's own
container. Each pair is the floor and the newest line: Elastic 8.19 and 9.5, Splunk 9.4 and 10.6,
Graylog 6.3 and 7.2 (the full versions and image digests are in `containers/<product>/images.txt`;
`start.sh` takes the full version, the target is named after the line and refuses a container of
another one). Who starts the container depends on where the run is (`targets/_containers.py`):

| Where | How |
|---|---|
| CI (`platform-e2e.yml`) | the job runs `containers/<product>/start.sh <version>` first and feeds its `export` lines to `$GITHUB_ENV`, secrets masked; the target finds `E2E_<PRODUCT>_*` in the environment; `stop.sh` runs in an `if: always()` step |
| a laptop, one command | `E2E_START_CONTAINERS=1 run.py --target elastic-9.5`: the target runs `start.sh` on free ports and `stop.sh` at the end, whatever happened. `E2E_CONTAINER_PREFIX` (default `opentide-e2e`) prefixes the container names, so that a second run does not touch the first's; `E2E_GRAYLOG_PORT`, `E2E_GRAYLOG_GELF_PORT`, `E2E_SPLUNK_PORT`, `E2E_ELASTIC_ES_PORT` and `E2E_ELASTIC_KIBANA_PORT` fix the published ports |
| a laptop, by hand | `eval "$(bash containers/<product>/start.sh <version>)"`, then `run.py --target ...` as many times as needed, then `stop.sh` (a start takes 3 to 5 minutes, so this is how to iterate) |

Without a container and without `E2E_START_CONTAINERS=1`, or without Docker, a target is `skipped`
(a failure in CI, where `OPENTIDE_E2E_REQUIRED=1`). Memory: Elastic with Kibana about 4 GB,
Splunk 2 GB, Graylog with OpenSearch and MongoDB 3 GB; run one at a time on a small machine. The
tenant is read and changed through the product's own API by `vendor/<product>.py` (stdlib only;
`vendor/cli.py` is its command line, for debugging a run by hand), never through `opentide`.

The `proxy` step needs Docker too: it pulls the pinned `ubuntu/squid` image (by digest, about
300 MB; `proxy.py`) from Docker Hub, else `mirror.gcr.io`, and runs it on the host's network. It is
Squid and not tinyproxy because tinyproxy forwards as HTTP/1.0, and Elasticsearch answers an HTTP/1.0
`_query` with a chunked body (#4025). `opentide`
reaches a loopback tenant directly whatever `--proxy` says, so the step gives the tenant a name only the
proxy resolves (`tenant.e2e.test`, in the proxy's `/etc/hosts`); that the run without `--proxy` fails and
the one with it succeeds is what proves the traffic went through it. Without Docker the step is skipped.

Known today:

* **Splunk 9.4's default server certificate is X.509 version 1**: the 9.4 target runs with it,
  which holds `ssl = false` to accepting one (it once failed with `UnsupportedCertVersion`).
* Splunk refuses searches (HTTP 503) below 5000 MB of free disk: `start.sh` lowers the threshold
  and, only on a machine with less free, restarts splunkd so that it applies.

## The nightly workflow

`.github/workflows/platform-e2e.yml` (nightly.yml calls it, with no secret; Run workflow runs it with
`target`, `bulk_rules` and `cycles`; a pull request that changes `scripts/platform_e2e/**` or the
workflow runs it, with a stress of 60):

```text
plan ── build (opentide-cli) ── containers (matrix: one job per product and version) ──┐
  └──────────────────────────────────────────────────── report (not on a pull request) ┘
```

`plan.py` turns the filter into the matrix (`elastic`, `splunk-9.4`, `containers`, `all`). Every job
writes its step table and timings to its job summary and uploads its JSON report as `e2e-report-*`
whether it passed or not. `report` runs `report.py`: it merges the reports and the jobs' results into
one summary (the job summary and the issue body) and, from `development` only, opens or comments on
**one** issue titled "Nightly platform e2e: failures" (label `platform-e2e`) when something failed,
and closes it when a night passes. Failing means: a step failed, a known failure passed, a target
could not run, a planned target left no readable report, or a job failed; a known failure is listed and not failing. `OPENTIDE_E2E_REQUIRED=1`
is set on every job. The container jobs need no secret: `start.sh` generates their passwords and
tokens, and masks them in the log.
