# Platform lifecycle E2E (nightly)

Drives the real `opentide` binary through the whole rule lifecycle against a tenant, one target
per tenant kind: review, deploy, confirm, idempotence, update, drift, test, disable, delete, prune,
bulk. It is the shared core of the nightly end-to-end tier (issue #735); a target is one module
that brings a tenant up and answers a handful of questions about it. Nothing here knows a vendor.

Stdlib only, Python 3.12+, no virtual environment: run it as `python3 -I`, like the engine's
oracles (`scripts/engine/oracles/`).

```bash
# a debug build of the binary (the console script of crates/opentide-cli)
export OPENTIDE_BIN=/path/to/target/debug/opentide-cli

python3 -I scripts/platform_e2e/run.py --list
python3 -I scripts/platform_e2e/run.py --target sysdig-stand-in
python3 -I scripts/platform_e2e/run.py --target all --report e2e.json --rules 8

python3 -I -m unittest discover -s scripts/platform_e2e/tests   # the harness's own tests
```

| Option / variable | Meaning |
|---|---|
| `--target NAME` | A target to run; repeatable; `all` runs every registered target. `--list` shows them and whether each can run here. |
| `--rules N` | Rules of the main lifecycle (default 6, at least 5: each step's role needs its own rule). |
| `--bulk-rules N` | Rules of the bulk stress (default 60: over `max_changed_rules`, 50). |
| `--report FILE` | The JSON report (below). A summary is printed on stdout either way. |
| `--keep-workspace` | Keep each run's temporary repository (the path is in the log). |
| `OPENTIDE_BIN` | The binary under test (else `opentide` on `PATH`). Never built by the harness. |
| `OPENTIDE_XTASK_BIN` | A built `xtask`, for the route proxy (else `cargo xtask route-proxy`). |
| `OPENTIDE_E2E_REQUIRED=1` | A target whose prerequisites are missing fails the run (the nightly sets it for the targets it provisions); otherwise it is reported `skipped`. |

Exit status: `0` every step of every target passed or was skipped; `1` a step failed, a target
could not be attached, or (under `OPENTIDE_E2E_REQUIRED=1`) a target was skipped; `2` usage.

## The lifecycle

`lifecycle.py` runs these steps in order against a git-initialised temporary workspace
(`.opentide/configurations/platforms/<platform>.toml`, `deployment.toml`, rules in
`objects/rules/<uuid>.yaml`; every change is committed, because `deploy` without `--all` reads the
files of the last commit). Each step is named in the report. A step whose capability the session
lacks, or whose predecessor failed, is `skipped` with the reason, never faked. Assertions are on the
`--json` fields (`results[].action`, `changes[]`, `findings[].state`, exit codes, the deployment
state) and on the tenant's own answer (`Session.read`), never on wording.

| Step | Capability | What it proves |
|---|---|---|
| `validate` | | `validate --platform P` offline passes on N generated rules |
| `validate_query_live` | `live_validate` | `validate query --live` reaches the tenant |
| `review` | | `deploy --dry-run` plans N creations and sends nothing (the tenant holds none) |
| `deploy` | | N rules created; every result row `deployed`, ids recorded in the deployment state |
| `confirm` | | an independent read of each rule matches what was sent (name, query, enabled, the state's vendor id) |
| `confirm_drift` | `drift` | `drift` reports every rule `in_sync` |
| `idempotence` | | redeploy creates nothing, keeps the ids; with `unchanged` it reports `unchanged` and (`counts_writes`) the tenant received no write |
| `update` | | query and severity changed in a third of the rules; deployed as `update`, the tenant shows the new query |
| `update_drift` | `drift` | in sync after the update |
| `drift_detect` | `drift`, `drift_fix` | a rule edited on the tenant is `drifted` (exit 1, `drift_found`) |
| `drift_fix` | `drift_fix` | `drift fix --to tenant --yes` applies, drift is in sync again |
| `drift_missing` | `drift`, `tamper_delete` | a rule deleted on the tenant is `missing`; with `recreates_lost` the fix recreates it, without it `drift fix` fails the rule without duplicating it and the lifecycle recovers by hand (drop the state, `deploy --all`) |
| *extra steps* | per step | the target's own (below) |
| `query` | `query` | `opentide query` against the tenant returns rows |
| `backtest` | `backtest` | `opentide backtest` reaches the tenant and sends queries (fidelity and status are recorded, not pinned) |
| `disable` | `disable` | status `DISABLED` (strategy `RELEASE`) disables on the tenant (`enabled` false) |
| `disable_drift` | `drift` | drift agrees with the disabled rule |
| `delete` | `delete` | status `REMOVED` deletes on the tenant (`present` false) |
| `delete_drift` | `drift` | drift agrees with the deletion |
| `prune` | `prune` | `deploy --prune` after a rule file was removed retires the rule on the tenant (`retired`) |
| `stress_bulk` | | over `max_changed_rules` a deploy is refused (exit 2, `deploy_bulk_refused`, `--allow-bulk`), nothing is written; with `--allow-bulk` all of them are created |
| `cleanup` | | `Session.cleanup(prefix)` ran in a `finally`; afterwards the count of the run's rules is 0 |

Roles in the main rule set: the first third is updated, rule 1 disabled, rule 2 deleted, rule 3
pruned, the last one tampered with. Stress rules use indexes from 5000.

## The report

`--report` writes `{"schema": "opentide.platform-e2e::1", "targets": [...]}`. A target is
`{target, status (passed|failed|skipped), reason, prefix, seconds, notes, summary, steps[]}`; a step
is `{name, status, reason, seconds, checks, failures[], commands[], details}`. `commands[]` holds
every `opentide` run of the step (argv, exit code, stdout and stderr, cut to 6000 bytes). Every
failed check is kept, so one report shows every mismatch of a step.

## Writing a target

One module in `targets/` with a `TARGETS = [YourTarget()]` list; the registry (`targets/__init__.py`)
imports every module, nothing is registered by hand. A target subclasses `harness.Target` and its
`attach` yields a `harness.Session`.

```text
Target.prerequisites() -> str | None
    Why this target cannot run here, or None when it can. Checked before attach: Docker
    missing, a binary absent, a secret unset. A target that cannot run is reported skipped
    with this text and fails the run only when OPENTIDE_E2E_REQUIRED=1.

Target.attach(context: AttachContext) -> ContextManager[Session]
    Bring the tenant up (or attach to one), yield its Session, tear it down on exit. Must clean
    up what it started when the body raises, and must not leave a process behind (use
    StandIn, or context.stack, which unwinds in reverse order).
    AttachContext: workdir (a scratch directory), rules (the --rules count), log(msg),
    stack (ExitStack), route_proxy(routes) -> RouteProxy.
```

A `Session` is a tenant attached for one run. Everything on it talks to the *tenant*: the checks on
what `opentide` did read the tenant through `read`, which must not go through `opentide`.

```text
Attributes
    platform        the platform id of --platform and configurations.<platform>
    tenant          the tenant's name in platform_toml (default "lab")
    capabilities    a subset of harness.ALL_CAPABILITIES (below)
    env             environment variables opentide runs with: the credentials the toml names as
                    $NAME, OPENTIDE_PROXY and SSL_CERT_FILE when the run goes through a proxy
    platform_toml   text of .opentide/configurations/platforms/<platform>.toml: the platform
                    enabled, one tenant "lab" taking PREVIEW and RELEASE runs, its setup pointing
                    at the tenant. Credentials as $NAME, never as values.
    query_for_test  the text `opentide query` is run with (capability "query")
    extra_files     path (relative to the workspace root) -> text, written into the workspace

make_rule(prefix, index, revision=0) -> RuleSpec
    The rule number `index` of the run `prefix`, at `revision`. Deterministic except for the
    uuid (drawn once, new_uuid). The name starts with `prefix` (which is how cleanup finds the
    run's rules); the query passes the platform's offline `queries` check; revision + 1 is
    "the rule after an update" (a different query and severity).
render_rule(rule) -> str
    The rule file's YAML (rule::1.0) for `rule`, its platform block at rule.status.
read(rule) -> Observed
    The rule as the tenant holds it, found by name through the vendor's API (not by an id
    opentide recorded: a rule created twice must show). Observed(present, enabled, query, name,
    severity, vendor_id, raw); fields the vendor does not say stay None and are not compared.
count(prefix) -> int
    How many rules on the tenant have a name starting with prefix (duplicates counted).
tamper(rule, mode="edit" | "delete")
    Change the deployed rule on the tenant directly, as a console user would: "edit" alters its
    query so drift reports it drifted; "delete" (capability tamper_delete) removes it.
cleanup(prefix)
    Delete everything the run made. Always called, in a finally, even when attaching or a step
    failed half way; idempotent. A real tenant is left as it was found.

Optional
    write_count() -> int | None     writes the tenant received so far (capability counts_writes)
    request_log() -> list | None    what the tenant received, for a failed step's report
    extra_steps() -> list[ExtraStep]
    notes() -> dict                 facts for the report (URL, image, proxy)
    normalise_query(query)          the query as the tenant holds it (default: trimmed)
    updated(rule) -> RuleSpec       the next revision of a rule (default: make_rule at +1)
```

### Capabilities

A step the session lacks the capability for is skipped. Claim only what the tenant does: a
capability that is claimed and fails is a finding, one that is not claimed is a skipped step.

| Capability | Claim it when |
|---|---|
| `live_validate` | `validate query --live` reaches the tenant (the tenant check is not `supported: false`) |
| `query` / `backtest` | `opentide query` / `opentide backtest` run on the platform (`query_for_test` is set for `query`) |
| `drift` / `drift_fix` | `opentide drift` reads the platform back / `drift fix --to tenant` realigns a rule (needs `tamper`) |
| `disable` / `delete` | a `DISABLEMENT` / `DELETION` status acts on the tenant |
| `prune` | `deploy --prune` retires a rule whose file is gone |
| `unchanged` | a redeploy of a held rule reports `unchanged` (the deploy reads before it writes). SentinelOne leaves it out: it PUTs every rule on every deploy (docs/cli/deploy.md) |
| `keeps_ids` | the platform assigns ids, recorded in `.opentide/states/deployment/<uuid>.json`; the lifecycle then checks the id is stable across redeploys and equals what the tenant holds |
| `tamper_delete` | `tamper(rule, "delete")` works |
| `recreates_lost` | a deploy creates again a rule the tenant lost (Sysdig's `sysdig_rule_recreated`); without it the rule fails and the id is dropped by hand |
| `counts_writes` | `write_count()` is exact, so "sent nothing" can be proved |

### Extra steps

`ExtraStep(name, run, needs=("confirm",), capability=None)`: `run(lifecycle)` gets the `Lifecycle`
and uses the same helpers as the shared steps: `run(*args)` (one `--json` run, recorded),
`deploy(*args)`, `drift(*args)`, `expect(cond, message, **detail)` (a failed check fails the step
at its end), `require(...)` (stops it), `note(**details)`, `workspace` (`write_rule`, `commit`,
`shard`, `bound_id`), `session`, `prefix`. An extra step runs after the shared drift steps, with
the main rules deployed; it must leave only rules named with the run's prefix.

### Helpers

* `StandIn.start(name, env)` runs `tests/cassettes/<name>/tenant.py` (the stand-ins the cassettes
  are recorded against; they print their port on the first line and serve until killed) and yields
  an object with `url`, `port` and `http(method, path, body)`. A stand-in answers read endpoints
  for the lifecycle (`/__stand-in/stats`, `/__stand-in/requests`, `/__stand-in/rules` where the
  platform has them); extend a stand-in with a behaviour the lifecycle needs, keep its cassette
  scenarios valid (`cargo xtask cassettes check`), and never hand-edit a cassette.
* `context.route_proxy({"api.eu-1.crowdstrike.com": stand_in.url})` for a connector whose host is
  fixed (no URL in the tenant's setup): it starts `cargo xtask route-proxy` (the cassette crate's
  proxy in record mode with `routes`; the recording is discarded) and returns an object whose
  `env` holds `OPENTIDE_PROXY` and `SSL_CERT_FILE` (a per-run CA). Prefer a connector's URL
  setting when it has one.
* `http_call(method, url, body, headers)` is a urllib client that never uses a proxy: the
  independent reads use it.

### Containers and real tenants

A container target implements `prerequisites()` (Docker present, the image pullable, a licence or
secret set), starts the container in `attach` (`context.stack.callback(...)` or a context manager
that removes it), waits until it is ready, and yields a session whose `read` talks to the
product's own API. Pick a unique `prefix`-based name in `make_rule` and make `cleanup` delete by
that prefix: on a real tenant it is what keeps the run from touching anything else.

## Reaching a stand-in

| Platform | How |
|---|---|
| `sysdig`, `sentinel_one` | the tenant's `url` in the platform TOML |
| `crowdstrike` | no URL setting: `api = "EU-1"` is `api.eu-1.crowdstrike.com`; the route proxy sends that host to the stand-in |
| Microsoft hosts (Sentinel, Defender) | same, with the route proxy |

## Targets today

| Target | Tenant | Extra steps |
|---|---|---|
| `crowdstrike-stand-in` | `tests/cassettes/crowdstrike/tenant.py` behind the route proxy | `crowdstrike_stop_bound_removed` (#3580, PR #3978): a rule with a stop bound is deployed, the bound removed from the file, the deploy deletes and recreates it (new vendor id, the tenant's start kept, state updated); unchanged sends nothing |
| `sentinel_one-stand-in` | `tests/cassettes/sentinel_one/tenant.py` through `url` | |
| `sysdig-stand-in` | `tests/cassettes/sysdig/tenant.py` through `url` | `sysdig_falco_definitions`: Falco macros and lists (create, update, unchanged, append, delete) and `--retire-definitions` |

## Stand-in and real-tenant targets

Every platform has a stand-in target (group `stand-ins`: no secret, no network, runs anywhere the binary
and `cargo xtask route-proxy` do), and the platforms whose connector can be configured from secrets
have a real-tenant target (group `real-tenants`: skipped, never failed, while its secrets are unset;
`OPENTIDE_E2E_REQUIRED=1` turns a skip into a failure). Each module declares `GROUPS = {"stand-ins"}` or
`{"real-tenants"}` at module level, for the group mechanism of the runner and the workflow. The three
stand-ins of the first tier (`crowdstrike`, `sentinel_one`, `sysdig`) predate the declaration: group them as
`stand-ins`.

### Stand-in targets

`targets/_stand_ins.py` is their shared support: a *recorder* (a forwarding proxy in front of the
stand-in that counts the writes and keeps the request log, so `counts_writes` and the read-before-write
assertions hold on every platform), `StandInSession` (state, tamper and write counts through
`/__stand-in/*`), `render_rule` (the `rule::1.0` envelope), `action_alias` and `prune_from_diff` (below),
and `adhoc_query_step`. The stand-ins run with `STAND_IN_LIFECYCLE=1` (`tests/cassettes/STAND_INS.md`).

| Target | Reached through | Capabilities left out | Target's own steps | Run time |
|---|---|---|---|---|
| `datadog-stand-in` | route proxy, `api.datadoghq.com` (`api_url` must be `https://`) | `backtest` (no historical-detection jobs; paced at 4 queries a minute) | `datadog_rule_versions`: the version moves once per change, an unchanged redeploy leaves it, a stale `PUT` is 409, a console edit bumps it and `drift fix` after one is not a 409 | 1 min |
| `exabeam-stand-in` | route proxy, `api.eu.exabeam.cloud` | `unchanged` (every redeploy is an `update`) | | 1 min (the connector paces itself at 100 requests a minute of real time) |
| `google_secops-stand-in` | `endpoint`, a service-account key whose `token_uri` is the stand-in | `query` (`query --rule` of a YARA-L rule is a usage error) | `google_secops_deployment` (enable, disable, re-enable, `deletion = "archive"` leaves the rule archived and disabled, `--prune`), `google_secops_query` (an ad hoc UDM search returns rows; `--rule` is exit 2, `usage_invalid_value`) | 1 min |
| `bitdefender-stand-in` | `url` | `live_validate`, `query`, `backtest` (no tenant check, no query runner), `unchanged` | | **12 min** (the connector's own pacing, 5 creates a minute: the bulk step alone is 11 min) |
| `carbon_black-stand-in` | `url` | `keeps_ids` (no vendor id), `disable`, `prune` (Carbon Black cannot retire a report whose file is gone) | `carbon_black_retire` (a `DISABLED` rule's report is deleted), `carbon_black_prune` (`--prune` of a deleted file: the delete row is `skipped`, the report stays: asserts the documented behaviour) | 1 min |
| `harfanglab-stand-in` | `url` | `live_validate`, `backtest`, `unchanged` (a `PUT` every time), `query`, `prune`, `keeps_ids` | `harfanglab_prune_from_diff`, `harfanglab_query` (a telemetry search: a source word and a filter, not a rule) | 1 min |
| `elastic-stand-in` | `url` and `elasticsearch_url` | `prune`, `keeps_ids` (no vendor id: the rule is held at its `rule_id`) | `elastic_rule_id` (`rule_id` is the rule's uuid, Kibana's own `id` is another, `GET ?rule_id=` finds it), `elastic_prune_from_diff` | 1 min |
| `splunk-stand-in` | route proxy, `splunk.e2e.invalid:8089` (TLS only) | `backtest` (the replay runs asynchronous search jobs the stand-in does not serve), `prune`, `keeps_ids` | `splunk_prune_from_diff` | 1 min |
| `graylog-stand-in` | `url` | `unchanged` (a redeploy is an update) | | 1 min |
| `sentinel-stand-in` | route proxy: Entra, ARM, Log Analytics | `prune`, `keeps_ids` | `sentinel_read_before_write` (a rule is read before it is written, an unchanged one is read and nothing else, a lost one is read as 404 and written again), `sentinel_prune_from_diff` | 1 min |
| `microsoft_defender-stand-in` | route proxy: Entra, Graph | `prune`, `keeps_ids` | `defender_read_before_write` (`GET` 404 then `POST` 201; `GET` 200 only when unchanged; `GET` then `PATCH`; a lost rule is read 404 and created again), `defender_prune_from_diff` | 1 min |

The slow connectors are slow on purpose and the harness cannot shorten the bulk step (it always
creates at least `max_changed_rules + 1` rules, 51; `run.py` asks for 60): Bitdefender's 12 minutes is
the connector's pacing and fits the nightly's budget on its own; Exabeam's 100 requests a minute and
Carbon Black's watchlist rewrite for every rule (about 90 s for 60 rules) cost a minute each. A harness
knob `bulk_rules` per target would let a slow platform run the guard's refusal and `--allow-bulk` with
fewer rules than the guard's limit allows only if the limit moved too, so none is wanted: the guard is
what the step tests.

**Stateless platforms say `upsert`.** Carbon Black, HarfangLab, Elastic, Splunk, Sentinel and Defender write a
rule with the one call that creates or replaces it, so a plan and a result say `upsert` where the shared
steps ask for `create` and `update`. `action_alias(context, "upsert", platform, held)` rewrites the
`deploy` document of a run (a row is an `update` when the tenant held the rule before the command, else a
`create`; the tally is recounted) so the shared steps run; each target's own steps run through the same
patch of `Lifecycle.run`, so they assert the platform's words only where they say so. **A `Session.create_action`
(the action a first write reports) would replace the patch.**

**`--prune` without a vendor id.** The shared `prune` step runs `deploy --all --prune`, which retires a rule
only where deployment state recorded an id. A platform with no id (the six above) retires only from the
diff: `prune_from_diff(name, index)` deploys a rule, removes its file in a commit, asserts `--all --prune`
leaves it, that `deploy --prune --dry-run` plans a retirement (`retired: true`) and that `deploy --prune`
deletes it.

**Product findings.** `opentide drift` of Microsoft Defender reports every rule `drifted` straight after a
clean deploy (`differences[0].expected` is the list of requests, `[{method, url, body}]`, not the body),
the same as the known CrowdStrike and SentinelOne finding: the steps `confirm_drift`, `update_drift`,
`drift_detect`, `drift_fix`, `drift_missing`, `disable_drift` and `delete_drift` of
`microsoft_defender-stand-in` fail until it is fixed. Sentinel, Datadog, Exabeam, Google SecOps, Carbon Black,
HarfangLab, Elastic, Splunk and Graylog compare as they should.

### Real-tenant targets

Each reads its secrets from the environment (a GitHub Actions secret of the same name). `prerequisites()`
names the ones that are unset, and the target is reported `skipped`.

| Target | Secrets | Scopes the secrets need (and no more) |
|---|---|---|
| `datadog-tenant` | `OPENTIDE_E2E_DATADOG_API_KEY`, `OPENTIDE_E2E_DATADOG_APP_KEY`, `OPENTIDE_E2E_DATADOG_SITE` (default `datadoghq.com`) | a service account's application key scoped to `security_monitoring_rules_read`, `security_monitoring_rules_write` (`validate query --live` validates rules whole), `logs_read_data` (searches) |
| `sysdig-tenant` | `OPENTIDE_E2E_SYSDIG_URL`, `OPENTIDE_E2E_SYSDIG_API_TOKEN`, `OPENTIDE_E2E_SYSDIG_POLICY_ID` | a service user's API token that may create, edit and delete custom rules and edit runtime policies; the policy is a falco policy made for this target alone (the run's rules join and leave it, no other policy is written) |
| `crowdstrike-tenant` | `OPENTIDE_E2E_CROWDSTRIKE_CLIENT_ID`, `_CLIENT_SECRET`, `_CUSTOMER_ID`, `_API` (default `US-1`) | API client scopes Correlation Rules read and write, NGSIEM read (query and backtest) |
| `sentinel_one-tenant` | `OPENTIDE_E2E_SENTINEL_ONE_URL`, `_ACCOUNT_ID`, `_API_TOKEN` | a service user scoped to a test account, whose role views, creates, edits and deletes STAR custom rules and runs Deep Visibility queries |
| `carbon_black-tenant` | read only: `OPENTIDE_CBC_URL`, `OPENTIDE_CBC_ORG_KEY`, `OPENTIDE_CBC_TOKEN` (`<api secret>/<api id>`), the secrets the repository's `oracle.yml` and `nightly.yml` already pass; full lifecycle: also `OPENTIDE_E2E_CBC_WATCHLIST` (the name or id of a watchlist made for the run) and `OPENTIDE_E2E_CBC_WRITE_TOKEN` | read only: a custom API key with `org.search.events` READ; full: the write token adds watchlist (`org.feeds.watchlists`) and report (`org.feeds`) create, read, update and delete |

Not covered: Splunk, Elastic, Graylog (real containers: the container targets), Sentinel and Defender (an
Entra app registration with write access to a workspace is not a secret to leave in a repository without
a decision of its own; their stand-ins cover the connector), Exabeam, Google SecOps, Bitdefender and
HarfangLab (no tenant to derive a configuration from).

Rules of a real tenant, enforced in the code:

* a run's objects are named `e2e<hex> rule NNNN`, the hex drawn per run; every delete or edit of a session
  goes through `real.mine(name)`, so a name without that shape is never touched, and `cleanup(prefix)` deletes
  by the run's own prefix, always, in a `finally`;
* `OPENTIDE_E2E_<PLATFORM>_READ_ONLY=1` (or `OPENTIDE_E2E_REAL_READ_ONLY=1`) runs only `validate`,
  `validate query --live`, the target's `real_query` (`query` over 30 days, then `--rule`) and `backtest`
  where the platform has them. The plan has no `deploy`, and the session's API client raises on any method
  but `GET`. Carbon Black runs read only whenever the two write secrets are unset;
* the bulk step (61 rules) is off unless `OPENTIDE_E2E_<PLATFORM>_BULK=1` (or `OPENTIDE_E2E_REAL_BULK=1`);
* the shared `query` step wants a row in the last 24 hours, which a quiet organisation does not have: the
  real targets drop the capability and run `real_query` instead;
* behind a proxy (a corporate one, the sandbox's) set `HTTPS_PROXY`: the target passes it to `opentide` as
  `OPENTIDE_PROXY`, with `SSL_CERT_FILE`.

**What was verified.** Datadog (`datadoghq.eu`) and Sysdig (EU3) against the real tenants through the
sandbox's injected credentials, read only: `validate`, `validate query --live` (rules validated whole through
`rules/validation`), `query` over 30 days and `--rule` for Datadog; `validate`, `opentide sync sysdig`
(policies, macros, lists and rule names read) and the policy lookup for Sysdig. The writes of every real target
are verified only against the stand-ins: the SentinelOne and Carbon Black sessions run the full lifecycle
against `tests/cassettes/{sentinel_one,carbon_black}/tenant.py` through their URL setting (the
`drift` failures of SentinelOne are the known finding); the CrowdStrike session's real paths (the token
request, the paged id list, `ids=` chunks) and every platform's write path against the real API are not.

### What a target cannot say (harness knobs that would replace shims)

* `Session.create_action` (or a general alias) in place of `action_alias`'s patch of `Lifecycle.run`;
* a way to give a target a shorter plan, in place of `real.plan`'s swap of `lifecycle.PLAN`: the read-only
  mode of a real tenant needs it, and so would a target that cannot deploy;
* a per-target query window for the shared `query` step (`--since`), in place of the `real_query` extra step;
* a per-target `prune` step, in place of the extra steps `*_prune_from_diff`: the shared one runs
  `--all --prune` and cannot see a rule that kept no id.
