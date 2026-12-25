---
title: opentide validate query
description: Check the queries of your rules offline, or on the tenant with --live.
---

# opentide validate query

## Query validation

```bash
opentide validate query
opentide validate query --platform splunk --changed
opentide validate query --file objects/rules/example.yaml --queries warn
opentide validate query --file hunting/lsass.kql
opentide validate query --platform sentinel --live
opentide validate query --platform splunk --live --changed
opentide validate query --platform splunk --live --file objects/rules/example.yaml
opentide validate query --platform splunk --live --strategy RELEASE --wide
```

`validate query` checks queries in two ways. **Offline**, the default, the analysis engine that ships with opentide parses each query in its platform's language: no tenant, no credentials, no network. It is the `queries` check of `opentide validate`, on its own, with a query file allowed. **`--live`** sends one platform's rule queries to its tenants.

| Flag | Purpose |
|------|---------|
| `--platform` | The platform whose queries to check. Offline, default: every platform the engine parses. Required with `--live` (exit `2`, `failure.argument` `--platform`, without it) |
| `--live` | Check the queries on the platform's tenants (needs credentials) |
| `--changed` | Check only the rule files this run changed: the pull or merge request, the push, or outside CI the last commit (see [Which rules are checked](#which-rules-are-checked)) |
| `--file` | Check only this rule file: a path or a bare file name, matched as in [object validation](./validate.md#selecting-a-file). A file with a query extension (`.kql`, `.spl`, `.esql`, `.eql`, `.kuery`, `.lucene`, `.falco`, `.cql`, `.s1ql`, `.yar`, `.yara`, `.exabeam`, `.yaral`, `.yl2`, `.datadog`, `.sigma`) is one query in that language, checked offline (Sigma under the standard dialect, or the HarfangLab dialect with `--platform harfanglab`, which also reads `.yml` and `.yaml` files as Sigma: those are Tide's suffixes everywhere else); with `--platform datadog --live`, `.datadog` files alone are checked on the tenants' Logs Search ([below](../usage/platforms/datadog.md#datadog-live-validation)). Repeatable |
| `--uuid` | Check only the rule with this UUID. Repeatable |
| `--position` | Offline: where a `--file` query will sit. `search` (the default): as a query file or a hunt. `rule`: as the `--platform`'s rule block checks its query, so a `.cql` file is a Next-Gen SIEM correlation rule (`cql_correlate_aggregate`), a `.exabeam` file a sequence filter (`exabeam_advanced_in_rule`) and a `.datadog` file a detection rule's query; a `.yaral` file the rule a Google SecOps block assembles (its `meta` deploy's), a `.kql` file under `--platform sentinel` a scheduled analytics rule (`kql_rule_union_star`, `kql_rule_search_star`, `kql_rule_too_long`); other languages check a rule's query as a search. `rule` needs `--platform` (exit `2`, `failure.code` `usage_missing_option`, `failure.argument` `--platform`, without it). A rule block's own query is always checked as a rule, so `--position` without a query file, or with `--live`, exits `2` (`failure.argument` `--position`) |
| `--queries` | Offline: how a rejected query is reported, `error` (the default) or `warn`, as in [`validate`](./validate.md#queries). `off` exits `2`: it would check nothing. Refused with `--live` |
| `--strict` | Offline: fail on warnings too (with `--queries warn`). Refused with `--live` |
| `--strategy` | `--live`: check only the rules a run with this strategy deploys, on the tenants that accept it: `PREVIEW` or `RELEASE`, repeatable. Default: both |
| `--wide` | `--live`: ignore each rule's status: check every status except `DISABLEMENT` and `DELETION`, `INERT` included |
| `--check-timeout` | `--live`: seconds each query may wait for the tenant's answer before its check fails, a positive number. Default: `OPENTIDE_QUERY_CHECK_TIMEOUT`, else `120`. See [Slow queries and timeouts](#slow-queries-and-timeouts) |

`--strategy`, `--wide` and `--check-timeout` apply to tenants, so offline they exit `2` (`usage_error`); so do a query file with `--live`, which sends rule queries (except `.datadog` files on their own with `--platform datadog`, which Logs Search checks), and a query file with `--changed`. `--queries` and `--strict`, typed before `query`, carry over: `opentide validate --queries warn query` is `opentide validate query --queries warn`. Through 0.18.0 a bare `validate query` refused and named `--live`; it now runs the offline check.

### Offline: the analysis engine

The engine is [opentidehq/language-server](https://github.com/opentidehq/language-server), compiled into the opentide package that `pip install opentide` installs; there is no extra and no second package. It reads every rule file directly in the rules folder, or those `--changed`, `--file` and `--uuid` select, and checks every query of the platform's block and every hunt (`response.procedure.searches[]`) whose `system` is the platform, as a search, whatever the rule's status or whether the platform is enabled. Hunts on SentinelOne, HarfangLab, Sysdig and Bitdefender have no offline check:

| Platform | Language and profile |
|----------|----------------------|
| `sentinel` | KQL, Sentinel tables |
| `microsoft_defender` | KQL, Defender tables; the block's entities, actions, custom details and alert `{{Column}}` placeholders against the columns the query returns (`microsoft_defender_column_not_in_output`, `microsoft_defender_required_columns`; `microsoft_defender_column_type` is a lint warning and `microsoft_defender_unprojected_output` a lint note), when the engine can infer them |
| `splunk` | SPL; with the workspace's search macros (the `[[macros]]` of `platforms/splunk.toml`, or a tenant snapshot), each backtick call resolved for the tenants the rule deploys to and expanded before the check (`splunk_macro_unknown`, `splunk_macro_arity`, `splunk_macro_expansion`, ...: [Splunk's search macros](../usage/platforms/splunk.md#splunks-search-macros)), and each macro's definition parsed on its own (`splunk_macro_definition`) |
| `elastic` | ES\|QL, EQL, Kibana KQL or Lucene, by the block's `type` and `language`; in ES\|QL, the query inside `KQL("…")` as KQL and inside `QSTR("…")` as Lucene; ES\|QL against the lowest `setup.version` of the block's tenants. A `system: elastic` hunt in the `language` it names (`kuery`, `lucene`, `eql` or `esql`); without one, or with an unknown one, it is not checked (`opentide validate` reports the unknown one, [`search_language`](./diagnostics.md#search_language)) |
| `sentinel_one` | S1QL 2.0, the `rule` profile: the single-event `query` and each correlation `sub_queries[].query` (the length cap and the leading `!` advice, `s1ql_subquery_too_long` and `s1ql_subquery_leading_not`, apply to sub-queries only); `.s1ql` files. A `system: sentinel_one` hunt is a PowerQuery pipeline, checked under the `search` profile: its commands, stages and functions (`s1ql_unknown_command`, `s1ql_sort_direction`, ...) as well as its filters |
| `carbon_black_cloud` | Lucene, Carbon Black dialect |
| `sysdig` | Falco: the block's `condition`, its `exceptions`, and the macros and lists of the block (and of the Falco default rules) it names; with a tenant snapshot ([`opentide sync sysdig`](./sync.md)), the names check against the block and the snapshots of the tenants it deploys to instead of the Falco defaults, and one a tenant lacks is an error ([Sysdig policies](./lsp.md#sysdig-policies)) |
| `crowdstrike` | CQL, with the Next-Gen SIEM correlation-rule checks (`cql_correlate_aggregate`): the block's `query`; a `system: crowdstrike` hunt and a `.cql` file as plain LogScale, without them, `--platform crowdstrike` or not; a `.cql` file with `--position rule` as the block's query |
| `harfanglab` | YARA, HarfangLab profile: the block's `yara.signature` or the rule its decomposed form assembles, and `.yar` and `.yara` files. Sigma, HarfangLab dialect: the block's `sigma`, assembled into the one document deploy sends, and `.sigma`, `.yml` and `.yaml` files: a `.yml` or `.yaml` file is Sigma here only when it reads as Sigma (a top-level `detection` and `logsource`, `correlation` or `filter`) and names no Tide schema, and any other is still a rule file |
| `bitdefender` | YARA, Bitdefender profile: the block's `yara.signature`, and `.yar` and `.yara` files |
| `graylog` | Lucene, Graylog dialect: the block's query |
| `exabeam` | The Exabeam Query Language: each sequence's filter under the `rule` profile, where Search's advanced operators (SELECT, GROUP-BY, pipes) are refused (`exabeam_advanced_in_rule`); a `system: exabeam` hunt and a `.exabeam` file under the `search` profile, `--platform exabeam` or not; a `.exabeam` file with `--position rule` under the `rule` profile |
| `google_secops` | YARA-L 2.0: the block's sections as the one rule deploy assembles, and `.yaral` and `.yl2` files |
| `datadog` | The Datadog search syntax: each `queries[].query` under the `rule` profile, where full-text `*:term` is an error (`datadog_full_text_in_rule`) and a calculated field `#name` a warning (`datadog_calculated_field_in_rule`); a `system: datadog` hunt and a `.datadog` file under the `search` profile; a `.datadog` file with `--position rule` under the `rule` profile |

Google SecOps's YARA-L is checked offline by the analysis engine, the block's sections as the one rule deploy assembles (yara-l-1.0's `yaral_*` codes), and a `.yaral` or `.yl2` file with `--file`. `--live` sends each rule's assembled text to `verifyRuleText`, Google's compiler, which resolves the instance's reference lists and data tables and creates nothing. An `ERROR` diagnostic fails the rule as `google_secops_compile_error`, a `WARNING` is `google_secops_compile_warning`, each placed on the section key and line it falls in (`configurations.google_secops.events line 3, column 5`), and a block `run_frequency` Google does not allow for the rule is `google_secops_run_frequency_not_allowed`.

SentinelOne's S1QL 2.0, the language of a STAR rule body, is checked offline too: `--platform sentinel_one` checks each rule's `single_event.query` and `sub_queries[].query`, and a `.s1ql` file with `--file` (a rule body, whatever `--position` says). A `system: sentinel_one` hunt is checked as the PowerQuery pipeline it is. `--live` still runs the query on the tenant as PowerQuery. Sysdig, CrowdStrike, HarfangLab and Bitdefender are validated only offline: `--platform sysdig --live`, `--platform crowdstrike --live`, `--platform harfanglab --live` and `--platform bitdefender --live` report `supported: false`, because Sysdig Secure has no rule preview, opentide calls no CrowdStrike query check, HarfangLab has no YARA dry run and GravityZone has no rule check (see [Supported platforms](#supported-platforms)). `--platform harfanglab` checks YARA as YARA-X 1.x compiles it, under the HarfangLab profile, which also refuses syntax only YARA-X has (`yara_x_only_syntax`): `yara.signature`, the rule the decomposed form assembles, and a `.yar` or `.yara` file. The offline CQL check never reads the tenant: a field, saved search, lookup file or repository is never reported unknown, only a field that is a near miss of a known one (`cql_unknown_field` for an ECS field where the query reads CrowdStrike Parsing Standard data, `cql_event_field_near_miss` for a field of the Falcon event it pins).

Each finding prints as a code frame at its place in the rule file, with the query coloured as your editor colours it when you run it at a terminal, then one outcome line. On a line longer than 400 characters (a query written on one line), the frame shows 400 characters around the finding, with `…` where the line goes on, and a message longer than 500 characters is cut the same way. A rule file that is not UTF-8 or not YAML is an error (`yaml_parse`), never a file silently passed over. A finding's code (`kql_unknown_table`, `spl_parse_error`, `esql_unavailable`, ...) has an `opentide explain` page and its help line links the language's reference. The sample is illustrative, because it needs a rule with a broken query:

```text illustrative
error[kql_unknown_operator]: unknown tabular operator 'wher'
   ╭─▶ objects/rules/sentinel-kql-rule.yaml:31:23
   │
30 │     query: |
31 │       SecurityEvent | wher EventID == 4688
   │                       ━━━━━━━━━━━━━━━━━━━━
   │
   ╰─ help: did you mean 'where'?

✗ 1 error in 1 file · 3 queries checked
→ opentide explain kql_unknown_operator · how to fix it
→ opentide validate query · check again
```

It reports the engine's errors, as `validate` does: they fail the run with exit `1` (`failure.code` `issues_found`), or, with `--queries warn`, print as warnings and exit `0` unless `--strict`. The engine's warnings and notes, such as a slow query shape (`kql_where_not_first`, `spl_wildcard`), are style: [`opentide lint`](./lint.md#queries) reports them. The one kind of warning this command reports is a Splunk macro call the workspace cannot resolve while the tenant may hold the macro (`splunk_macro_unknown`, and `splunk_macro_arity` when only the bundled catalogue knows the name): a warning in every mode, which fails the run only under `--strict`. A passing run ends `✓ 3 queries valid`; one under `--queries warn` with rejected queries `! 2 warnings in 1 file · 3 queries checked`. With no query to check, the result is `skipped` with exit `0`. When the engine does not load, the run fails with exit `1` and `failure.code` `engine_unavailable`: it never skips.

A query file (`--file hunting/lsass.kql`) holds one query in the language its extension names, in any case (`.KQL` too). With `--platform` it is checked under that platform's dialect (`--platform microsoft_defender` knows Defender's tables, `--platform graylog` reads Graylog's Lucene) and `platform` names it, but it stays a file: a `.cql` file is plain LogScale and a `.exabeam` file a search, unless `--position rule` says it is the platform's rule query; without, with the language alone, and `platform` is empty. `field_path` is empty for it, and given alone it checks no rule. A query file that does not exist, or whose language the `--platform` does not use (a `.kql` file with `--platform splunk`), exits `2`; one that is not UTF-8 or holds no query fails with exit `1`.

`--json` reports `mode` `offline`, `queries_validated`, one entry per query under `queries` (`path`, `platform`, `language`, `field_path`, `line`, `column`, `errors`), every finding under `diagnostics` with the [diagnostic fields](./validate.md#diagnostic-fields), `engine` (the engine version), and `summary` (`queries`, `files`, `errors`, `warnings`, `notes`, `error_files`, `warning_files`).

`opentide validate` checks the queries together with the objects. Your editor shows the engine's findings as you type: see [`opentide lsp`](./lsp.md).

### `--live`

`--live` sends the catalogue queries to the platform's tenants, so it needs
tenant credentials. Each query goes through the platform's
[`opentide query`](./query.md) runner, as deploy would send it (with the
tenant's exclusions, each SentinelOne correlation
sub-query on its own), and is checked one way per platform:

| Platform | Live check |
|----------|------------|
| `sentinel`, `microsoft_defender`, `sentinel_one` | A search for one row over the last minute. Defender also fails a query whose output lacks the columns a custom detection needs |
| `splunk` | Splunk's `search/parser`, with macros and lookups: no search job runs |
| `carbon_black_cloud` | Carbon Black's `search_validation`: no process search runs |
| `elastic` | A Kibana preview of the compiled rule (see [below](../usage/platforms/elastic.md#elastic-live-validation-and-deploy)) |
| `harfanglab` | A dry run of each Sigma rule's create; YARA rules are left out (see [below](../usage/platforms/harfanglab.md#harfanglab-live-validation)) |

No check saves a search or creates a rule. A rejected query is logged with the
tenant's reason and fails the run; the other rules are still checked. The vendor SDKs ship with `pip install opentide`; there are no
extras. If an SDK will not import, the environment is damaged and the command
fails with the remedy rather than a `ModuleNotFoundError` traceback: the `advice`
field in `--json`, a `help: reinstall opentide: pip install --force-reinstall
opentide` line under the `error:` line otherwise.
Only the requested platform's engine is
loaded — validating Sentinel never imports the CrowdStrike or HarfangLab
modules. A platform with no `[[tenants]]` entry fails the same way, before the
client is built, and names the file to edit.

A tenant the check cannot reach (a refused connection, a DNS or TLS failure, a
connect timeout, a proxy that will not connect, or three queries in a row with no
answer; see [Slow queries and timeouts](#slow-queries-and-timeouts)) fails the check with exit `1`, not a
traceback. On Splunk, SentinelOne, Elastic, Carbon Black Cloud and Microsoft
Defender, `--json` names the `tenant` and the `host` that failed, and `message`
carries the network error; Sentinel does too, where it used to report only a rejected query. The human output prints the same message as an `error:` line,
with the `advice` as a `help:` line under it. Up to four tenants of a platform are checked at once (Elastic's
and Google SecOps' one at a time), each one query at a time, and reported in the configuration's order: a tenant's
log lines (`validating_query`, `valid_query`, `query_validation_warning`, `query_rejected`, `query_check_timed_out` and `tenant_check_refused` among them) come out once it and every tenant before it
have finished, so a slow tenant holds back the lines of those after it. The check stops at the
first tenant that cannot be reached, including one whose every query timed out before three did: the tenants not yet started are not
checked, those running are stopped, and nothing is reported for any tenant after it. The sample is illustrative, because it needs a
configured tenant:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "supported": true,
  "tenant": "Production",
  "host": "splunk.example.com:8089",
  "advice": "check the 'Production' tenant in .opentide/configurations/platforms/splunk.toml and the network path to splunk.example.com:8089; behind a proxy, pass opentide --proxy",
  "ok": false,
  "status": "failed",
  "message": "Cannot reach splunk tenant 'Production' at splunk.example.com:8089: <urlopen error [Errno 111] Connection refused>"
}
```

A tenant that refuses the check itself fails as the tenant's failure, not as rejected queries: Elastic's `401` or `403` (or a missing preview privilege), Splunk's `401` or `403` (on the parser, or on the `server/info` read before it), SentinelOne's PowerQuery `401` or `403`, Defender's `403` (the app registration lacks ThreatHunting.Read.All), Carbon Black Cloud's `401` or `403`, Exabeam's `401` or `403`, Graylog's `401`, a Google SecOps instance that refuses or cannot load the credentials, and a sign-in the platform refuses (Entra ID's, for Sentinel and Defender). Its other rules are not sent, and the platform's next tenant is still checked. `--json` names the first such `tenant` and its `host` (`refused_tenants` lists them all when there are several, and names them beside a later tenant that cannot be reached); `message` says `<platform> tenant '<name>' refused the check: <reason>`, and `advice` names the tenant's credentials in its configuration file. Every refusal is also logged on stderr as it comes. `queries_validated` and `queries_rejected` count every query checked, on any tenant (a refused tenant's queries before its refusal included), and are absent when none was; `check_timeout`, `timed_out` and `warnings` are reported as for a run every tenant answered. A refusal Log Analytics or Graylog answers with `403` still fails only that query, as `Queries rejected`: it can be scoped to one table or stream. Through 0.28.1 every refusal was reported as `Queries rejected`, with every query counted as checked.

#### A `403` from Log Analytics or Graylog

Log Analytics (the query API Sentinel's `--live` sends to; Defender's goes through Microsoft Graph, whose `403` already fails the tenant) and Graylog answer a refusal of the caller's access with HTTP `403`, and in both the same status covers a whole-tenant refusal and one scoped to a single table or stream:

- Log Analytics answers with the error code `InsufficientAccessError` whether the identity has no access to the workspace or only lacks the `microsoft.operationalinsights/workspaces/query/<table>/read` action of the table the query reads (table-level access, [Manage table-level access in a Log Analytics workspace](https://learn.microsoft.com/azure/azure-monitor/logs/manage-table-access); [Log Analytics API errors](https://learn.microsoft.com/azure/azure-monitor/logs/api/errors)). Microsoft documents no distinct code for the table case.
- Graylog answers with a plain-text message (for example `Not authorized to access resource id <stream id>` or `User <name> is missing permission <permission>`), which its documentation does not define as a stable contract, so it is no reliable signal either.

opentide therefore does not guess: a `403` from either platform fails only that query, as `Queries rejected` (code `query_rejected`), with the platform's own message in the rejection, and the other rules are still checked. A tenant whose credentials are refused outright is still reported as the tenant's failure: a sign-in Entra ID refuses (for Sentinel) and a Graylog `401` stop the check and name the tenant. If every query on a Log Analytics or Graylog tenant is rejected with `403`, read it as the identity lacking access to the workspace or the streams: grant it the Log Analytics Reader role on the workspace (or the table-level action above), or read access to the streams the rules name and the search permissions (Graylog's log names the missing one, for example `searches:relative`), and run the check again.

### Rejected queries

A tenant that refuses a query as invalid (a Splunk parser error, a Log Analytics syntax error) fails that query's check, and the other rules are still checked. The reason is logged on stderr as `query_rejected`, and the run exits `1` with `failure.code` `query_rejected` ([`opentide explain query_rejected`](./diagnostics.md#query_rejected)). `--json` lists each rejected check under `rejected`: the `rule` uuid and `name`, the `platform` and `tenant`, the rule's `file` and the `line` of its `query` key (`null` when the rule has no file), and the platform's own `message` (`errors` holds the same text as a list). A check that got no answer is under `timed_out` instead, and when every failed check is one, `failure.code` is `query_check_timeout`. A check the tenant answered with a server error or a rate limit is under `unverified` ([Server errors and rate limits](#server-errors-and-rate-limits)). Only a `4xx` about the query, or an answer that carries a query error, is a rejection.

In CI each rejected query is also an annotation on its rule file, `::error file=rules/example.yaml,line=14::` on GitHub Actions and the equivalent on Azure Pipelines, and a row of the job summary (`Rule`, `Tenant`, `Reason`). The annotation carries the platform's message, not the tenant's name. The sample is illustrative:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "status": "failed",
  "message": "Queries rejected on splunk · 3 checked on 1 tenant",
  "rejected": [
    {
      "rule": "00000000-0000-4000-8046-000000000002",
      "name": "Splunk unknown command rule",
      "tenant": "lab",
      "platform": "splunk",
      "file": "rules/unknown-command.yaml",
      "line": 14,
      "status": "failed",
      "errors": ["Splunk refused the query: Unknown search command 'badcommand'."],
      "warnings": [],
      "message": "Splunk refused the query: Unknown search command 'badcommand'."
    }
  ],
  "failure": { "code": "query_rejected" }
}
```

A tenant whose credential variable is not set fails before any query is sent, with `failure.code` `credential_unset`; one that cannot be reached is `tenant_unreachable`, and one that refuses the check itself, `authentication_failed` (above). A run that stops on a tenant keeps the queries it rejected before: `rejected` lists them, with the tenant's code in `failure.code`. Through 1.0.0-rc.3 all of them were `command_failed`; that code remains for a setup that cannot be used, a cancelled run and a crash.

A rule file that does not parse as YAML, or holds a list or a string instead of one mapping, stops the run before any tenant is asked, with `failure.code` `yaml_parse`: the message starts with `path:line:column`, `diagnostics` holds the finding `validate` reports for the file, and the text modes draw it as a code frame, as `deploy` does.

A run whose tenants rejected a query, or that stopped on a tenant, ends its step without a tick: the checklist row is `✗`, never `✓`, above the `error:` line.

### Slow queries and timeouts

Each query may take `--check-timeout` seconds on a tenant (default: `OPENTIDE_QUERY_CHECK_TIMEOUT`, else `120`). The value is a positive number of seconds; anything else (`0`, `-5`, `abc`, `inf`) exits `2` with `failure.code` `usage_invalid_value`, naming `--check-timeout` or the variable as `failure.argument`, before any query is sent. On Splunk, Carbon Black Cloud, Defender and Elastic it bounds each request to the tenant; on SentinelOne the PowerQuery, polled until then; on Sentinel the search, which Log Analytics runs for at most 600 seconds.

A query that gets no answer in that time fails its own check, and the other rules are still checked. Three things count as no answer: the tenant took the request and sent nothing back in time (a read timeout), a gateway or proxy in front of the tenant answered for it with HTTP 502, 503 or 504 (or with a page that is not the API's after 30 seconds or more), or an asynchronous search was still running at the deadline. The rejection is logged as `query_check_timed_out` with the timeout and how to raise it. The run's message counts them (`error: Queries rejected on splunk · 403 checked on 1 tenant · 1 with no answer within 120s`) and `--json` lists them under `timed_out`, each with `code` `query_check_timeout`, beside `check_timeout` and an `advice` line. The exit code is `1`; when every failed check timed out, `failure.code` is `query_check_timeout` ([`opentide explain query_check_timeout`](./diagnostics.md#query_check_timeout)). The sample is illustrative:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "status": "failed",
  "message": "Queries rejected on splunk · 403 checked on 1 tenant · 1 with no answer within 120s",
  "check_timeout": 120.0,
  "timed_out": [
    {
      "rule": "00000000-0000-4000-8000-000000000042",
      "name": "Rare parent process",
      "tenant": "Default",
      "status": "failed",
      "code": "query_check_timeout",
      "errors": ["no answer within the 120s check timeout (no complete answer from https://splunk.example.com:8089 within 120s). Raise it with --check-timeout or OPENTIDE_QUERY_CHECK_TIMEOUT, or make the query cheaper"],
      "warnings": []
    }
  ],
  "advice": "raise the check timeout with --check-timeout or OPENTIDE_QUERY_CHECK_TIMEOUT, or make the queries cheaper",
  "failure": { "code": "query_check_timeout" }
}
```

A tenant that answers none of three queries in a row is reported unreachable, and the run stops there as for any unreachable tenant (above): `message` says `3 queries in a row got no answer within the 120s check timeout`, and `advice` names `--check-timeout` first, in case the tenant is up and only slow. A connect timeout, a DNS, TLS or proxy failure is reported unreachable at once. A tenant that answered none of its requests, every one timing out, is reported unreachable after its last rule even with fewer than three timeouts: a connection that opens but never completes its TLS handshake, behind a proxy or a load balancer, looks like a read timeout. Through 0.20.1 one read timeout reported the tenant unreachable (`Cannot reach splunk tenant … The read operation timed out`) and left every later rule unchecked.

Splunk's gateway page names its status: `Splunk at https://splunk.example.com:443 answered with an HTML page (HTTP 504), not its REST API (page title: '504 Gateway Time-out'). HTTP 504 Gateway Timeout is what a gateway or proxy in front of the tenant answers when the tenant does not answer it in time, …`. Only an HTML page answered with another status, quickly, still points at the tenant's `url` and `port`. Every platform reports the status and the page title of an answer that is not JSON, instead of a JSON parse error.

### Server errors and rate limits

A server error (HTTP `5xx`), a `408` or `429` still there after the retries, or a `200` that is not the platform's answer (a gateway's page, an empty object), says nothing about the query. That check is **unverified**: neither a pass nor a rejection. It is logged on stderr as `query_unverified`, and the other rules are still checked. The message names the status and, on Sentinel and Defender, the platform's `error.code`: `Log Analytics answered HTTP 503 (ServiceUnavailable) on <tenant>: Unexpected Error`.

A run whose only failures are unverified checks exits `2`, like a check that could not run, with `failure.code` `query_unverified` ([`opentide explain query_unverified`](./diagnostics.md#query_unverified)). A rejected query or a timeout wins: the run exits `1` with `query_rejected` or `query_check_timeout`, and `unverified` still lists the unverified checks. `--json` lists each under `unverified`, with `status` `unverified`, `code` `query_unverified` and the message in `errors`, beside an `advice` line when the run has no other. Rerun the check: nothing in the rule is at fault.

The checks that only read a query are sent again on a `408`, a `429` or a gateway's `502`, `503` or `504`, up to three times, honouring `Retry-After`: a Log Analytics query (Sentinel), an advanced hunting query (Defender), the Splunk parser, Carbon Black Cloud's search validation, Graylog's query check, and Elastic's Elasticsearch searches. A `500` is not sent again, and neither is a request that timed out. Through 1.2.0 a query `POST` was sent once, and any answer other than `200` from Log Analytics, Graph, the Splunk parser or Graylog counted as a rejection (exit `1`).

```json illustrative
{
  "platform": "sentinel",
  "mode": "live",
  "status": "failed",
  "message": "Queries unverified on sentinel · 2 checked on 1 tenant · 1 unverified",
  "unverified": [
    {
      "rule": "00000000-0000-4000-8000-000000000042",
      "name": "Rare parent process",
      "tenant": "lab",
      "status": "unverified",
      "errors": ["Log Analytics answered HTTP 503 (ServiceUnavailable) on lab: Unexpected Error"],
      "warnings": [],
      "code": "query_unverified"
    }
  ],
  "advice": "the tenant answered with a server error or a rate limit, which says nothing about the query: run the check again",
  "failure": { "code": "query_unverified" }
}
```

### Which rules are checked

A live check sends each rule's query to the tenants a deploy would send the rule to. By default it reads every rule file directly in the rules folder, and checks each rule whose status maps to a strategy a `PREVIEW` or `RELEASE` run deploys: `PREVIEW`, `RELEASE` and `UNIVERSAL`. Rules whose status maps to `DISABLEMENT` or `DELETION` send no query: they are disabled or deleted, not deployed active. `--wide` drops the strategy filter, so `INERT` rules are checked too, on every tenant accepting the run's strategies.

`--strategy PREVIEW` or `--strategy RELEASE` narrows the check to the rules that run deploys, on the tenants that accept it. See [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md).

Three flags narrow the rule files and leave the rest alone:

- `--changed` reads the rule files a deploy of the same run reads. On a pull or merge request: the diff from the request's merge base. On any other GitHub Actions, GitLab CI or Azure Pipelines run: the pushed commit's diff. Outside CI: the last commit. A repository's first commit has no parent, so every file it holds counts as added. The [generated pipelines](../usage/workflows/ci-cd.md) pass `--changed`, so a pull request that edits one rule sends that rule's queries, not the whole catalogue's. A changed rule in `PRODUCTION` status is checked on the pull request, on the tenants that accept `RELEASE`, before it merges. When no changed rule has a block for the platform, the result is `skipped` with exit `0`. Outside CI, a repository with no commit yet has no last commit, so no rule changed: the result is `skipped` too, with a warning saying so. Outside CI the scope is the rule files the last commit changed, read from disk as they are now: a rule file in the rules folder that you edited or created, and that commit did not touch, is not read, and the run warns `N uncommitted object files are not in scope (…); commit them or pass --file`. On a push, `OPENTIDE_PUSH_BASE` names the commit the diff starts at ([CI/CD](../usage/workflows/ci-cd-deploys.md#which-commits-an-azure-push-deploys)); a wrong value exits `2`.
- `--file` and `--uuid` select rules by file or UUID. Each target must select a rule file directly in the rules folder. A target that selects none fails the run with exit `1` before any query is sent, and `--json` lists it under `unmatched`. `--changed` cannot be combined with either (exit `2`).

`--json` names the narrowing in `scope`: `changed` or `selected`.

Through 0.16.1 the generated pipelines passed none of these flags, so every run sent every rule's queries: on a catalogue of a few hundred Splunk rules, the check took most of an hour.

### Which tenants are checked

A rule is checked on the tenants a deploy sends it to: those whose `strategies` accept a run strategy that deploys the strategy its status maps to. A rule in `DEVELOPMENT` (`PREVIEW`) is checked on the tenants accepting `PREVIEW`; one in `PRODUCTION` (`RELEASE`) on those accepting `RELEASE`. A `manual` tenant is checked only for the rules that list it under `tenants`, and a rule's `tenants` list limits it to those tenants.

When an explicit `--strategy` leaves every rule without a tenant (for example, only `PREVIEW` rules under `--strategy RELEASE`), nothing needed checking: the result is `skipped` with exit `0`. Exit `2` is kept for rules that reach no configured tenant at all, where the check could never run.

Through 0.16.1 a live check without `--plan` reached every tenant a rule could reach, whatever the tenant's `deployment` class. Since 0.17.0 it follows deploy: a `PREVIEW` rule is not checked on a tenant that only accepts `RELEASE`. The pull request that moves the rule to a `RELEASE` status checks it there, before that change merges. On a push in CI that the production deploy will promote (a run with `RELEASE` among its strategies, `--changed`, promotion enabled in `deployment.toml`), each changed rule the promotion rewrites is checked with its promoted status, so on the tenants accepting `RELEASE`, as the deploy will send it. With `--debug` or `OPENTIDE_DEBUG=1`, as for the deploy, the preview promotes the whole rules folder. The `promotion_previewed` log line counts them; nothing is written.

A passing run ends with `✓ 4 queries valid on 2 tenants`; a failing one with `error: Queries rejected on sentinel · 4 checked on 2 tenants`, below the rejections the validator logged. `--json` reports the run's strategies and how many queries each tenant received, and the totals in `summary`. The sample is illustrative, because a live run needs tenant credentials:

```json illustrative
{
  "platform": "sentinel",
  "mode": "live",
  "status": "passed",
  "message": "4 queries valid on 2 tenants",
  "strategies": ["PREVIEW", "RELEASE"],
  "queries_validated": 4,
  "queries_per_tenant": { "Staging": 2, "Production": 2 },
  "summary": { "queries": 4, "tenants": 2 }
}
```

A run that sends no query never reports `passed`. When there are rules for
the platform but none of them resolves to a configured tenant, the command
reports `skipped`, names the reason in `message` and `advice`, and exits `2`,
the same code the generated CI credential guard uses for a check that did not
run. Through 0.14.2 that case printed `Query validation passed` with zero
queries sent, which made the generated pipeline's live gate a no-op. With no
rules for the platform at all, the result is still `skipped` with exit `0`:
there is nothing to check.

`--plan` and `DEPLOYMENT_PLAN` were removed in 0.17.0; either fails with exit `2` and names the `--strategy` to use.

### Supported platforms

Live query validation works on **eleven platforms**; the offline engine on fourteen, eleven of them the same:

| Platform | `--live` | Offline | Backtest |
|----------|:--------:|:-------:|:--------:|
| `sentinel` (KQL) | ✅ | ✅ | available (replayed) |
| `microsoft_defender` (KQL) | ✅ | ✅ | available (replayed) |
| `elastic` (Kuery, Lucene, EQL, ES\|QL) | ✅ | ✅ | available (native) |
| `splunk` (SPL) | ✅ | ✅ | available (replayed) |
| `sentinel_one` (S1QL) | ✅ | ✅ | available (estimated) |
| `carbon_black_cloud` (Lucene) | ✅ | ✅ | available (estimated) |
| `sysdig` (Falco) | ❌ `supported: false` | ✅ | no |
| `crowdstrike` (CQL) | ❌ `supported: false` | ✅ | available (replayed) |
| `harfanglab` (Sigma, YARA) | ✅ Sigma rules only | ✅ | no |
| `bitdefender` (YARA) | ❌ `supported: false` | ✅ YARA | no |
| `graylog` (Lucene, Graylog dialect) | ✅ | ✅ | available (replayed) |
| `exabeam` (Exabeam Query Language) | ✅ the filter, through Search | ✅ | available (replayed) |
| `google_secops` (YARA-L 2.0) | ✅ `verifyRuleText` | ✅ YARA-L | available (native) |
| `datadog` (Datadog search syntax) | ✅ the whole rule, through `rules/validation` | ✅ | available (estimated) |
