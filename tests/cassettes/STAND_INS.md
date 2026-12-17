# Stand-in tenants

A stand-in is a single-file, standard-library Python HTTP server, `tests/cassettes/<name>/tenant.py`,
that answers like a vendor's API. It prints its port on its first stdout line and keeps what it is
sent in memory. The recorded-HTTP cassettes were recorded against the first ones
(`scenarios.toml`); the nightly end-to-end tier (#735) drives the real `opentide` binary through a
rule's whole life against every platform, which needs a tenant that remembers.

This file lists every stand-in, what it supports, how opentide reaches it, and how it differs from
the vendor. Update it with the stand-in.

## Conventions

| | |
|---|---|
| Start | `python3 -I tests/cassettes/<name>/tenant.py`: port on the first line, `http://127.0.0.1:<port>` |
| Out of band | `POST /__stand-in/reset` (forget what was written; the seeded ones come back), `GET /__stand-in/state` (what the tenant holds), `POST /__stand-in/tamper` (a console edit: `merge` into, or `delete`, one object; the body names it, see each stand-in's docstring). No credential; the path never collides with a vendor's |
| Credential | an environment variable the stand-in compares the request's credential with (column "Auth"); a wrong or missing one is the vendor's own refusal (status and body) |
| `STAND_IN_LOG=1` | one line a request on stderr (`=2` also the bodies, on the stand-ins that have it) |
| `STAND_IN_PAGE_MAX` / `STAND_IN_PAGE_SIZE` | the largest page a list answers (new stand-ins), or the page size a list uses (Sentinel, Defender) |
| `STAND_IN_LIFECYCLE=1` | the recorded stand-ins' opt-in for what a recorded scenario does not exercise (a held-rule list, ids that never repeat): without it every recorded request answers byte for byte as recorded |
| `STAND_IN_RATE_LIMIT=n` | the new stand-ins answer every n-th call with the vendor's rate-limit refusal |

Checks:

```bash
# Every cassette still answers as recorded, and the audited additions (no binary needed):
python3 -I tests/cassettes/replay_check.py
python3 -I -m unittest discover -s tests/cassettes -p 'test_existing_stand_ins.py'
for p in datadog exabeam google_secops bitdefender; do
  python3 -I -m unittest discover -s tests/cassettes/$p -p 'test_*_tenant.py'; done

# The real CLI against them (a built opentide; add OPENTIDE_E2E_SLOW=1 for the paced runs):
OPENTIDE_BIN=target/debug/opentide-cli python3 -I -m unittest discover -s tests/cassettes/datadog -p 'test_*_tenant.py'
```

`stand_in_cli.py` is the shared support (start a stand-in, a git workspace with a platform TOML
pointed at it, `opentide --json` runs). `pytest tests/cassettes` collects the same tests.

## Reaching a stand-in

A connector reaches a tenant at the address its `[tenants.setup]` holds. Where that address is
a setting, a stand-in on loopback needs no proxy: the TOML names `http://127.0.0.1:<port>`. Where the
host is a constant of the connector, or TLS is mandatory, the stand-in needs the routing proxy
(`cargo xtask route-proxy`, worker A's), which maps the vendor host to it.

| Platform | Setting that moves it | Plain `http://` ok | Needs the proxy |
|---|---|:-:|:-:|
| `datadog` | `site` (`api_url` must match `^https://`, so `opentide validate` refuses a loopback URL) | no | yes (`api.datadoghq.com`) |
| `exabeam` | `region` (`api_url` must match `^https://`) | no | yes (`api.eu.exabeam.cloud`) |
| `google_secops` | `endpoint`, and a key whose `token_uri` is the stand-in's `/token` | yes | no |
| `bitdefender` | `url` (`<url>/v1.0/jsonrpc/incidents`) | yes | no |
| `graylog` | `url` | yes | no |
| `harfanglab` | `url` | yes | no |
| `elastic` | `url`, `elasticsearch_url` | yes | no |
| `carbon_black_cloud` | `url` (and `org_key`, `ORGKEY01` here) | yes | no |
| `sentinel_one` | `url` | worker A | worker A |
| `sysdig` | `url` | worker A | worker A |
| `crowdstrike` | `api` (a domain) | worker A | worker A |
| `sentinel` | none: `management.azure.com`, `login.microsoftonline.com`, `api.loganalytics.io` | no | yes |
| `microsoft_defender` | none: `graph.microsoft.com`, `login.microsoftonline.com` | no | yes |
| `splunk` | `url` + `port`, but TLS only | no | yes (`splunk.e2e.invalid`) |
| `microsoft_defender` | none: `graph.microsoft.com`, `login.microsoftonline.com` | no | yes |
| `splunk` | `url` + `port`, but always `https://` | no | yes (TLS) |

## The stand-ins

"Read" is what drift and a deploy's unchanged check need: a read of one rule, or a list the
connector reads it from. Enable and disable is what a `DISABLED` status does to the rule.
"New" stand-ins were written for the end-to-end tier; "recorded" ones were written for the cassettes
and audited for it (the section below).

| Stand-in | Auth (env var) | Create | Read | Update | Enable / disable | Delete, then read 404 | List, paging | Query | Backtest | Out of band |
|---|---|:-:|:-:|:-:|:-:|:-:|---|:-:|:-:|:-:|
| `datadog` (new) | `DD-API-KEY` + `DD-APPLICATION-KEY` (`DD_STAND_IN_API_KEY`, `DD_STAND_IN_APP_KEY`) | yes | yes | yes (merge, `version`, 409) | yes (`isEnabled`) | yes (404 `{"errors":["Not Found"]}`) | `page[size]` / `page[number]`, `meta.page`, cap 100 | yes (Logs Search) | yes (aggregate) | yes |
| `exabeam` (new) | OAuth client credentials (`EXABEAM_STAND_IN_CLIENT_ID`, `_CLIENT_SECRET`), bearer token with a TTL | yes | yes | yes (whole `PUT`) | yes (`enabled`) | yes (404 `NOT_FOUND`) | one array, no paging | yes (Exabeam Query Language subset, `groupBy`, `COUNT`) | yes (count rules) | yes |
| `google_secops` (new) | service-account JWT or refresh token at `/token`, then bearer (`GSO_STAND_IN_CLIENT_EMAIL`, `GSO_STAND_IN_REFRESH_TOKEN`) | yes (`verifyRuleText` first) | yes | yes (`PATCH`, `etag`, 409) | yes (`/deployment`: enabled, alerting, runFrequency, archived) | yes (404 `NOT_FOUND`; archive keeps the rule) | `pageSize` / `pageToken`, cap 1000 | yes (`udmSearch`, filter searches) | yes (`legacyRunTestRule`) | yes |
| `bitdefender` (new) | HTTP Basic (key as user) or `X-API-Key` (`GRAVITYZONE_STAND_IN_KEY`) | yes (`createCustomRule`) | the list (GravityZone has no read of one) | yes (`updateCustomRule`) | yes (`settings.status`) | yes (`-32002`) | `page` / `perPage`, cap 100 | no query runner | no | yes |
| `graylog` (recorded) | HTTP Basic `<token>:token` (`GRAYLOG_TOKEN`) | yes (`?schedule=true`) | yes (added) | yes (`PUT`) | yes (`?schedule=false` is `state: DISABLED`) | yes (`DELETE` of an unknown id is 204, as Graylog's; `GET` 404) | `page` / `per_page` (added) | yes (search messages, validate) | replayed | yes (state, tamper added) |
| `harfanglab` (recorded) | `Authorization: Token` (`HARFANGLAB_API_TOKEN`) | yes (`PUT` 404, then `POST`) | yes (added) | yes | enabled flag in the body | yes (added: a second `DELETE` and a `GET` are 404) | `limit` / `offset` (added) | yes (telemetry rows) | no | yes (tamper added) |
| `elastic` (recorded) | `ApiKey` (`ELASTIC_API_KEY`) | yes | yes (`?rule_id=`) | yes (`PUT`) | yes (`enabled`) | yes (404 `rule_id ... not found`) | `_find` `page` / `per_page`: the fixed export set, the held rules with `STAND_IN_LIFECYCLE=1` | yes (ES\|QL, EQL, KQL, Lucene) | native, replayed | yes (added) |
| `carbon_black` (recorded) | `X-Auth-Token` (`CBC_TOKEN`), org `ORGKEY01` | yes (a report, added to the watchlist) | yes (`reports/<id>`, `watchlists`) | yes (`PUT`) | no state of its own: a report in a watchlist is a deployed rule | the API deletes (404 `NOT_FOUND`); opentide's connector does not (`--prune` skips) | `watchlists` list only (the connector lists no reports) | yes (process search jobs) | replayed | yes (added) |
| `splunk` (recorded) | `Authorization: Splunk <token>` (`SPLUNK_TOKEN`) | yes (`POST saved/searches`, 201) | yes (feed of one) | yes (`POST` merges) | yes (`disabled`) | yes (404 `Could not find object`) | `search`, `count`, `offset` (added) | yes (oneshot jobs, parser) | replayed | yes (added) |
| `sentinel` (recorded) | Entra client credentials, then bearer (`AZURE_CLIENT_SECRET`) | yes (`PUT`, 201) | yes (`GET`, 404 `NotFound`) | yes (`PUT`, 200) | yes (`properties.enabled`) | yes (`DELETE` 200, then 204 for an absent rule) | one rule, then the rest; `STAND_IN_PAGE_SIZE=n` pages by `$skipToken` (added) | yes (Log Analytics) | replayed | yes (added) |
| `defender` (recorded) | Entra client credentials, then bearer (`DEFENDER_CLIENT_SECRET`) | yes (`POST`, 201, 409) | yes (Graph's stored form) | yes (`PATCH`) | yes (`PATCH` `isEnabled`) | yes (`DELETE` 204, then 404) | the fixed extract set; the held rules, `STAND_IN_PAGE_SIZE`, with `STAND_IN_LIFECYCLE=1` (added) | yes (hunting) | replayed | yes (added) |
| `crowdstrike` (recorded; worker A) | OAuth2 client credentials (`CROWDSTRIKE_CLIENT_SECRET`) | counter only | by id (canned) | canned | canned | canned | none | yes (Next-Gen SIEM jobs) | replayed | no (worker A) |
| `sentinel_one` (recorded; worker A) | `ApiToken` (`S1_API_TOKEN`) | yes (STAR rules) | by ids | yes (404 for an unknown id) | yes | yes | one page | yes (PowerQuery) | replayed | reset (worker A) |
| `sysdig` (recorded; worker A) | bearer (`SYSDIG_SECURE_API_TOKEN`) | yes (ids from 42, policies) | yes | yes (`version` required) | yes (policy membership) | yes | policies and rules by name | no query runner | no | no (worker A) |
| `mock_platform` | `MOCK_PLATFORM_TOKEN` | yes | yes | yes | no | yes | no | no | no | no |
| `misp` | `MISP_API_KEY` | events | yes | no | no | no | no | not a detection platform: `opentide share` | no | no |
| `skills` | none | not a tenant: serves the `opentidehq/skills` catalogue to `setup skills` | | | | | | | | |

## Known differences from the vendors

### New stand-ins

**Datadog.** One log event every 180 s for the 30 days before now is the whole log stream; Logs
Search and the aggregate API read it with a query parser (`source:`, `@attr`, wildcards, `AND` / `OR` /
`NOT`, parentheses) rather than Datadog's. The rule schema is checked for the members a rule needs;
Datadog's full validation is not. A stored rule gains the members Datadog fills in (`id` as
`xxx-xxx-xxx`, `version`, `createdAt`, the option defaults it reads back); `hasExtendedTitle` is
kept as sent. No historical-detection jobs (`siem-historical-detections`): a backtest of a rule the
connector replays through them is not served. No 429 unless `STAND_IN_RATE_LIMIT` is set. A backtest
of a Datadog rule is paced by the connector at four queries a minute of real time and needs a window
of three days or more, so it takes many minutes: the tests leave it out.

**Exabeam.** A rule's 404 on `GET` or `PUT` of `/rules/{id}` names the rule (`rule <id>`), which the connector reads to tell a rule's 404 from a route's; without it a lost rule is `not_reached`. The query language is the subset a correlation rule and a search use: `field:"value"`,
value lists, `RGX` / `RGXi`, `[cidr]`, `AND` / `OR` / `NOT`, wildcards; a syntax error is a 400. A
search answers from a generated event stream (one event a minute; failed logins from one address, so
a count rule alerts); `groupBy` and `COUNT(*) AS name` are answered. The connector does not read before
it writes (every redeploy is an `update`) and paces itself at 100 requests a minute of real time.
`testMode`, the sequence rules' alert rows and the context tables are not modelled; the backtest
refuses a rule with `unique_count` or a sequence as `unsupported`, as the connector does.

**Google SecOps.** The JWT assertion is decoded and its `iss`, `scope`, `aud` and `exp` are checked;
**its signature is not verified** (no RSA in the standard library), so any key the connector can sign
with works. `verifyRuleText` and rule creation run a small structural check of the YARA-L (header,
sections, balanced braces, condition variables) in place of Google's compiler. `udmSearch` reads
filter searches only (`path = "value"`, `=~ /re/`), without statistics; `legacyRunTestRule` answers one
detection per matching event whatever the `match` window. A search clause keeps the path's first element (`metadata.event_type`, not `event_type`; only a leading `$var.` is dropped). No rule revisions, no detections, no quota
(the connector paces the test run at three a minute). Run-frequency rules are Google's: a rule with a
`match` section allows `HOURLY`, `HOURLY_CUSTOMIZABLE` and `DAILY`; a single-event rule also `LIVE` and
`LIVE_CUSTOMIZABLE`.

**Bitdefender.** One list answers every read (GravityZone has no read of one rule), so the stand-in's
reads are as limited as the vendor's. Names are unique per company (`-32602` with the details text the
connector matches); at most 50 YARA rules. The five creates and deletes a minute are the connector's
own pacing: 60 creates take twelve minutes of real time whatever the tenant does, so the bulk run needs
`OPENTIDE_E2E_SLOW=1`. The connector does not read before it writes (every redeploy is an update).
Exclusions (`type: 2`) are not served.

### Recorded stand-ins: the audit

Each was read against its connector for what a lifecycle needs. Fixed means added without changing a
recorded answer: `replay_check.py` replays every cassette (status and body) and `test_existing_stand_ins.py`
runs it.

| Stand-in | Gaps found | Fixed | Left |
|---|---|---|---|
| `graylog` | (nightly) a missing definition's 404 did not name it, which the connector needs to tell a rule's 404 from a route's; `search/aggregate` did not exist; `search/messages` ignored the window, the sort and the offset (a backtest paged for ever) and held two old messages; no `GET` of a definition (drift and the unchanged check read it: `no route`); no list; ids cycled through three, so the fourth definition overwrote the first; a query with an escaped or regex parenthesis was refused as unbalanced; no state or tamper | `GET` one (`state` from `?schedule=`) and list; ids never repeat; a parenthesis check that skips quotes, escapes and `/regex/`; state and tamper; with `STAND_IN_LIFECYCLE=1`: the 404 reads `Event definition <id> doesn't exist`, `search/aggregate` answers an empty table (400 for an unbalanced query), `search/messages` honours the window, the sort, `from` and `size`, and its two messages are 30 and 90 minutes old | the 6.3 body shapes are chosen by the request's `Host` (`graylog-63.invalid`), which a URL override cannot send |
| `harfanglab` | no `GET` of a rule (a drift of a deployed rule reported it missing); a Sigma `POST` answered `sigma-<n>`, so the next `PUT` at the rule's uuid never found it (every deploy created another); a `DELETE` did not delete; no list (`doctor --live` read 404) | `GET` one and list; `DELETE` removes and a second one is 404 (a never-held id is still 204, as recorded); with `STAND_IN_LIFECYCLE=1` a Sigma rule is held under the `id` of its content; state and tamper | telemetry answers are canned rows; the names `Forbidden` and `Rejected` are refusals |
| `elastic` | `_find` answered the fixed export set, never the held rules; `kb-<count + 1>` reused a held id after a delete; every field outside four was "not in the mappings", so a rule over `host.name` could not deploy; no state or tamper | with `STAND_IN_LIFECYCLE=1`: `_find` lists the held rules, new ids never repeat, every field is mapped (a date for a timestamp, else a keyword); state, tamper, reset (the three seeded rules return) | the three seeded rules and the magic ids stay; `POST` of a held `rule_id` overwrites instead of a 409; `_find` ignores `filter` and `sort` |
| `carbon_black` | `report-<count>` reused a held id after a delete; no state or tamper | with `STAND_IN_LIFECYCLE=1` ids never repeat; state, tamper, reset | no watchlist create or delete (the connector refuses a watchlist that does not exist, so none is needed); no list of reports (the connector reads each by id); the connector rewrites the watchlist for each rule, so 60 rules take about 90 s on a debug build; the connector cannot retire a deleted rule (`--prune` reports it `skipped`: remove the report by hand), so the tenant keeps it |
| `splunk` | `count` and `offset` ignored; no state or tamper | `count` / `offset`; state, tamper, reset | the connector always speaks TLS to `url:port`, so the CLI needs the proxy |
| `sentinel` | the list was one rule and the rest, whatever the size; no state or tamper; a backtest's own queries (the oldest record, the rows and bins of a span) got the default three rows, so the retention was unreadable (`unreachable`, `query_rejected`) | `STAND_IN_PAGE_SIZE=n` pages by `$skipToken`; state, tamper, reset; with `STAND_IN_LIFECYCLE=1` the backtest's queries are answered (30 days of retention, one event or one bin of count 1 per span) | fixed Azure hosts (the proxy); a stored rule is the body as sent, without the members ARM adds (`lastModifiedUtc`, a changing `etag`) |
| `defender` | the list was the fixed extract set, never the held rules; no state or tamper; a backtest's hunting queries got the rule's own columns (no `opentide_at`) | with `STAND_IN_LIFECYCLE=1` the list is the held rules in pages of `STAND_IN_PAGE_SIZE` (default 50), and a backtest's hunting queries are answered as Sentinel's are; state, tamper, reset (the seeded rules return) | fixed Graph host (the proxy); `PATCH` replaces where Graph merges (the connector sends the whole rule); the seeded rules and the `d2`..`d9` ids stay |

`replay_check.py` keeps a short list of requests it does not hold the stand-ins to: the sentinel cassette
recorded before the `DELETE` of an absent rule became a 204 (#3913), and four golden cassettes recorded
in a scripted session on a stand-in a client had already written to (they cannot be replayed from a
fresh one; they fail the same way on the base branch).
