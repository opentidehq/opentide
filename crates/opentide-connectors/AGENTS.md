# opentide-connectors — agent guide

The connector framework (plan D-8, [ADR 0008](../../docs/internal/adr/0008-connectors-in-rust.md),
UC-4.1 [#831](https://github.com/opentidehq/opentide/issues/831)): everything opentide sends to a
tenant or to the network goes through it, but a platform plugin's own requests. UC-4.2 to UC-4.4
implement the platforms on it; UC-4.5 adds the Python plugin hook to its registry (`plugin.rs`; the
host is `bindings/python/src/plugins.rs`, the plugin API `src/opentide/plugins.py`).

| Module | What |
|--------|------|
| `http.rs` | `HttpClient`: one client per tenant, from that tenant's `HttpSettings` (TLS, CA bundle, timeout, retries, requests in flight), the run's environment and its proxies, on the build's `Transport` or the one the run installed; `request` builds a `RequestBuilder`, `send` retries, holds the in-flight limit and cancels, `bytes` reads an answer; failures map to `ConnectorError` |
| `transport.rs` | The wire under `HttpClient`: the `Transport` trait (a whole `Request` in, a whole `Response` or a `TransportFailure` out), opentide's own `Request`, `RequestBuilder`, `Response` and `http`'s `Method`, `StatusCode` and headers, never reqwest's; `ReqwestTransport` (reqwest on rustls, every target but WASI, the default) and `install` (a run's own transport: `opentide serve` asks its client to fetch, for the WASI build) |
| `tls.rs` | rustls on ring: the system's roots plus the CA bundles `SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE` and the tenant's own; `verify = false` accepts any certificate and is never turned back on by an exported bundle |
| `proxy.rs` | `--proxy`/`OPENTIDE_PROXY`, then `https_proxy`/`HTTPS_PROXY`, `http_proxy`/`HTTP_PROXY`, `all_proxy`, with `no_proxy`; lower case wins, as urllib reads them |
| `wire.rs` | What a proved connector sends by (#5276): `Wire`, one tenant's line opened under a ghost *licence* that says which request may leave given what was sent and answered; the one trusted model of the network. `tests/wire.rs` names every function that opens one or sends beside one. How to prove a connector: the `verus` skill's [`references/connectors.md`](../../.agents/skills/verus/references/connectors.md) |
| `retry.rs` | `RetryPolicy`: the one policy every retrying connector mounts (`standard`: 3 retries, 0.5 s doubling); a connection never made (DNS, refused, the proxy, the connect timeout) is retried for any method; a 408/429/502/503/504 answer for idempotent requests only (`GET`, `HEAD`, `OPTIONS`, `PUT`, `DELETE`, unless the request is marked otherwise with `Request::set_idempotent`); a read timeout, a refused certificate and any other failure never; `Retry-After` on 429/503 at most 120 s |
| `credentials.rs` | `$NAME`/`${NAME}` (opentide-workspace's `env_reference`), the 0.21.0 `$text` reading, placeholders for runs that send nothing; `Secret` prints `***`; `keys(PlatformId)`: the client and setup keys a runner checks for unset placeholders |
| `tenant.rs` | `Tenant` from a `setup` table: `ssl` words and `$VAR`, every other value a credential; `TenantLabel`; `configured`: a resolved configuration's tenants of a platform as `(name, setup)`; `default_host(PlatformId)`: where a tenant without a URL is reported unreachable |
| `tenant_codes.rs` |
| `error.rs` | `ConnectorError` and its `failure.code`; messages name `scheme://host[:port]` only, never a path, query or credential |
| `plugin.rs` | Platform plugins (UC-4.5, #835): `PluginHost` (the Python binding is the one host), `with_plugins` (the built-in platforms, then the plugins; a plugin never replaces a built-in), `unavailable` (what a host-less command line says) |
| `connector.rs` | `Deployer`, `LiveValidator`, `QueryRunner`, `ConfigurationCheck` (a plugin's own check of its rule block), `Platform` and the `Registry`; the query types every runner shares: `QueryRequest`, `QueryOutcome`, `QueryColumn`, `TimeWindow`, `LiveCheck`, `flatten`, `columns_of`, `kql_with_limit`; `lib.rs`'s `builtin()` registers the fourteen built-in platforms and `http_settings(platform, timeout)` picks each one's client settings |
| `runtime.rs` | `block_on` on the process's one runtime, for the synchronous CLI; `block_on_anywhere` for a caller inside another runtime |
| `answer.rs` | `Answer`: a tenant's answer read whole (status, type, bytes, time to headers), `exchange`; `describe_answer` for one that is not the API's JSON (a gateway's page), quoting its title or body with Rust's `{:?}` |
| `reply.rs` | The typed read of an answer (#1951): `Answer::read` reads a body as one object type (its default for JSON of another shape, `None` when it is not JSON), `lenient`/`object`/`object_or_none` are the `deserialize_with` of a member whose wrong type is a member that is not there, and `Member` keeps one as the JSON it holds (`null` apart from absent), so a platform's `Deserialize` types decode the answers its `.get("key")` chains did |
| `text.rs` | `json_text`: a JSON value from an answer as text, where a client puts it into a message or a text field (a string as it is, anything else as its compact JSON) |
| `encode.rs` | Query strings and form bodies as `requests` encodes them (`quote_plus`), through `percent-encoding`; `quote(text, safe)` for a path |
| `token.rs` |
| `entra.rs` |
| `crowdstrike.rs` | CrowdStrike (UC-4.2): its own OAuth2 token endpoint on the shared `TokenCache`, correlation rules, Next-Gen SIEM query jobs stopped when the runner stops waiting |
| `harfanglab.rs` | HarfangLab (UC-4.2): Sigma rules (`PUT`, `POST` on a 404), YARA files, telemetry searches (`shlex` words) |
| `sysdig.rs` | Sysdig (UC-4.2): Falco rules and runtime policies, `deploy_rule` with the deployment-state change it makes |
| `splunk.rs` | Splunk (UC-4.3, #833): the Python Splunk client's requests on opentide's urllib handler: saved searches (`_apply_saved_search`: looked up, created, set in two updates, deleted), one-shot searches, `search/parser`, the `server/info` reads that choose the v1 or v2 search endpoints; an HTML page in place of the API is a gateway's (`ConnectorError::Gateway`) or a proxy's |
| `carbon_black.rs` | Carbon Black Cloud (UC-4.3): cbc_sdk's requests: watchlist reports (`_deploy_to_org`), process searches (validated, started, polled, read in pages), `search_validation`; the SDK's error texts |
| `sentinel.rs` | Sentinel (UC-4.3): ARM `alertRules` (create or replace, delete, list with `nextLink`: the listing `generate extract sentinel` reads, UC-4.4e), the Entra sign-in (`entra.rs`, one token per tenant and scope: ARM's, Log Analytics'), Log Analytics queries as one REST call |
| `defender.rs`, `elastic.rs`, `sentinel_one.rs` | The platforms of UC-4.2b (#832): client, deploy calls, live check (`LiveValidator`) and query runner (`QueryRunner`) of each, request for request, on the shared query types (UC-4.2c); Elastic's Elasticsearch checks, rule preview, query text and advisories. Elastic has no `Deployer`: its deploy takes the rule's block (`deploy_rule`). The listings `generate extract` reads (UC-4.4b): Defender's `list_rules`, Elastic's `find_rules` |
| `deploy.rs`, `deploy/outcome.rs`, `deploy/driver.rs` | What `opentide deploy` sends for a rule (#1954, #2514), as pure functions the command line drives: the request each platform's `Deployer` receives, built from the rule, its planned action and the tenant (`graylog_request`, `crowdstrike_request`, `sentinel_request`, `elastic_request`, the by-uuid platforms'…), with the warnings building it raised (`Built`, `BuildWarning`) or why it could not be built (`BuildError`); `operation_of`, `resolved_table`. `outcome.rs` is the one model of how a rule's deploy ended, internal to the command line and the tenant driver (not re-exported, no stability promise): `settle(result, &Plan)` sorts the `Deployer`'s result into a `RuleOutcome` (done with what was `Applied` and its `StateChange`, refused, rule failed with the state a partial deploy left, tenant failed, interrupted); `keeps(PlatformId)` says what each platform's deployment state keeps (none, text, number) and what an answer without an id means; both enums are exhaustive so a sender that matches one cannot drop a new variant. `driver.rs` settles a result and writes the state change it makes through the workspace's `WriteFs` (`drive`, `deploy_rule`, `StateTarget`): `apply_state` is the only caller of `record_created` and `record_deleted`, and the command line renders the `Driven` it returns (`StateEffect`: recorded, forgotten, refused, no id). `tests/deploy_requests.rs` holds the Bitdefender, Datadog, Exabeam and Elastic-suppression branches no cassette reaches (not a Sysdig delete, nor Elastic's `non_enterprise`) |
| `deploy/adopt.rs`, `deploy/steps.rs`, `deploy/listing.rs` | Find before create, for every platform that adopts by marker: what each case is (`adopt`), one deploy as a value that says what to do next (`Step`: look up, send, end) with what each request rests on (`steps`, which a proved connector drives itself and `adopt::deploy` drives for the others), and the one listing per tenant per run (`Listings`, over a `Vec` of rules or a connector's own `Listed` type) |
| `sentinel_one/` | The proved half of SentinelOne (#5276): `read.rs` how the console's answers read, `listed.rs` the run's listing with what it was read from, `deploy.rs` what a deploy and a staging clean-up send, and the licences they send under |
| `misp.rs` | MISP's REST API, the subset `opentide share` speaks (UC-4.4b, #834): `MispClient` on `HttpClient` (the key in `Authorization`, JSON both ways, 30 s, TLS per block), the `Misp` trait the CLI's engine calls, answers classified into `MispCallError` with a fixed reason, never a body |
| `extract/` | What `opentide generate extract` writes (UC-4.4b, #834, #1954): a tenant's listed rules as opentide rule documents, their YAML and file names, read from the listing alone (no tenant, no file, no output). `mod.rs` holds what the platforms share (`FieldError`, `sanitize_filename`, `block_text`, `rule_yaml`, `unwritable_reason`: every file written loads as `rule::1.0`); `defender.rs` Defender's custom detections (the rule id's uuid, one file per uuid, the `microsoft_defender` block). `elastic.rs` Elastic's Kibana rules (the importer's key order, prebuilt rules as custom ones with a uuid derived from the rule id). `sentinel.rs` Sentinel's analytics rules (the listed rule read flat, opentide 0.23.0's template filled in with serde-saphyr's one-line scalars, the file's stem). The command line lists through the connector, writes the files and reports |
| `share/` | What `opentide share` knows apart from the command line (UC-4.4b, #834, #1954): `document.rs` a Tide object as sharing reads it (its text as it is, its envelope), `event.rs` the MISP Event built from it and the galaxy cluster tags it carries, `ledger.rs` the current-state ledger `.opentide/states/sharing.jsonl`, `config.rs` a destination's block with its key resolved, `engine.rs` push, preview, status and retract (probe each destination, work through the objects `--workers` at a time, the ledger written after each object that changed one) on the `Misp` trait. The calls are `misp.rs`'s; the command line (`opentide-cli`'s `commands/share/`) checks the options, loads `sharing.toml`, picks the destinations and prints the result |

## Place

domain, tier 2 (`xtask/layers.toml`): it builds on `opentide-workspace` and on
`opentide-compile` (its ordered `Json` for bodies and rows; the platforms send the bodies it
compiles). `opentide-cli` uses it (`setup skills`, `query` on every platform with a runner,
UC-4.2c and UC-4.3, and `validate query --live` through each `LiveValidator`, Elastic's rule
checks through `Elastic::checks` and `preview_rule`, and `deploy` that sends through each platform's deploy calls, UC-4.6),
and the facade's `connectors` feature wraps its traits (`opentide::connectors`).

## Invariants

- **One HTTP client crate for the workspace: reqwest 0.13**, on rustls with ring (no aws-lc-rs:
  its C build and OpenSSL licence), HTTP/1.1, no system proxy lookup. `deny.toml` bans OpenSSL.
- **Per tenant, never the first tenant's** (#742): every setting comes from the tenant's own
  `HttpSettings` and the environment the caller passes (`Environment`), never from the process
  environment directly, so two tenants, or two runs in one process, never share a proxy, CA or
  credential by accident.
- **No secret in a message, a log or a `Debug`**: `Secret` prints `***`; `error::describe` drops
  the URL from every reqwest error before reading it. Add a test to `tests/framework.rs` when an
  error gains a field.
- **A body is bytes**: `DeployRequest.body` is what `opentide-compile` wrote, so key order and
  layout reach the platform unchanged (serde_json's `Value` sorts keys; the workspace does not turn
  on `preserve_order`).
- **Bodies are serde_json's compact JSON**: a body is data, never a copy of `json.dumps`'
  layout. A string a platform reads as JSON is serde_json's too.
- **Proven against recorded HTTP**: a connector's requests are compared, in order, with the
  cassette recorded from the Python client: a JSON body as the same data (key order, spacing and
  escapes are layout; `opentide_cassette::replay::same_body`), any other body byte for byte (`opentide-cassette`,
  `tests/cassettes/`, `cargo xtask cassettes`). `tests/harness.rs` is the pattern.

## Platforms

Each platform is a module with its client (the requests), its `Platform` (the traits it
implements: no `LiveValidator` where the API cannot check a query) and `http_defaults()` (the
timeout and retries its Python client mounts). A cassette scenario per platform and operation
(`tests/cassettes/<platform>/`, a `tenant.py` stand-in built from what the Python tests mock and a
`client.py` that drives opentide 0.23.0's own client or deployer) is replayed by
`tests/<platform>.rs`, which also asserts the outcomes `client.py` printed when it recorded.

A query runner (`QueryRunner`) saves no search or rule, and stops an asynchronous search it stops
waiting for where the API can (CrowdStrike). An Elastic rule preview is the one write: its alerts
land in the preview index. Both `opentide query` with `kuery` and
`validate query --platform elastic --live`, which previews every rule, make one.

A new platform also needs a platform skill in [opentidehq/skills](https://github.com/opentidehq/skills),
whose `coverage.json` CI checks against `opentide --json info` daily; a platform the skills do not
cover fails that check and opens an issue there (the root `AGENTS.md`, definition of done item 5).

## Tests

`cargo nextest run -p opentide-connectors framework harness crowdstrike harfanglab sysdig`: `tests/framework.rs` (TLS, CA,
proxy, `no_proxy`, `--proxy`, timeouts and retries with tenants of different settings in one
run; credentials; redaction; cancellation; bodies) and `tests/harness.rs` (the
sample connector against `tests/cassettes/mock-platform/deploy.json`; a changed value fails; no
credential in any cassette).

`cargo nextest run -p opentide-connectors defender elastic sentinel_one splunk carbon_black sentinel`: each platform against its
cassettes (`tests/cassettes/<platform>/<scenario>.json`, recorded from opentide 0.23.0 against the stand-in tenant
`tenant.py` beside them), the inputs the Python client was given in `tests/fixtures/<platform>.json` (written by
`client.py fixture`; Splunk's deploy steps by `cargo run -p opentide-connectors --example splunk_client -- fixture`, and its `splunk/deploy` cassette is recorded from that example, #1657); a changed value fails.

The SDK platforms (UC-4.3) are recorded from the SDKs themselves: the stand-in tenants answer as
the SDK expects (Splunk's Atom feeds, cbc_sdk's search jobs, MSAL's OpenID configuration), and
`client.py` fixes what the SDK draws at random (cbc_sdk's report stamp, MSAL's and azure-core's
request ids), as the Rust tests pass the same values. A key the redaction treats as a secret (`code`,
`token_endpoint`) reads `REDACTED` in a replayed answer: the tests expect it.
