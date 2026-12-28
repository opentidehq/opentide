# Oracles

CI-only checks that compare the opentide engine with the parser each query language is defined by. They answer one question: where does our engine disagree with Microsoft or Splunk, and is every disagreement known?

| Language | Reference | Runs as | Job |
| --- | --- | --- | --- |
| KQL | Microsoft Kusto.Language 12.4.1 (`KustoCode.Parse`, `GlobalState.Default`) | `kusto/`, a NuGet-locked .NET 10 console tool | `oracle.yml` → Kusto.Language |
| SPL | Splunk Enterprise 10.6.1 `search/parser` REST endpoint, `searchbnf.conf` | `splunk/splunk:10.6.1` service container | `oracle.yml` → Splunk |
| ES\|QL | `@elastic/esql` 4.33.0 (`Parser.parseErrors`) | `elastic/esql.cjs`, npm-locked in `elastic/package-lock.json` | `oracle.yml` → Elastic and Lucene |
| EQL | Elasticsearch `EqlBase.g4` at `2c85bbdf`, generated with antlr-ng 1.0.10 (the grammar has no actions) | `elastic/eql.mjs` | `oracle.yml` → Elastic and Lucene |
| Kibana KQL (`kuery`) | Kibana `grammar.peggy` at `ea2712af`, compiled with peggy 5.1.1 | `elastic/kuery.cjs` | `oracle.yml` → Elastic and Lucene |
| Lucene | Lucene 10.5.2 `QueryParser` (the version Elasticsearch pins), leading wildcards on | `elastic/LuceneOracle.java` | `oracle.yml` → Elastic and Lucene |
| Lucene, Graylog | Graylog 7.2.2 and 6.3.5 `POST /api/search/validate` (`status` OK, WARNING or ERROR) | `graylog/probes.py`, with `OPENTIDE_GRAYLOG_URLS` (comma-separated base URLs), `OPENTIDE_GRAYLOG_USER` and `OPENTIDE_GRAYLOG_PASSWORD`; it records `testdata/oracles/graylog/expected.tsv` (`--write`) or compares with it | locally; `crates/opentide-lucene/tests/graylog_verdicts.rs` holds the Graylog dialect to the recorded verdicts in `cargo test`, with its exceptions listed there |
| Lucene, Carbon Black Cloud | A Carbon Black Cloud tenant's `processes/search_validation` (`valid`, `invalid_message`, `error_offset`), as cbc_sdk's `validate_process_query` calls it | `oracle.py carbon_black`, with `OPENTIDE_CBC_URL`, `OPENTIDE_CBC_ORG_KEY` and `OPENTIDE_CBC_TOKEN` (`<api secret>/<api id>`, `org.search.events` READ) | `oracle.yml` → Carbon Black Cloud, weekly and on demand; the job is skipped without the secrets and never runs on a pull request |
| Falco | `falco --validate`: Falco 0.45.2 (libs 0.26.1), `falcosecurity/falco:0.45.2`, with the three default rules files of `falcosecurity/rules@e7b066bf` loaded | `falco/oracle.py`, one Falco process per case in one container | `oracle.yml` → Falco 0.45.2; see [Falco](#falco) |
| CQL (CrowdStrike) | None in CI. CQL is closed source: there is no parser to port, LogScale self-hosted needs a licence key and Kafka, and Community Edition sign-up closed in 2024. A tenant is the only reference: LogScale's GraphQL `validateQuery` (diagnostics without positions), or a Next-Gen SIEM query job that fails with HTTP 400 | — | the engine follows CrowdStrike's published grammar and function reference, measured on 2,846 public queries; see [docs/engine/CQL.md](../../../docs/engine/CQL.md) |
| Exabeam Query Language | None in CI. Exabeam's search language is closed source: Exabeam publishes no grammar and no parser, and the only reference is a tenant's Search API (`POST /search/v2/events`, which `opentide validate query --live` calls). The specification's reference checker (`scripts/engine/exabeam_language.py` in opentidehq/specifications) stands in: its verdicts on every conformance query are recorded in `crates/testdata/conformance/exabeam/reference.json` (`scripts/engine/sync_exabeam_conformance.py`) and held by `cargo test` | — | measured on Exabeam's 2,371 published correlation rules, which may not be redistributed; see [docs/engine/EXABEAM.md](../../../docs/engine/EXABEAM.md) |
| YARA | YARA-X 1.23.0, the language (#1225) (the `yara-x` wheel: `Compiler.add_source`, `build`) | `yara/oracle.py`, each verdict in a child process with 2 GB and 20 s | `oracle.yml` → YARA-X; see [YARA](#yara) |
| Datadog search syntax | VRL's Datadog search grammar (vectordotdev/vrl `src/datadog/search/grammar.pest` at `1e3e2e8a`, v0.39.0, MPL-2.0; SHA-256 pinned), compiled with pest 2.8.3. VRL is the library behind Datadog's Observability Pipelines: its grammar is the pipelines' dialect, so the comparison is accept-or-reject only. Datadog publishes no grammar for log search, and Cloud SIEM's `POST /rules/validation` (`validate query --platform datadog --live`) is the tenant reference | `datadog/oracle.py`, which builds `datadog/` (a pest tool outside the workspace) | `oracle.yml` → VRL (Datadog); see [Datadog](#datadog) |
| S1QL (SentinelOne) | SentinelOne's `pq_lint.py` 1.2.3 (`Sentinel-One/ai-siem` at `f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a`, AGPL-3.0; SHA-256 `562a304836e907d6e64e2272e2765c1a8ce8888cb062c272183f2c5f1d7d3ba4`), stdlib-only Python, and, for hunts, the queries SentinelOne ran on a tenant (`pq_live_cases.json`, same commit, SHA-256 `95723f3e55274a4346e77aceb708b09677b2986e61d9c9ba2c6912c01390d6ee`); both fetched at run time and never vendored. SentinelOne publishes no grammar or parser and no tenant exists for opentide, so this offline linter, each rule a behaviour measured on a live tenant, is the specification's reference ([`specs/languages/s1ql-1.0.md`](https://github.com/opentidehq/specifications/blob/development/specs/languages/s1ql-1.0.md), "The oracle"). It is a linter, not a parser: the comparison is error against error, by the specification's pairing | `s1ql/oracle.py`, which runs `pq_lint.py` as a child process | `oracle.yml` → pq_lint (S1QL); see [S1QL](#s1ql) |
| Sigma | pySigma 2.5.x (LGPL-2.1: a test tool, never shipped; 2.5.0 measured): pySigma loads a file exactly when the engine reports no error, on every rule of `SigmaHQ/sigma`'s `rules*/` at `5ba74f21` (3,807, Detection Rule License 1.1, fetched at CI time and never vendored) and every file of `crates/testdata/conformance/sigma/` | `sigma/oracle.py`, in process (pySigma) and through `opentide-lsp analyze --language sigma` | `oracle.yml` → pySigma; see [Sigma](#sigma) and [SIGMA.md](../../../docs/engine/SIGMA.md) |
| Sigma's meaning | pySigma 2.5.x and `pysigma-backend-elasticsearch` 2.3.0 (LGPL-2.1: test tools, never shipped): on the same `SigmaHQ` rules, the module of a rule and the module of the EQL and ES\|QL query written for it find the same events in logs made from the rule, and the values that the two read from a rule are the same | `sigma/meaning.py`, on the reference evaluator of `specs/mir.md` | `oracle.yml` → pySigma; see [Sigma](#sigma) |
| YARA-L (Google SecOps) | None offline. Google publishes no grammar, compiler or reference parser for YARA-L; the only reference is a tenant's `verifyRuleText` (Chronicle API v1, `POST <endpoint>/v1/projects/<p>/locations/<l>/instances/<i>:verifyRuleText`, permission `chronicle.rules.verifyRuleText`), which compiles a rule without creating it | — | none yet; see [YARA-L](#yara-l). The engine follows yara-l-1.0 and Google's pages, measured on chronicle/detection-rules' 410 community rules ([docs/engine/YARAL.md](../../../docs/engine/YARAL.md)) |
| Tide YAML | Pydantic models of this repository's `opentide` package (`src/opentide`) | `crates/opentide-schema/tests/oracle/` (`from_node_table.py`, `objects_table.py`) | `cargo test -p opentide-schema` (`from_node_table.rs`), `tests/test_models/test_native_models.py` |
| EQL, ES\|QL, Lucene | A live Elasticsearch (8.19 and 9.x release images) | `elasticsearch/`, a throwaway container | `oracle.yml` (8.19.23 and 9.5.5), and locally for the other lines; see [Live Elasticsearch](#live-elasticsearch) |

Tide YAML's oracle is the Pydantic models of `opentide-schema`'s table tests (the row above); configuration TOML's is `config_table.py` beside them. The Elastic references are fetched at CI time: the npm packages from `elastic/package-lock.json` (`npm ci --ignore-scripts`), and `EqlBase.g4`, `grammar.peggy`, and the Lucene jars by URL with a pinned SHA-256 (`FETCH` in `oracle.py`), cached in `elastic/.cache/`. None of them is committed. CQL and the Exabeam Query Language have none (their rows above say why). Later languages (Sigma) get an oracle when they get an engine; see `.agents/skills/add-language/SKILL.md`.

## What is compared

Each check states how much it compared (`scripts/ci/compared.py`) and fails below its minimum in
`scripts/ci/minimums.toml`: per language and source (the repository, `elastic/detection-rules`,
SigmaHQ), so a source that vanishes fails. The repository is one source: a small folder of it can go
unnoticed here, and is a deletion for the review of the change that makes it. The weekly feed is not held to them.

`oracle.py` gathers every query in the corpus:

- `crates/testdata/corpus/<lang>/*` (fixture tag line removed, as `corpus_gate.rs` does)
- `crates/testdata/conformance/external/<lang>/*`, including the `.broken.` twins
- `crates/testdata/conformance/perf/*`
- `crates/testdata/conformance/columns/*` (KQL: one column or type error each)
- `crates/testdata/oracles/<lang>/*`, one probe per form real detections use
- every `configurations.{sentinel,microsoft_defender,splunk}` query in a Tide rule under `crates/testdata/` (and the legacy `configurations.splunk.search`), and every `response.procedure.searches[]` query whose `system` is one of those platforms, as YAML loads them (folded, quoted). A drilldown search is not a query
- Elastic: `configurations.elastic.query` and `threat.query` in the language their `type` and `language` select, `response.procedure.searches[]` entries with `system: elastic` and a `language`, the verdict tables `crates/testdata/conformance/external/{lucene-queryparser,kuery-opensearch-dashboards}/cases.tsv`, and, when `OPENTIDE_DETECTION_RULES` names an `elastic/detection-rules` checkout (CI pins one), every rule and single-language hunt in it

Each query runs through `opentide-lsp analyze` and through the reference.

Carbon Black Cloud (`carbon_black`) gathers its own corpus: `crates/testdata/conformance/external/lucene-carbon-black/*` with the twins, the probes in `crates/testdata/oracles/carbon_black/`, and every `configurations.carbon_black_cloud.query` and `system: carbon_black_cloud` hunt in a Tide rule under `crates/testdata/`, with its lines joined as deploy joins them. Ours runs `opentide-lsp analyze --platform carbon_black_cloud` and rejects a query on an error-severity syntax code or a `cbc_unknown_field`; the tenant rejects it when `valid` is false. Disagreements go in `[[carbon_black]]` entries of `exceptions.toml`.

**Verdicts.** Ours rejects a query when it reports `kql_parse_error` or `kql_unknown_operator` (for SPL `spl_parse_error`, `spl_unknown_command`, `spl_command_arguments` or `spl_type_mismatch`, at any severity: an unknown command is a warning because an app may provide it, but Splunk without that app rejects it; for the Elastic languages, an error-severity syntax code from `REJECT` in `oracle.py`, which leaves out checks Elasticsearch makes after parsing). The reference rejects it when it reports an error. A query where they differ must be listed by path in `crates/testdata/oracles/exceptions.toml`. A `.broken.` fixture the reference accepts always fails: its injected fault breaks nothing. A probe in `crates/testdata/oracles/<lang>/` is a valid detection form, so any error-severity diagnostic from ours on it fails too (an unknown table or function there is a false positive).

**KQL columns and types.** `KustoOracle semantic` analyzes every KQL query against a database `oracle.py` builds from the engine's own catalogs (the Azure Monitor tables, the hand-written columns, the standard Log Analytics columns, the ASIM parsers). Every `kql_unknown_column` and `kql_type_mismatch` ours reports must be an error Kusto.Language reports too: the name it does not know, or KS106/KS107 for an operator it does not define for the types. Each fixture in `crates/testdata/conformance/columns/` must make ours report one, so the check is never vacuous. The reverse is not compared: ours stays silent on purpose wherever a column may exist that the catalog does not list (`docs/engine/kql/columns.md`).

**Names.** KQL: `data/catalogs/kql/core/functions.toml` and `evaluate-plugins.toml` against the functions, aggregates and plugins in Kusto.Language's `GlobalState.Default`, plus any name ours flags `kql_unknown_function` that Kusto.Language knows. SPL: `data/catalogs/spl/commands.toml` against the `*-command` stanzas and aliases in `searchbnf.conf`, plus any name ours flags `spl_unknown_command` that Splunk knows. Every disagreeing name must be listed.

A listed path or name that no longer disagrees fails as stale, so the exceptions file is the exact ledger of known gaps. Fix a gap and delete its entry in the same change. When a check fails, the output ends with the unlisted items as TOML to start from.

## Splunk setup

The parser expands macros and resolves data models, so `oracle.py` defines them in the container first:

- macros from `splunk/macros.toml`. ESCU macros are copied from `splunk/security_content` (Apache-2.0); CIM helpers are one-line stand-ins. Any `` `<detection>_filter` `` macro is defined as `search *`, which is what ESCU generates.
- data models built from `data/catalogs/spl/datamodels.toml`, one dataset per entry with its fields. A data model the catalog lacks is a real disagreement.

Text that does not start with `|` is sent as `search <text>`, which is how Splunk runs authored SPL (`docs/engine/spl/README.md`). The engine sees the authored text unchanged.

## Running locally

Both are optional. `scripts/engine/ci-oracle.sh` skips a language whose reference is missing unless `OPENTIDE_ORACLE_REQUIRED=1`.

```bash
# KQL: needs the .NET 10 SDK, cargo and PyYAML
bash scripts/engine/ci-oracle.sh kql

# SPL: needs Docker. Starting the container accepts the Splunk General Terms.
eval "$(bash scripts/engine/oracles/splunk/start.sh)"
bash scripts/engine/ci-oracle.sh spl
```

```bash
# Lucene's regexps: needs java and cargo
bash scripts/engine/ci-oracle.sh regexp

# Lucene, EQL and ES|QL on public rules too, as CI does: without a checkout, its
# queries are left out, and the run says so
pip install pyyaml pysigma==2.5.0 pysigma-backend-elasticsearch==2.3.0
export OPENTIDE_SIGMA_RULES=<SigmaHQ/sigma> OPENTIDE_DETECTION_RULES=<elastic/detection-rules>
bash scripts/engine/ci-oracle.sh lucene eql esql
```

`regexp` (`elastic/regexp.py`) writes 20,000 `/regexp/` bodies from a fixed seed and holds the
engine's verdict on each (accepted, invalid, too complex) to Lucene 10.5.2's and 9.12.0's, the ones
Elasticsearch 9.x and 8.19 ship.

## Every short query

`short.py` compares every short query a language can write, where the corpora and the fuzzers visit
its grammar unevenly (`where not a` was refused through 1.4.1). `short.toml` holds one small
alphabet per construct; the script writes out every sequence of up to `length` of its tokens, up to
670,000 queries a language, and asks the vendor's parser and the engine about each. One process per
side reads them line by line: `lines` for `kusto/`, `-` for the Elastic and Lucene runners, and
`crates/opentide-analysis/examples/verdicts.rs` for ours. These five languages take about three
minutes, on the nightly. A running Splunk answers about a hundred a second over its REST API, so
SPL's alphabets are smaller and take about seven. Splunk also refuses what a command does not
take (`dedup a a`) and what has the wrong type (`eval x=a==b`), and so must ours
(`spl_command_arguments`, `spl_type_mismatch`). A construct with `acceptances_only` compares only the
queries that the vendor accepts.

```bash
python3 scripts/engine/oracles/short.py kql                       # needs dotnet
python3 scripts/engine/oracles/short.py kuery lucene esql eql     # needs node and java
eval "$(bash scripts/engine/oracles/splunk/start.sh)"             # needs docker
python3 scripts/engine/oracles/short.py spl
```

A query fails when ours reports a syntax error and the vendor accepts it, or when the vendor refuses
it and ours reports no error at all. Only the shortest are printed. A difference kept on purpose is
a pattern under `short` in `exceptions.toml`, with the reason and `ours`; a pattern that matches a
query both accept, or no difference, fails too. **Fix a difference before you list it**: the vendor's
parser is the definition, unless a live engine says otherwise. When the engine learns a new form, add
its words to an alphabet.

## The weekly feed

`OPENTIDE_ORACLE_FEED=<folder of <language>/<entry> files>` turns an oracle into a feed (`feed.py`):
the engine and the reference are compared on those entries only, with no ledger, no names and no
recorded verdicts, and a disagreement is printed and written to
`$OPENTIDE_ORACLE_FEED_REPORT/oracle-feed-<language>.json`, never failed on. The weekly fuzz run
(`.github/workflows/engine-fuzz-weekly.yml`) feeds KQL, Kibana KQL, Lucene, YARA and Falco the corpus
entries the nightly grew in the week, through oracle.yml's `feed` input. The other oracles say they
have no feed.

The feed reads no ledger of its own, but the weekly summary and its issues do
(`scripts/ci/weekly_fuzz.py`): a disagreement is **known**, and opens no issue, when the fed
query is the text of a file an `exceptions.toml` entry lists in `paths`, or when it belongs to a
**class** that an entry lists with `codes` and `ours` (a feed row carries the diagnostic codes the
engine reported, any severity): the engine's verdict is the entry's `ours` and it reported one of
the `codes`. List a class only when the entry's reason holds for every such query.

## Live Elasticsearch

The Elastic oracles in `elastic/` (Elasticsearch's EQL grammar, `@elastic/esql`, Kibana's kuery grammar, Lucene's classic query parser) answer "does it parse". Most of what the EQL and ES|QL engines check happens after parsing: the Verifier's argument types, field-to-field comparisons rejected when a filter becomes a query, the per-release grammar of each 8.19 and 9.x line, `runs` and `until` rules, the expression-depth guard, regular expressions compiled on a shard, and what `query_string` throws with `lenient` on or off. Only a running cluster answers those, so this is a third kind of reference: a release image of Elasticsearch, started on this machine.

```bash
eval "$(bash scripts/engine/oracles/elasticsearch/start.sh 9.3.0)"      # any tag of the official image
python3 scripts/engine/oracles/elasticsearch/run.py --language eql DIR    # or esql, lucene
python3 scripts/engine/oracles/elasticsearch/probes.py                    # the recorded probes
python3 scripts/engine/oracles/elasticsearch/esql_catalog.py              # data/catalogs/esql versions vs this release
```

`start.sh` pulls `mirror.gcr.io/library/elasticsearch:<tag>`, falling back to Docker Hub and then `docker.elastic.co` when a registry refuses after its retries (set `ES_IMAGE` to use one registry only), binds 127.0.0.1 only, runs single-node with security off, a basic licence (EQL and ES|QL are basic features), a 1 GB heap, ML off and disk watermarks off. Set `ES_PORT` to run two releases side by side.

**Fixture.** `run.py` waits for cluster health yellow, then creates `opentide-ecs` (alias `o`) mapped from `data/catalogs/ecs/fields.json`, so the Verifier sees real ECS types, and an empty `opentide-unmapped` (alias `u`) for files named `*.unmapped.*`. `object` and `nested` entries are not mapped themselves (a nested parent's children become plain object fields), and `match_only_text` children of keyword fields become multi-fields, as in ECS. `--extra-mapping` adds `{"field": "type"}` pairs.

**Requests.** EQL: `POST o/_eql/search` with `size: 1`. `size: 0` lets the planner answer with an empty result before it translates the filter, which hides the field-to-field comparison error; the index holds no documents, so `size: 1` costs nothing. ES|QL: `POST /_query`. Every `FROM` / `TS` source list is rewritten to the alias in place: the pattern list is blanked to spaces and its first characters become `o` (keeping a `cluster:` prefix and a `::selector`), so every line and column Elasticsearch reports matches the authored text. `x.esql.params.json` beside a file is sent as `params`. Lucene: a `query_string` search with `size: 0`, `default_field: *`, `allow_leading_wildcard: true`, and `lenient: false`; a fourth column repeats the verdict with `lenient: true`, which is how detection rules run (`--lucene-verdict strict|lenient` prints one verdict in the three-column format).

**Verdicts.** `OK`, or `ERR` with Elasticsearch's error type and reason. A problem that exists only because the fixture is not a real cluster is `OK` with an `unverified:` note: `Unknown column [x]` where `x` is not mapped in the fixture, `No matches found for pattern` that matches no mapped field, an unknown index, enrich policy, lookup index, or inference endpoint, and the cross-cluster licence check, and a command that needs a licence above basic (`CHANGE_POINT`). `Unknown column [x]` for a mapped `x` is an error: the query itself dropped the column (`KEEP`, `STATS`, a misspelt `EVAL` name). Parse errors (`parsing_exception`), every other Verifier problem, and errors raised while a shard builds the query (`query_shard_exception`, the EQL comparison-against-fields error) are `ERR`. Both Verifiers stop after unresolved names, so an `unverified` query may hide a type error behind them. Lucene has no such note but the same blind spot: `query_string` builds nothing, so checks nothing (not even a regexp), for a field the index does not map. A `circuit_breaking_exception` is the fixture's 1 GB heap, so it is `unverified` too; `--skip-larger` keeps a huge query (9.3.0 runs out of heap on a 250 KB SigmaHQ Lucene query) from killing the node.

`--assume-unmapped` retries such a query: EQL marks the unmapped fields optional (`?field`, null), ES|QL maps them as `keyword` in a side index, and Lucene maps every unmapped `field:` as `keyword` before it runs. Problems that name an assumed field stay `unverified`; the note starts with `assumed:` either way. Use it for corpora written against non-ECS fields (SigmaHQ conversions), not for probes.

**`KQL()` verdicts.** `kql_verdicts.py --old URL --new URL` sends the queries of `crates/testdata/oracles/elasticsearch/kql-verdicts.tsv` to an 8.19 and a 9.2 or later cluster inside ES|QL's `KQL()` and compares the rows each returns with the recorded ones (8.19.8 and 9.2.0; `--update` records). `crates/opentide-kuery/tests/elasticsearch_verdicts.rs` holds the engine to them without a cluster.

**Probes.** `crates/testdata/oracles/elasticsearch/<topic>/` holds one minimal query per file for each behaviour the engines encode from Elasticsearch's source (EQL argument types and field comparisons, `runs`, `until`, comments, regex, depth; ES|QL syntax gates; Lucene fuzziness, regexp, and leniency). `expected.tsv` records each probe's verdict per release line (recorded on 8.19.23, 9.0.8, 9.1.10, 9.2.8, 9.3.8, 9.4.8, and 9.5.5; 9.3.0 differs on the EQL and ES|QL expression-depth probes, which it accepts); `probes.py` fails when the running release disagrees and `--update` records a new line. `esql_catalog.py` sends one query per command, function, alias, and cast in `data/catalogs/esql/` and prints every name whose `versions` list disagrees with the release. `crates/opentide-analysis/tests/live_elasticsearch_probes.rs` holds the engines to `expected.tsv` without a cluster: a probe every release rejects needs an error, one every release accepts must have none, and one only some releases accept needs a non-error diagnostic. Its `EXCEPTIONS` list (mapping-dependent probes, 9.6-only syntax) must stay exact. `scripts/engine/sync_esql_catalog.py` folds live catalog findings into `versions` (`LIVE_FUNCTION_RELEASES`, and no `date` cast on 9.0).

Nothing from this reference is shipped or vendored; the image is pulled at run time.

## Not shipped

Kusto.Language, Splunk, Splunk SDKs, the Elastic and Lucene references, the `yara-x` compiler crate, `yara-python` and SentinelOne's `pq_lint.py` never enter a release artifact. `ci-oracle.sh` fails if a shipped manifest depends on one, and the release pipeline (`.github/workflows/release-pipeline.yml`, also run as ci.yml's dry run in its full set and on a pull request that changes the release's inputs) runs `scripts/engine/license-scan.sh` over every artifact (unpacking zips and `.crate` files) before it attaches or publishes them.
Kusto.Language, Splunk, Splunk SDKs, the Elastic and Lucene references, the `yara-x` compiler crate, `yara-python` and pySigma never enter a release artifact. `ci-oracle.sh` fails if a shipped manifest depends on one, and the release pipeline (`.github/workflows/release-pipeline.yml`, also run as ci.yml's dry run in its full set and on a pull request that changes the release's inputs) runs `scripts/engine/license-scan.sh` over every artifact (unpacking zips and `.crate` files) before it attaches or publishes them.

## Falco

`falco/oracle.py` runs every case through the real Falco and through the engine, and compares them. A case is one Falco rule: a condition, its output, exceptions, the macros and lists it defines, or a tuning (`append_to_rule`). It becomes a Falco rules file (its lists and macros as real `- list:` / `- macro:` items, so Falco resolves them itself, then the rule or an `override: append` of a default rule) and an opentide rule with the same `configurations.sysdig` block, which `opentide-lsp analyze --blocks` checks: `validate`'s findings (the block's `sysdig_*` constraint codes are its model check's, named in one `schema_validation` finding, each counted as its own error), the queries' analysis, and the block advisories `opentide lint` reports (UC-2.6, #821). Falco validates each file with the three default rules files loaded first (`falco_rules.yaml`, `falco-incubating_rules.yaml`, `falco-sandbox_rules.yaml`), in its own process: a load failure carries over to the files after it in one run.

A case agrees when Falco loads it exactly when the engine reports no error (`falco_*` or the block's `sysdig_*` constraint codes), and when Falco's `LOAD_NO_EVTTYPE` matches the engine's `falco_no_evttype`. The corpora are `crates/testdata/oracles/falco/cases.yaml`, one or more cases per row of `docs/engine/FALCO.md`, and the conditions of the Falco default rules (`crates/testdata/conformance/external/falco/syscall/`) with their broken twins.

Two differences are documented, and the oracle counts them apart: Falco OSS refuses a macro or list it does not define (`Undefined macro`), and an append to a rule it does not have; on a Sysdig tenant either may be one Sysdig manages, so the engine warns (`falco_unknown_macro`, `falco_unknown_list`, `falco_unknown_rule`). Nothing else is allowed to differ. A case may also list `engine_warnings` it requires (`sysdig_list_self_reference` on a list naming itself), which Falco has no code for.

Pins: Falco `0.45.2` (the `falcosecurity/falco` image), rules `falcosecurity/rules@e7b066bfbc8d81226ca5fa3e95ffd4dee38a2428`. Bump both in `oracle.yml` and here together. Plugin sources (`k8s_audit`, `aws_cloudtrail`, ...) are not compared: the image ships only the container plugin.

```bash
python scripts/engine/oracles/falco/oracle.py --rules ../falcosecurity-rules --docker falcosecurity/falco:0.45.2 --report report.json
```

## YARA

`yara/oracle.py` makes three checks, with the pin `yara-x==1.23.0` (it refuses another version). YARA-X is the language (#1225); libyara (`yara-python`) is no oracle any more:

1. Every YARA-X verdict recorded in `crates/testdata/conformance/yara/cases.json` (1,766 cases from YARA-X's `lib/src/tests/mod.rs` and compiler `errors`/`warnings` suites, libyara's `tests/test-rules.c` and opentide's own module cases, written by `scripts/engine/sync_yara_conformance.py`) is what the live wheel says. `crates/opentide-yara/tests/conformance.rs` holds the engine to those verdicts in every `cargo test`, so the oracle only keeps them honest. The `libyara` column is what the script recorded with `yara-python` 4.5.4; only the portability check's test reads it, and the oracle does not re-check it.
2. Every YARA file of the repository (`crates/testdata/corpus/yara`, `crates/testdata/conformance/external/yara` with its `.broken.` twins, YARA-X's parser suite in `crates/testdata/conformance/yara-x/parser`) goes through `opentide-lsp analyze --language yara` and the wheel.
3. Constant conditions generated from a seed (`--seed`, `yara/constants.py`): the engine reports an error exactly when YARA-X refuses one, and each expression it calls always true or always false is so in YARA-X. It must decide at least 80% of the plain comparisons, and an `analyze` that exits non-zero or prints no diagnostics fails the run.

A file agrees when the engine reports an error exactly when YARA-X refuses it (`yara_empty_signature` aside: YARA-X compiles a file of private rules). A disagreement fails unless a `[[yara]]` entry of `crates/testdata/oracles/exceptions.toml` lists it with `check = "yara_x"`; `conformance.rs` reads the entries whose paths are `cases.json#<origin>`, and `check = "portable"` excuses a case its portability test (a refusing profile, on a case both engines compile) disagrees on. A listed path that agrees fails too.

Neither package ships: `scripts/engine/ci-oracle.sh` refuses the `yara-x` compiler crate (and its `wasmtime`) or `yara-python` in a shipped manifest, and `scripts/engine/license-scan.sh` in a release artifact. The engine parses with `yara-x-parser`, which is not the compiler.

```bash
pip install yara-x==1.23.0
cargo build -p opentide-lsp
python3 scripts/engine/oracles/yara/oracle.py --report report.json
```

## Sigma

`sigma/oracle.py` compares, per file, "pySigma loads it" with "the engine reports no error". It refuses a pySigma that is not 2.5.x, and a SigmaHQ checkout that is not at the pinned commit (`SIGMAHQ_COMMIT`, `5ba74f21`, the one the specification's counts are of).

- **pySigma loads a file** when `SigmaCollection.from_yaml(text, collect_errors=True)` collects no error, on the collection or on a rule, and every condition of every detection parses (`SigmaCondition.parsed`, which a backend runs on conversion: an unknown identifier, a pipe aggregation and a selector that matches nothing are refused there, not at load). Any exception is a refusal.
- **The engine reports an error** when `opentide-lsp analyze --language sigma` (with `--platform harfanglab` for a fixture named `<name>.harfanglab[.warning].sigma`) prints a diagnostic of severity `error`. Every other file is read under the standard dialect.
- **Files:** every `*.yml` under SigmaHQ's `rules*/` directories (`--sigma <checkout>`), and `crates/testdata/conformance/sigma/{valid,invalid}/*.sigma`. `--fixtures-only` runs the second set alone.

At the pin, pySigma 2.5.0 and the engine agree on all 3,807 rules and on the fixtures, but for those that differ on purpose. These are `[[sigma]]` entries of `crates/testdata/oracles/exceptions.toml`, each with a `check`. Among them: `sigma_duplicate_key` (`engine_stricter`: PyYAML keeps the last of a repeated key, the engine reports it), `sigma_modifier_unsupported.harfanglab` (`engine_stricter`: HarfangLab's tenant refuses a modifier outside its list, pySigma has no dialect), `sigma_comparison_decimal.harfanglab` (`engine_stricter`: HarfangLab's tenant refuses a decimal with a comparison modifier, #4220; pySigma has no dialect and loads it), `sigma_aggregation.harfanglab.warning` (`pysigma_stricter`: an aggregation other than `count()` is a warning under the dialect, an error in pySigma), `sigma_modifier_combination.harfanglab.warning` (`pysigma_stricter`: a value beside `version` that is not a quoted version, such as an unquoted `3.10`, is a warning under the dialect, #4303; pySigma has no `version` modifier and refuses the rule) and the valid `upper-case-keywords.harfanglab` (`pysigma_stricter`: the dialect reads upper-case `AND` and `OR` as keywords, #4206; pySigma refuses them). `sigma_parse_error.harfanglab` names a search `not` in a condition (`engine_stricter`: the word is reserved, and pySigma reads it). The other `sigma_parse_error` differences the specification lists (an explicit or non-scalar key, nesting past the ceiling) have no file yet. An `engine_stricter` entry also lists the engine's `error_codes`, so another error on a listed file is not hidden; a listed path that agrees fails, as in the other oracles.

pySigma is installed with `pip` in CI only: `scripts/engine/ci-oracle.sh` fails a shipped manifest that names it, and `scripts/engine/license-scan.sh` a release artifact that holds its wheel or loader.

```bash
pip install 'pysigma>=2.5,<2.6'
git clone https://github.com/SigmaHQ/sigma && git -C sigma checkout 5ba74f214919cf937f1f1c37ea0044940913eca0
cargo build -p opentide-lsp
python3 scripts/engine/oracles/sigma/oracle.py --sigma sigma --report report.json
```

### What a rule means

`sigma/meaning.py` compares two readings of each rule (#5115). It is evidence about the specification's reference implementation, not a measurement on a vendor's engine.

- **The same logs.** It lowers the rule (`opentide-lower`, `sigma`) and the query that `EqlBackend` and `ESQLBackend` write for it with no processing pipeline (our EQL and ES|QL lowerings were measured on Elasticsearch). `logs.py` makes events from pySigma's parsed rule: one for each way to meet the condition, and for each of those the events that differ in one test, lack a field, have the other letter case or text around them, or hold a list. For each test of the condition (a sample of 300 events where a rule has many) it adds an event that is found because of that test alone and one that is not, so a value, a field or a part under a `not` that went missing shows. The reference evaluator runs both modules. They agree when some choice of the open values of the Sigma profile gives the events of the query.
- **Every other difference has a cause** in `sigma/meaning.toml`, one entry for each cause and backend. Each is a repair of the query's text, or of the types of the events (`sigma/repairs.py`), and a difference is explained only where the repaired side agrees. A difference that no repair explains fails, and so does an entry that explains nothing.
- **The values alone** (`sigma/values.py`): pySigma's parsed values, after its modifiers, are the constants of our module, on the same rules and on 1,500 random ones.

A rule that a backend refuses, or whose module has a box on either side (keywords, placeholders, a pattern that the query's language cannot write), is counted and not run. Run it with the two packages installed and the checkout below; `--every 20` runs a part while working on it.

```bash
pip install 'pysigma>=2.5,<2.6' pysigma-backend-elasticsearch==2.3.0
python3 scripts/engine/oracles/sigma/meaning.py --sigma sigma --report report.json
```


## YARA-L

There is no offline reference. Google SecOps compiles YARA-L only in a tenant, and its documentation has no grammar. The checks the engine makes are the ones yara-l-1.0 derives from Google's pages; Google's community rules (chronicle/detection-rules, `crates/testdata/conformance/external/yaral/`) stand in for verdicts: a rule Google publishes is taken to compile, and each `.broken.` twin carries a fault Google's pages say the compiler refuses.

An opt-in tenant job is the planned reference, as the Carbon Black Cloud job is: a `yaral` mode in `oracle.py`, run weekly and on demand by `oracle.yml` only when a sandbox tenant's secrets are set, never on a pull request. It would send each rule of the corpus (the community rules, their twins, the `rule` fixtures under `crates/testdata/corpus/yaral/`, and every Google SecOps block of a Tide rule under `crates/testdata/`, assembled as deploy assembles it) to `verifyRuleText` and compare: the tenant rejects a rule when the response has no `success: true` or holds a diagnostic with `severity: ERROR`; ours rejects it on an error-severity `yaral_*` code. Every disagreement would be a `[[yaral]]` entry of `exceptions.toml`. Searches would go through `validateQuery`. The job needs, as secrets of the workflow and never in the repository: `OPENTIDE_SECOPS_ENDPOINT` (`https://<location>-chronicle.googleapis.com`), `OPENTIDE_SECOPS_INSTANCE` (`projects/<project>/locations/<location>/instances/<customer id>`), and a service-account key with only `chronicle.rules.verifyRuleText` (and `chronicle.events.validateQuery`) on a sandbox instance. A tenant resolves reference lists and data tables, which the offline check cannot: the job's rules must use none, or the sandbox must define them. No credential is shipped, and the job is not wired yet.

## S1QL

`s1ql/oracle.py` compares the engine with SentinelOne's `pq_lint.py`, the reference the specification names (`specs/languages/s1ql-1.0.md`, "The oracle"). There is no parser to port: S1QL has no published grammar, and a tenant is the only other authority, which opentide does not have. `pq_lint.py` is a regular-expression linter whose every rule is a measured behaviour (HTTP 400 or 500, a rule body that is accepted and never matches), so what is compared is its **error findings** against the engine's **error diagnostics**, per file.

A rule body (profile `rule`) and a hunt (profile `search`) are two comparisons; the next paragraphs are the rule body's, **Hunts** below is the other's.

**The reference, pinned.** The script is fetched from `raw.githubusercontent.com/Sentinel-One/ai-siem/<commit>/plugins/s1-secops-skills/skills/powerquery/scripts/pq_lint.py` at commit `f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a` (version 1.2.3) into `s1ql/.cache/` (gitignored), and its SHA-256 (`562a304836e907d6e64e2272e2765c1a8ce8888cb062c272183f2c5f1d7d3ba4`) is checked before it runs, a cached copy too; any other bytes stop the run. It is AGPL-3.0, so it is never vendored, never imported and never linked: the oracle runs it as a child process (`python3 -I pq_lint.py --jsonl ... --type events|correlation`, no `--type` for a hunt) and reads its JSON. `scripts/engine/license-scan.sh` fails a release artifact that holds it. Bump the commit, the SHA-256 and the version together here, in `oracle.py` and in the specification's Sources table, and re-read the rule table: the run fails when `pq_lint.py --rules` has an error rule that `oracle.py` does not place (`RULES`, `PIPELINE`, `TIDE_ONLY`; for a hunt `SEARCH_RULES`, `SEARCH_OUT`), or the oracle places one the script no longer has.

**Corpus.** `crates/testdata/corpus/s1ql/` (the tag line removed, as the corpus gate does), `crates/testdata/conformance/external/s1ql/` with its `.broken.` twins (SentinelOne's public detection-as-code bodies; a correlation rule's sub-queries run with `--type correlation`, as `SOURCES.md` says, the others with `--type events`), and `crates/testdata/oracles/s1ql/`, one probe per mapped rule, its valid look-alikes, and the specification's deliberate differences. The corpus alone shows both sides reporting few rules, so a rule of `RULES` that no file shows both reporting fails the run (`unexercised`).

**Verdicts.** Ours is `opentide-lsp analyze --language s1ql` (profile `rule`, a `.s1ql` file's): every error-severity diagnostic. `RULES` pairs each `pq_lint.py` error with the engine's code, as the last column of the specification's table does (`E_BARE_NEGATION` and `E_NOT_IN` are `s1ql_unparenthesised_negation`; `E_BACKSLASH_QUOTE` is `s1ql_parse_error`). The two sets of codes of a file must be equal, with the structural rules of the specification: a file with a pipe is compared on `E_EVENTS_PIPE` and `s1ql_pipe_in_rule` alone; `pq_lint.py` has no parser, so a file the engine does not parse is outside the comparison (but an unterminated string it reports must be the engine's `s1ql_parse_error`); the errors of PowerQuery pipelines and scheduled rules (`PIPELINE`) are not a rule body's concern; `E_SUBQUERY_TOO_LONG` and `s1ql_subquery_too_long` are Tide-only; `s1ql_regex_too_long` has no rule in `pq_lint.py`. Warnings are not compared. Any other difference is a `[[s1ql]]` entry of `crates/testdata/oracles/exceptions.toml` (`paths`, the engine's `code`, the `rule` of `pq_lint.py` if any, a `reason`), and a listed pair that agrees fails as stale.

**Hunts.** Ours is `opentide-lsp analyze` on a Tide rule whose one `response.procedure.searches[]` entry has `system: sentinel_one` and holds the query: its error-severity `s1ql_*` codes, so the oracle checks what a hunt gets, the injection included. There are two references.

- **`pq_lint.py` with no `--type`**, on the probes of `crates/testdata/oracles/s1ql/search/`. `SEARCH_RULES` pairs each error rule with the engine's code (`E_UNION_POSITION`, `E_TRANSPOSE_POSITION` and `E_COMPARE_POSITION` are `s1ql_command_position`); `SEARCH_OUT` holds the rules that stay out, each with its reason, all of them checks of a rule type. The two sets of codes must be equal, `s1ql_parse_error` included. A probe's name, up to a `__`, says what it is for and is checked: `<rule>` is the only error `pq_lint.py` reports, `ok_*` has none, `engine_<code>` is one the engine must report and `pq_lint.py` does not. Each rule, not only each code, needs a probe both sides report. The hunts of `crates/testdata/corpus/s1ql/` (a tag line that ends in `search`, or a rule named `search_*`) are compared too, but for the ones the engine does not parse.
- **`pq_live_cases.json`**, the queries SentinelOne ran on a tenant to establish those rules, with what it answered (130 cases, and the 49 queries they are compared with). It is AGPL-3.0 and treated as `pq_lint.py` is: fetched at the pinned commit, its SHA-256 checked, never vendored, refused in a release artifact by `license-scan.sh`. A report names a case by its id, never by its query. A query the tenant refused must be an error of the engine; a query it ran must have none, except the errors `pq_lint.py` reports on it (the forms that run and silently match nothing, or every row).

A difference is a `[[s1ql]]` entry: `paths` for a probe, `cases` for live cases. An entry with `cases` and no `code` lists queries the tenant refuses and the engine does not; with a `code`, an error on a query that ran.

```bash
cargo build -p opentide-lsp
python3 scripts/engine/oracles/s1ql/oracle.py --self-test      # offline: the pin, the pairing, the ledger, the corpus
python3 scripts/engine/oracles/s1ql/oracle.py --probes         # pq_lint.py judges each search probe as its name says; no engine
python3 scripts/engine/oracles/s1ql/oracle.py --report report.json
```

`--ai-siem DIR` reads the two references from a Sentinel-One/ai-siem checkout instead of the network, their SHA-256 checked all the same.

## Datadog

`datadog/oracle.py` fetches VRL's `grammar.pest` at the pinned commit (its SHA-256 checked, into `datadog/.cache/`, never committed), builds the pest tool in `datadog/` (`Cargo.toml`, `Cargo.lock`: outside the workspace, never shipped), and compares verdicts on Datadog's 2,895 published queries (`crates/testdata/conformance/external/datadog/published.jsonl`, each `published.jsonl#<line>`) and the corpus (`crates/testdata/corpus/datadog/`). Ours rejects a query on an error-severity `datadog_*` diagnostic from `opentide-lsp analyze --language datadog`; VRL rejects it when its rule `queryroot` does not parse the whole text. Every disagreement is a `[[datadog]]` entry of `crates/testdata/oracles/exceptions.toml`, and a listed path that agrees fails as stale.

The RFC (`docs/internal/rfc-datadog-cloud-siem.md`, §11.2) expected 14 disagreements on the 3,229 queries it measured, each one a query Datadog publishes and VRL refuses; the vendored set holds 12 of them (the two blog posts are measured, not vendored). The corpus adds 6, each a place the engine departs from VRL on purpose: `*:term`, IPv6 blocks and checked arguments in `CIDR()`, a quoted field name, and stacked modifiers. [docs/engine/DATADOG.md](../../../docs/engine/DATADOG.md) lists them.

```bash
cargo build -p opentide-lsp
python3 scripts/engine/oracles/datadog/oracle.py --report report.json
```

`scripts/engine/ci-oracle.sh --manifests-only` refuses a shipped manifest that depends on the oracle tool, and `scripts/engine/license-scan.sh` refuses an artifact that holds VRL's grammar.

**Cloud SIEM and Logs Search, live.** `datadog/live.py` (standard library only) sends each probe of `crates/testdata/oracles/datadog/*.datadog` to a Datadog organisation:
- as a threshold rule's query to `POST /api/v2/security_monitoring/rules/test`, with the probe's events from `events.json`;
- to Logs Search.

It records both verdicts and the events the rule matched in `expected.tsv` (`--write`), or compares with it. `crates/opentide-datadog/tests/live_verdicts.rs` holds the engine to the file without an organisation.

`datadog/tenant_rules.py` downloads an organisation's rules (`fetch`, to a file outside the repository: Datadog's content is proprietary) and sends every distinct query to Logs Search (`search`). `crates/opentide-datadog/tests/tenant_rules.rs` (ignored) runs the engine over the dump. Both scripts need `DD_API_KEY` and `DD_APP_KEY`, an application key with `security_monitoring_rules_read`, `security_monitoring_rules_write` and `logs_read_data`, and Cloud SIEM activated; `DD_SITE` defaults to `datadoghq.eu`.

```bash
DD_API_KEY=... DD_APP_KEY=... python3 -I scripts/engine/oracles/datadog/live.py
DD_API_KEY=... DD_APP_KEY=... python3 -I scripts/engine/oracles/datadog/tenant_rules.py fetch --out /tmp/dd/rules.json
DATADOG_RULES=/tmp/dd/rules.json cargo test -p opentide-datadog --test tenant_rules -- --ignored --nocapture
```

