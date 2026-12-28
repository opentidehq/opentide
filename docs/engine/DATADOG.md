---
title: "Datadog search syntax"
description: "How the engine checks the Datadog log search syntax (`crates/opentide-datadog`): the grammar and its precedence, the profiles, the diagnostics, the attribute catalogue, and the conformance results against Datadog's published queries and VRL's grammar."
---

# Datadog search syntax

The Datadog engine (`crates/opentide-datadog`) checks the log search syntax of Datadog: the
queries of Datadog Cloud SIEM detection rules (the API's `event_query`), and raw `.datadog` files.
The language id is `datadog`, the file suffix `.datadog`, the code prefix `datadog_`. The language
has no comment syntax.

The contract is [`docs/internal/rfc-datadog-cloud-siem.md`](../internal/rfc-datadog-cloud-siem.md),
§6 (it moves to opentidehq/specifications as `specs/languages/datadog-1.0.md` in the RFC's phase 0).
Datadog publishes no grammar of its log search syntax, so the grammar is written from its
[Log Search Syntax](https://docs.datadoghq.com/logs/explorer/search_syntax/) page and held to two
references: the queries Datadog itself publishes, and the grammar of VRL, the open-source library
behind Datadog's Observability Pipelines.

| Layer | Source of truth | Engine |
|-------|-----------------|--------|
| Syntax, precedence, profiles, every code | RFC §6.3 to §6.7 | `src/lexer.rs`, `src/parser.rs`, `src/datadog.ungram`, `src/check.rs` |
| Reserved and standard attributes | Datadog's Default Standard Attributes table, DataDog/documentation@12f7b8d3 (BSD-3-Clause), facts only | `data/catalogs/datadog/` (`scripts/engine/sync_datadog_catalog.py`), `src/catalog.rs` |
| Highlighting | RFC §6.8 (existing HighlightSpec captures only) | `src/highlight.rs`, called by `src/check.rs`'s walk (the same walk as the checks) |
| Accept-or-reject differential | VRL's `src/datadog/search/grammar.pest` at `1e3e2e8a` (MPL-2.0), CI only | `scripts/engine/oracles/datadog/` |

Phase 1 of the RFC brought the language; phase 2 brought the `datadog` platform: a block's
`queries[].query` is checked under the `rule` profile (`platform_field_language`), a hunt with
`system: datadog` and a `.datadog` file under the `search` profile, in `opentide validate`,
`opentide validate query` and the language server. A case's `condition` is not this language: the
platform model parses it (`opentide-schema`'s `platform/datadog/condition.rs`), and it gets
semantic tokens from the model's lexer (`platform_field_syntax`, below), as does `message`.

## A new grammar, not a Lucene dialect

The syntax looks like Lucene's, but AND (written or implied) binds tighter than OR, which changes
the tree: `a OR b c` is `a OR (b AND c)`, where Lucene's classic parser reads `a b c` with no
precedence. Fields have three forms (`@attribute.path`, a bare tag or reserved attribute,
`#calculated`), `CIDR()` is a call, `/` is an ordinary character, and there is no regular
expression, fuzzy or boost operator (RFC §6.2).

## Grammar

```text
query       = or_expr?
or_expr     = and_expr ( OR and_expr )*
and_expr    = unary ( AND? unary )*
unary       = ( "-" | "+" | "!" | "NOT" )? primary    // one modifier; `!` touches its operand
primary     = "(" or_expr ")" | "*:*" | cidr_call | field ":" value | field ":" "(" value_expr ")" | value
value       = PHRASE | comparison | range | TERM
value_expr  = value_and ( OR value_and )*             // a value group: values only, no fields
value_and   = value_unary ( AND? value_unary )*
value_unary = ( "-" | "!" | "NOT" )? ( "(" value_expr ")" | value )
```

`datadog.ungram` states the tree (`cargo xtask codegen` writes the typed AST from it). A run of ANDs
and a run of ORs is each one flat node, so a 20,000-term chain is not 20,000 levels deep; only a
group is a level of the parser's `MAX_DEPTH` (1,000, `deep_queries`' `NESTING_CEILING`).

The lexer cuts small pieces and the parser glues the ones that touch: a term is whatever touches
(`web-*`, `waiting\ un*`, `system:serviceaccount:x` in a value), a field is everything before the
first unescaped `:` that touches it (`@user.first\ name:x`), a CIDR block runs to `,` or `)`
(`fc00::/7`), and a range bound runs to whitespace or a closing bracket. `AND`, `OR`, `NOT` and
`TO` are operators in upper case only (a lower-case `to` in a range is read as `TO` and reported);
`&&` and `||` standing alone are read as AND and OR, and `!` touching a clause or a group as NOT,
as Datadog and VRL read them, and reported (`datadog_symbol_operator`); a space after `!` is a
syntax error, as Datadog answers. A space may follow a field's colon (`env: prod`). `<`, `>`, `<=`
and `>=` are a comparison right after a field's colon only; inside a term they are literal
characters (`@q:*<script*`). A word that is a number, with an optional duration unit
(`100ms`, `5m`, `2days`), is a number where it is a whole value.

## Profiles

| Profile | Used for | Difference |
|---------|----------|------------|
| `rule` | a detection rule's `queries[].query`; `analyze_query` at position `rule` | Cloud SIEM's `POST /rules/test`: `*:term` is an error (`datadog_full_text_in_rule`); the forms a rule takes but never matches are warnings (`datadog_calculated_field_in_rule`, `datadog_duration_in_rule`, `datadog_cidr_as_value`); an open range bound is allowed |
| `search` | `.datadog` files; `system: datadog` hunts and `opentide query`; `analyze_query` at position `search`, whatever its `platform` | Logs Search: an open range bound (`[443 TO *]`) is an error (`datadog_range`); `*:term`, `#name` and duration units are allowed |

The profiles follow the two APIs' verdicts, which the live probes record (below): an error where
Datadog refuses the query, a warning where it takes a query that never matches what it seems to,
and an error on purpose for two never-matches whose meaning nobody can want (`@attr>N` without its
colon, `!` inside a term).

## Diagnostics

A query that does not parse gets its first syntax error and nothing else: advice on a tree that
recovery rebuilt is noise. A fault inside a range is `datadog_range`, every other one
`datadog_parse_error`.

| Code | Severity | Fires on |
|------|----------|----------|
| `datadog_parse_error` | error | an unbalanced bracket, a dangling operator, an empty group, a field with no value, two modifiers, an unclosed phrase, nesting past 1,000 groups |
| `datadog_unescaped_special` | error | an unescaped `!` inside a term (a never-match, on purpose), or starting a value (`@a:!x`, which Datadog refuses); a value (right after `:`) starting with an unescaped `-` |
| `datadog_regex` | error | `~` or `^` in a term |
| `datadog_cidr` | error | `CIDR` without an `@attribute` first, without a block, or with an argument that is not an IPv4 or IPv6 address with an optional prefix length in range |
| `datadog_range` | error; warning for mixed bounds | a malformed range or a lower-case `to`; an open bound (`*`) in profile `search`; `[ … }` or `{ … ]` |
| `datadog_mixed_boolean` | warning | an OR beside an AND, written or implied, without parentheses; the message says how Datadog groups it (AND binds tighter) |
| `datadog_lowercase_operator` | warning | `and`, `or`, `not` in a lower-case spelling between two clauses that are not free text, or in a value group |
| `datadog_curly_quote` | warning | `“` or `”` |
| `datadog_wildcard_in_phrase` | warning | `*` or `?` next to a letter or digit inside quotes: a literal character, so the phrase never matches what it seems to |
| `datadog_unescaped_colon` | error | a second unescaped `:` in a value; `key:value` in a value group of any field but `tags` (`illegal field re-specification`) |
| `datadog_symbol_operator` | warning | `&&`, `\|\|` or `!` read as an operator; `&&` or `\|\|` touching a term (`a&&b`, `@a:y&&x`), which is not what it looks like |
| `datadog_detached_operator` | warning | `-` followed by a space |
| `datadog_full_text_in_rule` | error | `*:term` in profile `rule` |
| `datadog_calculated_field_in_rule` | warning | `#name` in profile `rule`: never matches |
| `datadog_comparison_without_colon` | error | `@attr>N` (or `name>N` with a number): Datadog takes it and never matches it, an error on purpose; the fix is `@attr:>N` |
| `datadog_duration_in_rule` | warning | a duration unit in a comparison or a range in profile `rule` (`@duration:>1s`): never matches |
| `datadog_cidr_as_value` | warning | a CIDR block written as a value in profile `rule` (`@ip:10.0.0.0/8`): compared as text, never matches an address; the fix is `CIDR(@ip, 10.0.0.0/8)` |
| `datadog_slash_regex` | warning | a value between slashes that holds a pattern's characters (`/ab+c/`): searched as literal text |
| `datadog_or_free_text` | warning | a bare word after `OR` right after a field clause (`@a:x OR y`): free text, not a value of the field |
| `datadog_ocsf_attribute` | warning | an `@ocsf.*` path that is not an OCSF attribute (`@ocsf.src_endpoint.ipp`), with the near miss; paths Datadog's own integrations write, and what lies beneath one OCSF lacks, are spared |
| `datadog_ocsf_value` | warning | a literal that an OCSF enum attribute cannot take (`@ocsf.severity_id:7`, `@ocsf.class_name:Authentcation`); wildcards, comparisons and ranges are not checked, nor are the uids of a vendor's OCSF extension (the Windows, Linux and macOS extensions are checked) |
| `datadog_pipelines_only` | warning | `_exists_:`, `_missing_:`, a quoted field name |
| `datadog_unknown_attribute` | hint | a dotted bare key (`evt.name:x`), searched as a tag where an attribute was probably meant|

Each code has an explain page (`opentide explain <code>`, `src/opentide/data/diagnostics/`).

**Precedence is settled** (RFC open question 2, probes of #1918): AND, written or implied, binds
tighter than OR in rules and in Logs Search, as VRL has it. `datadog_mixed_boolean` stays a warning
for readability and says how Datadog groups the query.

## Highlighting

The captures of RFC §6.8, with no capture added to `highlights/spec.toml`: an attribute, tag key or
reserved attribute is `property`, a calculated field `variable`, `:`, comparisons, the exclusion and
wildcards `operator`, `AND`, `OR`, `NOT` and `TO` `keyword`, `CIDR` `function.builtin`, a CIDR block
and an escape `constant`, a phrase `string`, a number `number`, brackets and the comma of `CIDR`
punctuation, an error node `error`. A term's text is `string`, as Lucene colours its terms (the
RFC's table does not list terms; without it the TextMate grammar left 36% of the published
queries' words uncoloured, against the 30% bound `highlights/test` holds every language to).

The checks and the highlight are one preorder walk of the tree (ADR 0014 §5a): `src/tests.rs`
holds the walk's element visits to the tree's element count.

## Catalogue

`data/catalogs/datadog/attributes.toml` holds the 9 reserved attributes (searched by their bare
name: `host`, `device`, `source`, `status`, `service`, `trace_id`, `message`, `env`, `version`) and
199 standard attributes (searched as `@<name>`), each with its type, group and products, from the
"Default Standard Attributes" table of DataDog/documentation. Facts only: Datadog's descriptions are
not copied, and hover is written from the facts. The catalogue serves hover and completion; it
never makes a finding, because a team's pipelines remap attributes (RFC §14).

Two more catalogues sit beside it (#1919), each a dataset of its own, loaded on first use:

- `data/catalogs/datadog/sources.toml`, from the 204 integration pipelines of DataDog/integrations-core
  (`*/assets/logs/<id>.yaml`; the 204 `*_tests.yaml` beside them are test samples and are not read,
  so the RFC's 408 files are 204 pipelines): one row per pipeline with the `source:` values its filter
  selects (219 names in all: `source:(a OR b)` is two) and the attribute paths it sets, from its facets,
  its processors' targets and the names its grok rules extract. It completes the value after `source:`
  and, after `@`, the attributes of the sources the query names.
- `data/catalogs/datadog/template_variables.toml`, from the "Variables" page of the security
  notifications and the monitors' notification page (one template language): the 11 template
  variables, 27 conditional rows (`is_match`, `is_exact_match`, `if` and the monitor states `is_alert`,
  `is_warning`, `is_recovery`, `is_priority`, `is_renotify`, ... with their `^` negations, and `else`)
  and 4 helpers (`eval`, `local_time`, `urlencode`, `raw`), by name, kind and the page that documents it. It is loaded and tested; the `message`
  checks that read it are a later work item.

`scripts/engine/sync_datadog_sources.py --integrations <integrations-core> --docs <documentation>`
writes both (`--check` fails when they are stale); the pinned commits are in the script.

The template-variable catalogue makes one finding, `datadog_message_template` (a lint advisory of the `datadog` block, `opentide-schema`): a `message` tag that is a conditional or a helper by its form (a sigiled word, or a word with quoted arguments) and that the catalogue does not list. A variable is never reported, because `{{env}}` and `{{service.name}}` are tag variables whatever they are called. Measured on the 199 default rules of the Terraform provider's cassettes (not vendored: 77 messages with tags, 227 tags, among them `{{#is_exact_match}}`, tag variables and `{{ item }}`), it reports nothing: no false positive, and, there being no typo in them, no true positive either; the unit tests carry the typos. The attribute catalogue makes none.

Neither the attribute catalogue nor the source catalogue makes a finding. `datadog_unknown_attribute` stays what it was, a dotted bare key
searched as a tag: an `@attribute` that no catalogue lists is not reported. The arm was built and
removed (#1919): under a `source:` that names a catalogued pipeline it reported 20 findings in 17 of
Datadog's 2,895 published queries, and every one was a valid attribute (the log's own JSON keys, such
as `@notificationItems.NotificationRequestItem.success` under `source:adyen`); without that condition
it reported 914 in 788 queries (27%). The pipelines set what their grok rules and processors write,
not what a JSON log carries, so a catalogue of them cannot say an attribute is wrong.

## Conformance results

| Suite | Queries | Result | Harness |
|-------|---------|--------|---------|
| Datadog's published queries (`crates/testdata/conformance/external/datadog/published.jsonl`: docs, integrations, API clients; BSD-3-Clause and Apache-2.0) | 2,895 | no error but the 10 reasoned exceptions of `EXCEPTIONS.toml`; the count of each code pinned (below) | `crates/opentide-datadog/tests/published.rs` |
| Twins of published queries with one injected fault each (`broken.jsonl`, 12 fault kinds) | 12 | each original clean, each twin exactly its fault's code | `crates/opentide-analysis/tests/external_datadog.rs` |
| The same, against VRL's grammar (accept or reject, profile `search`) | 2,895 | 2,884 agree; the 11 others are the RFC's expected disagreements (below) | `scripts/engine/oracles/datadog/oracle.py` |
| The corpus, against VRL's grammar | 44 | 37 agree; 7 departures on purpose (below) | the same |
| Datadog's default rules as the Terraform provider's cassettes record them (measured, not vendored: MPL-2.0 files of Datadog's own content) | 199 rules, 153 distinct queries | 0 errors; 153 / 153 agree with VRL; one warning, `datadog_mixed_boolean` on the Microsoft 365 rule of RFC §11.3 | `scripts/engine/oracles/datadog/default_rules.py` |
| Grammar productions | 22, one valid and one invalid fixture each | 22 / 22 | `crates/opentide-analysis/tests/corpus_gate.rs` |
| `.ungram` shape | every corpus and published query that parses | conforms | `crates/opentide-datadog/tests/ast_conformance.rs` |

### Datadog's published queries

Each query runs under profile `rule` (profile `search` for an Observability Pipelines example,
`context: op`). Measured on 2026-12-10:

| Code | Findings | Queries | Prototype (RFC §11, 3,229 queries) |
|------|---------:|--------:|-----------------------------------:|
| `datadog_unknown_attribute` (hint) | 50 | 49 | 58 |
| `datadog_duration_in_rule` | 10 | 10 | — |
| `datadog_full_text_in_rule` (error) | 5 | 5 | 5 |
| `datadog_pipelines_only` | 3 | 3 | 3 |
| `datadog_wildcard_in_phrase` | 3 | 3 | 3 |
| `datadog_unescaped_special` (error) | 2 | 2 | 3 |
| `datadog_unescaped_colon` (error) | 1 | 1 | 4 |
| `datadog_or_free_text` | 1 | 1 | — |
| `datadog_curly_quote` | 1 | 1 | 1 |
| `datadog_range` (error) | 1 | 1 | 1 |
| `datadog_parse_error` (error) | 1 | 1 | 1 |
| `datadog_mixed_boolean` | 0 | 0 | 5 |
| `datadog_lowercase_operator` | 0 | 0 | 1 |
| `datadog_detached_operator` | 0 | 0 | 1 |

The ten errors are entries of `EXCEPTIONS.toml`, each with its reason. Four are the RFC's expected
rejections that are in the vendored set: `rule:[A-Invalid` (a deliberately invalid query from the
API clients' examples: a range never closed, so `datadog_range`), `message:*!*` and `tags:*\:!*.`
(Observability Pipelines only), and `@session.view.count :> 3 OR …` (a RUM docs example with a
space before the colon, which makes the field free text and leaves `:` where no clause starts, so
`datadog_parse_error`). The RFC's fifth, `models.litellm[.]cloud` from a Security Labs article, is
measured, not vendored. Six are queries a detection rule refuses (#3412): the five `*:term` of the
Log Explorer and BYOC docs (`*:hello`, `*:search_term`, `*:*abcd*`, ...; Logs Search takes them,
Cloud SIEM answers `The syntax *: is not supported here`) and the RUM docs' `@http.url:https:\/\/*`,
whose second unescaped `:` both APIs refuse.

The ten `datadog_duration_in_rule` warnings are Log Explorer, trace and saved-view examples
(`source:mysql @db.operation:* @duration:>1s`), right where they are written: the Log Explorer
converts the unit. A detection
rule does not, and the profile `rule` the harness runs says so. The one `datadog_or_free_text` is
`service:event-query OR terminator`, a docs example whose second word is free text.

**Why the counts differ from the prototype's.** The prototype ran on 3,229 queries; 334 of them are
not vendored (the Terraform provider's 95 docs and test queries, MPL-2.0, and 239 from the blog and
Security Labs, under Datadog's site terms), so every count the prototype found there is absent here:

- `datadog_mixed_boolean` 5 → 0, `datadog_lowercase_operator` 1 → 0, `datadog_detached_operator`
  1 → 0: RFC §11.3 places four of the five mixed-boolean queries and both other findings in
  non-vendored sources (two blog queries, the Security Labs Salesforce guide's
  `- @login_type:(k OR n or E)`). The default-rule finding of §11.3 is in the cassettes, measured
  above. The RFC does not name the fifth mixed-boolean query; the engine finds none in the
  vendored set.
- `datadog_unescaped_colon` 4 → 1 query: the RUM docs example (`@http.url:https:\/\/*`) is here;
  the two blog posts are not vendored. The Events migration guide's
  `tags:(security-group:sg-123 AND role:common-node)` is not reported: in a group of `tags`,
  `key:value` is a tag, which Datadog takes (probe `tags_group_colon`).
- `datadog_unescaped_special` 3 and `datadog_parse_error` 1 → 2 and 1, with `datadog_range` 1 → 1:
  the same rejections, coded as the tree sees them. The engine reports a fault inside a range as
  `datadog_range` (RFC §6.7: "a malformed range"), so `rule:[A-Invalid` is `datadog_range` and
  `models.litellm[.]cloud` (not vendored) would be too; `field :> 3` is a parse error, not an
  unescaped `>`.
- `datadog_unknown_attribute` 58 → 50: the engine counts each dotted bare key (50 findings in 49
  queries); the other 8 of the prototype's are in the 334 queries not vendored. That split cannot
  be checked here without them.
- The other codes agree; `datadog_duration_in_rule` and `datadog_or_free_text` are new (#3417).

### Against VRL's grammar

VRL's grammar is the Observability Pipelines dialect, so agreement means only that both accept or
both refuse a query. Every disagreement is a `[[datadog]]` entry of
`crates/testdata/oracles/exceptions.toml`:

| Disagreement | Published | Corpus | Why |
|--------------|----------:|-------:|-----|
| `CIDR(…, fc00::/7)` | 3 | 1 | VRL reads `CIDR(…)` as text and a group, and its terms cannot hold `:`; the engine parses the call and checks its blocks |
| `*:term` | 4 | 1 | Datadog documents it; VRL has only `*:*` |
| A value starting with `+` | 2 | 0 | Datadog's docs write it; VRL refuses a leading `+` |
| Observability Pipelines forms (a quoted field name, a term glued to a phrase) | 2 | 1 | VRL refuses its own examples; the engine warns on the first and accepts the second |
| `CIDR` arguments checked (no `@`, `10.0.0.300`) | 0 | 2 | VRL accepts any text; the engine refuses (`datadog_cidr`) |
| Stacked modifiers (`NOT NOT a`) | 0 | 1 | VRL accepts them; the engine refuses, as VRL refuses `--a` |
| An open range bound (`[… TO *]`) | 0 | 1 | VRL accepts it; Logs Search refuses it, and the oracle reads profile `search` (#3418) |

No query of the two sets shows one more difference: VRL accepts `AND*`, `AND*x`, a lone `AND` and
`@a:[1 TO5]`, reading a word or a glued `TO`. The engine refuses them: `AND` is an operator, and `TO`
a word of its own.

The RFC (§11.2) expected 14 disagreements on its 3,229 queries, each a query Datadog publishes and
VRL refuses: the 11 above, the RUM docs' `@http.url:https:\/\/*`, which both now refuse (Datadog
refuses it too, #3412), and two blog posts with an unescaped `:` that are not vendored. The `*:term`
row stays a disagreement because the oracle reads profile `search`, where Logs Search takes it.

### Depth and length

Every token class at 1,000,000 characters on a 1 MB stack (`tests/parser_depth.rs`), the chain and
nesting floors and the precedence ladder in `crates/opentide-analysis/tests/deep_queries.rs`
(1,000 levels clean, one error past them), and linear growth on broken input
(`tests/long_runs.rs`). A word is scanned by a callback, not a repeated regex class: logos
recursed once per multi-byte character of a repeated class, and a run of byte-order marks
overflowed a 1 MB stack before the change.

### Against a live organisation

`crates/testdata/oracles/datadog/` holds 83 probes that `scripts/engine/oracles/datadog/live.py`
sent to a Datadog organisation on datadoghq.eu in December 2026 (69 for #1918, 14 for #3411,
#3412 and #3418): each as the query of a threshold rule to `POST /rules/test`, with the events of
`events.json`, and to Logs Search. `expected.tsv` records the two verdicts and which events the
rule matched. `tests/live_verdicts.rs` holds the engine to them with no organisation: an error
under `rule` exactly where Cloud SIEM refuses the rule, an error under `search` exactly where Logs
Search refuses the query, except the never-matches reported as errors on purpose (`SILENT`:
`@attr>N` without its colon, `!` inside a term), and the code of each warning a probe shows
(`CODES`). Its list of disagreements is empty.

What the probes settle:

- AND, written or implied, binds tighter than OR, in rules and in Logs Search:
  `@pa:y OR @pb:y AND @pc:y` is `@pa:y OR (@pb:y AND @pc:y)`. `NOT a OR b` is `(NOT a) OR b`.
- `&&`, `||` and `!` are operators; lower-case `and`, `or` and `not` are words. `!` must touch what
  it negates (`! @pa:y` and `@a:(! x)` are 400s), works in a value group (`@a:(!x)`), and cannot
  start a value (`@a:!x` is a 400). Inside a term it is NOT of what follows: `@a:foo!bar` is
  `@a:foo` without `bar`.
- `&&` and `||` touching terms are taken: `a&&b` finds both free-text words in any order, `@pa:y&&x`
  matches the value `y&&x`, `a||b` does not match `a`. Only a field clause glued after them
  (`@pa:y&&@pb:y`) is a 400, for the colon it leaves in a value.
- Both APIs refuse a second unescaped `:` in a value, and `key:value` in a value group
  (`illegal field re-specification`) for every field but `tags` (`tags:(env:probe)` is taken).
  Rules refuse `*:term`; Logs Search takes it. Logs Search refuses an open bound (`[443 TO *]`,
  `[* TO 5]`); rules take it.
- `<`, `>`, `<=` and `>=` inside a term are literal (`@a:a<b` matches `a<b`).
- In a rule, these are taken but never match:
  - duration units, in a comparison or a range (`@duration:>1s`, `@duration:[1s TO 5s]`);
  - a CIDR written as a value;
  - `#tag`;
  - `/regex/`;
  - `@attr>N` without `:`;
  - a dotted key without `@`;
  - a wildcard inside a phrase (`"*New-Object*"` matches only the literal `*`);
  - a bare word after `OR` and a field clause (`@a:x OR y` searches `y` as free text).
- A space after `:` is ignored (`@user: alice` matches `alice`). Attribute and tag values are
  case-sensitive; free text is not.

`tests/tenant_rules.rs` (ignored) runs the engine over a dump of an organisation's rules, which
`scripts/engine/oracles/datadog/tenant_rules.py fetch` writes outside the repository. Datadog's
content is proprietary, so it is measured, never vendored. On the 1,061 rules of the
December 2026 organisation (1,656 log queries), profile `rule` reports no false error (it
reported 6 on 4 queries, and a spurious `datadog_unescaped_colon`, before #3411 and #3412), one
error on purpose (`datadog_comparison_without_colon` on `@scamalytics.risk_score>50`, a rule that
never fires), and these warnings:
- 14 `datadog_unknown_attribute` (hints);
- 10 `datadog_wildcard_in_phrase`;
- 6 `datadog_mixed_boolean`;
- 1 `datadog_symbol_operator` (a `!`);
- 1 `datadog_calculated_field_in_rule`.

Each warning but `datadog_mixed_boolean` and `datadog_symbol_operator`, which flag readability,
is a clause the probes show never matches as written. Profile `search` reports only the one error
on purpose on the same queries, and Logs Search took all 1,543 of them that it was sent.

## Open

- **The language id** (RFC open question 1): `datadog`, as the draft picks.
- **Exclusive ranges**: whether `{a TO b}` excludes its bounds on Cloud SIEM is not probed; the
  engine reads it as documented and makes no finding.
