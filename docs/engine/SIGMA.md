---
title: "Sigma conformance"
description: "How the engine checks Sigma rules (`crates/opentide-sigma`): the YAML reader and condition grammar, the standard and HarfangLab dialects, the catalogues and the sources they come from, how a file is recognised, and the codes."
---

# Sigma

The Sigma engine (`crates/opentide-sigma`) checks Sigma, the open format for detection rules over log data, as [sigma-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/sigma-1.0.md) defines it: a YAML document with a log source, named searches and a condition. A file holds one or more documents, each a **detection rule**, a **correlation rule** or a **filter**. The checks follow the [Sigma specification 2.1.0](https://github.com/SigmaHQ/sigma-specification) (public domain), with pySigma as the conformance reference: a rule pySigma refuses is an error here, and a rule pySigma loads is not. Tracking: [#1561](https://github.com/opentidehq/opentide/issues/1561) and [specifications#68](https://github.com/opentidehq/specifications/issues/68).

Language id `sigma` (alias `opentide-sigma`), suffix `.sigma`, code prefix `sigma_`; TextMate scope `source.sigma`. Platform: HarfangLab (`configurations.harfanglab.sigma`, [harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md)), under its own dialect. No other platform embeds Sigma.

Sigma has no vendor. What differs between products is the vocabulary: which log sources exist, which fields each has, which modifiers the product's engine runs. The engine therefore has one grammar, one tree and every error, and a **dialect** that picks the catalogue it consults and the severity of what that consult finds.

## No conversion, no matching

The engine never converts a rule to a backend query and never reports that a rule matches events: matching is the product's. Deploy sends a rule as assembled; the engine rewrites nothing. A file is analysed alone: `related`, `correlation.rules` and `filter.rules` are names, and what they name is another file's, so none is resolved, no filter is applied to a rule and no correlation is expanded.

## Dialects

| Dialect | Used for | Catalogue | What it finds |
|---------|----------|-----------|---------------|
| `standard` (the default) | a `.sigma` file; a YAML document the language server reads as Sigma | The SigmaHQ taxonomy: log sources, and the fields of the log sources whose fields it lists | Hints only: `sigma_unknown_logsource`, `sigma_unknown_field`. Sigma 1 aggregation is an error. A log source of your own is never a finding |
| `harfanglab` | a HarfangLab `sigma` block (assembled into one document); `opentide validate query --platform harfanglab`; MCP `validate_query` with `platform: harfanglab` | HarfangLab's 3 products, 93 (product, category) pairs, 11,127 field entries, 16 field families and 16 modifiers (the 15 of the specification's 21 HarfangLab lists that its tenant accepts, and its own `version`) | Errors: `sigma_modifier_unsupported` and a `count()` aggregation (`sigma_aggregation`), which the tenant refuses, and `sigma_unknown_logsource` and `sigma_unknown_field` where the tenant is known to refuse the name. Warnings: the same two codes elsewhere, and the other aggregations. A `product` is required, and a `category` or one of the eight services |

The crate picks the dialect from the setting's `platform` through its one `Dialect::for_platform` (`harfanglab` selects the HarfangLab dialect, any other platform or none `standard`). A dialect adds a catalogue and a severity column to the codes; it never adds grammar. HarfangLab documents its Sigma rules (log sources, fields and modifiers) in its product documentation, and the catalogue transcribes it; opentide does not run HarfangLab's own engine, and the transcription is not complete yet, so a field or category outside the catalogue is an error only where a HarfangLab 6.3.25 tenant was recorded refusing it, and a warning where that is not known ([RFC 0036](https://github.com/opentidehq/specifications/blob/main/rfcs/0036-sigma-language.md)).

## How a file is recognised

`.yml` and `.yaml` are Tide's, so no command maps them to Sigma globally.

| Where | Sigma when |
|-------|------------|
| `opentide validate query --file`, `opentide lint --file`, the language server | the file ends in `.sigma`, under the dialect the host names, else `standard` |
| `opentide validate query --platform harfanglab --file` | also `.yml` and `.yaml`, under `harfanglab`: but a file that names a Tide schema or does not read as Sigma (below) stays a rule file, as it always was, so `--file objects/rules/r.yaml` still selects a rule |
| MCP `validate_query`, `platform: harfanglab` | `language: sigma`, or no language and a text that reads as Sigma (the default of HarfangLab stays `yara`) |
| The language server, a YAML document | it does not read as Tide (no `metadata.schema` naming a Tide object, not under an `objects/` folder, not sent as `opentide-yaml`) **and** its top level has `detection` and `logsource`, or `correlation`, or `filter`: analysed as Sigma, `standard`. An editor language id of `sigma` selects it for any file. A Tide object is never taken for Sigma |
| A Tide `configurations.harfanglab.sigma` block | assembled into one document, as deploy writes it (a name's entries with a `group` become a list of maps, one per group), and analysed under `harfanglab` |

"Reads as Sigma" is `opentide_core::text::names_sigma`: top-level keys at column 0, read line by line (so a half-typed document counts), per document (`---`). The registry carries the suffixes: `query_file_suffixes` of `harfanglab` is `yar`, `yara`, `sigma`, `yml`, `yaml`; `opentide_schema::platforms::TIDE_SUFFIXES` (`yml`, `yaml`) are left out of the platform-free list, and `query_file_suffixes_of(platform)` adds them for the platform that names them.

## Pipeline

1. **Parser** (`crates/opentide-sigma/src/`, `sigma.ungram`, on `opentide-parse`): a hand-written, context-aware YAML lexer (indentation and flow depth are state) and a recursive-descent grammar into one lossless rowan tree. It reads the YAML subset Sigma uses: documents (`---`, `...`), comments, block and flow collections, plain, single- and double-quoted scalars, literal and folded block scalars with indicators, anchors and aliases (kept, never looked through; an alias with a tag or an anchor of its own is a syntax error, as in PyYAML) and tags (a standard one types its scalar, as in PyYAML). A plain scalar's type is PyYAML's `safe_load` (what pySigma reads), including the YAML 1.1 words `yes`, `no`, `on`, `off`. A double-quoted scalar reads every YAML 1.1 escape (`\r`, `\/`, `\_`, `\UNNNNNNNN`, an escaped line break); an escape YAML does not have (`\q`), one short of its digits or one whose number is no Unicode character is a syntax error, at the escape. Sigma's structure is laid on it by key path: search identifiers, field keys cut into a name and modifiers, and the condition, lexed inside its scalar. A document that does not parse gets one `sigma_parse_error`, its first, and no other check runs on it; the next `---` document is still checked. The depth contract is `NESTING_CEILING` for YAML nesting and condition parentheses, linear on any input.
2. **Checks**: attributes and their types and enums, search identifiers and field keys, modifiers and their combinations, the condition (identifiers, patterns, `them`), correlation and filter documents, regular expressions (RE2 syntax; Rust's `regex` syntax under `harfanglab`), CIDR values, then the dialect's catalogue.
3. **Assists**: hover (attributes, modifiers, log source values, fields with the dialect's description, identifiers where defined) and completion (attribute keys, `status` and `level` values, products and categories, field names for the log source at a field name, modifiers after `|`, search identifiers and `1 of`, `all of`, `them`, `not` in a condition). No signature help.

The condition grammar, least to most binding: `or`, `and`, `not`, a selector (`1 of`, `any of`, `all of`), a parenthesised expression. Keywords are lower case and whole words. `and`, `or` and `not` are reserved: a search with one of these names cannot be named in a condition (a pattern reaches it), where pySigma reads the word as the search if no operator fits. Under `harfanglab` the exact words `AND` and `OR` between two operands are keywords too (HarfangLab's tenant reads them); under `standard` the first of them is the document's one parse error, as pySigma's keywords are lower case. In an operand position `AND` and `OR` are identifiers, and two operands in a row are a parse error. `N of` for a number other than 1 is a parse error: neither Sigma 2.1.0 nor pySigma has it. A Sigma 1 aggregation (`| count() > 5`, `| near x`) is parsed into its own node so the tree stays whole, and reported as `sigma_aggregation`.

A Tide block is never injected into Tide YAML as Sigma by itself: a HarfangLab `sigma` block is assembled into the one document deploy sends, and each diagnostic is mapped back onto the block field it comes from ([harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#where-a-diagnostic-is-reported)).

## Catalogues

`data/catalogs/sigma/`, generated by `scripts/engine/sync_sigma_catalog.py` (never hand-edit), with a `NOTICE` for each source's licence; the root `NOTICE` and `pyproject.toml`'s `license-files` carry it. Facts only; summaries are written for this repository.

| File | Dialect | Source | Contents |
|------|---------|--------|----------|
| `rule.toml` | both | the JSON schemas of the Sigma specification 2.1.0 (public domain) | each attribute of detection rules, correlation rules and filters: key, type, required, enum values |
| `modifiers.toml` | both | the specification's modifiers appendix 2.1.0 (public domain), pySigma's modifier names (LGPL-2.1: names only, no code) | each modifier's class, prerequisites and value type |
| `taxonomy.toml` | `standard` | the taxonomy appendix 2.1.0 (public domain) and SigmaHQ's `tests/logsource.json` (Detection Rule License 1.1) | 31 products, 40 categories, 83 services, and the fields of the log sources whose fields SigmaHQ lists, with each product's `common` fields |
| `harfanglab.toml` | `harfanglab` | opentidehq/coretide's `HarfangLab.yaml` (EUPL-1.2), a transcription of HarfangLab's console documentation, and what a HarfangLab 6.3.25 tenant accepts, kept in `scripts/engine/harfanglab_sigma_6_3.toml` (coretide is archived; held to `crates/testdata/harfanglab/compiler-6.3.25.toml`, the tenant's recorded answers) | 3 products (`windows`, `linux`, `macos`), 93 (product, category) pairs (19 marked undocumented: named by the API's list of log sources or HarfangLab's stock rules), 11,127 field entries with descriptions written here, 16 field families with listed members (`agent`, `session`, a process family per product, `eventlog`, which the Windows services share, and the groups several categories share; no prefix), 16 modifiers (the 15 of the specification's 21 HarfangLab lists that its tenant accepts, and its own `version`) |

A field's valid names under `harfanglab`: the (product, category)'s list, plus every name that starts with the prefix of a field family the category carries (`AgentVersion`, `ProcessParentImage`); a category with no list (the ones 6.3 added, until their fields are transcribed) is unchecked.

A field's valid names under `standard`: the category's list when the rule's `category` is one the product has, else the service's, else the product's own; plus the product's `common` fields. A log source whose list is empty, or holds only `common` fields, is unchecked. A rule whose `taxonomy` is not `sigma` gets no log source or field findings.

## Codes

Codes are constants in `opentide_core::codes`; `opentide explain <code>` prints each one's sentence, and `docs/cli/diagnostics.md` is generated by `cargo xtask codegen`. An **error** means pySigma refuses the rule, the YAML is broken, or HarfangLab's tenant refuses it. A **warning** means the dialect's closed catalogue says no, or a form loads and never does what it seems. A **hint** is advice from a taxonomy or a convention; hints never fail a run, `--strict` included. A pair of severities is `standard` / `harfanglab`.

| Code | Severity | Condition |
|------|----------|-----------|
| `sigma_parse_error` | error | A YAML syntax error (a tab in indentation, an unclosed quote or flow collection, an unknown escape in double quotes, a non-scalar key, nesting past the ceiling) or a condition syntax error (empty, unbalanced parenthesis, dangling operator, two operands in a row, `N of`; under `standard`, an upper-case `AND` or `OR` between two operands). Once per document, the first |
| `sigma_duplicate_key` | error | A mapping repeats a key: a search identifier, a field key (the same field with the same modifiers twice), an attribute. PyYAML silently keeps the last, so a detection would lose a test |
| `sigma_missing_attribute` | error; warning for `correlation.group-by` | A required key is missing: `title`, `logsource`, `detection`, `detection.condition`, a search identifier; a `logsource` with no `category`, `product` or `service`; a correlation's `type`, `rules`, `timespan` and the `condition` its type needs; a filter's `logsource`, `filter`, `filter.rules`, `filter.condition` |
| `sigma_attribute_type` | error; warning for a `YYYY/M/D` date and an over-long `description` | A value of the wrong type or outside its enum (`status`, `level`, `related[].type`, correlation `type`), an `id` that is no UUID, a malformed `date`, `logsource`, `timespan`, correlation `condition` or `tags`, a null or empty `condition`, a filter's `condition` that is a list, a `related` entry without its `id` or `type`, a field value that is a map, holds a list, or is `.inf`, `-.inf`, `.nan` (`sigma_comparison_decimal` under `harfanglab` with a comparison modifier), a number past the largest float, an unquoted date or time (deploy quotes the one a Tide `sigma` block holds) or `!!binary` data; and, anywhere in the document, what stops PyYAML's load: a date the calendar does not have (`2024-13-45`), a radix without digits (`0b_`), a tag the safe loader has no constructor for (`!foo`) or that does not fit its value (`!!int x`) |
| `sigma_unknown_identifier` | error | A condition names a search identifier the detection (or filter) lacks |
| `sigma_pattern_matches_none` | error | `1 of`, `any of`, `all of` with a pattern or `them` that matches no search identifier |
| `sigma_unknown_modifier` | error | A modifier that is not in the specification |
| `sigma_modifier_combination` | error; warning for a bare encoding, `all` on one value, and under `harfanglab` a misused `version` other than `version` alone | `re` or `cidr` after another modifier, a flag with no `re`, `exists` with a non-boolean, a numeric or time modifier with a non-number, a modifier that reads text (`contains`, `cidr`, `cased`, `expand`, the encodings, `fieldref`, `re` and the rest) with a number, a boolean or null (`fieldref` and `re` with a date too), one of them beside `exists` or a numeric or time modifier, `base64` after a wildcard-adding modifier. Under `harfanglab`, an error for `version` alone, which a 6.3.25 tenant refuses (#4196), and warnings for what was not recorded (#4303): `version` with no `lt`, `lte`, `gt` or `gte` beside another modifier, or beside a modifier other than `lt`/`lte`/`gt`/`gte`, and beside `version` and a comparison a value that is not a quoted string of digits separated by dots: a number (YAML reads `3.10` as `3.1`, which a deploy would send; the hint is to quote the version), a boolean, a null, a date, `latest` or `3.2.1-rc1` |
| `sigma_invalid_regex` | error; warning for constructs outside the appendix | A `re` value RE2 refuses (under `harfanglab`: one Rust's `regex` syntax refuses; `regex-syntax` parses without compiling, so the `regex` crate's compiled-size limit is not applied); warning for an inline flag group (standard dialect only) or a lazy quantifier |
| `sigma_invalid_cidr` | error | A `cidr` value that is not an IPv4 or IPv6 network with a prefix length, or one address; host bits set (`10.0.0.1/8`): the message names the network; an IPv6 zone id (`fe80::%eth0/64`), which names an interface of one host |
| `sigma_comparison_decimal` | error (`harfanglab` only) | A decimal with `gt`, `gte`, `lt` or `lte`, which HarfangLab's tenant refuses; not beside `version`, where `3.2` is a version |
| `sigma_aggregation` | error / warning | Sigma 1 aggregation or `near` after the condition (removed in 2.0); under `harfanglab` an error for `count()`, which the tenant refuses, and a warning for the others, whose support is not documented |
| `sigma_modifier_unsupported` | error (`harfanglab` only) | A modifier the specification has and HarfangLab's list lacks (`neq`, `i`, `m`, `s`, `minute` to `year`): the tenant refuses the rule. A tenant refusal was observed for `re\|i`; the other nine are refused because HarfangLab's list is closed, not observed one by one |
| `sigma_unknown_logsource` | hint / error, or warning | `harfanglab` (an error unless said otherwise, harfanglab-1.0 1.40 "Unknown log sources and fields"): no `product` (a warning), neither a `category` nor a `service`, a product outside `windows`, `linux`, `macos` or a category the product lacks (a warning beside a `service`, and for the nine `file_*` categories the tenant takes with no product), a `service` outside the eight of harfanglab-1.0 1.32 (`application`, `security`, `system`, `powershell`, `powershell-classic`, `defender`, `terminalservices-remoteconnectionmanager`, `terminalservices-localsessionmanager`): an error, the tenant refuses it, except `auditd` and `sysmon` (a warning: the API lists them, the documentation does not); a listed service under another product than `windows` (a warning). `standard`: a product, category or service no taxonomy row has |
| `sigma_unknown_field` | hint / error, or warning | A field name outside the log source's fields, the nearest name suggested. `harfanglab`: when the (product, category) pair is in the catalogue, an error for a field of another pair and for the seven names #4199 records as refused (the recording tried them on every pair, `Catalog::harfanglab_tried`), and a warning for any other name, for `EventID`, and beside a `service`; a listed service with no category has the `eventlog` field family (the 86 fields #4197 recorded and `EventID`, without the seven the tenant refuses, harfanglab-1.0 1.32) and the shared families, and another is an error; an `event_data.` or `user_data.` field is a field of a Windows service or of `eventlog`, and an error elsewhere. `standard`: only where the taxonomy lists fields for the log source |
| `sigma_unused_identifier` | warning | A search identifier no condition reaches (not named, not matched by a pattern, not covered by `them`, not starting with `_`) |
| `sigma_all_of_them` | hint | `all of them`, which Sigma discourages |
| `sigma_unknown_attribute` | hint | A top-level key the specification does not define (custom attributes are allowed) |

The severity of each code in each dialect is the specification's table ([Diagnostics](https://github.com/opentidehq/specifications/blob/main/specs/languages/sigma-1.0.md#diagnostics)); every code has a conformance file `fixtures/languages/sigma/invalid/<code>.<dialect>.sigma` there.

## Hosts

| Host | How Sigma arrives |
|------|-------------------|
| `opentide validate query` | `--file x.sigma`; `--platform harfanglab --file x.yml` (above). `--platform` on any other platform refuses a Sigma file (`--platform sentinel checks kql: not x.sigma (sigma)`) |
| `opentide validate` (`queries` check) | a HarfangLab rule's `sigma` block |
| `opentide lint --file x.sigma` | the queries check's warnings and hints |
| MCP `validate_query` | `platform: harfanglab` with `language: sigma`, or a Sigma text with no language |
| The language server | `.sigma`, the id `sigma`, or a YAML document that reads as Sigma and is no Tide object (above); `opentide/analyze` with `language: sigma` |
| WebAssembly, `@opentide/lsp-client` | id `sigma`, pattern `**/*.sigma`; `analyze_query` in the Python binding |
| Editors | Helix, Neovim and Zed map `*.sigma` to `sigma` (`editors/`) |

## Proof

| Suite | What it holds | Where |
|-------|---------------|-------|
| Corpus gate | `crates/testdata/corpus/sigma/` fixtures, one valid and one invalid per production | `crates/opentide-analysis/tests/corpus_gate.rs` |
| Parser tests | the lexer, the tree, the typed AST over `sigma.ungram`, the depth contract | `crates/opentide-sigma/tests/`, `src/tests.rs` |
| Registry and hosts | `.sigma` as a query file; `.yml` and `.yaml` Sigma on HarfangLab only; a Tide object never read as Sigma; the language server's `document_language` | `crates/opentide-schema` (`platforms.rs`), `crates/opentide-analysis` (`queries.rs`), `crates/opentide-cli/tests/validate_query.rs`, `crates/opentide-lsp` (`src/server.rs`, `tests/e2e_stdio.rs`), `crates/opentide-core` (`text.rs`) |
| pySigma oracle | pySigma 2.5.x loads a file exactly when the engine reports no error, on every rule of SigmaHQ at `5ba74f21` (3,807, agreeing) and on the specification's fixtures; the listed differences are `sigma_duplicate_key`, `sigma_parse_error` outside the YAML subset and on a search named by a reserved word (`selection and not`), an IPv6 zone id in a `cidr` value, a search identifier with no value, and under `harfanglab` `sigma_modifier_unsupported` (pySigma, which has no dialect, loads the rule), `sigma_comparison_decimal` (the tenant refuses what pySigma, with no dialect, loads), the aggregations other than `count()` (a warning there, which pySigma refuses), a value beside `version` that is not a version (a warning there, #4303; pySigma has no `version`), and upper-case `AND` and `OR` (keywords there, refused by pySigma) | `scripts/engine/oracles/sigma/` (`oracle.yml` → pySigma), exceptions in `crates/testdata/oracles/exceptions.toml` `[[sigma]]`; [oracles README](../../scripts/engine/oracles/README.md#sigma) |
| Fuzzing | the `sigma` target: a setting (the platform picks the dialect), then the text, through the analysis and every editor request; its seeds are rules, a correlation, a filter, YAML forms and broken files | `crates/opentide-fuzz/` (`src/targets/lang.rs`, `seeds/sigma/`), class `deep` in `xtask/fuzz.toml` |
| Throughput | parse and analysis instructions and allocations over the corpus and the vendored SigmaHQ rules | `crates/opentide-analysis/benches/throughput.rs`, `tests/bench/instructions.toml`, [THROUGHPUT.md](THROUGHPUT.md) |
| SigmaHQ rules | a vendored, unmodified subset (Detection Rule License 1.1) with `.broken` twins | `crates/testdata/conformance/external/` (with the analysis engine) |

