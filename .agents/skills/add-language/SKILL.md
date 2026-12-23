---
name: add-language
description: Add a query language to opentide's engine (Sigma) - the step-by-step checklist from deciding the language through LanguageId, a pure-Rust parser on opentide-parse (logos lexer, hand-written grammar, rowan, .ungram), ADR 0013 catalogs, HighlightSpec and its KEYWORDS table, ADR 0014's analysis rules and §5a's single walk, the depth contract, YAML and hunt injection, every place a language is wired (registry, CLI, MCP, hosts, editors, CI), the proofs (corpus gate, vendor differential, work counts, throughput budgets, fuzz target, snapshots) and the docs and companion updates, with a definition of done. SQL stays unsupported. Use when creating a new engine crate or parser.
license: EUPL-1.2
metadata:
  author: opentidehq
---

# Add a language

This is the checklist. Every rule it names is written down once, in the file it links; read that
file at the step, not this summary of it. A language is done when every box of
[Definition of done](#definition-of-done) is ticked in its pull request, or the pull request says
why a box does not apply.

**Models to copy.**

- `opentide-esql` and `opentide-eql`: the most complete languages, with a `.ungram`, an AST
  conformance test, catalogs, hover, completion and signature help.
- `opentide-eql` and `opentide-yaral`: analysis that reads the tree through the generated
  accessors of its `.ungram` (`src/semantics.rs`, `src/analysis/`), never children by kind.
- `opentide-falco`: the smallest complete crate (`build.rs`, catalogs from a generator, block
  context from Tide). Its port of libsinsp's parser, which still reads what its tree cannot
  stand for (`src/lower.rs` and `src/lib.rs` say what), is an exception (#1612): do not copy it.
- `opentide-lucene`: the single walk for the checks and the highlight (ADR 0014 §5a,
  `src/check.rs` on `src/tree.rs`'s `walk_once`).
- `opentide-exabeam`: a language whose specification ships a reference checker. Record the
  checker's verdicts as a conformance corpus (`scripts/engine/sync_exabeam_conformance.py`) and
  hold the one tree to them. Its port of the checker as a second, verdict parser beside a tree for
  highlighting is an exception (#1612): do not copy it.

Detection-authoring skills live in `opentidehq/skills`; they are not an engine.

SQL stays unsupported until a real dialect and grammar are chosen. A stub parser or a fake
highlighter is not a language, and a platform whose language is unspecified gets no offline check
(`supported: false`, or a usage error naming `--live`), never a fake pass.

## The rules a language meets

| Rule | Where it is written |
|------|---------------------|
| Pure Rust: a logos lexer (or one by hand where the language lexes by context), a hand-written recursive-descent or Pratt grammar on `opentide-parse`, a lossless rowan tree. No C, no `cc` or `*-sys` crate, no `unsafe`, no generated parser | [ADR 0012](../../../docs/internal/adr/0012-pure-rust-parsing.md), [`parser`](../parser/SKILL.md), [`crates/opentide-parse/AGENTS.md`](../../../crates/opentide-parse/AGENTS.md) |
| One tree per query: the parser builds one rowan tree, and the checks, the highlight and the assists all read it. No second parser for the verdicts, no tree that only highlights | [`parser`](../parser/SKILL.md) "Rules", ADR 0014 §5a |
| A typed AST: every new language has `src/<id>.ungram` and the `src/generated/ast.rs` that `cargo xtask codegen` writes from it, with **no** exemption for a tree that only highlights. The analysis navigates the generated accessors (`WhereOp::predicate()`), not children by kind: `opentide-eql` and `opentide-yaral` are the precedent | [`parser`](../parser/SKILL.md) "Typed AST", [`crates/opentide-parse/AGENTS.md`](../../../crates/opentide-parse/AGENTS.md) |
| The depth contract: `Grammar::max_depth` (one `TooDeep`, the rest in one error node), `MAX_TREE_DEPTH` and `TreeTooDeep`; a new language's nesting floor is `NESTING_CEILING` (1 000 levels); every token class safe at 1 000 000 characters on a 1 MB stack; linear on broken input; recovery that never makes broken input noisier | ADR 0012 decision 4, [`parser`](../parser/SKILL.md) "Rules" |
| Catalogs: generated TOML in ADR 0013's form, built and indexed once in a `OnceLock`, read item by item through `opentide_core::catalog` (`array_items`, `preamble`, `compiled_in`), never `toml::from_str` on a whole file; included with `concat!(env!("OPENTIDE_ASSETS"), ...)`, which the crate's `build.rs` sets | [ADR 0013](../../../docs/internal/adr/0013-language-catalogs.md), [`catalogs`](../catalogs/SKILL.md) |
| Analysis: nothing shared copied per call (`HighlightSpec::shared()`, not `load()`); indexes and prepared suggestions built once per catalog; memos keyed by what they read and bounded; a cheap bound before an expensive measure; walk once, from where the answer is; measured with callgrind; held by work counts | [ADR 0014](../../../docs/internal/adr/0014-analysis-performance.md) §1 to §7 |
| One layout: each part of the crate in the file [ADR 0017](../../../docs/internal/adr/0017-language-crate-layout.md) names for it (step 2); a canonical file may become a directory, and domain modules sit beside them, listed in the crate's `AGENTS.md` | [ADR 0017](../../../docs/internal/adr/0017-language-crate-layout.md), [`parser`](../parser/SKILL.md) "The crate layout" |
| One walk: the checks, the highlight and the assists in one preorder walk over every element of the one tree, held by a count of element visits equal to the tree's element count. The walk is `opentide_parse::walk_once` (Falco's and Datadog's `check::walk` show the use); do not write one of the crate's own | ADR 0014 §5a (#1588) |
| Highlighting: HighlightSpec captures from the tree; a capture is appended, never renamed (a minor bump of `highlights/spec.toml`'s `[meta].version`); the TextMate grammar's keywords come from the `KEYWORDS` table, the Monaco and Helix themes from the spec's captures | [`parser`](../parser/SKILL.md) "Highlighting", [`crates/opentide-highlight/AGENTS.md`](../../../crates/opentide-highlight/AGENTS.md) |
| I/O and concurrency: no `std::fs` in an engine's `src/`; no `async` or tokio in the engine; CPU work on rayon, network I/O only on the one process runtime (#1558) | [`crates/AGENTS.md`](../../../crates/AGENTS.md) "Hard rules", [`rust-engine`](../rust-engine/SKILL.md) |
| Errors, panics and lints: no panic on user input, `thiserror` in the engine, `#[expect(..., reason)]` on the narrowest item, `missing_docs` for every new crate | [`rust-engine`](../rust-engine/SKILL.md), [`crates/AGENTS.md`](../../../crates/AGENTS.md) "Lints", [`rust`](../rust/SKILL.md) |
| The facade's semver: platforms and query languages are open sets by policy: adding one is always a minor release, never a major. `LanguageId`, re-exported by `opentide` (its `analysis` feature), is `#[non_exhaustive]` and `QUERY_LANGUAGES` a slice from 1.2.0 ([ADR 0015](../../../docs/internal/adr/0015-languages-and-dialects.md) §6, option B as amended; [#1911](https://github.com/opentidehq/opentide/issues/1911)), so a new variant is an **Added** entry, not a **Breaking** one | [`crates/opentide/AGENTS.md`](../../../crates/opentide/AGENTS.md) |

**The existing exceptions**, each with what owns it, listed here once; `EXCEPTIONS` in
[`xtask/src/languages.rs`](../../../xtask/src/languages.rs) holds the same gaps for
`cargo xtask check-languages`, but for Falco's, which no artefact stands for. A change that
closes one removes its entry (the check fails on an entry that waives nothing); a new language
adds none.

- Exabeam: two parsers, a hand-written verdict parser beside a CST that only highlights, and
  no `.ungram` (#1612).
- Falco: one parse. The highlight reads the tree's kinds and the checks read libsinsp's AST off
  its typed AST (`src/lower.rs`), but a port of libsinsp's parser beside it reads syntax errors,
  texts list expansion rewrote, tunings and the lexing differences `lower.rs` lists (#1612). It
  has no `EXCEPTIONS` entry.
- kuery and Lucene, whose trees have a few kinds, and YARA, which reads `yara-x-parser`'s tree,
  have no `.ungram` ([ADR 0012](../../../docs/internal/adr/0012-pure-rust-parsing.md)).

## Checklist

`<id>` is the public language id (`kql`, `yaral`), `<Id>` its `LanguageId` variant.
`cargo xtask check-languages` (also run by `cargo test -p xtask --test language_wiring`, which
adds MCP's manifest lists) lists, with its file, every artefact a query language is missing:
its crate, `AGENTS.md`, workspace entry and layer, `PARSER_CRATES`, `check-io-free.sh`, the
`.ungram`, its generated AST, a use of that AST outside `generated/` and its conformance test,
codes, `ENGINE_REFERENCES`, its row in the engine registry, the `KEYWORDS` file and TextMate grammar, the
registry's offline languages and suffixes, the output schema, the Python stub, the npm client,
the WASM smoke sample, the editors, the corpus and its `LANGUAGE.md` section, the corpus gate's
arm, the depth floors, a 1 MB-stack test, the parser baseline, the external test or oracles
README row, the throughput rows and budgets, and the fuzz target, its class in `xtask/fuzz.toml`, script and seeds; MCP's
`default_language` has its own test. Run it after step 1 and again at the end. It does not see
the corpus gate's tags and lists, `tests/long_runs.rs`, the keyword test, the goldens, the Tide
and highlight injection tables, the engine's `Setting` mapping and editor hooks, the docs and
changelogs, or the companions: read those boxes with care. Steps 1 to 5
add arms to `match`es across the workspace (the id, the keywords and TextMate tables, Tide's
platform tables). Outside `opentide-core` those `match`es have a wildcard arm (`LanguageId` is
non-exhaustive), so the compiler does not point at them: the wiring test and `default_language`
do. The analysis, hover, completion and signature help of the language are not among them: they
read the engine registry (step 5), and a language with no row there fails its test. The language
works only at the end of step 5. Work
them on one branch and check each crate as you go (`cargo check -p <crate>`). Step 6's proofs run once it builds.

### 0. Decide what the language is

- [ ] **A language, a dialect or a profile.** Apply [ADR 0015](../../../docs/internal/adr/0015-languages-and-dialects.md)'s
  three tests, in order, and write the answer in the issue:
  1. Does the vendor's syntax change the tree's shape, or have constructs the shared grammar has
     no node for?
  2. Does the vendor publish its own reference?
  3. Does a file need its own suffix or keywords?

  If no test is met, the syntax is a dialect (chosen by platform, through the crate's one
  `Dialect::for_platform`) or a profile (chosen by position). It is then not a new language, and
  this checklist does not apply. A dialect or profile never becomes a parameter of the lexer or
  parser.
- [ ] **The language and its grammar.** Read the platform's model in `opentide-schema`
  (`src/objects/platform/<platform>.rs`), its deploy body in `opentide-compile`, its live check in
  `opentide-connectors` and its row in the registry
  ([`platforms.rs`](../../../crates/opentide-schema/src/platforms.rs): `runner_languages`,
  `offline_languages`). Where they name different languages (SentinelOne's rules are S1QL 2.0,
  while its hunts and its `opentide query` runner are PowerQuery: one engine reads both, as S1QL's `rule` and `search` profiles), settle which one the engine checks, for rule
  blocks and for hunts, in an issue before writing code.
- [ ] **The sources.** The grammar's reference, the field and function reference the catalogs
  come from, and public rules for the conformance corpus, each with its licence. Where one is not
  public, say so in the issue: the catalogs then hold only what the engine can state, and the
  public-rule step uses the vendor's published examples, or says none exist.
- [ ] **The names.** The id (lower case, the vendor's own short name, never `sql`), the
  `LanguageId` variant, the crate `opentide-<id>`, the code prefix `<id>_`, the file suffixes.

### 1. The id

- [ ] `LanguageId::<Id>` in `crates/opentide-core/src/lib.rs`: `as_str`, `parse`, `Display`, the
  serde rename, `from_extension` for each file suffix, and `QUERY_LANGUAGES`.
- [ ] Its diagnostic codes in `opentide_core::codes`, prefixed `<id>_`, each a line of the `codes!`
  table (constant, `codes::ALL` entry and `codes::describe` sentence at once) in a
  `// --- <language>` section of its own; an unknown
  construct gets a stable code, not a free-form message.
- [ ] `scripts/engine/check-names.sh` passes (`opentide`, never `otide`; no `opentide-sql`).

### 2. The crate and the parser (`crates/opentide-<id>`)

- [ ] The files in [ADR 0017](../../../docs/internal/adr/0017-language-crate-layout.md)'s layout.
  Each one has one role, and a file may become a directory (`parser.rs` to `parser/mod.rs`).
  `cargo xtask check-languages` holds the paths, and the [`parser`](../parser/SKILL.md) skill's
  "The crate layout" says when each is required:

  ```
  AGENTS.md
  src/lib.rs           API, dispatch, debug_* hooks; no logic
  src/syntax.rs        SyntaxKind, Lang, SyntaxNode, SyntaxToken
  src/lexer.rs         the lexer
  src/parser.rs        the grammar (or parser/)
  src/<id>.ungram      and src/generated/ast.rs (cargo xtask codegen)
  src/ast_ext.rs       helpers on the typed AST (optional)
  src/check.rs         the one walk: diagnostics, each token handed to the highlight
  src/highlight.rs     a token's capture
  src/assist.rs        hover, completion, signature help
  src/catalog.rs       and src/catalog_model.rs, when data/catalogs/<id>/ exists
  tests/lexer_corpus.rs  tests/parser_corpus.rs  tests/ast_conformance.rs  tests/parser_depth.rs
  tests/long_runs.rs     tests/keywords.rs       tests/trees.rs
  ```

- [ ] The crate: a member and a `[workspace.dependencies]` entry (`version = "=<workspace
  version>"`) in the root `Cargo.toml`; `readme = "../COMPONENT.md"`; Falco's `build.rs`
  (`OPENTIDE_ASSETS`); an `AGENTS.md`; crate docs (`missing_docs` holds).
- [ ] Its place: `xtask/layers.toml` (a query language is `foundation` tier 2, beside
  `opentide-cql`, unless it reads another language's grammar, as Lucene reads kuery's) and the
  `WORKSPACE` graph and crate count of `xtask/src/layers.rs`'s test; `cargo xtask check-layers`.
- [ ] Its name in `scripts/engine/check-io-free.sh` and in `scripts/ci/changes.py`'s
  `PARSER_CRATES` (without it, its pull requests never run the WASM job, where 1 MB-stack failures
  show).
- [ ] `SyntaxKind`, the lexer, the grammar into the one tree, and `src/<id>.ungram` with
  `src/generated/ast.rs` from `cargo xtask codegen`, as [`parser`](../parser/SKILL.md) lays them
  out: no second parser and no highlight-only tree. A plain `parses(text)` that builds the tree
  and nothing else (the bench's parse mode).
- [ ] A quoted string is scanned by the toolkit's kernel, `opentide_parse::quote_end` under the
  language's `QuoteRule` and a `Skip` memo in the lexer's `extras` (#2910; Kibana KQL's
  `scan::quote_scan` is the shortest user): never a scanner of its own, and no second scan of
  the text (a diagnostic reads the lexemes, as Kibana KQL's `first_unclosed` does).
- [ ] A writer that puts user text inside quotes is an `opentide_core::escape::Escapes` table: the
  language proves it well formed and that its real reader agrees with `read` on text with nothing
  bare (`opentide-kql`'s `lemma_kql_read_agrees`), and the round trip follows from core's theorem.
  A reader or writer not of that shape (Falco's quoting only when needed, the CI annotations'
  `%0A`) says why in its module docs. Secrets in any output go through `opentide_core::mask`, and a
  `&str` cut from a range the lexer computed through `opentide_core::text::cut`: never a copy of
  either in the language crate (`verus` section 1's kernel table lists the rest).
- [ ] The hidden hooks the corpus gate reads: `debug_kinds`, `debug_node_kinds` and
  `debug_error_kinds` (`opentide-kuery` has the shortest set).

### 3. Catalogs

- [ ] `data/catalogs/<id>/`, written by a `scripts/engine/sync_<id>_catalog.py` in ADR 0013's form
  (facts from upstream, summaries written here; `sync_falco_catalog.py` is the pattern), with the
  upstream's `NOTICE` or `LICENSE` beside it and listed in `pyproject.toml`'s `license-files`.
- [ ] `src/catalog.rs`: `Catalog::cached()` builds and indexes it once in a `OnceLock`, with no
  rayon, lock or other catalog inside the build. Two tests: the files read item by item equal
  `toml::from_str` of the whole files, and `cached()` loads the expected counts
  (`opentide-falco`'s `catalog.rs`).

### 4. Analysis and highlighting

- [ ] The analysis (diagnostics, hover, completion, signature help) in the crate, to ADR 0014:
  shared data borrowed, indexes and suggestion candidates prepared in the catalog's build, memos
  keyed by what they read (the catalog's identity among it) and bounded, cheap bounds before edit
  distances.
- [ ] The checks, the highlight and the assists read the one tree, in one walk (§5a), and the
  checks reach nodes through the generated accessors (`opentide-eql`'s `src/semantics.rs`,
  `opentide-yaral`'s `src/check/`), not by matching `SyntaxKind` over `children()`.
- [ ] HighlightSpec captures (the crate's `highlight`); new captures appended to
  `highlights/spec.toml`'s `legend`, with a minor bump of its `[meta].version`.
- [ ] `crates/opentide-highlight/src/keywords/<id>.rs` (`KEYWORDS`), wired in `keywords.rs`
  (`mod`, `keywords()`, the test's language list); the comment pattern and TextMate scope in
  `crates/opentide-highlight/src/lib.rs`; the `tmLanguage` file `generate-highlights` writes
  (`crates/opentide-lsp/src/main.rs`); a test in the crate (`tests/keywords.rs`, as Exabeam's)
  that holds the table to the tokens the lexer cuts.

### 5. Wiring

- [ ] **The engine and its registry row** (#1953). In the crate, `src/lib.rs` re-exports
  `opentide_highlight::AnalyzeResult` (never a struct of its own; a result with more than a
  diagnostics and tokens, as Kusto's HIR, goes on another type) and has an `Engine`
  implementing `opentide_highlight::QueryEngine`:
  - `language()` and `analyze_for(source, &Setting)`, the one required method. It maps the
    `Setting` onto the crate's own types (`platform` picks the dialect through the crate's one
    `Dialect::for_platform`, `profile` is `File`, `Search` or `Rule`, `stack` is for ES|QL) and
    ignores what the language lacks. A file on its own is `Setting::default()`.
  - `highlight`, `hover`, `completions` and `signature_help` are optional. The defaults are the
    analysis's tokens and no hover, completion or signature help: override what the crate has.
  - What only a Tide object supplies (ECS indices, Falco's block context, a YARA-L rule's
    assembled sections) stays out of the engine, in `analyze_injections`.

  Then one row, `&opentide_<id>::Engine`, in `ENGINES` in
  `crates/opentide-analysis/src/tide/engines.rs` (and the crate in `opentide-analysis`'s `Cargo.toml`).
  `opentide_analysis::{analyze, analyze_query, hover, completions, signature_help}`, Tide's
  injections and so the language server, the CLI, MCP, the WASM build and the Python binding
  look the language up there: there is no arm to add in `opentide-analysis`. Add the language's valid and broken query to `samples` in
  `crates/opentide-analysis/src/lib.rs`'s tests (`every_query_language_is_analysed`) and a case
  to the registry's tests in `engines.rs`. The `tide` module holds no hover, completion or
  signature help of its own: it only runs the engine on injected text and remaps the result.
  A language Elastic reads (ES|QL, EQL, Kibana KQL, Lucene in its Elastic dialect) also gets the
  ECS fallback for its hover and completion, `ecs_applies` in `opentide-analysis`.
- [ ] **`ENGINE_REFERENCES`** in `crates/opentide-analysis/src/queries.rs`: the code prefix and its
  reference. It decides that `opentide lint` reports the language's findings, and the reference
  each `opentide explain` page and code frame cites; no test fails without it.
- [ ] **Tide.** If a platform embeds the language: `crates/opentide-analysis/src/tide/` (the module
  of the same crate, so no dependency to add; `platform_field_language` in `mod.rs` for the block's
  query fields; `analyze_injections` in `mod.rs`, which runs the language's registry engine on each
  injected query with its block or hunt context as a `Setting`, and adds what only Tide knows;
  `hunt_query_language` in `injection.rs` for a hunt's
  `system`; the docs table there), `crates/opentide-highlight`'s `EMBEDDED_QUERIES` (or `EMBEDDED_LIST_QUERIES`, for a list item's query; the TextMate
  grammar's injections), the injection table in
  [`docs/engine/ARCHITECTURE.md`](../../../docs/engine/ARCHITECTURE.md), and tokens remapped onto
  YAML coordinates after the block-scalar indent is stripped.
- [ ] **The registry**, [`platforms.rs`](../../../crates/opentide-schema/src/platforms.rs):
  `offline_languages` and `query_file_suffixes` (what `validate query` accepts), and its tests.
  `validate`'s `queries` check, `validate query` and MCP's `validate_query` read it.
- [ ] **The command line and MCP.** In `crates/opentide-cli`: `src/tree.rs`'s `SUFFIX_ORDER`
  (help order); `src/mcp/queries.rs`'s `default_language` (it falls back to `kql`) and its tests;
  `data/mcp/manifest.json`'s offline list; `data/output-schemas.json`'s `language` enum
  ([`mcp-server`](../mcp-server/SKILL.md), [`golden`](../golden/SKILL.md)).
- [ ] **Hosts and editors.** The language server's `Session::language_for`
  (`crates/opentide-lsp/src/session.rs`) needs no change, since it reads `LanguageId::parse` and
  `from_extension`, but its test in `src/server.rs` and an e2e frame in `tests/e2e_stdio.rs` take
  the language; `editors/helix/languages.toml`, `editors/nvim/opentide.lua`,
  `editors/zed/opentide.json`; `packages/lsp-client/src/index.ts` and its test
  ([`lsp-host`](../lsp-host/SKILL.md), [`wasm-hosts`](../wasm-hosts/SKILL.md)). The WASM build
  needs no export per language, but `scripts/engine/wasm-smoke.mjs` takes a sample.
- [ ] **Generated docs.** `opentide-compile`'s `src/generate/docs/platforms.rs` names the code
  fence of the platform's queries.

### 6. Proof

- [ ] **Corpus gate.** Fixtures under `crates/testdata/corpus/<id>/`, each tagged on its first
  line in the language's comment syntax (`// prod:<rule> valid`; a language without comments puts
  it on a `#` first line the gate strips, as Kibana KQL and Lucene do; `<rule>` is the snake_case
  of the `SyntaxKind`), a section in
  [`docs/engine/LANGUAGE.md`](../../../docs/engine/LANGUAGE.md), and the language in
  `crates/opentide-analysis/tests/corpus_gate.rs`: a `kind_names` arm, its tags, tokens and
  unlocated lists, and its own gate test with the structural kinds and their reasons. Every
  `__invalid` fixture must be rejected.
- [ ] **Shape.** Every corpus tree that parses without an error conforms to the `.ungram`
  (`tests/ast_conformance.rs` in the crate, as `opentide-eql`'s).
- [ ] **Depth and length.** In `crates/opentide-analysis/tests/deep_queries.rs`: the floors
  (`*_NEST_FLOOR = NESTING_CEILING`, `*_CHAIN_FLOOR`) and the language in the long-chain and
  precedence-chain tests. In the crate: `tests/parser_depth.rs`, the 1 000 000-character test of
  every token class on a 1 MB stack, and `tests/long_runs.rs`, which compares growth (n against
  4n), never an absolute time.
- [ ] **Baselines.** In `crates/opentide-analysis/tests/`: `parser_baseline.rs` (each file's
  diagnostics and tokens), `plain_parses.rs` (a row), `goldens.rs`, and
  `raw_query_composability.rs` (the same finding on a raw file and in the Tide block). Read every
  new snapshot before committing it.
- [ ] **Public rules.** `crates/testdata/conformance/external/<id>/`: unmodified public rules, a
  `<name>.broken.<ext>` twin with one injected fault each, the source and licence in `SOURCES.md`.
  A test of the language's own, `crates/opentide-analysis/tests/external_<id>.rs` (as
  `external_falco.rs`; `external_corpus.rs` is KQL's and SPL's), asserts the fault on the longest
  prefix that parses and a diagnostic on every broken file. Never delete a public rule because it
  does not parse yet.
- [ ] **Against the vendor.** Where the vendor publishes a parser or checker: a mode of
  `scripts/engine/oracles/oracle.py`, or a directory of its own under `scripts/engine/oracles/`
  (as `falco/` and `yara/`), `[[<id>]]` entries in `crates/testdata/oracles/exceptions.toml`, a job
  in `.github/workflows/oracle.yml`, and the reference's packages in
  `scripts/engine/license-scan.sh` (the reference never ships). Where only a tenant API checks
  queries, a tenant mode (Carbon Black's) is the differential. Where none exists,
  `scripts/engine/oracles/README.md` says why. A port of a reference checker also records its
  verdicts as a conformance corpus (Exabeam, Falco).
- [ ] **Work counts.** Each ADR 0014 optimisation held by a test that counts work and fails on the
  naive path (put the old path back and watch it fail), and §5a's element-visit count.
- [ ] **Throughput.** A row in the `LANGUAGES` table of
  `crates/opentide-analysis/benches/throughput.rs`, a row in
  [`docs/engine/THROUGHPUT.md`](../../../docs/engine/THROUGHPUT.md), and the language's
  instruction and allocation budgets in `tests/bench/instructions.toml`:
  `cargo xtask throughput --record --language <id>` (#1581). Its corpus figures are in the range of
  the other languages', and a callgrind of the warm loop shows no setup repeated per call.
- [ ] **Fuzzing.** The target in `crates/opentide-fuzz/src/targets/lang.rs` (the `language!` list,
  which runs `exercise`) and its two lines in `crates/opentide-fuzz/tests/replay.rs`'s `target!`
  (`crates/opentide-fuzz/README.md`); its class under `[target]` in `xtask/fuzz.toml`, which the
  nightly plans from; its seeds in `crates/opentide-fuzz/seeds/<id>/`. `cargo xtask check-languages`
  checks the three; a crash the fuzzer finds is saved in `crates/opentide-fuzz/regressions/<id>/`.
- [ ] **The command line.** `crates/opentide-cli/tests/validate_query.rs` checks a query file of
  the language offline. A platform that gains an offline check changes `validate`'s and
  `validate query`'s output: the cases in `tests/golden/cases.toml` and their reviewed snapshots,
  the generated workspaces' queries (`xtask/src/corpus/`) and their snapshots
  ([`golden`](../golden/SKILL.md)). A new supported platform or MCP surface is a decision the
  issue of step 0 records, not only a snapshot update.

### 7. Docs, release and companions

- [ ] `docs/engine/<LANGUAGE>.md` (what is checked, and against which source; `FALCO.md` and
  `YARAL.md` are the models) and its page in `docs/engine/meta.json`.
- [ ] The lists that name every language: `src/opentide/_native/__init__.pyi`'s `Language`
  literal, `docs/engine/EDITORS.md`, `docs/cli/lsp.md`, `crates/opentide-analysis/benches/analyze.rs`,
  `crates/AGENTS.md` "Product" and its layer table,
  [`docs/engine/LANGUAGE-HARNESS.md`](../../../docs/engine/LANGUAGE-HARNESS.md)'s suffixes,
  `rust-engine`'s `LanguageId` list, `lsp-host`'s ids and suffixes, the `parser` skill's
  description, the oracles README.
- [ ] A platform's offline engine changed: the table in the root `AGENTS.md` "Platforms",
  `docs/cli/validate.md` and `docs/usage/concepts/platforms.md`. `docs/cli/diagnostics.md` comes
  from `cargo xtask codegen`.
- [ ] A changelog fragment in `changelog.d/` ([`release-notes`](../release-notes/SKILL.md)) and one
  in `crates/changelog.d/`, with the **Added** entry for the new `LanguageId` variant
  ([`engine-release-notes`](../engine-release-notes/SKILL.md)).
- [ ] The new crate's name in [`docs/internal/publishing.md`](../../../docs/internal/publishing.md):
  its first publish to crates.io needs the maintainers' token.
- [ ] A language that comes with a new platform: the platform is held to the root `AGENTS.md`
  "Definition of done" item 7 and [`review-checklist`](../review-checklist/SKILL.md) item 8:
  pull-request staging creates, adopts by marker and retires. It deploys to a staging tenant
  from a pull request (create, update, disable, delete) as from the production job; where the
  vendor assigns the rule id, it finds an earlier run's rule by its marker (`adopts_by_marker`);
  and, whoever assigns the id, it deletes the staging copy of a change closed unmerged
  (`Deployer::retires_staged()`), its spec's "Pull-request staging" section first.
- [ ] A companion pull request on [opentidehq/skills](https://github.com/opentidehq/skills) (the
  platform skill, `coverage.json`), and one on opentidehq/vscode-extension (the language's id,
  suffixes and grammar), each linked from this one.

## Definition of done

- Every box above is ticked, or the pull request says why one does not apply.
- `cargo fmt --all --check`, `cargo xtask verusfmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`,
  `cargo xtask check-layers`, `cargo xtask check-languages` (with no new `EXCEPTIONS` entry),
  `cargo xtask codegen --check`,
  `bash scripts/engine/check-io-free.sh`, `bash scripts/engine/check-names.sh`,
  `bash scripts/engine/validate-skills.sh` and
  `cargo run -p opentide-lsp -- generate-highlights --check` pass.
- `cargo nextest run --workspace --profile ci` and `cargo test --workspace --doc` pass
  ([`rust`](../rust/SKILL.md)); `cargo xtask throughput --check` passes with the new budgets;
  CI's `facade` job passes (`LanguageId` is non-exhaustive, so the new variant is no breaking
  change), and `crates/changelog.d/` has its **Added** fragment; the minor bump comes with the release.
- `scripts/ci-local.sh --full` passes (the root `AGENTS.md`, "Definition of done").
- The parser had an independent adversarial review before merging ([`parser`](../parser/SKILL.md),
  "Tests"): the reviews found the 1 MB-stack and quadratic-on-broken-input bugs the corpus did not.

## Dispatch

`Session::language_for` selects the `LanguageId` from a reported language id, then from the URI
suffix (`LanguageId::from_extension`); the engine is the language's row in `ENGINES`. A reported
id the parser does not know is ignored and the suffix is used. Raw query files are first-class documents with an empty Tide workspace;
`crates/opentide-analysis/tests/raw_query_composability.rs` holds a raw file and the same text in a
Tide block to the same finding.

## Out of scope

- Rewriting the server onto `tower-lsp` or an async runtime.
- Shipping a vendor's library (Kusto.Language, a Splunk SDK, `yara-x`) in the binary: references
  stay in CI.
- Validating a platform whose language is unspecified.
