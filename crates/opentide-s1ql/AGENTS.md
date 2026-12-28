# opentide-s1ql — agent guide

The S1QL 2.0 engine (`s1ql`): SentinelOne's query language as STAR custom rules read it, in the
bodies of `configurations.sentinel_one.condition` and in `.s1ql` files (profile `rule`), and
PowerQuery as a hunt writes it, `response.procedure.searches[]` with `system: sentinel_one`
(profile `search`). The contract is the
specification
[`specs/languages/s1ql-1.0.md`](https://github.com/opentidehq/specifications/blob/main/specs/languages/s1ql-1.0.md)
(opentidehq/specifications): it wins over the code, and a difference is reported there. The
corpus is `crates/testdata/corpus/s1ql/` and, for the nodes only a hunt has,
`crates/testdata/corpus/s1ql-search/`, described in
[`docs/engine/LANGUAGE.md`](../../docs/engine/LANGUAGE.md).

| File | What |
|------|------|
| `src/lexer.rs` | The logos lexer. A name is one run (`a.b-c.d`, `sca:ingestTime`, a backslash escaping the next character) read by a callback, never by a repeated regex class (the 1 MB stack); a word operator and its `:matchcase` or `:anycase` is one token; `In Contains` and the 1.0 words are one `LEGACY_OPERATOR`. Quoted strings go through `opentide_parse::quote_end` with a memo; triple-quoted and raw strings (no escapes) have a memo of their own, so an unterminated one is scanned once |
| `src/unreadable.rs` | Why the lexer could not read a token, decided from the text and proved (`reason`): the parser records one neutral message for an error token, and `parse_error` asks once, for the error it reports; `parser::unreadable` holds the wording |
| `src/grammar.rs` | The grammar of a rule body and of a hunt as a specification, read by a proof run alone: `src/parser.rs` and `src/parser/pipeline.rs` are proved to accept exactly what it does (`docs/internal/proofs.md`). A change to the grammar changes both |
| `src/parser.rs` | The grammar on `opentide-parse`. The binary levels are one loop (`binary`) with its calls on an explicit stack that the rules which recurse pass down (a `Vec`, never an array in `binary`'s own frame: that frame waits while a group parses), and a call with its arguments and the calls chained after it waits there too (`Chain`), so a group or a call nests through about five small frames wherever it stands (1,000 levels on a 1 MB stack, a comparison and arithmetic before it or not); a level that opens more than four tree nodes stops at the toolkit's budget first; a run of one operator is one flat node; only a group, a prefix, a call, a method link and a ternary are levels of `MAX_DEPTH` (1,000). A rule body's pipe takes the rest of the text into one error node. The profile is an input (`Ctx`) |
| `src/parser/pipeline.rs` | A hunt's stages, subqueries, branches and lambdas. No word of a stage is a lexer keyword: a stage re-kinds the word it reads. `stages` parses every expression of a stage from its own frame, and `Body::step`, a state machine (`Body::rest` says what is left in each state), reads what stands between them: a subquery nests through the same few frames in every stage |
| `src/s1ql.ungram`, `src/generated/ast.rs` | The tree's shape, and the typed AST `cargo xtask codegen` writes from it |
| `src/check.rs` | The checks of the spec's rule profile in one walk (`walk`, ADR 0014 §5a), which hands each token to the highlight; a node's children are read through the typed AST (`ast::`), never by kind. The checks that need the whole query (`s1ql_contradiction`) collect on the way and decide when the walk ends |
| `src/check/pipeline.rs` | The checks of a hunt, in the same walk: which pipeline and stage it is in, what the stages before did (rows still events, sorted, capped), the names defined and used |
| `src/distance.rs` | A domain module: `within`, whether two names are at most `limit` edits apart, which the near-miss hints ask; proved with Verus against `opentide_core::suggest::osa` |
| `src/reading.rs` | What a filter says, as a plain tree (`Part`): no trivia, no syntax kinds, each form with its place. The detection MIR's lowering is made from it, and its meaning is defined over it (`opentide-lower`'s `s1ql::meaning`), so a change here is a change of both. It is total: what is too deep or too large is `Other` |
| `src/hunt.rs`, `src/hunt/` | What a hunt says, as plain data (`Hunt`): where its rows come from and what each command makes of them, its expressions as `reading`'s `Part`s with each name said to be a field or a column. `hunt::read` reads it from the tree and `opentide-lower`'s `s1ql::powerquery` lowers it, so what a command does to the names after it is decided here |
| `src/highlight.rs` | A token's capture from its kind and its parent's (`capture`), from the frozen HighlightSpec: a field is `property`, a regular expression a `string` |
| `src/catalog.rs`, `src/catalog_model.rs` | The catalogues (`data/catalogs/s1ql/`, generated from the pinned SentinelOne references): fields, `event.type` and `event.category` values, functions with their kind, commands, shortcuts, text operators. `build.rs` parses the TOML once (#1743) |
| `src/assist.rs` | Hover, completion and signature help, read off the lexer's tokens (the text being typed rarely parses); in a hunt, where the cursor stands (`stands`): a command, a stage's body, a filter |
| `src/tests.rs` | One section per diagnostic code: a case that reports it, one that must not; `src/tests/search.rs` is a hunt's |

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. Its domain modules are `src/distance.rs` and `src/unreadable.rs`.

## Place

foundation, tier 2: depends on opentide-core, -dataset, -parse, -highlight, -ocsf. Wired into
opentide-analysis (`ENGINES`) and the hosts by the language's wiring change, not by this crate.

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogue is pre-parsed by `build.rs`.
- Findings are `s1ql_*` codes from `opentide_core::codes`, with the spec's severities. There are
  two profiles: `search` for a setting whose profile is `Search`, `rule` for every other. A query that does not parse gets its first syntax error only
  (`s1ql_parse_error`; a `|` counts as a syntax error at its own offset, and is
  `s1ql_pipe_in_rule` when no other syntax error comes before it): advice on a tree recovery rebuilt is noise.
- A rule body's tree, findings and captures do not depend on the profile `search` existing: its nodes
  and token kinds are the ones `debug_search_node_kinds` lists, and none is made in a rule body.
- In a hunt a form nobody measured as refused is accepted (SentinelOne publishes no grammar), and a
  check that needs to know what a field is stops at the first stage that makes columns of its own or
  that the engine does not know. Only a rule body's functions of kind `scalar` are known there.
- `s1ql_subquery_too_long` and `s1ql_subquery_leading_not` are reported only for
  `Context::SUB_QUERY` (a correlation sub-query of a Tide rule); the `QueryEngine` has no flag for
  it, so the host that injects a sub-query calls `analyze_with`.
- A negation binds at the operand: `!a contains 'x'` negates the bare field `a`
  (`s1ql_unparenthesised_negation`); `a not in (…)` is read as a comparison and refused.
- A string is read one way: `\\`, `\'` and `\"` are the character and any other backslash is
  dropped; raw (`r'…'`) and triple-quoted strings have no escapes; `$"…"` is a regex shorthand
  whose backslashes are single-escaped: no backslash check, but the length and dot checks read it
  as written. After an operand a `*` is a multiplication unless `contains` or `matches` follows.
- An unknown field, an unknown `event.type` value, a bare field, a quoted number against a numeric
  field, the arity of a call and `field."key"` are not diagnostics: the catalogues make a finding
  only for the three the spec names (hyphen field, `event.type` case, unknown function) and three
  hints, the first `s1ql_field_near_miss`: a field that is not catalogued and is one edit (two from 16
  characters, `strsim::osa_distance` over the characters as written, case significant) from a
  catalogued one, suggested through `opentide_core::suggest::best`. It is reported only for a
  whole path (no accessor, no escape, no hyphen join), and a one-segment name only where a
  comparison's left side or `any()`/`all()` makes it a field: a bare word is a text search.
  When the name's first segment (before its first `.`) is the first segment of a catalogued
  field, only the fields under that segment are candidates: `osSrc.process.pid` is the OS-source
  process's own field, two edits from `src.process.pid` and not a typo of it. A path that
  `opentide_ocsf` resolves is never a near miss of a catalogued field (a real OCSF path is an
  OCSF-normalised event's).
- The second hint is `s1ql_ocsf_field` (specs/languages/s1ql-1.0.md 1.2): SentinelOne AI SIEM
  keeps the OCSF attributes of a normalised event at the event root with no prefix, beside its own
  fields and the producer's `unmapped.*`, so the root is not a closed namespace and only a near
  miss is a finding. For a whole path (the exclusions of `s1ql_field_near_miss`, no `:`) of two or
  more segments, whose first segment is not the first segment of a catalogued field (`src`,
  `event`, `url`, ...: those are `s1ql_field_near_miss`'s), and which `opentide_ocsf::first_miss`
  does not resolve, it is reported only when the segment OCSF lacks has a near miss
  (`opentide_ocsf::near_miss`, the house threshold: one edit, two from 16 characters, over the
  parent object's attributes, the event root's at index 0) whose replacement makes the whole path
  resolve; the suggestion is that path. A one-segment name is never reported, nor a path below a
  scalar. A field has one finding: `s1ql_field_near_miss` wins. It lives in `check.rs`, in the
  walk's `field` check (no domain module, no second walk); the cheap rejections come first and the
  near miss is computed only after a miss. Hover and completion read `opentide-ocsf` for an
  uncatalogued path whose first segment is no catalogued root (`assist.rs`).
- The third hint is `s1ql_ocsf_value` (specs/languages/s1ql-1.0.md 1.3): a literal compared by `=`,
  `==`, `!=`, `in` or `in:anycase` with an OCSF enum attribute (`check::ocsf_enum`: not under a
  catalogued root, resolved, not free-form, an integer with an enum; one segment is enough) that no
  class's enum holds. It is one check of the walk's `comparison`, one finding per literal. A number
  equals the integer it is worth (`4.0`, `3_002`, `'4'`); a uid of an extension the catalogue lacks
  is spared by `opentide_ocsf::is_unheld_extension_uid`, which opentide-datadog shares. A caption
  has its number as the suggestion only when `Resolved::captions` gives it to one number. The name
  attributes (`class_name`, `severity`) are not checked: the event root is shared with third-party
  fields. Hover reads the same gate for a number's caption (`assist.rs`).
- The nesting floor is 1,000 levels on a 1 MB stack, held by `tests/parser_depth.rs`; a change to
  the grammar's recursion is measured there first, and a hunt's in `tests/search_depth.rs`, which
  holds it on 768 KB too: a debug build's frames are larger on Windows.
