# opentide-sigma — agent guide

The Sigma engine (`sigma`): a rule's YAML read the way Sigma reads it. The lossless tree of a
Sigma file (a detection rule, a correlation rule, a filter, several documents to a file), the
typed AST over it, the checks of [sigma-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/sigma-1.0.md)
under a `Dialect`, the highlight, hover and completion, and the catalogues (the `Dialect`s' own
log sources and fields). Sigma is a language with dialects (`Standard`, `HarfangLab`), as ADR
0015 decides.

| File | What |
|------|------|
| `src/lexer.rs` | The hand-written, context-aware YAML lexer (no logos: indentation and flow depth are state), the second lexing (`splice`) that cuts a field key and a condition into pieces, and `input`, the verified gate that builds the parser's `Input` from their lexemes |
| `src/wildcard.rs` | A value's wildcards (`has_wildcard`, `wildcards`): proved |
| `src/resolve.rs` | What a plain scalar is in a value position: `NULL`, `BOOL`, `INT`, `FLOAT`, `TIMESTAMP`, `DURATION` (PyYAML's YAML 1.1 resolvers, the loader pySigma uses); and what PyYAML's constructors make of it: whether a date exists, whether a number is one a float holds, the tag a text names |
| `src/parser.rs` | The grammar on `opentide-parse`: YAML's block and flow collections by column, Sigma's structure by key path (`Ctx`), the condition grammar |
| `src/sigma.ungram`, `src/generated/ast.rs` | The tree's shape, and the typed AST `cargo xtask codegen` writes from it |
| `src/syntax.rs` | `SyntaxKind` (`kinds!`), `Lang`, the rowan aliases |
| `src/errors.rs` | The parser's one finding, `sigma_parse_error`: the first syntax error of a file (`syntax_diagnostics`) or of each document (`per_document`), as a diagnostic |
| `src/check.rs` | The one walk (ADR 0014 §5a): the nodes each document's checks need are kept as the walk meets them, each token goes to the highlight, and the checks run on the kept nodes when the walk ends |
| `src/highlight.rs` | A token's capture, from its kind and its ancestors' kinds |
| `src/model.rs` | The semantic model: a scalar's type and text (PyYAML's), the shape of a value, a field key's name and modifiers, the tables the walk keeps of a document |
| `src/attributes.rs` | The attributes of a rule, a correlation rule and a filter: the required keys, the unknown ones, each attribute's type and enumeration, the correlation's own keys |
| `src/logsource.rs` | The `logsource` against the dialect's catalogue (hints under `Standard`, warnings under `HarfangLab`) and the field list the log source selects |
| `src/search.rs` | The search identifiers: shapes, each field's modifiers against each other and against its values, `re` and `cidr` validity, `unknown_field` |
| `src/re2.rs` | The `re` modifier's patterns read as RE2 reads them (pySigma compiles with google-re2): a one-pass reader that refuses what RE2 refuses and hands `regex` a normalised pattern. The standard dialect's only: HarfangLab's patterns are `regex-syntax`'s (`search::rust_regex_error`) and never reach it |
| `src/condition.rs` | The condition: its references (`unknown_identifier`, `all of them`, patterns that match nothing, unused identifiers) and the Sigma 1 aggregation |
| `src/rule.rs` | The meaning alone: a file as its rules, correlations and filters, with typed values, a flat condition and the place of each part, for the lowering to the detection MIR (`opentide-lower`'s `sigma`). An entry that a check refuses keeps the reason (`Field::fault`) |
| `src/assist.rs` | Hover (from the tree: the token and its ancestors) and completion (from the line: the keys above the cursor give its path; the document gives its kind, log source and identifiers) over the catalogues; no signature help: Sigma has no calls |
| `src/lib.rs` | The API (`parse`, `Dialect`, `analyze`, `Engine`, `syntax_diagnostics`), the `debug_*` hooks; no logic |

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. `lexer.rs`, `resolve.rs`, `errors.rs`, `model.rs`,
`attributes.rs`, `logsource.rs`, `search.rs`, `re2.rs` and `condition.rs` are the crate's domain modules; `catalog.rs`, `catalog_model.rs` and `build.rs` hold
the catalogues.

## Place

foundation, tier 2: depends on opentide-core, opentide-parse, opentide-highlight and
opentide-dataset. Used by opentide-analysis.

## The tree

YAML's subset (block and flow mappings and sequences, plain, quoted and block scalars, anchors,
aliases, tags, directives, document markers, comments) with Sigma's structure laid on it by key
path: a top-level `logsource`, `detection`, `correlation` or `filter` wraps its value in a node of
that name; under `detection` and `filter` each search identifier is a `SEARCH_IDENTIFIER` whose
keys are `FIELD_KEY`s (`FIELD_NAME`, `PIPE`, `MODIFIER`), and `condition` is a `CONDITION` with
the condition grammar (`or` < `and` < `not` < `N of`/`all of`/`any of` < parentheses, the
Sigma 1 `| count() by x > n` and `| near` as an `AGGREGATION`). A plain scalar in a value position
is typed (`resolve.rs`), a key never is. Flat runs of `or` and of `and` are one node. Between two operands the upper-case `AND` and `OR` are keywords too (HarfangLab's tenant reads them; the parser never reads the `Dialect`), which `Dialect::Standard`'s checks refuse (`check.rs`: the first one is the document's one `sigma_parse_error`, and no other check of it runs); in an operand position they stay names.

## Invariants

- I/O-free: no `std::fs` in `src/`. Lossless: the tree's text is the source, whatever the input.
- **The lexer lexes YAML only; the parser decides what a scalar is.** A scalar is a field key
  (mapping key under a search identifier) or a condition (value of `condition`) only by where
  it stands, which the lexer cannot know. So the parse runs twice when it must: pass 1 records
  the scalars to cut (`Split`), `lexer::splice` replaces those lexemes by their pieces, pass 2 is
  the tree. A file with neither (a filter without conditions, a plain YAML file) is one pass.
  `debug_lex` is the first lexing.
- Both kinds of quoted scalar are scanned by the toolkit's kernel, `opentide_parse::quote_end`:
  `DQ` (a backslash takes the byte after it) and `SQ`, `Escape::Doubled`, YAML's single quote,
  whose only escape is `''` (`'C:\'` is a whole string), each through a memo of its own. An
  unclosed quote swallows the rest of the text, so no scan starts inside it: that is where the
  kernel's `Doubled` scan stopped (`resume_at`), and the work is linear. There is no scan of the
  lexer's own to keep.
- **The lexer is gated, not proved.** Its scans (`lex`, `splice`) are plain Rust, held by the
  corpus and `tests::the_scans_tile_without_the_gate`; `lexer::input` passes their lexemes through
  `opentide_parse::tile` and builds the parser's `Input` at a verified `Input::new` (#4120).
  The lexemes that tile come back as they are; a lexer that does not tile gets the source as one
  error token, never a tree that misses bytes. A new scan keeps the lexemes tiling (each from where
  the last ended, on a char boundary), and the gate's test says so if it does not.
- `wildcard.rs` is the one reading of a value's wildcards (`*` and `?` after an even run of
  backslashes), proved: `search` asks `has_wildcard`, the highlight's pieces use `wildcards`. The
  crate computes no `base64offset` encoding and no `cidr` expansion: both modifiers are only
  validated (`search::combinations`, `is_network`).
- A double-quoted scalar's escapes are PyYAML's, all of them (`lexer::escape_at`, #4354). A
  surrogate (`\uD800`) is refused, as libyaml refuses it (`SigmaRule.from_yaml`'s loader); PyYAML's
  Python scanner (`SigmaCollection.from_yaml`'s) makes a string no UTF-8 can hold of it. An escape
  YAML refuses is one syntax error at the escape (`parser::P::bad_escape`,
  `errors::describe`), and its scalar is never cut. An escaped line break stands for no character:
  the piece before it covers it, so the pieces still tile.
- A null condition (`~`, `null`, `Null`, `NULL`, untagged or after `!`, and any scalar after
  `!!null`) is a null `SCALAR`, not a `CONDITION`, and one `sigma_attribute_type`, as a `condition:`
  with no value is: pySigma refuses it.
- Typing follows PyYAML (YAML 1.1: `yes`, `on`, `0o17` is a string, `1e5` is a string, `1_000` is
  an int), not YAML 1.2: rules are loaded by pySigma with PyYAML.
- A tag types its scalar, quoted or not (`model::typed`). What stops PyYAML's load is one
  `sigma_attribute_type` at the date, the number or the tag, wherever it is in the document
  (`model::load_fault`, asked by the walk for each such token); the other checks read that value
  as they do an alias (`Shape::Alias`; a condition's names are not checked), so nothing is reported
  twice. Every check reads the text YAML loads (`model::loaded`), never a token's: a block scalar
  without its indentation, folded and with the last line breaks its header keeps, a quoted or a
  plain scalar with its lines folded. A message quotes it with `Scalar::shown`. The tags
  of a document with a `%TAG` directive are not judged. pySigma also refuses, and the engine does
  not report: the base64 of a `!!binary` outside a search, a plain key PyYAML cannot load or a field
  key that is no string (`2024-01-31:`), a plain `=` or `<<` as a value, a decimal of over 4,300
  digits or a base 60 float of over 170 groups outside a search, and `!!set` where Sigma has a
  mapping. Two forms of text are read otherwise than PyYAML reads them: a block scalar whose first
  line of text a blank line before it is wider than, and YAML 1.1's other line breaks (U+0085,
  U+2028, U+2029), which the lexer takes for characters.
- Properties at the start of a key's line are the key's, not those of the mapping it starts
  (`parser::P::properties`): in `s: &a` and then `!!str b: c`, the anchor is the mapping's.
- Errors are recorded once per piece of broken input, and recovery never nests: a line the
  grammar cannot place is an `ERROR` node holding the rest of the line, never a deeper level (a
  `a: b: c: …` line is one error). The file's diagnostic is the first error only.
- Depth: `MAX_DEPTH` (1,010: the 1,000 levels the floor asks for in a rule's value, and the few the rule's own structure takes) nodes of nesting, past it exactly one `TooDeep` error; a long run
  (a million dashes, a million `not`s) is flat or iterative, never recursive. Worst case four
  nodes a level (a parenthesis in `or` in `and` in `not`).
- An undefined alias (no anchor before it in its document) is a syntax error; an explicit key
  (`? `) and a block collection on its parent key's line are errors; a tab in indentation is an
  error token (YAML forbids it).

## Test

```bash
cargo nextest run --profile fast -p opentide-sigma
cargo test -p opentide-sigma --test parser_depth --test long_runs
SIGMA_SWEEP_DIR=/path/to/sigma cargo test -p opentide-sigma --test sweep -- --ignored --nocapture
```

`src/tests.rs` (the API, the checks' edge cases and ADR 0014's work counts: the element visits equal the tree's, a prefix pattern scans nothing, a repeated pattern is scanned once, the budget bounds a hostile condition, the candidates are prepared once), `tests/assist.rs` (hover and completion under both dialects), `tests/keywords.rs` (the highlight against `KEYWORDS`), `tests/lexer_corpus.rs` and `tests/parser_corpus.rs` (every fixture of
`crates/testdata/corpus/sigma/`: the lexemes tile it, the tree holds every byte, a valid fixture
parses clean and has its production, an invalid one is rejected where it says),
`tests/conformance.rs` (every fixture of `crates/testdata/conformance/sigma/`, copied from the
specification: a valid one reports no error, an invalid one exactly its code at the severity the
specification's table gives under the dialect), `tests/ast_conformance.rs` (the trees against the `.ungram`, every accessor), `tests/trees.rs`
(snapshots of a rule, a correlation, a filter, block scalars, flow collections, multi-document
files and broken inputs), `tests/parser_depth.rs` (a million characters of every token class on a
1 MB stack, nesting past the limit) and `tests/long_runs.rs` (growth n against 4n, never absolute
time). `tests/sweep.rs` is ignored: it reads the rules under `$SIGMA_SWEEP_DIR` (SigmaHQ's
repository, which this one does not carry): `every_rule_parses` asserts that each file parses
without an error, `every_rule_checks` runs the checks (standard dialect) over the `rules*` folders
and prints the files with an error or a warning and each code with its count and first file; it
fails on any error, since pySigma loads every one of those rules. A subset of those rules, with
fault twins, is held by `opentide-analysis`'s `tests/external_sigma.rs`.

## The checks

- One walk (`check::walk`): it keeps the nodes of each document that the checks read (top-level
  entries, field entries, conditions, references, aggregations), hands every token to the
  highlight, and runs the checks per document when the walk ends. A document with a syntax
  error is skipped by the checks; its siblings are still checked.
- A code's severity depends on the dialect where the specification says so (`unknown_logsource`,
  `unknown_field`, `aggregation`); `Finding` carries it.
- `re` values are read by `re2.rs` first (RE2's syntax: a brace that is no repetition is a literal,
  `\Q…\E`, octal, `\C`; a stacked repetition, one over 1,000 or a nest of them past it, a
  back-reference, a look-around, a flag outside `imsU` are errors) and the normalised pattern is
  compiled with the `regex` crate under a size limit (1 MiB of compiled program, nesting 128: a
  pattern too big or too nested for it is not judged). A value over 64 KiB is not read. RE2's own
  program-size refusal (`\pL{1000}`) is not reproduced. Differential testing against
  `google-re2` (the `re2` module of pySigma's venv) is how the reader was held: 0 differences over
  450,000 random patterns; `cidr` values are read with `std::net`.
- Under `HarfangLab`, a `re` value is parsed by `regex-syntax` with its defaults (what
  `regex::Regex::new` parses with: nesting 250, octal off), never by `re2.rs` (#4202: the tenant
  is Rust's `regex`; a test counts the reads at `re2::translate`, the reader's one entry). An inline flag group draws no advice there: the tenant
  takes `(?i)` and refuses `re|i` (#4203).
- Pattern selectors (`1 of a*`) over the sorted identifier names are a range, not a scan; a
  pattern with a wildcard inside spends a budget (`MATCH_BUDGET`) and, past it, gives up without a
  report, so a hostile condition cannot make the check quadratic.
- Suggestions come from the catalogue's prepared `Candidates` (built once per catalogue), never
  rebuilt per call.

## Do not

- Hand-edit `src/generated/ast.rs`: regenerate it.
- Give `yml` or `yaml` to `LanguageId::from_extension`: only `.sigma` is Sigma's. A rule in a
  `.yml` file is Sigma where a platform or a setting says so, never by its extension.
- Make the lexer or the parser read the `Dialect`: a dialect picks catalogues, not syntax.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
