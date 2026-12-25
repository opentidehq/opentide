# opentide-sigma — agent guide

The Sigma engine (`sigma`): it reads a detection rule, a correlation rule or a filter the way Sigma
tools read it, and checks it against
[sigma-1.0](https://github.com/opentidehq/specifications/blob/main/specs/languages/sigma-1.0.md).
What it checks, for users: [`docs/engine/SIGMA.md`](../../docs/engine/SIGMA.md).

**Two references decide a behaviour.** Under `Standard`, pySigma, which loads YAML with PyYAML and
compiles `re` with google-re2. Under `HarfangLab`, the vendor's tenant, which uses Rust's `regex`.

## Place

foundation, tier 2: depends on opentide-core, opentide-parse, opentide-highlight and
opentide-dataset. Used by opentide-analysis.

## Map

| Path | What |
|------|------|
| `src/lexer.rs`, `parser.rs`, `sigma.ungram`, `syntax.rs` | YAML's tokens, the grammar, the tree's shape and its kinds |
| `src/expression.rs`, `grammar.rs` | The condition's grammar, and the specification it is proved equal to |
| `src/generated/ast.rs` | The typed AST: `cargo xtask codegen` writes it, never a hand |
| `src/model.rs`, `resolve.rs` | A value's type and text, as PyYAML reads them |
| `src/check.rs` | The one walk of the tree; it feeds the checks and the highlight |
| `src/attributes.rs`, `logsource.rs`, `search.rs`, `condition.rs` | The checks: a document's keys, its log source, its search identifiers, its condition |
| `src/re2.rs`, `wildcard.rs` | Reading an `re` pattern as RE2 does; the one reading of `*` and `?` |
| `src/rule.rs` | A file's meaning alone, for `opentide-lower`: rules, correlations and filters with typed values; an entry that a check refuses keeps the reason |
| `src/highlight.rs`, `assist.rs` | Colours; hover and completion |
| `src/catalog.rs`, `catalog_model.rs`, `build.rs` | The catalogues: each dialect's log sources and fields |
| `src/errors.rs`, `lib.rs` | The syntax error as a diagnostic; the API, no logic |

The files follow [ADR 0017](../../docs/internal/adr/0017-language-crate-layout.md)'s layout, which
`cargo xtask check-languages` checks.

## Rules

**Lexer and parser**

- No `std::fs` in `src/`. The tree is lossless: its text is the source, whatever the input.
- The lexer lexes YAML only. The parser decides from the key path that a scalar is a field key or a
  condition. It then cuts those scalars (`lexer::splice`) and parses a second time.
- **Neither reads the `Dialect`**: a dialect picks catalogues and checks, not syntax. Upper-case `AND`
  and `OR` between two operands parse as keywords in both; the standard dialect's check refuses them.
- Each lexeme starts where the last ended, on a character boundary. `lexer::input` turns a lexing that
  does not into one error token, and a test fails.
- Quoted scalars are scanned by `opentide_parse::quote_end`. Add no scan of the lexer's own.
- An error is recorded once for each piece of broken input, and recovery never nests. A file reports
  its first error only. A document with a syntax error is not checked; its siblings are.
- Nesting past `MAX_DEPTH` is exactly one `TooDeep` error. A long run (a million dashes or `not`s) is
  a loop, never recursion.

**Reading values**

- Types follow PyYAML's YAML 1.1, not 1.2: `yes` is a boolean, `1e5` and `0o17` are strings, `1_000`
  is an integer. A key is never typed. A tag types its scalar, quoted or not.
- Every check reads the text YAML loads (`model::loaded`), never a token's. A message quotes it with
  `Scalar::shown`.
- What stops PyYAML's load is one `sigma_attribute_type` at the value (`model::load_fault`). The other
  checks then treat that value as an alias, so nothing is reported twice.
- `wildcard.rs` is the one reading of a value's wildcards, for the search and the highlight. It is
  proved.

**Checks**

- One walk (`check::walk`) keeps the nodes the checks need. No check walks the tree again.
- A code's severity depends on the dialect where the specification says so (`Finding` carries it).
- Under `Standard`, an `re` value goes through `re2.rs`, then `regex` under a size limit: a pattern too
  big for it is not judged. Under `HarfangLab` it goes to `regex-syntax` with its defaults and never to
  `re2.rs`; a test counts the reads.
- Work on a hostile rule is bounded: a pattern selector is a range over the sorted names, and a
  wildcard inside one spends `MATCH_BUDGET`, then gives up without a report.
- Suggestions come from the catalogue's prepared `Candidates`, never rebuilt for a call.

**Files**

- `LanguageId::from_extension` never takes `yml` or `yaml`: only `.sigma` is Sigma's. A YAML file is
  Sigma where a platform or a setting says so.

## Known differences from pySigma

pySigma refuses these, and the engine does not report them. Do not take one for a new bug:

- outside a search: a `!!binary` whose base64 is wrong, a decimal of over 4,300 digits, a base 60
  float of over 170 groups;
- a plain key PyYAML cannot load, or a field key that is no string (`2024-01-31:`);
- a plain `=` or `<<` as a value; `!!set` where Sigma has a mapping;
- any tag of a document with a `%TAG` directive;
- an RE2 program that is too large (`\pL{1000}`).

The engine reads two texts otherwise than PyYAML: a block scalar after a blank line wider than its
first line of text, and YAML 1.1's other line breaks (U+0085, U+2028, U+2029).

## Test

```bash
cargo nextest run --profile fast -p opentide-sigma
cargo test -p opentide-sigma --test parser_depth --test long_runs
SIGMA_SWEEP_DIR=/path/to/sigma cargo test -p opentide-sigma --test sweep -- --ignored --nocapture
```

- `tests/conformance.rs` runs the specification's fixtures (`crates/testdata/conformance/sigma/`): each
  invalid one gives exactly its code, at the severity the specification says.
- `tests/lexer_corpus.rs` and `parser_corpus.rs` run `crates/testdata/corpus/sigma/`.
- `tests/sweep.rs` is ignored by default: it runs every rule of a SigmaHQ checkout and fails on any
  error, since pySigma loads them all. A subset runs in `opentide-analysis`'s
  `tests/external_sigma.rs`.
- `tests/long_runs.rs` compares the work at n and 4n, never an absolute time.

## Every engine crate

Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md). Rust conventions: the
[rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
