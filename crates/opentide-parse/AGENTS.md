# opentide-parse — agent guide

The parsing toolkit every pure-Rust query parser builds on (ADR 0012, epic #1219), on the
rust-analyzer pattern. Language-agnostic: kinds are `rowan::SyntaxKind` (`u16`), and a language
names the few the toolkit needs in a `Grammar`. I/O-free, no `unsafe`, no workspace dependency but `opentide-spec` (ghost lemmas, erased from a normal build).

| Module | What |
|--------|------|
| `token_set.rs` | `TokenSet`: a 512-kind bitset (expected sets, recovery sets); a kind past `CAPACITY` panics, never vanishes |
| `kinds.rs` | `kinds!`: a language's `SyntaxKind` enum and the list of its kinds in declaration order; `kind_plumbing!`: `raw`, `from_raw` and `set` on it, and the rowan language (`Lang`) |
| `input.rs` | `Grammar`, `Lexeme`, `lex` (a logos token source that resumes one character after an error), `Input` (trivia kept, skipped for lookahead) |
| `quote.rs` | `QuoteRule`, `ByteSet`, `quote_end`, `Skip`: the quoted-string scanner every lexer shares (#2903, #2910), proved equal to the plain scan `quoted_ref` whatever its memo holds, its end a char boundary, its reads counted in the loop and paid with two bytes per token byte (`Skip::decline` for a string the lexer declines, `Skip::pass` past a token of its own; `quoted_body` alone over a slice for a scan bounded before the text's end) |
| `comment.rs` | `nested_comment_end`, `Closes`: where Elasticsearch's nested block comment ends (EQL, ES\|QL), at any depth, in one pass, proved equal to ANTLR's rule read by all its readings (`opentide_spec::comment_end`) |
| `memo.rs` | `LastParse`: the last parse of a text, which a language keeps in a `thread_local!` of its own so the highlighting, fields and diagnostics of one text share one parse (`parse_memo` in Falco, Exabeam and Kibana KQL); a text past `MEMO_MAX` (64 KiB) is not kept |
| `parser.rs` | `Parser` (`nth`/`at`/`eat`/`expect`/`bump_as`/`err_*`/`enter`/`exit`), `Marker`/`CompletedMarker::precede`, `Event`, `ErrorKind` |
| `tree.rs` | `build`: events to a lossless rowan `GreenNode` and `SyntaxError`s, iteratively, no deeper than `MAX_TREE_DEPTH` (one more for the error node of a repair) |
| `green.rs` | The green tree builder `build` uses in place of rowan's `GreenNodeBuilder` (#1616): token and node caches hashed with foldhash's per-map seed and capped at 4,096 entries each (a full one is no longer consulted), so names crafted to collide under rowan's Fx hash cannot make a parse quadratic. Trees are built through `build`; rowan's builder appears only in tests |
| `ast.rs` | `AstNode` and `support`: the runtime of the typed AST `cargo xtask codegen` generates from a language's `.ungram` (below) |
| `conformance.rs` | `check`/`assert_conforms`: every node's children against its `.ungram` rule (`NodeRule`s, data the generated `RULES` holds), every mismatch reported with its range; `Probe`/`Visits`/`assert_accessors`: what the generated `exercise` uses to check every accessor against the grammar and the tree |
| `debug.rs` | `debug_tree`/`debug_errors` for insta snapshots, `describe_expected` for messages |

## Place

foundation, tier 1 (`xtask/layers.toml`), where `opentide-syntax` (tree-sitter, deleted in #1231)
stood: it depends on no workspace crate but `opentide-spec`, and the query engines (tier 2 and up) build on it. Published with them.

## Invariants

- **Lossless.** Every byte of the source is in exactly one token of the tree: a language's logos
  token type never `skip`s (whitespace and comments are trivia kinds), and `build` puts whatever
  the grammar left unconsumed into an error node at the end of the root.
- **Finite on every input.** Four guards, each one diagnostic (`ErrorKind`) and never a panic in
  a release build:
  - nesting past `Grammar::max_depth` (`Parser::enter` returns `false`; the caller returns
    without `exit`) wraps the rest of the input in one error node: `TooDeep`;
  - a tree deeper than `MAX_TREE_DEPTH` (4 096) nodes, which a `precede` loop reaches without
    calling `enter` (a left-associative `a + b + c …`), is flattened by `build`: the nodes past
    the limit are not opened and their tokens go to the node at the limit: `TreeTooDeep`;
  - a grammar loop that looks ahead without consuming runs out of fuel (2²⁴ lookups between two
    consumed tokens): `Stalled`, and debug builds panic in `Parser::finish`;
  - events that are not one balanced root are repaired in place (`repairs()` counts them): a stray
    close is dropped, and one error node at most opens around the tree, one node past the limit.
- **No recursion in the toolkit.** `build`, `debug_tree` and the guards are iterative. A
  language keeps its own recursion bounded with `enter`, and keeps chains flat (`a or b or c` is
  one n-ary node): rowan drops a green tree recursively, a few stack frames per level, and
  `MAX_TREE_DEPTH` keeps under half of what a 1 MB debug-build stack holds.
- **Markers.** A `Marker` is completed or abandoned; dropping one otherwise panics in debug
  builds (a grammar bug). Abandoning a marker `precede` opened lets go of the node it was to
  wrap, which can be preceded again; preceding a node twice panics in debug builds.
- **Lexemes tile the source**: in order, contiguous, from 0 to the source's length, on char
  boundaries. `Input::new` checks it in debug builds only: a hand-driven lexer (modes) that
  breaks it loses bytes in a release build, so its tests must run its corpus in debug.
- **Spans** are rowan's `TextRange`/`TextSize` (bytes). UTF-16 is converted only at the LSP edge,
  by `opentide-core`.

## A language on the toolkit

- One `SyntaxKind` enum: token kinds first (below `TokenSet::CAPACITY`, 512), then node kinds.
  `kinds!` declares it with the list of its kinds, and `kind_plumbing!` ties it to rowan
  (`crates/opentide-eql/src/syntax.rs`; a crate whose own macro also builds a table from the
  kinds, as ES|QL's keywords, uses `kind_plumbing!` alone).
  A `const` set of kinds (`SyntaxKind::set`) with a node kind in it fails to compile, as a
  `const` `TokenSet` built from a kind past the capacity does.
- `max_depth` at or above the language's floor in `crates/opentide-analysis/tests/deep_queries.rs`:
  `NESTING_CEILING`, 1 000 levels, for a new language. Four older languages hold less, each
  for the reason `deep_queries.rs` gives beside its floor: KQL 254 (its parser's `MAX_DEPTH`;
  the tree-sitter engine before it took 35), Falco 18, Exabeam 199, YARA 495 (ADR 0012,
  "Decision", item 4: the depth contract).
- Messages: the language maps `SyntaxError::kind` to its diagnostic codes and renders
  `SyntaxError::expected` with `describe_expected`.

## The typed AST (`.ungram`)

A language that navigates its tree writes `src/<lang>.ungram` (rust-analyzer's grammar DSL: the
readable spec of the tree, beside the vendor grammar) and runs `cargo xtask codegen`, which writes
`src/generated/ast.rs` (`codegen --check` fails when it is stale; `xtask/src/astgen.rs`): a struct
per node, an enum per `A = B | C`, an accessor per child (nodes, `<token>_token`, or the label's
name), and `RULES`. The crate supplies `Lang` (its `rowan::Language`), `SyntaxKind` (a variant per
node, `UPPER_SNAKE` of its name), `SyntaxNode`, `SyntaxToken` and a `T!` macro (`T![where]`,
`T!['(']`) for the grammar's tokens. A corpus test then runs
`assert_conforms(&root, RULES, GRAMMAR)` on every tree it parses. A second one runs the generated
`exercise(&root, GRAMMAR)` (public but hidden, as the module is) on them and
`assert_accessors(&visits, RULES, UNREACHABLE)`: every accessor returns a child of the declared
kind, of its node, in order, the accessors together return every child node, and every node kind
of the grammar is visited, bar the named kinds of `UNREACHABLE` (each with the reason; none today). The generator refuses a node
type twice in one rule outside a repetition unless every occurrence is labeled, required and not
repeated (and, where an enum contains another occurrence's type, each after only occurrences its
type includes: `Index = base:Name idx:Expr` with `Name` in `Expr` is fine, `a:Expr b:Name` is not):
label them or write the accessor by hand. Unlabeled tokens of one kind share one accessor that
returns the first (`R = ('+' Name)*` gives one `plus_token`), and unlabeled repeated nodes of one
type merge into one `AstChildren` (`Call = Name '(' Name*` puts the callee in `names()`): label
what you need apart. A label also overrides the default plural (`day` -> `days`, `box` -> `boxes`
by the common English rules only). A Rust keyword becomes a raw identifier (`r#use`; `self`,
`Self`, `crate` and `super` take a trailing `_`). The toolkit's own test language
(`tests/ast_fixture/`) shows the whole loop.

## Test

```bash
cargo nextest run --profile fast -p opentide-parse
cargo test -p opentide-parse --doc
```
