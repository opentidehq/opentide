---
title: "0017: One file layout for every query-language crate"
description: "Every opentide-<id> crate puts each part of the shared architecture in the same place: syntax.rs, lexer.rs, parser.rs, the .ungram and its generated AST, check.rs for the one walk, highlight.rs for the captures, assist.rs for hover, completion and signature help, catalog.rs and catalog_model.rs, and seven named tests. A file may become a directory; domain modules sit beside them, listed in the crate's AGENTS.md. YARA keeps the subset ADR 0012 gives it. cargo xtask check-languages reads the layout from one table and holds every LanguageId to it, with every current deviation in its shrinking exceptions table."
---

# 0017: One file layout for every query-language crate

| | |
|---|---|
| Status | Accepted (maintainer, 2026-11-30) |
| Date | 2026-11-30 |
| Decision | [#2239](https://github.com/opentidehq/opentide/issues/2239), with the refinements of §3 |
| Issues | [#2239](https://github.com/opentidehq/opentide/issues/2239); the check is `cargo xtask check-languages` ([#2237](https://github.com/opentidehq/opentide/issues/2237)); every crate is on the layout ([#2404](https://github.com/opentidehq/opentide/pull/2404)); the one piece of work left is Exabeam's checker on the rowan tree and its `.ungram` ([#1612](https://github.com/opentidehq/opentide/issues/1612); its Falco half is done, #2250 to #2252, and Datadog, CQL and SPL's was [#2236](https://github.com/opentidehq/opentide/issues/2236)) |

## Context

The twelve query-language crates implement one architecture: a lexer, a hand-written grammar on
`opentide-parse` into a lossless rowan tree, a `.ungram` and its typed AST
([ADR 0012](./0012-pure-rust-parsing.md)), a catalog ([ADR 0013](./0013-language-catalogs.md)),
and an analysis that walks the tree once for the checks and the highlight
([ADR 0014](./0014-analysis-performance.md) §5a). They put its parts in at least five layouts.
Surveyed on `development` at `6ab7cb85`:

| Role | Spellings today |
|---|---|
| Syntax kinds | `src/syntax.rs` (most); `src/syntax/kind.rs` (SPL) |
| Lexer | `src/lexer.rs` (KQL, ES\|QL, EQL, CQL, YARA-L, Datadog); `src/syntax/lexer.rs` (SPL); inside `src/syntax.rs` (kuery, Lucene, Falco, Exabeam) |
| Grammar | `src/parser.rs`, `src/parser/`; `src/syntax/parser.rs` (SPL); `src/cst.rs` (Exabeam, and Falco, whose `parser.rs` was the public port of libsinsp's parser, not the grammar, until #1612 deleted it) |
| Checks | `check.rs` (CQL, Datadog, Exabeam, YARA), `diagnose.rs` (KQL), `semantics.rs` (EQL), `gates.rs` and `lib.rs` (ES\|QL), `analysis/checker.rs` (YARA-L), `syntax/analyze.rs` and `scan.rs` (SPL), inside `lib.rs` (kuery, Lucene, Falco) |
| Highlight | `highlight.rs` (KQL, EQL, CQL), `analysis/highlight.rs` (YARA-L), inside `check.rs` (Datadog), `cst.rs` (Exabeam, YARA), `syntax/analyze.rs` (SPL), `lib.rs` (ES\|QL, kuery, Lucene, Falco) |
| Hover, completion, signature help | `assist.rs` (CQL, Datadog, Exabeam), `editor.rs` (YARA, YARA-L), `lib.rs` (KQL, SPL, ES\|QL, EQL, kuery, Lucene, Falco) |
| Catalog | `catalog.rs` and `catalog_model.rs` (ES\|QL, Falco, CQL, YARA, Exabeam, YARA-L, Datadog); `tables.rs` and `tables_model.rs` (KQL); `catalog_model.rs` with the index in `index.rs` (SPL); inside `lib.rs` (EQL) |
| Tree helpers | `ast_ext.rs`, `nav.rs`, `parsed.rs`, `builder.rs` (EQL), `tree.rs` (ES\|QL, Lucene), `syntax_util.rs` (KQL), `analysis/nav.rs` and `nodes.rs` (YARA-L) |
| Depth test | `tests/parser_depth.rs` (ES\|QL, EQL, CQL, Datadog), `tests/depth.rs` and `subsearch_depth.rs` (SPL), none in the crate (KQL, kuery, Lucene, Falco, YARA, Exabeam, YARA-L) |
| `.ungram` conformance | `tests/ast_conformance.rs` (ES\|QL, EQL, CQL, Datadog), `tests/conformance.rs` (SPL), `tests/ast_accessors.rs` (KQL, YARA-L) |
| Tree snapshots | `tests/trees.rs` (kuery, Lucene, Falco, Exabeam, YARA-L, Datadog), `tests/parser_trees.rs` (EQL, CQL), `tests/parser_snapshots.rs` (ES\|QL), five `*_parse.rs` (SPL) |

Three costs follow.

- **A reader cannot tell from the tree which file holds what.** The add-language skill has to name
  per-crate exceptions, and every reviewer relearns each crate.
- **A missing part hides behind a different name.** Seven crates have no depth test of their own
  (the floors in `crates/opentide-analysis/tests/deep_queries.rs` are the only one). Three
  (KQL, SPL, ES|QL) have no `tests/long_runs.rs`. Nothing shows this, because nothing says where
  such a test would be.
- **`conformance.rs` names three different tests**: the `.ungram` check (SPL), the reference
  checker's recorded verdicts (Exabeam, which also has `reference.rs`), and the public rules
  against YARA-X (YARA).

`cargo xtask check-languages` (#2237) already holds every `LanguageId` to the artefacts the
add-language checklist names: its crate, its wiring, a `.ungram` and a use of the generated AST.
It does not say where inside the crate each part lives.

## Decision

### 1. The layout

Each file has one role. A canonical file may become a directory when it grows: `parser.rs`
becomes `parser/mod.rs` with submodules, and `check.rs` becomes `check/`.

```
crates/opentide-<id>/
  AGENTS.md            the crate's guide; lists its domain modules
  src/
    lib.rs             the public API: Engine, analyze*, parses, the debug_* hooks; dispatch, no logic
    syntax.rs          SyntaxKind, Lang, SyntaxNode, SyntaxToken
    lexer.rs           the lexer (logos, or by hand where the language lexes by context)
    parser.rs          the grammar on opentide-parse (or parser/)
    <id>.ungram        the tree's shape
    generated/ast.rs   the typed AST, written by cargo xtask codegen
    ast_ext.rs         hand-written helpers on the typed AST (optional)
    check.rs           the one walk: the diagnostics, and each token's capture handed to the highlight
    highlight.rs       the capture of a token, from its kind and the node it stands in
    assist.rs          hover, completion and signature help
    catalog.rs         Catalog::cached() (when data/catalogs/<id>/ exists)
    catalog_model.rs   the catalog files' serde model (likewise)
    tests.rs           the crate's unit tests, #[cfg(test)] mod tests; (optional)
  tests/
    lexer_corpus.rs    the lexer over the corpus: lossless, no panic
    parser_corpus.rs   the parser over the corpus: lossless, verdicts
    ast_conformance.rs every error-free corpus tree conforms to the .ungram
    parser_depth.rs    max_depth and TooDeep at the nesting floor
    long_runs.rs       n against 4n growth on long and broken input
    keywords.rs        the KEYWORDS table held to the tokens the lexer cuts
    trees.rs           tree snapshots (tests/snapshots/)
```

The required part is the table of roles below; `cargo xtask check-languages` reads the same
table (`LAYOUT` in `xtask/src/languages.rs`). "File or directory" accepts `<name>.rs` or
`<name>/mod.rs`.

| Role | Path | Shape | Required |
|---|---|---|---|
| guide | `AGENTS.md` | file | always |
| lib | `src/lib.rs` | file | always |
| syntax | `src/syntax.rs` | file or directory | always |
| lexer | `src/lexer.rs` | file or directory | always |
| parser | `src/parser.rs` | file or directory | always |
| ungram | `src/<id>.ungram` | file | always |
| ast | `src/generated/ast.rs` | file | with a `.ungram` |
| check | `src/check.rs` | file or directory | always |
| highlight | `src/highlight.rs` | file or directory | always |
| assist | `src/assist.rs` | file or directory | always |
| catalog | `src/catalog.rs` | file or directory | when `data/catalogs/<id>/` exists |
| catalog model | `src/catalog_model.rs` | file | when `data/catalogs/<id>/` exists |
| lexer corpus | `tests/lexer_corpus.rs` | file | always |
| parser corpus | `tests/parser_corpus.rs` | file | always |
| ast conformance | `tests/ast_conformance.rs` | file | with a `.ungram` |
| parser depth | `tests/parser_depth.rs` | file | always |
| long runs | `tests/long_runs.rs` | file | always |
| keywords | `tests/keywords.rs` | file | always |
| trees | `tests/trees.rs` | file | always |

### 2. What else a crate may hold

- **Domain modules** sit beside the canonical files, each named for its domain, and the crate's
  `AGENTS.md` lists them: KQL's `tables.rs`, `schema.rs` and `shape.rs`, SPL's `cim.rs` and
  `declared.rs`, the ECS readers (`ecs.rs`), Lucene's `graylog.rs` and `carbon_black.rs` (its
  dialects, [ADR 0015](./0015-languages-and-dialects.md)), Falco's `compile.rs` (libsinsp's
  compiler rules), YARA's `atoms.rs`, the `perf.rs` warnings of KQL and SPL. A domain module holds
  what one domain knows. The canonical roles call it: the walk that runs its checks is
  `check.rs`'s, and no domain module walks the tree a second time (ADR 0014 §5a).
- **More tests** sit beside the canonical ones under their own names: KQL's `lexer_stack.rs`,
  the `regexp_stack.rs` of ES|QL, EQL and Lucene, Exabeam's `reference.rs`, Falco's
  `libsinsp_parser.rs`. The 1 MB-stack, million-character tests may live in `lexer_corpus.rs` or
  in a `*_stack.rs` of their own; `check-languages` holds their content (a test on a 1 MB stack),
  not their file.
- **Unit tests** are `src/tests.rs` (`#[cfg(test)] mod tests;`) or `src/<module>/tests.rs`.

### 3. Refinements to the proposal of #2239

The issue's layout stands, with five changes the code argued for.

1. **No canonical `external_<id>.rs` or `conformance.rs` in the crate.** The public rules'
   test is `crates/opentide-analysis/tests/external_<id>.rs` (the add-language checklist, step 6),
   and `check-languages` already requires it or a row of `scripts/engine/oracles/README.md`. In
   the crate, `conformance.rs` meant three things (Context). The `.ungram` test is
   `ast_conformance.rs`, and a test of a reference's recorded verdicts takes the reference's name
   (`reference.rs`, `libsinsp_parser.rs`), as a domain test.
2. **The catalog is required by its data, not "when the language has one".** `data/catalogs/<id>/`
   decides it, so the rule can be checked: KQL (`tables.rs`), SPL (`index.rs`) and EQL (inside
   `lib.rs`) have catalogs under other names. kuery and Lucene read the shared ECS catalog through
   `ecs.rs` and have none of their own.
3. **`highlight.rs` holds the capture rule, not a walk.** The one walk is `check.rs`'s, and it
   hands each token to `highlight::capture` (Datadog's `check.rs` holds both today; KQL's, EQL's
   and CQL's `highlight.rs` hold the rule as a function of the token and its parent). The file
   is then the one place the HighlightSpec contract and the `KEYWORDS` table meet.
4. **`src/tests.rs` is named** (optional): CQL, Datadog and Exabeam keep their unit tests there
   already, and a rename PR should not invent a second spelling.
5. **`lib.rs` holds no logic, and moving logic out of it is a move, not a rename.** KQL's
   `lib.rs` is 4,298 lines, and ES|QL's, Falco's, Lucene's, EQL's and kuery's hold checks,
   highlight or assists. Their migration moves those functions into `check.rs`, `highlight.rs` and
   `assist.rs` verbatim, reviewed with `--color-moved`. That is still no logic change, but it is not
   only `git mv`.

### 4. YARA's subset

YARA reads `yara-x-parser`'s CST and AST: YARA-X is the language
([ADR 0012](./0012-pure-rust-parsing.md) §7.3, [#1225](https://github.com/opentidehq/opentide/issues/1225)).
Its lexer, grammar, syntax kinds and depth are YARA-X's, and it has no `.ungram`. So `syntax`,
`lexer`, `parser`, `ungram`, `lexer corpus`, `parser corpus` and `parser depth` do not apply.
`src/cst.rs`, the adapter over YARA-X's tree, is its domain module. Every other role applies,
and these are exceptions in the table until YARA is moved: `highlight` (inside `cst.rs`), `assist`
(`editor.rs`), `long runs` (`cst_long_runs.rs`), `keywords` and `trees`. The subset is the
exceptions owned by ADR 0012, and it is the only part of the table that stays.

### 4a. Falco's grammar is `cst.rs`

After [#1612](https://github.com/opentidehq/opentide/issues/1612) (#2250 to #2252) Falco has one
tree: the grammar on opentide-parse is `src/cst.rs`, read through `falco.ungram`'s typed AST. Its
`src/parser.rs` was a different thing: the public, step-for-step port of libsinsp's filter parser
(then `opentide_falco::parser::{parse, Expr, Span}`; the module no longer exists), which the
analysis ran only where the tree could not stand for it. #1612 then made the tree give libsinsp's
verdict, message and cursor and deleted the port; its AST is `opentide_falco::expr::{Expr, Span}`
(`src/expr.rs`, a domain module). The survey above, written before #1612
landed, took `parser.rs` for the grammar. Renaming a public module to make the layout literal is a decision of
its own, so the `parser` role stays Falco's `cst.rs` and the port was a domain module. The check
reads this from `RELOCATED` in `xtask/src/languages.rs` (`("falco", "parser", "src/cst.rs")`):
the role is held at that path only, so the port at the canonical path cannot stand for it. This
is not an `EXCEPTIONS` entry: nothing is missing, and the table only shrinks.

### 5. Enforcement

`cargo xtask check-languages` reads the layout from one table, role to path with its shape and
condition, and checks it for every `LanguageId::QUERY_LANGUAGES` entry. Every current deviation is
an entry of its `EXCEPTIONS` table. The entry is owned by #2239 and says where the role is today
(`src/diagnose.rs`), or that the part is missing. YARA's subset entries are owned by ADR 0012. As
for the other artefacts, an entry that no longer waives anything fails, so the table only shrinks.
The `.ungram` gap of Exabeam stays #1612's (Falco's closed with `falco.ungram`, §4a), and those of
kuery and Lucene stay ADR 0012's. The check lands in its own pull request after this ADR.

### 6. Migration

1. This ADR, and the layout in the `add-language` and `parser` skills.
2. The layout in `check-languages`, every deviation in `EXCEPTIONS`.
3. One pull request per crate, each removing its entries: `git mv` and module paths, and the
   verbatim moves of §3.5. No logic change, `--color-moved` review, and zero snapshot change. A
   test that is missing, not misnamed, is written in a pull request of its own: a new test is
   not a rename. A crate with work in flight moved after that work merged: Falco after #1612's Falco half
   (#2250 to #2252), and Datadog, CQL and SPL after #2236. CQL (one deviation, `trees`) and Datadog
   were closest to the layout; SPL, whose `syntax/` holds the whole front end, was furthest. Done:
   #2236 merged, and every crate is on the layout (#2404, #2239), Exabeam's included, so
   `EXCEPTIONS` holds only the `.ungram` gaps and YARA's subset. Exabeam's checker still parses
   the text a second time (#1612's other half, open): that is the work left, and it is no move.

## Consequences

- An agent adding a language copies one layout. The add-language and parser skills show its
  table, and `check-languages` fails a new crate that strays, with no exception to add.
- A missing test shows up as a missing file, in CI, and not only in a review.
- The rename pull requests touch every crate. `git log --follow` and `git blame -C` keep each
  file's history across a `git mv`, and a pure rename merges cleanly over most in-flight branches.
  The ordering of §6 kept the three in-flight refactors out of conflict.
- `lib.rs` loses its size. KQL's dispatch and API stay there, and its checks move to `check.rs`.
- The exceptions table grows by about eighty entries now, and empties to YARA's subset as the
  crates move.

## Counter-arguments

- **"File names are cosmetic."** They would be, if every part were present. The survey found
  depth and growth tests missing in seven and three crates, and conformance tests under two other
  names. A name that is checked makes absence visible. Nothing else does.
- **"Churn for no behaviour change."** The renames are reviewed as renames (`--color-moved`, zero
  snapshot diff), one crate at a time, and none is urgent. The alternative is to keep explaining
  five layouts in the skills, which the add-language skill was already doing badly.
- **"A large language needs more files than this."** It gets them: a canonical file may become a
  directory, and domain modules sit beside it. The layout fixes where a role lives, not how many
  files it takes.
- **"YARA proves one layout does not fit."** YARA's tree is YARA-X's by decision (ADR 0012). Its
  subset is written down once, here and in the exceptions table, instead of in every reader's head.

## Inventory

The roles each crate lacks at `6ab7cb85`, with where the role is today. These are the entries the
layout check starts with. "—" means the role is present at its canonical path. "n/a" means the
role does not apply: generated AST and conformance without a `.ungram`, and a catalog without
`data/catalogs/<id>/`.

| Crate | Lacks (where it is today) |
|---|---|
| KQL | check (`diagnose.rs`), assist (`lib.rs`), catalog and catalog model (`tables.rs`, `tables_model.rs`), ast conformance (`ast_accessors.rs`), parser depth (none), long runs (none), trees (none) |
| SPL | lexer (`syntax/lexer.rs`), parser (`syntax/parser.rs`), check (`syntax/analyze.rs`, `scan.rs`), highlight (`syntax/analyze.rs`), assist (`lib.rs`), catalog (`index.rs`), parser corpus (`*_parse.rs`), ast conformance (`conformance.rs`), parser depth (`depth.rs`), long runs (none), trees (`*_parse.rs`) |
| ES\|QL | check (`gates.rs`, `lib.rs`), highlight (`lib.rs`), assist (`lib.rs`), long runs (none), keywords (none), trees (`parser_snapshots.rs`) |
| EQL | check (`semantics.rs`), assist (`lib.rs`), catalog and catalog model (`lib.rs`), trees (`parser_trees.rs`) |
| kuery | lexer (`syntax.rs`), ungram (ADR 0012), check, highlight and assist (`lib.rs`), lexer corpus (none), parser corpus (`trees.rs`), parser depth (none) |
| Lucene | lexer (`syntax.rs`), ungram (ADR 0012), check (`lib.rs`, `tree.rs`), highlight and assist (`lib.rs`), lexer corpus (none), parser corpus (`parses_corpus.rs`), parser depth (none), keywords (none) |
| Falco | lexer (`syntax.rs`), ungram (#1612), check, highlight and assist (`lib.rs`), lexer corpus (none), parser corpus (`trees.rs`), parser depth (none); the parser role is `cst.rs` (§4a) |
| CQL | trees (`parser_trees.rs`) |
| YARA | the ADR 0012 subset (§4); highlight (`cst.rs`), assist (`editor.rs`), long runs (`cst_long_runs.rs`), keywords (none), trees (none) |
| Exabeam | lexer (`syntax.rs`), parser (`cst.rs`), ungram (#1612), highlight (`cst.rs`), lexer corpus (none), parser corpus (`trees.rs`), parser depth (none) |
| YARA-L | check and highlight (`analysis/`), assist (`editor.rs`), ast conformance (`ast_accessors.rs`), parser depth (none), keywords (none) |
| Datadog | highlight (`check.rs`), lexer corpus (none), parser corpus (`trees.rs`) |

## Evidence

- The survey: `find crates/opentide-<id>/src crates/opentide-<id>/tests` for each query
  language, and the definitions of `hover`, `completions`, `signature_help`, the highlight and
  the diagnostics, on `development` at `6ab7cb85`.
- [#2239](https://github.com/opentidehq/opentide/issues/2239), the proposal; [#2237](https://github.com/opentidehq/opentide/issues/2237)
  and [#2248](https://github.com/opentidehq/opentide/pull/2248), `cargo xtask check-languages`.
- [ADR 0012](./0012-pure-rust-parsing.md) §7.1 (the `.ungram`) and §7.3 (YARA-X);
  [ADR 0013](./0013-language-catalogs.md) (catalogs); [ADR 0014](./0014-analysis-performance.md)
  §5a (one walk).
