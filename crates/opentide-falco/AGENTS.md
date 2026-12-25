# opentide-falco — agent guide

The Falco rule condition engine (Sysdig Secure, `configurations.sysdig`): a grammar that follows
libsinsp's filter parser to its verdict, message and cursor (`cst`), libsinsp's AST read off its tree
(`lower`, `expr`), libsinsp's compile checks (`compile`), Falco's rule-loader
checks (lists, macros, tunings, deprecated fields), output templates, highlighting, hover and
completion. Catalogs: `data/catalogs/falco/` (`scripts/engine/sync_falco_catalog.py`). Design:
`docs/engine/FALCO.md`.

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. `lib.rs` is the API and its dispatch; the
lexer is `lexer.rs`, `check.rs` runs the checks of a condition and of an output template and the
one walk of the tree (each element's capture goes to `highlight.rs`, which holds the capture rule),
and `assist.rs` holds hover and completion. Domain modules beside
them: `loader.rs` (Falco's rule loader: list expansion and where a list or macro may stand),
`event_types.rs` (the event types a syscall rule can narrow to, `LOAD_NO_EVTTYPE`), `compile.rs`
(libsinsp's compiler rules), `exceptions.rs` (rule exceptions), `lower.rs` (the tree to libsinsp's
AST) and `expr.rs` (libsinsp's AST and its string escaping, a public module). The grammar on
opentide-parse is `cst.rs` (ADR 0017 §4a); the port of libsinsp's parser that `parser.rs` held is
gone (#1612). `grammar.rs` is libsinsp's grammar as a specification, read by a proof run alone:
`cst.rs` (its contracts' words in `cst/states.rs`) is proved to refuse exactly what it does (#4821, `docs/internal/proofs.md`), so a change to
the grammar changes both. Beside the canonical tests: `tests/libsinsp_parser.rs`, `tests/libsinsp_compiler.rs`,
`tests/lowering.rs`, `tests/tree_agreement.rs`, `tests/tree_verdicts.rs`, `tests/list_expansion.rs`,
`tests/output_operands.rs`, `tests/captures.rs` and `tests/linear_ranges.rs`.

## Place

foundation, tier 2: depends on opentide-core, -highlight, -parse. Used by opentide-analysis.

## Invariants

- One tree and one walk per analysis (#1612, ADR 0014 §5a): the highlighting and the checks read
  `cst.rs`'s tree, and `check::walk` visits each of its elements once (`walk_once`, held by
  `one_walk_visits_each_element_once`); the checks
  through the typed AST of `src/falco.ungram` (`cargo xtask codegen`), which `lower.rs` turns into
  libsinsp's AST, a tuning's fragment after the tuned rule's condition. Where libsinsp refuses a
  text, the parse records its refusal (`cst::Refusal`): libsinsp's message and cursor, byte for
  byte, which `check.rs` reports (`tests/tree_verdicts.rs`). Every reader of a condition (the
  checks, the event types of a macro, an exception, the loader) goes through `lower::parse`; an
  output's `%` token is read off the tree too (`cst::parse_operand`, `lower::operand`). The port
  of libsinsp's parser that the tree was held to is deleted: `tests/tree_verdicts.rs`,
  `tests/lowering.rs` and `tests/output_operands.rs` keep what the two agreed on, a digest per
  source of texts in `tests/snapshots/`. A digest that moves is a change of behaviour: say why it
  is libsinsp's, and check it against Falco (`scripts/engine/ci-oracle.sh`). Falco expands lists
  as text before it parses; the checks read that expansion off the first tree
  (`loader::expand_in_ast`, held to a parse of the expanded text by `tests/list_expansion.rs`),
  and parse the expanded text only where the expansion does more than put items in a list.
- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- Falco findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`; no error enum of its own.
- The grammar gives libsinsp's `parser.cpp` verdict, message and cursor; libs' own parser and compiler tests (`crates/testdata/conformance/libsinsp/`) all agree.
- What depends on the agent is a warning; what Falco refuses to load is an error.

## Test

```bash
cargo nextest run --profile fast -p opentide-falco
```

`tests/libsinsp_parser.rs`, `tests/libsinsp_compiler.rs` (libs' tests),
`tests/tree_agreement.rs` (inputs libsinsp accepts parse into a tree without an error),
`tests/tree_verdicts.rs` (the tree's refusal is libsinsp's, message and cursor, over 820,000
texts and nesting at libsinsp's depth limit), `tests/list_expansion.rs` (a list expansion read off
the AST is the parse of the expanded text), `tests/output_operands.rs` (an output token's field or
transformer read off the tree is libsinsp's),
`tests/lowering.rs` (the AST read off the tree, recorded), `tests/ast_conformance.rs`
(the trees against `falco.ungram`), `tests/lexer_corpus.rs` and `tests/parser_corpus.rs` (every
`.falco` file of `crates/testdata`: the lexemes tile it, the tree holds every byte, no toolkit
guard fires, a condition no one broke parses clean), `tests/parser_depth.rs` (`cst.rs`'s
`MAX_DEPTH`, 512 levels on a 1 MB stack, then one `TooDeep`; flat 20,000-check chains),
`tests/long_runs.rs` and `tests/trees.rs` (snapshots); the Falco
oracle runs through `scripts/engine/ci-oracle.sh`.

## Do not

- Reshape the grammar's libsinsp bookkeeping (`cst.rs`'s frames, cursor, last token) for style:
  it mirrors `parser.cpp` so that a diff against upstream stays readable.

## Work items that change this crate

- UC-2.5 (#820): query analysis wired through `opentide-workspace`.
- UC-4.2 (#832): the Sysdig connector deploys what this crate checks.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
