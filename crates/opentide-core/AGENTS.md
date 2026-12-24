# opentide-core — agent guide

Shared, I/O-free types every engine crate uses: `LanguageId`, positions, ranges and spans
(`ByteSpan`, `Range`, `position_to_offset`, `span_to_range`), `Diagnostic`, `Severity`,
`CompletionItem`, the built-in platforms by name (`platform::PlatformId`), the diagnostic codes (`codes`), the declared datasets of a workspace's
`visibility.toml` (`datasets`), the Elastic duration grammar (`duration`) and Falco's terms for the
Sysdig block's constraints (`falco`: operators, modifiers, priorities, keywords, the name rule,
Python's `strip()`), each the one copy opentide-schema's model and opentide-analysis's `tide` findings share,
the one "did you mean" rule every caller shares (`suggest`:
the same word without case or `-`/`_` wins, otherwise the fewest edits, strsim's OSA distance),
Markdown as plain text (`markdown`, behind the `markdown` feature: pulldown-cmark, with
per-surface options for links and line breaks; SARIF's `help.text`, the language server's
plain-text hovers and the schemas' plain `description` all read Markdown through it, #1957), and
the YAML node tree (`node`: saphyr-parser's events, saphyr's YAML 1.2 core-schema scalars,
every node's position), the one YAML reader of the workspace: `validate`, the models
(`opentide_schema::node` re-exports it) and opentide-analysis read YAML with it (#850), and the small
text helpers (`text`: `hex`, the line-ending reads and writes, `unique`, and `sha256_hex` behind
the `digest` feature).

## Place

foundation, tier 0 (`xtask/layers.toml`): it depends on no workspace crate, and every other
crate depends on it.

## Invariants

- No `std::fs` in `src/` (`scripts/engine/check-io-free.sh`).
- LSP `character` counts UTF-16 code units. Ranges sent to a client go through `span_to_range` / `offset_to_position`; inbound positions through `position_to_offset`, which returns a char boundary. Do not add another converter.
- A diagnostic code is one line of the `codes!` table in `codes` (`NAME = "code" => "One sentence.";`), which writes its constant, its `codes::ALL` entry and its `codes::describe` sentence, at the end of its language's `// --- <language>` section (two changes adding codes for different languages then never conflict, #2028); it also needs a section in `docs/cli/diagnostics.md` (`tests/diagnostics_docs.rs`). Never a second string at the call site.
- `LanguageId` changes `as_str`, `parse` and `Display` together; a new language follows the add-language skill.
- Suggestions go through `suggest` (vocabulary values, configuration choices, CLI commands and
  options, every engine crate's "did you mean"), never a second similarity rule. It uses strsim;
  never port a Python library instead. A check that reports only near misses (whether it reports
  at all, or at which severity, is invariant 3) may keep its own threshold, measured with strsim,
  and picks among the names within it with `suggest::best`.
- `duration` and `falco` are the one copy of the rules the model and the engine judge by
  (opentide-schema's `elastic_rule_shape` and `sysdig_rule_shape`, opentide-analysis's `tide::elastic`,
  `falco` and `sysdig`); never a second table in either crate. Since UC-2.6 ([#821]) the Sysdig
  block's constraints are opentide-schema's alone: opentide-analysis's `tide::sysdig` keeps only
  `sysdig_list_self_reference`, so there is no second constraint engine to hold to the first.
- `ids` is the one UUID rule (#1938): reading (`parse`, `canonical`: as Python's
  `uuid.UUID(text.strip())`), the written forms (`is_hyphenated`, `is_canonical`, `is_v4`, and
  `is_versioned`, any version 1 to 8, for a rule's id: #4225) and finding UUIDs in text
  (`PATTERN`, `finder`). Never another regex, `is_uuid` or hand parse.
- `escape` is the one escape table (#2920): a writer that escapes user text by a table of
  one-character codes after an escape character (`\\`, `\"`, `\n`) uses `escape::write` with its
  language's `Escapes`, and proves the table well formed and its reader in agreement with
  `escape::read` on text with nothing bare (opentide-kql's `literal.rs`). A second hand-written
  loop over the same escapes is a review finding. The proved writers call `String::with_capacity`
  itself: its specification is in `opentide-spec`'s `std_specs` (ADR 0021).

[#821]: https://github.com/opentidehq/opentide/issues/821
- Markdown becomes plain text through `markdown::to_text` only: never a line-by-line or regex
  stripper in another crate (#1957). A surface that needs another style adds an `Options` field.
  `markdown` and its `pulldown-cmark` dependency are behind the opt-in `markdown` feature, which
  only opentide-cli, opentide-schema and opentide-lsp turn on: the query-language engines never
  build `pulldown-cmark` (`cargo tree -p opentide-kql -i pulldown-cmark` prints nothing, as for
  every language crate). A crate that depends on opentide-schema (opentide-analysis,
  the facade's `analysis` and `lsp` features, opentide-wasm) builds it through
  the schemas' annotations, which the language server's catalogs read.
- `text` is the one copy of the small text helpers (#1957): `hex`, `sha256_hex`, the line
  endings, `unique`. Never a second hex encoder, digest, line-ending rule or dedup at a call
  site. `sha256_hex` and its `sha2` dependency are behind the
  opt-in `digest` feature, which only opentide-cli and xtask turn on: the engines, the facade and
  the hosts never build `sha2` (`cargo tree -p opentide-wasm -i sha2` prints nothing).
- A YAML document is one arena per file (ADR 0019): `node::load` writes it, `tree` reads it (`Node<'a>`, a `Copy` handle, and `NodeRef`, an owning one that pins the whole document). Build a tree by hand only with `tree::Builder` (`graft` copies a subtree, aliases shared); a tree is never changed in place. A retained `NodeRef` keeps its document's nodes, text and source alive: keep one only where the node must outlive the call.
- YAML is read with `node` only: never `serde_yaml`, `serde_yml` or a second parser (#850).
  What it reads differently from the retired Python models is `crates/opentide-schema/YAML.md`.
- What a scalar says is read by `node::scalar` only, proved equal to its reference (#4757):
  saphyr-parser says where a scalar is and refuses what is not YAML, and its text is not used.
  To place a value in the file, read it again with the node's marks and `Node::form`.
- Codes, severities, field paths and position rules are invariant 3 of the plan: a change is a recorded decision, not a refactor.

## Test

```bash
cargo nextest run --profile fast -p opentide-core
```

`tests/diagnostics_docs.rs` reads `docs/cli/diagnostics.md` (`OPENTIDE_DIAGNOSTICS_DOCS` names
another copy). CI's Windows job runs this crate's tests too.

## Do not

- Rename or remove a code, or change its severity, to make a test pass.
- Add a dependency on another workspace crate: core is the bottom of the graph.

## Work items that change this crate

- UC-2.2 (#817): validation and the one diagnostic model the CLI and the editor share.
- UC-1.1 (#807) and UC-1.2 (#808): `opentide-schema` builds on these types.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
