# opentide-leql — agent guide

The LEQL engine: Rapid7's Log Entry Query Language, for InsightIDR detection rules, their
exceptions and log searches. The contract is the language specification,
`specs/languages/leql-1.0.md` in opentidehq/specifications. It was written from Rapid7's public
documentation: **no Rapid7 tenant exists, so nothing here has been compared with Rapid7's parser,
and no code or test may call Rapid7.** Say "unverified" rather than state what the platform does.

| File | What |
|------|------|
| `src/lexer.rs` | The logos lexer |
| `src/tiling.rs` | The gate from the lexer's lexemes to the parser's input (verified) |
| `src/parser.rs`, `src/leql.ungram`, `src/generated/ast.rs` | The grammar, the tree's shape and the typed AST (`cargo xtask codegen`) |
| `src/quoted.rs` | Quoted strings, and the exclusion value writer `write_value` (verified) |
| `src/number.rs` | `IP()` blocks, whole numbers and `timeslice` (verified) |
| `src/same.rs` | The token equality deploy uses, `same_query` (verified) |
| `src/closed.rs` | Values against a key's closed list (verified) |
| `src/check.rs` | The diagnostics of the three profiles (`rule`, `search`, `exception`), in one walk |
| `src/catalog.rs`, `src/catalog_model.rs`, `src/sync.rs` | The synced catalogue: load, form, and the generator from Rapid7's schemas |
| `src/highlight.rs`, `src/assist.rs` | Highlight, hover and completion |

## Invariants

- Rapid7's schemas carry no licence: never commit them, nor anything generated from them. The
  tests use made-up keys (`tests/schemas/`).
- The engine makes no network request: the host passes `sync` a fetcher.
- With no catalogue, the checks that need it say they did not run (`leql_catalogue_not_synced`).
- The command line, MCP, the language server and the editors do not read LEQL yet (#5159), so
  `LanguageId::Leql` is in `NOT_QUERY_LANGUAGES` (`xtask/src/languages.rs`). The coverage-guided
  fuzz target comes with that wiring too.

## Place

foundation: depends on opentide-core, -parse, -highlight, -spec.

## Test

```bash
cargo nextest run --profile fast -p opentide-leql
cargo xtask verify -p opentide-leql
```
