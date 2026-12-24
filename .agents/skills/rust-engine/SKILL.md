---
name: rust-engine
description: Change the opentide Rust workspace (edition 2024, rust-version 1.95). Covers I/O-free engine crates, thiserror 2 versus anyhow, serde, toml 1, uuid, regex, OnceLock catalogs, clippy -D warnings, and the Cargo.lock CI builds with --locked. Use when editing crates/, Cargo.toml, Cargo.lock, or any Rust test.
license: EUPL-1.2
metadata:
  author: opentidehq
---

# Rust engine

The workspace is edition **2024**, `rust-version` **1.95** (the floor `yara-x-parser` and `yara-x-fmt` set), toolchain pinned to one exact release with `rustfmt` and `clippy` (`rust-toolchain.toml`, which says how to move it; CI installs the same file's toolchain). CI exports `RUSTFLAGS=-Dwarnings` and runs `cargo clippy --workspace --all-targets -- -D warnings`. A warning is a failed build.

This skill is how engine code is written. How the workspace is built, linted and tested (the pinned toolchain, nextest profiles, insta, the command-line cases, `cargo xtask`, worktrees and target pools) is the `rust` skill (`.agents/skills/rust/SKILL.md`); changing what a command prints or writes is `golden`.

Read `references/crates.md` before adding a dependency or a new crate. Read `references/edition-2024.md` before writing `unsafe`, `extern`, or a function that returns `impl Trait`.

## Layout

| Crate | May call `std::fs` in `src/` | Error type | Role |
| --- | --- | --- | --- |
| `opentide-core` | no | `thiserror` | `LanguageId`, ranges, `codes` |
| `opentide-highlight` | no | `thiserror` | HighlightSpec, semantic tokens |
| `opentide-parse` | no | `SyntaxError` (data, no enum of errors) | the parsing toolkit: logos token source, event parser, lossless rowan trees, the `.ungram` runtime. See `parser` |
| `opentide-kql` | no | `Diagnostic` | KQL catalog, HIR, dialects (`thiserror` is declared and unused) |
| `opentide-spl` | no | `Diagnostic` | SPL catalog |
| `opentide-esql` | no | `Diagnostic` | ES\|QL catalog, stack-version lifecycle |
| `opentide-eql` | no | `Diagnostic` | EQL catalog, sequence and sample checks |
| `opentide-kuery` | no | `Diagnostic` | Kibana KQL checks |
| `opentide-lucene` | no | `Diagnostic` | Lucene `query_string` checks |
| `opentide-falco` | no | `Diagnostic` | Falco conditions: fields per event source, default macros and lists, events (`OnceLock`), output templates |
| `opentide-cql` | no | `Diagnostic` | CrowdStrike Query Language: function signatures, Falcon events, LogScale/Falcon/CPS fields (`OnceLock`), Next-Gen SIEM correlation checks |
| `opentide-exabeam` | no | `Diagnostic` | Exabeam Query Language: the verdict parser (a port of the spec's reference checker), RE2 checks over `regex-syntax`, CIM fields (`OnceLock`) |
| `opentide-yara` | no | `Diagnostic` | YARA signatures (yara-1.0): `yara-x-parser` is the verdict parser, `yara-x-fmt` formats `.yar` files |
| `opentide-yaral` | no | `Diagnostic` | YARA-L 2.0 (yara-l-1.0, Google SecOps): its parser on `opentide-parse` is the verdict parser; UDM and function catalogs (`OnceLock`); `regex-syntax` checks RE2 patterns |
| `opentide-datadog` | no | `Diagnostic` | The Datadog log search syntax (Datadog Cloud SIEM): a grammar on `opentide-parse` where AND binds tighter than OR, profiles `rule` and `search`, the reserved and standard attribute catalogue |
| `opentide-s1ql` | no | `Diagnostic` | SentinelOne's S1QL 2.0 (STAR rule bodies): a grammar on `opentide-parse` with implicit AND and word operators with modifiers, one profile (`rule`), `Context::SUB_QUERY` for a correlation sub-query's two checks, the field, value and function catalogues |
| `opentide-sigma` | no | `Diagnostic` | Sigma (specification 2.1.0): a context-aware YAML lexer and a grammar on `opentide-parse` (detection, correlation, filter documents; the condition grammar), a dialect per platform (`standard`, `harfanglab`) with the log source and field catalogues, `sigma_*` diagnostics |
| `opentide-ecs` | no | `Diagnostic` | ECS field catalog (`OnceLock`), ECS-index detection, the ECS type and near-miss helpers the Elastic engines share |
| `opentide-schema` | no | `thiserror` (`SchemaError`) | The Tide model as code: serde, garde, schemars, PyO3 (UC-1.1, ADR 0001) |
| `opentide-workspace` | through `FileSystem` (`OsFs` only in `fs.rs`) | `thiserror` (`ConfigError`) | Workspace loading: roots, configuration once, parallel parse (rayon), the index, invalidation (UC-2.1) |
| `opentide-analysis` | no | `Diagnostic` | `WorkspaceHost` orchestrator; its `tide` module: Tide YAML, UUID graph, injection |
| `opentide-lsp` | yes | `std::io::Error` (library), `anyhow` (binary) | stdio host and CLI |
| `opentide-wasm` | no (host is JS) | `JsValue` | `highlight` / `legend`, and `LanguageServer` over `opentide-lsp`'s `MessageSession` |

`scripts/engine/check-io-free.sh` greps `use std::fs` and `std::fs::` under those engine `src/` trees. `build.rs` and `tests/` may touch the filesystem. `opentide-lsp` and `main.rs` are the native host.

New engine code takes bytes or strings from the caller. It does not open paths, environment variables, or the network. Catalog text is compiled in as a compressed blob and decoded on first use (`opentide_dataset::text!`, #1743; never `include_str!`). `WorkspaceHost` is how analysis sees a workspace (`MemoryWorkspace` in tests).

## Dependencies

Versions live in the workspace `[workspace.dependencies]` table. Path crates use `opentide-core.workspace = true`, never a second version number. Do not `cargo add` a crate into one member without putting the version in the workspace table.

Pinned stack (do not bump in passing):

| Crate | Locked | Where it is allowed |
| --- | --- | --- |
| `serde` 1 / `serde_json` 1 | lockfile | derive on engine types; JSON at the host boundary |
| `toml` 1 | 1.2.3 | catalog files and `highlights/spec.toml`; `toml_edit` 0.25 where a document keeps its spans or is edited in place |
| `saphyr` / `saphyr-parser` 0.4 | lockfile | YAML, through `opentide_core::node` only (#850). No `serde_yaml` or `serde_yml` |
| `thiserror` 2 | lockfile (2.0.21 or later: `yara-x-fmt` needs it) | library errors |
| `anyhow` 1 | 1.0.104 | `opentide-lsp` binary only |
| `clap` 4 | derive | `opentide-lsp` CLI only |
| `regex` 1 | lockfile | compile once |
| `regex-syntax` 0.8 | lockfile (`regex`'s own parser) | `opentide-exabeam` only: RE2 syntax checks of Exabeam patterns, parsed, never compiled |
| `uuid` 1 | 1.26 | every UUID read or recognised, through `opentide_core::ids`; `v4`/`v5` generation in `opentide-cli` and `opentide-connectors` |
| `logos`, `rowan` 0.17 | workspace | the query parsers, on `opentide-parse`. See `parser` |
| `yara-x-parser`, `yara-x-fmt` | `=1.23.0` | `opentide-yara` only. Never the `yara-x` compiler crate (wasmtime, no WASI): it is an oracle (`scripts/engine/oracles`) |

**One value type per job (#1967).** `opentide_core::json::Json` holds every value opentide owns or writes: documents, payloads, envelopes, a configuration as the model sees it, a tenant's `setup`, a vocabulary's extra keys. `serde_json::Value` only reads JSON someone else wrote (a tenant's answer, a cassette, LSP params, a state file), inside the code that parses it, and is the facade's `Document`; never a stored model, never output whose key order shows. A request body is a typed `Serialize` struct, or `json!` where the receiver ignores order. `toml::Value` and `toml::Table` appear only where TOML text is read or written, deserialised straight into a typed struct or into a `Json`; never an in-memory settings map, since TOML has no null and no integer past `i64`. Conversions between the three live in `opentide-core/src/json.rs`; a crate-local converter is a review finding (the rule is in `crates/AGENTS.md`, "Hard rules"). `cargo xtask check-toml-values` fails on `toml::Value`, `toml::Table` or `toml::map` in a module that `xtask/src/toml_values.rs` does not list; a new TOML text boundary is listed there with its reason.

`Cargo.lock` is exactly what cargo resolves for the workspace: CI passes `--locked` (`ci.yml`, every Rust job), so a lock that needs rewriting fails it. Commit a re-resolved lock only with a change that means to change dependencies, and check with `cargo tree` that nothing else moved. If a command rewrites `Cargo.lock` for any other change, restore the committed file (`git checkout -- Cargo.lock`).

## Types agents get wrong

`LanguageId` is `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `falco`, `cql`, `yara`, `exabeam`, `yaral`, `datadog`, `s1ql`, `sigma`, `opentide-yaml`, or `opentide-config` (configuration TOML, checked by the host; it has no grammar and is not in `QUERY_LANGUAGES`). `LanguageId::parse` also accepts `kusto`, `opentide-kql`, `opentide-spl`, `es|ql`, `kibana-kql`, `yaml`, `tide`, and the other aliases in `crates/opentide-core/src/lib.rs`. `kuery` is Kibana KQL; `kql` stays Microsoft KQL. `exabeam` is the Exabeam Query Language, which Exabeam calls EQL; `eql` stays Elastic's. It returns `None` for `sql`. Serde uses kebab-case plus the aliases in `crates/opentide-core/src/lib.rs`. A new variant needs `as_str`, `parse`, and `Display` updated together.

Diagnostic codes are constants in `opentide_core::codes`. Add one line to the `codes!` table in `opentide-core/src/lib.rs`, at the end of its language's `// --- <language>` section: it writes the constant, the `codes::ALL` entry and the `codes::describe` sentence at once (`opentide explain` prints it). A new code also moves the generated code lists: `cargo xtask codegen` (`docs/cli/diagnostics.md`) and the snapshots that list every code ([`golden`](../golden/SKILL.md), "A new diagnostic code"). Do not invent a second string at the call site. Issue identity for Tide objects is `{code, field_path, severity}` plus a real `Range`.

LSP `character` is a UTF-16 code unit count. `é` is one unit; an emoji outside the BMP is two. Ranges **sent** to the client go through `span_to_range` / `offset_to_position` in `opentide-core`, which uses `char::len_utf16`.

Inbound positions (LSP → byte offset) go through `opentide_core::position_to_offset`, which counts UTF-16 and always returns a char boundary. The host converts once, in `offset` (`crates/opentide-lsp/src/handlers.rs`), and the engines take byte offsets; `position_to_offset` in `opentide-kql` is a thin wrapper over it (#178: the byte-index version panicked after `日本`). Do not add another converter, and do not index the source with `position.character` as a byte index; a change here needs a fixture with `é`, a CJK character and a non-BMP character.

`opentide_core::ids` is the one place UUIDs are read and recognised (#1938): `parse`/`canonical` read as Python's `uuid.UUID(text.strip())` does and write lower case, hyphenated; `is_hyphenated` is the `8-4-4-4-12` form in either case, `is_canonical` that form in lower case, `is_v4` the object-id check (`metadata.uuid`); `PATTERN`/`finder` find UUIDs in text. Do not add another parser, regex or `is_uuid`.

## Errors

`opentide-core` and `opentide-highlight` use `thiserror` 2. Query and Tide engines return `opentide_core::Diagnostic` instead of a second error enum. Do not add `thiserror` to a crate that already returns `Diagnostic`.

```rust
#[derive(Debug, thiserror::Error)]
pub enum HighlightError {
    #[error("highlight spec: {0}")]
    Spec(String),
    #[error("unknown capture '{0}' (not in highlights/spec.toml)")]
    UnknownCapture(String),
}
```

`#[error("...")]` is the display text. `anyhow` stays in the binary (`Context` on I/O). Do not return `anyhow::Error` from an engine crate. Do not `unwrap()` catalog parses on a request path that should surface a diagnostic. `expect` on compiled-in data is acceptable because a bad catalog fails the build's tests, not a user document (`opentide_dataset` checks its own blobs at build time); the workspace denies `unwrap_used` and `expect_used` outside tests, so the function says so: `#[expect(clippy::expect_used, reason = "parses a catalog compiled in with include_str!: ...")]`. The lints and their allow-list: `crates/AGENTS.md`, "Lints".

`clap` 4: `#[derive(Parser)]` on `Cli`, `#[command(subcommand)]` for `analyze` / `highlight` / `generate-highlights`. `--stdio` and `--listen` are flags checked **before** the subcommand. A new subcommand must print plain JSON or text. It must not write `Content-Length` frames.

## Regex and OnceLock

Catalogs and the highlight spec load through `std::sync::OnceLock` (`Catalog::cached`, `HighlightSpec::shared`; `load` builds a copy, for tests), built and indexed once per process and read item by item through `opentide_core::catalog` ([ADR 0013](../../../docs/internal/adr/0013-language-catalogs.md)); what the analysis derives from them is prepared in that build ([ADR 0014](../../../docs/internal/adr/0014-analysis-performance.md)). Do not re-parse TOML on every keystroke.

`regex::Regex::new` is expensive and fallible. New regexes go in a `OnceLock<Regex>` (or a function-scoped `OnceLock`) and the pattern is a tested string. Do not call `Regex::new` inside a loop over diagnostics. Existing call sites that still compile per call are not a reason to copy that shape.

## Tests

- Engine unit tests sit next to the code (`#[cfg(test)]`) or in `crates/<crate>/tests/*.rs`.
- Integration tests may use `PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")` to find `crates/testdata/`.
- Assert diagnostic **codes** (and field paths when the contract says so). Snapshot (insta, `insta::assert_snapshot!`) what a contract fixes, such as a diagnostic's code, range and message or a renderer's output, rendered as text; never a whole struct. Conventions: `crates/AGENTS.md`, "Tests".
- While iterating, `cargo nextest run --profile fast -p <crate>` (`.config/nextest.toml`); name the test binary with `cargo test -p opentide-kql --lib`. `cargo test --workspace` stays the plain full check.
- CI runs `cargo nextest run --profile ci` and `cargo test --doc` on Linux for the affected crates on a pull request and the whole workspace on a push (`ci.yml`, job `rust-tests`, `INSTA_UPDATE=no`), and the workspace's tests on macOS and Windows nightly (`nightly.yml`, job `engine-test-os`); nextest does not run doctests (`cargo test --workspace --doc` does). Each test gets its own process under nextest, so a test cannot rely on a `OnceLock` or other static that another test filled. `cargo nextest run --workspace --profile ci` is the same check as CI's.
- The dev and test profiles have line tables only and build dependencies at `opt-level = 1` (`[profile.dev.package]` in the root manifest); the slowest proc macros and the workspace's crates stay at 0, but `opentide-parse`, which every parser runs on. The tests spend most of their time in `toml`, `serde`, `regex`, `logos` and `rowan`, which run several times slower unoptimised. Do not drop it to speed up a cold build.
- A build script never prints `rerun-if-changed` for a path that may not exist: cargo then treats it as stale on every run and rebuilds every crate.
- `cargo fmt --all` before finishing, and `cargo xtask verusfmt` when a file with a `verus!` block changed (rustfmt skips the block). Neither is optional.

## What not to add

- `tower-lsp`, `async-lsp`, or a second JSON-RPC stack beside `lsp-server`. See `lsp-host`.
- `std::fs` in an engine `src/` tree. Pass the text in.
- `async` / `tokio` in the engine. The server is a blocking stdio loop; CPU work runs on rayon, and only the connectors reach the network, on the one process runtime (#1558, `crates/AGENTS.md` "Hard rules").
- A new `LanguageId` without the `add-language` skill.
- `unsafe`: the workspace forbids it and no crate holds any. A C dependency (`cc`, a `*-sys` crate) in the engine: it is pure Rust (ADR 0012). See `references/edition-2024.md`.
