# AGENTS.md — the Rust workspace and the engine

For anyone changing Rust here: the crates in `crates/`, the bindings in `bindings/`, the tooling in
`xtask/`, and what they build on (`highlights/`, `data/catalogs/`, `editors/`, `packages/`). The root
`AGENTS.md` maps the rest. Each crate has its own `AGENTS.md`: read it before you change the crate.

## Skills

Read the one that matches the change first.

| Change | Read |
| --- | --- |
| Any `crates/**/*.rs`, `Cargo.toml`, `Cargo.lock` | `.agents/skills/rust-engine/SKILL.md` |
| A language's lexer, parser, `.ungram` or keyword table; `crates/opentide-parse` | `.agents/skills/parser/SKILL.md` |
| A new query language | `.agents/skills/add-language/SKILL.md`, then the rows above |
| `data/catalogs/`, `highlights/spec.toml`, `crates/testdata/conformance`, the vendor-parser oracles | `.agents/skills/catalogs/SKILL.md` |
| `crates/opentide-lsp`, `editors/`, stdio tests | `.agents/skills/lsp-host/SKILL.md` |
| `crates/opentide-wasm`, `packages/` | `.agents/skills/wasm-hosts/SKILL.md` |
| Code that computes an offset, a bound, a count, an ordering or a round trip; `verus!` proofs | `.agents/skills/verus/SKILL.md` |
| A `mutants` issue, or how strong a change's tests are | `.agents/skills/mutants/SKILL.md` |
| A `crates/changelog.d/` fragment, or the engine's release notes | `.agents/skills/engine-release-notes/SKILL.md` |

Do not add a generic Rust, parser or WebAssembly skill from elsewhere: none matches this workspace.
Read the upstream documentation a skill points at instead.

## Product

One engine checks fourteen query languages and the Tide YAML around them. The command line, the
language server, the MCP server, the SDKs and the browser all run it.

| Language | Id | Files | Notes |
| --- | --- | --- | --- |
| Microsoft KQL | `kql` | `.kql` | |
| Splunk SPL | `spl` | `.spl` | |
| Elastic ES\|QL, EQL | `esql`, `eql` | `.esql`, `.eql` | |
| Kibana KQL | `kuery` | `.kuery` | Never confused with Microsoft KQL |
| Lucene | `lucene` | `.lucene` | Dialects: Elastic, Carbon Black Cloud, Graylog |
| Falco conditions | `falco` | `.falco` | Sysdig ([FALCO](../docs/engine/FALCO.md)) |
| CrowdStrike CQL | `cql` | `.cql` | [CQL](../docs/engine/CQL.md) |
| YARA | `yara` | `.yar`, `.yara` | YARA-X 1.x; the HarfangLab and Bitdefender profiles refuse what only YARA-X has ([YARA](../docs/engine/YARA.md)) |
| YARA-L 2.0 | `yaral` | `.yaral`, `.yl2` | Google SecOps ([YARAL](../docs/engine/YARAL.md)) |
| Exabeam | `exabeam` | `.exabeam` | Never `eql` ([EXABEAM](../docs/engine/EXABEAM.md)) |
| Datadog log search | `datadog` | `.datadog` | [DATADOG](../docs/engine/DATADOG.md) |
| S1QL 2.0 | `s1ql` | `.s1ql` | SentinelOne; PowerQuery is its `search` profile ([S1QL](../docs/engine/S1QL.md)) |
| Sigma | `sigma` | `.sigma` | Dialects: `standard`, `harfanglab` ([SIGMA](../docs/engine/SIGMA.md)) |

- SQL is out of scope: no crate, no language id, no stub highlighter. Exabeam's SQL-like operators
  live in its own grammar.
- Names use `opentide`, never `otide`. `scripts/engine/check-names.sh` checks it.
- There is no separate engine package: maturin compiles the workspace into the Python package as
  `opentide._native`, by path. `uv sync` builds it.
- The hosts own the file system and the editor protocol. The server's own commands print plain JSON;
  only `--stdio` and `--listen` speak JSON-RPC.

## Crates and layers

A crate depends only on crates of a lower layer, or of a lower tier of its own layer.
[`xtask/layers.toml`](../xtask/layers.toml) is the one copy of the table. `cargo xtask check-layers`
enforces it, and a new crate fails until it is placed there.

| Layer, tier | Crates |
| --- | --- |
| specification | [`opentide-spec`](opentide-spec/AGENTS.md): what the Verus proofs share; [`opentide-semantics`](opentide-semantics/AGENTS.md): what a detection query means, the formal definition of the MIR. Both are erased from a normal build |
| foundation 0 | [`opentide-core`](opentide-core/AGENTS.md); [`opentide-schema-derive`](opentide-schema-derive/AGENTS.md), a proc macro; [`opentide-dataset`](opentide-dataset/AGENTS.md), the embedded datasets; [`opentide-real`](opentide-real/AGENTS.md), what the MIR's proofs take as given of doubles; [`opentide-unicode`](opentide-unicode/AGENTS.md), Unicode's tables, and [`opentide-zones`](opentide-zones/AGENTS.md), the time zone database, likewise |
| foundation 1 | [`opentide-parse`](opentide-parse/AGENTS.md), the parsers' toolkit; [`opentide-mir`](opentide-mir/AGENTS.md), the detection MIR, proved in full; [`opentide-highlight`](opentide-highlight/AGENTS.md); the field catalogs [`opentide-ecs`](opentide-ecs/AGENTS.md) and [`opentide-ocsf`](opentide-ocsf/AGENTS.md); [`opentide-cassette`](opentide-cassette/AGENTS.md), recorded HTTP |
| foundation 2 | The languages: [`kql`](opentide-kql/AGENTS.md), [`spl`](opentide-spl/AGENTS.md), [`kuery`](opentide-kuery/AGENTS.md), [`falco`](opentide-falco/AGENTS.md), [`cql`](opentide-cql/AGENTS.md), [`yara`](opentide-yara/AGENTS.md), [`yaral`](opentide-yaral/AGENTS.md), [`exabeam`](opentide-exabeam/AGENTS.md), [`datadog`](opentide-datadog/AGENTS.md), [`s1ql`](opentide-s1ql/AGENTS.md), [`sigma`](opentide-sigma/AGENTS.md). A new one goes here |
| foundation 3, 4 | [`opentide-lucene`](opentide-lucene/AGENTS.md), above kuery; then [`opentide-esql`](opentide-esql/AGENTS.md) and [`opentide-eql`](opentide-eql/AGENTS.md) |
| foundation 5 | [`opentide-schema`](opentide-schema/AGENTS.md): the Tide models |
| domain 0, 1, 2 | [`opentide-workspace`](opentide-workspace/AGENTS.md): loading, the index, the object checks; [`opentide-lower`](opentide-lower/AGENTS.md): queries lowered to the detection MIR. Then [`opentide-analysis`](opentide-analysis/AGENTS.md) and [`opentide-compile`](opentide-compile/AGENTS.md). Then [`opentide-connectors`](opentide-connectors/AGENTS.md): tenants |
| application 0, 1 | [`opentide-lsp`](opentide-lsp/AGENTS.md), then [`opentide-cli`](opentide-cli/AGENTS.md), which hosts it |
| facade | [`opentide`](opentide/AGENTS.md): the Rust SDK, the only crate with a stability promise |
| bindings | [`opentide-native`](../bindings/python/AGENTS.md) (Python), [`opentide-node`](../bindings/node/AGENTS.md), [`opentide-wasm`](opentide-wasm/AGENTS.md) |
| tooling 0, 1, 2 | [`opentide-fuzz`](opentide-fuzz/AGENTS.md) and [`opentide-ci-anchor`](opentide-ci-anchor/AGENTS.md); then [`opentide-fuzz-engine`](opentide-fuzz-engine/AGENTS.md), Linux only; then [`xtask`](../xtask/AGENTS.md) |

## Field schemas

The published schemas that log sources are normalised to, and that opentide checks or completes field names
from. `opentide.org/proofs` reads this table and the list of proofs, and marks a schema without a proof.
A new schema gets a row; `tests/test_docs/test_field_schemas.py` holds the code it names. Code is a crate of
its own, or the module (and the type, where the module holds more than the schema) in a language's crate.

| Schema | Id | Code | Languages |
| --- | --- | --- | --- |
| Elastic Common Schema | `ecs` | `opentide-ecs` | ES\|QL, EQL, Kibana KQL, Lucene |
| Microsoft ASIM | `asim` | `opentide-kql::catalog::Asim` | Microsoft KQL |
| Splunk Common Information Model | `cim` | `opentide-spl::cim` | Splunk SPL |
| Google Unified Data Model | `udm` | `opentide-yaral::catalog::Udm` | YARA-L 2.0 |
| CrowdStrike Parsing Standard | `cps` | `opentide-cql::cps` | CrowdStrike CQL |
| Open Cybersecurity Schema Framework | `ocsf` | `opentide-ocsf` | Datadog log search, S1QL 2.0 |
| Graylog Schema | `graylog` | `opentide-lucene::graylog_schema` | Lucene |
| Exabeam Common Information Model | `exabeam` | `opentide-exabeam::catalog` | Exabeam |
| Datadog standard attributes | `datadog` | `opentide-datadog::catalog` | Datadog log search |
| Sigma taxonomy | `sigma` | `opentide-sigma::catalog::FieldSet` | Sigma |

## Hard rules

**Engine crates**

- No `std::fs` in an engine crate's `src/`. `scripts/engine/check-io-free.sh` checks every crate but
  the I/O crates it names. Tests may read the repository.
- Every query parser is pure Rust on `opentide-parse`; YARA reads `yara-x-parser`. No C, no
  tree-sitter, no `cc` build, no `*-sys` crate. The one C dependency is `ring`, in the WASI command
  line.
- Never hand-edit `src/generated/ast.rs`: `cargo xtask codegen` writes it from the `.ungram`.
- `yara-x` (which breaks WASI) and `yara-python` are test references only: never in `Cargo.lock`,
  never shipped.
- Do not rename a HighlightSpec capture. Adding one raises the minor version in
  `highlights/spec.toml`.
- Highlighting colours the text as its author wrote it: SPL's implicit leading `| search` is not
  added to it.
- Never report what only the tenant knows as a finding: an unknown CrowdStrike field, saved search,
  lookup file or repository. A near miss of a known field name is the one exception.
- KQL control commands (`.show`, `.create`) parse, so that `kql_control_command_unsupported` can be
  reported.

**One place for each check**

- The Tide object checks are `opentide-workspace`'s `validate`; the language server publishes its
  findings. No object check in `opentide-analysis`. `cargo xtask lsp parity --corpus faults` holds
  the two equal.
- The configuration's models, layering and checks are `opentide-schema`'s `configuration` module.
  `opentide-analysis` only places its findings. No second configuration schema, and no TOML grammar.
- opentide's language server owns the Tide diagnostics: the editor samples keep yamlls off
  `objects/**`.

**One value type per job**

- `opentide_core::json::Json` holds every value opentide owns or writes: documents, payloads,
  envelopes, settings.
- `serde_json::Value` only reads JSON someone else wrote, inside the code that parses it, and is the
  facade's `Document`. Never a stored model, never output whose key order shows.
- A request body is a typed `Serialize` struct, or `json!` where the receiver ignores order.
- `toml::Value` and `toml::Table` appear only where TOML text is read or written, never as a settings
  map. `cargo xtask check-toml-values` fails elsewhere.
- Conversions between the three live in `opentide-core/src/json.rs`. One inside another crate is a
  review finding.

**Threads and the network**

- One tokio runtime per process, `opentide_connectors::runtime::shared()`. Never build another,
  tests aside. CPU work runs on rayon.
- Synchronous code reaches the network with `runtime::block_on` (`sync_call` around a command).
  Never call it inside async work: there it returns an error.
- Async code calls blocking work through `tokio::task::spawn_blocking`.

**What changes together**

- **An embedded dataset is compressed**: `opentide_dataset::text!("<path>")` or `value!`, never
  `include_str!`. Antivirus heuristics flag plain text in a binary, and `scripts/av/markers.py` fails
  on known markers. No encryption, no packer. See
  [`opentide-dataset`](opentide-dataset/AGENTS.md).
- An object model, a vocabulary or a pin changed: run `cargo xtask codegen` in the same change. A
  model of `opentide-schema`: also `cargo xtask stubs`.
- `bindings/python/src/lib.rs` changed: update `src/opentide/_native/__init__.pyi`.
- A change opentide's users see gets a fragment in `changelog.d/`, and one in `crates/changelog.d/`
  for the engine's notes ([`changelog.d/README.md`](../changelog.d/README.md)).
- `Cargo.lock` changes only with a change of dependencies. CI builds with `--locked`; restore the
  file if Cargo rewrites it.

## Lints

The lints are in the root `Cargo.toml` (`[workspace.lints]`), each allowed one with its reason.

- **One Rust, pinned** in `rust-toolchain.toml`. Move to a newer release in a change of its own; the
  file says how.
- **`unsafe_code` is forbidden.** Only `opentide-fuzz-engine` writes any. It, `opentide-node` and
  `opentide-spec` copy the lint table with `deny` instead. Another crate that needs `unsafe` does the
  same, allows it per item with a reason, and comments each block with `// SAFETY:`, one operation a
  block. [`unsafe.md`](../docs/internal/unsafe.md) lists every site, and `xtask/tests/lint_policy.rs`,
  `xtask/tests/unsafe_listing.rs` and `cargo xtask verify-scope` hold all this.
- **No `unwrap`, `expect`, `dbg!`, `todo!` or `unimplemented!` outside tests.** A panic on user input
  is a bug: return a diagnostic or an error. Where a value cannot fail, say why:
  `#[expect(clippy::expect_used, reason = "...")]`. A compiled-in catalog is read through
  `opentide_core::catalog::compiled_in`. Helpers in an integration test take the same `#![expect]` at
  the top of the file.
- **`missing_docs`** holds for every new crate. Crates imported without docs opt out at their root
  (`#![expect(missing_docs, ...)]`): remove the line once a crate is documented. Wrong docs are worse
  than none.
- **Prefer `#[expect(..., reason)]` to `#[allow]`**: a stale expectation fails. Use `allow` only where
  an expectation cannot be fulfilled, and say so beside it.
- **Casts.** A narrowing `as` carries an `#[expect]` that names the bound, or becomes `try_from`, or
  the other side is widened.

## Tests

| Command | Runs |
| --- | --- |
| `cargo nextest run --profile fast` | Unit and quick integration tests, about 15 s warm; `-p <crate>` for one crate. `.config/nextest.toml` lists what it leaves out |
| `cargo nextest run --workspace --profile ci` | Everything but doctests |
| `cargo test --workspace --doc` | Doctests |
| `cargo test --workspace` | Everything, without nextest |

`opentide-workspace`'s `external_difflib` needs a Python: `.venv`'s after `uv sync`, or
`OPENTIDE_PYTHON`.

**Snapshots (insta).** Behaviour is held by unit and end-to-end tests. A snapshot holds what a contract
fixes: a diagnostic's code, range and message, or a renderer's output; never a whole struct.

- After an intended change, run the test, then `cargo insta review`, and read the diff before you
  commit.
- Never commit a `.snap.new`. CI never writes a snapshot: a changed or missing one fails.

**Command-line cases.** `tests/cmd/*.trycmd` and `*.toml` hold a binary's commands with their output.
[`testdata/cmd_cases.rs`](testdata/cmd_cases.rs) documents the format. After an intended change:
`SNAPSHOTS=overwrite cargo test -p <crate> --test cli`.

## Verify

```bash
cargo fmt --all -- --check
cargo xtask verusfmt --check
cargo clippy --workspace --all-targets -- -D warnings
cargo xtask check-layers
bash scripts/engine/check-io-free.sh
bash scripts/engine/check-names.sh
bash scripts/engine/validate-skills.sh
cargo test --workspace
cargo run -p opentide-lsp -- generate-highlights --check
```

- A comment says what the code does and the contract it keeps, never that a behaviour was copied from
  the retired Python implementation. `check-names.sh` fails on such phrases.
- A parser, catalog or corpus change can flip a vendor parser's verdict:
  `bash scripts/engine/ci-oracle.sh` runs the ones you have
  ([README](../scripts/engine/oracles/README.md)).
- Code only another target compiles needs its own clippy run: `bash scripts/engine/build-wasm.sh
  clippy` for WebAssembly, `scripts/ci/cross-check.sh` for Windows and macOS.
