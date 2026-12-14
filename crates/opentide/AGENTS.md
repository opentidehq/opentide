# opentide (the facade) — agent guide

The `opentide` crate: the Rust SDK and the only opentide crate with a stability promise (plan §4,
"The facade API"; D-5, [ADR 0005](../../docs/internal/adr/0005-opentide-facade-crate.md);
UC-5.1, #836). Every binding is to wrap it and nothing else (UC-5.2, UC-5.3).

## Place

facade (`xtask/layers.toml`), above the applications: its features reach opentide-cli (`cli`,
`plugins`), opentide-lsp (`lsp`) and opentide-connectors (`connectors`). Published with the crates it wraps by the release train
(`.github/workflows/publish.yml`, UC-5.5), at the product version: `cargo install opentide
--features cli` is the command line. `cargo package` builds it from its package (`release-pipeline.yml`
`sources`, on release pull requests, the nightly and the release; `scripts/ci-local.sh`). crates.io's `opentide`
0.0.0 was the name's placeholder (`publishing/placeholders/crates/opentide`).

## Layout

| Path | What |
| --- | --- |
| `src/lib.rs` | The crate's page: features, errors, the stability policy; the re-exports |
| `src/error.rs` | `Error`: `#[non_exhaustive]`, each variant with a stable code (`Error::code`) |
| `src/document.rs` | `Document`: a JSON document's text (key order kept: `serde_json` sorts keys, and the workspace never turns on `preserve_order`) and its value |
| `src/workspace.rs` | `Workspace` (a newtype over `opentide_workspace::Workspace`): `open`, `from_files`, `validate`, `lint`, `info`, `catalog`, `coverage`; `Options`, `ValidateOptions`, `LintOptions`, `Info` |
| `src/queries.rs` | The queries checks: the engines (`queries` feature, from opentide-analysis's `queries`), else a stand-in that reports `engine_unavailable` |
| `src/deploy.rs` | `Workspace::deploy_plan` over `opentide_compile::dry_run`; `Strategy`, `DeployPlanOptions`, `DeployPlan` |
| `src/models.rs`, `catalog.rs`, `validate.rs`, `lint.rs` | Curated re-exports of the internal crates' types |
| `src/sysdig.rs` | A Sysdig tenant's snapshot (`opentide sync sysdig`, #3452): `Workspace::sysdig_tenants`, `Workspace::sysdig_snapshot`, the snapshot's types re-exported from opentide-workspace's `catalogs::sysdig` |
| `src/cli.rs` | `cli` feature: `main`, `main_with_version` (a host whose version is its package's: the Python binding), `exit`, `run_json`, `VERSION` |
| `src/analysis.rs` | `analysis` feature: `analyze_query`, `highlight`, `legend` and their types, over `opentide-analysis` (the Python binding's `analyze_query` and `highlight`, the browser build) |
| `src/plugins.rs` | `plugins` feature: the platform plugin host, `set_host`, `configurations` and the connectors' traits a plugin implements (the Python binding's plugin host, UC-4.5) |
| `src/lsp.rs` | `lsp` feature: `run_stdio`, `serve`, `MessageSession` |
| `src/backtest.rs` | `connectors` feature: `Rule`, `BacktestOptions` (the command's `[backtest]` bounds), `plan` (offline, over `opentide_connectors::backtest::rule::plan_rule`), `BacktestPlan` and `BacktestResult` (Json-backed: `as_json()` is the contract, a few typed accessors), and `Connection::backtest`'s measure (gated on `connectors`, not `compile`: the planner and `Limits` live in `opentide-connectors`, so an offline-only build, WASM included, would carry the HTTP stack to use `plan`; moving it under `compile` later is additive); the window is `opentide_compile::backtest::WindowSpec`, the command's |
| `src/connectors.rs` | `connectors` feature: `Workspace::tenants`, `TenantConfig`, `ConnectOptions`, `Connection` (`query`, `validate_query`, `deploy`: async, on tokio, over `opentide-connectors`' traits), `Canceller`, `block_on`, `runtime` (doc-hidden: the process's runtime, for the bindings), `Error::Connector`'s codes |
| `src/bin/opentide.rs` | The `opentide` binary (`required-features = ["cli"]`) |
| `examples/` | `validate`, `catalog`, `deploy_plan`, `query` (`connectors`): the four examples of `docs/sdk/rust.md`; the page shows `query`'s `docs:start`..`docs:end` part verbatim, which `tests/examples.rs` checks |
| `tests/api.rs` | The API on `tests/fixtures/tide_corpus` copied under a temporary folder |
| `tests/examples.rs` | Each example compiled in (`#[path]`) and run on the corpus |
| `tests/cli.rs` | `cli`: the binary and `run_json` |
| `tests/lsp.rs` | `lsp`: the lifecycle over frames and one message at a time |
| `tests/connectors.rs` | `connectors`: tenants from a workspace, and query, live check, deploy, cancellation and errors on wiremock stand-in tenants (each connection is given its environment, so no proxy of the process applies) |
| `tests/conformance.rs` | `cli` and `connectors`: the Rust runner of the cross-SDK conformance suite (UC-5.4, `tests/conformance/README.md`); on its own, every operation on the corpus, and the tenant operations on the stand-in tenants of `tests/cassettes/` it starts with `python3` (`$PYTHON`) |

`docs/sdk/rust.md` and `README.md` are doctests too (`#[cfg(doctest)]` items in `lib.rs`).

## Rules

- **Curate, do not leak.** Add a re-export only for a type the API returns or takes. A function
  here wraps one call of an internal crate; logic belongs in the domain crates.
- **Semver.** Every exported item is the API, re-exports included. New options structs and enums
  are `#[non_exhaustive]` with a `Default` and builder methods. A breaking change raises the major
  version and gets a **Breaking** entry in `crates/CHANGELOG.md`. CI's `facade` job runs
  `cargo semver-checks` against the pull request's base (the merge commit's first parent): the
  baseline stays the PR base until the crate is published on crates.io, and only then becomes the
  last published version. Do not switch it earlier; there is no published API to hold to yet.
  That run reads the facade's rustdoc JSON alone, where nothing re-exported from another crate is
  present (cargo-semver-checks#638), so `scripts/ci/facade_semver.py` then checks, in each crate
  the facade re-exports from (`FACADE_SOURCES` in `scripts/ci/changes.py`), the items the facade
  exposes and the types they name, in their own crate or another workspace crate (#1911, #1985).
  An item that moved between crates is also compared at its facade path, old crate at the base
  against new crate at the change. The job runs on a change to a source crate's `src/`,
  `Cargo.toml` or `build.rs`.
- **Open sets.** Platforms, query languages and diagnostic codes are open sets. Adding one is a
  minor release; match them with a wildcard arm. Every item of the API that grows with them is
  `#[non_exhaustive]` (`LanguageId`, and `RuleConfigurations`, a field per platform), and every
  list of them is a `&'static [_]`, never a `[_; N]` (`LanguageId::QUERY_LANGUAGES`,
  `RuleConfigurations::PLATFORMS`, `validate::STRICT_EXEMPT_WARNINGS`; #1911). A new such item
  follows suit: `opentide_schema::platforms::PlatformId` and `IDS` are exhaustive and an array,
  so they are converted before the facade ever re-exports them.
- **The bindings' surface.** Every binding and host (`bindings/python`, `bindings/node`,
  `crates/opentide-wasm`) depends on this crate alone from the workspace, which `cargo xtask
  check-layers` enforces (`may_depend_on` in `xtask/layers.toml`). What a binding genuinely needs
  comes here, documented and minimal, behind a feature when it is heavy (`analysis`, `plugins`,
  `python`); never add an internal crate to a binding's manifest.
- **Docs.** `missing_docs` holds; every public item has a doc comment, and a sample is a doctest.
  `cargo doc -p opentide --all-features --no-deps` with `RUSTDOCFLAGS=-D warnings` is clean.
- **Features.** A build without `queries` never skips a queries check: it reports
  `engine_unavailable`. A feature's tests gate themselves (`#![cfg(feature = "...")]` at the file's
  top), never with a `[[test]]` table: the Python sdist leaves `tests/` out, and a table naming a
  missing file stops its manifest from parsing (`tests/test_package/test_layout.py` checks every
  member). CI's `facade` job runs them all (`--all-features`), and the workspace's run the default
  ones.
- **Async.** The tenant operations (`connectors`) are `async fn`s on tokio, as the plan's facade
  sketch has them (`connectors::deploy(...).await`) and as the connectors are; `block_on` serves a
  synchronous caller. Nothing else in the crate is async, and no other feature pulls in tokio.
- **The binary.** opentide-cli also builds a binary named `opentide`; this crate's is built only
  with `cli`, so a workspace build never builds both, and opentide-cli's is not documented
  (`doc = false`), whose page would take this crate's path (cargo#6313).

## Verify

```bash
cargo test -p opentide
cargo test -p opentide --all-features
RUSTDOCFLAGS="-D warnings" cargo doc -p opentide --all-features --no-deps
cargo run -p opentide --example validate -- <workspace>
cargo semver-checks -p opentide --baseline-rev origin/development
git worktree add --detach ../opentide-base origin/development
python3 scripts/ci/facade_semver.py --baseline-root ../opentide-base   # what the facade re-exports
```
