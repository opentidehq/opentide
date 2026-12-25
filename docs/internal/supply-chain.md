---
title: Supply chain
description: The Rust workspace's supply-chain and safety gates — cargo-deny, cargo audit, fuzzing and SBOMs — and why each says what it says.
---

# Supply chain

The Rust workspace is safe by policy, not by review (UC-X.1, [#843](https://github.com/opentidehq/opentide/issues/843)).
Each gate below runs in CI; the required ones are in `.github/AGENTS.md` ("Required checks").

| Gate | Where | When | Fails on |
|------|-------|------|----------|
| `cargo deny check` | ci.yml `deny` (Supply chain) | every pull request and push | a licence not on the list, a RustSec advisory, a second version of a shipped crate, OpenSSL, a source other than crates.io |
| `cargo deny check advisories` (Datadog oracle's lock) | ci.yml `deny`, a step of the same job | a pull request that changes `scripts/engine/oracles/datadog/Cargo.*`, and every push | a RustSec advisory or a yanked crate in the tool's own lock (#3161) |
| Dependabot (every lock file) | `.github/dependabot.yml` | weekly, security updates at once | nothing fails; it opens the update PR. `tests/test_ci/test_dependabot.py` fails a tracked `Cargo.lock`, `uv.lock` or `package-lock.json` whose directory has no entry |
| `cargo audit` (every `Cargo.lock`) | `rust-audit.yml` | daily | an advisory published since the last change; opens or comments on one issue |
| Nightly fuzz | `engine-fuzz.yml` | every night, a deep run on Sundays, and Run workflow | a panic or a timeout in 10 minutes of any target; the input is uploaded |
| Unsafe policy | clippy, `xtask/tests/lint_policy.rs`, `xtask/tests/unsafe_listing.rs` | every pull request | `unsafe` outside two crates, a block without `// SAFETY:` or with two operations, a site missing from [Unsafe code](./unsafe.md) |
| SBOMs | `release-pipeline.yml` `sources` (Release pipeline / Sources) | the release pull request, the nightly, every release | an SBOM that does not validate against CycloneDX 1.5 |

## deny.toml

**Licences.** The allow-list is `about.toml`'s, which cargo-about uses to render
`THIRD-PARTY-LICENSES.html` for each release: permissive licences and EUPL-1.2 itself,
every one compatible with distributing the engine under EUPL-1.2. `tests/test_ci/test_workflows.py` keeps
the two lists equal, and keeps both free of per-crate exceptions.

*Policy (maintainer decision, #952).* A permissive open-source licence (MIT, MIT-0, Apache-2.0,
BSD-2/3-Clause, ISC, Zlib, CC0-1.0, CDLA-Permissive-2.0, Unicode-3.0, BSL-1.0 and the like) goes on
the global list in both files when a new dependency brings it, for every crate, never as a
`[licenses] exceptions` entry or an `about.toml` crate table, and needs no maintainer. A copyleft
licence (GPL, LGPL, MPL, AGPL, EPL) or one that restricts the field of use needs a maintainer's
decision before it is added anywhere. Only what ships is checked: dev-dependencies (test tools) never leave a
checkout, and build dependencies (`cc`) run at build time and link nothing in, as `about.toml`'s
`ignore-build-dependencies` says.

**Advisories.** Vulnerable, unsound, unmaintained and yanked crates all fail. An exception is an
`[advisories] ignore` entry with its reason; `cargo audit` reads the same list
(`scripts/engine/audit.py ignores`).

*Policy for an exception.* Two cases only:

1. **Fixable or shipped: a follow-up issue.** A vulnerability, an unsound crate, a yanked
   version, or anything that reaches an artifact we ship (the wheel, the npm packages, the
   binaries) is excepted only with a reason and an issue of ours that removes it.
2. **An unmaintained advisory in a tool: accepted risk, no issue of ours.** An `unmaintained`
   advisory (never a vulnerability or an unsound one) in a crate reached only through tool crates
   that ship in no artifact (`publish = false`, not in the wheel, the npm packages or the
   binaries) may be excepted as accepted risk. The reason names the path (the crate that brings
   it, and the tool) and the upstream issue that will remove it; no follow-up issue of ours is
   opened, because nothing is ours to do until upstream moves.

*The tripwire.* Every exception removes itself. ci.yml's `Supply chain` job runs the
workspace with `-D advisory-not-detected` (cargo-deny 0.20.2), which turns the lint that reports
an `ignore` entry no crate of the graph matches into an error. When the dependency that carried
the advisory goes, or moves to a release without it, the next run on a pull request or on a push
to `development` fails until the entry is deleted from `deny.toml`. Nobody needs to remember to
check. The flag is on the workspace run only: the `publishing/` placeholder crate's run reads the
same `deny.toml` but never has the tools' dependencies, so the flag there would fail on every
entry.

Today there is one exception: RUSTSEC-2025-0141 (`bincode` 2.0.1, unmaintained; a team that ceased
development, not a vulnerability), case 2. It comes only through `libafl` 0.16.1, whose `std`
feature enables `bincode`, in the fuzzing engine (`crates/opentide-fuzz-engine`,
[ADR 0020](adr/0020-fuzzing-engine.md)), which is Linux-only, `publish = false` and in no wheel,
package or binary we ship. On LibAFL's `main` nothing uses `bincode` any more (concolic, its last
user, was removed in LibAFL#3714); the upstream fix is tracked in
[LibAFL#3273](https://github.com/AFLplusplus/LibAFL/issues/3273). The tripwire fires when a
`libafl` release without `bincode` is locked: delete the entry then (the newest release,
0.16.1, still has it).

RUSTSEC-2026-0542 (`humantime`, unmaintained) came only through the dev-dependency `trycmd` 1.2.1,
which has no release without it; the command-line cases now run on `snapbox` (which has no
`humantime`) through `crates/testdata/cmd_cases.rs`, and `trycmd` is gone
([#1513](https://github.com/opentidehq/opentide/issues/1513)). RUSTSEC-2026-0543 (`chrono`) went
with `rmcp` 3.12, which no longer enables `schemars/chrono04`.

Nine more, RUSTSEC-2026-0574 to RUSTSEC-2026-0582 (`heapless` 0.8, unsound), went with the move to
the gix 0.29 generation, whose `gix-hash` uses `faster-hex` 2.0, where `heapless` is optional
([#1675](https://github.com/opentidehq/opentide/issues/1675)). That generation locks with
`parking_lot` 0.13, so `[bans] skip` names the second versions (see Bans).

An earlier one, RUSTSEC-2024-0449
(`unsafe-libyaml`, unmaintained, through `serde_yaml` 0.9), went when the engine moved its Tide
YAML onto the node tree every crate reads YAML with, `opentide_core::node` (saphyr, YAML 1.2)
([#850](https://github.com/opentidehq/opentide/issues/850)).

**Bans.** A second version of a crate we ship fails, unless `[bans] skip` lists it with its reason. There is `syn` 2, which `garde_derive` 0.23 needs (`opentide-schema`'s validation derive, plan D-2; no garde release uses `syn` 3 yet), beside the `syn` 3 of every other proc macro. The gix 0.29 generation (#1675) also brings `parking_lot` 0.13 (with `parking_lot_core` 0.10, `lock_api` 0.5 and `redox_syscall` 0.9) beside `parking_lot` 0.12: `skip` names each; `crossterm`, `prodash` and `jsonschema` are still on `parking_lot` 0.12. Its `jiff` 1 is the workspace's own since the workspace moved to it (#3356), so one `jiff` ships. Dev-dependencies are
left out, as cargo-deny leaves them out by default. These test tools duplicate a shipped crate,
reviewed and harmless because none of them ships: `insta`'s `similar` 2 beside the `similar` 3
of `snapbox`, the shipped `opentide-workspace` (`validate --fix --dry-run`'s diff) and xtask,
so the shipped graph holds one `similar`;
`tempfile`'s `bitflags` 2 beside `lsp-types`'s `bitflags` 1. xtask (tooling, never shipped) uses `rustix` (the golden runner's pseudo-terminals) and `tempfile` at run time, and `opentide-workspace` uses `tempfile` (`validate --fix`'s writes) and `notify` (`--watch`), whose `inotify` and `kqueue-sys` bring `bitflags` 2 (`bitflags` 1 comes only from `lsp-types` 0.97, directly and through `fluent-uri` 0.1, and from the dev-dependency `portable-pty` 0.9), and `opentide-cli`'s setup wizard prompts with `inquire` on `crossterm`, both on `bitflags` 2: `skip` names `bitflags@2.13.2` with that reason. No release of `lsp-types` or `portable-pty` removes `bitflags` 1 yet (the `lsp-types` bump to `bitflags` 2 is an open pull request, gluon-lang/lsp-types#288). `Cargo.lock` also lists `termwiz`, `ratatui-termwiz`, `defmt` 1, `wezterm-input-types` and a second `sha2` and `digest` (0.10, beside 0.11) behind ratatui's optional `termwiz` backend: no feature of ours enables it, so they are never built and cargo-deny does not report them (#2198). The wizard's pseudo-terminal test drives the CLI with wezterm's `portable-pty` (a dev-dependency), which brings `nix` 0.28 beside the shipped `nix` 0.32 (`ctrlc`, `opentide-cli`'s Ctrl-C handler, which accepts 0.30 to 0.32 and so resolves to the 0.32 that termwiz's `mac_address` also puts in the lock). The fuzzing engine's `libafl` 0.16.1 (`opentide-fuzz-engine`, `publish = false`, ADR 0020; its latest release) pins `nix` 0.31: `skip` names `nix@0.31.4` with that reason, until libafl moves to 0.32. xtask's schema comparison (`cargo xtask codegen --check`, UC-1.8b) validates with the `jsonschema` crate, which brings `fluent-uri` 0.4 beside the shipped crates' version (its `fancy-regex` 0.21 sits beside the 0.22 that `opentide-schema`'s tests use; neither ships); and `borrow-or-share` under MIT-0, which the global list allows. The connectors' HTTP client (UC-4.1, #831: reqwest 0.13 on rustls with ring, the one HTTP client of the workspace) brings ring's `getrandom` 0.2 and, on Windows, `windows-sys` 0.52, and `skip` names each with that reason. tokio 1.55, `notify` 9.0.1 and `rustix` 1.1.7 are on `windows-sys` and `windows-link` 0.101, beside the 0.61 and 0.2 of `mio`, `socket2`, `errno`, `ctrlc`, `tempfile` and the `windows` crates, whose latest releases do not take 0.101: `skip` names `windows-sys@0.61.2` and `windows-link@0.2.1` until they do. Both only declare the Windows API. `base64` 0.22 comes with wiremock 0.6 (the recorded-HTTP harness, `opentide-cassette`), a dev-dependency, never shipped, beside the 0.23 of opentide's crates and reqwest's `hyper-util`: `skip` names it, with the open upstream pull request that removes it (wiremock's base64 0.23 bump, #179). The Google SecOps connector (UC-4) signs its service-account JWT (RS256) itself, on ring, from the PEM key `rustls-pki-types` reads (`opentide-connectors`' `google_secops/auth/rs256.rs`, #1966); `jsonwebtoken` 12 is a dev-dependency only, in the test that checks the signer writes its token byte for byte. It is built with no cryptographic backend: the test installs ring's RS256 as its `CryptoProvider`, so neither RustCrypto's `rsa` nor `aws-lc-rs` enters the lock. It shares `pem` 4 with `opentide-cassette`'s `rcgen` (its test certificates, never shipped). reqwest's rustls backend requires `rustls-platform-verifier`, which brings `webpki-root-certs` (Mozilla's root certificates as data, CDLA-Permissive-2.0, on the global list). Two proc macros convert identifiers' case at compile time with different `convert_case` versions, crossterm's `derive_more-impl` (0.10) and `napi-derive` (0.12, the Node binding, UC-5.3): `skip` names 0.10 with that reason; neither links into an artifact. `openssl-sys`, `openssl` and
`native-tls` are banned: TLS is rustls (plan D-8; per-tenant TLS settings are a §3 invariant), with
no system library to link on every wheel target. Wildcard version requirements fail.

**Sources.** crates.io only. A git dependency, or another registry's, fails until it is added to
`allow-git` or `allow-registry` with a comment saying why.

**publishing/.** The crate that reserves the name `opentide` on crates.io
(`publishing/placeholders/crates/opentide`) has its own workspace and lock file and no
dependencies. It is published, so the `deny` job runs every check on it, licences included.

**Versions.** CI pins cargo-deny 0.20.2 (older releases cannot parse the advisory database's CVSS
4.0 entries) and cargo-audit 0.22.2. A newer release comes in a change of its own.

## Fuzzing

Eleven targets, one per input the engine reads from a user: the seven query languages, Tide YAML,
configuration TOML (`config`), the language server's sessions (`protocol`) and its raw input stream
(`framing`). `crates/opentide-fuzz/README.md` lists their seeds and the targets later items add (`from_node`, the
CLI's argument parser, `opentide serve`'s reader). A crash becomes a regression test that fails
without the fix, and its input goes under `crates/opentide-fuzz/regressions/<target>/`, where the normal test run
replays it on stable Rust.

## SBOMs

`scripts/engine/sbom.py generate` writes a CycloneDX 1.5 SBOM for each artifact, and `validate`
checks each against the schema (cyclonedx-python-lib, pinned) and for references that resolve:

| SBOM | Artifact | Made from |
|------|----------|-----------|
| `opentide-wheel.cdx.json` | the PyPI wheel this commit builds (its version the release's, or the Cargo workspace's; no wheel is built for the SBOM, and maturin also writes the Rust crates' SBOM into the wheel's `.dist-info/sboms/`) | `uv export` (the Python dependencies, no dev group) and the crates compiled into `opentide._native` |
| `opentide-lsp.cdx.json` | the `opentide-lsp` binaries and the WASI build | cargo-cyclonedx, every target |
| `opentide-wasm.cdx.json` | the browser build | cargo-cyclonedx for wasm32-unknown-unknown (pure Rust: it links no libc) |
| `opentide-lsp-client.cdx.json`, `opentide-lsp-worker.cdx.json`, `opentide-wasi-host.cdx.json` | the npm packages | `npm sbom`, no dev dependencies |
| `opentide.cdx.json` | the `opentide` binaries and crate (`cargo install opentide --features cli`) | cargo-cyclonedx for the facade with `cli`, every target |
| `opentide-node.cdx.json` | the npm package `@opentide/opentide` and its native packages | `npm sbom`, no dev dependencies, with the facade's crates |

All seven are assets of every release of the release train (`publish.yml`, UC-5.5, #840), listed
in `SHA256SUMS` and covered by its provenance attestations, and are generated and validated in
every dry run (CI's nightly set). The engine's four are scanned for oracle references like every
engine asset, and the product's three (`opentide.cdx.json`, `opentide-node.cdx.json` and
`opentide-wheel.cdx.json`, which lists pydantic, the wheel's `plugins` extra) with `--product`.
Rust SBOMs leave out build dependencies and name workspace crates by their path in
the repository, never the build machine's.
