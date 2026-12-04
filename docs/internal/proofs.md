---
title: Proofs
description: What the workspace proves with Verus, how it runs, and the trusted base every proof rests on.
---

# Proofs

The workspace proves parts of its foundation with [Verus](https://github.com/verus-lang/verus):
for every input, not the inputs a test tried. The epic is
[#2587](https://github.com/opentidehq/opentide/issues/2587); how a proof is scoped, written and
reviewed is the [`verus`](../../.agents/skills/verus/SKILL.md) skill. This page lists what is
proved and what each proof takes on trust.

## Running it

| What | Where |
|------|-------|
| The Verus release, its SHA-256, the Rust release it runs on, the `vstd` it published, the crates it proves | [`xtask/verus.toml`](../../xtask/verus.toml), the one place that names them |
| Install it (the release's prebuilt zip, as Verus's `INSTALL.md` describes) | `export PATH="$(scripts/verus-install.sh):$PATH"` ([`scripts/verus-install.sh`](../../scripts/verus-install.sh)) |
| Prove every listed crate | `cargo xtask verify` (`-p <crate>` for one; `--check` checks the pin alone) |
| CI | the `verify` job of `ci.yml`, under `PR gate`, when a verified crate, a workspace crate below one, the pin or the command changes, and on every push ([`.github/AGENTS.md`](../../.github/AGENTS.md)) |

`cargo xtask verify` first checks that the pin and the workspace agree: the root `Cargo.toml`
pins the `vstd` of that release exactly, `Cargo.lock` holds it and its `verus_builtin*`, and the
crates the pin lists are exactly the ones with `[package.metadata.verus] verify = true`. Then it
runs `cargo verus verify` on each, in the target directory's `verus/`: Verus compiles with its own
Rust release, whose artefacts a normal build cannot use.

A normal build (`cargo build`, the wheel, the WebAssembly targets) erases every `spec` and `proof`
function, contract and ghost statement: what ships is the plain Rust. It still compiles `vstd` and
the `verus!` macro (`verus_builtin_macros`, `verus_syn`), all MIT or MIT/Apache-2.0.

**Upgrading Verus** is a change of its own: a release whose `vstd` is on crates.io (the release
that published it, not a later commit: Verus refuses a `vstd` of another commit), its SHA-256 and
Rust release in the pin, the `vstd` line in the root `Cargo.toml`, `Cargo.lock`, then every proof
re-run and whatever the new `vstd` renamed fixed.

## What is proved

| Crate | Module | Contract |
|-------|--------|----------|
| `opentide-parse` | `token_set` | A `TokenKind` is below `CAPACITY` (a type invariant; `TokenKind::new` is `None` for any other kind); `TokenSet`'s view is the kinds whose bit is set; `of` is the set of a list exactly when every kind fits, and `with`, `union`, `contains` and `is_empty` are insert, union, membership and emptiness of that view. None of them can panic ([#2588](https://github.com/opentidehq/opentide/issues/2588)) |
| `opentide-connectors` | `share::ledger` | The sharing ledger's lines as a `Vec` of slots (a record under its key, or a plain line) and as bytes: `collapse` keeps every plain slot and, per key, only the last, is idempotent and changes no lookup; `put` leaves the record as its key's last slot and every other key's lookup unchanged; `discard` removes exactly the key's slots and says whether there were any; `get` is the last slot of the key; and reading what `save` writes gives the lines back, a line that is not UTF-8 included, up to the empty piece after the last line feed. JSON and the file are the edge ([#2664](https://github.com/opentidehq/opentide/issues/2664)) |
| `opentide-connectors` | `elastic::mask` | `mask_bytes`, the kernel of Elastic's `mask_query`: over the bytes of a query, the mask has the query's length, every byte is kept or a space, a line break (`\n`, `\r`) is never touched, and a UTF-8 query gives a UTF-8 mask, so the conversion back from bytes changes nothing. No index into the bytes is out of bounds and no offset overflows ([#2661](https://github.com/opentidehq/opentide/issues/2661)) |
| `opentide-connectors` | `extract::stem` | `unique_stem`, the one file name every platform's import (Sentinel, Defender, Elastic) takes: the stem returned starts with a visible character (neither white space, as `char::is_whitespace` reads it, nor a dot), so it is never blank and never hidden, and its lowercase name is none of the names the run holds, so a run that adds each name it claims never writes two files of one name ([#2660](https://github.com/opentidehq/opentide/issues/2660), the bug of [#2599](https://github.com/opentidehq/opentide/issues/2599)) |
| `opentide-connectors` | `extract::defender::pick` | `one_per_uuid`: one position kept per uuid (the first copy deploy addresses, else the first), ascending, and every other position left out once, ascending, with the kept one of its uuid; every position is kept or left out, never both ([#2660](https://github.com/opentidehq/opentide/issues/2660)) |
| `opentide-connectors` | `path` | `seg`, the one encoder of a name or id written into a request's path, for every connector (Elastic, Splunk, CrowdStrike, Datadog, Exabeam, Sysdig, Carbon Black, MISP, Sentinel, the vulnerability feeds), against a model of how a URL's path is read (the path ends at `?` or `#` and splits at `/` and `\`; a `.` or `..` segment, written `%2e` too, is dropped or pops the one before). For every text: the segment is ASCII with no `/`, `?`, `#` or `\`, percent-decodes to the text, is never `.` or `..`, and unless the text is `.` or `..` (which no segment can carry: they are written `%2E` and `%2E%2E`, and the transport refuses them) appending it to a path adds exactly one segment, itself, with the dot segments applied or not ([#2662](https://github.com/opentidehq/opentide/issues/2662), [#2602](https://github.com/opentidehq/opentide/issues/2602)). `opentide-compile`'s `PATH_SEGMENT`, which builds its own dry-run paths, is held equal to it by a test, not by a proof |
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `vstd::slice::slice_to_vec` (`#[verifier::external_body]` in `vstd`) | `mask_bytes` starts from a copy of its input; the copy's contents are `vstd`'s stated behaviour | the pinned `vstd` |
| `str::to_lowercase` is a function of the text | `unique_stem` compares names as `to_lowercase` writes them; the proof uses only that one text has one lowercase, which `extract::stem::lowercase` (`#[verifier::external_body]`, a call of `to_lowercase`) states as `fold`; the case mappings themselves are not restated | `crates/opentide-connectors/src/extract/stem.rs` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |

No `assume`, `admit`, `#[verifier::external_body]` or `assume_specification` is in a merged proof.
A proof that needs one adds its row here, with its reason, in the same pull request.
