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
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours |
| `opentide-spec` | the crate (edits) | Ghost specs for edits applied right to left: `descending_apart` (touching spans are not overlapping), `applied` (one by one) equals `cut_from` (all at once, the gaps between the edits and each insert in its place), the length of the cut, and every element outside every edit kept in order at its place moved by the growth of the edits before it ([#2619](https://github.com/opentidehq/opentide/issues/2619)) |
| `opentide-workspace` | `fix` | `--fix`'s splice: `Splicer` keeps the file's text as the original with the kept edits applied one by one (`applied`); an edit is kept only when it ends at or before where the last kept one starts, so kept edits are pairwise apart (touching ones are not overlapping); the text is the original cut at all of them at once, and every byte outside them is in it, in order ([#2619](https://github.com/opentidehq/opentide/issues/2619)). The YAML re-parse checks stay runtime guards |
| `opentide-workspace` | `paths` | `Needle::is`'s answers from the text of two `Path`s (`fast_answer`), against the component model of Unix `Path` equality: the same text answers `true` (the components are the same), and an `other` whose text ends plainly (not with `/`, `\` or `.`) without ending with the needle's last component answers `false` (the components differ) ([#2621](https://github.com/opentidehq/opentide/issues/2621)); every other pair is compared by `Path`'s own `==`. Windows spellings (`\` separators, prefixes) are not in the model |
| `opentide-workspace` | `fs` | `normalise`'s fold over the components (`kept_components`): no `.` or `..` is kept, a `..` drops the last name and nothing else, indexes kept once and in order, and normalising what it kept keeps every component ([#2621](https://github.com/opentidehq/opentide/issues/2621)) |
| `opentide-workspace` | `state::shard` | A shard's bindings as an association list over chars: `find_binding` is the first `(platform, tenant)` match; `set_binding` makes the lookup of that pair the id written and changes no other lookup or listed platform; `remove_binding` returns the id, drops that one entry, leaves every other lookup as it was and drops the platform exactly when no other tenant is left (given each platform and tenant is listed once); the shard's file name is its canonical UUID and `.json` and dropping the suffix gives the UUID back; `load` after `render` gives back the platforms of a shard none of whose platforms is empty, over the model ([#2628](https://github.com/opentidehq/opentide/issues/2628)) |
| `opentide-workspace` | `index`, `workspace` | The index is a fold over the parses in discovery order (`assembled`, with the parses abstract; `ingestion_order` is the order `assemble` ingests in); `files_to_read` is exactly the listed files a refresh cannot keep (not cached, or named by a change), once each, in order; an invalidation builds the index of a full load when every parse it keeps is still what reading its file gives (`lemma_invalidate_is_full_load`) ([#2630](https://github.com/opentidehq/opentide/issues/2630)) |
| `opentide-workspace` | `lint::stems` | Over chars: `slugify` is `[a-z0-9]+(-[a-z0-9]+)*` or `object`, with a `_` before a Windows device name; a stem (`slugify` or `expected_stem`) never holds a forbidden or control character, never starts or ends with a space or dot, and is never a Windows device name; its length is at most `max(chars of the name, 6) + 1`; `split_object_name` returns the first of the four object suffixes the name ends with, and a stem that does not end with `.debug` (never one of these) plus any suffix splits back into both ([#2651](https://github.com/opentidehq/opentide/issues/2651)) |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |
| `Path` equality, `Path::file_name` and `PathBuf::push`/`pop` on Unix are the component model of `paths.rs` and `fs.rs` | std's `Path` is outside Verus: `fast_answer`'s precondition is `file_name` of the needle (the one place a proof leans on std), and `normalise`'s kernel is the model of `push`/`pop` as list operations (a `..` never pops a root or prefix). `a_needle_agrees_with_path_equality*` and `normalise_is_what_it_was_and_idempotent` cross-check the model on every platform's CI; the Windows spellings are not proved | `crates/opentide-workspace/src/paths.rs`, `src/fs.rs` |
| `IndexMap` keys are unique, and `serde_json` prints and reads back what `render` builds | `remove_binding` requires each platform and tenant listed once, which an `IndexMap` guarantees by construction; the text between `render` and `load` is `serde_json`'s, so `load` after `render` is proved over the model | `crates/opentide-workspace/src/state/shard.rs` |
| `char::is_whitespace` and `to_ascii_uppercase` are Unicode's `White_Space` and ASCII case | the stem kernels spell both out; `white_space_and_case_are_rusts` compares them with std for every `char` | `crates/opentide-workspace/src/lint/stems.rs` |
| What a refresh reads again is what the cache cannot keep: the changes name every file whose content changed | `lemma_invalidate_is_full_load` takes it as its hypothesis; `Workspace::stale` (paths, links) is not proved to name every changed file | `crates/opentide-workspace/src/workspace.rs`, `src/index.rs` |

No `assume`, `admit`, `#[verifier::external_body]` or `assume_specification` is in a merged proof.
A proof that needs one adds its row here, with its reason, in the same pull request.
