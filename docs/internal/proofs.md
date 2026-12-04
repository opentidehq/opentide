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
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours; a text's UTF-8 bytes (`vstd::utf8::encode_utf8`) tied to its chars: the chars a byte offset covers (`chars_within`), char boundaries (`char_boundary`; an ASCII byte is a whole char), and the (line, UTF-16 column) after a text (`pos_of`), the reference scan of positions |
| `opentide-core` | `yara` | `escape_string` writes each character's escape in order; the result is a well-formed YARA string body (no raw ASCII control character, no `"` or `\` outside an escape) that YARA reads back as the text without its `\r` ([#2606](https://github.com/opentidehq/opentide/issues/2606)) |
| `opentide-core` | `text` | `hex` writes two lowercase digits a byte, high nibble first; `universal_newlines` is the text with each `\r\n` and lone `\r` as `\n`, and borrows exactly when the text has no `\r`; `with_newlines_of` writes each `\n` of the text not already after a `\r` as `\r\n` when the original has a CRLF, and leaves it as written otherwise; `fill` replaces each closed `{name}` whose name `values` gives with its value and keeps every other character, an unknown or unclosed placeholder included ([#2606](https://github.com/opentidehq/opentide/issues/2606)) |
| `opentide-core` | `node::locate` | `split_lines` returns the lines of the text exactly as YAML breaks them (`yaml_lines`: each line ended by a `\r\n`, `\r` or `\n`, the next one starting just after that break, then the rest of the text when it is not empty), every range starting and ending on a char boundary; `one_line_cols` is `one_line_spec`: a non-empty span inside the line, from the start mark's column to the end mark's, without the YAML blanks the parser runs on over and, for a quoted scalar, without its quotes (`closing_quote` is `close_in`, and the quote it finds is in the text and is the quote); `last_dash` is the last `-` before a column ([#2612](https://github.com/opentidehq/opentide/issues/2612)) |
| `opentide-core` | `node` | `scalar_end` returns `end` or a char boundary after `start` just after a quote; `CharOffsets::byte` is the UTF-8 length of the chars before a mark's char index (the text's length past its end), always a char boundary, which opentide-compile's promotion reads spans through ([#2612](https://github.com/opentidehq/opentide/issues/2612)) |
| `opentide-core` | crate root (positions) | `offset_to_position`'s scan (`scan_position`) and the line table (`LineTable::position_of`, behind `LineIndex::position` and `with_line_index`) both return `pos_after` the chars an offset covers (`chars_within`); `position_to_offset`'s scan (`scan_offset`) and the table's `offset_of` (`LineIndex::offset`) both return `offset_at`, the reference scan, a char boundary; on every char boundary the two invert each other (`lemma_round_trip`); a line and a column are at most the text's chars and bytes, so they fit a `u32` for a text under 4 GiB (#843). The converters: `utf16_to_points` (opentide-analysis's `LineStarts`) is exactly the code points before a UTF-16 column, `char_offset` is a char boundary, `utf16_prefix` (opentide-lsp's `utf16_column`) is the UTF-16 length of a prefix, `nonempty_range` always marks at least one character, `end_on_last_line` (opentide-analysis's `span_end`) never moves an end before its start, and `CharLines::mark` (opentide-schema's `Positions::mark`) is the char count, line and code-point column of the offset floored to a char boundary. opentide-esql's line table is this one ([#2604](https://github.com/opentidehq/opentide/issues/2604)) |
| `opentide-core` | `tree::arena` | The YAML node arena (ADR 0019): `pack` then `pair` is the identity, and a record's kind, shared bit and written length never overlap in `meta` (`lemma_meta`, `lemma_share`, `by (bit_vector)`). `nodes_wf` (the issue's `Tree::wf`) is the type invariant of `Nodes`, which a `Tree` holds, and the `Writer`'s invariant through every `push_text`, `record`, `close`, `share`, `push_child` and `pop_child`: every id, child index and text offset fits a `u32`, every collection's children slice is in the children buffer, every string's and written text's range is in the text and on char boundaries, and every child id is lower than its collection's, so the alias DAG has no cycle and every walk ends. `children`'s `unwrap_or_default` fallback is unreachable, and `string`'s is gone (the slice is taken on proved boundaries); `close` returns `Overflow` for a `base` past the stack, where it panicked ([#2605](https://github.com/opentidehq/opentide/issues/2605)) |
| `opentide-core` | `ids` | Against plain specs of the reading rule (`digits`: white space trimmed as `str::trim` does, `urn:` and `uuid:` dropped as `str::replace` does, braces trimmed, hyphens dropped, then exactly 32 hex digits) and of the written forms (`shaped`, `canonical_text`): `canonical` is `canonical_of`, `is_hyphenated` and `is_canonical` are `shaped`, and `parse` holds the 16 bytes of the digits (`bytes_of`). A canonical form is its own canonical form (`lemma_canonical_idempotent`); `is_canonical(x)` holds exactly when `canonical(x) == Some(x)`; two spellings name the same UUID (the same digits, the same bytes) exactly when their canonical forms are equal (`lemma_same_uuid`). opentide-workspace's `canonical_uuid` is `canonical` ([#2623](https://github.com/opentidehq/opentide/issues/2623)) |
| `opentide-core` | `json` | A number keeps its class: `Json::from_u64` and `from_usize` (behind `From<u64>` and `From<usize>`, and the visitor's `visit_u64`) and `from_whole` (behind `From<&serde_json::Number>`) hold a whole number in its narrowest variant (`narrowest`: `UInt` only above `i64::MAX`), so one number is one value; `as_i64` and `as_u64` are `Some` exactly when the value is a whole number (`whole`) that fits, and then that number, whichever variant holds it; `number`, which `deserialize_any` visits by, is `Unsigned` for a whole number from 0, `Signed` for a negative one, `Float` for a finite float, and `Null` for NaN and the infinities. An object holds each key once: every object `Json` builds (both parsers' visitors, the TOML table reader, `FromIterator` and so `Json::object`, `from_node`, `From<&serde_json::Value>` and `From<[_; N]>`) goes through `Members`, whose `finish` is the members pushed, inserted in order (`inserted`): each key once, in the order it was first pushed (`first_keys`), with the value it was given last (`last_value`, `lemma_inserted`); a TOML table's sort keeps the keys unique (`lemma_permuted_unique`); `Json::get` is the value of the member with that key ([#2624](https://github.com/opentidehq/opentide/issues/2624)) |
| `opentide-core` | `node::integer` | The loader's integers: `core_integer` (behind `is_core_integer`) is exactly the core schema's integer grammar (`is_core_integer`: `0o[0-7]+`, `0x[0-9a-fA-F]+`, `[-+]?[0-9]+`), so `0x-A` and `0o+7` are not integers (`lemma_signed_radix_is_text`); `typed`, which decides an untagged plain scalar from saphyr's reading of it (`plain_value`), keeps an integer only for a core integer, refuses a core integer saphyr does not read as one (past 64 bits: never a rounded float or a string), makes other text saphyr reads as an integer or a string a string, and keeps saphyr's null, boolean and float. saphyr's event stream and its resolution of nulls, booleans and floats are outside the proof, and so is the builder's alias accounting and nesting ([#2611](https://github.com/opentidehq/opentide/issues/2611)) |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |
| `IndexMap` (indexmap 2.14.2, `Cargo.lock`) behaves as documented over the object's members | `Object` is `external_body`, its view (`Object::view`) the members in order; the adapters `new`, `with_capacity`, `count` (`len`), `put` (`insert`: an existing key keeps its place and takes the value, a new key is appended, keys stay unique), `member` (`get`), `member_at` (`get_index`, the iteration order, which `Serialize` writes by) and `sort_by_key` (`sort_unstable_keys`, a reordering) state `IndexMap`'s documented behaviour, and nothing about capacity or hashing | the `#[verifier::external_body]` adapters on `Object` in `crates/opentide-core/src/json.rs` |
| `f64::is_finite` is `is_finite_spec` | `vstd` defines `is_finite_spec` from the bits but gives the method no specification, and `forbid(unsafe_code)` rules out an `assume_specification`; a one-line `#[verifier::external_body]` wrapper states it. `Json`'s derived `Debug`, `Clone`, `PartialEq` and `Default` are outside the proof (`#[verifier::external_derive]`): no contract relies on them | `finite` in `crates/opentide-core/src/json.rs` |
| `Vec::shrink_to_fit` and `String::shrink_to_fit` keep the items, `String::reserve` keeps the text | `vstd` specifies neither, and `forbid(unsafe_code)` rules out an `assume_specification` (it declares an unsafe function); each is a one-line `#[verifier::external_body]` wrapper whose contract is only that the contents are unchanged (the capacity is not modelled) | `shrink`, `shrink_text`, `reserve_text` in `crates/opentide-core/src/tree/arena.rs` |

No `assume`, `admit`, `#[verifier::external_body]` or `assume_specification` is in a merged proof
except where a row above lists it. A proof that needs one adds its row here, with its reason, in the
same pull request.
