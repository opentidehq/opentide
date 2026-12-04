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
| `opentide-lsp` | `frame` | The bytes of one `Content-Length` frame. `read_raw`, for every input stream: on `Ok` the bytes returned are exactly the prefix `scan` names and the stream is left at the first byte after it, never reading into the next frame (a body is read in requests of at most the bytes it still lacks); a body the stream ends before is an `Err`; the only up-front reservation is `body_reserve(size) = min(size, 1 MiB)`, and the vector otherwise grows only by bytes read (a header naming 4 GiB reserves 1 MiB, [#843](https://github.com/opentidehq/opentide/issues/843)). `header_line` classifies every line of every input by `line_kind` and cannot panic (`Content-Length` in any case, `usize::from_str`'s grammar, `: `, the blank line). `lemma_frames_round_trip`: frames written back to back (`frame_of`, what `lsp-server` writes) read back as the same bodies, in order, and then end ([#2631](https://github.com/opentidehq/opentide/issues/2631)) |
| `opentide-lsp` | `edit` | `apply_changes`, the kernel of `didChange`: the buffer after any sequence of range edits is `apply_all`, the left fold of the splice of each range over the editor's text, where a position reads as a char index by `position_index` (UTF-16 columns, clamped to the line, a line past the end is the end). The edit counts chars and builds the new text char by char, so no offset can fall off a char boundary and nothing slices bytes ([#2634](https://github.com/opentidehq/opentide/issues/2634)) |
| `opentide-lsp` | `fixes` | `select_disjoint`, fix all: the kept edits are indices into the suggestions, each valid and at most once (an edit is a diagnostic's own), sorted by start and pairwise disjoint, for any input order; `narrowed`, `suggestion_range`'s arithmetic: the range starts where the diagnostic starts, ends no later than it, and is on its first line unless it is the diagnostic's range itself ([#2665](https://github.com/opentidehq/opentide/issues/2665)) |
| `opentide-core` | `mask` | Masking known secrets out of text, for every text and every list of secrets (the one kernel under the command line's redactor and `share`, the connectors' answers and the cassettes). `mask_pass`: every byte covered by an occurrence of any secret, overlapping occurrences included, is in a run the mask replaces, and every other byte is copied in place (`render` of the runs: sorted, disjoint, each holding a whole occurrence). `scrub`: when every secret is longer than the mask, the passes repeat until no secret occurs in the result (a secret holding a mask character included), masking text that holds none gives the text back (idempotent), and it ends. `mask_words`: an identifier is replaced only as a whole word (no word character before or after), `prod` never eats `production` ([#2632](https://github.com/opentidehq/opentide/issues/2632)). Whether a character is a word character is read from the two tables the caller builds, and is not proved |
| `opentide-cli` | `render::fit` | The job-summary cut: the text itself exactly when it fits; otherwise at most `limit` bytes once the limit holds the note and its newline, the first `kept` whole lines, one `</details>` for each `<details>` they leave open (any depth), the note; as many lines as fit ([#2666](https://github.com/opentidehq/opentide/issues/2666)) |
| `opentide-cli` | `commands::result`, `envelope` | `ExitCode::from_code(e.code()) == Some(e)` for every variant and `None` for any other number; `of_service` never turns a non-zero code into 0; a result that fails or exits non-zero carries a `failure` (`has_failure`) and one with no `error` of its own gets one (`needs_error`); the fields after the command's own keys are `trailer`'s, in the documented order, and `Outcome::document` writes them in that order and no other. Not proved, and not true: `ok` is not `exit == 0`: three snapshots pin `ok: true` with exit 2 (status `issues`, `skipped`), so `ok` is the run not having failed ([#2633](https://github.com/opentidehq/opentide/issues/2633)) |
| `opentide-cli` | `mcp::line` | `terminate`: the line reader of the MCP loop adds a final newline and nothing else, so for every line `read_until` returns the pipe gets one newline-terminated message, never split, never merged ([#2631](https://github.com/opentidehq/opentide/issues/2631)) |
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |
| `std::io::Error` and the stream `Input` are opaque to the proof | the kernel passes an error on and reads bytes through two methods; the proof never looks inside | `#[verifier::external_type_specification]` in `crates/opentide-lsp/src/frame.rs` |
| `Input::read_line` appends the bytes of the next line (through the first `\n`, else to the end of input) and leaves the rest; `Input::read_chunk` appends at most `max` of the next bytes and consumes exactly those, zero only at the end of input | what `BufRead::read_until` and `fill_buf`/`consume` document; a narrow `#[verifier::external_body]` adapter, the one place the frame proof meets I/O. An `Err` says nothing about the stream: the session ends | `crates/opentide-lsp/src/frame.rs` |
| `utf8_valid` is `vstd::utf8::valid_utf8` | std's `from_utf8` accepts exactly the well-formed UTF-8 the Unicode standard defines, which vstd's spec transcribes; `external_body` | `crates/opentide-lsp/src/frame.rs` |
| `BufRead::read_until` returns the bytes through the first `\n`, or to the end of input | the hypothesis of `mcp::line::terminate`'s contract: a line holds no newline but its last byte | std's documentation of `read_until`, used in `crates/opentide-cli/src/mcp/mod.rs` |
| `Vec`'s growth is amortised | the frame's memory is its length (proved at most the bytes read) times std's constant growth factor, plus the reservation (proved at most 1 MiB); capacity is not in vstd's `Vec` spec | `crates/opentide-lsp/src/frame.rs` |

No `assume` or `admit` is in a merged proof, and no `#[verifier::external_body]` or
`assume_specification` outside the rows above. A proof that needs one adds its row here, with its reason, in the same pull request.
