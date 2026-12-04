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
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours; of valid UTF-8, that the character starting at a char boundary ends `lead_width` of its first byte later, inside the bytes and on a char boundary (`lemma_char_end`), at or before any later boundary (`lemma_char_within`), and that an ASCII byte is a character of its own (`lemma_ascii_char`) |
| `opentide-cql` | `lexer` | The memo of the scans for a closing delimiter is sound: `string_end`, `comment_end`'s scan, `class_end` and `regex_body_end` each return exactly what the reference scan without a memo returns (`string_ref`, `comment_ref`, `class_ref`, `regex_ref`: recursive definitions over the source's bytes), for every memo whose facts are true of the source (`memo_ok`: no `*/` after `block`, no string from a `"` at or after `string` closes, no class from a `[` in `class` closes), and leave a memo whose facts are true; `Memo::NONE` is one. A failed scan's fact holds of every later start because the scan from there reads the same bytes (`lemma_string_fails_on`, `lemma_class_fails_on`). Every end they return is after the start, inside the source and on a char boundary. The driver itself, and so the linear bound and the tiling of the whole lexer, are not in the proof ([#2639](https://github.com/opentidehq/opentide/issues/2639)) |
| `opentide-datadog` | `template` | `tokens`, the lexer of a rule's `message`: for every text it ends (each pass of the scan moves past the `{{` it found), and its tokens are sorted, disjoint (`sorted_disjoint`), non-empty, and start and end on char boundaries inside the text; a brace token that opens a tag starts at a `{{` after an even run of backslashes (`opens_tag`), so an odd run (`\{{x}}`) opens no tag. Proved over the text's bytes, with the characters read through `str::chars`; the catalogue lookups and `char::is_alphanumeric` are uninterpreted: the contract holds whatever they answer ([#2645](https://github.com/opentidehq/opentide/issues/2645)) |
| `opentide-exabeam` | `check` | `re2_rewrite`'s kernel, `rewrite`, over the pattern's characters: no pattern panics it (every index stays inside the pattern, every count fits, and each step moves the cursor forward, a character at a time, so always onto a char boundary of the text), and `repetition_at` ends after the brace it started on, inside the pattern. When RE2 takes the pattern, the output is the pattern rewritten piece by piece (`rewrites`): every character is kept, as itself, after a backslash (`\[`, `\{`, `\]`) or as `\x{its code point}`, but for the syntax that names no character of its own: `\Q` and `\E` (dropped), an octal escape (written as `\x{}` of the code point it names) and a named group's `(?<` or `(?P<` (written `(?P<n_`). The class of a POSIX name is uninterpreted: the contract holds whatever it answers ([#2647](https://github.com/opentidehq/opentide/issues/2647)) |
| `opentide-spl` | `scan` | `skip_hidden`, and the scans of hidden text it calls (`skip_comment`, `end_quoted`, `end_of_macro`): for every text and bounds none panics (an `end` past the text is read as its end), `skip_hidden` skips only from a quote or a backtick (`opens_hidden`), and every skip ends after where it started and no further than `end`. `bracket_pairs`, `top_level` and `Plan::walk` are not in the proof: they take the hidden-text rule as a function pointer, which Verus does not support ([#2668](https://github.com/opentidehq/opentide/issues/2668)) |

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `char::is_alphanumeric` returns, and does not panic | the Datadog message lexer's word characters: vstd specifies no `char::is_alphanumeric`. The adapter claims nothing of the answer, and the proof holds for any | `#[verifier::external_body]` on `is_alphanumeric` in `crates/opentide-datadog/src/template.rs` |
| The template-variable catalogue's lookups return, and do not panic | `is_conditional` and `is_helper` pick a token's class from the catalogue (`data/catalogs/datadog/template_variables.toml`); they claim nothing of the answer, and the proof holds for any | `#[verifier::external_body]` on `is_conditional` and `is_helper` in `crates/opentide-datadog/src/template.rs` |
| RE2's POSIX class names are looked up, and the lookup returns without panicking | `is_posix_class` compares a `[:name:]` with `POSIX_CLASSES` through `str::chars`, which vstd cannot read; it claims nothing of the answer, and the proof holds for any | `#[verifier::external_body]` on `is_posix_class` in `crates/opentide-exabeam/src/check.rs` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |

No `assume`, `admit` or `assume_specification` is in a merged proof (the workspace forbids
`unsafe_code`, and an `assume_specification` expands to an `unsafe` declaration, so a trusted
edge is an `#[verifier::external_body]` adapter), and every `#[verifier::external_body]` is a
row above. A proof that needs one adds its row here, with its reason, in the same pull request.
