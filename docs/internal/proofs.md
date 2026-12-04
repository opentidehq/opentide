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
| `opentide-spec` | the crate | Ghost specs the other proofs share: UTF-8 and UTF-16 lengths of a `Seq<char>` (additive over concatenation, monotonic over prefixes, one to four bytes and one or two units a char), splices and their undo, sorted disjoint spans from their neighbours; `lemma_char_end`, that the character starting at a char boundary of valid UTF-8 ends `lead_width` of its first byte later, inside the bytes and on a char boundary; `comment_end`, where Elasticsearch's lexer ends a nested block comment: the rule `'/*' (BLOCK_COMMENT \| .)*? '*/'` read as ANTLR reads it (readings in order of preference, the first to close dropping those below it, the ones above reading on for a longer comment), with no bound on the depth, the readings or the work. Not a count of `/*` and `*/`: `/* x /* y */ b` closes at its `*/` |
| `opentide-core` | `datasets` | `glob_matches` is the reference match `wild` (a star matches any run of bytes, every other byte itself) of the pattern's bytes, and `texts_match`, the one-pass matcher it and ES\|QL share (the first text a prefix, each middle text found leftmost, the last a suffix), is `wild` of the texts joined by stars: one search per text, each in what the last left ([#2635](https://github.com/opentidehq/opentide/issues/2635)) |
| `opentide-esql` | `columns` | `Pattern::matches` is `wild` of the pattern's tokens (a text's UTF-8 bytes, a quoted `*` among them, and a star), through `texts_match`; `rank` is 1 for the lone `*` alone, 3 for a single text, 2 otherwise (`**` included), as Elasticsearch's `ExpressionBuilder` reads only the text `*` as the star ([#2635](https://github.com/opentidehq/opentide/issues/2635)) |
| `opentide-esql` | `lexer` | `block_comment` (the nested-comment scanner, its 64-reading cap and its budget): `Some(e)` ends on a `*/` after the opener, `None` only when no `*/` follows it; when it says its end is Elasticsearch's (no reading dropped by the cap, none `u16::MAX` deep, the budget not run out), the end is `comment_end`'s, and otherwise it says so (the end is then the first `*/`'s); each byte costs the budget one unit per reading, and the budget never grows ([#2667](https://github.com/opentidehq/opentide/issues/2667)) |
| `opentide-esql` | `check` | The `"…"` string kernels, over the bytes and the reference readings `first_bad` (the validator's), `strict` (the value), `lenient` and `doubled` (the quick fix): `bad_escape` is `first_bad`, `body_value` is `strict` (`None` exactly when it is), `doubled_escapes` is `doubled`. For a body the lexer accepts (every `\` takes a byte), the value fails exactly when the token has an invalid escape (`lemma_agree`); the quick fix changes nothing in a valid token (`lemma_fix_keeps`), and the fixed token's value is the lenient reading (`lemma_fix_lenient`); the value and the fix of UTF-8 are UTF-8, so the conversion back to a `String` never fails. `escaped_end`, where the diagnostic's span ends, reads the escaped character's width from its lead byte and ends on a char boundary of the token, past the character's first byte ([#2670](https://github.com/opentidehq/opentide/issues/2670)) |
| `opentide-eql` | `lexer` | `es_comment_end`, the one fuelled scanner the lexer and `lexical::prepare` share: `Some(e)` ends on a `*/` after the opener, `None` only when no `*/` follows (the plain reading is never dropped: it holds every `*` just seen, and a `*/` would close it); when it says its end is Elasticsearch's (the fuel not run out, no path `u32::MAX` deep, at most 96 paths), the end is `comment_end`'s, and otherwise it says so (the end is then the first `*/`'s); each character costs the fuel its states take, and the fuel never grows ([#2667](https://github.com/opentidehq/opentide/issues/2667)) |
| `opentide-eql` | `builder` | `bad_escape`, the reading of a `"…"` token's escapes that `check_string` reports from and `regex::string_value` refuses a value on: the reference `first_bad` (a `\` takes one of `b t n f r " ' \`, or `u{h}` with 2 to 8 hex digits up to the first `}` that name a Unicode character), with the `\` of the first invalid escape and, for a `\u{h}` that names none, its `}`. `escaped_end` ends the diagnostic's span on a char boundary of the token, past the whole escaped character (`lemma_char_end`); `unicode_escape`, which `string_value` decodes a `\u{h}` with, is `Some` exactly for the escapes `first_bad` accepts, with the character whose value is `h` read as hex (the range check is proved; `char::from_u32` is the trusted `char_of`) ([#2670](https://github.com/opentidehq/opentide/issues/2670)) |
| `opentide-eql` | `highlight` | The depth pre-scan as a left fold over the visible tokens' classes (`scanned`), streamed: `DepthScan` reads the tokens of the analysis's one walk (ADR 0014 §5a), and `finish` returns the first token where depth plus run passes `MAX_EXPRESSION_DEPTH`, or `None` when none does. `feed` checks each token as it comes (after the one before it, not empty, inside the source, a `(` or prefix starting on a `(`, `n`, `-` or `+` byte) and stops the scan, reporting nothing, at one that fails; so the conditions of `lemma_bound_cuts_nothing` are proved of every token read, not assumed of the lexer and rowan: depth plus run is at most the source's count of those bytes, and a scan `within_bound` settles before any token (the cheap count) cuts nothing the full scan finds ([#2669](https://github.com/opentidehq/opentide/issues/2669)) |
| `opentide-kql` | `check` | `scope_walk`, the tables' scopes over an abstract walk (node depths, and which function definitions open a layer): `Some` exactly when the depths are a preorder (each node at most one level below the one before; this replaces the `debug_assert`), and then `ScopeWalk::parent` is each node's true parent (an ancestor one level up), `functions_over` exactly the ancestors that open a layer (so a name binds when it is a `let` or a tabular parameter of an enclosing function, as the copy-per-scope reading did, #1424), and `unions_to_read` strictly increasing and exactly the `union` parents of table references (each `union`'s options read at most once, #2402). The walk keeps two lists (each node's parent and scope; each layer's layer below and function) and finds a parent up the parents from the node before it, over a ghost path, one level a step. A type invariant holds these of every `ScopeWalk`. On depths that are not a preorder `scope_walk` returns `None` and `tables` checks no table: defined behaviour, no panic. What it needs of the walk is only that the node depths `walk_once` hands out, in order, are a `preorder` (the first 0, each at most one more than the one before). [#2678](https://github.com/opentidehq/opentide/pull/2678) proves that `walk_once` hands out `opentide_parse::walk::preorder(shape(root), path(root), 0)`, and that sequence's node depths are one (tokens are leaves, so dropping them keeps it); the lemma that joins the two waits for #2678 to merge ([#2671](https://github.com/opentidehq/opentide/issues/2671)) |

KQL has no part of #2670 to prove: it has no escape validator to agree with a decoder. Its lexer
takes every `\x` in a plain string (a `\` before a line end ends the token, the parser's error),
so no diagnostic reports an escape or computes a span from one; `string_token_value` is total (each
`\x` is `x`, or a control character for `n`, `t`, `r`) and `unquote_name` reads quoted identifiers,
which take no escapes. The two read different inputs, and neither can refuse what the other accepts.

## The trusted base

A proof shows the code meets its contract **given** what is listed here. Anything not on this list
that a proof relies on is a review finding.

| Trusted | Why | Where |
|---------|-----|-------|
| Verus (`rust_verify`, `verus_builtin_macros`) and the Rust compiler it drives | the verifier itself: it translates the code to the solver's logic, and erases ghost code from the build | the release in `xtask/verus.toml` |
| Z3 4.16.0 | the solver that discharges each obligation | bundled in the release zip |
| `vstd`'s specifications of the standard library, and its proved lemmas | what `u64` shifts, `[T; N]` indexing and `Seq` mean in a proof | the pinned `vstd` |
| `memchr::memmem::find` returns the leftmost occurrence of the needle (`Some(0)` for an empty one), or `None` when there is none | the glob matchers' substring search: a verified search of our own would be quadratic on a long text, and the issue holds the matchers to linear time, which memchr documents (`O(needle + haystack)`); the match is proved given this | `#[verifier::external_body]` on `find` in `crates/opentide-core/src/datasets.rs` |
| `String::from_utf8` returns the string the bytes encode when they are UTF-8 (`decode_utf8`), and an error otherwise | the ES\|QL string kernels work on bytes and give back a `String`; vstd specifies no conversion from bytes but the `unsafe` `from_utf8_unchecked`, which the workspace forbids. The kernels prove their bytes UTF-8, so the conversion never fails | `#[verifier::external_body]` on `utf8` in `crates/opentide-esql/src/check/mod.rs` |
| `char::from_u32(v)` is the character whose value is `v` for a Unicode scalar value `v` (below `D800`, or `E000` to `10FFFF`) | EQL's `\u{h}` decoding: vstd has no specification of `char::from_u32`. The adapter is called only after the verified range check, and claims only `c as u32 == v` | `#[verifier::external_body]` on `char_of` in `crates/opentide-eql/src/builder.rs` |
| `rowan::SyntaxKind` is `pub struct SyntaxKind(pub u16)` | `TokenSet` reads the kind through its public field; Verus checks the declaration matches rowan's | `#[verifier::external_type_specification]` in `crates/opentide-parse/src/token_set.rs` |

No `assume`, `admit` or `assume_specification` is in a merged proof, and the three
`#[verifier::external_body]`s are the `memchr`, `String::from_utf8` and `char::from_u32` rows above. A proof that needs one adds its row here, with its
reason, in the same pull request.
