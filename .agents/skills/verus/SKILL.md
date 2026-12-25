---
name: verus
description: Formal verification of opentide's Rust with Verus - the two questions every new or changed function answers (should it be proved, can it be) and how a "no" is written, how a proof is written in place next to the code it proves (spec, proof and exec functions, requires/ensures, loop invariants, bit_vector and nonlinear_arith, assume_specification at the edges), how cargo xtask verify and the CI job run it, the scope gate (cargo xtask verify-scope), the trusted base, and what a review checks in a verified module. Use when writing or reviewing any Rust change that computes an offset, span, bound, count, ordering, routing decision or round trip, when touching a verified module, or when taking a proof issue from the Verus epic (#2587).
license: EUPL-1.2
metadata:
  author: opentidehq
---

# Verus: proofs next to the code

[Verus](https://github.com/verus-lang/verus) proves that Rust code meets a contract for **every**
input, not the inputs a test happened to try. opentide uses it for the code under its foundation:
where a wrong answer looks right (a span, an id, a payload, an exit code), and where an input a user,
tenant or network controls could make it panic, overflow or never end.

- **Epic:** [#2587](https://github.com/opentidehq/opentide/issues/2587). Each proof is a sub-issue
  with its contract, its sketch and its wave; the bugs found while writing the contracts are
  sub-issues too.
- **Set-up:** [#2588](https://github.com/opentidehq/opentide/issues/2588): the pinned Verus
  release (`xtask/verus.toml`), `cargo xtask verify`, CI's `verify` job, the shared ghost specs
  (the `opentide-spec` crate, below every other) and the first proof (`TokenSet`). What is proved and what it trusts:
  [`docs/internal/proofs.md`](../../../docs/internal/proofs.md).

## 1. Should it be proved, and can it be? Asked of every function

What can usefully be proved is proved. Each new or changed function that decides something answers
two questions, in this order, and [`review-checklist`](../review-checklist/SKILL.md) asks them of
every Rust change.

**1. Should it be proved?** Write in one sentence what must always be true of its result. If you can
write the sentence, and it does not repeat the code, the answer is yes. Try these before you say no:

| Promise | Example |
|---------|---------|
| It gives back what went in | `parse(display(v)) == v`; an escaped text reads back as itself |
| Nothing is lost, doubled or reordered | every selected rule is deployed or reported, once |
| It equals a plain reference | the fast scan ends where the slow one does |
| It stays inside | `end <= len` on a char boundary; at most `c * n` steps |
| It happens only after | a rule is created only after a whole listing without it |
| It says so exactly when | the message "never closed" is given if and only if nothing closes it (the wording stays free) |
| Every step keeps it | whatever saved states run, merge and close, one rule has one id |
| It never panics and always ends | any code that reads a user's, a tenant's or a vendor's text, when nothing more exact can be said of its result |

How cheap a failure is, and whether tests cover the function, are no reason for a no. In 276 fixes
of December 2026 the tests had run the changed code every time.

**2. Can it be proved?** Yes, unless one of four causes holds:

| Cause | Holds when | Does not hold when |
|-------|------------|--------------------|
| `no-promise` | the sentence of question 1 cannot be written: a suggestion's quality, a layout, a wording | the result has one exact part (its order, its length, what it leaves out): prove that part |
| `vendor` | the rule is the vendor's and nothing here says it: which fields Splunk accepts, how Sentinel types a call. Its oracle and the corpus hold it | the function applies a table of the vendor's: that every row is applied, once, in order, is ours |
| `library` | the work happens inside a crate Verus cannot read, and nothing is decided before or after: `regex`, `serde`, `toml_edit`, `ratatui` | the call can be cut out: decide in a plain function, and call the library beside it |
| `no-decision` | nothing is chosen or computed: a list of names, a builder, calls in a row whose order means nothing | the order of the calls matters: write to disk, then report |

These are no causes:

- **"It is async."** The pinned Verus proves an `async fn` with `.await`, though its guide says
  otherwise.
- **"It uses the network", or the disk, the clock or a syntax tree.** The edge is trusted
  (`external_body`), with a ghost log of what was sent and what came back. What the function sends,
  and in which order, is proved against that log. What the vendor does with it is not.
- **"It uses closures, iterators, `HashMap` or a sort."** Verus takes them.
- **"It would take long."** Then the issue says so: `pending`.

What Verus does not take today: a `match` on string literals (compare with `==`), `&dyn Fn`, a
contract on an `async fn` of a trait, the text `format!` writes.

**3. Write the answer.** Both yes: prove it now, with its contract. Not now: name the open issue that
will. No: say which cause holds and why it holds here, on a line of its own above the function.

```rust
#[verus_spec(r => ensures r <= text@.len())]
fn proved(text: &str) -> usize { .. }

// unproved(pending #5277)
async fn create_after_listing(..) { .. }

// unproved(vendor): Splunk alone decides which arguments a macro takes; the
// recorded answers in tests/oracle hold this table
fn takes_arguments(name: &str) -> bool { .. }
```

A reason names the thing: which vendor, which library, what about the result cannot be said. "Too
complex", "covered by tests" and the cause in other words are not reasons.

**4. A second reader tests each new no.** The review gives an agent of its own the function and the
reason, without the author's arguments, and it tries to write the promise. If it can, the answer was
wrong. `cargo xtask verify-scope --base origin/development` lists what to give it. An issue named by
`pending` is read too: it has to say what will be proved.

### The check

`cargo xtask verify-scope --base origin/development` names every function your change adds or edits
that does not answer. A function that only moved is not asked, nor is one with nothing to decide: one
step, with no branch, loop, closure, comparison, arithmetic, cast or index. Generated code and tests
are not asked either, nor is a crate no user runs (`shipped = false` in `xtask/verus.toml`).

- **Proved** means a contract with an `ensures` or a `returns`, or the trait's for a trait's method.
  A function Verus reads with no contract never panics and ends. If nothing more can be said of it,
  add `// unproved(no-promise): <why>`.
- **A trusted function** (`external_body`) is not proved. It says why like any other, and has its row
  in [`docs/internal/proofs.md`](../../../docs/internal/proofs.md).
- **The number of "no" is budgeted.** `[functions.no]` in `xtask/verus.toml` has each crate's number,
  and the two are equal. Raise it by hand in the pull request that adds the reason;
  `--update-baseline` lowers it.
- **`pending` names an open issue.** With `--issues` the command asks GitHub.
- **`--by-crate`** prints where each crate is, **`--unanswered <crate>`** the functions still to
  answer there.
- **`[functions] enforce`** says whether this fails the run. Until opentide 1.6.0 has shipped it is
  `false`: the command prints what it finds. Answer for your functions all the same.

The gate also asks each crate and file (#4115), until every function has answered (#5286). A crate is
in `[crates] verified`, or has an `unverified` entry with a reason. A file of a verified crate holds
a proof, or each of its functions answers, or it has an older line in its first doc comment:

```rust
//! Verus: proved in #2610
//! Verus: pending #4119
//! Verus: out of scope (rule 5): mirrors libsinsp's table, which moves with the vendor
```

Do not write a new `out of scope` line: answer above the functions. The rules it names were 1 no
exact spec, 2 a failure that is cheap or loud, 3 an input space tests cover, 4 out of Verus's reach,
5 a vendor's rule. Rules 2 and 3 are no reason any more, and async code is not out of reach (4), so
such a line does not answer for a function you change. `[modules] baseline` has the files that
predate the gate. It only shrinks.

**When a change touches a verified module,** its proof still passes (`cargo xtask verify`), and a
contract it changes is reviewed as an API change: a wrong contract proves the wrong thing.

### Shared kernels

**Before you prove a scanner, escaper, line splitter, masker or framer, use its shared kernel or
extend it** (epic #2902). A second proof of the same loop is a second thing to keep true, and the
copies drifted apart before they were removed. Find the kernel here; if the language needs a
different rule, add a parameter or a variant to the kernel's rule type and prove it once, so every
user gains it; never write a copy beside it.

| Kernel | Where | What it gives a caller |
|--------|-------|------------------------|
| Quoted-string scan | `opentide_parse::{quote_end, quoted_body, QuoteRule, Skip}` (re-exported; the `quote` module itself is private) | the scan equals the plain reference scan whatever the memo holds, the end is after the closing delimiter, and the reads are paid (two per token byte) |
| Lexeme tiling gate | `opentide_parse::tile` | the lexemes of a lexer cut by hand (no logos, so no `lex_tokens`) come back as they are when they tile their source (`tiled`) and as the source in one error lexeme when they do not, so `Input::new`'s precondition is proved at the verified `input` that calls it (`opentide-sigma`'s `lexer::input`); a flaw in the scans is then a failing test, never a tree that misses bytes |
| Escape table | `opentide_core::escape` (`Escapes`, `write`, `read`) | `read(write(s)) == s` and no escaped character left bare, for a writer that puts user text inside quotes; and its converse, `lemma_written_read` (`write(read(r)) == r`: a reader that accepts a text accepts only the writer's output, so the writer is injective); a language proves its table well formed and its reader equal to `read` on text with nothing bare (drift's `drift::path` also gives its table to the kernel from a ghost `Escapes` over the same const, `key_table`) |
| RE2 reader | `opentide_core::re2` (`rewrite` and `check` with `Dialect::{EXABEAM, YARAL}`, `strict::read` with `Scripts`, `Fault`, `Refusal`) | one proved reader of RE2 syntax for Exabeam, YARA-L and Sigma: no panic on any pattern, every literal character kept (`rewrites`), one pass over the characters. `strict::read` (Sigma) also ensures `Ok ==> products_ok(chars) && balanced(chars)`: every counted repetition, its count multiplied into those of the repetitions it nests in, is at most `MAX_REPEAT` (1000; RE2's `RepetitionWalker`; `product` never overflows), every group and class is closed and no `)` is stray, so a pattern that is not is refused. The specs are what `scan` finds, a second reader of the pattern as a spec that `read` is tied to step by step; the theorem is an implication (where `read` refuses for another reason the twin's answer is unused), not an equivalence with RE2. `rewrite` (Exabeam, YARA-L) proves neither: both dialects refuse a count over 1000 on its own, and `check` adds the product of nested counts by running `strict::read` (`nested_counts`, #4148): reuse that proved check, never a second one. A reader that differs from RE2 in a detail adds a field to `Dialect` and proves it once; it does not copy the reader. |
| Secret masker | `opentide_core::mask` (`mask_secrets`, `mask_identifiers`, `scrub`) | every byte of every occurrence of a secret is masked, in one pass; a caller never writes its own redaction |
| Char-boundary cut | `opentide_core::text::cut` | exactly `text[start..end]` when both ends are boundaries; a caller states the precondition and a verified caller discharges it |
| Glob | `opentide_core::datasets` (`glob_matches`, `texts_match`) | the reference glob `wild` (a `*` is any run, every other byte itself), each middle text found leftmost by a galloping search, in work at most `6 × (pattern + text + 1)` (#2635, #4147); KQL's and ES\|QL's column patterns, dataset visibility and Sigma's selectors use it, never a `split('*')` of their own |
| Small text helpers | `opentide_core::text` (`hex`, `universal_newlines`, `with_newlines_of`, `fill`) | one proved copy each |
| YAML line splitter | `opentide_core::node::locate::split_lines` (crate-internal: export it in the PR that first needs it outside `opentide-core`) | the lines exactly as YAML breaks them, on char boundaries |
| Line iterator | `opentide_core::text::{lines, Lines}`, with the spec `line_break_len` (#2928) | the lines of a text, each ended by `\n`, `\r\n` or a lone `\r`, tile the text exactly; a splitter, a position table or a line-starts scan reads this one, never its own `split('\n')`. Its users (`LineTable`, `LineStarts`, YAML marks) move onto it in #2928's later PRs (in progress, e.g. #3310): until each lands, a new line splitter is a finding, not a copy to match |
| Content-Length framer | `opentide_lsp`'s private `frame` module (`read_raw`; export it in the PR that first needs it outside the crate) | the bytes of one frame, the stream left at the next |
| Text bound | `opentide_core::text_bound` (`fits`, `check_text`) | the 4 GiB bound decided once where text enters |
| YAML scalars | `opentide_core::node::scalar` (`read`, `read_text`), on `span_map`'s `ScalarBuf` | the text is `scalar_value`'s, the reference written from YAML 1.2.2, and `None` exactly when it has none; every byte on its source byte. Never decode a scalar beside it: ask it with the node's marks and `Node::form` |
| Durations | `opentide_core::duration` (`duration_seconds`, `elastic_seconds`, `Iso8601::seconds`), with `opentide_connectors::deadline`'s nanosecond kernels (#2947) | a saturating fold of the parts, equal to the exact sum whenever it fits, refusing a value past the vendor's maximum rather than returning a saturated one; a vendor's duration text is read here and `Duration` is crossed only at the edge, in nanoseconds |
| Whole or a lower bound | `opentide_connectors::backtest::extent` (`Extent`, `Parts`) | a read in parts is whole exactly when every part was read and was whole (#4805); a backtester never joins `partial` and `truncated` flags of its own |
| Changing a compiled body | `opentide_connectors::deploy::body` (`set`, `unset`, `complete`) | every field not named keeps its value, and a field compiled is never overwritten from the tenant (#4804) |
| An order by need | `opentide_cli::commands::deploy_order` (`after_needs`) | every item exactly once, after each it needs, but for a cycle (#4804); never a depth-first walk of its own |
| Did a deploy fail | `opentide_cli::commands::deploy_send::verdict` (`run_failed`, `RowStatus`) | a completed run has no failed or unattempted row, no refused rule and no unusable tenant or platform (#4804); a flag set by hand is never the only evidence |
| Ids, paths, paging | `opentide_core::ids`, `opentide_compile::path::seg`, `opentide_connectors::paging` | thin wrappers over one proved reading: the precedent for a kernel every caller uses. A listing that ends on a total the vendor reports counts through `paging::Census` (#4792), never by its own `read >= total` |

A new kernel goes in the table in the pull request that lands it, with its theorem, and in
[`docs/internal/proofs.md`](../../../docs/internal/proofs.md)'s *What is proved*.

**A table of the vendor's, and what is ours in it.** Falco's `EventCodes` (libsinsp's
`ppm_event_codes` with macro resolution) says `unproved(vendor)`: the table is libsinsp's and moves
with it. Its `CodeSet`, the bit set it computes on, is proved.

## 2. Writing a proof in place

Proofs live in the crate and module that own the code, so the proof is of what ships, not of a copy.
Ghost code (`spec` and `proof` functions, `requires`, `ensures`, `invariant`, `decreases`) is erased
from a normal build; `cargo build`, the wasm targets and the wheel are unchanged.

The sketch below puts everything in one `verus!` block, the older form. **Exec code is written in
`verus_spec` style** (next subsection) and only the ghost items stay in `verus!`.

```rust
use vstd::prelude::*;

verus! {

/// A kind a set can hold: the bound is the type's invariant, not a panic.
pub struct TokenKind(u16);

impl TokenKind {
    #[verifier::type_invariant]
    spec fn fits(self) -> bool { self.0 < 512 }

    /// `None` for a kind no set holds: the caller decides, nothing panics.
    pub const fn new(kind: SyntaxKind) -> (r: Option<Self>)
        ensures (kind.0 < 512) == (r is Some), r is Some ==> r->Some_0@ == kind.0,
    { if kind.0 < 512 { Some(Self(kind.0)) } else { None } }
}

impl TokenSet {
    /// The kinds the set holds, one bit per kind in eight 64-bit words.
    pub closed spec fn view(self) -> ISet<u16> {
        ISet::new(|k: u16| k < 512 && bit(self.0[(k / 64) as int], (k % 64) as u64))
    }

    /// This set and `kind`: total, for every set and every `TokenKind`.
    pub const fn with(self, kind: TokenKind) -> (r: Self)
        ensures r@ == self@.insert(kind@),
    {
        proof { use_type_invariant(kind); }
        let mut words = self.0;
        words[(kind.0 / 64) as usize] |= 1 << (kind.0 % 64);
        // ... `lemma_set_bit`, a `by (bit_vector)` lemma, for each bit
        Self(words)
    }
}

} // verus!
```

- **State the spec first, as a plain `spec fn`** that a reviewer can read without the code: the
  reference scan, the recursive match, the left fold. Then prove the fast code equal to it.
- **Loops carry their invariant**, and every loop and recursion that could run long carries a
  `decreases`: that is the termination proof most of the found bugs lacked.
- **Arithmetic:** Verus checks overflow on every `+`, `*`, `-` and cast in exec code, so a proof is
  where `saturating_*` and `checked_*` earn their keep. Bit tricks go `by (bit_vector)`, products
  `by (nonlinear_arith)`.
- **Strings:** reason over `s@` (a `Seq<char>`) or the bytes, with the char-boundary and UTF-16
  lemmas of `opentide_spec` (#2588, a crate of ghost code below every other, so a parser's proof
  uses it without depending on `opentide-core`) rather than one module's own; a lemma two crates
  need goes there.
- **Cutting a `&str`:** `opentide_core::text::cut(text, start, end)`, with its char-boundary
  `requires`; a verified caller discharges it from the lexer's own bounds. vstd gives `&text[a..b]`
  no `ensures` for `str`; a proof that needs the slice's bytes uses `str::split_at` (as `cut` does),
  with `encode_utf8_valid_utf8` and `is_char_boundary_iff_not_is_continuation_byte`. `reveal_strlit`
  comes from the prelude, not `vstd::string`, and use `StringExecFns::append` for `push_str`.
- **Quoted strings:** a lexer's string scan is `opentide_parse::quote_end` under a `QuoteRule`
  (delimiter, backslash, libsinsp or YAML-doubled (`Escape::Doubled`, `''`) escape, stop bytes,
  bytes a backslash cannot take) through a
  `Skip` memo (#2910): equal to `quoted_ref`, the memo sound whatever it holds, its reads
  counted in the loop and `paid` with two per token byte (`Skip::decline`, `Skip::pass`,
  `quoted_body` over a slice for a bounded scan). Prove the language's own shape around it (triple quotes, a continuation);
  never write another copy of the scan or its memo lemma. A lexer under `Escape::Doubled` goes on
  where an unclosed scan stopped (`resume_at`), not after the delimiter: the failure of a
  pair-escaped scan says nothing of the delimiters inside it, so the memo records none.
- **Outside crates at the edge:** a proof that calls a standard-library function (`str::trim`,
  `char::from_u32`, `String::with_capacity`, `mem::replace`) calls **that function** and relies on
  one `assume_specification` for it, in `crates/opentide-spec/src/std_specs.rs`: the one module of
  the workspace that may hold one (ADR 0021: a normal build erases it, a proof run expands it to an
  `unsafe fn`, so `opentide-spec` alone copies the lint table with `unsafe_code = "deny"` and the
  module allows it under `cfg(verus_keep_ghost)`; `cargo xtask verify-scope` fails on an `allow`
  of the lint anywhere else). Never write a wrapper with
  `#[verifier::external_body]` around a std function in a crate: look in `std_specs.rs`, then in
  `vstd` (a function it specifies cannot be specified again), and add the specification there, with
  its row in `docs/internal/proofs.md`. State what the library documents and nothing more, and no
  `ensures` at all for an answer no proof reads (`char::is_alphanumeric`). Write it to the true
  behaviour: `u8::from_str_radix` accepts a leading `+`, which is exactly what made `/\x+F/` pass
  (#2592). A crate whose *behaviour* the proof models (`logos`, `rowan`, `regex`, `saphyr`, `url`,
  `indexmap`) stays a small adapter with `external_body` in the module that models it. Prefer a
  small exec function of your own with a full proof over either.
- **No `admit()`, no `assume(...)`, no `#[verifier::external_body]`** in a merged proof, except
  where `docs/internal/proofs.md` lists it with its reason (the trusted base).
- **State the converse when the issue is about losing data.** A one-way `ensures` ("only when ...")
  lets a function that drops every result verify (#3132's review): say what is kept, not only what
  is dropped.
- **A trusted edge must support a claim.** A reviewer deletes each `external_body` and re-verifies;
  one that no proved claim rests on goes (#3119's re-review).
- **A writer moved onto a shared kernel uses the kernel's theorem** through a per-language agreement
  lemma; it does not re-prove the round trip (#3117, #3154).
- **A test oracle that re-lexes a cut text** must not carry a memo of absolute offsets (the kernel's
  `Skip`) across the cut (#3118's review).
- **Keep the tests.** The unit and property tests stay: they cross-check the spec, which a proof
  cannot do for itself.
- **Fix the bug before the proof.** A contract that fails on today's code is a bug: file it, fix it
  with a regression test that fails without the fix ([`review-checklist`](../review-checklist/SKILL.md)),
  then prove. Fifteen of the epic's sub-issues were found this way.

### Exec code in `verus_spec` style (the house style)

`#[verus_spec]`, `#[verus_verify]`, `proof!` and `proof_decl!` come in through `vstd::prelude`. They
put the contract on ordinary Rust, and a normal build erases them, so rustfmt, clippy, rust-analyzer
and rustdoc see plain functions. New proofs use this style from the first line.

| Item | Where | How |
|------|-------|-----|
| `spec fn`, `proof fn`, lemmas, broadcast groups | a `verus! { }` block at the end of the module | ghost by nature |
| `#[verifier::type_invariant]`, `closed spec fn view` | the same block | they are spec functions; the struct itself stays plain under `#[verus_verify]` |
| `external_type_specification` | the same block, under `#[cfg(verus_keep_ghost)]` | as before |
| Exec functions, `impl` blocks, loops, `assert`, ghost locals | plain Rust | the attributes and macros below |

- **A function:** `#[verus_spec(r => requires ..., ensures ..., decreases ...)]` above a plain
  signature; the return value is named by the pattern before `=>`, the return type stays plain.
  `#[verus_verify]` goes on the struct, enum, const or `impl` that verified code uses, and
  `#[verus_verify(external_body)]` marks a trusted adapter (it gets its row in the trusted base).
- **A loop:** `#[cfg_attr(verus_keep_ghost, verus_spec(invariant ..., decreases ...))]` on the
  `while`, `loop` or `for`. The crate root of a crate with such a loop needs
  `#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]`. Why: an attribute on a loop is an
  attribute on an expression, which rustc accepts only behind `proc_macro_hygiene`; the `cfg_attr`
  turns the feature on for a Verus run alone, so the stable build never sees a feature gate or the
  loop's contract. Do **not** also name `stmt_expr_attributes`: Verus already enables it, and
  naming it again is an error.
- **Proof code:** `proof! { ... }` for a proof block and for an `assert` in exec code,
  `proof_decl! { let ghost x = ...; }` for a ghost local, `#[verus_spec(with Ghost(x))]` for a ghost
  argument (not on a trait, see below). A call with ghost arguments is a statement or the right side of a
  `let` (`proof_with! { Ghost(x) }` goes before it), so bind it first when it sits in a `match` or
  `if` condition (`let n = f(x); match n { .. }`); one after a `&&` cannot be hoisted and keeps
  its function in `verus!`.
- **Two attributes, where `verus_verify` refuses the pair:** it takes `external_body` or `external`
  alone or with the recursive-type modifiers, never with `rlimit`, `spinoff_prover`,
  `external_derive` or `ext_equal`. Write the second on its own:
  `#[verus_verify(external_body)]` and
  `#[cfg_attr(verus_keep_ghost, verifier::external_derive)]` (`opentide-core`'s `json::Object`).
- **`hide`** is a header, which `proof!` cannot hold. The body's **first** statement is
  `verus_exec_expr! { { hide(a); hide(b); } };` (`opentide-kql`'s `scope_walk`), with a comment
  saying why; after any other statement Verus refuses it.
- **A closure with a contract,** passed straight to a call, takes it as an attribute on the closure:
  `#[cfg_attr(verus_keep_ghost, verus_spec(k => ensures ..))] |t: &E| -> T { .. }`
  (`opentide-lucene`'s `finish_state`). **The result type stays on the closure**, never in the
  attribute (`k: T =>`): a normal build does not see the attribute, would infer a type of its own,
  and can compile other code than what was proved (`{ 1 << x.0 }` proved as `u64` becomes `i32`,
  and sorts differently). Verus needs `-> T` here even where `verus!` did without. Bound by `let`, that attribute does not compile on stable
  (E0658), and no proof can name an inline closure: where the proof reads the key
  (`key.ensures(..)`, `key_le(key, ..)`), write a named `fn` with its `#[verus_spec]` contract
  beside the caller and pass it (`token_key`, `point_code`). The sort stays as it was.
- **A result that is a `Ghost<T>` alone** stays the return type: `-> Ghost<T>`, the value named in
  `#[verus_spec(r => ..)]`, and each value the body builds written
  `verus_exec_expr!(Ghost(..))` (`opentide-compile`'s `walk_folders_logged`). A result that is a
  tuple ending in `Ghost(..)` is returned by `with` instead (below).
- **Trait methods with ghost parameters stay in `verus!`:** Verus refuses `#[verus_spec(with ..)]`
  on them, on the trait and on its impls. Moved code calls one in Verus syntax,
  `verus_exec_expr!(objects.read(at, Tracked(&mut *log)))`, each ghost argument marked: a normal
  build has no variable a bare ghost name would read. Do not give another function the name and
  parameter count of such a method: the tool cannot tell their calls apart. Wrap the single call, statement or
  `Ghost(..)` value, never a larger block: what is inside is Verus syntax, which `rustfmt` leaves
  alone and `cargo mutants` does not read. A function that would take more of this than the
  `verus!` form reads worse, and stays there.
- **A `with` function called from another module or crate:** a call under `proof_with!` names
  the twin `#[verus_spec]` writes, `_VERUS_VERIFIED_<fn>`, so the caller imports it beside the
  function (`#[cfg(verus_keep_ghost)] use opentide_parse::_VERUS_VERIFIED_quoted_body;`) and a
  re-export re-exports it too (#4149). A ghost result is returned with `proof_with! { |= Ghost(x) }`,
  where `x` is a ghost local: `|=` takes a pattern, not an expression.
- **Lints of the erased build:** a parameter or a block that only the proof reads, or a `match`
  whose arms differ only by their proofs, takes
  `#[cfg_attr(not(verus_keep_ghost), expect(<lint>, reason = "..."))]` on the function.
- **`dual_spec`** (`#[verus_verify(dual_spec(kind_byte), open)]`) makes one function its own spec
  twin, so a lookup table such as `Kind::byte` is written once. Use it for lookup tables and nowhere
  else; it is a macro-level hack for free functions, and it still needs `ensures r == twin(..)`, as
  the contract is not inferred from the body.

```rust
// crates/opentide-core/src/text.rs (the pilot): the exec function is plain Rust
// with its contract in attributes; `hex_spec` lives in the `verus!` block above.
/// `bytes` as lowercase hex digits, two per byte.
#[must_use]
#[verus_spec(out =>
    ensures
        out@ == hex_spec(bytes@),
        out@.len() == 2 * bytes@.len(),
)]
pub fn hex(bytes: &[u8]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= bytes@.len(),
            out@ == hex_spec(bytes@.take(i as int)),
            out@.len() == 2 * i,
        decreases bytes@.len() - i,
    ))]
    while i < bytes.len() {
        let byte = bytes[i];
        out.push(hex_digit_exec(byte / 16));
        out.push(hex_digit_exec(byte % 16));
        proof! { assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int)); }
        i += 1;
        proof! { assert(out@ =~= hex_spec(bytes@.take(i as int))); }
    }
    proof! { assert(bytes@.take(i as int) =~= bytes@); }
    out
}
```

A function written this way is mutated by `cargo mutants` (it is plain Rust to it), where code
inside `verus!` is not; see [`mutants`](../mutants/SKILL.md).

### Proving a connector

What is proved is what opentide sends and in what order, never what the vendor does with it.
SentinelOne is the pattern
([#5276](https://github.com/opentidehq/opentide/issues/5276)): read
`crates/opentide-connectors/src/wire.rs`, then `sentinel_one/deploy.rs` from its first line and its
last block.

**Four promises,** the same for each connector:

1. A rule is created only after the whole listing was read and holds none of ours, unless the caller
   asked for a create that names no rule to look for (the SDK's).
2. A rule is updated, disabled or deleted only when it is ours.
3. What is sent is the compiled body, changed only in fields the connector names.
4. An answer that cannot be read is an error, never "not there".

**The parts:**

| Part | What it holds |
|------|---------------|
| `wire.rs` (shared) | `Wire::open(line)` takes a *licence*, a ghost predicate over what was sent and answered so far and the next call. `Wire::send` requires it. This is all that is trusted of the network. Never write a second model beside it |
| `deploy/steps.rs` (shared) | which request comes next, and what it rests on (`Grounds`). The connector's loop drives `Step`; it decides nothing itself |
| `<platform>/read.rs` | one `spec fn` for each thing an answer can say, and the function that equals it. Say when it is refused too (`r is None <==> ..`), or promise 4 is not proved |
| `<platform>/listed.rs` | the run's listing as a type whose invariant is what it was read from: every page, then each change the console confirmed. Implement `Listed` for it, and `Listings` keeps it |
| `<platform>/deploy.rs` | the licences (`may_send`, `may_retire`), the calls, the loop. Texts and bookkeeping go in small `external_body` functions with no `ensures`. A licence says what may be sent; the `ensures` says what is then reported (`reported`). Write both |

**The order that worked:** `read.rs`; the licence, as a page someone can read without the code; the
listing; the calls; the loop. Then break the code on purpose, once for each promise, and see the proof
refuse it.

- **Evidence travels in types.** `happened(exchange)` comes from an answer alone. Code the proof does
  not read (a cache, a lock) can carry a value whose invariant says what happened; it cannot make one.
  Its constructor has a `requires`, which nothing checks in unproved code: name its callers in
  `tests/wire.rs`. Nor does Verus check a function without an attribute in the same file, which can
  still reach the private fields: trait `impl`s of such a type go in the parent module.
- **Have it attacked before you call it done.** Sixteen breaks were refused and the contracts still
  had holes: a reader looking for wrong code that verifies found that a failed read could be reported
  as a delete, and that a new rule could be listed without its marker. Ask of each result, "what if
  this line answered something else?", and not only of what is sent.
- **Check at run time what a proof cannot know.** The cache may hand back a listing of another scope:
  the deploy compares, and fails the lookup.
- **An existential in a licence needs its witness.** Carry it in a ghost value (`Seen`, `Grounds`)
  from where it was found to the `send`, and give the predicate a name to trigger on.
- **In an `async fn`,** a contract's own `spec fn` takes `&self`, a loop's invariant repeats the
  wire's licence, and `if let .. && ..` chains are refused.
- **`a matches P(x) && b matches Q(y) ==> c`** reads as `a matches P(x) && (b matches Q(y) ==> c)`.
  Write `a matches P(x) ==> (b matches Q(y) ==> c)`.
- **Open a page's definitions once, in a lemma for one more page** (`#[verifier::opaque]` on the
  recursive ones): a paging loop that opens them itself runs out of budget.
- **The tests that hold the trusted part** are `src/wire_tests.rs` (the request on the network is the
  call) and `tests/wire.rs`: add the connector to its `PROVED` list.

**What it cost.** For SentinelOne, 980 lines of code took 1,560 lines of contracts and proof, and the
310 of the shared parts took 330. It found two bugs
([#5309](https://github.com/opentidehq/opentide/issues/5309),
[#5310](https://github.com/opentidehq/opentide/issues/5310)).

## 3. Running it

| Command | What |
|---------|------|
| `export PATH="$(scripts/verus-install.sh):$PATH"` | install the pinned release, as Verus's `INSTALL.md` says: its prebuilt zip (checked against the pinned SHA-256) and the Rust release it runs on, cached under `~/.cache/opentide-verus/` |
| `cargo xtask verify` | every crate `xtask/verus.toml` lists, in one `cargo verus focus` run, with each crate's proving time and the solver's work for it; `-p <crate>` for one or more (their verified dependencies are compiled, not proved again: name a changed dependency too), `--budget tests/bench/verus.toml` to hold the work to its budgets, `--record tests/bench/verus.toml` to record it, `--check` for the pin alone |
| `cargo xtask verify-scope` | the question of section 1, asked of every crate, file and function (`--base REV`: of the functions changed since; `--issues`, `--by-crate`, `--unanswered <crate>`); and an `allow`/`expect` of `unsafe_code` anywhere but `std_specs.rs`, in `src/`, `tests/`, `benches/`, `examples/` or `build.rs` (ADR 0021); no Verus needed, reads manifests and sources; `--update-baseline` only removes baseline entries with no use left and lowers budgets |
| `cargo xtask verusfmt [--check] [FILES]` | format what stays in `verus!` with the pinned verusfmt (`xtask/verus.toml`'s `[verusfmt]`, version and SHA-256; installed on the first run on Linux x86_64, elsewhere by the `cargo install` the command prints; `--verus-only`, `cargo fmt` owns the rest). By default every file under `crates/` with a `verus!` block, which CI's `engine-lint` holds to it: run it after every edit of a proof and before every commit. |
| `export PATH="$(scripts/verus-install.sh):$(scripts/verusdoc-install.sh):$PATH"`, `cargo xtask verusdoc [-p <crate>]` | the verified crates' rustdoc with every `requires` and `ensures` shown, in `target/verusdoc/doc` (the nightly's `verusdoc` artifact): read a contract there rather than in a table of prose (`docs/internal/proofs.md` says what each module proves in a line). `scripts/verusdoc-install.sh` builds Verus's `verusdoc` post-processor, which the release does not ship, from the pinned commit's `source/verusdoc`, checked against a SHA-256. A const with an `ensures`, in a `verus!` block or under `#[verus_spec]`, and a `const fn` under `#[verus_spec]` need nothing extra: never hide one from the docs, the command shows its clauses and fails when a page lacks them (`xtask/verus/src/doc/consts.rs`). Three are not handled, and rustdoc refuses them (E0015): an associated const with an `ensures`, a `const fn` under `#[verus_spec]` that a macro writes (put it in the macro's `verus!` block, as `kind_plumbing!` does) and a `spec const` of `int` (write a `spec fn` with no parameters) |
| `cargo verus verify -p <crate> -- --expand-errors` | while writing a proof: which conjunct failed (run with `RUSTUP_TOOLCHAIN` set to the pin's `rust`) |
| `cargo verus focus --locked -p <crate> --target-dir <dir> -- --verify-only-module <m> --verify-function <f>` | a proof loop of about a minute instead of the crate's three (run with `RUSTUP_TOOLCHAIN` set) |
| `cargo build`, `cargo nextest run` | unchanged: ghost code is erased, the workspace's `rust-toolchain.toml` builds |

**A crate over its budget.** CI holds the solver's work for each crate to `factor * budget + slack`
(`tests/bench/verus.toml`), and names the functions that cost the most when a crate is over. The work
is Z3's own count, the same on every Linux x86_64 machine and whatever proves beside it, so `cargo
xtask verify -p <crate>` shows locally what CI will say. Make the costly proof cheaper first (a smaller `reveal`, an
`assert` that names the step, a lemma of its own). If the growth is wanted, record it (`--record`) and
say why in the pull request. Record every crate when the Verus pin moves: a new release counts anew.

A crate with proofs depends on `vstd.workspace = true`, has `[package.metadata.verus] verify =
true`, and is listed in `xtask/verus.toml`: `cargo xtask verify` refuses the three out of step.
The first proof in a crate does all three.

Verus pins its own Rust release and Z3, separate from `rust-toolchain.toml`. A Verus upgrade is a
change of its own: a release whose `vstd` is on crates.io (the release that published it: Verus
refuses a `vstd` of a later commit), its SHA-256 and Rust release in the pin, the root
`Cargo.toml`'s `vstd`, `Cargo.lock`, then every proof re-run.

CI's `verify` job runs when a verified crate, a workspace crate below one, the pin or the command
changes, under `PR gate`, and on every push and the nightly.

### What Verus refuses, and the shape that passes

- **A panic it cannot rule out.** `assert!`, `unwrap` and an index it cannot bound are proof
  obligations, and the answer is not to keep the panic in a wrapper outside `verus!`: make the
  function total. Put the bound in a type with a `#[verifier::type_invariant]` whose constructor
  returns an `Option` (`TokenKind::new`), so the function that needs it takes the type and cannot
  fail (`TokenSet::with`). A value known at build time is checked in a `const { }` block
  (`token_set!`), where a failure stops the build and never a run.
- **A private field in a public contract.** State the contract on a `closed spec fn view(self)`
  and write `ensures r@ == ...`.
- **A type from another crate.** Declare it with `#[verifier::external_type_specification]`
  under `#[cfg(verus_keep_ghost)]` (a normal build would warn on the unused proxy), and list it in
  the trusted base.
- **An item outside `verus!`.** A constant or helper a contract names moves inside the block.
- **`rustfmt` does not format inside `verus!`.** Exec code in `verus_spec` style is plain Rust and
  rustfmt formats it. What stays in `verus!` (specs, lemmas, the contract block, and exec code not
  yet moved) is formatted by `cargo xtask verusfmt`, never by hand.
- **A doc link to a `spec` or `proof` item** (erased in a normal build) breaks `Lint / Rust`
  (`RUSTDOCFLAGS=-D warnings`): write it as a code span (#3117, #3126).
- **`u8::is_ascii_digit` is unsupported** inside `verus!`: compare a range.
- **A new module can tip an unrelated loop past its rlimit.** `#[verifier::spinoff_prover]` on the
  loop fixes it.
- **A `Vec` used as a stack** (the open folds in `opentide-lsp`'s `blocks.rs` `fold_ends`): vstd's
  `push` and `pop` specs are enough. The stack's own invariant is a plain `forall` over its
  entries (`open@[k] < j`), and `pop` carries it from vstd's spec. A vector written in place with
  `set` (`blocks.rs`'s `ends`) is different: state its invariant through a helper `spec fn`
  (`end_ok(i, end, n)` under a `forall`) rather than an inline `match` in the trigger, and carry it
  across the `set` with a short frame proof (`assert forall|i| ... by { if i != top { ... } }`).
- **`Set::new`** builds a finite set and returns an `Option`; a predicate over a whole type is an
  `ISet`.

## 4. Reviewing a verified module

- [ ] `cargo xtask verify` is green for the crate, in CI, and so is `cargo xtask verify-scope`: each
      new or changed function is proved or answers, a new crate is verified or has its `unverified`
      entry, and the baseline did not grow. A budget of `[functions.no]` that rose has its reason in
      the pull request.
- [ ] Each new `unproved` reason was given to a second reader, who could not write the promise.
- [ ] New exec code is in `verus_spec` style, with only ghost items in `verus!`; a loop's
      `cfg_attr` and the crate root's `proc_macro_hygiene` are in place; `dual_spec` only on a lookup
      table, with its `ensures r == twin(..)`.
- [ ] Every `requires` is met by every caller in plain code too: a precondition the callers do not
      establish moves the bug, it does not remove it.
- [ ] The spec says what the issue says, in terms a reviewer can check without the code. A spec that
      restates the implementation proves nothing.
- [ ] No new `admit`, `assume`, `external_body` or `assume_specification` outside the trusted list;
      an `assume_specification` is in `opentide-spec`'s `std_specs.rs` and nowhere else.
- [ ] A loosened `ensures` or a strengthened `requires` is called out in the PR body: it is an API change.
- [ ] The file is formatted by `cargo fmt` and, when it holds a `verus!` block, by `cargo xtask
      verusfmt`.
- [ ] Lints still hold on what `verus!` expands to (`deny(unsafe_code)`, `clippy::pedantic`,
      `missing_docs`).

### Spec gaps: is the contract enough?

A proof says the code meets its contract, never that the contract says enough. The nightly's
spec-gap run mutates the proved functions (`#[verus_spec]`, `#[verus_verify]`; not inside
`verus!`) and runs `cargo xtask verify -p <crate>` and then the package's tests on each mutant: one
that **verifies and passes the tests** is a "proved-code gap" in the night's mutation report (label `mutants`,
[`mutants`](../mutants/SKILL.md), section 5). Answer it by strengthening the contract (the
result's value in `ensures`, a loop `invariant` that pins the state, a `requires` the change
breaks) until the mutant no longer verifies, or with the test that fails on it, or show it is
equivalent. Writing the contract, ask what mutants of the body would still verify: a result left
unconstrained, a loop whose invariant says nothing about the output, a branch no `ensures` mentions.
Method and cost: [`docs/internal/test-strength.md`](../../../docs/internal/test-strength.md), "The
proved code: spec gaps".

## 5. A proof issue

Title `Verus: prove <what> (<crate>)`, labels `rust`, `area:verification`, `type:feat`, a sub-issue of
#2587. Sections: **Where** (files and functions), **Prove** (each property one checkable line),
**Why** (what breaks, for whom, with the issue that shipped it if any), **Done when**, and a
**Sketch** of the key `ensures`. The epic's sub-issues are the precedent.

## Related

- [`review-checklist`](../review-checklist/SKILL.md): the scope question on every Rust change
- [`rust`](../rust/SKILL.md), [`rust-engine`](../rust-engine/SKILL.md): the workspace loop and the engine's rules
- [`docs/internal/test-strength.md`](../../../docs/internal/test-strength.md): mutation testing; in a
  proved module a mutant either breaks a proof (caught) or is a spec gap, in the "Proved code"
  part of the nightly's mutation report, or is provably equivalent
