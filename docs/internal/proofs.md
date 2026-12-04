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
| `opentide-parse` | `green` | The interning green builder builds the tree of `run`, the plain builder with no cache, after any calls (`Builder::finish` is `plain_root`): interning is invisible. Each table holds at most `MAX_INTERNED` entries, a full table is not looked up, and every lookup is into a table of fewer entries (ghost counters `lookups`, `probes`). A node is keyed on its children's intern ids, which name one element for the builder's life ([#2627](https://github.com/opentidehq/opentide/issues/2627)) |
| `opentide-parse` | `walk` | `Walk::next` hands out exactly `preorder` of the root's `Shape`, each element once, a node before its children, the children in order, each at its depth (`Walk::next` takes the first of `Walk::rest`, which starts as the preorder and ends empty; no depth overflows). A caller that cuts an `Ancestors` to each element's depth and pushes each node finds there exactly the element's ancestors, root first, and never fewer than the depth (`lemma_ancestors`; `Ancestors::cut` and `push` are truncate and push). `walk_once` and `Ancestors::at` stay outside `verus!`: the first is a loop that passes each `Walk::next` to the caller, the second `cut` then a borrow, with a debug-build check that the caller pushed every node it entered ([#2637](https://github.com/opentidehq/opentide/issues/2637)). For a caller's own proved loop, `Walk` keeps a ghost record of what it handed out, `Walk::visited`, a prefix of `Walk::whole` (`preorder(shape(root), path(root), 0)`, `Walk::lemma_visited_prefix`), which `Walk::next` extends by the entry it returns and which equals the whole walk once `next` returns `None`; the nodes' depths along a walk of a node, `node_depths`, start at 0 and rise by at most one from each node to the next (`lemma_node_depths_preorder`) ([#2671](https://github.com/opentidehq/opentide/issues/2671)) |
| `opentide-parse` | `tree` | `build` is total and lossless whatever the events: `replay` always returns one root, whose tree reads every lexeme's text in order (`source_text`, through `Builder::finish`'s `token_texts`), and nests between 1 and `max(max_tree_depth, 1)` builder nodes, the depth it reports. Events that are not one balanced root are repaired in place: a close with nothing open is dropped, nodes left open are closed at the end, and a token or a second root with no node open, or no root at all, opens one error node around everything built (`Builder::wrap`, the plain builder's `Op::Wrap`), so the fallback and `ErrorKind::Unbalanced` are gone: no code path constructs it. `replay` reports whether it repaired, and `repairs()` counts the trees repaired. `collect_parents` ends (each forwarded step takes a start event), cannot overflow, and puts the started node first. That the lexemes tile the source is `Input::new`'s documented precondition, checked in debug builds. On `certified` events (`record`'s certificate, which `Recorder::finish` proves of every event list a `Parser` hands out) with `max_tree_depth` above `START_CAP + 1`, nothing is flattened and the depth is at most `START_CAP + 1`: `TreeTooDeep` is unreachable from a parser's events ([#2614](https://github.com/opentidehq/opentide/issues/2614)). The bridge is `collect_parents` (on certified events it takes exactly the starts whose chain opens at the event, `heads_le`) and the replay's count of open nodes, held between `diff` before the event and one more (the error node of a repair) |
| `opentide-parse` | `record` | The `Parser`'s events and open nodes (`Recorder`, its invariant `wf` established by `new` and kept by every method, whatever the order a grammar calls them in): each open node is a frame, found by the position of its start; a marker completed or abandoned closes the frames opened after its own (a grammar's misuse, reported to the caller, which `repairs()` counts), a marker whose frame is gone changes nothing, a `precede` of a node that is not a completed child of the innermost frame or is already wrapped is refused, and a start past `START_CAP` open nodes is refused. Each frame carries `peak`, a bound on the nodes the replay will have open at every event from where it opens (`bounded`, over `cover`: the starts opened by then, each at the head of its chain, less the finishes, plus the frames still open), and its last completed child's bound; `precede` opens only when that bound plus one stays within its budget (`TREE_BUDGET`). `finish` hands out events with a certificate (`certified`): every start opens at a head, every forwarded parent is a later start of its chain or a tombstone, each forwarded start has a forwarder, and at every event between 0 and `START_CAP` nodes are open ([#2614](https://github.com/opentidehq/opentide/issues/2614)). The `Parser` glue is unproved and one call each (`start`, `complete`, `abandon`, `precede`, `token`, `error`, `finish`); `Marker`'s drop and a stall are counted in `repairs()`, never a panic |
| `opentide-parse` | `fuel` | The fuel guard (`Fuel`, a type invariant: stopped means empty, never more than a refill left): over any sequence of look-ups and tokens consumed (`trace`), with `t` tokens and a refill of `full`, at most `(t + 1) × full` look-ups succeed (`lemma_fuel_bound`, a potential `tokens × full + left` that each successful look-up lowers and each refill raises by at most `full`), and once a look-up fails every later one fails and progress no longer refills (`lemma_stalled_stays`). The `Parser` glue is unproved and one line each: `look` (`Cell::get`, `Fuel::look`, `Cell::set`, at every `nth` and `nth_range`) and `bump_as` (`Fuel::progress` once a token is consumed); `nth`, `current` and `at_eof` report end of input when `look` fails, and `nth_text` once `stalled()`. So a grammar loop that calls `nth` (or `at`, `current`, `at_eof`) each turn ends within `(tokens + 1) × FUEL` look-ups, wherever it consumes |
| `opentide-highlight` | `lib` (`Encoder`) | The LSP semantic-token encoding: five `u32` per kept token, every length at least 1; a token pushed at or after the one before gets its exact deltas (no `saturating_sub` saturates), and for starts pushed in order a client's decoding (`decode_starts`) gives back every start. `encode_semantic_tokens_with` pushes the kept tokens in their order; sorted input stays a precondition its producers meet (`tokens_with` sorts by byte start; not machine-checked: std's sort with a key closure, and the line index's monotonicity) ([#2615](https://github.com/opentidehq/opentide/issues/2615)) |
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
| A rowan green token or node is its `Green` view (`token_view`, `node_view`, uninterpreted): `GreenToken::new` has the kind and text it is made with, a clone is the same element, and `GreenNode::new` holds the children it is given, in order | rowan builds and shares green elements behind `Arc`s that Verus cannot see into; the proof needs only what each element is, not how it is stored | `#[verifier::external_body]` on `new_token`, `make_node`, `intern_token` and `intern_node` in `crates/opentide-parse/src/green.rs`; `external_type_specification` of `GreenNode`, `GreenToken` and `NodeOrToken` |
| `std::collections::HashMap` with foldhash's seed is a map: one `entry` look-up finds what was stored under an equal key, or stores the new element on a miss, and `len` is its number of keys | the builder's tables are hash tables (#1616); `Eq` on their keys (a kind and a `&str`; a kind, a count and three ids) is structural, so a map is what they are. vstd's own `HashMap` spec needs a key model assumed for each key type, which says the same | `#[verifier::external_body]` on `Table`'s `with_capacity` and `len`, and on `intern_token` and `intern_node` (one look-up each, #2678), in `crates/opentide-parse/src/green.rs` |
| A rowan cursor is an element of an abstract tree: its subtree's `Shape` (node or token, children in order) and its `path` from the root (uninterpreted); a token has no children, an element is a node exactly when its shape says so, no tree has `usize::MAX` levels; `children_with_tokens` yields each child of a node once, in order, the `i`th at the node's path and `i`; a cloned cursor is the same cursor | the walk's subject is rowan's red tree, whose cursors Verus cannot see into (rule 4); the proof covers the walk's stack, order and depths over that abstraction | `axiom_rowan_shape`, `#[verifier::external_body]` on `push_children` and `clone_node` in `crates/opentide-parse/src/walk.rs`; `external_trait_specification` of `rowan::Language`, `external_type_specification` of `SyntaxNode` and `SyntaxToken` |
| An `Input`'s lexemes: `len` is `lexeme_count`, `text_at(i)` is `lexeme_text(i)` (uninterpreted: one lexeme reads one text, however often it is asked); `token_at(i)` is that text exactly when `i` is a lexeme, and `trivia(i)`, when it answers, is a lexeme's text; the number of lexemes fits a `usize` | `Input` holds the source's `&str` and the lexemes' `TextRange`s, which Verus cannot see into; the replay's proof needs only a fixed text per lexeme | `#[verifier::external_body]` on `Input::len`, `text_at`, `kind_at`, `trivia`, `token_at` and `error_kind` in `crates/opentide-parse/src/input.rs`; `external_type_specification` of `Input` and `TextSize` |
| `std::mem::replace` on a slice element returns the element and leaves the given value in its place | vstd specifies `mem::swap` but not `mem::replace`; a swap with a local copies the 104-byte `Event` three times for each event the replay takes (#2678) | `#[verifier::external_body]` on `take` in `crates/opentide-parse/src/tree.rs` |
| The replay's diagnostics do not panic: `push_error`, `push_too_deep`, `origin`, `empty_node` (on a path the proof shows dead) | they build `SyntaxError`s (`format!`, a search for the next significant lexeme) the contract says nothing about; none touches the builder, so the tree's contract does not depend on them | `#[verifier::external_body]` in `crates/opentide-parse/src/tree.rs`; `external_type_specification` of `SyntaxError` (opaque), `Event` and `ErrorKind` (read as declared) |

`assume_specification` cannot be used in the workspace: it expands to an `unsafe` block, which
`unsafe_code = "forbid"` refuses. What a proof trusts of another crate is a small wrapper with
`#[verifier::external_body]` and the contract it relies on, listed above. No `assume` or `admit` is in
a merged proof, and no `#[verifier::external_body]` is on code a proof claims; a proof that needs
one adds its row here, with its reason, in the same pull request.
