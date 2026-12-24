---
title: "0019: A document arena for the YAML and Tide tree"
description: "opentide_core::node stores each document as one arena: a vector of 40-byte node records, one of child ids and one string buffer, behind a Copy borrowed Node handle and an owning NodeRef for the code that keeps a subtree. A tree is three allocations where the Arc<Node> tree is a hundred and forty on the bench workspace; measured with the real builder, it loads 14 to 36% faster and holds 51% less steady memory. Trees are immutable and built through one TreeBuilder that the YAML loader, the TOML reader, the Tide objects and the tests share. The change lands as a borrowed API over today's tree, the crates' migration, the storage switch, and the removal of the old API."
---

# 0019: A document arena for the YAML and Tide tree

| | |
|---|---|
| Status | Accepted; implemented, slices 1 to 5 ([#1595](https://github.com/opentidehq/opentide/issues/1595)) |
| Date | 2026-12-02 |
| Decision | [#1595](https://github.com/opentidehq/opentide/issues/1595) |
| Issues | [#1595](https://github.com/opentidehq/opentide/issues/1595); takes over item 1 of [#1071](https://github.com/opentidehq/opentide/issues/1071) (release the node trees before the queries check); [#1583](https://github.com/opentidehq/opentide/issues/1583) was the first size step |

## Context

`opentide_core::node::load` turns each YAML document into a tree of separate allocations: every
node is an `Arc<Node>` (72 bytes plus the `Arc` header), every collection owns a `Vec<Arc<Node>>`
or `Vec<Entry>`, and a plain scalar that is not a string keeps its written text in an `Arc<str>`.
Short strings are already inline (`CompactString`, #1071). Measured with a counting allocator on
the bench workspace (`cargo xtask bench`, seed 20261107: 1,100 YAML files, 1.77 MB, 114,772
nodes), right after loading every file and keeping the documents:

| | `Arc<Node>` tree (`development` at `9f7666f`) |
|---|---:|
| Live allocations | 155,747 |
| Live bytes | 17.64 MB |
| Calls and time to free all trees | 146,946 frees, 14.4 ms on one thread, cache-cold |

The count, not the size, is what costs. #1071 item 1 frees the trees before `validate` runs the
queries check, which cuts the peak RSS by 9 MiB (16 MiB at one thread), but freeing about 150,000
allocations took 14 to 21 ms and regressed the wall time by 3% to 6% whichever thread did it, so
the item could not land. Every consumer that keeps its trees (`lint`, the language server, the
SDK) also pays the 88-byte node, its malloc chunk header and the pointer chasing on every walk.

What the tree has to keep doing:

- **Positions.** Every node holds a start and an end `Mark` (index, line, column), and the
  diagnostics' spans, field paths and fixes read them. They stay byte-identical.
- **Sharing.** An alias shares its anchor's node, so a tree of aliases costs one node per anchor,
  and the loader's expansion bound (#1927) counts on that.
- **Retained subtrees.** Code keeps handles to subtrees beyond the call that read them:
  `opentide_workspace::index::Signal::node`, `IndexedObject::body` and the Tide objects' fields
  (opentide-tide, now in opentide-analysis), `opentide_schema::objects::Any`, `generate::schema`'s
  configuration. They move between threads: the workspace loads files on a rayon pool and the
  index is shared (`Send + Sync`).
- **Hand-built trees.** The TOML configuration reader, `Any`, the migration, `json_node` and the
  tests build `Node`s directly: 107 construction sites outside `node.rs`.
- **Match sites.** About 490 `Value::Map`/`Value::Seq` lines, 255 `Value::Str` lines and 96
  `Arc<Node>` signatures, across opentide-analysis, -cli, -compile, -connectors, -lsp, -schema,
  -schema-derive and -workspace. A match arm's head is not all a site touches: the bodies use
  the `Vec` and slice API on `Seq(items)` and `Map(entries)` (`len`, indexing, `first`,
  `is_empty`, `zip`, `rev`, a `&[Arc<Node>]` returned by `workspace/index.rs`'s `items()`).
- **Four builders of trees besides the loader, and two mutators.** A grep for `make_mut`,
  `&mut Node`, `Node {` literals and `Arc::new(Node` finds:
  `opentide-schema`'s `configuration/merge.rs` (`deep_merge(&mut Node, &Node)`, with
  `Arc::make_mut` on the entries, called by `merge_layer` in `resolve.rs` to merge several
  layers, each its own tree, into one) and `opentide-compile`'s `modifiers.rs` (`sync_node`,
  `Arc::make_mut` down three levels; [#2494](https://github.com/opentidehq/opentide/issues/2494)
  replaces it); the TOML configuration reader (`configuration/toml.rs`); `python.rs`'s `Reader`,
  which builds a tree bottom-up from Python objects and #2498 moves into `bindings/python`;
  `typed::json_node`; `Any::from_node`, which clones one subtree out of a document; the migration
  (`migration.rs`, `vocab_scope.rs`); and the tests. 107 construction sites in all.
- **The tree carries no comments or provenance**: comment-preserving edits are span splices
  (`unified-core.md`), so the arena loses nothing by being immutable.
- **The language server reads a document anew on each change** (text synchronisation is the
  client's, the tree is not patched), so what an edit costs is the build and the free of one
  document's tree: the fewer allocations, the cheaper every keystroke.

## Decision

**One arena per document, reached through borrowed handles; the document is the tree.**

1. **Storage.** A `Tree` holds three buffers and no pointers to its own nodes:
   - `nodes: Vec<Rec>`, one 40-byte record per node: a `u32` of kind (4 bits), a *shared* flag (1
     bit, set by the loader when an alias refers to the node) and the written-text length (27
     bits); the written-text offset; the start and end `Mark` (12 bytes each); and an 8-byte
     payload: the `i64` or the bits of the `f64`, the `(offset, len)` of a string in the text
     buffer, or the `(first, len)` of a collection's children;
   - `kids: Vec<NodeId>`, children in document order: a sequence's items, then a mapping's key
     and value alternating, so a collection is one contiguous slice;
   - `text: String`, every string scalar and written text, back to back.

   `NodeId` is a `u32` index. A document is refused with `LoadErrorKind::TooLarge` when it would
   pass `u32::MAX` nodes or children, a text buffer of 4 GiB, or a single written scalar of
   128 MiB (the 27-bit length). The expansion bound and the files this reads sit far below all of
   them; the point is that a limit is an error, never a wrap.
2. **The document is the tree.** `Tree` also owns the source text and the line tables that
   `Document` owns today (`lines`, and the `OnceLock` per-line character cache, the only interior
   mutability and `Sync`), and `Document` is a thin wrapper of `Arc<Tree>`. A handle therefore
   reaches the source (`Node::source()`) and the document's span and line lookups, so the
   `(source, node)` pairs consumers pass today (`analysis::tide::index_value(path, source, node)`,
   the LSP index) can lose the `source` argument; that is an optional cleanup after slice 3, not a
   step the migration waits for, since a signature that takes `source` keeps working. `object.root()`
   is one hop. The cost is that a retained handle pins
   its document's source and line tables as well as its nodes, which it pins anyway as the one
   `Arc<Tree>` (a tree is one allocation unit; a subtree cannot be freed alone, as an `Arc<Node>`
   subtree could).
3. **Handles.**
   - `Node<'a>` is `Copy`: `&'a Tree` and a `NodeId` (16 bytes). Hot paths (analysis, schema
     conversion, the loader's consumers) take and pass `Node<'a>`; nothing clones an `Arc` to read.
   - `NodeRef` owns: an `Arc<Tree>` and a `NodeId` (16 bytes where `Arc<Node>` is 8), `Clone` for
     one atomic increment, `Send + Sync`, with `node()` to borrow. It is for storing: the index's
     `Signal::node` and `IndexedObject`'s fields, `Any`. Clones of handles of one document
     contend on one reference count; the index stores handles once, at load, and every pass over
     them borrows a `Node<'a>`, so the count is not touched on the read path.
   - `Items<'a>` and `Entries<'a>` are slice-like: `len`, `is_empty`, `get(i)`, `first`, `last`,
     `iter` (`ExactSizeIterator + DoubleEndedIterator`) and `IntoIterator`, but not `Index<usize>`, which must return a reference (`get(i)` and `first()` take its place), so a
     `Value::Seq(items)` arm's body keeps its `len()`, indexing, `zip` and `rev`.
     `Entry<'a>` is a `Copy` pair of `key: Node<'a>` and `value: Node<'a>` by value, because the
     arena has no `Entry` to borrow.
   - A handle always carries its tree, never a bare `NodeId`.
   - Equality: `Node: PartialEq` is structural and includes positions and written text (what
     `Value`'s derived `PartialEq` does today, and what #2506's configuration comparison relies
     on). `NodeRef: PartialEq` is the same. The position-free comparison `Any` uses (`same`) is
     `Node::same_value`. Both walk a DAG's shared nodes more than once, as `same` does now;
     within one tree, equal `NodeId`s short-circuit, which is sound and free.
4. **Aliases** reuse the anchor's `NodeId`, so the tree is a DAG as it is today and the expansion
   bound (#1927) counts nodes written once. The loader's anchors table becomes
   `HashMap<usize, NodeId>`; an anchor is registered only when its node is finished, so a tree has
   no cycle.
5. **Immutable, built once, through one `TreeBuilder`.** It is the one way to make a tree: scalars,
   `seq`/`map` frames that collect children on a scratch stack and flush them contiguous on close,
   and `copy(node)` to graft a subtree from another tree. `copy` **memoises shared nodes**: a node
   with the shared flag is looked up in a `HashMap<NodeId, NodeId>` filled as the copy goes, so a
   DAG stays a DAG and the billion-laughs bound holds for every `Any::from_node` and every merge;
   a node without the flag is copied with no lookup, so the common subtree (a rule's block, no
   aliases) costs no scratch. There is no `make_mut`: a changed tree is a new tree.
   - `configuration/merge.rs` `deep_merge(&mut Node, &Node)` becomes a builder pass over the
     layers (`merge_layers(&[Node<'_>]) -> NodeRef`): a mapping key that several layers hold
     is merged recursively, one that a single layer holds is `copy`ed, the layers' order and
     the result's positions as now. `merge_layer`'s accumulation becomes one pass.
   - `modifiers.rs`'s `sync_node` goes with #2494; if that PR has not merged when the
     migration reaches it, it becomes a builder pass that `copy`s everything but the changed
     fields.
   - `python.rs`'s `Reader` builds bottom-up by returning a node; it becomes a builder driven in
     document order (a recursive descent that calls `seq`/`map`/`scalar`), which is how the
     loader and the TOML reader work.
   - `Any::from_node` is `copy` of one subtree into a new `Tree`; `Any` holds a `NodeRef`, so the
     Python wrappers' `Arc<model>` stay `Send + Sync`.
6. **No custom `Drop`.** Flat vectors free without recursion, so the iterative `Drop for Node`
   goes. `MAX_DEPTH` stays: walks that recurse (comparison, the models' conversion, writing) need
   it.
7. **Threads.** `Tree` is `Send + Sync`. Loader threads each build their own tree, and the
   workspace shares `Arc<Tree>`s read-only, as it shares `Arc<Node>`s now. Nothing holds a lock.
8. **Pre-sizing.** The loader reserves `source.len() / 12` records and children and
   `source.len() / 2` text bytes (the bench workspace holds one node per 15 source bytes), so the
   vectors do not double through a 4 MB record buffer, and shrinks them when it finishes.
   Measured below: presizing is a wash on a small file and about 10% on a 1 MB one; the shrink
   costs nothing measurable.

**Why not the alternatives.**

- *`bumpalo` or `typed-arena` with `&'a Node` references.* The nodes would still be 72-byte
  structs holding `Vec`s (which a bump arena does not own), and a reference into the arena ties
  every consumer to the document's lifetime, which the index and the language server cannot
  name. An owning handle is the point of `NodeRef`.
- *Keep `Arc<Node>` and intern the strings.* The strings are already inline; the 115,000 nodes are
  74% of the allocations and a node still costs its `Arc` header and chunk.
- *`rowan`'s green tree.* It is a lossless syntax tree of tokens and trivia. This tree is typed
  (`i64`, `f64`, `bool`), has aliases (a DAG) and the positions of the YAML spec; a rowan tree
  would be rebuilt into this one.
- *A bare `NodeId` into a workspace-wide arena.* A file reloaded by the editor would leave dead
  nodes behind or need a compactor, and the loader threads would contend for it. A tree per
  document frees with the document.
- *Keeping `Tree` and `Document` apart* (a `NodeRef` is `Arc<Tree>` and a source travels beside
  it). It leaves ~400 `.root()` sites carrying `(source, node)` pairs and one more `Arc` per file;
  it is also the cheaper moment to decide, before the migration.
- *Computing `line` and `column` from the index* (a `Mark` of one `u32`, records of 28 bytes).
  Not now: it needs the line table at every `start()`. Computed, it would save a further 1.4 MB
  on the bench workspace; a follow-up, not part of this decision.

## Consequences

- **What it wins**, measured with the loader writing the arena directly (the spike, below): the
  trees' live allocations fall from 155,747 to about 3,300 and a load is 14 to 36% faster; the
  steady memory of the loaded workspace falls by half; the free is 3,300 calls, so #1071 item 1
  can be taken without the wall-time regression it had.
- **Retention.** A retained `NodeRef` pins its whole document (nodes, kids, text, source, lines);
  an `Arc<Node>` pinned only its subtree. After a file is edited and re-indexed, the old tree is
  freed when the last `Signal`, `IndexedObject` or `Any` of it goes. Before slice 3 lands, the
  migration confirms that no long-lived cache (completion, references, code lenses, the LSP's
  index) holds a `NodeRef` past a reload; the LSP replaces whole documents, so a leak would be a
  forgotten clone, which a test with a counted `Arc::strong_count` after a reload catches.
- **The public surface that breaks in slice 4.** opentide-core: `node::{Node, Entry, Value}`
  (their `pub` fields `value`, `start`, `end`, `text`; `Node::null_at`, `get`, `entry`),
  `Document::{root, with_root}`; opentide-schema: the `opentide_schema::node` re-export, `Any(Arc<Node>)`,
  `FromNode` and the derive's generated code (opentide-schema-derive), `configuration`'s trees;
  opentide-workspace and opentide-analysis: `Signal::node`, `IndexedObject`'s fields, `tide`'s
  `index_value`; opentide-compile and opentide-cli: whatever they re-export or take. All of these
  crates are published (only opentide-cassette and opentide-wasm are not), so the change is
  `semver-breaking` for each, with a Breaking fragment per crate. The `opentide` facade does not
  expose the tree (`crates/opentide/src` has no `node`).
- **The dual API is bounded.** Slices 1 to 4 leave two public APIs for their length, so:
  - slice 1 adds `cargo xtask check-node-uses`, which counts the lines that still read the old
    storage (`Arc<Node>`, `Value::Map` and the other variants, `Node { .. }`, `Entry { .. }`, in a
    file that names `node::`) per crate against `xtask/node_uses.txt`: a count may only fall, a PR
    that raises it fails, one that lowers it must commit the lower number, and it must be zero
    before slice 4. `#[deprecated]` is not used: every crate builds with `-D warnings`, so
    deprecating the old items would need an `allow` in each of about thirty files, the same
    count with worse tooling. Today's record: 1,043 lines in eight crates;
  - slices 1 to 4 land inside one release train: no release carries both APIs undeprecated, and
    if that cannot be promised the release notes tell integrators the migration (`tree::` for
    `node::`);
  - in slice 1, `NodeRef` is already an opaque type with `node()` and the final `Clone` and `Eq`
    (an `Arc<Node>` newtype over today's storage, an `Arc<Tree>` and an id after slice 3), so
    slice 3 changes no signature;
  - slice 1 writes `TreeBuilder` over `Arc<Node>`, and slice 3 writes it again over the arena.
    That is the accepted cost of keeping slice 1 behaviour-preserving; the first is **deleted**
    in slice 3, not kept as a fallback.
- **Order of the work, and its size.** About 490 + 255 + 96 sites and 107 construction sites do
  not fit the issue's "8 to 10 PRs": at under 500 lines a PR, slice 2 is of the order of 20 PRs,
  grouped by crate in dependency order (opentide-schema's models and `from_node`, then
  opentide-workspace, opentide-analysis's `tide`, opentide-compile, opentide-lsp, opentide-cli,
  opentide-connectors), the hand-built trees in the PR of the crate that owns them, the
  configuration merge on its own. Slice 1 completes the API (above), so no site is touched twice.
  Each PR shows the differential (CLI snapshots, `validate --json` and `lint --json` on the bench
  workspace, the corpus gates, the language server's protocol and stdio suites), peak RSS and wall
  time at `RAYON_NUM_THREADS=1` and at the default, and an independent review.
  1. the borrowed API, complete, over today's tree, with the deprecations and the count;
  2. the crates migrate;
  3. the storage switches to the arena, the loader writing it, and the first builder goes;
  4. the old API goes; an engine changelog entry;
  5. #1071 item 1 rebases on top and must show no wall-time regression at one thread or the default.
- **Slice 3 is a go/no-go**, and so is the spike below. Its gates, measured with the real
  integration: `node::load` on the bench workspace and the largest documents no slower than
  today at one thread; `validate` and `lint` peak and steady RSS no higher at
  `RAYON_NUM_THREADS=1` and at the default (glibc); `from_node` conversion, the index build and
  `tide` analysis no slower; the language server's cold start (`tests/bench/lsp-cold-start.toml`)
  and the p50/p95 time to diagnostics of N `didChange`s on a large document no slower. The
  instruction counts of `node::load` and the conversion enter `tests/bench/instructions.toml` if
  `cargo xtask bench` cannot hold them (`cargo xtask throughput` counts the query languages'
  parsers and has no YAML pass). If the spike had failed the thresholds, slices 1 and 2 would not
  have been started.
- **Work in flight.** opentide-compile's configuration (#2494, #2516) replaces `modifiers.rs`'s
  mutation; the Python binding's move (#2498, #2511) moves `python.rs`. The migration of a crate
  waits for the PR that touches its files, and no step edits a file with an open PR.

## Evidence

**The prototype** (a conversion of a finished tree), `development` at `9f7666f`, the bench
workspace (`cargo xtask bench --internal-generate 1 DIR`, seed 20261107, 1,100 YAML files,
114,772 nodes), a counting `#[global_allocator]`, release build, 4 cores, three runs:

| | `Arc<Node>` tree | Arena (converted) |
|---|---:|---:|
| Live allocations | 155,747 (3,300 of them the documents' own) | about 3,300 trees, plus the documents' |
| Live bytes | 17,637,022 | 7,288,712 at 48 bytes a record (-59%); 6.4 MB at 40 bytes, computed, not measured (-64%) |
| Free of all trees | 146,946 frees, 14.4 to 15.4 ms | 3,300 frees |

**The spike**, the gate before the slices: a copy of `node.rs`'s loader at `9f7666f` with its
`Builder` writing the arena directly (no API, errors reduced), in the same binary as the original,
on the same machine, with a rayon pool of 1 and of 4 threads, median of 9 runs, repeated three
times; both write the same 1,100 files' trees, and a walk over every node (kinds, strings, ints,
keys) gives the same checksum for both, 1,391,208.

| | `Arc<Node>` | Arena |
|---|---:|---:|
| `load`, bench workspace, 1 thread | 69.6 to 81.5 ms | 57.0 to 60.9 ms (presized) |
| `load`, bench workspace, 4 threads | 20.6 to 23.7 ms | 15.6 to 20.5 ms |
| `load` and free, 1 thread | 84 to 93 ms | 60 to 93 ms (one run an outlier) |
| 1 MB rule file | 81 to 87 ms | 51 to 57 ms |
| 8 MB rule file | 690 to 732 ms | 439 to 463 ms |
| alias-heavy (`laughs(3)`, ten aliases a level) | 18 to 32 us | 17 to 25 us |
| walk: two `get` a mapping, key lengths | 1.06 to 1.29 ms | 1.00 to 1.10 ms |
| steady RSS, load and hold, glibc (4.4 MB of that is the texts) | 18.1 MB | 11.1 MB (12.6 without the shrink) |

The read path shows no cost for the strings moved out of line (the extra dependent load is not
visible in a walk). Not measurable without the integration, and left to slice 3 (above):
`validate`'s and `lint`'s own peak RSS, the language server's cold start and per-edit p50/p95
(proxies: a 1,100-file load per file 63 to 52 us, a 1 MB document 81 to 51 ms). The spike's
source, `arena.rs` and `main.rs` over a copy of `node.rs`, is attached to
[#1595](https://github.com/opentidehq/opentide/issues/1595) as a comment, with the command lines.

- The measurement of item 1: [#1595](https://github.com/opentidehq/opentide/issues/1595) and
  [#1071](https://github.com/opentidehq/opentide/issues/1071).
- Positions and the loader's refusals: `crates/opentide-core/src/node.rs`, `crates/opentide-schema/YAML.md`.
- The consumers: `crates/opentide-workspace/src/index.rs` (`Signal`), `crates/opentide-schema/src/objects/any.rs`,
  `crates/opentide-schema/src/configuration/{merge,resolve,toml}.rs`, `crates/opentide-schema/src/python.rs`,
  `crates/opentide-compile/src/modifiers.rs`.

## Outcome

The five slices are implemented. As built, `TreeBuilder` is `tree::Builder` and its `copy` is
`graft` (memoised on the shared flag, as decided); the loader and the builder share one `Writer`.
Two things the decision did not foresee:

- **A retained handle into a dropped document.** `lint` kept each record's `metadata` as a
  handle after dropping the record's document; under the arena that handle pinned the whole
  document (+5 MiB peak on the bench workspace) where an `Arc<Node>` pinned the subtree.
  `tree::Node::detach` copies a subtree into a tree of its own, and the record keeps that copy. A
  `NodeRef` is for a node whose document stays alive anyway; a small subtree kept past its
  document is detached.
- **Python keys that are collections.** The builder refuses a sequence or a mapping as a key
  (`BuildError::KeyNotScalar`). The Python reader writes such a key as its placeholder text and
  refuses it there (`invalid_mapping_key`, Pydantic's `invalid_key`), on a model, a typed mapping
  and a free-form value alike, where a free-form value used to take it and fail when dumped.
- **Equality of a node with itself.** As decided, one node of one tree is equal to itself without
  a walk; the one value that shows it is a `.nan`, which now equals its own aliases.
- **A builder's memo of shared nodes** is keyed by the source tree's address, so the builder
  keeps every tree it holds a node of alive: a dropped tree's address, taken by a later one,
  would otherwise answer for the wrong node.

**Measured**, the bench workspace (seed 20261107, 1,100 YAML files), release builds, a 4-vCPU
Xeon @ 2.10 GHz, glibc. The differential first: `validate --json` (and with `--queries warn` and
`--strict`) and `lint --json`, on the bench workspace and on two copies with injected faults
(schema, UUID, YAML and query errors, 54 to 57 findings, engine-placed and annotated), print the
same JSON and exit codes as `development` at `fcd706c7f` but for the timing fields;
`generate docs` writes the same files. The command line's snapshot cases pass unchanged, and the
workspace's 6,772 tests pass.

The command line, alternating the two binaries, medians (15 runs; lint 11):

| | `development` | arena + item 1 |
|---|---:|---:|
| `validate --json`, 1 thread | 524 ms, 62.4 MiB peak | 486 ms, 53.9 MiB |
| `validate --json`, 4 threads | 176 ms, 64.3 MiB | 163 ms, 58.1 MiB |
| `lint --json`, 1 thread | 566 ms, 67.8 MiB | 521 ms, 64.0 MiB |
| `lint --json`, 4 threads | 255 ms, 69.8 MiB | 206 ms, 66.0 MiB |
| `generate docs`, 1 thread | 1,172 ms, 100.2 MiB | 1,151 ms, 98.5 MiB |
| `generate docs`, 4 threads | 534 ms, 101.9 MiB | 527 ms, 100.6 MiB |

`cargo xtask bench --engine rust` (5 runs each, the two binaries one after the other, medians):
every command and language-server scenario uses 2% to 29% less peak memory but
`rules_unreviewed` (16.2 to 16.6 MiB), and runs 2% to 31% faster but two. `generate_docs`
measured 12% slower there and is not (the alternating runs above), and
`lsp_tokens_during_first_pull` (1 ms to 8 ms, samples 0.7 to 12 ms in both builds, a 200 ms
budget) is the timing of a request racing the first pull. The language server's first
diagnostics: 76 to 74 ms, 100.7 to 86.2 MiB; typing on 5,000 rules: 21 to 18 ms, 479 to
439 MiB; the workspace load example: 40 to 28 ms, 24.2 to 17.3 MiB.

Item 1 of #1071 landed without the wall-time regression it had: freeing the trees is now a few
thousand calls, and `validate`'s own run (`Workspace::validate_releasing`) frees them before the
queries check at no measurable cost. (Since #4806 the queries check reads those trees, where it parsed
each text again, and drops each as it goes: 5 MiB more at 1,100 objects, 13 MiB less at 11,000.)
