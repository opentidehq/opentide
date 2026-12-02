---
title: "0019: A document arena for the YAML and Tide tree"
description: "opentide_core::node stores each document as one arena: a vector of 40-byte node records, one of child ids and one string buffer, behind a Copy borrowed Node handle and an owning NodeRef for the code that keeps a subtree. A document is three allocations where the Arc<Node> tree is a hundred and forty on the bench workspace; the trees take at least 59% fewer bytes and free in a fiftieth of the calls. Trees are immutable and built through one TreeBuilder that the YAML loader, the TOML reader, the Tide objects and the tests share. The change lands as a borrowed API over today's tree, the crates' migration, the storage switch, and the removal of the old API."
---

# 0019: A document arena for the YAML and Tide tree

| | |
|---|---|
| Status | Proposed |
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
- **Match sites.** About 480 `Value::Map`/`Value::Seq` and 255 `Value::Str` matches and 96
  `Arc<Node>` signatures, across opentide-analysis, -cli, -compile, -connectors, -lsp, -schema,
  -schema-derive and -workspace.
- **No mutation, bar one.** Trees are read-only after load. The one in-place edit is
  `opentide-compile`'s `modifiers.rs` (`Arc::make_mut` down three levels), which the typed
  configuration model of [#2494](https://github.com/opentidehq/opentide/issues/2494) is replacing.
- **The language server reads a document anew on each change** (text synchronisation is the
  client's, the tree is not patched), so what an edit costs is the build and the free of one
  document's tree: the fewer allocations, the cheaper every keystroke.

## Decision

**One arena per document, reached through borrowed handles.**

1. **Storage.** A `Tree` holds three buffers and no pointers:
   - `nodes: Vec<Rec>`, one 40-byte record per node: kind (4 bits) and the written-text length
     (28 bits) in one `u32`, the written-text offset, the start and end `Mark` (12 bytes each) and
     an 8-byte payload: the `i64` or the bits of the `f64`, the `(offset, len)` of a string in the
     text buffer, or the `(first, len)` of a collection's children;
   - `kids: Vec<NodeId>`, children in document order, a sequence's items then a mapping's key and
     value alternating, so a collection is one contiguous slice;
   - `text: String`, every string scalar and written text, back to back.

   `NodeId` is a `u32` index. A document that would pass `u32::MAX` nodes, children or text bytes
   is a `LoadError` (`TooLarge`), not a wrap; the expansion bound and a 4 GiB text bound sit far
   below it. A document is then three allocations (four with its `lines`), whatever it holds.
2. **Handles.**
   - `Node<'a>` is `Copy`: `&'a Tree` and a `NodeId`. Its methods are today's reads: `value()`
     returns a borrowed `Value<'a>` (`Null`, `Bool`, `Int`, `Float`, `Str(&'a str)`,
     `Datetime(&'a str)`, `Seq(Items<'a>)`, `Map(Entries<'a>)`) so a match site keeps its shape
     (`match node.value() { Value::Map(entries) => … }`); `items()`, `entries()`, `get(key)`,
     `entry(key)`, `start()`, `end()`, `text()`, `as_str()`, `type_name()`.
   - `NodeRef` owns: an `Arc<Tree>` and a `NodeId`, `Clone` for one atomic increment, `Send +
     Sync`, with `node()` to borrow. It replaces `Arc<Node>` wherever a subtree is kept: the
     index, the Tide objects, `Any`. A `Document` holds `Arc<Tree>`, so `document.root_ref()` is
     free.
   - A handle always carries its tree, never a bare `NodeId`: an id of one document cannot be read
     in another.
3. **Aliases** reuse the anchor's `NodeId`: the tree is a DAG as it is today, a node is written
   once and `kids` repeats its id. `Node: PartialEq` compares structure, positions and written
   text as the derived `PartialEq` does now (what #2506's configuration comparison relies on), so
   an alias equals its anchor's copy.
4. **Immutable, built once.** `TreeBuilder` is the one way to make a tree: scalars, `seq`/`map`
   frames that collect children on a scratch stack and flush them contiguous on close, and
   `copy(node)` to graft a subtree from another tree (the `modifiers.rs` rewrite and `Any`'s
   clones). The YAML loader, the TOML reader, `json_node`, the migration and the tests all call
   it; the loader's `Frame` machinery (duplicate-key `seen`, anchors, sizes) stays the loader's.
   There is no `make_mut`: a changed configuration is a new tree.
5. **No custom `Drop`.** Flat vectors free without recursion, so the iterative `Drop for Node`
   goes. `MAX_DEPTH` stays: walks that recurse (comparison, the models' conversion, writing) still
   need it.
6. **Threads.** `Tree` has no interior mutability and is `Send + Sync`. Loader threads each build
   their own tree, and the workspace shares `Arc<Tree>`s read-only, as it shares `Arc<Node>`s now.
   Nothing holds a lock.

**Why not the alternatives.**

- *`bumpalo` or `typed-arena` with `&'a Node` references.* The nodes would still be 72-byte
  structs holding `Vec`s (which a bump arena does not own) or need a `Drop`-free redesign anyway,
  and a reference into the arena ties every consumer to the document's lifetime, which the index
  and the language server cannot name. An owning handle is the point of `NodeRef`.
- *Keep `Arc<Node>` and intern the strings.* The strings are already inline; the 115,000 nodes are
  74% of the allocations and a node still costs its `Arc` header and chunk.
- *`rowan`'s green tree.* It is a lossless syntax tree of tokens and trivia. This tree is typed
  (`i64`, `f64`, `bool`), has aliases (a DAG) and has the positions of the YAML spec; a rowan tree
  would be rebuilt into this one.
- *A bare `NodeId` into a workspace-wide arena.* One arena for all documents would make the
  index's retained handles trivially `Copy`, but a file reloaded by the editor would leave dead
  nodes behind or need a compactor, and the loader threads would contend for it. A tree per
  document frees with the document.
- *Computing `line` and `column` from the index* (a `Mark` of one `u32`, records of 28 bytes). Not
  now: it needs the document's line table at every `start()`, which changes the handle's reach.
  Measured, it would save a further 1.4 MB on the bench workspace; it is a follow-up, not part of
  this decision.

## Consequences

- **Cost.** On the bench workspace the trees fall from 155,747 live allocations and 17.64 MB to
  3,300 allocations (one tree per file, three buffers, `shrink_to_fit`) and 7.3 MB with
  the prototype's 48-byte record, 6.4 MB at 40; the free is 3,300 calls where it was 146,946, so
  #1071 item 1 can be taken without the wall-time regression it had.
- **Breaking, for 1.2.0.** `Node`, `Entry` and `Value` change shape and `Arc<Node>` goes from the
  public API of opentide-core and the crates that re-export it (`opentide_schema::node`). The
  facade crate does not expose the tree, so the semver check is the workspace crates' own; the
  change is labelled `semver-breaking` with a Breaking fragment.
- **Order of the work**, each step a PR under about 500 lines, byte-identical outputs shown by the
  CLI snapshots, `validate --json` and `lint --json` on the bench workspace, the corpus gates and
  the language server's tests (the protocol and stdio suites, whose edit cases open, change and
  close documents), with peak RSS and wall time at `RAYON_NUM_THREADS=1` and at the default and the
  allocation counts of `cargo xtask throughput` for the passes that read trees:
  1. the borrowed API over today's tree (`Node<'a>`, `NodeRef`, `TreeBuilder`), no storage change;
  2. the crates migrate to it, a few per PR, the hand-built trees included (the match sites are
     the bulk: analysis, schema, workspace, cli, compile, lsp, connectors);
  3. the storage switches to the arena behind that API, with the loader writing the builder;
  4. the old `Arc<Node>`/`Value` API goes; an engine changelog entry;
  5. #1071 item 1 (`perf/release-node-trees`) rebases on top and must show no wall-time
     regression at one thread or the default.
- **Review.** Every step carries the checks of the issue: the differential, RSS and wall times,
  callgrind and massif figures, and an independent adversarial review.
- **Work in flight.** opentide-compile's configuration (#2494) removes `modifiers.rs`'s only
  mutation; the Python binding's move (#2498) changes where `classes.rs` reads trees. Steps 1 and
  2 are sequenced behind whichever of those touch a file first, and no step edits a file with an
  open PR.

## Evidence

Prototype, throwaway and not committed: `development` at `9f7666f`, the bench workspace
(`cargo xtask bench --internal-generate 1 DIR`, seed 20261107, 1,100 YAML files), a
`#[global_allocator]` that counts live allocations, live bytes and calls, a release build, on a
4-core container. The prototype loads each file with `node::load`, converts the tree into the
arena above (one `Vec<Rec>`, one `Vec<NodeId>`, one `String`, aliases kept by pointer) and drops
the old tree. Three runs; the figures vary by under 4%.

| | `Arc<Node>` tree | Arena |
|---|---:|---:|
| Live allocations | 155,747 | about 3,300 |
| Live bytes | 17,637,022 | 7,288,712 (48-byte record), about 6.4 MB at 40 bytes |
| Nodes | 114,772 | 114,772 |
| Free (1,100 trees) | 146,946 frees, 14.4 to 15.4 ms | 3,300 frees |
| Build | `load` 81 to 93 ms | not measured by a conversion (18.5 ms on top of the load, 50,429 allocator calls, which the builder writing the arena directly does not make) |
| Peak RSS, load and keep (VmHWM) | 23.0 MB | 30.6 MB with the old trees alive during the conversion; the builder has no such moment |

The arena's build time and its steady-state RSS are what step 3 measures with the real builder;
the prototype bounds them: the allocations are gone and the bytes are at most 41% of today's. The free
the prototype shows is the number that matters for item 1: freeing the arenas of the bench
workspace is 3,300 calls where #1071 measured 21 ms for the tree.

- The measurement of item 1: [#1595](https://github.com/opentidehq/opentide/issues/1595) and
  [#1071](https://github.com/opentidehq/opentide/issues/1071).
- Positions and the loader's refusals: `crates/opentide-core/src/node.rs`, `crates/opentide-schema/YAML.md`.
- The consumers: `crates/opentide-workspace/src/index.rs` (`Signal`), `crates/opentide-schema/src/objects/any.rs`,
  `crates/opentide-compile/src/modifiers.rs`, `crates/opentide-schema/src/configuration/toml.rs`.
