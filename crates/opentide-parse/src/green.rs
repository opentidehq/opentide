//! The green tree builder [`build`](crate::build) uses in place of rowan's
//! `GreenNodeBuilder` (#1616).
//!
//! rowan 0.17's builder interns every token and every small node in its
//! `NodeCache`, a hashbrown table hashed with FxHash. Fx is a fixed function,
//! so names whose hashes share their low bits can be worked out offline, and
//! each one inserted walks the probe sequence past all the earlier ones: a
//! 1 MB KQL `project` list of 70,000 such names parsed about 24 times slower
//! than ordinary names. rowan offers no way to choose its hasher, or to add a
//! token without interning it, so this builder makes the green tree itself
//! from rowan's public constructors ([`GreenToken::new`], [`GreenNode::new`])
//! and keeps its own caches, one per builder:
//!
//! - **Seeded.** Both tables hash with foldhash's per-map seed (ADR 0014
//!   §5b), so collisions prepared ahead of time do not carry over.
//! - **Capped.** Each table holds at most [`MAX_INTERNED`] entries. Once it
//!   is full it is no longer consulted: every later token or node is built
//!   without interning, as it would be without a cache. A full table is where
//!   an attacker who can predict the seed (the browser's WebAssembly module,
//!   where foldhash's seed is close to fixed) would make each lookup walk
//!   thousands of colliding entries; with no lookups past the cap, a build
//!   costs at most the cap's square in probes, then linear time.
//! - **Sized up front.** Each table is made for the input's lexemes, up to
//!   the cap, so it never grows and rehashes: on the many short queries of
//!   the parse benchmarks this builder runs fewer instructions and
//!   allocations than rowan's.
//!
//! Below the cap the tree is shared exactly as rowan's builder shares it: a
//! token is interned on its kind and text; a node of at most three children,
//! all of them interned, is interned on its kind and the identity of its
//! children: the intern id each was given, which names one element for the
//! builder's life. The tree's shape and text never depend on the cache.
//!
//! Proved with Verus (#2627, `.agents/skills/verus/SKILL.md`): after any
//! calls, [`Builder`] holds the children of `run`, the plain builder with
//! no cache, up to sharing, and [`Builder::finish`] returns its tree
//! (`plain_root`); each table holds at most [`MAX_INTERNED`] entries, a
//! full one is not looked up, and every lookup is into a table of fewer
//! entries (the ghost counters `lookups` and `probes`). rowan's constructors
//! and the hash table are trusted at the edge (docs/internal/proofs.md).

use rowan::{GreenNode, GreenToken, NodeOrToken, SyntaxKind};
use std::collections::hash_map::Entry;
use vstd::prelude::*;

/// The most distinct tokens, and separately the most distinct nodes, one
/// builder interns. An ordinary query, even a large one, repeats a few
/// hundred names, keywords and punctuation; past this the cache would save
/// little memory and only grow.
#[verus_verify]
pub const MAX_INTERNED: usize = 4_096;

/// The most children a node may have to be interned, as in rowan: larger
/// nodes rarely repeat.
#[verus_verify]
pub const MAX_INTERNED_CHILDREN: usize = 3;

/// rowan's `GreenToken::new`. Trusted (docs/internal/proofs.md): the token
/// has the kind and text it is made with.
#[verus_verify(external_body)]
#[verus_spec(r => ensures token_view(r) == (Green::Token { kind: kind.0, text: text@ }))]
fn new_token(kind: SyntaxKind, text: &str) -> GreenToken {
    GreenToken::new(kind, text)
}

/// A hash table with foldhash's per-map seed (ADR 0014 §5b): a map, as
/// [`intern_token`] and [`intern_node`] state. Trusted
/// (docs/internal/proofs.md): `std::collections::HashMap` stores and finds
/// keys by `Eq`, which is structural for these keys.
#[verus_verify(external_body, reject_recursive_types(K), reject_recursive_types(V))]
pub(crate) struct Table<K, V> {
    map: foldhash::HashMap<K, V>,
}

#[verus_verify]
impl<K: std::hash::Hash + Eq, V> Table<K, V> {
    /// An empty table sized for `capacity` entries.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Map::<K, V>::empty())]
    fn with_capacity(capacity: usize) -> Self {
        Self {
            map: foldhash::HashMap::with_capacity_and_hasher(
                capacity,
                foldhash::fast::RandomState::default(),
            ),
        }
    }

    /// How many entries the table holds.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == self@.len())]
    fn len(&self) -> usize {
        self.map.len()
    }
}

/// The token interned under `kind` and `text`, and its id: the one the
/// table holds, or else a new token, stored under `id`. One lookup, with the
/// key hashed once (the entry API).
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        old(tokens)@.contains_key((kind, text)) ==> {
            &&& !r.2
            &&& final(tokens)@ == old(tokens)@
            &&& token_view(r.0) == token_view(old(tokens)@[(kind, text)].0)
            &&& r.1 == old(tokens)@[(kind, text)].1
        },
        !old(tokens)@.contains_key((kind, text)) ==> {
            &&& r.2
            &&& r.1 == id
            &&& token_view(r.0) == (Green::Token { kind: kind.0, text: text@ })
            &&& final(tokens)@ == old(tokens)@.insert((kind, text), final(tokens)@[(kind, text)])
            &&& final(tokens)@[(kind, text)].1 == id
            &&& token_view(final(tokens)@[(kind, text)].0) == token_view(r.0)
        },
)]
fn intern_token<'a>(
    tokens: &mut Table<TokenKey<'a>, (GreenToken, u32)>,
    kind: SyntaxKind,
    text: &'a str,
    id: u32,
) -> (GreenToken, u32, bool) {
    match tokens.map.entry((kind, text)) {
        Entry::Occupied(entry) => {
            let (token, id) = entry.get();
            (token.clone(), *id, false)
        }
        Entry::Vacant(entry) => {
            let token = GreenToken::new(kind, text);
            entry.insert((token.clone(), id));
            (token, id, true)
        }
    }
}

/// The node interned under `key`, and its id: the one the table holds (the
/// children from `first` are dropped), or else a new node of `kind` made of
/// them, stored under `id`. One lookup, with the key hashed once.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        first <= old(children).len(),
    ensures
        final(children)@ == old(children)@.take(first as int),
        old(nodes)@.contains_key(key) ==> {
            &&& !r.2
            &&& final(nodes)@ == old(nodes)@
            &&& node_view(r.0) == node_view(old(nodes)@[key].0)
            &&& r.1 == old(nodes)@[key].1
        },
        !old(nodes)@.contains_key(key) ==> {
            &&& r.2
            &&& r.1 == id
            &&& node_view(r.0) == (Green::Node {
                kind: kind.0,
                children: old(children)@.skip(first as int).map_values(
                    |c: Child| element_view(c.0),
                ),
            })
            &&& final(nodes)@ == old(nodes)@.insert(key, final(nodes)@[key])
            &&& final(nodes)@[key].1 == id
            &&& node_view(final(nodes)@[key].0) == node_view(r.0)
        },
)]
fn intern_node(
    nodes: &mut Table<NodeKey, (GreenNode, u32)>,
    key: NodeKey,
    kind: SyntaxKind,
    children: &mut Vec<Child>,
    first: usize,
    id: u32,
) -> (GreenNode, u32, bool) {
    match nodes.map.entry(key) {
        Entry::Occupied(entry) => {
            children.truncate(first);
            let (node, id) = entry.get();
            (node.clone(), *id, false)
        }
        Entry::Vacant(entry) => {
            let node = GreenNode::new(kind, children.drain(first..).map(|(c, _)| c));
            entry.insert((node.clone(), id));
            (node, id, true)
        }
    }
}

#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        first <= old(children).len(),
    ensures
        final(children)@ == old(children)@.take(first as int),
        node_view(r) == (Green::Node {
            kind: kind.0,
            children: old(children)@.skip(first as int).map_values(|c: Child| element_view(c.0)),
        }),
)]
fn make_node(kind: SyntaxKind, children: &mut Vec<Child>, first: usize) -> GreenNode {
    GreenNode::new(kind, children.drain(first..).map(|(c, _)| c))
}

/// Builds one green tree.
#[verus_verify]
pub(crate) struct Builder<'a> {
    /// Each open node's kind and its first child in `children`.
    parents: Vec<(SyntaxKind, usize)>,
    children: Vec<Child>,
    /// The interned tokens, and their ids.
    tokens: Table<TokenKey<'a>, (GreenToken, u32)>,
    /// The interned nodes, and their ids.
    nodes: Table<NodeKey, (GreenNode, u32)>,
    /// The id the next element interned takes.
    next_id: u32,
    /// The calls so far.
    #[cfg(verus_keep_ghost_body)]
    ops: Ghost<Seq<Op>>,
    /// What each id names.
    #[cfg(verus_keep_ghost_body)]
    ids: Ghost<Seq<Green>>,
    /// Lookups in the tables so far.
    #[cfg(verus_keep_ghost_body)]
    lookups: Ghost<nat>,
    /// The entries those lookups could walk: the size of the table at each.
    #[cfg(verus_keep_ghost_body)]
    probes: Ghost<nat>,
}

#[verus_verify]
impl<'a> Builder<'a> {
    /// A builder for a tree of about `tokens` tokens: each cache is sized
    /// for that many entries, up to [`MAX_INTERNED`], so it never grows.
    #[verus_spec(r => ensures r.wf(), r.ops() == Seq::<Op>::empty(), r.lookups() == 0)]
    pub(crate) fn new(tokens: usize) -> Self {
        let capacity = if tokens < MAX_INTERNED {
            tokens
        } else {
            MAX_INTERNED
        };
        proof_with! { ops: Ghost(Seq::empty()), ids: Ghost(Seq::empty()), lookups: Ghost(0), probes: Ghost(0) }
        let b = Self {
            parents: Vec::new(),
            children: Vec::new(),
            tokens: Table::with_capacity(capacity),
            nodes: Table::with_capacity(capacity),
            next_id: 0,
        };
        proof! {
            assert(b.tokens@.dom() =~= Set::empty());
            assert(b.nodes@.dom() =~= Set::empty());
        }
        b
    }

    /// Adds a token to the open node. A full table is not consulted.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ops() == old(self).ops().push(Op::Token { kind: kind.0, text: text@ }),
            token_texts(final(self).ops()) == token_texts(old(self).ops()) + text@,
            run(final(self).ops()) == step(
                run(old(self).ops()),
                Op::Token { kind: kind.0, text: text@ },
            ),
            old(self).interned_tokens() >= MAX_INTERNED ==> final(self).lookups() == old(
                self,
            ).lookups(),
            final(self).interned_nodes() == old(self).interned_nodes(),
    )]
    pub(crate) fn token(&mut self, kind: SyntaxKind, text: &'a str) {
        proof_decl! { let ghost plain = run(self.ops@); }
        proof_decl! { let ghost g = Green::Token { kind: kind.0, text: text@ }; }
        let child = if self.tokens.len() >= MAX_INTERNED {
            (new_token(kind, text), None)
        } else {
            proof! {
                self.probes@ = self.probes@ + self.tokens@.len();
                self.lookups@ = self.lookups@ + 1;
            }
            let id = self.next_id;
            let (token, found, interned) = intern_token(&mut self.tokens, kind, text, id);
            if interned {
                self.next_id = id + 1;
                proof! {
                    let ids0 = old(self).ids@;
                    let stored = self.tokens@[(kind, text)];
                    lemma_children_grow(self.children@, plain.children, ids0, g);
                    lemma_tables_grow(old(self).tokens@, self.nodes@, ids0, g);
                    self.ids@ = ids0.push(g);
                    assert(self.ids@.take(ids0.len() as int) =~= ids0);
                    assert(token_entry_ok((kind, text), stored, self.ids@));
                    assert(self.tokens@.dom() =~= old(self).tokens@.dom().insert((kind, text)));
                };
            }
            (token, Some(found))
        };
        self.children.push((NodeOrToken::Token(child.0), child.1));
        proof! {
            self.ops@ = self.ops@.push(Op::Token { kind: kind.0, text: text@ });
            assert(self.ops@.drop_last() =~= old(self).ops@);
            assert(run(self.ops@).children =~= plain.children.push(g));
            lemma_token_texts_push(old(self).ops@, Op::Token { kind: kind.0, text: text@ });
            lemma_run_push(old(self).ops@, Op::Token { kind: kind.0, text: text@ });
        };
    }

    /// Opens a node.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ops() == old(self).ops().push(Op::Start { kind: kind.0 }),
            token_texts(final(self).ops()) == token_texts(old(self).ops()),
            run(final(self).ops()) == step(run(old(self).ops()), Op::Start { kind: kind.0 }),
            final(self).open_nodes() == old(self).open_nodes() + 1,
            final(self).lookups() == old(self).lookups(),
    )]
    pub(crate) fn start_node(&mut self, kind: SyntaxKind) {
        self.parents.push((kind, self.children.len()));
        proof! {
            self.ops@ = self.ops@.push(Op::Start { kind: kind.0 });
            assert(self.ops@.drop_last() =~= old(self).ops@);
            lemma_token_texts_push(old(self).ops@, Op::Start { kind: kind.0 });
            lemma_run_push(old(self).ops@, Op::Start { kind: kind.0 });
        };
    }

    /// With no node open, opens one of `kind` around every element built so
    /// far: it becomes the root (rowan's `start_node_at` a checkpoint at the
    /// start).
    #[verus_spec(
        requires
            old(self).wf(),
            run(old(self).ops()).parents.len() == 0,
        ensures
            final(self).wf(),
            final(self).ops() == old(self).ops().push(Op::Wrap { kind: kind.0 }),
            token_texts(final(self).ops()) == token_texts(old(self).ops()),
            run(final(self).ops()) == step(run(old(self).ops()), Op::Wrap { kind: kind.0 }),
            final(self).open_nodes() == 1,
            final(self).lookups() == old(self).lookups(),
    )]
    pub(crate) fn wrap(&mut self, kind: SyntaxKind) {
        self.parents.push((kind, 0));
        proof! {
            self.ops@ = self.ops@.push(Op::Wrap { kind: kind.0 });
            assert(self.ops@.drop_last() =~= old(self).ops@);
            lemma_token_texts_push(old(self).ops@, Op::Wrap { kind: kind.0 });
            lemma_run_push(old(self).ops@, Op::Wrap { kind: kind.0 });
        };
    }

    /// Closes the open node. With none open it does nothing, as the plain
    /// builder does (`step`): `replay` opens and closes nodes in pairs, and
    /// a stray close leaves the tree the plain builder's, with no panic.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ops() == old(self).ops().push(Op::Finish),
            token_texts(final(self).ops()) == token_texts(old(self).ops()),
            run(final(self).ops()) == step(run(old(self).ops()), Op::Finish),
            old(self).interned_nodes() >= MAX_INTERNED ==> final(self).lookups() == old(
                self,
            ).lookups(),
            final(self).interned_tokens() == old(self).interned_tokens(),
    )]
    pub(crate) fn finish_node(&mut self) {
        if self.parents.is_empty() {
            proof! {
                self.ops@ = self.ops@.push(Op::Finish);
                assert(self.ops@.drop_last() =~= old(self).ops@);
                lemma_token_texts_push(old(self).ops@, Op::Finish);
                lemma_run_push(old(self).ops@, Op::Finish);
            }
            return;
        }
        self.close_node();
        proof! {
            lemma_token_texts_push(old(self).ops@, Op::Finish);
            lemma_run_push(old(self).ops@, Op::Finish);
        };
    }

    /// Closes the open node, one that is open ([`Builder::finish_node`]
    /// checks).
    #[verus_spec(
        requires
            old(self).wf(),
            old(self).open_nodes() > 0,
        ensures
            final(self).wf(),
            final(self).ops() == old(self).ops().push(Op::Finish),
            final(self).open_nodes() + 1 == old(self).open_nodes(),
            old(self).interned_nodes() >= MAX_INTERNED ==> final(self).lookups() == old(
                self,
            ).lookups(),
            final(self).interned_tokens() == old(self).interned_tokens(),
    )]
    fn close_node(&mut self) {
        proof_decl! { let ghost plain = run(self.ops@); }
        let last = self.parents.len() - 1;
        let kind = self.parents[last].0;
        let first = self.parents[last].1;
        proof! {
            assert(self.parents@[last as int].1 == plain.parents[last as int].1);
        }
        let child = self.node(kind, first);
        self.parents.pop();
        self.children.push(child);
        proof! {
            self.ops@ = self.ops@.push(Op::Finish);
            assert(self.ops@.drop_last() =~= old(self).ops@);
            let p = run(self.ops@);
            assert(p.parents =~= plain.parents.drop_last());
            assert(p.children =~= plain.children.take(first as int).push(
                Green::Node { kind: kind.0, children: plain.children.skip(first as int) },
            ));
            assert(self.parents@ =~= old(self).parents@.drop_last());
        };
    }

    /// The intern ids of the children from `first` on, when each has one and
    /// there are at most [`MAX_INTERNED_CHILDREN`]: a node's key.
    #[verus_spec(r =>
        requires
            first <= self.children@.len(),
        ensures
            r matches Some(ids) ==> {
                &&& self.children@.len() - first <= MAX_INTERNED_CHILDREN
                &&& forall|m: int|
                    0 <= m < self.children@.len() - first ==> (#[trigger] self.children@[first
                        + m]).1 == Some(ids[m])
                &&& forall|m: int|
                    self.children@.len() - first <= m < MAX_INTERNED_CHILDREN ==> #[trigger] ids[m]
                        == 0
            },
    )]
    fn child_ids(&self, first: usize) -> Option<[u32; MAX_INTERNED_CHILDREN]> {
        let n = self.children.len() - first;
        if n > MAX_INTERNED_CHILDREN {
            return None;
        }
        let mut ids = [0u32; MAX_INTERNED_CHILDREN];
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                first <= self.children@.len() <= usize::MAX,
                n == self.children@.len() - first,
                n <= MAX_INTERNED_CHILDREN,
                0 <= j <= n,
                forall|m: int|
                    0 <= m < j ==> (#[trigger] self.children@[first + m]).1 == Some(ids[m]),
                forall|m: int| j <= m < MAX_INTERNED_CHILDREN ==> #[trigger] ids[m] == 0,
            decreases n - j,
        ))]
        while j < n {
            ids[j] = self.children[first + j].1?;
            j += 1;
        }
        Some(ids)
    }

    /// Builds the node of `kind` from the children from `first` on,
    /// interning it when it may be. The children go into the node.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            first <= old(self).children@.len(),
        ensures
            final(self).ops == old(self).ops,
            final(self).parents == old(self).parents,
            final(self).children@ == old(self).children@.take(first as int),
            element_view(r.0) == (Green::Node {
                kind: kind.0,
                children: run(old(self).ops@).children.skip(first as int),
            }),
            r.0 is Node,
            final(self).wf_tables(),
            final(self).ids@.take(old(self).ids@.len() as int) == old(self).ids@,
            final(self).ids@.len() >= old(self).ids@.len(),
            r.1 matches Some(id) ==> id < final(self).ids@.len() && final(self).ids@[id as int]
                == element_view(r.0),
            final(self).lookups@ <= old(self).lookups@ + 1,
            old(self).nodes@.len() >= MAX_INTERNED ==> final(self).lookups@ == old(self).lookups@,
            final(self).tokens@ == old(self).tokens@,
    )]
    fn node(&mut self, kind: SyntaxKind, first: usize) -> Child {
        proof_decl! { let ghost plain = run(self.ops@); }
        proof_decl! { let ghost kids = plain.children.skip(first as int); }
        let key_ids = if self.nodes.len() < MAX_INTERNED {
            self.child_ids(first)
        } else {
            None
        };
        match key_ids {
            Some(ids) => {
                let n = self.children.len() - first;
                proof! {
                    lemma_key_names_children(
                        self.children@,
                        plain.children,
                        self.ids@,
                        kind.0,
                        first as int,
                        ids,
                    );
                    self.probes@ = self.probes@ + self.nodes@.len();
                    self.lookups@ = self.lookups@ + 1;
                }
                let key = (kind, n, ids);
                let id = self.next_id;
                let (node, found, interned) =
                    intern_node(&mut self.nodes, key, kind, &mut self.children, first, id);
                if interned {
                    self.next_id = id + 1;
                    proof! {
                        let ids0 = old(self).ids@;
                        let g = node_view(node);
                        lemma_children_views(
                            old(self).children@,
                            plain.children,
                            ids0,
                            first as int,
                        );
                        lemma_tables_grow(self.tokens@, old(self).nodes@, ids0, g);
                        self.ids@ = ids0.push(g);
                        assert(self.ids@.take(ids0.len() as int) =~= ids0);
                        let ids1 = self.ids@;
                        assert(Seq::new(n as nat, |m: int| ids1[ids[m] as int]) =~= Seq::new(
                            n as nat,
                            |m: int| ids0[ids[m] as int],
                        ));
                        assert(node_entry_ok(key, self.nodes@[key], self.ids@));
                        assert(self.nodes@.dom() =~= old(self).nodes@.dom().insert(key));
                    }
                    (NodeOrToken::Node(node), Some(id))
                } else {
                    proof! {
                        assert(self.ids@.take(self.ids@.len() as int) =~= self.ids@);
                    }
                    (NodeOrToken::Node(node), Some(found))
                }
            }
            None => {
                let node = make_node(kind, &mut self.children, first);
                proof! {
                    lemma_children_views(
                        old(self).children@,
                        plain.children,
                        old(self).ids@,
                        first as int,
                    );
                    assert(self.ids@.take(self.ids@.len() as int) =~= self.ids@);
                }
                (NodeOrToken::Node(node), None)
            }
        }
    }

    /// The finished tree: its one root node, or `None` when the starts and
    /// finishes did not leave exactly one node. It is the plain builder's.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            match r {
                Some(n) => plain_root(run(self.ops())) == Some(node_view(n)) && text(node_view(n))
                    == token_texts(self.ops()),
                None => plain_root(run(self.ops())) is None,
            },
    )]
    pub(crate) fn finish(self) -> Option<GreenNode> {
        proof_decl! { let ghost plain = run(self.ops@); }
        proof! {
            lemma_run_texts(self.ops@);
        }
        if !self.parents.is_empty() || self.children.len() != 1 {
            return None;
        }
        let mut children = self.children;
        proof! {
            assert(element_view(children@[0].0) == plain.children[0]);
            assert(children@.last() == children@[0]);
            assert(plain.children =~= seq![plain.children[0]]);
            lemma_texts_one(plain.children[0]);
        }
        match children.pop() {
            Some((NodeOrToken::Node(node), _)) => Some(node),
            _ => None,
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// rowan's green elements, opaque: what a proof knows of one is its
// `Green` view below. Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExGreenNode(GreenNode);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExGreenToken(GreenToken);

// rowan's `enum NodeOrToken<N, T> { Node(N), Token(T) }`: Verus reads its
// variants from rowan.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(N)]
#[verifier::reject_recursive_types(T)]
pub struct ExNodeOrToken<N, T>(NodeOrToken<N, T>);

/// A green element as plain data: a token's kind and text, a node's kind and
/// children. Two elements with one view are the same tree, shared or not.
#[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = "ghost: only the proofs read it"))]
pub ghost enum Green {
    /// A token.
    Token { kind: u16, text: Seq<char> },
    /// A node.
    Node { kind: u16, children: Seq<Green> },
}

/// What a rowan green token is. Trusted (docs/internal/proofs.md): rowan
/// keeps the kind and text it was made with.
pub uninterp spec fn token_view(t: GreenToken) -> Green;

/// What a rowan green node is. Trusted, as [`token_view`].
pub uninterp spec fn node_view(n: GreenNode) -> Green;

/// What a green element is.
pub open spec fn element_view(e: NodeOrToken<GreenNode, GreenToken>) -> Green {
    match e {
        NodeOrToken::Node(n) => node_view(n),
        NodeOrToken::Token(t) => token_view(t),
    }
}

/// One call a builder takes: what [`build`](crate::build) feeds it.
#[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = "ghost: only the proofs read it"))]
pub ghost enum Op {
    /// [`Builder::token`].
    Token { kind: u16, text: Seq<char> },
    /// [`Builder::start_node`].
    Start { kind: u16 },
    /// [`Builder::wrap`].
    Wrap { kind: u16 },
    /// [`Builder::finish_node`].
    Finish,
}

/// A builder with no cache at all: each open node's kind and its first
/// child, and the children, of every open node in turn.
#[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = "ghost: only the proofs read it"))]
pub ghost struct Plain {
    /// Each open node's kind and its first child in `children`.
    pub parents: Seq<(u16, nat)>,
    /// The children of the open nodes, the outermost's first.
    pub children: Seq<Green>,
}

/// One call to the plain builder: a token or a new node is a child of the
/// open node; a wrap, with no node open, opens one around every element
/// built; a finish makes the open node of its children. A finish or a wrap
/// with no node open, or a wrap with one open, changes nothing (the builder
/// refuses them).
pub open spec fn step(s: Plain, op: Op) -> Plain {
    match op {
        Op::Token { kind, text } => Plain {
            children: s.children.push(Green::Token { kind, text }),
            ..s
        },
        Op::Start { kind } => Plain { parents: s.parents.push((kind, s.children.len())), ..s },
        Op::Wrap { kind } => if s.parents.len() == 0 {
            Plain { parents: seq![(kind, 0nat)], ..s }
        } else {
            s
        },
        Op::Finish => if s.parents.len() == 0 {
            s
        } else {
            let (kind, first) = s.parents.last();
            Plain {
                parents: s.parents.drop_last(),
                children: s.children.take(first as int).push(
                    Green::Node { kind, children: s.children.skip(first as int) },
                ),
            }
        },
    }
}

/// The plain builder after `ops`: the tree built with no cache.
pub open spec fn run(ops: Seq<Op>) -> Plain
    decreases ops.len(),
{
    if ops.len() == 0 {
        Plain { parents: Seq::empty(), children: Seq::empty() }
    } else {
        step(run(ops.drop_last()), ops.last())
    }
}

/// The plain builder's tree: its one root node, when no node is open and
/// exactly one is built.
pub open spec fn plain_root(s: Plain) -> Option<Green> {
    if s.parents.len() == 0 && s.children.len() == 1 && s.children[0] is Node {
        Some(s.children[0])
    } else {
        None
    }
}

/// Every open node's first child is in `children`, and none starts before
/// the one it is inside.
pub open spec fn plain_wf(s: Plain) -> bool {
    &&& forall|i: int| 0 <= i < s.parents.len() ==> #[trigger] s.parents[i].1 <= s.children.len()
    &&& forall|i: int, j: int|
        0 <= i < j < s.parents.len() ==> #[trigger] s.parents[i].1 <= #[trigger] s.parents[j].1
}

/// The text of a green element: a token's, or its children's in order.
pub open spec fn text(g: Green) -> Seq<char>
    decreases g, 0int,
{
    match g {
        Green::Token { text, .. } => text,
        Green::Node { children, .. } => texts(children, 0),
    }
}

/// The texts of `gs[i..]`, in order.
pub open spec fn texts(gs: Seq<Green>, i: nat) -> Seq<char>
    decreases gs, gs.len() - i,
{
    if i >= gs.len() {
        Seq::empty()
    } else {
        text(gs[i as int]) + texts(gs, i + 1)
    }
}

/// The texts of the tokens among `ops`, in order: what a tree built by them
/// reads.
pub open spec fn token_texts(ops: Seq<Op>) -> Seq<char>
    decreases ops.len(),
{
    if ops.len() == 0 {
        Seq::empty()
    } else {
        token_texts(ops.drop_last()) + match ops.last() {
            Op::Token { text, .. } => text,
            _ => Seq::empty(),
        }
    }
}

proof fn lemma_texts_suffix(a: Seq<Green>, b: Seq<Green>, j: nat)
    requires
        j <= b.len(),
    ensures
        texts(a + b, a.len() + j) == texts(b, j),
    decreases b.len() - j,
{
    if j < b.len() {
        lemma_texts_suffix(a, b, j + 1);
        assert((a + b)[a.len() + j as int] == b[j as int]);
    }
}

proof fn lemma_texts_concat_from(a: Seq<Green>, b: Seq<Green>, i: nat)
    requires
        i <= a.len(),
    ensures
        texts(a + b, i) == texts(a, i) + texts(b, 0),
    decreases a.len() - i,
{
    if i == a.len() {
        lemma_texts_suffix(a, b, 0);
        assert(texts(a, i) =~= Seq::<char>::empty());
        assert(Seq::<char>::empty() + texts(b, 0) =~= texts(b, 0));
    } else {
        lemma_texts_concat_from(a, b, i + 1);
        assert((a + b)[i as int] == a[i as int]);
        assert(texts(a + b, i) =~= texts(a, i) + texts(b, 0));
    }
}

/// The text of a concatenation is the texts of its parts.
proof fn lemma_texts_concat(a: Seq<Green>, b: Seq<Green>)
    ensures
        texts(a + b, 0) == texts(a, 0) + texts(b, 0),
{
    lemma_texts_concat_from(a, b, 0);
}

/// The text of one element.
proof fn lemma_texts_one(g: Green)
    ensures
        texts(seq![g], 0) == text(g),
{
    assert(texts(seq![g], 1) =~= Seq::<char>::empty());
    assert(text(g) + Seq::<char>::empty() =~= text(g));
}

/// One more call: the plain builder takes one step.
pub proof fn lemma_run_push(ops: Seq<Op>, op: Op)
    ensures
        run(ops.push(op)) == step(run(ops), op),
{
    assert(ops.push(op).drop_last() =~= ops);
}

/// One more call: a token adds its text, any other call none.
pub proof fn lemma_token_texts_push(ops: Seq<Op>, op: Op)
    ensures
        op is Token ==> token_texts(ops.push(op)) == token_texts(ops) + op->Token_text,
        !(op is Token) ==> token_texts(ops.push(op)) == token_texts(ops),
{
    assert(ops.push(op).drop_last() =~= ops);
    assert(token_texts(ops) + Seq::<char>::empty() =~= token_texts(ops));
}

/// The plain builder is well formed after any calls, and its children read
/// the calls' tokens: nodes only group them, so whatever the calls, no byte
/// is lost or added.
pub proof fn lemma_run_texts(ops: Seq<Op>)
    ensures
        plain_wf(run(ops)),
        texts(run(ops).children, 0) == token_texts(ops),
    decreases ops.len(),
{
    if ops.len() == 0 {
        assert(texts(run(ops).children, 0) =~= Seq::<char>::empty());
    } else {
        let before = ops.drop_last();
        lemma_run_texts(before);
        let s = run(before);
        let op = ops.last();
        let t = run(ops);
        assert(t == step(s, op));
        match op {
            Op::Token { kind, text } => {
                let g = Green::Token { kind, text };
                lemma_texts_concat(s.children, seq![g]);
                lemma_texts_one(g);
                assert(s.children.push(g) =~= s.children + seq![g]);
            },
            Op::Start { .. } => {
                assert(token_texts(ops) =~= token_texts(before));
            },
            Op::Wrap { .. } => {
                assert(token_texts(ops) =~= token_texts(before));
            },
            Op::Finish => {
                assert(token_texts(ops) =~= token_texts(before));
                if s.parents.len() > 0 {
                    let (kind, first) = s.parents.last();
                    assert(s.parents[s.parents.len() - 1].1 <= s.children.len());
                    let head = s.children.take(first as int);
                    let tail = s.children.skip(first as int);
                    let g = Green::Node { kind, children: tail };
                    assert(head + tail =~= s.children);
                    lemma_texts_concat(head, tail);
                    lemma_texts_concat(head, seq![g]);
                    lemma_texts_one(g);
                    assert(head.push(g) =~= head + seq![g]);
                    assert forall|i: int| 0 <= i < t.parents.len() implies #[trigger] t.parents[i].1
                        <= t.children.len() by {
                        assert(t.parents[i] == s.parents[i]);
                        assert(s.parents[i].1 <= s.parents[s.parents.len() - 1].1);
                    }
                    assert forall|i: int, j: int|
                        0 <= i < j < t.parents.len() implies #[trigger] t.parents[i].1
                        <= #[trigger] t.parents[j].1 by {
                        assert(t.parents[i] == s.parents[i]);
                        assert(t.parents[j] == s.parents[j]);
                    }
                }
            },
        }
    }
}

/// A child of an open node, and its intern id: a node is interned only
/// when all of its children are.
type Child = (NodeOrToken<GreenNode, GreenToken>, Option<u32>);

/// The intern id of a child.
pub open spec fn child_id(c: Child) -> Option<u32> {
    c.1
}

/// An interned token's key: its kind and text.
type TokenKey<'a> = (SyntaxKind, &'a str);

/// An interned node's key: its kind, how many children it has and their
/// intern ids (0 past them). An id names one interned element for the
/// builder's life, so equal keys are equal nodes.
type NodeKey = (SyntaxKind, usize, [u32; MAX_INTERNED_CHILDREN]);

/// What a [`Table`] holds.
pub(crate) uninterp spec fn table_view<K, V>(t: &Table<K, V>) -> Map<K, V>;

impl<K, V> View for Table<K, V> {
    type V = Map<K, V>;

    closed spec fn view(&self) -> Map<K, V> {
        table_view(self)
    }
}

/// The node of `kind` whose `n` children are the elements `key` names in
/// `ids`.
pub open spec fn node_of(
    kind: u16,
    n: nat,
    key: [u32; MAX_INTERNED_CHILDREN],
    ids: Seq<Green>,
) -> Green {
    Green::Node { kind, children: Seq::new(n, |j: int| ids[key[j] as int]) }
}

/// An interned token is its key's token, under an id that names it.
pub open spec fn token_entry_ok(k: TokenKey<'_>, v: (GreenToken, u32), ids: Seq<Green>) -> bool {
    &&& token_view(v.0) == (Green::Token { kind: k.0.0, text: k.1@ })
    &&& v.1 < ids.len()
    &&& ids[v.1 as int] == token_view(v.0)
}

/// An interned node is the node its key names, under an id that names it.
pub open spec fn node_entry_ok(k: NodeKey, v: (GreenNode, u32), ids: Seq<Green>) -> bool {
    &&& k.1 <= MAX_INTERNED_CHILDREN
    &&& forall|j: int| 0 <= j < k.1 ==> #[trigger] k.2[j] < ids.len()
    &&& node_view(v.0) == node_of(k.0.0, k.1 as nat, k.2, ids)
    &&& v.1 < ids.len()
    &&& ids[v.1 as int] == node_view(v.0)
}

/// Every entry of both tables is what its key says.
pub open spec fn tables_ok<'a>(
    tokens: Map<TokenKey<'a>, (GreenToken, u32)>,
    nodes: Map<NodeKey, (GreenNode, u32)>,
    ids: Seq<Green>,
) -> bool {
    &&& forall|k: TokenKey<'a>| #[trigger]
        tokens.contains_key(k) ==> token_entry_ok(k, tokens[k], ids)
    &&& forall|k: NodeKey| #[trigger] nodes.contains_key(k) ==> node_entry_ok(k, nodes[k], ids)
}

/// The builder's children are the plain builder's, up to sharing: each has
/// its view and is a node when that is, and an interned one's id names it.
pub open spec fn children_match(children: Seq<Child>, plain: Seq<Green>, ids: Seq<Green>) -> bool {
    &&& children.len() == plain.len()
    &&& forall|i: int|
        0 <= i < children.len() ==> #[trigger] element_view(children[i].0) == plain[i]
            && (children[i].0 is Node) == (plain[i] is Node)
    &&& forall|i: int|
        0 <= i < children.len() && (#[trigger] children[i]).1 is Some ==> {
            let id = children[i].1->Some_0;
            id < ids.len() && ids[id as int] == plain[i]
        }
}

/// A new id leaves every child's id naming what it did.
proof fn lemma_children_grow(children: Seq<Child>, plain: Seq<Green>, ids: Seq<Green>, g: Green)
    requires
        children_match(children, plain, ids),
    ensures
        children_match(children, plain, ids.push(g)),
{
    assert forall|i: int|
        0 <= i < children.len() && (#[trigger] children[i]).1 is Some implies {
            let id = children[i].1->Some_0;
            id < ids.push(g).len() && ids.push(g)[id as int] == plain[i]
        } by {}
}

/// A new id leaves every entry naming what it did.
proof fn lemma_tables_grow<'a>(
    tokens: Map<TokenKey<'a>, (GreenToken, u32)>,
    nodes: Map<NodeKey, (GreenNode, u32)>,
    ids: Seq<Green>,
    g: Green,
)
    requires
        tables_ok(tokens, nodes, ids),
    ensures
        tables_ok(tokens, nodes, ids.push(g)),
{
    let ids2 = ids.push(g);
    assert forall|k: TokenKey<'a>| #[trigger] tokens.contains_key(k) implies token_entry_ok(
        k,
        tokens[k],
        ids2,
    ) by {
        assert(token_entry_ok(k, tokens[k], ids));
    }
    assert forall|k: NodeKey| #[trigger] nodes.contains_key(k) implies node_entry_ok(
        k,
        nodes[k],
        ids2,
    ) by {
        assert(node_entry_ok(k, nodes[k], ids));
        assert(node_of(k.0.0, k.1 as nat, k.2, ids2) =~= node_of(k.0.0, k.1 as nat, k.2, ids)) by {
            assert(Seq::new(k.1 as nat, |j: int| ids2[k.2[j] as int]) =~= Seq::new(
                k.1 as nat,
                |j: int| ids[k.2[j] as int],
            ));
        }
    }
}

/// A key of the children's ids names the children: the node it keys is the
/// node of those children.
proof fn lemma_key_names_children(
    children: Seq<Child>,
    plain: Seq<Green>,
    ids: Seq<Green>,
    kind: u16,
    first: int,
    key: [u32; MAX_INTERNED_CHILDREN],
)
    requires
        children_match(children, plain, ids),
        0 <= first <= children.len(),
        children.len() - first <= MAX_INTERNED_CHILDREN,
        forall|m: int|
            0 <= m < children.len() - first ==> (#[trigger] children[first + m]).1 == Some(
                key[m],
            ),
    ensures
        forall|j: int| 0 <= j < children.len() - first ==> #[trigger] key[j] < ids.len(),
        node_of(kind, (children.len() - first) as nat, key, ids) == (Green::Node {
            kind,
            children: plain.skip(first),
        }),
{
    let n = children.len() - first;
    assert forall|j: int| 0 <= j < n implies #[trigger] key[j] < ids.len() && ids[key[j] as int]
        == plain[first + j] by {
        assert(children[first + j].1 == Some(key[j]));
    }
    assert(Seq::new(n as nat, |j: int| ids[key[j] as int]) =~= plain.skip(first));
}

/// The views of the children from `first` on are the plain builder's.
proof fn lemma_children_views(children: Seq<Child>, plain: Seq<Green>, ids: Seq<Green>, first: int)
    requires
        children_match(children, plain, ids),
        0 <= first <= children.len(),
    ensures
        children.skip(first).map_values(|c: Child| element_view(c.0)) == plain.skip(first),
{
    assert(children.skip(first).map_values(|c: Child| element_view(c.0)) =~= plain.skip(first));
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "the type invariant of Verus matches the impl's generics"
)]
impl<'a> Builder<'a> {
    /// The calls so far.
    pub closed spec fn ops(&self) -> Seq<Op> {
        self.ops@
    }

    /// Lookups in the tables so far.
    pub closed spec fn lookups(&self) -> nat {
        self.lookups@
    }

    /// The entries the lookups so far could walk, at most: the size of the
    /// table at each.
    pub closed spec fn probes(&self) -> nat {
        self.probes@
    }

    /// How many tokens are interned.
    pub closed spec fn interned_tokens(&self) -> nat {
        self.tokens@.len()
    }

    /// How many nodes are interned.
    pub closed spec fn interned_nodes(&self) -> nat {
        self.nodes@.len()
    }

    /// How many nodes are open.
    pub closed spec fn open_nodes(&self) -> nat {
        run(self.ops@).parents.len()
    }

    /// The tables: each holds at most [`MAX_INTERNED`] entries, each the
    /// element its key says, under an id that names it; each lookup walked a
    /// table of fewer than [`MAX_INTERNED`] entries.
    closed spec fn wf_tables(&self) -> bool {
        let ids = self.ids@;
        &&& ids.len() == self.next_id
        &&& self.tokens@.len() <= MAX_INTERNED
        &&& self.nodes@.len() <= MAX_INTERNED
        &&& self.next_id <= self.tokens@.len() + self.nodes@.len()
        &&& tables_ok(self.tokens@, self.nodes@, ids)
        &&& self.probes@ <= MAX_INTERNED * self.lookups@
    }

    /// The builder is the plain builder after its calls, up to sharing, and
    /// its tables are well formed.
    pub closed spec fn wf(&self) -> bool {
        let plain = run(self.ops@);
        &&& plain_wf(plain)
        &&& self.parents@.len() == plain.parents.len()
        &&& forall|i: int|
            0 <= i < self.parents@.len() ==> (#[trigger] self.parents@[i]).0.0 == plain.parents[i].0
                && self.parents@[i].1 == plain.parents[i].1
        &&& children_match(self.children@, plain.children, self.ids@)
        &&& self.wf_tables()
        &&& self.lookups@ <= self.ops@.len()
    }
}

} // verus!

#[cfg(test)]
impl Builder<'_> {
    /// How many tokens and nodes are interned.
    fn interned(&self) -> (usize, usize) {
        (self.tokens.map.len(), self.nodes.map.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WORD: SyntaxKind = SyntaxKind(1);
    const NAME: SyntaxKind = SyntaxKind(2);
    const ROOT: SyntaxKind = SyntaxKind(3);

    /// A child's identity: the address of its data.
    fn address(child: &NodeOrToken<GreenNode, GreenToken>) -> usize {
        match child {
            NodeOrToken::Node(node) => std::ptr::from_ref::<rowan::GreenNodeData>(node) as usize,
            NodeOrToken::Token(token) => {
                std::ptr::from_ref::<rowan::GreenTokenData>(token) as usize
            }
        }
    }

    fn ptr(node: &GreenNode, i: usize) -> usize {
        address(
            &node
                .children()
                .nth(i)
                .unwrap_or_else(|| panic!("child {i}"))
                .to_owned(),
        )
    }

    #[test]
    fn repeated_tokens_and_small_nodes_are_shared() {
        let mut b = Builder::new(0);
        b.start_node(ROOT);
        for _ in 0..3 {
            b.start_node(NAME);
            b.token(WORD, "a");
            b.finish_node();
        }
        b.finish_node();
        let root = b.finish().unwrap_or_else(|| panic!("one root"));
        assert_eq!(root.to_string(), "aaa");
        assert_eq!(ptr(&root, 0), ptr(&root, 1));
        assert_eq!(ptr(&root, 1), ptr(&root, 2));
    }

    #[test]
    fn past_the_cap_nothing_is_looked_up_or_interned() {
        let names: Vec<String> = (0..MAX_INTERNED + 100).map(|i| format!("n{i}")).collect();
        let mut b = Builder::new(0);
        b.start_node(ROOT);
        for name in &names {
            b.start_node(NAME);
            b.token(WORD, name);
            b.finish_node();
        }
        // Once a table is full it is not consulted: a name interned before
        // the cap is built anew too, so no lookup walks a full table.
        for name in [&names[0], &names[MAX_INTERNED + 50]] {
            b.start_node(NAME);
            b.token(WORD, name);
            b.finish_node();
        }
        assert_eq!(b.interned(), (MAX_INTERNED, MAX_INTERNED));
        b.finish_node();
        let root = b.finish().unwrap_or_else(|| panic!("one root"));
        assert_eq!(
            root.to_string(),
            names.concat() + &names[0] + &names[MAX_INTERNED + 50]
        );
        let n = names.len();
        assert_ne!(ptr(&root, 0), ptr(&root, n));
        assert_ne!(ptr(&root, MAX_INTERNED + 50), ptr(&root, n + 1));
        // Below the cap, a repeated name and its node are shared.
        let mut b = Builder::new(0);
        b.start_node(ROOT);
        for name in [&names[0], &names[1], &names[0]] {
            b.start_node(NAME);
            b.token(WORD, name);
            b.finish_node();
        }
        b.finish_node();
        let root = b.finish().unwrap_or_else(|| panic!("one root"));
        assert_eq!(ptr(&root, 0), ptr(&root, 2));
    }

    #[test]
    fn unbalanced_builds_have_no_root() {
        let mut b = Builder::new(0);
        b.start_node(ROOT);
        assert!(b.finish().is_none());
        let mut b = Builder::new(0);
        b.token(WORD, "a");
        assert!(b.finish().is_none());
        assert!(Builder::new(0).finish().is_none());
        // A close with no node open is ignored, as the plain builder does.
        let mut b = Builder::new(0);
        b.finish_node();
        b.start_node(ROOT);
        b.token(WORD, "a");
        b.finish_node();
        b.finish_node();
        let root = b.finish().unwrap_or_else(|| panic!("one root"));
        assert_eq!(root.to_string(), "a");
    }
}
