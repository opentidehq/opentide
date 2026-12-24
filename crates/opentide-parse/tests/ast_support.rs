//! The typed AST's child accessors ([`support`]) against rowan's own
//! results, and the work they do: they step with `first_child` and
//! `next_sibling`, so a read that stops at its match makes no node past it
//! (rowan's `children()` makes the next sibling's node, an allocation,
//! before it hands out the one before it).
//!
//! What the tests here cannot hold is that last property. The work count
//! below is the nodes each read hands to `cast`, one per node it steps over,
//! and rowan's `SyntaxNodeChildren::next` makes the next sibling eagerly but
//! yields only the current node, so `children().filter_map(N::cast).nth(n)`
//! casts exactly the nodes these accessors cast. A return to lookahead
//! iteration (an extra node, an allocation, on every read) passes every test
//! in this file. Only the allocation budgets hold it
//! (`cargo xtask throughput`, `tests/bench/instructions.toml`, the
//! `*_allocations` rows, within 2 calls): the workspace forbids `unsafe`, so
//! there is no counting allocator here. What the count does catch is an
//! eager collect or a node cast twice.

use opentide_parse::ast::{AstChildren, AstNode, support};
use rowan::{GreenNodeBuilder, Language, NodeOrToken, SyntaxKind, SyntaxNode, SyntaxToken};
use std::cell::Cell;

thread_local! {
    /// The nodes handed to [`Item::cast`] on this thread (tests run in parallel).
    static CASTS: Cell<usize> = const { Cell::new(0) };
}

/// The casts `work` makes.
fn casts<T>(work: impl FnOnce() -> T) -> (T, usize) {
    let before = CASTS.with(Cell::get);
    let value = work();
    (value, CASTS.with(Cell::get) - before)
}

const WS: SyntaxKind = SyntaxKind(0);
const WORD: SyntaxKind = SyntaxKind(1);
const SEMI: SyntaxKind = SyntaxKind(2);
const ROOT: SyntaxKind = SyntaxKind(3);
const ITEM: SyntaxKind = SyntaxKind(4);
const GROUP: SyntaxKind = SyntaxKind(5);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Toy {}

impl Language for Toy {
    type Kind = SyntaxKind;
    fn kind_from_raw(raw: SyntaxKind) -> SyntaxKind {
        raw
    }
    fn kind_to_raw(kind: SyntaxKind) -> SyntaxKind {
        kind
    }
}

type Node = SyntaxNode<Toy>;
type Token = SyntaxToken<Toy>;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Item(Node);

impl AstNode for Item {
    type Language = Toy;
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ITEM
    }
    fn cast(syntax: Node) -> Option<Self> {
        CASTS.with(|casts| casts.set(casts.get() + 1));
        Self::can_cast(syntax.kind()).then_some(Self(syntax))
    }
    fn syntax(&self) -> &Node {
        &self.0
    }
}

/// `ROOT`: `WS ITEM(a) GROUP SEMI ITEM(b) WORD WS ITEM(c) GROUP`, with
/// nodes and tokens mixed, and an `ITEM` that holds a `GROUP` and a token.
fn tree() -> Node {
    let mut b = GreenNodeBuilder::new();
    b.start_node(ROOT);
    b.token(WS, " ");
    for (text, group) in [("a", false), ("b", true), ("c", false)] {
        b.start_node(ITEM);
        b.token(WORD, text);
        if group {
            b.start_node(GROUP);
            b.finish_node();
        }
        b.finish_node();
        if text == "a" {
            b.start_node(GROUP);
            b.finish_node();
            b.token(SEMI, ";");
        }
        if text == "b" {
            b.token(WORD, "w");
            b.token(WS, " ");
        }
    }
    b.start_node(GROUP);
    b.finish_node();
    b.finish_node();
    Node::new_root(b.finish())
}

fn items(parent: &Node) -> Vec<Item> {
    parent.children().filter_map(Item::cast).collect()
}

#[test]
fn children_are_rowans_in_order() {
    let root = tree();
    let ours: Vec<_> = support::children::<Item>(&root).collect();
    assert_eq!(ours, items(&root));
    let texts: Vec<_> = ours.iter().map(|i| i.syntax().text().to_string()).collect();
    assert_eq!(texts, ["a", "b", "c"]);
}

#[test]
fn child_and_nth_child_agree_with_rowan() {
    let root = tree();
    let expected = items(&root);
    assert_eq!(support::child::<Item>(&root), expected.first().cloned());
    for n in 0..=expected.len() + 2 {
        assert_eq!(
            support::nth_child::<Item>(&root, n),
            expected.get(n).cloned(),
            "nth_child({n})"
        );
    }
    // Past the end is `None`, not a panic, and on a node with no children.
    assert_eq!(support::nth_child::<Item>(&root, usize::MAX), None);
    let leaf = root.children().find(|n| n.kind() == GROUP).unwrap();
    assert_eq!(support::child::<Item>(&leaf), None);
}

#[test]
fn token_in_matches_rowan_across_nodes_and_tokens() {
    let root = tree();
    let first = |kinds: &[SyntaxKind]| -> Option<Token> {
        root.children_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .find(|t| kinds.contains(&t.kind()))
    };
    for kinds in [
        &[WS][..],
        &[WORD],
        &[SEMI],
        &[SEMI, WORD],
        &[ROOT],
        &[ITEM],
        &[],
    ] {
        assert_eq!(support::token_in(&root, kinds), first(kinds), "{kinds:?}");
    }
    // A token under a child is not directly under the parent.
    let item = Item::cast(root.children().find(|n| n.kind() == ITEM).unwrap()).unwrap();
    assert_eq!(support::token(item.syntax(), WORD).unwrap().text(), "a");
    assert_eq!(support::token(&root, WORD).unwrap().text(), "w");
}

/// Every token of the kinds directly under the parent, in order: the `;` and
/// the `w` of the root, not the words under its items.
#[test]
fn tokens_in_is_every_token_of_the_kinds_directly_under_the_parent() {
    let root = tree();
    let texts = |kinds: &[SyntaxKind]| -> Vec<String> {
        support::tokens_in(&root, kinds)
            .iter()
            .map(|t| t.text().to_owned())
            .collect()
    };
    assert_eq!(texts(&[SEMI, WORD]), [";", "w"]);
    assert_eq!(texts(&[WORD]), ["w"]);
    assert_eq!(texts(&[WS]), [" ", " "]);
    assert_eq!(texts(&[ITEM]), [] as [String; 0]);
    assert_eq!(texts(&[]), [] as [String; 0]);
}

/// The bounds of a field that shares its token kind with another: `START`
/// and `END` are the node's, and a missing mark leaves nothing, but for
/// `after_any`.
#[test]
fn tokens_between_reads_only_what_stands_in_its_bounds() {
    let mut b = GreenNodeBuilder::new();
    b.start_node(ROOT);
    for (kind, text) in [(WORD, "a"), (SEMI, ";"), (WORD, "b"), (WORD, "c")] {
        b.token(kind, text);
    }
    b.finish_node();
    let root = Node::new_root(b.finish());
    let semi = || support::token(&root, SEMI);
    let none = || support::token(&root, WS);
    let words = |bounds| -> String {
        support::tokens_between(&root, bounds, &[WORD])
            .iter()
            .map(|token| token.text().to_owned())
            .collect()
    };
    assert_eq!(words(support::START..support::END), "abc");
    assert_eq!(words(support::after(semi())..support::END), "bc");
    assert_eq!(words(support::after_any(semi())..support::END), "bc");
    assert_eq!(words(support::START..support::before(semi())), "a");
    assert_eq!(words(support::after(none())..support::END), "");
    assert_eq!(words(support::after_any(none())..support::END), "abc");
    assert_eq!(words(support::START..support::before(none())), "");
    let first = support::token_between(&root, support::after(semi())..support::END, &[WORD]);
    assert_eq!(
        first.map(|token| token.text().to_owned()).as_deref(),
        Some("b")
    );
}

#[test]
fn an_exhausted_iterator_stays_exhausted() {
    let root = tree();
    let mut children = support::children::<Item>(&root);
    assert_eq!(children.by_ref().count(), 3);
    for _ in 0..3 {
        assert_eq!(children.next(), None);
    }
    let empty = root.children().find(|n| n.kind() == GROUP).unwrap();
    let mut none = support::children::<Item>(&empty);
    assert_eq!(none.next(), None);
    assert_eq!(none.next(), None);
}

#[test]
fn clones_step_independently() {
    let root = tree();
    let mut a = support::children::<Item>(&root);
    let first = a.next().unwrap();
    let mut b: AstChildren<Item> = a.clone();
    let second = a.next().unwrap();
    // The clone was cut after the first: it still yields the second.
    assert_eq!(b.next().as_ref(), Some(&second));
    assert_ne!(first, second);
    assert_eq!(
        a.next().map(|i| i.syntax().text().to_string()).as_deref(),
        Some("c")
    );
    assert_eq!(
        b.next().map(|i| i.syntax().text().to_string()).as_deref(),
        Some("c")
    );
    assert_eq!(a.next(), None);
    assert_eq!(b.next(), None);
}

/// The work count: a read casts the nodes up to its match, and each node
/// once. It does not prove that no node is made past the match (see the
/// header): the allocation budgets hold that.
#[test]
fn accessors_cast_each_node_up_to_their_match_once() {
    let root = tree();
    // Node children in order: ITEM(a), GROUP, ITEM(b), ITEM(c), GROUP.
    let nodes = root.children().count();
    assert_eq!(nodes, 5);

    let (first, n) = casts(|| support::child::<Item>(&root));
    assert!(first.is_some());
    assert_eq!(n, 1, "child cast {n} nodes");

    let (second, n) = casts(|| support::nth_child::<Item>(&root, 1));
    assert!(second.is_some());
    assert_eq!(n, 3, "nth_child(1) cast {n} nodes: ITEM, GROUP, ITEM");

    let (third, n) = casts(|| support::nth_child::<Item>(&root, 2));
    assert!(third.is_some());
    assert_eq!(n, 4, "nth_child(2) cast {n} nodes");

    // Past the end: every node once, none twice.
    let (none, n) = casts(|| support::nth_child::<Item>(&root, 9));
    assert!(none.is_none());
    assert_eq!(n, nodes, "nth_child past the end cast {n} nodes");

    // Walking all of them casts each once.
    let (all, n) = casts(|| support::children::<Item>(&root).count());
    assert_eq!(all, 3);
    assert_eq!(n, nodes, "children cast {n} nodes");

    // A token read casts nothing.
    let (semi, n) = casts(|| support::token(&root, SEMI));
    assert!(semi.is_some());
    assert_eq!(n, 0);
}
