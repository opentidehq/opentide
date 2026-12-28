//! What the groups of a state hold does not say where a pattern without back
//! references leads: from two states at one place its outcomes stand at the
//! same places, in the same order.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    State, Tree, Want, and_go_on, and_hold, and_meet, and_then, each, elsewhere, first_of,
    leads_here, less, numbers, outcomes, passes, room, wanted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use crate::tree::{Node, tree_of};

verus! {

/// Whether a pattern has no back reference.
pub(super) open(super) spec fn is_free(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Back(_, _) => false,
        Tree::Row(a, b) | Tree::Either(a, b) | Tree::Both(a, b) => is_free(*a) && is_free(*b),
        Tree::Group(_, a)
        | Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _)
        | Tree::Not(a) => is_free(*a),
        _ => true,
    }
}

/// Whether none of its parts is one.
pub(crate) open(crate) spec fn are_free(of: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Back)
}

/// Then no part has one in it.
pub(super) proof fn lemma_free(of: Seq<Node>, i: nat)
    requires
        are_free(of),
    ensures
        is_free(tree_of(of, i)),
    decreases i,
{
    assert(is_free(Tree::Empty));
    if i < of.len() {
        match of[i as int] {
            Node::Row(a, b) | Node::Either(a, b) | Node::Both(a, b) => {
                if a < i {
                    lemma_free(of, a as nat);
                }
                if b < i {
                    lemma_free(of, b as nat);
                }
            },
            Node::Group(_, a)
            | Node::Repeat(a, _, _, _, _)
            | Node::Atomic(a)
            | Node::Ahead(a, _)
            | Node::Behind(a, _, _, _)
            | Node::Not(a) => {
                if a < i {
                    lemma_free(of, a as nat);
                }
            },
            _ => {},
        }
    }
}

/// Whether two lists of states stand at the same places, none before this one.
pub(super) open(super) spec fn alike(a: Seq<State>, b: Seq<State>, from: nat) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> from <= (#[trigger] a[i]).at && a[i].at == b[i].at
}

/// Then the first that is wanted stands at one place.
pub(super) proof fn lemma_first_alike(a: Seq<State>, b: Seq<State>, from: nat, want: Want)
    requires
        alike(a, b, from),
    ensures
        match first_of(a, want) {
            Some(x) => first_of(b, want) is Some && x.at == first_of(b, want)->0.at && from <= x.at,
            None => first_of(b, want) is None,
        },
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[0].at == b[0].at);
        assert(wanted(want, a[0]) == wanted(want, b[0]));
        assert forall|i: int| 0 <= i < a.skip(1).len() implies from <= (#[trigger] a.skip(1)[i]).at
            && a.skip(1)[i].at == b.skip(1)[i].at by {
            assert(a.skip(1)[i] == a[i + 1]);
        }
        lemma_first_alike(a.skip(1), b.skip(1), from, want);
    }
}

/// One list behind another.
pub(super) proof fn lemma_add_alike(
    a: Seq<State>,
    b: Seq<State>,
    c: Seq<State>,
    d: Seq<State>,
    from: nat,
)
    requires
        alike(a, b, from),
        alike(c, d, from),
    ensures
        alike(a + c, b + d, from),
{
    assert forall|i: int| 0 <= i < (a + c).len() implies from <= (#[trigger] (a + c)[i]).at && (a
        + c)[i].at == (b + d)[i].at by {
        if i < a.len() {
            assert((a + c)[i] == a[i]);
        } else {
            assert((a + c)[i] == c[i - a.len()]);
        }
    }
}

/// From a later place on, or an earlier one.
pub(super) proof fn lemma_sooner(a: Seq<State>, b: Seq<State>, from: nat, sooner: nat)
    requires
        alike(a, b, from),
        sooner <= from,
    ensures
        alike(a, b, sooner),
{
    assert forall|i: int| 0 <= i < a.len() implies sooner <= (#[trigger] a[i]).at && a[i].at
        == b[i].at by {}
}

/// What each leads to.
proof fn lemma_each_alike(
    a: Seq<State>,
    b: Seq<State>,
    f: spec_fn(State) -> Seq<State>,
    g: spec_fn(State) -> Seq<State>,
    from: nat,
)
    requires
        alike(a, b, from),
        forall|x: State, y: State|
            x.at == y.at && from <= x.at ==> alike(#[trigger] f(x), #[trigger] g(y), from),
    ensures
        alike(each(a, f), each(b, g), from),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[0].at == b[0].at);
        assert(alike(f(a[0]), g(b[0]), from));
        assert forall|i: int| 0 <= i < a.skip(1).len() implies from <= (#[trigger] a.skip(1)[i]).at
            && a.skip(1)[i].at == b.skip(1)[i].at by {
            assert(a.skip(1)[i] == a[i + 1]);
        }
        lemma_each_alike(a.skip(1), b.skip(1), f, g, from);
        lemma_add_alike(f(a[0]), g(b[0]), each(a.skip(1), f), each(b.skip(1), g), from);
    }
}

/// The places where some outcomes do not end.
proof fn lemma_elsewhere_alike(
    a: Seq<State>,
    b: Seq<State>,
    x: State,
    y: State,
    from: nat,
    to: nat,
    size: nat,
)
    requires
        alike(a, b, from),
        x.at == y.at,
        from <= to,
    ensures
        alike(elsewhere(a, x, to, size), elsewhere(b, y, to, size), from),
    decreases size + 1 - to,
{
    if to <= size {
        lemma_first_alike(a, b, from, Want::EndsAt(to));
        lemma_elsewhere_alike(a, b, x, y, from, to + 1, size);
        let none = first_of(a, Want::EndsAt(to)) is None;
        let here = |st: State|
            if none {
                seq![State { at: to, groups: st.groups }]
            } else {
                Seq::empty()
            };
        lemma_add_alike(
            here(x),
            here(y),
            elsewhere(a, x, to + 1, size),
            elsewhere(b, y, to + 1, size),
            from,
        );
    }
}

/// The places behind a number.
pub(super) proof fn lemma_numbers_alike(
    s: Text,
    x: State,
    y: State,
    low: nat,
    high: nat,
    wide: nat,
    many: nat,
)
    requires
        x.at == y.at,
    ensures
        alike(numbers(s, x, low, high, wide, many), numbers(s, y, low, high, wide, many), x.at),
    decreases s.len() + 1 - x.at - many,
{
    if x.at + many <= s.len() {
        lemma_numbers_alike(s, x, y, low, high, wide, many + 1);
        let (p, q) = (
            numbers(s, x, low, high, wide, many + 1),
            numbers(s, y, low, high, wide, many + 1),
        );
        let here = |st: State| seq![State { at: st.at + many, groups: st.groups }];
        lemma_add_alike(here(x), here(y), p, q, x.at);
        lemma_add_alike(Seq::empty(), Seq::empty(), p, q, x.at);
    }
}

/// Whether a pattern leads here from an earlier place.
proof fn lemma_here_alike(a: Tree, s: Text, x: State, y: State, from: nat, least: nat)
    requires
        is_free(a),
        x.at == y.at,
    ensures
        leads_here(a, s, x, from, least) == leads_here(a, s, y, from, least),
    decreases a, x.at + 1 - from, 1nat,
{
    if from + least <= x.at {
        let (p, q) = (State { at: from, groups: x.groups }, State { at: from, groups: y.groups });
        lemma_outcomes_alike(a, s, p, q);
        lemma_first_alike(outcomes(a, s, p), outcomes(a, s, q), from, Want::EndsAt(x.at));
        lemma_here_alike(a, s, x, y, from + 1, least);
    }
}

/// Where a pattern leads.
pub(super) proof fn lemma_outcomes_alike(t: Tree, s: Text, x: State, y: State)
    requires
        is_free(t),
        x.at == y.at,
    ensures
        alike(outcomes(t, s, x), outcomes(t, s, y), x.at),
    decreases t, 0nat, 0nat,
{
    match t {
        Tree::Row(a, b) => {
            lemma_outcomes_alike(*a, s, x, y);
            let then = and_then(*b, s);
            assert forall|p: State, q: State| p.at == q.at && x.at <= p.at implies alike(
                #[trigger] then(p),
                #[trigger] then(q),
                x.at,
            ) by {
                lemma_outcomes_alike(*b, s, p, q);
                lemma_sooner(outcomes(*b, s, p), outcomes(*b, s, q), p.at, x.at);
            }
            lemma_each_alike(outcomes(*a, s, x), outcomes(*a, s, y), then, then, x.at);
        },
        Tree::Either(a, b) => {
            lemma_outcomes_alike(*a, s, x, y);
            lemma_outcomes_alike(*b, s, x, y);
            lemma_add_alike(
                outcomes(*a, s, x),
                outcomes(*a, s, y),
                outcomes(*b, s, x),
                outcomes(*b, s, y),
                x.at,
            );
        },
        Tree::Group(None, a) => {
            lemma_outcomes_alike(*a, s, x, y);
        },
        Tree::Group(Some(number), a) => {
            lemma_outcomes_alike(*a, s, x, y);
            let then = and_hold(number, x.at);
            lemma_each_alike(outcomes(*a, s, x), outcomes(*a, s, y), then, then, x.at);
        },
        Tree::Repeat(a, least, most, how, once) => {
            lemma_passes_alike(*a, s, least, most, how is Lazy, once, false, x, y);
            lemma_first_alike(
                passes(*a, s, least, most, how is Lazy, once, false, x),
                passes(*a, s, least, most, how is Lazy, once, false, y),
                x.at,
                Want::Any,
            );
        },
        Tree::Atomic(a) | Tree::Ahead(a, _) => {
            lemma_outcomes_alike(*a, s, x, y);
            lemma_first_alike(outcomes(*a, s, x), outcomes(*a, s, y), x.at, Want::Any);
        },
        Tree::Behind(a, _, least, most) => {
            let from = if most <= x.at {
                (x.at - most) as nat
            } else {
                0
            };
            lemma_here_alike(*a, s, x, y, from, least);
        },
        Tree::Both(a, b) => {
            lemma_outcomes_alike(*a, s, x, y);
            lemma_outcomes_alike(*b, s, x, y);
            let (c, d) = (outcomes(*b, s, x), outcomes(*b, s, y));
            let (f, g) = (and_meet(c), and_meet(d));
            assert forall|p: State, q: State| p.at == q.at && x.at <= p.at implies alike(
                #[trigger] f(p),
                #[trigger] g(q),
                x.at,
            ) by {
                lemma_first_alike(c, d, x.at, Want::EndsAt(p.at));
            }
            lemma_each_alike(outcomes(*a, s, x), outcomes(*a, s, y), f, g, x.at);
        },
        Tree::Not(a) => {
            lemma_outcomes_alike(*a, s, x, y);
            lemma_elsewhere_alike(
                outcomes(*a, s, x),
                outcomes(*a, s, y),
                x,
                y,
                x.at,
                x.at,
                s.len(),
            );
        },
        Tree::Number(low, high, wide) => {
            lemma_numbers_alike(s, x, y, low, high, wide, 1);
        },
        _ => {},
    }
}

/// Where the passes of a repetition lead.
pub(super) proof fn lemma_passes_alike(
    a: Tree,
    s: Text,
    least: nat,
    most: Option<nat>,
    lazy: bool,
    once: bool,
    later: bool,
    x: State,
    y: State,
)
    requires
        is_free(a),
        x.at == y.at,
    ensures
        alike(
            passes(a, s, least, most, lazy, once, later, x),
            passes(a, s, least, most, lazy, once, later, y),
            x.at,
        ),
    decreases a, room(s, x.at), 2nat,
{
    if most != Some(0nat) {
        lemma_outcomes_alike(a, s, x, y);
        let then = and_go_on(a, s, least, most, lazy, once, later, x.at);
        assert forall|p: State, q: State| p.at == q.at && x.at <= p.at implies alike(
            #[trigger] then(p),
            #[trigger] then(q),
            x.at,
        ) by {
            if x.at < p.at && p.at <= s.len() {
                let (l, m) = (less(Some(least))->0, less(most));
                lemma_passes_alike(a, s, l, m, lazy, once, true, p, q);
                lemma_sooner(
                    passes(a, s, l, m, lazy, once, true, p),
                    passes(a, s, l, m, lazy, once, true, q),
                    p.at,
                    x.at,
                );
            }
        }
        let (p, q) = (outcomes(a, s, x), outcomes(a, s, y));
        lemma_each_alike(p, q, then, then, x.at);
        lemma_add_alike(seq![x], seq![y], each(p, then), each(q, then), x.at);
        lemma_add_alike(each(p, then), each(q, then), seq![x], seq![y], x.at);
    }
}

} // verus!
