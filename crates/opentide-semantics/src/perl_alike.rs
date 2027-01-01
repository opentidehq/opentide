//! A Kusto pattern finds the same places whether or not something asks what its
//! groups hold: `(…)` read as `(?:…)` changes no outcome's place.

use vstd::prelude::*;

use crate::pattern::{
    How, State, Tree, Want, all_matches, and_go_on, and_hold, and_meet, and_then, behind_pass,
    captures, each, elsewhere, first_of, leads_here, less, matches_from, narrowest, numbers, only,
    outcomes, passes, widest,
};
use crate::perl::{
    Flags, Kept, Met, Quoted, agreed, alternatives, alternatives_is, at, enclosed, enclosed_is,
    fixed, has_lazy, keeping, may_repeat, part, part_is, read_perl, repeated, repeats_group, row,
    row_is, then, then_is, unquoted,
};
use crate::text::Asks;
use crate::text::{read_pattern, regex_matches};
use crate::value::Text;
use crate::words::{Case, Dialect};

verus! {

// ------------------------------------------------------------------ no reference to a group
/// Whether nothing in it refers back to a group.
pub open spec fn no_back(t: Tree) -> bool
    decreases t,
{
    match t {
        // Nor does it hold what only Lucene writes.
        Tree::Back(_, _) | Tree::Both(_, _) | Tree::Not(_) | Tree::Number(..) => false,
        Tree::Row(a, b) | Tree::Either(a, b) => no_back(*a) && no_back(*b),
        Tree::Group(_, a)
        | Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _) => no_back(*a),
        _ => true,
    }
}

/// What a reading says of the references: one that was met stays met, and a tree
/// that was read without one has none.
pub open spec fn tells(before: Met, t: Tree, after: Met) -> bool {
    &&& before.refers ==> after.refers
    &&& !after.refers ==> no_back(t)
}

proof fn lemma_alternatives(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met)
    ensures
        alternatives(d, p, i, f, met) matches Some((t, _, after)) ==> tells(met, t, after),
    decreases p.len() - i, 2nat,
{
    alternatives_is(d, p, i, f, met);
    lemma_row(d, p, i, f, met, true);
    if let Some((a, j, g, next)) = row(d, p, i, f, met, true) {
        if at(p, j) == Some('|') && j >= i {
            lemma_alternatives(d, p, j + 1, g, next);
        }
    }
}

proof fn lemma_enclosed(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met)
    ensures
        enclosed(d, p, i, f, met) matches Some((t, _, after)) ==> tells(met, t, after),
    decreases p.len() - i, 3nat,
{
    enclosed_is(d, p, i, f, met);
    lemma_alternatives(d, p, i, f, met);
}

proof fn lemma_part(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met)
    ensures
        part(d, p, i, f, met) matches Some((t, _, after)) ==> tells(met, t, after),
    decreases p.len() - i, 0nat,
{
    part_is(d, p, i, f, met);
    if at(p, i) == Some('(') {
        if let Some((of, j)) = crate::perl::opened(d, p, i) {
            if i < j <= p.len() {
                if let Some(within) = crate::perl::opening(of, met) {
                    lemma_enclosed(d, p, j, f, within);
                }
            }
        }
    }
}

proof fn lemma_row(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met, first: bool)
    ensures
        row(d, p, i, f, met, first) matches Some((t, _, _, after)) ==> tells(met, t, after),
    decreases p.len() - i, 1nat,
{
    row_is(d, p, i, f, met, first);
    if let Some(i1) = crate::perl::passed(d, p, i, f) {
        if i1 >= i && !(i1 >= p.len() || at(p, i1) == Some('|') || at(p, i1) == Some(')')) {
            if crate::perl::starts_flags(p, i1) {
                if let Some((g, j)) = crate::perl::flags(d, p, i1 + 2, f, true, false) {
                    if j >= i1 + 2 && j < p.len() {
                        if at(p, j) == Some(')') {
                            lemma_row(d, p, j + 1, g, met, first);
                        } else {
                            lemma_enclosed(d, p, j + 1, g, met);
                            if let Some((t, k, next)) = enclosed(d, p, j + 1, g, met) {
                                if i1 < k <= p.len() {
                                    lemma_then(d, p, k, f, next, t);
                                }
                            }
                        }
                    }
                }
            } else {
                lemma_part(d, p, i1, f, met);
                if let Some((t, k, next)) = part(d, p, i1, f, met) {
                    if i1 < k <= p.len() {
                        lemma_then(d, p, k, f, next, t);
                    }
                }
            }
        }
    }
}

proof fn lemma_then(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met, t: Tree)
    ensures
        then(d, p, i, f, met, t) matches Some((all, _, _, after)) ==> (met.refers ==> after.refers)
            && (!after.refers && no_back(t) ==> no_back(all)),
    decreases p.len() - i, 2nat,
{
    then_is(d, p, i, f, met, t);
    if let Some((again, j)) = repeated(d, p, i, f, t) {
        if i <= j <= p.len() {
            lemma_row(d, p, j, f, met, false);
            assert(no_back(t) ==> no_back(again));
            if let Some((rest, _, _, after)) = row(d, p, j, f, met, false) {
                let all = Tree::Row(Box::new(again), Box::new(rest));
                assert(no_back(all) == (no_back(again) && no_back(rest)));
            }
        }
    }
}

// ------------------------------------------------------------------ the two trees
/// A tree in which no group captures.
pub open spec fn bare(names: Seq<(Text, nat)>, t: Tree) -> Tree {
    keeping(Kept::None, names, t)
}

proof fn lemma_all_kept(names: Seq<(Text, nat)>, t: Tree)
    ensures
        keeping(Kept::All, names, t) == t,
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) => {
            lemma_all_kept(names, *a);
            lemma_all_kept(names, *b);
        },
        Tree::Group(_, a)
        | Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _) => {
            lemma_all_kept(names, *a);
        },
        _ => {},
    }
}

/// Engines agree on the bare tree where they agree on the tree.
proof fn lemma_agreed(d: Dialect, names: Seq<(Text, nat)>, t: Tree)
    ensures
        captures(bare(names, t)) <= captures(t),
        narrowest(bare(names, t)) == narrowest(t),
        widest(bare(names, t)) == widest(t),
        has_lazy(bare(names, t)) == has_lazy(t),
        repeats_group(bare(names, t)) ==> repeats_group(t),
        fixed(t) ==> fixed(bare(names, t)),
        agreed(d, t) ==> agreed(d, bare(names, t)),
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) => {
            lemma_agreed(d, names, *a);
            lemma_agreed(d, names, *b);
        },
        Tree::Group(_, a)
        | Tree::Repeat(a, _, _, _, _)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _) => {
            lemma_agreed(d, names, *a);
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ the same places
/// Whether two lists of outcomes end at the same places, in the same order.
pub open spec fn same_places(a: Seq<State>, b: Seq<State>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).at == b[i].at
}

proof fn lemma_joined(a: Seq<State>, b: Seq<State>, c: Seq<State>, d: Seq<State>)
    requires
        same_places(a, c),
        same_places(b, d),
    ensures
        same_places(a + b, c + d),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies (#[trigger] (a + b)[i]).at == (c
        + d)[i].at by {
        if i < a.len() {
            assert(a[i].at == c[i].at);
        } else {
            assert(b[i - a.len()].at == d[i - a.len()].at);
        }
    }
}

proof fn lemma_each(
    a: Seq<State>,
    b: Seq<State>,
    f: spec_fn(State) -> Seq<State>,
    g: spec_fn(State) -> Seq<State>,
)
    requires
        same_places(a, b),
        forall|i: int| 0 <= i < a.len() ==> same_places(f(#[trigger] a[i]), g(b[i])),
    ensures
        same_places(each(a, f), each(b, g)),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(same_places(a.skip(1), b.skip(1))) by {
            assert forall|i: int| 0 <= i < a.skip(1).len() implies (#[trigger] a.skip(1)[i]).at
                == b.skip(1)[i].at by {
                assert(a[i + 1].at == b[i + 1].at);
            }
        }
        assert forall|i: int| 0 <= i < a.skip(1).len() implies same_places(
            f(#[trigger] a.skip(1)[i]),
            g(b.skip(1)[i]),
        ) by {
            assert(same_places(f(a[i + 1]), g(b[i + 1])));
        }
        assert(same_places(f(a[0]), g(b[0])));
        lemma_each(a.skip(1), b.skip(1), f, g);
        lemma_joined(f(a[0]), each(a.skip(1), f), g(b[0]), each(b.skip(1), g));
    }
}

/// Holding a group moves no outcome.
proof fn lemma_held(a: Seq<State>, number: nat, from: nat)
    ensures
        same_places(each(a, and_hold(number, from)), a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_held(a.skip(1), number, from);
        let one = and_hold(number, from)(a[0]);
        assert(same_places(one, seq![a[0]]));
        lemma_joined(one, each(a.skip(1), and_hold(number, from)), seq![a[0]], a.skip(1));
        assert(seq![a[0]] + a.skip(1) =~= a);
    }
}

proof fn lemma_first(a: Seq<State>, b: Seq<State>, want: Want)
    requires
        same_places(a, b),
    ensures
        first_of(a, want) is Some == first_of(b, want) is Some,
        first_of(a, want) is Some ==> first_of(a, want)->0.at == first_of(b, want)->0.at,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a[0].at == b[0].at);
        assert(same_places(a.skip(1), b.skip(1))) by {
            assert forall|i: int| 0 <= i < a.skip(1).len() implies (#[trigger] a.skip(1)[i]).at
                == b.skip(1)[i].at by {
                assert(a[i + 1].at == b[i + 1].at);
            }
        }
        lemma_first(a.skip(1), b.skip(1), want);
    }
}

proof fn lemma_only_first(a: Seq<State>, b: Seq<State>)
    requires
        same_places(a, b),
    ensures
        same_places(only(first_of(a, Want::Any)), only(first_of(b, Want::Any))),
{
    lemma_first(a, b, Want::Any);
}

proof fn lemma_outcomes(t: Tree, names: Seq<(Text, nat)>, s: Text, x: State, y: State)
    requires
        no_back(t),
        x.at == y.at,
    ensures
        same_places(outcomes(t, s, x), outcomes(bare(names, t), s, y)),
    decreases t, 0nat, 0nat,
{
    match t {
        Tree::Row(a, b) => {
            let (of, bare_of) = (outcomes(*a, s, x), outcomes(bare(names, *a), s, y));
            lemma_outcomes(*a, names, s, x, y);
            assert forall|i: int| 0 <= i < of.len() implies same_places(
                and_then(*b, s)(#[trigger] of[i]),
                and_then(bare(names, *b), s)(bare_of[i]),
            ) by {
                assert(of[i].at == bare_of[i].at);
                lemma_outcomes(*b, names, s, of[i], bare_of[i]);
            }
            lemma_each(of, bare_of, and_then(*b, s), and_then(bare(names, *b), s));
        },
        Tree::Either(a, b) => {
            lemma_outcomes(*a, names, s, x, y);
            lemma_outcomes(*b, names, s, x, y);
            lemma_joined(
                outcomes(*a, s, x),
                outcomes(*b, s, x),
                outcomes(bare(names, *a), s, y),
                outcomes(bare(names, *b), s, y),
            );
        },
        Tree::Group(number, a) => {
            lemma_outcomes(*a, names, s, x, y);
            if let Some(number) = number {
                lemma_held(outcomes(*a, s, x), number, x.at);
            }
        },
        Tree::Repeat(a, least, most, how, once) => {
            lemma_passes(*a, names, s, least, most, how is Lazy, once, false, x, y);
            lemma_only_first(
                passes(*a, s, least, most, how is Lazy, once, false, x),
                passes(bare(names, *a), s, least, most, how is Lazy, once, false, y),
            );
        },
        Tree::Atomic(a) => {
            lemma_outcomes(*a, names, s, x, y);
            lemma_only_first(outcomes(*a, s, x), outcomes(bare(names, *a), s, y));
        },
        Tree::Ahead(a, negated) => {
            lemma_outcomes(*a, names, s, x, y);
            lemma_first(outcomes(*a, s, x), outcomes(bare(names, *a), s, y), Want::Any);
        },
        Tree::Behind(a, negated, least, most) => {
            let from = if most <= x.at {
                (x.at - most) as nat
            } else {
                0
            };
            lemma_leads(*a, names, s, x, y, from, least);
        },
        _ => {},
    }
}

proof fn lemma_passes(
    a: Tree,
    names: Seq<(Text, nat)>,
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
        no_back(a),
        x.at == y.at,
    ensures
        same_places(
            passes(a, s, least, most, lazy, once, later, x),
            passes(bare(names, a), s, least, most, lazy, once, later, y),
        ),
    decreases a, crate::pattern::room(s, x.at), 2nat,
{
    let b = bare(names, a);
    if most != Some(0nat) {
        let (of, bare_of) = (outcomes(a, s, x), outcomes(b, s, y));
        let f = and_go_on(a, s, least, most, lazy, once, later, x.at);
        let g = and_go_on(b, s, least, most, lazy, once, later, y.at);
        lemma_outcomes(a, names, s, x, y);
        assert forall|i: int| 0 <= i < of.len() implies same_places(
            f(#[trigger] of[i]),
            g(bare_of[i]),
        ) by {
            let (m, n) = (of[i], bare_of[i]);
            assert(m.at == n.at);
            if x.at < m.at && m.at <= s.len() {
                lemma_passes(a, names, s, less(Some(least))->0, less(most), lazy, once, true, m, n);
            } else {
                assert(same_places(seq![m], seq![n]));
            }
        }
        lemma_each(of, bare_of, f, g);
        let (on, bare_on) = (each(of, f), each(bare_of, g));
        assert(same_places(seq![x], seq![y]));
        lemma_joined(seq![x], on, seq![y], bare_on);
        lemma_joined(on, seq![x], bare_on, seq![y]);
    }
}

proof fn lemma_leads(
    a: Tree,
    names: Seq<(Text, nat)>,
    s: Text,
    x: State,
    y: State,
    from: nat,
    least: nat,
)
    requires
        no_back(a),
        x.at == y.at,
    ensures
        leads_here(a, s, x, from, least) == leads_here(bare(names, a), s, y, from, least),
    decreases a, x.at + 1 - from, 1nat,
{
    if from + least <= x.at {
        let (m, n) = (State { at: from, groups: x.groups }, State { at: from, groups: y.groups });
        lemma_outcomes(a, names, s, m, n);
        lemma_first(outcomes(a, s, m), outcomes(bare(names, a), s, n), Want::EndsAt(x.at));
        lemma_leads(a, names, s, x, y, from + 1, least);
    }
}

// ------------------------------------------------------------------ the matches
/// Whether two lists of matches start and end at the same places.
pub open spec fn same_spans(a: Seq<crate::pattern::Found>, b: Seq<crate::pattern::Found>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> (#[trigger] a[i]).start == b[i].start && a[i].end.at == b[i].end.at
}

proof fn lemma_matches(
    t: Tree,
    names: Seq<(Text, nat)>,
    s: Text,
    groups: nat,
    at: nat,
    last: Option<nat>,
)
    requires
        no_back(t),
    ensures
        same_spans(
            matches_from(Dialect::Kusto, t, s, groups, at, last),
            matches_from(Dialect::Kusto, bare(names, t), s, 0, at, last),
        ),
    decreases s.len() + 1 - at,
{
    if at <= s.len() {
        let (x, y) = (crate::pattern::fresh(at, groups), crate::pattern::fresh(at, 0));
        let u = bare(names, t);
        lemma_outcomes(t, names, s, x, y);
        lemma_first(outcomes(t, s, x), outcomes(u, s, y), Want::Any);
        let first = first_of(outcomes(t, s, x), Want::Any);
        let other = first_of(outcomes(u, s, y), Want::Any);
        match first {
            Some(m) => {
                let n = other->0;
                if at < m.at && m.at <= s.len() {
                    lemma_matches(t, names, s, groups, m.at, Some(m.at));
                } else if last != Some(at) {
                    // Past an empty match the next is looked for one further on.
                    lemma_matches(t, names, s, groups, at + 1, Some(at));
                } else {
                    lemma_matches(t, names, s, groups, at + 1, last);
                }
            },
            None => {
                lemma_matches(t, names, s, groups, at + 1, last);
            },
        }
        let left = matches_from(Dialect::Kusto, t, s, groups, at, last);
        let right = matches_from(Dialect::Kusto, u, s, 0, at, last);
        assert forall|i: int| 0 <= i < left.len() implies (#[trigger] left[i]).start
            == right[i].start && left[i].end.at == right[i].end.at by {
            if i > 0 {
                if first is Some && at < first->0.at && first->0.at <= s.len() {
                    let m = first->0;
                    let rest = matches_from(Dialect::Kusto, t, s, groups, m.at, Some(m.at));
                    assert(left[i] == rest[i - 1]);
                } else if first is Some && last != Some(at) {
                    let rest = matches_from(Dialect::Kusto, t, s, groups, at + 1, Some(at));
                    assert(left[i] == rest[i - 1]);
                }
            }
        }
    }
}

/// Where a Kusto pattern, with no flags, reads with its first group asked for, it
/// reads with no group asked for too, and both find the same places in a text.
pub proof fn lemma_first_is_part(p: Text, case: Case, s: Text)
    requires
        read_pattern(Dialect::Kusto, p, Seq::empty(), case, Asks::First) is Some,
    ensures
        read_pattern(Dialect::Kusto, p, Seq::empty(), case, Asks::Part) is Some,
        regex_matches(Dialect::Kusto, p, Seq::empty(), case, Asks::First, s) matches Some(of) && (
        regex_matches(Dialect::Kusto, p, Seq::empty(), case, Asks::Part, s) matches Some(part)
            && of.len() == part.len() && forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]).start == part[i].start && of[i].end
                == part[i].end),
{
    reveal(read_pattern);
    reveal(regex_matches);
    let f = Flags {
        case,
        dot: Seq::<char>::empty().contains('s'),
        lines: Seq::<char>::empty().contains('m'),
        spaced: Seq::<char>::empty().contains('x'),
        swapped: false,
    };
    assert(read_perl(Dialect::Kusto, p, f, true) is Some);
    let q = unquoted(Dialect::Kusto, p, false)->0;
    let met = Met {
        groups: 0,
        closed: Seq::empty(),
        names: Seq::empty(),
        refers: false,
        by_number: false,
    };
    lemma_alternatives(Dialect::Kusto, q, 0, f, met);
    let (t, _, after) = alternatives(Dialect::Kusto, q, 0, f, met)->0;
    lemma_all_kept(after.names, t);
    let first = read_pattern(Dialect::Kusto, p, Seq::empty(), case, Asks::First)->0;
    assert(first.tree == t);
    if !after.refers {
        lemma_agreed(Dialect::Kusto, after.names, t);
        let u = bare(after.names, t);
        let part = read_pattern(Dialect::Kusto, p, Seq::empty(), case, Asks::Part)->0;
        assert(part.tree == u);
        lemma_matches(t, after.names, s, first.groups, 0, None);
    }
}

} // verus!
