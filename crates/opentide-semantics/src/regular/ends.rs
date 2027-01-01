//! Where the outcomes of such a tree end: [`lemma_ends`].

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::pattern::{
    How, Part, State, Tree, Want, alike, and_go_on, and_then, each, first_of, holds, in_part, less,
    outcomes, outcomes_in, passes, takes as set_takes, wanted,
};
use crate::value::Text;
use crate::words::Case;

#[cfg(verus_keep_ghost)]
use super::reads::{bit_tree, parts_of, row_tree, rows_tree};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// One of some states stands at a place.
spec fn reaches(of: Seq<State>, to: int) -> bool {
    exists|k: int| 0 <= k < of.len() && (#[trigger] of[k]).at == to
}

proof fn lemma_reaches_one(x: State, to: int)
    ensures
        reaches(seq![x], to) == (x.at == to),
{
    assert(seq![x][0] == x);
}

proof fn lemma_reaches_add(a: Seq<State>, b: Seq<State>, to: int)
    ensures
        reaches(a + b, to) == (reaches(a, to) || reaches(b, to)),
{
    if reaches(a + b, to) {
        let k = choose|k: int| 0 <= k < (a + b).len() && (#[trigger] (a + b)[k]).at == to;
        if k < a.len() {
            assert(a[k] == (a + b)[k]);
        } else {
            assert(b[k - a.len()] == (a + b)[k]);
        }
    }
    if reaches(a, to) {
        let k = choose|k: int| 0 <= k < a.len() && (#[trigger] a[k]).at == to;
        assert((a + b)[k] == a[k]);
    }
    if reaches(b, to) {
        let k = choose|k: int| 0 <= k < b.len() && (#[trigger] b[k]).at == to;
        assert((a + b)[a.len() + k] == b[k]);
    }
}

/// What each leads to reaches a place when what one of them leads to does.
proof fn lemma_reaches_each(of: Seq<State>, then: spec_fn(State) -> Seq<State>, to: int)
    ensures
        reaches(each(of, then), to) == exists|k: int|
            0 <= k < of.len() && reaches(then(#[trigger] of[k]), to),
    decreases of.len(),
{
    if of.len() > 0 {
        let tail = of.skip(1);
        lemma_reaches_each(tail, then, to);
        lemma_reaches_add(then(of[0]), each(tail, then), to);
        if reaches(each(of, then), to) && !reaches(then(of[0]), to) {
            let k = choose|k: int| 0 <= k < tail.len() && reaches(then(#[trigger] tail[k]), to);
            assert(tail[k] == of[k + 1]);
        }
        if exists|k: int| 0 <= k < of.len() && reaches(then(#[trigger] of[k]), to) {
            let k = choose|k: int| 0 <= k < of.len() && reaches(then(#[trigger] of[k]), to);
            if k > 0 {
                assert(tail[k - 1] == of[k]);
            }
        }
    }
}

/// An outcome that ends at a place is one that stands there.
proof fn lemma_first_ends(of: Seq<State>, to: nat)
    ensures
        (first_of(of, Want::EndsAt(to)) is Some) == reaches(of, to as int),
    decreases of.len(),
{
    if of.len() > 0 {
        let tail = of.skip(1);
        lemma_first_ends(tail, to);
        assert(of =~= seq![of[0]] + tail);
        lemma_reaches_one(of[0], to as int);
        lemma_reaches_add(seq![of[0]], tail, to as int);
    }
}

/// A state of a text with no group.
spec fn bare(s: Text, st: State) -> bool {
    st.at <= s.len() && st.groups.len() == 0
}

/// The outcomes of a tree from such a state are such states.
proof fn lemma_bare(t: Tree, s: Text, st: State)
    requires
        bare(s, st),
    ensures
        forall|k: int|
            0 <= k < outcomes(t, s, st).len() ==> bare(s, #[trigger] outcomes(t, s, st)[k]) && st.at
                <= outcomes(t, s, st)[k].at,
{
    outcomes_in(t, s, st, 0);
    assert forall|k: int| 0 <= k < outcomes(t, s, st).len() implies bare(
        s,
        #[trigger] outcomes(t, s, st)[k],
    ) && st.at <= outcomes(t, s, st)[k].at by {
        assert(crate::pattern::is_in(outcomes(t, s, st)[k], s, st.at, 0));
    }
}

/// A class takes what one of its ranges does.
proof fn lemma_class(negated: bool, spans: Seq<Span>, case: Case, c: char)
    ensures
        set_takes(parts_of(spans, case), negated, c) == has(Bit::Class(negated, spans), case, c),
{
    let parts = parts_of(spans, case);
    let some = exists|i: int, d: char|
        0 <= i < spans.len() && (#[trigger] spans[i]).low.of <= d <= spans[i].high.of
            && #[trigger] alike(case, d, c);
    if exists|i: int| 0 <= i < parts.len() && in_part(#[trigger] parts[i], c) {
        let i = choose|i: int| 0 <= i < parts.len() && in_part(#[trigger] parts[i], c);
        let d = choose|d: char| alike(case, c, d) && #[trigger] holds(parts[i].of, d);
        assert(alike(case, d, c));
        assert(spans[i].low.of <= d <= spans[i].high.of);
    }
    if some {
        let (i, d) = choose|i: int, d: char|
            0 <= i < spans.len() && (#[trigger] spans[i]).low.of <= d <= spans[i].high.of
                && #[trigger] alike(case, d, c);
        assert(holds(parts[i].of, d));
        assert(alike(case, c, d));
        assert(in_part(parts[i], c));
    }
}

/// A part that takes one character leads behind it.
proof fn lemma_single(of: Bit, case: Case, s: Text, st: State)
    requires
        is_single(of),
        bare(s, st),
    ensures
        outcomes(bit_tree(of, case), s, st) == (if st.at < s.len() && has(
            of,
            case,
            s[st.at as int],
        ) {
            seq![State { at: st.at + 1, groups: st.groups }]
        } else {
            Seq::<State>::empty()
        }),
{
    if st.at < s.len() {
        let c = s[st.at as int];
        match of {
            Bit::Sign(own) => {
                let part = Part {
                    of: crate::pattern::Chars::Range(own, own),
                    negated: false,
                    case,
                };
                let parts = seq![part];
                assert(bit_tree(of, case) == Tree::One(parts, false));
                assert(parts[0] == part);
                if alike(case, own, c) {
                    assert(holds(part.of, own));
                    assert(in_part(part, c));
                }
                assert(set_takes(parts, false, c) == alike(case, own, c));
            },
            Bit::Any => {
                assert(set_takes(Seq::<Part>::empty(), true, c));
            },
            Bit::Class(negated, spans) => lemma_class(negated, spans, case, c),
            _ => {},
        }
    }
}

/// All from one place to another are taken by a part.
spec fn all_taken(of: Bit, case: Case, s: Text, from: int, to: int) -> bool {
    forall|k: int| from <= k < to ==> has(of, case, #[trigger] s[k])
}

/// `*` and `+` lead behind every run of what they repeat.
proof fn lemma_many(of: Bit, case: Case, s: Text, st: State, least: nat, later: bool, to: int)
    requires
        is_single(of),
        bare(s, st),
        least <= 1,
    ensures
        reaches(passes(bit_tree(of, case), s, least, None, false, true, later, st), to) == (st.at
            + least <= to <= s.len() && all_taken(of, case, s, st.at as int, to)),
    decreases s.len() - st.at,
{
    let a = bit_tree(of, case);
    let then = and_go_on(a, s, least, None, false, true, later, st.at);
    let found = outcomes(a, s, st);
    let on = each(found, then);
    lemma_single(of, case, s, st);
    lemma_reaches_each(found, then, to);
    lemma_reaches_one(st, to);
    lemma_reaches_add(on, seq![st], to);
    if st.at < s.len() && has(of, case, s[st.at as int]) {
        let x = State { at: st.at + 1, groups: st.groups };
        assert(found[0] == x);
        assert(less(Some(least))->0 == 0);
        assert(then(x) == passes(a, s, 0, None, false, true, true, x));
        lemma_many(of, case, s, x, 0, true, to);
        assert(reaches(on, to) == reaches(then(x), to));
        if all_taken(of, case, s, x.at as int, to) {
            assert(all_taken(of, case, s, st.at as int, to));
        }
    } else {
        assert(!reaches(on, to));
        if st.at < to <= s.len() && all_taken(of, case, s, st.at as int, to) {
            assert(has(of, case, s[st.at as int]));
        }
    }
    if to == st.at {
        assert(all_taken(of, case, s, st.at as int, to));
    }
}

proof fn lemma_bit(of: Bit, case: Case, s: Text, st: State, to: int)
    requires
        is_bit(of),
        bare(s, st),
    ensures
        reaches(outcomes(bit_tree(of, case), s, st), to) == takes(of, case, s, st.at as int, to),
    decreases of, 0nat,
{
    lemma_bare(bit_tree(of, case), s, st);
    assert(reaches(outcomes(bit_tree(of, case), s, st), to) ==> st.at <= to <= s.len());
    match of {
        Bit::Many(item, some) => {
            let least: nat = if some {
                1
            } else {
                0
            };
            lemma_many(*item, case, s, st, least, false, to);
            let a = bit_tree(*item, case);
            let tree = Tree::Repeat(Box::new(a), least, None, How::Greedy, true);
            assert(bit_tree(of, case) == tree);
            assert(outcomes(tree, s, st) == passes(a, s, least, None, false, true, false, st));
            if takes(of, case, s, st.at as int, to) {
                assert(all_taken(*item, case, s, st.at as int, to));
            }
            assert(reaches(outcomes(tree, s, st), to) ==> st.at + least <= to <= s.len());
            assert(reaches(outcomes(tree, s, st), to) ==> all_taken(
                *item,
                case,
                s,
                st.at as int,
                to,
            ));
            assert(reaches(outcomes(tree, s, st), to) == takes(of, case, s, st.at as int, to));
        },
        Bit::Either(rows) => lemma_rows(rows, case, s, st, to),
        Bit::Maybe(row) => {
            let inner = row_tree(row, case);
            let a = Tree::Group(None, Box::new(inner));
            let then = and_go_on(a, s, 0, Some(1nat), false, true, false, st.at);
            let found = outcomes(inner, s, st);
            assert(outcomes(a, s, st) == found);
            let on = each(found, then);
            let tree = Tree::Repeat(Box::new(a), 0, Some(1nat), How::Greedy, true);
            assert(bit_tree(of, case) == tree);
            assert(passes(a, s, 0, Some(1nat), false, true, false, st) == on + seq![st]);
            assert(outcomes(tree, s, st) == passes(a, s, 0, Some(1nat), false, true, false, st));
            lemma_row(row, case, s, st, to);
            lemma_reaches_each(found, then, to);
            lemma_reaches_one(st, to);
            lemma_reaches_add(on, seq![st], to);
            lemma_bare(inner, s, st);
            assert forall|k: int| 0 <= k < found.len() implies reaches(
                then(#[trigger] found[k]),
                to,
            ) == (found[k].at == to) by {
                let x = found[k];
                assert(bare(s, x));
                assert(less(Some(0nat))->0 == 0);
                assert(less(Some(1nat)) == Some(0nat));
                assert(then(x) == seq![x]);
                lemma_reaches_one(x, to);
            }
        },
        _ => {
            lemma_single(of, case, s, st);
            lemma_reaches_one(State { at: st.at + 1, groups: st.groups }, to);
        },
    }
}

/// What some parts take, when there is one.
proof fn lemma_take_split(of: Seq<Bit>, case: Case, s: Text, from: int, to: int)
    requires
        of.len() > 0,
    ensures
        take(of, case, s, from, to) == exists|mid: int| #[trigger]
            cut(mid) && takes(of[0], case, s, from, mid) && take(of.skip(1), case, s, mid, to),
{
}

/// The outcomes of a row end where the parts take up to.
proof fn lemma_row(of: Seq<Bit>, case: Case, s: Text, st: State, to: int)
    requires
        is_row(of),
        bare(s, st),
    ensures
        reaches(outcomes(row_tree(of, case), s, st), to) == take(of, case, s, st.at as int, to),
    decreases of, of.len(),
{
    if of.len() == 0 {
        lemma_reaches_one(st, to);
        assert(row_tree(of, case) == Tree::Empty);
        assert(outcomes(Tree::Empty, s, st) == seq![st]);
        assert(reaches(outcomes(row_tree(of, case), s, st), to) == (st.at == to));
        assert(take(of, case, s, st.at as int, to) == (st.at == to));
    } else {
        let a = bit_tree(of[0], case);
        let b = row_tree(of.skip(1), case);
        let found = outcomes(a, s, st);
        let then = and_then(b, s);
        let tree = Tree::Row(Box::new(a), Box::new(b));
        assert(row_tree(of, case) == tree);
        assert(outcomes(tree, s, st) == each(found, then));
        lemma_reaches_each(found, then, to);
        lemma_bare(a, s, st);
        assert forall|k: int| 0 <= k < found.len() implies reaches(then(#[trigger] found[k]), to)
            == take(of.skip(1), case, s, found[k].at as int, to) by {
            assert(bare(s, found[k]));
            lemma_row(of.skip(1), case, s, found[k], to);
        }
        if reaches(each(found, then), to) {
            let k = choose|k: int| 0 <= k < found.len() && reaches(then(#[trigger] found[k]), to);
            let mid = found[k].at as int;
            lemma_bit(of[0], case, s, st, mid);
            assert(reaches(found, mid));
            assert(takes(of[0], case, s, st.at as int, mid));
            assert(take(of.skip(1), case, s, mid, to));
            assert(cut(mid));
        }
        lemma_take_split(of, case, s, st.at as int, to);
        assert forall|mid: int| #[trigger]
            cut(mid) && takes(of[0], case, s, st.at as int, mid) && take(
                of.skip(1),
                case,
                s,
                mid,
                to,
            ) implies reaches(each(found, then), to) by {
            lemma_bit(of[0], case, s, st, mid);
            let k = choose|k: int| 0 <= k < found.len() && (#[trigger] found[k]).at == mid;
            assert(reaches(then(found[k]), to));
        }
        assert(reaches(each(found, then), to) == take(of, case, s, st.at as int, to));
    }
}

proof fn lemma_rows(of: Seq<Seq<Bit>>, case: Case, s: Text, st: State, to: int)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> is_row(#[trigger] of[i]),
        bare(s, st),
    ensures
        reaches(outcomes(rows_tree(of, case), s, st), to) == exists|i: int|
            0 <= i < of.len() && take(#[trigger] of[i], case, s, st.at as int, to),
    decreases of, of.len(),
{
    assert(is_row(of[0]));
    lemma_row(of[0], case, s, st, to);
    if of.len() > 1 {
        let tail = of.skip(1);
        let a = row_tree(of[0], case);
        let b = rows_tree(tail, case);
        assert forall|i: int| 0 <= i < tail.len() implies is_row(#[trigger] tail[i]) by {
            assert(tail[i] == of[i + 1]);
        }
        lemma_rows(tail, case, s, st, to);
        assert(outcomes(rows_tree(of, case), s, st) == outcomes(a, s, st) + outcomes(b, s, st));
        lemma_reaches_add(outcomes(a, s, st), outcomes(b, s, st), to);
        if exists|i: int|
            0 <= i < tail.len() && take(#[trigger] tail[i], case, s, st.at as int, to) {
            let i = choose|i: int|
                0 <= i < tail.len() && take(#[trigger] tail[i], case, s, st.at as int, to);
            assert(tail[i] == of[i + 1]);
        }
        if exists|i: int| 0 <= i < of.len() && take(#[trigger] of[i], case, s, st.at as int, to) {
            let i = choose|i: int|
                0 <= i < of.len() && take(#[trigger] of[i], case, s, st.at as int, to);
            if i > 0 {
                assert(tail[i - 1] == of[i]);
            }
        }
    }
}

/// The tree of some parts matches the whole of a text exactly when they take it.
pub(super) proof fn lemma_ends(of: Seq<Bit>, case: Case, s: Text, st: State)
    requires
        is_row(of),
        st.at == 0,
        st.groups.len() == 0,
    ensures
        (first_of(outcomes(row_tree(of, case), s, st), Want::EndsAt(s.len())) is Some) == take(
            of,
            case,
            s,
            0,
            s.len() as int,
        ),
{
    lemma_row(of, case, s, st, s.len() as int);
    lemma_first_ends(outcomes(row_tree(of, case), s, st), s.len());
}

} // verus!
