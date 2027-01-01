//! Classes repeated, and the places they lead to as ranges: greedy from far to near, lazy
//! from near to far. A bit's places are those whose part it takes (`met_down`, `met_up`),
//! as the gaps `\s*`, `\s*?` and `[^\S ]*?` show.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A range takes what lies in it.
pub(super) proof fn lemma_in_range(low: char, high: char, c: char)
    ensures
        crate::pattern::in_part(range(low, high), c) == (low <= c <= high),
{
    let of = range(low, high);
    if low <= c <= high {
        assert(crate::pattern::alike(Case::Exact, c, c));
        assert(crate::pattern::holds(of.of, c));
    } else {
        assert forall|x: char|
            crate::pattern::alike(Case::Exact, c, x) implies !#[trigger] crate::pattern::holds(
            of.of,
            x,
        ) by {}
    }
}

/// `\s` and `\S` take what is white space, and what is not.
proof fn lemma_in_white(negated: bool, c: char)
    ensures
        crate::pattern::in_part(set(Named::UnicodeSpace, negated), c) == (negated != is_white(c)),
{
    reveal(among);
    let of = set(Named::UnicodeSpace, negated);
    if is_white(c) {
        assert(crate::pattern::alike(Case::Exact, c, c));
        assert(crate::pattern::holds(of.of, c));
    } else {
        assert forall|x: char|
            crate::pattern::alike(Case::Exact, c, x) implies !#[trigger] crate::pattern::holds(
            of.of,
            x,
        ) by {}
    }
}

/// What the items of the new bits take.
pub(super) proof fn lemma_takes(c: char)
    ensures
        takes(seq![set(Named::UnicodeSpace, false)], false, c) == is_white(c),
        takes(seq![set(Named::UnicodeSpace, true), range(' ', ' ')], true, c) == (is_white(c) && c
            != ' '),
        takes(sign_class(), false, c) == (c == '-' || c == '+'),
        takes(x_class(), false, c) == (c == 'x' || c == 'X'),
        takes(hex_class(), false, c) == is_hex_digit(c),
        takes(digit_class(), false, c) == is_digit(c),
{
    lemma_in_white(false, c);
    lemma_in_white(true, c);
    lemma_in_range(' ', ' ', c);
    lemma_in_range('-', '-', c);
    lemma_in_range('+', '+', c);
    lemma_in_range('x', 'x', c);
    lemma_in_range('X', 'X', c);
    lemma_in_range('0', '9', c);
    lemma_in_range('a', 'f', c);
    lemma_in_range('A', 'F', c);
    let white = seq![set(Named::UnicodeSpace, false)];
    assert(white[0] == set(Named::UnicodeSpace, false));
    let but = seq![set(Named::UnicodeSpace, true), range(' ', ' ')];
    assert(but[0] == set(Named::UnicodeSpace, true) && but[1] == range(' ', ' '));
    assert(sign_class()[0] == range('-', '-') && sign_class()[1] == range('+', '+'));
    assert(x_class()[0] == range('x', 'x') && x_class()[1] == range('X', 'X'));
    assert(hex_class()[0] == range('0', '9') && hex_class()[1] == range('a', 'f') && hex_class()[2]
        == range('A', 'F'));
    assert(digit_class()[0] == range('0', '9'));
}

/// How many characters that a class takes stand from a place on.
pub open spec fn span(parts: Seq<Part>, negated: bool, s: Text, at: nat) -> nat
    decreases s.len() - at,
{
    if at < s.len() && takes(parts, negated, s[at as int]) {
        1 + span(parts, negated, s, at + 1)
    } else {
        0
    }
}

/// It takes them, and not what stands behind them.
pub(super) proof fn lemma_span(parts: Seq<Part>, negated: bool, s: Text, at: nat)
    requires
        at <= s.len(),
    ensures
        at + span(parts, negated, s, at) <= s.len(),
        forall|i: int|
            at <= i < at + span(parts, negated, s, at) ==> takes(parts, negated, #[trigger] s[i]),
        at + span(parts, negated, s, at) < s.len() ==> !takes(
            parts,
            negated,
            s[(at + span(parts, negated, s, at)) as int],
        ),
    decreases s.len() - at,
{
    if at < s.len() && takes(parts, negated, s[at as int]) {
        lemma_span(parts, negated, s, at + 1);
    }
}

/// The state at a place further on, at the end of a group where one is meant.
pub open spec fn there(st: State, at: int, group: Option<(nat, nat)>) -> State {
    marked(State { at: at as nat, groups: st.groups }, group)
}

/// The places from `high` back to `low`, the furthest first.
pub open spec fn range_down(st: State, low: int, high: int, group: Option<(nat, nat)>) -> Seq<State>
    decreases high - low + 1,
{
    if low <= high {
        seq![there(st, high, group)] + range_down(st, low, high - 1, group)
    } else {
        Seq::empty()
    }
}

/// The places from `low` on to `high`, the nearest first.
pub open spec fn range_up(st: State, low: int, high: int, group: Option<(nat, nat)>) -> Seq<State>
    decreases high - low + 1,
{
    if low <= high {
        seq![there(st, low, group)] + range_up(st, low + 1, high, group)
    } else {
        Seq::empty()
    }
}

/// The last of them apart.
pub(super) proof fn lemma_down_last(st: State, low: int, high: int)
    requires
        low <= high,
    ensures
        range_down(st, low, high, None) == range_down(st, low + 1, high, None) + seq![
            there(st, low, None),
        ],
    decreases high - low,
{
    if low < high {
        lemma_down_last(st, low, high - 1);
        assert(range_down(st, low, high, None) =~= range_down(st, low + 1, high, None) + seq![
            there(st, low, None),
        ]);
    } else {
        assert(range_down(st, low, low - 1, None) =~= Seq::<State>::empty());
        assert(range_down(st, low + 1, high, None) =~= Seq::<State>::empty());
        assert(range_down(st, low, high, None) =~= seq![there(st, low, None)]);
    }
}

/// Each of them at the end of a group.
proof fn lemma_down_held(st: State, low: int, high: int, number: nat, from: nat)
    ensures
        each(range_down(st, low, high, None), and_hold(number, from)) == range_down(
            st,
            low,
            high,
            Some((number, from)),
        ),
    decreases high - low + 1,
{
    let then = and_hold(number, from);
    if low <= high {
        let x = there(st, high, None);
        lemma_down_held(st, low, high - 1, number, from);
        lemma_each_joined(seq![x], range_down(st, low, high - 1, None), then);
        lemma_each_one(x, then);
        assert(then(x) == seq![holding(x, number, from)]);
    } else {
        lemma_each_none(then);
    }
}

/// Nothing behind each changes none.
pub(super) proof fn lemma_each_empty(of: Seq<State>, s: Text)
    ensures
        each(of, and_then(Tree::Empty, s)) == of,
    decreases of.len(),
{
    let then = and_then(Tree::Empty, s);
    if of.len() > 0 {
        lemma_each_empty(of.skip(1), s);
        assert(then(of[0]) == seq![of[0]]);
        assert(seq![of[0]] + of.skip(1) =~= of);
    } else {
        assert(of =~= Seq::<State>::empty());
    }
}

/// One character of a class.
pub(super) proof fn lemma_one_of(parts: Seq<Part>, negated: bool, s: Text, st: State)
    ensures
        outcomes(Tree::One(parts, negated), s, st) == if st.at < s.len() && takes(
            parts,
            negated,
            s[st.at as int],
        ) {
            seq![moved(st, 1)]
        } else {
            Seq::<State>::empty()
        },
{
}

/// A greedy repetition of a class leads to each place it can reach, the furthest first.
pub(super) proof fn lemma_greedy(
    parts: Seq<Part>,
    negated: bool,
    s: Text,
    st: State,
    most: Option<nat>,
    later: bool,
)
    requires
        st.at <= s.len(),
        most is None,
    ensures
        passes(Tree::One(parts, negated), s, 0, most, false, true, later, st) == range_down(
            st,
            st.at as int,
            (st.at + span(parts, negated, s, st.at)) as int,
            None,
        ),
    decreases s.len() - st.at,
{
    let item = Tree::One(parts, negated);
    let go = and_go_on(item, s, 0, most, false, true, later, st.at);
    let all = passes(item, s, 0, most, false, true, later, st);
    assert(all == each(outcomes(item, s, st), go) + seq![st]);
    assert(there(st, st.at as int, None) == st);
    lemma_one_of(parts, negated, s, st);
    if st.at < s.len() && takes(parts, negated, s[st.at as int]) {
        let x = moved(st, 1);
        lemma_each_one(x, go);
        assert(go(x) == behind_pass(item, s, 0, most, false, true, later, st.at, x));
        lemma_greedy(parts, negated, s, x, most, true);
        let high = (st.at + span(parts, negated, s, st.at)) as int;
        assert(x.at + span(parts, negated, s, x.at) == high);
        lemma_down_last(st, st.at as int, high);
        lemma_down_same(st, x, x.at as int, high);
    } else {
        lemma_each_none(go);
        assert(range_down(st, st.at as int, st.at - 1, None) =~= Seq::<State>::empty());
        assert(all =~= range_down(st, st.at as int, st.at as int, None));
    }
}

/// Where a state stands says nothing of the places further on.
pub(super) proof fn lemma_down_same(a: State, b: State, low: int, high: int)
    requires
        a.groups == b.groups,
    ensures
        range_down(a, low, high, None) == range_down(b, low, high, None),
    decreases high - low + 1,
{
    if low <= high {
        lemma_down_same(a, b, low, high - 1);
    }
}

proof fn lemma_up_same(a: State, b: State, low: int, high: int)
    requires
        a.groups == b.groups,
    ensures
        range_up(a, low, high, None) == range_up(b, low, high, None),
    decreases high - low + 1,
{
    if low <= high {
        lemma_up_same(a, b, low + 1, high);
    }
}

/// A lazy one the nearest first.
proof fn lemma_lazy(parts: Seq<Part>, negated: bool, s: Text, st: State, later: bool)
    requires
        st.at <= s.len(),
    ensures
        passes(Tree::One(parts, negated), s, 0, None, true, true, later, st) == range_up(
            st,
            st.at as int,
            (st.at + span(parts, negated, s, st.at)) as int,
            None,
        ),
    decreases s.len() - st.at,
{
    let item = Tree::One(parts, negated);
    let go = and_go_on(item, s, 0, None, true, true, later, st.at);
    let all = passes(item, s, 0, None, true, true, later, st);
    assert(all == seq![st] + each(outcomes(item, s, st), go));
    assert(there(st, st.at as int, None) == st);
    lemma_one_of(parts, negated, s, st);
    if st.at < s.len() && takes(parts, negated, s[st.at as int]) {
        let x = moved(st, 1);
        lemma_each_one(x, go);
        assert(go(x) == behind_pass(item, s, 0, None, true, true, later, st.at, x));
        lemma_lazy(parts, negated, s, x, true);
        assert(x.at + span(parts, negated, s, x.at) == st.at + span(parts, negated, s, st.at));
        lemma_up_same(st, x, x.at as int, (st.at + span(parts, negated, s, st.at)) as int);
    } else {
        lemma_each_none(go);
        assert(range_up(st, st.at + 1int, st.at as int, None) =~= Seq::<State>::empty());
        assert(all =~= range_up(st, st.at as int, st.at as int, None));
    }
}

/// Every place from `to` back to the state's whose part a bit takes, the furthest first.
pub open spec fn met_down(bit: Bit, s: Text, st: State, group: Option<(nat, nat)>, to: int) -> Seq<
    State,
>
    decreases to - st.at + 1,
{
    if st.at <= to {
        let here = if meets(bit, s.subrange(st.at as int, to)) {
            seq![there(st, to, group)]
        } else {
            Seq::empty()
        };
        here + met_down(bit, s, st, group, to - 1)
    } else {
        Seq::empty()
    }
}

/// Every such place from `from` on, the nearest first.
pub open spec fn met_up(bit: Bit, s: Text, st: State, group: Option<(nat, nat)>, from: int) -> Seq<
    State,
>
    decreases s.len() - from + 1,
{
    if from <= s.len() {
        let here = if meets(bit, s.subrange(st.at as int, from)) {
            seq![there(st, from, group)]
        } else {
            Seq::empty()
        };
        here + met_up(bit, s, st, group, from + 1)
    } else {
        Seq::empty()
    }
}

/// Where the places a bit takes are those from `low` to `high`, they are that range.
pub(super) proof fn lemma_down_is(
    bit: Bit,
    s: Text,
    st: State,
    group: Option<(nat, nat)>,
    low: int,
    high: int,
    to: int,
)
    requires
        st.at <= low,
        high <= s.len(),
        to <= s.len(),
        forall|t: int|
            st.at <= t <= s.len() ==> (#[trigger] meets(bit, s.subrange(st.at as int, t)) <==> low
                <= t <= high),
    ensures
        met_down(bit, s, st, group, to) == range_down(
            st,
            low,
            if to <= high {
                to
            } else {
                high
            },
            group,
        ),
    decreases to - st.at + 1,
{
    let top = if to <= high {
        to
    } else {
        high
    };
    if st.at <= to {
        lemma_down_is(bit, s, st, group, low, high, to - 1);
        let more = met_down(bit, s, st, group, to - 1);
        if low <= to <= high {
            assert(meets(bit, s.subrange(st.at as int, to)));
        } else {
            assert(!meets(bit, s.subrange(st.at as int, to)));
            assert(Seq::<State>::empty() + more =~= more);
            if to < low {
                assert(range_down(st, low, top, group) =~= Seq::<State>::empty());
                assert(range_down(
                    st,
                    low,
                    if to - 1 <= high {
                        to - 1
                    } else {
                        high
                    },
                    group,
                ) =~= Seq::<State>::empty());
            }
        }
    } else {
        assert(range_down(st, low, top, group) =~= Seq::<State>::empty());
    }
}

/// The same from the nearest on, where they are those up to `high`.
proof fn lemma_up_is(bit: Bit, s: Text, st: State, group: Option<(nat, nat)>, high: int, from: int)
    requires
        st.at <= from,
        high <= s.len(),
        forall|t: int|
            st.at <= t <= s.len() ==> (#[trigger] meets(bit, s.subrange(st.at as int, t)) <==> t
                <= high),
    ensures
        met_up(bit, s, st, group, from) == range_up(st, from, high, group),
    decreases s.len() - from + 1,
{
    if from <= s.len() {
        lemma_up_is(bit, s, st, group, high, from + 1);
        let more = met_up(bit, s, st, group, from + 1);
        if from <= high {
            assert(meets(bit, s.subrange(st.at as int, from)));
        } else {
            assert(!meets(bit, s.subrange(st.at as int, from)));
            assert(Seq::<State>::empty() + more =~= more);
            assert(range_up(st, from, high, group) =~= Seq::<State>::empty());
            assert(range_up(st, from + 1, high, group) =~= Seq::<State>::empty());
        }
    } else {
        assert(range_up(st, from, high, group) =~= Seq::<State>::empty());
    }
}

/// `\s*` and the lazy gaps take the parts that are white space: all up to the last there is.
proof fn lemma_white_parts(bit: Bit, but_space: bool, s: Text, at: nat)
    requires
        at <= s.len(),
        forall|part: Text| #[trigger] meets(bit, part) == all_white(part, but_space),
    ensures
        ({
            let parts = match gap_one(but_space) {
                Tree::One(parts, _) => parts,
                _ => Seq::empty(),
            };
            let high = at + span(parts, but_space, s, at);
            &&& gap_one(but_space) == Tree::One(parts, but_space)
            &&& high <= s.len()
            &&& forall|t: int|
                at <= t <= s.len() ==> (#[trigger] meets(bit, s.subrange(at as int, t)) <==> t
                    <= high)
        }),
{
    let parts = match gap_one(but_space) {
        Tree::One(parts, _) => parts,
        _ => Seq::empty(),
    };
    assert forall|c: char| #[trigger]
        takes(parts, but_space, c) == (is_white(c) && (but_space ==> c != ' ')) by {
        lemma_takes(c);
    }
    let n = span(parts, but_space, s, at);
    lemma_span(parts, but_space, s, at);
    assert forall|t: int| at <= t <= s.len() implies (#[trigger] meets(
        bit,
        s.subrange(at as int, t),
    ) <==> t <= at + n) by {
        let part = s.subrange(at as int, t);
        if t <= at + n {
            assert forall|k: int| 0 <= k < part.len() implies is_white(#[trigger] part[k]) && (
            but_space ==> part[k] != ' ') by {
                assert(part[k] == s[at + k]);
                assert(takes(parts, but_space, s[at + k]));
            }
        } else if all_white(part, but_space) {
            assert(part[n as int] == s[(at + n) as int]);
            assert(takes(parts, but_space, s[(at + n) as int]));
        }
    }
}

/// `\s*` leads to each place behind white space, the furthest first.
pub(super) proof fn lemma_blank(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(blank_tree(), s, st) == met_down(Bit::Blank, s, st, None, s.len() as int),
{
    let parts = seq![set(Named::UnicodeSpace, false)];
    lemma_white_parts(Bit::Blank, false, s, st.at);
    lemma_greedy(parts, false, s, st, None, false);
    let high = (st.at + span(parts, false, s, st.at)) as int;
    lemma_down_is(Bit::Blank, s, st, None, st.at as int, high, s.len() as int);
}

/// A gap leads to them the nearest first.
pub(super) proof fn lemma_gap(but_space: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(gap_tree(but_space), s, st) == met_up(
            Bit::Gap(but_space),
            s,
            st,
            None,
            st.at as int,
        ),
{
    let bit = Bit::Gap(but_space);
    let parts = match gap_one(but_space) {
        Tree::One(parts, _) => parts,
        _ => Seq::empty(),
    };
    lemma_white_parts(bit, but_space, s, st.at);
    lemma_lazy(parts, but_space, s, st, false);
    let high = (st.at + span(parts, but_space, s, st.at)) as int;
    lemma_up_is(bit, s, st, None, high, st.at as int);
}

/// Each of such places at the end of a group.
pub(super) proof fn lemma_met_held(bit: Bit, s: Text, st: State, to: int, number: nat, from: nat)
    ensures
        each(met_down(bit, s, st, None, to), and_hold(number, from)) == met_down(
            bit,
            s,
            st,
            Some((number, from)),
            to,
        ),
    decreases to - st.at + 1,
{
    let then = and_hold(number, from);
    if st.at <= to {
        lemma_met_held(bit, s, st, to - 1, number, from);
        let rest = met_down(bit, s, st, None, to - 1);
        if meets(bit, s.subrange(st.at as int, to)) {
            let x = there(st, to, None);
            lemma_each_joined(seq![x], rest, then);
            lemma_each_one(x, then);
            assert(then(x) == seq![holding(x, number, from)]);
        } else {
            assert(Seq::<State>::empty() + rest =~= rest);
            assert(Seq::<State>::empty() + met_down(bit, s, st, Some((number, from)), to - 1)
                =~= met_down(bit, s, st, Some((number, from)), to - 1));
        }
    } else {
        lemma_each_none(then);
    }
}

/// A greedy repetition of a class with a least count leads to each place that far or
/// further, the furthest first.
pub(super) proof fn lemma_run_least(parts: Seq<Part>, s: Text, st: State, least: nat, later: bool)
    requires
        st.at <= s.len(),
    ensures
        passes(Tree::One(parts, false), s, least, None, false, true, later, st) == range_down(
            st,
            (st.at + least) as int,
            (st.at + span(parts, false, s, st.at)) as int,
            None,
        ),
    decreases least,
{
    if least == 0 {
        lemma_greedy(parts, false, s, st, None, later);
    } else {
        let item = Tree::One(parts, false);
        let go = and_go_on(item, s, least, None, false, true, later, st.at);
        let all = passes(item, s, least, None, false, true, later, st);
        assert(all == each(outcomes(item, s, st), go));
        lemma_one_of(parts, false, s, st);
        let high = (st.at + span(parts, false, s, st.at)) as int;
        if st.at < s.len() && takes(parts, false, s[st.at as int]) {
            let x = moved(st, 1);
            lemma_each_one(x, go);
            assert(go(x) == behind_pass(item, s, least, None, false, true, later, st.at, x));
            lemma_run_least(parts, s, x, (least - 1) as nat, true);
            assert(x.at + span(parts, false, s, x.at) == high);
            lemma_down_same(st, x, (st.at + least) as int, high);
        } else {
            lemma_each_none(go);
            assert(range_down(st, (st.at + least) as int, high, None) =~= Seq::<State>::empty());
        }
    }
}

/// A character or none: past it and then staying, where it stands.
pub(super) proof fn lemma_maybe_char(c: char, s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(maybe_char(c), s, st) == if st.at < s.len() && s[st.at as int] == c {
            seq![moved(st, 1), st]
        } else {
            seq![st]
        },
{
    let item = one(c, Case::Exact);
    let go = and_go_on(item, s, 0, Some(1), false, true, false, st.at);
    assert(outcomes(maybe_char(c), s, st) == passes(item, s, 0, Some(1), false, true, false, st));
    assert(passes(item, s, 0, Some(1), false, true, false, st) == each(outcomes(item, s, st), go)
        + seq![st]);
    if st.at < s.len() {
        lemma_one_taken(c, s[st.at as int]);
    }
    if st.at < s.len() && s[st.at as int] == c {
        let x = moved(st, 1);
        assert(outcomes(item, s, st) == seq![x]);
        lemma_each_one(x, go);
        assert(go(x) == behind_pass(item, s, 0, Some(1), false, true, false, st.at, x));
        assert(less(Some(1nat)) == Some(0nat));
        assert(less(Some(0nat)) == Some(0nat));
        assert(go(x) == seq![x]);
        assert(seq![x] + seq![st] =~= seq![x, st]);
    } else {
        assert(outcomes(item, s, st) == Seq::<State>::empty());
        lemma_each_none(go);
        assert(Seq::<State>::empty() + seq![st] =~= seq![st]);
    }
}

/// An item or none, each pass taking something: what it leads to, and then staying.
pub(super) proof fn lemma_maybe_item(item: Tree, s: Text, st: State)
    requires
        st.at <= s.len(),
        forall|i: int|
            0 <= i < outcomes(item, s, st).len() ==> st.at < (#[trigger] outcomes(
                item,
                s,
                st,
            )[i]).at <= s.len(),
    ensures
        outcomes(maybe(item), s, st) == outcomes(item, s, st) + seq![st],
{
    let go = and_go_on(item, s, 0, Some(1), false, true, false, st.at);
    assert(outcomes(maybe(item), s, st) == passes(item, s, 0, Some(1), false, true, false, st));
    assert(passes(item, s, 0, Some(1), false, true, false, st) == each(outcomes(item, s, st), go)
        + seq![st]);
    assert forall|i: int| 0 <= i < outcomes(item, s, st).len() implies go(
        #[trigger] outcomes(item, s, st)[i],
    ) == seq![outcomes(item, s, st)[i]] by {
        let x = outcomes(item, s, st)[i];
        assert(go(x) == behind_pass(item, s, 0, Some(1), false, true, false, st.at, x));
        assert(less(Some(1nat)) == Some(0nat));
        assert(less(Some(0nat)) == Some(0nat));
    }
    lemma_each_kept(outcomes(item, s, st), go);
}

/// Each that leads to itself alone.
pub(super) proof fn lemma_each_kept(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        forall|i: int| 0 <= i < of.len() ==> then(#[trigger] of[i]) == seq![of[i]],
    ensures
        each(of, then) == of,
    decreases of.len(),
{
    if of.len() > 0 {
        let x = of[0];
        let rest = of.skip(1);
        assert(of =~= seq![x] + rest);
        assert forall|i: int| 0 <= i < rest.len() implies then(#[trigger] rest[i]) == seq![
            rest[i],
        ] by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_each_kept(rest, then);
        lemma_each_joined(seq![x], rest, then);
        lemma_each_one(x, then);
    } else {
        lemma_each_none(then);
        assert(of =~= Seq::<State>::empty());
    }
}

/// What each place of a range is, by its number.
pub(super) proof fn lemma_range_at(st: State, low: int, high: int, i: int)
    requires
        0 <= i < range_down(st, low, high, None).len(),
    ensures
        range_down(st, low, high, None)[i] == there(st, high - i, None),
        i <= high - low,
    decreases high - low + 1,
{
    if low <= high && i > 0 {
        lemma_range_at(st, low, high - 1, i - 1);
    }
}

/// Two ranges that meet are one.
pub(super) proof fn lemma_ranges_meet(st: State, low: int, mid: int, high: int)
    requires
        low <= mid + 1,
        mid <= high,
    ensures
        range_down(st, mid + 1, high, None) + range_down(st, low, mid, None) == range_down(
            st,
            low,
            high,
            None,
        ),
    decreases high - mid,
{
    if mid < high {
        lemma_ranges_meet(st, low, mid, high - 1);
        assert(range_down(st, mid + 1, high, None) + range_down(st, low, mid, None) =~= range_down(
            st,
            low,
            high,
            None,
        ));
    } else {
        assert(range_down(st, mid + 1, high, None) =~= Seq::<State>::empty());
        assert(range_down(st, mid + 1, high, None) + range_down(st, low, mid, None) =~= range_down(
            st,
            low,
            high,
            None,
        ));
    }
}

/// Where the places a bit takes are those of two ranges, they are the further and then the
/// nearer.
pub(super) proof fn lemma_down_two(
    bit: Bit,
    s: Text,
    st: State,
    group: Option<(nat, nat)>,
    low1: int,
    high1: int,
    low2: int,
    high2: int,
    to: int,
)
    requires
        st.at <= low1,
        st.at <= low2,
        high1 < low2,
        high1 <= s.len(),
        high2 <= s.len(),
        to <= s.len(),
        forall|t: int|
            st.at <= t <= s.len() ==> (#[trigger] meets(bit, s.subrange(st.at as int, t)) <==> low1
                <= t <= high1 || low2 <= t <= high2),
    ensures
        met_down(bit, s, st, group, to) == range_down(
            st,
            low2,
            if to <= high2 {
                to
            } else {
                high2
            },
            group,
        ) + range_down(
            st,
            low1,
            if to <= high1 {
                to
            } else {
                high1
            },
            group,
        ),
    decreases to - st.at + 1,
{
    let top1 = if to <= high1 {
        to
    } else {
        high1
    };
    let top2 = if to <= high2 {
        to
    } else {
        high2
    };
    let was1 = if to - 1 <= high1 {
        to - 1
    } else {
        high1
    };
    let was2 = if to - 1 <= high2 {
        to - 1
    } else {
        high2
    };
    let want = range_down(st, low2, top2, group) + range_down(st, low1, top1, group);
    if st.at <= to {
        lemma_down_two(bit, s, st, group, low1, high1, low2, high2, to - 1);
        let more = met_down(bit, s, st, group, to - 1);
        if low2 <= to <= high2 {
            assert(meets(bit, s.subrange(st.at as int, to)));
            assert(top1 == was1);
            assert(seq![there(st, to, group)] + more =~= want);
        } else {
            assert(Seq::<State>::empty() + more =~= more);
            assert(range_down(st, low2, top2, group) =~= range_down(st, low2, was2, group));
            if low1 <= to <= high1 {
                assert(meets(bit, s.subrange(st.at as int, to)));
                assert(range_down(st, low2, top2, group) =~= Seq::<State>::empty());
                assert(seq![there(st, to, group)] + more =~= want);
            } else {
                assert(!meets(bit, s.subrange(st.at as int, to)));
                assert(range_down(st, low1, top1, group) =~= range_down(st, low1, was1, group));
            }
        }
    } else {
        assert(range_down(st, low1, top1, group) =~= Seq::<State>::empty());
        assert(range_down(st, low2, top2, group) =~= Seq::<State>::empty());
        assert(want =~= Seq::<State>::empty());
    }
}

} // verus!
