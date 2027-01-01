//! What such trees lead to, and in which order: texts, `.*?` and the groups `(.*?)`,
//! `( *[^ ].*?)` and `(.*?[^ ])`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// The first outcome.
pub open spec fn first(of: Seq<State>) -> Option<State> {
    first_of(of, Want::Any)
}

/// The first of each, one by one.
pub(super) proof fn lemma_first_each(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        of.len() > 0,
    ensures
        first(each(of, then)) == match first(then(of[0])) {
            Some(x) => Some(x),
            None => first(each(of.skip(1), then)),
        },
{
    let a = then(of[0]);
    let b = each(of.skip(1), then);
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
    }
}

/// Of one state, what it leads to.
pub(super) proof fn lemma_each_one(x: State, then: spec_fn(State) -> Seq<State>)
    ensures
        each(seq![x], then) == then(x),
{
    assert(seq![x].skip(1) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), then) =~= Seq::<State>::empty());
    assert(then(x) + Seq::<State>::empty() =~= then(x));
}

/// Of none, nothing.
pub(super) proof fn lemma_each_none(then: spec_fn(State) -> Seq<State>)
    ensures
        each(Seq::<State>::empty(), then) == Seq::<State>::empty(),
{
}

/// A place further on, with the same groups.
pub open spec fn moved(st: State, n: nat) -> State {
    State { at: st.at + n, groups: st.groups }
}

/// What a text leads to: what stands behind it, where it stands there.
pub(super) proof fn lemma_letters(t: Text, rest: Tree, s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(letters_then(t, rest), s, st) == if st.at + t.len() <= s.len() && s.subrange(
            st.at as int,
            (st.at + t.len()) as int,
        ) == t {
            outcomes(rest, s, moved(st, t.len()))
        } else {
            Seq::<State>::empty()
        },
    decreases t.len(),
{
    let here = s.subrange(st.at as int, (st.at + t.len()) as int);
    if t.len() == 0 {
        assert(here =~= t);
        assert(moved(st, 0) == st);
    } else {
        let item = one(t[0], Case::Exact);
        let behind = letters_then(t.skip(1), rest);
        let x = moved(st, 1);
        assert(outcomes(letters_then(t, rest), s, st) == each(
            outcomes(item, s, st),
            and_then(behind, s),
        ));
        if st.at < s.len() {
            lemma_one_taken(t[0], s[st.at as int]);
        }
        if st.at < s.len() && s[st.at as int] == t[0] {
            assert(outcomes(item, s, st) == seq![x]);
            lemma_each_one(x, and_then(behind, s));
            lemma_letters(t.skip(1), rest, s, x);
            let next = s.subrange(x.at as int, (x.at + t.skip(1).len()) as int);
            assert(moved(x, t.skip(1).len()) == moved(st, t.len()));
            if st.at + t.len() <= s.len() {
                if here == t {
                    assert(next =~= t.skip(1)) by {
                        assert forall|i: int| 0 <= i < next.len() implies next[i] == t.skip(
                            1,
                        )[i] by {
                            assert(next[i] == here[i + 1]);
                        }
                    }
                } else if next == t.skip(1) {
                    assert forall|i: int| 0 <= i < t.len() implies here[i] == t[i] by {
                        if i > 0 {
                            assert(here[i] == next[i - 1]);
                            assert(t[i] == t.skip(1)[i - 1]);
                        }
                    }
                    assert(here =~= t);
                }
            }
        } else {
            assert(outcomes(item, s, st) == Seq::<State>::empty());
            lemma_each_none(and_then(behind, s));
            if st.at + t.len() <= s.len() && here == t {
                assert(here[0] == s[st.at as int]);
            }
        }
    }
}

/// A character takes itself alone.
pub(super) proof fn lemma_one_taken(c: char, of: char)
    ensures
        one(c, Case::Exact) matches Tree::One(parts, negated) && takes(parts, negated, of) == (of
            == c),
{
    if let Tree::One(parts, negated) = one(c, Case::Exact) {
        assert(parts.len() == 1);
        assert(crate::pattern::holds(parts[0].of, c));
        if of == c {
            assert(crate::pattern::alike(Case::Exact, of, c));
            assert(crate::pattern::in_part(parts[0], of));
        } else {
            assert(!crate::pattern::in_part(parts[0], of)) by {
                assert forall|x: char|
                    crate::pattern::alike(
                        Case::Exact,
                        of,
                        x,
                    ) implies !#[trigger] crate::pattern::holds(parts[0].of, x) by {}
            }
        }
    }
}

/// A state at the end of a group, where one is meant: its number, and where it starts.
pub open spec fn marked(x: State, group: Option<(nat, nat)>) -> State {
    match group {
        Some((number, from)) => holding(x, number, from),
        None => x,
    }
}

/// Every place from a state on, the nearest first.
pub open spec fn run(s: Text, st: State, group: Option<(nat, nat)>) -> Seq<State>
    decreases s.len() - st.at,
{
    if st.at < s.len() {
        seq![marked(st, group)] + run(s, moved(st, 1), group)
    } else {
        seq![marked(st, group)]
    }
}

/// `.*?` leads to each.
proof fn lemma_passes(s: Text, st: State, later: bool)
    requires
        st.at <= s.len(),
    ensures
        passes(Tree::One(Seq::empty(), true), s, 0, None, true, true, later, st) == run(
            s,
            st,
            None,
        ),
    decreases s.len() - st.at,
{
    let any = Tree::One(Seq::empty(), true);
    let go = and_go_on(any, s, 0, None, true, true, later, st.at);
    if st.at < s.len() {
        let x = moved(st, 1);
        assert(takes(Seq::empty(), true, s[st.at as int]));
        assert(outcomes(any, s, st) == seq![x]);
        lemma_each_one(x, go);
        lemma_passes(s, x, true);
        assert(go(x) == behind_pass(any, s, 0, None, true, true, later, st.at, x));
        assert(go(x) == run(s, x, None));
    } else {
        assert(outcomes(any, s, st) == Seq::<State>::empty());
        lemma_each_none(go);
        assert(seq![st] + Seq::<State>::empty() =~= seq![st]);
    }
}

/// Each of them at the end of a group.
proof fn lemma_run_held(s: Text, st: State, number: nat, from: nat)
    requires
        st.at <= s.len(),
    ensures
        each(run(s, st, None), and_hold(number, from)) == run(s, st, Some((number, from))),
    decreases s.len() - st.at,
{
    let then = and_hold(number, from);
    if st.at < s.len() {
        lemma_run_held(s, moved(st, 1), number, from);
        assert(run(s, st, None).skip(1) =~= run(s, moved(st, 1), None));
        assert(run(s, st, None)[0] == st);
    } else {
        lemma_each_one(st, then);
    }
}

/// Nothing behind each changes none.
proof fn lemma_run_empty(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        each(run(s, st, None), and_then(Tree::Empty, s)) == run(s, st, None),
    decreases s.len() - st.at,
{
    let then = and_then(Tree::Empty, s);
    assert(then(st) == seq![st]);
    if st.at < s.len() {
        lemma_run_empty(s, moved(st, 1));
        assert(run(s, st, None).skip(1) =~= run(s, moved(st, 1), None));
        assert(run(s, st, None)[0] == st);
    } else {
        lemma_each_one(st, then);
    }
}

/// `(.*?)` leads to each place, the group holding what lies between.
pub(super) proof fn lemma_held(s: Text, st: State, number: Option<nat>)
    requires
        st.at <= s.len(),
    ensures
        outcomes(any_lazy(), s, st) == run(s, st, None),
        outcomes(held_any(number), s, st) == run(
            s,
            st,
            match number {
                Some(number) => Some((number, st.at)),
                None => None,
            },
        ),
{
    lemma_passes(s, st, false);
    lemma_run_empty(s, st);
    let inner = before(any_lazy(), Tree::Empty);
    assert(outcomes(any_lazy(), s, st) == run(s, st, None));
    assert(outcomes(inner, s, st) == each(outcomes(any_lazy(), s, st), and_then(Tree::Empty, s)));
    if let Some(number) = number {
        lemma_run_held(s, st, number, st.at);
    }
}

/// How many spaces stand from a place on.
pub open spec fn blanks(s: Text, at: nat) -> nat
    decreases s.len() - at,
{
    if at < s.len() && s[at as int] == ' ' {
        1 + blanks(s, at + 1)
    } else {
        0
    }
}

/// They are spaces, and what stands behind them is none.
pub(super) proof fn lemma_blanks(s: Text, at: nat)
    requires
        at <= s.len(),
    ensures
        at + blanks(s, at) <= s.len(),
        forall|i: int| at <= i < at + blanks(s, at) ==> #[trigger] s[i] == ' ',
        at + blanks(s, at) < s.len() ==> s[(at + blanks(s, at)) as int] != ' ',
    decreases s.len() - at,
{
    if at < s.len() && s[at as int] == ' ' {
        lemma_blanks(s, at + 1);
    }
}

/// Of one list behind another, what the first leads to and then what the second does.
pub(super) proof fn lemma_each_joined(
    a: Seq<State>,
    b: Seq<State>,
    then: spec_fn(State) -> Seq<State>,
)
    ensures
        each(a + b, then) == each(a, then) + each(b, then),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(Seq::<State>::empty() + each(b, then) =~= each(b, then));
    } else {
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert((a + b)[0] == a[0]);
        lemma_each_joined(a.skip(1), b, then);
        assert(then(a[0]) + (each(a.skip(1), then) + each(b, then)) =~= then(a[0]) + each(
            a.skip(1),
            then,
        ) + each(b, then));
    }
}

/// `[^ ]` leads on past a character that is no space.
proof fn lemma_behind_spaces(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(behind_spaces(), s, st) == if st.at < s.len() && s[st.at as int] != ' ' {
            run(s, moved(st, 1), None)
        } else {
            Seq::<State>::empty()
        },
{
    let rest = before(any_lazy(), Tree::Empty);
    assert(outcomes(behind_spaces(), s, st) == each(
        outcomes(no_space(), s, st),
        and_then(rest, s),
    ));
    if st.at < s.len() {
        lemma_one_taken(' ', s[st.at as int]);
        let parts = seq![Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact }];
        assert(one(' ', Case::Exact) == Tree::One(parts, false));
        assert(takes(parts, true, s[st.at as int]) == !takes(parts, false, s[st.at as int]));
    }
    if st.at < s.len() && s[st.at as int] != ' ' {
        let x = moved(st, 1);
        assert(outcomes(no_space(), s, st) == seq![x]);
        lemma_each_one(x, and_then(rest, s));
        lemma_held(s, x, None);
        lemma_run_empty(s, x);
        assert(outcomes(rest, s, x) == each(outcomes(any_lazy(), s, x), and_then(Tree::Empty, s)));
    } else {
        assert(outcomes(no_space(), s, st) == Seq::<State>::empty());
        lemma_each_none(and_then(rest, s));
    }
}

/// ` *` takes every space: from any place before the last of them `[^ ]` leads nowhere.
proof fn lemma_spaces(s: Text, st: State, later: bool)
    requires
        st.at <= s.len(),
    ensures
        each(
            passes(one(' ', Case::Exact), s, 0, None, false, true, later, st),
            and_then(behind_spaces(), s),
        ) == outcomes(behind_spaces(), s, moved(st, blanks(s, st.at))),
    decreases s.len() - st.at,
{
    let item = one(' ', Case::Exact);
    let go = and_go_on(item, s, 0, None, false, true, later, st.at);
    let then = and_then(behind_spaces(), s);
    let all = passes(item, s, 0, None, false, true, later, st);
    assert(all == each(outcomes(item, s, st), go) + seq![st]);
    if st.at < s.len() {
        lemma_one_taken(' ', s[st.at as int]);
    }
    lemma_each_one(st, then);
    assert(then(st) == outcomes(behind_spaces(), s, st));
    if st.at < s.len() && s[st.at as int] == ' ' {
        let x = moved(st, 1);
        assert(outcomes(item, s, st) == seq![x]);
        lemma_each_one(x, go);
        assert(go(x) == behind_pass(item, s, 0, None, false, true, later, st.at, x));
        let further = passes(item, s, 0, None, false, true, true, x);
        assert(all == further + seq![st]);
        lemma_each_joined(further, seq![st], then);
        lemma_spaces(s, x, true);
        lemma_behind_spaces(s, st);
        assert(blanks(s, st.at) == 1 + blanks(s, x.at));
        assert(moved(x, blanks(s, x.at)) == moved(st, blanks(s, st.at)));
        assert(each(further, then) + Seq::<State>::empty() =~= each(further, then));
    } else {
        assert(outcomes(item, s, st) == Seq::<State>::empty());
        lemma_each_none(go);
        assert(all =~= seq![st]);
        assert(moved(st, 0) == st);
    }
}

/// `( *[^ ].*?)` leads to each place behind the first character that is no space, the group
/// holding what lies between; to none where there is no such character.
pub(super) proof fn lemma_solid(s: Text, st: State, number: Option<nat>)
    requires
        st.at <= s.len(),
    ensures
        outcomes(group_tree(Must::HasSolid, number), s, st) == if st.at + blanks(s, st.at)
            < s.len() {
            run(
                s,
                moved(st, blanks(s, st.at) + 1),
                match number {
                    Some(number) => Some((number, st.at)),
                    None => None,
                },
            )
        } else {
            Seq::<State>::empty()
        },
{
    let inner = before(spaces(), behind_spaces());
    lemma_blanks(s, st.at);
    lemma_spaces(s, st, false);
    let x = moved(st, blanks(s, st.at));
    lemma_behind_spaces(s, x);
    assert(outcomes(spaces(), s, st) == passes(
        one(' ', Case::Exact),
        s,
        0,
        None,
        false,
        true,
        false,
        st,
    ));
    assert(outcomes(inner, s, st) == each(outcomes(spaces(), s, st), and_then(behind_spaces(), s)));
    let found = outcomes(inner, s, st);
    assert(found == outcomes(behind_spaces(), s, x));
    if x.at < s.len() {
        assert(moved(x, 1) == moved(st, blanks(s, st.at) + 1));
        if let Some(number) = number {
            lemma_run_held(s, moved(x, 1), number, st.at);
        }
    } else if let Some(number) = number {
        lemma_each_none(and_hold(number, st.at));
    }
}

/// Every place behind a character that is no space, from a state on, the nearest first.
pub open spec fn ends_run(s: Text, st: State, group: Option<(nat, nat)>) -> Seq<State>
    decreases s.len() - st.at,
{
    if st.at < s.len() {
        let more = ends_run(s, moved(st, 1), group);
        if s[st.at as int] != ' ' {
            seq![marked(moved(st, 1), group)] + more
        } else {
            more
        }
    } else {
        Seq::empty()
    }
}

/// `[^ ]` takes a character that is no space.
proof fn lemma_no_space(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(no_space(), s, st) == if st.at < s.len() && s[st.at as int] != ' ' {
            seq![moved(st, 1)]
        } else {
            Seq::<State>::empty()
        },
{
    if st.at < s.len() {
        lemma_one_taken(' ', s[st.at as int]);
        let parts = seq![Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact }];
        assert(one(' ', Case::Exact) == Tree::One(parts, false));
        assert(takes(parts, true, s[st.at as int]) == !takes(parts, false, s[st.at as int]));
    }
}

/// `[^ ]` behind each place.
proof fn lemma_run_solid(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        each(run(s, st, None), and_then(before(no_space(), Tree::Empty), s)) == ends_run(
            s,
            st,
            None,
        ),
    decreases s.len() - st.at,
{
    let last = before(no_space(), Tree::Empty);
    let then = and_then(last, s);
    let here = then(st);
    lemma_no_space(s, st);
    assert(here == outcomes(last, s, st));
    assert(outcomes(last, s, st) == each(outcomes(no_space(), s, st), and_then(Tree::Empty, s)));
    if st.at < s.len() && s[st.at as int] != ' ' {
        let x = moved(st, 1);
        lemma_each_one(x, and_then(Tree::Empty, s));
        assert(and_then(Tree::Empty, s)(x) == seq![x]);
        assert(here == seq![x]);
    } else {
        lemma_each_none(and_then(Tree::Empty, s));
        assert(here == Seq::<State>::empty());
    }
    if st.at < s.len() {
        let more = run(s, moved(st, 1), None);
        assert(run(s, st, None) =~= seq![st] + more);
        lemma_each_joined(seq![st], more, then);
        lemma_each_one(st, then);
        lemma_run_solid(s, moved(st, 1));
        assert(here + ends_run(s, moved(st, 1), None) =~= ends_run(s, st, None));
    } else {
        lemma_each_one(st, then);
        assert(here =~= ends_run(s, st, None));
    }
}

/// Each of them at the end of a group.
proof fn lemma_ends_held(s: Text, st: State, number: nat, from: nat)
    requires
        st.at <= s.len(),
    ensures
        each(ends_run(s, st, None), and_hold(number, from)) == ends_run(
            s,
            st,
            Some((number, from)),
        ),
    decreases s.len() - st.at,
{
    let then = and_hold(number, from);
    if st.at < s.len() {
        let x = moved(st, 1);
        lemma_ends_held(s, x, number, from);
        if s[st.at as int] != ' ' {
            lemma_each_joined(seq![x], ends_run(s, x, None), then);
            lemma_each_one(x, then);
            assert(then(x) == seq![holding(x, number, from)]);
        }
    } else {
        lemma_each_none(then);
    }
}

/// `(.*?[^ ])` leads to each place behind a character that is no space, the group holding
/// what lies between.
pub(super) proof fn lemma_ends(s: Text, st: State, number: Option<nat>)
    requires
        st.at <= s.len(),
    ensures
        outcomes(group_tree(Must::EndsSolid, number), s, st) == ends_run(
            s,
            st,
            match number {
                Some(number) => Some((number, st.at)),
                None => None,
            },
        ),
{
    lemma_held(s, st, None);
    lemma_run_solid(s, st);
    assert(outcomes(to_solid(), s, st) == each(
        outcomes(any_lazy(), s, st),
        and_then(before(no_space(), Tree::Empty), s),
    ));
    if let Some(number) = number {
        lemma_ends_held(s, st, number, st.at);
    }
}

} // verus!
