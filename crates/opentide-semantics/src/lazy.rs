//! What a pattern of texts and of anything between them matches: `(?s)^.*?ab(.*?)c(.*?)$`
//! (specs/mir.md, "Regular expressions").
//!
//! Such a pattern is a list of [`Bit`]s. Its first match is a split of the text in as many
//! parts (`reaches`), and of the splits there are the one whose first part is as short as
//! can be, then the next (`sooner`): `.*?` prefers to stop. A part may be one that has to
//! hold a character that is no space, `( *[^ ].*?)`, or to end in one, `(.*?[^ ])`: either
//! is tried from short to long too. Languages say that of their own
//! patterns (KQL's `parse`), so a lowering that writes one as a regular expression is proved
//! with `lemma_captured` and `lemma_matched`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::anchors::{after_start, entries, lemma_matches_past, lemma_unquoted_head, no_met};
#[cfg(verus_keep_ghost)]
use crate::pattern::{
    Chars, How, Part, Place, State, Tree, Want, all_matches, among, and_go_on, and_hold, and_then,
    behind_pass, captures, each, first_of, fresh, from_here, holding, is_in, is_place,
    matches_from, narrowest, outcomes, outcomes_in, passes, room, takes,
};
#[cfg(verus_keep_ghost)]
use crate::perl::*;
#[cfg(verus_keep_ghost)]
use crate::text::{Asks, read_pattern, regex_matches};
use crate::value::Text;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};

verus! {

/// A part of such a pattern.
pub ghost enum Bit {
    /// A text, as it is written.
    Letters(Text),
    /// `.*?`.
    Any,
    /// A group: `(.*?)`, or one that its part has to meet more with.
    Held(Must),
}

/// What the part of a group has to be.
pub ghost enum Must {
    /// Anything: `(.*?)`.
    Any,
    /// A text with a character that is no space (U+0020): `( *[^ ].*?)`.
    HasSolid,
    /// A text that ends in such a character: `(.*?[^ ])`.
    EndsSolid,
}

/// Whether a text has a character that is no space (U+0020).
pub open spec fn has_solid(t: Text) -> bool {
    exists|k: int| 0 <= k < t.len() && #[trigger] t[k] != ' '
}

/// Whether a text ends in one.
pub open spec fn ends_solid(t: Text) -> bool {
    t.len() > 0 && t[t.len() - 1] != ' '
}

/// Whether a text may be the part of a bit.
pub open spec fn meets(bit: Bit, part: Text) -> bool {
    match bit {
        Bit::Held(Must::HasSolid) => has_solid(part),
        Bit::Held(Must::EndsSolid) => ends_solid(part),
        _ => true,
    }
}

// ------------------------------------------------------------------ the splits
/// Whether some texts are a split of what stands from a place on: a part for each bit, up to
/// the end where the pattern is `closed`.
pub open spec fn reaches(bits: Seq<Bit>, closed: bool, s: Text, at: nat, of: Seq<Text>) -> bool
    decreases bits.len(),
{
    &&& of.len() == bits.len()
    &&& at <= s.len()
    &&& if bits.len() == 0 {
        closed ==> at == s.len()
    } else {
        let n = of[0].len();
        &&& at + n <= s.len()
        &&& of[0] == s.subrange(at as int, (at + n) as int)
        &&& bits[0] matches Bit::Letters(t) ==> of[0] == t
        &&& meets(bits[0], of[0])
        &&& reaches(bits.skip(1), closed, s, at + n, of.skip(1))
    }
}

/// Whether the first part of one split that is not as long as that of another is shorter.
pub open spec fn sooner(a: Seq<Text>, b: Seq<Text>) -> bool
    decreases a.len(),
{
    a.len() > 0 && b.len() > 0 && (a[0].len() < b[0].len() || (a[0].len() == b[0].len() && sooner(
        a.skip(1),
        b.skip(1),
    )))
}

/// Whether a split is the one that a pattern finds.
pub open spec fn is_first(bits: Seq<Bit>, closed: bool, s: Text, at: nat, of: Seq<Text>) -> bool {
    &&& reaches(bits, closed, s, at, of)
    &&& forall|o: Seq<Text>| #[trigger] reaches(bits, closed, s, at, o) ==> !sooner(o, of)
}

/// How many groups some bits hold.
pub open spec fn held(bits: Seq<Bit>) -> nat
    decreases bits.len(),
{
    if bits.len() == 0 {
        0
    } else {
        held(bits.skip(1)) + if bits[0] is Held {
            1nat
        } else {
            0
        }
    }
}

/// What the groups hold behind a split, `n` of them being before it.
pub open spec fn holds_of(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
) -> Seq<Option<(nat, nat)>>
    decreases bits.len(),
{
    if bits.len() == 0 || of.len() == 0 {
        groups
    } else {
        let to = at + of[0].len();
        if bits[0] is Held {
            holds_of(bits.skip(1), n + 1, to, of.skip(1), groups.update(n as int, Some((at, to))))
        } else {
            holds_of(bits.skip(1), n, to, of.skip(1), groups)
        }
    }
}

// ------------------------------------------------------------------ the tree
/// `.*?`, where `.` takes every character.
pub open spec fn any_lazy() -> Tree {
    Tree::Repeat(Box::new(Tree::One(Seq::empty(), true)), 0, None, How::Lazy, true)
}

/// One item and what stands behind it.
pub open spec fn before(a: Tree, b: Tree) -> Tree {
    Tree::Row(Box::new(a), Box::new(b))
}

/// A text and what stands behind it.
pub open spec fn letters_then(t: Text, rest: Tree) -> Tree
    decreases t.len(),
{
    if t.len() == 0 {
        rest
    } else {
        before(one(t[0], Case::Exact), letters_then(t.skip(1), rest))
    }
}

/// `(.*?)` as the group of a number, or of none.
pub open spec fn held_any(number: Option<nat>) -> Tree {
    Tree::Group(number, Box::new(before(any_lazy(), Tree::Empty)))
}

/// ` *`.
pub open spec fn spaces() -> Tree {
    Tree::Repeat(Box::new(one(' ', Case::Exact)), 0, None, How::Greedy, true)
}

/// `[^ ]`.
pub open spec fn no_space() -> Tree {
    Tree::One(seq![Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact }], true)
}

/// `[^ ].*?`.
pub open spec fn behind_spaces() -> Tree {
    before(no_space(), before(any_lazy(), Tree::Empty))
}

/// `.*?[^ ]`.
pub open spec fn to_solid() -> Tree {
    before(any_lazy(), before(no_space(), Tree::Empty))
}

/// `(.*?)`, `( *[^ ].*?)` or `(.*?[^ ])`.
pub open spec fn group_tree(must: Must, number: Option<nat>) -> Tree {
    match must {
        Must::Any => held_any(number),
        Must::HasSolid => Tree::Group(number, Box::new(before(spaces(), behind_spaces()))),
        Must::EndsSolid => Tree::Group(number, Box::new(to_solid())),
    }
}

/// What such a pattern is read as behind its `^`, `n` groups being before it. Where nobody asks
/// what a group holds, none captures (`seen`).
pub open spec fn tree_of(bits: Seq<Bit>, n: nat, seen: bool, closed: bool) -> Tree
    decreases bits.len(),
{
    if bits.len() == 0 {
        if closed {
            before(Tree::At(Place::End), Tree::Empty)
        } else {
            Tree::Empty
        }
    } else {
        match bits[0] {
            Bit::Letters(t) => letters_then(t, tree_of(bits.skip(1), n, seen, closed)),
            Bit::Any => before(any_lazy(), tree_of(bits.skip(1), n, seen, closed)),
            Bit::Held(must) => before(
                group_tree(
                    must,
                    if seen {
                        Some(n + 1)
                    } else {
                        None
                    },
                ),
                tree_of(bits.skip(1), n + 1, seen, closed),
            ),
        }
    }
}

// ------------------------------------------------------------------ first outcomes
/// The first outcome.
pub open spec fn first(of: Seq<State>) -> Option<State> {
    first_of(of, Want::Any)
}

/// The first of each, one by one.
proof fn lemma_first_each(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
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
proof fn lemma_each_one(x: State, then: spec_fn(State) -> Seq<State>)
    ensures
        each(seq![x], then) == then(x),
{
    assert(seq![x].skip(1) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), then) =~= Seq::<State>::empty());
    assert(then(x) + Seq::<State>::empty() =~= then(x));
}

/// Of none, nothing.
proof fn lemma_each_none(then: spec_fn(State) -> Seq<State>)
    ensures
        each(Seq::<State>::empty(), then) == Seq::<State>::empty(),
{
}

/// A place further on, with the same groups.
pub open spec fn moved(st: State, n: nat) -> State {
    State { at: st.at + n, groups: st.groups }
}

/// What a text leads to: what stands behind it, where it stands there.
proof fn lemma_letters(t: Text, rest: Tree, s: Text, st: State)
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
proof fn lemma_one_taken(c: char, of: char)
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

// ------------------------------------------------------------------ `.*?`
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
proof fn lemma_held(s: Text, st: State, number: Option<nat>)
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

// ------------------------------------------------------------------ `( *[^ ].*?)`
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
proof fn lemma_blanks(s: Text, at: nat)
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
proof fn lemma_each_joined(a: Seq<State>, b: Seq<State>, then: spec_fn(State) -> Seq<State>)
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
proof fn lemma_solid(s: Text, st: State, number: Option<nat>)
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

// ------------------------------------------------------------------ `(.*?[^ ])`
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
proof fn lemma_ends(s: Text, st: State, number: Option<nat>)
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

// ------------------------------------------------------------------ the first match
/// What the groups of a state are behind a part of this length that starts at `from`.
spec fn groups_behind(st: State, number: nat, from: nat, to: nat) -> Seq<Option<(nat, nat)>> {
    if 0 < number <= st.groups.len() {
        st.groups.update(number - 1, Some((from, to)))
    } else {
        st.groups
    }
}

/// Whether what a tree leads to first is what the first split says.
spec fn is_told(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    r: Option<State>,
) -> bool {
    match r {
        None => forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of),
        Some(x) => exists|of: Seq<Text>| #[trigger]
            is_first(bits, closed, s, st.at, of) && x.groups == if seen {
                holds_of(bits, n, st.at, of, st.groups)
            } else {
                st.groups
            },
    }
}

/// The first outcome of such a tree is the first split.
proof fn lemma_first(bits: Seq<Bit>, n: nat, seen: bool, closed: bool, s: Text, st: State)
    requires
        st.at <= s.len(),
        seen ==> n + held(bits) <= st.groups.len(),
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(outcomes(tree_of(bits, n, seen, closed), s, st)),
        ),
    decreases bits.len(), 0nat,
{
    let t = tree_of(bits, n, seen, closed);
    let r = first(outcomes(t, s, st));
    if bits.len() == 0 {
        lemma_at_end(s, st);
        let none = Seq::<Text>::empty();
        if closed ==> st.at == s.len() {
            assert(outcomes(t, s, st) == seq![st]);
            assert(r == Some(st));
            assert(reaches(bits, closed, s, st.at, none));
            assert(is_first(bits, closed, s, st.at, none));
        } else {
            assert(outcomes(t, s, st) == Seq::<State>::empty());
        }
    } else {
        let more = bits.skip(1);
        match bits[0] {
            Bit::Letters(text) => {
                let rest = tree_of(more, n, seen, closed);
                lemma_letters(text, rest, s, st);
                let x = moved(st, text.len());
                if x.at <= s.len() && s.subrange(st.at as int, x.at as int) == text {
                    lemma_first(more, n, seen, closed, s, x);
                    lemma_one_part(bits, n, seen, closed, s, st, text, r);
                } else {
                    assert forall|of: Seq<Text>|
                        !#[trigger] reaches(bits, closed, s, st.at, of) by {}
                }
            },
            Bit::Any => {
                let rest = tree_of(more, n, seen, closed);
                lemma_held(s, st, None);
                lemma_run(bits, n, seen, closed, s, st, 0, None);
                assert(moved(st, 0) == st);
            },
            Bit::Held(Must::HasSolid) => {
                let number = if seen {
                    Some(n + 1)
                } else {
                    None
                };
                let rest = tree_of(more, n + 1, seen, closed);
                let to = st.at + blanks(s, st.at);
                lemma_blanks(s, st.at);
                lemma_solid(s, st, number);
                assert forall|of: Seq<Text>| #[trigger]
                    reaches(bits, closed, s, st.at, of) implies to < s.len() && of[0].len()
                    >= blanks(s, st.at) + 1 by {
                    let k = choose|k: int| 0 <= k < of[0].len() && #[trigger] of[0][k] != ' ';
                    assert(of[0][k] == s[st.at + k]);
                }
                if to < s.len() {
                    let part = s.subrange(st.at as int, (to + 1) as int);
                    assert(part[to - st.at] != ' ');
                    assert(has_solid(part));
                    lemma_run(
                        bits,
                        n,
                        seen,
                        closed,
                        s,
                        st,
                        blanks(s, st.at) + 1,
                        if seen {
                            Some((n + 1, st.at))
                        } else {
                            None
                        },
                    );
                } else {
                    lemma_each_none(and_then(rest, s));
                }
            },
            Bit::Held(Must::EndsSolid) => {
                let number = if seen {
                    Some(n + 1)
                } else {
                    None
                };
                lemma_ends(s, st, number);
                lemma_run_ends(
                    bits,
                    n,
                    seen,
                    closed,
                    s,
                    st,
                    0,
                    if seen {
                        Some((n + 1, st.at))
                    } else {
                        None
                    },
                );
                assert(moved(st, 0) == st);
            },
            Bit::Held(Must::Any) => {
                let number = if seen {
                    Some(n + 1)
                } else {
                    None
                };
                lemma_held(s, st, number);
                lemma_run(
                    bits,
                    n,
                    seen,
                    closed,
                    s,
                    st,
                    0,
                    if seen {
                        Some((n + 1, st.at))
                    } else {
                        None
                    },
                );
                assert(moved(st, 0) == st);
            },
        }
    }
}

/// `$` leads on at the end alone.
proof fn lemma_at_end(s: Text, st: State)
    ensures
        outcomes(before(Tree::At(Place::End), Tree::Empty), s, st) == if st.at == s.len() {
            seq![st]
        } else {
            Seq::<State>::empty()
        },
{
    reveal(is_place);
    let then = and_then(Tree::Empty, s);
    assert(then(st) == seq![st]);
    if st.at == s.len() {
        assert(outcomes(Tree::At(Place::End), s, st) == seq![st]);
        lemma_each_one(st, then);
    } else {
        assert(outcomes(Tree::At(Place::End), s, st) == Seq::<State>::empty());
        lemma_each_none(then);
    }
}

/// A split with one part more in front.
proof fn lemma_in_front(bits: Seq<Bit>, closed: bool, s: Text, at: nat, part: Text, of: Seq<Text>)
    requires
        bits.len() > 0,
        at + part.len() <= s.len(),
        part == s.subrange(at as int, (at + part.len()) as int),
        bits[0] matches Bit::Letters(t) ==> part == t,
        meets(bits[0], part),
        reaches(bits.skip(1), closed, s, at + part.len(), of),
    ensures
        reaches(bits, closed, s, at, seq![part] + of),
        (seq![part] + of).skip(1) == of,
        (seq![part] + of)[0] == part,
{
    assert((seq![part] + of).skip(1) =~= of);
}

/// Where the text that a pattern starts with stands, what comes behind it decides.
proof fn lemma_one_part(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    text: Text,
    r: Option<State>,
)
    requires
        bits.len() > 0,
        bits[0] == Bit::Letters(text),
        st.at + text.len() <= s.len(),
        s.subrange(st.at as int, (st.at + text.len()) as int) == text,
        is_told(bits.skip(1), n, seen, closed, s, moved(st, text.len()), r),
    ensures
        is_told(bits, n, seen, closed, s, st, r),
{
    let more = bits.skip(1);
    let to = st.at + text.len();
    match r {
        None => {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies false by {
                assert(of[0] == text);
                assert(reaches(more, closed, s, moved(st, text.len()).at, of.skip(1)));
            }
        },
        Some(x) => {
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, to, o) && x.groups == if seen {
                    holds_of(more, n, to, o, st.groups)
                } else {
                    st.groups
                };
            let of = seq![text] + o;
            lemma_in_front(bits, closed, s, st.at, text, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(p, of) by {
                assert(reaches(more, closed, s, to, p.skip(1)));
            }
            assert(is_first(bits, closed, s, st.at, of));
        },
    }
}

/// What a part of anything leads to: the first place, `k` behind the state or further, from
/// which the rest goes on.
proof fn lemma_run(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    k: nat,
    group: Option<(nat, nat)>,
)
    requires
        bits.len() > 0,
        !(bits[0] is Letters),
        bits[0] != Bit::Held(Must::EndsSolid),
        group == if seen && bits[0] is Held {
            Some((n + 1, st.at))
        } else {
            None
        },
        st.at + k <= s.len(),
        bits[0] == Bit::Held(Must::HasSolid) ==> has_solid(
            s.subrange(st.at as int, (st.at + k) as int),
        ),
        seen ==> n + held(bits) <= st.groups.len(),
        forall|of: Seq<Text>| #[trigger] reaches(bits, closed, s, st.at, of) ==> of[0].len() >= k,
    ensures
        ({
            let m = if bits[0] is Held {
                n + 1
            } else {
                n
            };
            let rest = tree_of(bits.skip(1), m, seen, closed);
            is_told(
                bits,
                n,
                seen,
                closed,
                s,
                st,
                first(each(run(s, moved(st, k), group), and_then(rest, s))),
            )
        }),
    decreases bits.len() - 1, 1nat, s.len() - st.at - k,
{
    let more = bits.skip(1);
    let m = if bits[0] is Held {
        n + 1
    } else {
        n
    };
    let rest = tree_of(more, m, seen, closed);
    let then = and_then(rest, s);
    let places = run(s, moved(st, k), group);
    let x = marked(moved(st, k), group);
    let to = st.at + k;
    let part = s.subrange(st.at as int, to as int);
    assert(part.len() == k);
    assert(x.at == to);
    assert(places[0] == x);
    lemma_first(more, m, seen, closed, s, x);
    lemma_first_each(places, then);
    let r = first(outcomes(rest, s, x));
    assert(then(x) == outcomes(rest, s, x));
    match r {
        Some(y) => {
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, to, o) && y.groups == if seen {
                    holds_of(more, m, to, o, x.groups)
                } else {
                    x.groups
                };
            let of = seq![part] + o;
            lemma_in_front(bits, closed, s, st.at, part, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(p, of) by {
                if p[0].len() == k {
                    assert(reaches(more, closed, s, to, p.skip(1)));
                }
            }
            assert(is_first(bits, closed, s, st.at, of));
        },
        None => {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies of[0].len() >= k + 1 by {
                if of[0].len() == k {
                    assert(reaches(more, closed, s, to, of.skip(1)));
                }
            }
            if to < s.len() {
                assert(moved(moved(st, k), 1) == moved(st, k + 1));
                assert(places.skip(1) =~= run(s, moved(st, k + 1), group));
                if bits[0] == Bit::Held(Must::HasSolid) {
                    let i = choose|i: int| 0 <= i < part.len() && #[trigger] part[i] != ' ';
                    assert(s.subrange(st.at as int, (to + 1) as int)[i] == part[i]);
                }
                lemma_run(bits, n, seen, closed, s, st, k + 1, group);
            } else {
                assert(places.skip(1) =~= Seq::<State>::empty());
                lemma_each_none(then);
            }
        },
    }
}

/// The same for a part that ends in a character that is no space: of the places `k` behind
/// the state or further, only those where such a one stands.
proof fn lemma_run_ends(
    bits: Seq<Bit>,
    n: nat,
    seen: bool,
    closed: bool,
    s: Text,
    st: State,
    k: nat,
    group: Option<(nat, nat)>,
)
    requires
        bits.len() > 0,
        bits[0] == Bit::Held(Must::EndsSolid),
        group == if seen {
            Some((n + 1, st.at))
        } else {
            None
        },
        st.at + k <= s.len(),
        seen ==> n + held(bits) <= st.groups.len(),
        forall|of: Seq<Text>| #[trigger]
            reaches(bits, closed, s, st.at, of) ==> of[0].len() >= k + 1,
    ensures
        is_told(
            bits,
            n,
            seen,
            closed,
            s,
            st,
            first(
                each(
                    ends_run(s, moved(st, k), group),
                    and_then(tree_of(bits.skip(1), n + 1, seen, closed), s),
                ),
            ),
        ),
    decreases bits.len() - 1, 1nat, s.len() - st.at - k,
{
    let more = bits.skip(1);
    let m = n + 1;
    let rest = tree_of(more, m, seen, closed);
    let then = and_then(rest, s);
    let here = moved(st, k);
    if here.at == s.len() {
        assert(ends_run(s, here, group) =~= Seq::<State>::empty());
        lemma_each_none(then);
        assert forall|of: Seq<Text>| !#[trigger] reaches(bits, closed, s, st.at, of) by {}
    } else {
        let next = ends_run(s, moved(here, 1), group);
        assert(moved(here, 1) == moved(st, k + 1));
        let solid = s[here.at as int] != ' ';
        let x = marked(moved(here, 1), group);
        let to = st.at + k + 1;
        let part = s.subrange(st.at as int, to as int);
        assert(part.len() == k + 1);
        assert(part[k as int] == s[here.at as int]);
        assert(x.at == to);
        if solid {
            lemma_first(more, m, seen, closed, s, x);
            assert(ends_run(s, here, group) =~= seq![x] + next);
            lemma_each_joined(seq![x], next, then);
            lemma_each_one(x, then);
        } else {
            assert(ends_run(s, here, group) =~= next);
        }
        let all = each(ends_run(s, here, group), then);
        let r = first(outcomes(rest, s, x));
        assert(then(x) == outcomes(rest, s, x));
        if solid && r is Some {
            let y = r->0;
            assert(all == outcomes(rest, s, x) + each(next, then));
            assert(first(all) == r);
            let o = choose|o: Seq<Text>| #[trigger]
                is_first(more, closed, s, to, o) && y.groups == if seen {
                    holds_of(more, m, to, o, x.groups)
                } else {
                    x.groups
                };
            let of = seq![part] + o;
            lemma_in_front(bits, closed, s, st.at, part, o);
            assert forall|p: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, p) implies !sooner(p, of) by {
                if p[0].len() == k + 1 {
                    assert(reaches(more, closed, s, to, p.skip(1)));
                }
            }
            assert(is_first(bits, closed, s, st.at, of));
        } else {
            assert forall|of: Seq<Text>| #[trigger]
                reaches(bits, closed, s, st.at, of) implies of[0].len() >= k + 2 by {
                if of[0].len() == k + 1 {
                    assert(of[0][k as int] == s[here.at as int]);
                    assert(reaches(more, closed, s, to, of.skip(1)));
                }
            }
            if solid {
                assert(outcomes(rest, s, x) =~= Seq::<State>::empty());
                assert(all =~= each(next, then));
            }
            assert(all == each(next, then));
            lemma_run_ends(bits, n, seen, closed, s, st, k + 1, group);
        }
    }
}

/// What a pattern finds in a text: the first split of it, or nothing where there is none.
pub open spec fn finds(
    bits: Seq<Bit>,
    seen: bool,
    closed: bool,
    s: Text,
    groups: nat,
    of: Seq<crate::pattern::Found>,
) -> bool {
    if of.len() == 0 {
        forall|o: Seq<Text>| !#[trigger] reaches(bits, closed, s, 0, o)
    } else {
        exists|o: Seq<Text>| #[trigger]
            is_first(bits, closed, s, 0, o) && of[0].end.groups == if seen {
                holds_of(bits, 0, 0, o, fresh(0, groups).groups)
            } else {
                fresh(0, groups).groups
            }
    }
}

/// The matches of `^` and such a pattern.
pub proof fn lemma_finds(bits: Seq<Bit>, seen: bool, closed: bool, s: Text, groups: nat)
    requires
        seen ==> held(bits) <= groups,
    ensures
        finds(
            bits,
            seen,
            closed,
            s,
            groups,
            all_matches(
                Dialect::Kusto,
                after_start(tree_of(bits, 0, seen, closed)),
                s,
                groups,
                false,
            ),
        ),
{
    let rest = tree_of(bits, 0, seen, closed);
    let t = after_start(rest);
    let st = fresh(0, groups);
    let d = Dialect::Kusto;
    reveal(is_place);
    assert(outcomes(Tree::At(Place::Start), s, st) == seq![st]);
    lemma_each_one(st, and_then(rest, s));
    assert(outcomes(t, s, st) == outcomes(rest, s, st));
    lemma_first(bits, 0, seen, closed, s, st);
    lemma_matches_past(d, rest, s, groups, 1, None);
    let all = matches_from(d, t, s, groups, 0, None);
    match from_here(t, s, groups, 0, Want::Any) {
        Some(x) => {
            assert(all.len() > 0 && all[0].end == x);
        },
        None => {
            assert(all.len() == 0);
        },
    }
}

// ------------------------------------------------------------------ the text
/// Whether a character stands in such a pattern behind a `\`: one of ASCII's signs, but for
/// `_`, and for `<` and `>`, which Kusto refuses so.
pub open spec fn is_sign(c: char) -> bool {
    ('!' <= c <= '/' || ':' <= c <= '@' || '[' <= c <= '`' || '{' <= c <= '~') && c != '_' && c
        != '<' && c != '>'
}

/// A character as a pattern of itself.
pub open spec fn sign_of(c: char) -> Text {
    if is_sign(c) {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// A text as a pattern of itself.
pub open spec fn escaped(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        sign_of(t[0]) + escaped(t.skip(1))
    }
}

/// A bit as it is written.
pub open spec fn bit_text(of: Bit) -> Text {
    match of {
        Bit::Letters(t) => escaped(t),
        Bit::Any => seq!['.', '*', '?'],
        Bit::Held(Must::Any) => seq!['(', '.', '*', '?', ')'],
        Bit::Held(Must::HasSolid) => seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')'],
        Bit::Held(Must::EndsSolid) => seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')'],
    }
}

/// Bits as they are written, and the `$` behind them.
pub open spec fn body(bits: Seq<Bit>, closed: bool) -> Text
    decreases bits.len(),
{
    if bits.len() == 0 {
        if closed {
            seq!['$']
        } else {
            Seq::empty()
        }
    } else {
        bit_text(bits[0]) + body(bits.skip(1), closed)
    }
}

/// The whole pattern.
pub open spec fn lazy_text(bits: Seq<Bit>, closed: bool) -> Text {
    "(?s)^"@ + body(bits, closed)
}

/// Whether nothing at the start of a text says how often what stands before it is repeated.
pub open spec fn starts_well(t: Text) -> bool {
    t.len() > 0 ==> t[0] != '*' && t[0] != '+' && t[0] != '?' && t[0] != '{'
}

/// No escaped text starts so, nor such a pattern.
proof fn lemma_starts_well(t: Text, rest: Text)
    requires
        starts_well(rest),
    ensures
        starts_well(escaped(t) + rest),
{
    if t.len() == 0 {
        assert(escaped(t) + rest =~= rest);
    } else {
        assert((escaped(t) + rest)[0] == sign_of(t[0])[0]);
    }
}

proof fn lemma_body_starts_well(bits: Seq<Bit>, closed: bool)
    ensures
        starts_well(body(bits, closed)),
    decreases bits.len(),
{
    if bits.len() > 0 {
        lemma_body_starts_well(bits.skip(1), closed);
        if let Bit::Letters(t) = bits[0] {
            lemma_starts_well(t, body(bits.skip(1), closed));
        }
    }
}

/// `\Q` stands nowhere in an escaped text, whatever its letters are.
proof fn lemma_escaped_read(t: Text, rest: Text)
    requires
        unquoted(Dialect::Kusto, rest, false) == Some(entries(rest)),
    ensures
        unquoted(Dialect::Kusto, escaped(t) + rest, false) == Some(entries(escaped(t) + rest)),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(escaped(t) + rest =~= rest);
    } else {
        let more = escaped(t.skip(1)) + rest;
        let whole = escaped(t) + rest;
        let c = t[0];
        lemma_escaped_read(t.skip(1), rest);
        if is_sign(c) {
            assert(whole[0] == '\\' && whole[1] == c);
            assert(whole.skip(2) =~= more);
            assert(entries(whole) =~= seq![('\\', false), (c, false)] + entries(more));
        } else {
            assert(whole[0] == c);
            assert(whole.skip(1) =~= more);
            assert(entries(whole) =~= seq![(c, false)] + entries(more));
        }
    }
}

proof fn lemma_body_read(bits: Seq<Bit>, closed: bool)
    ensures
        unquoted(Dialect::Kusto, body(bits, closed), false) == Some(entries(body(bits, closed))),
    decreases bits.len(),
{
    let none = Seq::<char>::empty();
    assert(entries(none) =~= Seq::empty());
    assert(unquoted(Dialect::Kusto, none, false) == Some(entries(none)));
    if bits.len() == 0 {
        if closed {
            lemma_unquoted_head(Dialect::Kusto, seq!['$'], none);
            assert(seq!['$'] + none =~= seq!['$']);
            assert(entries(seq!['$']) + entries(none) =~= entries(seq!['$']));
        }
    } else {
        let rest = body(bits.skip(1), closed);
        lemma_body_read(bits.skip(1), closed);
        match bits[0] {
            Bit::Letters(t) => {
                lemma_escaped_read(t, rest);
            },
            _ => {
                let head = bit_text(bits[0]);
                lemma_unquoted_head(Dialect::Kusto, head, rest);
                assert(entries(head) + entries(rest) =~= entries(head + rest));
            },
        }
    }
}

// ------------------------------------------------------------------ the reader
/// The flags behind `(?s)`.
pub open spec fn all_lines() -> Flags {
    Flags { case: Case::Exact, dot: true, lines: false, spaced: false, swapped: false }
}

/// Whether this text stands from a place to the end of a pattern.
pub open spec fn ends_in(p: Quoted, i: nat, t: Text) -> bool {
    &&& p.len() == i + t.len()
    &&& forall|k: int| 0 <= k < t.len() ==> p[i + k] == (#[trigger] t[k], false)
}

/// What stands behind the first characters of it.
proof fn lemma_behind(p: Quoted, i: nat, head: Text, rest: Text)
    requires
        ends_in(p, i, head + rest),
    ensures
        ends_in(p, i + head.len(), rest),
        forall|k: int| 0 <= k < head.len() ==> p[i + k] == (#[trigger] head[k], false),
{
    let whole = head + rest;
    assert forall|k: int| 0 <= k < rest.len() implies p[i + head.len() + k] == (#[trigger]
        rest[k],
        false,
    ) by {
        assert(whole[head.len() + k] == rest[k]);
    }
    assert forall|k: int| 0 <= k < head.len() implies p[i + k] == (#[trigger] head[k], false) by {
        assert(whole[k] == head[k]);
    }
}

/// An item that nothing repeats, and the row behind it.
proof fn lemma_then_plain(p: Quoted, i: nat, f: Flags, met: Met, t: Tree, rest: Text)
    requires
        f == all_lines(),
        ends_in(p, i, rest),
        starts_well(rest),
    ensures
        then(Dialect::Kusto, p, i, f, met, t) == match row(Dialect::Kusto, p, i, f, met, false) {
            Some((rest, k, f, met)) => Some((before(t, rest), k, f, met)),
            None => None,
        },
{
    then_is(Dialect::Kusto, p, i, f, met, t);
    if rest.len() > 0 {
        assert(p[(i + 0) as int] == (rest[0], false));
    }
    assert(sign(p, i) is None);
    assert(passed(Dialect::Kusto, p, i, f) == Some(i));
}

/// A character of an escaped text is read as itself.
proof fn lemma_sign_read(p: Quoted, i: nat, met: Met, c: char, rest: Text, first: bool)
    requires
        ends_in(p, i, sign_of(c) + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + sign_of(c).len(),
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(one(c, Case::Exact), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = sign_of(c);
    let j = i + head.len();
    reveal(among);
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    let t = one(c, Case::Exact);
    if is_sign(c) {
        assert(p[(i + 1) as int] == (head[1], false));
        assert(at(p, i) == Some('\\'));
        assert(at(p, i + 1) == Some(c));
        assert(set_escape(d, p, i + 1, f) == Some(None::<(Part, nat)>));
        assert(place_escape(d, p, i + 1) is None);
        assert(reference(d, p, i + 1, met) == Some(None::<(nat, nat)>));
        assert(character(d, p, i + 1, false) == Some((c, j)));
        assert(escape(d, p, i + 1, f, met) == Some((t, j, met)));
    } else {
        assert(at(p, i) == Some(c));
        assert(item(d, p, i, f, met) == Some((t, j, met)));
    }
    assert(part(d, p, i, f, met) == Some((t, j, met)));
    lemma_then_plain(p, j, f, met, t, rest);
}

/// `.*?` is read as such.
proof fn lemma_any_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['.', '*', '?'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 3,
            all_lines(),
            met,
            false,
        ) {
            Some((rest, k, f, met)) => Some((before(any_lazy(), rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['.', '*', '?'];
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    if rest.len() > 0 {
        assert(p[(i + 3 + 0) as int] == (rest[0], false));
    }
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    let t = Tree::One(Seq::empty(), true);
    assert(passed(d, p, i, f) == Some(i));
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(part(d, p, i, f, met) == Some((t, i + 1, met)));
    then_is(d, p, i + 1, f, met, t);
    assert(sign(p, i + 1) == Some((0nat, None::<nat>, false, i + 2)));
    assert(repeated(d, p, i + 1, f, t) == Some((any_lazy(), i + 3)));
}

/// What was met behind a group more.
pub open spec fn one_met(met: Met) -> Met {
    Met { groups: met.groups + 1, closed: met.closed.push(met.groups + 1), ..met }
}

/// `(.*?)` is read as such.
proof fn lemma_held_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['(', '.', '*', '?', ')'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 5,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(held_any(Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['(', '.', '*', '?', ')'];
    let within = Met { groups: met.groups + 1, ..met };
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 4) as int] == (head[4], false));
    let tail = seq![')'] + rest;
    assert(head + rest =~= seq!['('] + (seq!['.', '*', '?'] + tail));
    lemma_behind(p, i, seq!['('], seq!['.', '*', '?'] + tail);
    lemma_any_read(p, i + 1, within, tail, true);
    row_is(d, p, i + 4, f, within, false);
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    let inner = before(any_lazy(), Tree::Empty);
    assert(enclosed(d, p, i + 1, f, within) == Some((inner, i + 5, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let t = held_any(Some(met.groups + 1));
    assert(part(d, p, i, f, met) == Some((t, i + 5, one_met(met))));
    lemma_then_plain(p, i + 5, f, one_met(met), t, rest);
}

/// `[^ ]` is read as such.
proof fn lemma_class_read(p: Quoted, i: nat, met: Met)
    requires
        i + 4 <= p.len(),
        p[(i + 0) as int] == ('[', false),
        p[(i + 1) as int] == ('^', false),
        p[(i + 2) as int] == (' ', false),
        p[(i + 3) as int] == (']', false),
    ensures
        part(Dialect::Kusto, p, i, all_lines(), met) == Some((no_space(), i + 4, met)),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let part_of = Part { of: Chars::Range(' ', ' '), negated: false, case: Case::Exact };
    assert(member(d, p, i + 2, f) == Some((Member::Is(' '), i + 3)));
    assert(piece(d, p, i + 2, f) == Some((part_of, i + 3)));
    assert(pieces(d, p, i + 3, f, false) == Some((Seq::<Part>::empty(), false, i + 4)));
    assert(!stray_hyphen(p, i + 2, true));
    assert(pieces(d, p, i + 2, f, true) matches Some((parts, posix, k)) && parts =~= seq![part_of]
        && !posix && k == i + 4);
    assert(class(d, p, i + 1, f) == Some((no_space(), i + 4)));
    part_is(d, p, i, f, met);
}

/// `(.*?[^ ])` is read as such.
proof fn lemma_ends_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 9,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(group_tree(Must::EndsSolid, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')'];
    let within = Met { groups: met.groups + 1, ..met };
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 4) as int] == (head[4], false));
    assert(p[(i + 5) as int] == (head[5], false));
    assert(p[(i + 6) as int] == (head[6], false));
    assert(p[(i + 7) as int] == (head[7], false));
    assert(p[(i + 8) as int] == (head[8], false));
    let tail = seq!['[', '^', ' ', ']', ')'] + rest;
    assert(head + rest =~= seq!['('] + (seq!['.', '*', '?'] + tail));
    lemma_behind(p, i, seq!['('], seq!['.', '*', '?'] + tail);
    lemma_any_read(p, i + 1, within, tail, true);
    // `[^ ]` and the end of the group.
    lemma_class_read(p, i + 4, within);
    row_is(d, p, i + 8, f, within, false);
    assert(passed(d, p, i + 8, f) == Some(i + 8));
    row_is(d, p, i + 4, f, within, false);
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    then_is(d, p, i + 8, f, within, no_space());
    assert(sign(p, i + 8) is None);
    assert(repeated(d, p, i + 8, f, no_space()) == Some((no_space(), i + 8)));
    let last = before(no_space(), Tree::Empty);
    assert(row(d, p, i + 4, f, within, false) == Some((last, i + 8, f, within)));
    // The group.
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    assert(enclosed(d, p, i + 1, f, within) == Some((to_solid(), i + 9, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let t = group_tree(Must::EndsSolid, Some(met.groups + 1));
    assert(part(d, p, i, f, met) == Some((t, i + 9, one_met(met))));
    lemma_then_plain(p, i + 9, f, one_met(met), t, rest);
}

/// `( *[^ ].*?)` is read as such.
proof fn lemma_solid_read(p: Quoted, i: nat, met: Met, rest: Text, first: bool)
    requires
        ends_in(p, i, seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')'] + rest),
        starts_well(rest),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == match row(
            Dialect::Kusto,
            p,
            i + 11,
            all_lines(),
            one_met(met),
            false,
        ) {
            Some((rest, k, f, after)) => Some(
                (before(group_tree(Must::HasSolid, Some(met.groups + 1)), rest), k, f, after),
            ),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let head = seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')'];
    let within = Met { groups: met.groups + 1, ..met };
    lemma_behind(p, i, head, rest);
    assert(p[(i + 0) as int] == (head[0], false));
    assert(p[(i + 1) as int] == (head[1], false));
    assert(p[(i + 2) as int] == (head[2], false));
    assert(p[(i + 3) as int] == (head[3], false));
    assert(p[(i + 4) as int] == (head[4], false));
    assert(p[(i + 5) as int] == (head[5], false));
    assert(p[(i + 6) as int] == (head[6], false));
    assert(p[(i + 7) as int] == (head[7], false));
    assert(p[(i + 10) as int] == (head[10], false));
    let tail = seq![')'] + rest;
    assert(head + rest =~= seq!['(', ' ', '*', '[', '^', ' ', ']'] + (seq!['.', '*', '?'] + tail));
    lemma_behind(p, i, seq!['(', ' ', '*', '[', '^', ' ', ']'], seq!['.', '*', '?'] + tail);
    // `.*?` and the end of the group.
    lemma_any_read(p, i + 7, within, tail, false);
    row_is(d, p, i + 10, f, within, false);
    assert(passed(d, p, i + 10, f) == Some(i + 10));
    let any = before(any_lazy(), Tree::Empty);
    assert(row(d, p, i + 7, f, within, false) == Some((any, i + 10, f, within)));
    // `[^ ]`.
    lemma_class_read(p, i + 3, within);
    row_is(d, p, i + 3, f, within, false);
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    assert(passed(d, p, i + 7, f) == Some(i + 7));
    then_is(d, p, i + 7, f, within, no_space());
    assert(sign(p, i + 7) is None);
    assert(repeated(d, p, i + 7, f, no_space()) == Some((no_space(), i + 7)));
    assert(row(d, p, i + 3, f, within, false) == Some((behind_spaces(), i + 10, f, within)));
    // ` *`.
    let space = one(' ', Case::Exact);
    row_is(d, p, i + 1, f, within, true);
    part_is(d, p, i + 1, f, within);
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    assert(part(d, p, i + 1, f, within) == Some((space, i + 2, within)));
    assert(passed(d, p, i + 2, f) == Some(i + 2));
    assert(passed(d, p, i + 3, f) == Some(i + 3));
    then_is(d, p, i + 2, f, within, space);
    assert(sign(p, i + 2) == Some((0nat, None::<nat>, false, i + 3)));
    assert(repeated(d, p, i + 2, f, space) == Some((spaces(), i + 3)));
    let inner = before(spaces(), behind_spaces());
    assert(row(d, p, i + 1, f, within, true) == Some((inner, i + 10, f, within)));
    // The group.
    alternatives_is(d, p, i + 1, f, within);
    enclosed_is(d, p, i + 1, f, within);
    assert(enclosed(d, p, i + 1, f, within) == Some((inner, i + 11, within)));
    row_is(d, p, i, f, met, first);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(opened(d, p, i) == Some((Opened::Group(None), i + 1)));
    let t = group_tree(Must::HasSolid, Some(met.groups + 1));
    assert(part(d, p, i, f, met) == Some((t, i + 11, one_met(met))));
    lemma_then_plain(p, i + 11, f, one_met(met), t, rest);
}

/// What was met behind some bits.
pub open spec fn met_behind(bits: Seq<Bit>, met: Met) -> Met
    decreases bits.len(),
{
    if bits.len() == 0 {
        met
    } else if bits[0] is Held {
        met_behind(bits.skip(1), one_met(met))
    } else {
        met_behind(bits.skip(1), met)
    }
}

/// How many groups, and nothing else.
proof fn lemma_met_behind(bits: Seq<Bit>, met: Met)
    ensures
        met_behind(bits, met).groups == met.groups + held(bits),
        met_behind(bits, met).names == met.names,
        met_behind(bits, met).refers == met.refers,
        met_behind(bits, met).by_number == met.by_number,
    decreases bits.len(),
{
    if bits.len() > 0 {
        lemma_met_behind(
            bits.skip(1),
            if bits[0] is Held {
                one_met(met)
            } else {
                met
            },
        );
    }
}

/// A text is read letter by letter.
proof fn lemma_letters_row(
    p: Quoted,
    i: nat,
    met: Met,
    t: Text,
    rest: Text,
    first: bool,
    tree: Tree,
    after: Met,
)
    requires
        ends_in(p, i, escaped(t) + rest),
        starts_well(rest),
        forall|first: bool| #[trigger]
            row(Dialect::Kusto, p, i + escaped(t).len(), all_lines(), met, first) == Some(
                (tree, p.len(), all_lines(), after),
            ),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == Some(
            (letters_then(t, tree), p.len(), all_lines(), after),
        ),
    decreases t.len(),
{
    let d = Dialect::Kusto;
    if t.len() > 0 {
        let more = escaped(t.skip(1)) + rest;
        let head = sign_of(t[0]);
        assert(escaped(t) + rest =~= head + more);
        assert(escaped(t).len() == head.len() + escaped(t.skip(1)).len());
        lemma_starts_well(t.skip(1), rest);
        lemma_sign_read(p, i, met, t[0], more, first);
        lemma_behind(p, i, head, more);
        let j = i + head.len();
        assert(j + escaped(t.skip(1)).len() == i + escaped(t).len());
        assert forall|first: bool| #[trigger]
            row(d, p, j + escaped(t.skip(1)).len(), all_lines(), met, first) == Some(
                (tree, p.len(), all_lines(), after),
            ) by {
            assert(row(d, p, i + escaped(t).len(), all_lines(), met, first) == Some(
                (tree, p.len(), all_lines(), after),
            ));
        }
        lemma_letters_row(p, j, met, t.skip(1), rest, false, tree, after);
    } else {
        assert(i + escaped(t).len() == i);
        assert(row(d, p, i + escaped(t).len(), all_lines(), met, first) == Some(
            (tree, p.len(), all_lines(), after),
        ));
    }
}

/// Such a pattern is read as its tree.
proof fn lemma_row(p: Quoted, i: nat, met: Met, bits: Seq<Bit>, closed: bool, first: bool)
    requires
        ends_in(p, i, body(bits, closed)),
    ensures
        row(Dialect::Kusto, p, i, all_lines(), met, first) == Some(
            (tree_of(bits, met.groups, true, closed), p.len(), all_lines(), met_behind(bits, met)),
        ),
    decreases bits.len(),
{
    let d = Dialect::Kusto;
    let f = all_lines();
    if bits.len() == 0 {
        row_is(d, p, i, f, met, first);
        assert(passed(d, p, i, f) == Some(i));
        if closed {
            let t = Tree::At(Place::End);
            assert(body(bits, closed)[0] == '$');
            assert(p[(i + 0) as int] == ('$', false));
            part_is(d, p, i, f, met);
            assert(part(d, p, i, f, met) == Some((t, i + 1, met)));
            lemma_then_plain(p, i + 1, f, met, t, Seq::empty());
            row_is(d, p, i + 1, f, met, false);
            assert(passed(d, p, i + 1, f) == Some(i + 1));
        }
    } else {
        let more = bits.skip(1);
        let rest = body(more, closed);
        let head = bit_text(bits[0]);
        lemma_behind(p, i, head, rest);
        lemma_body_starts_well(more, closed);
        match bits[0] {
            Bit::Letters(t) => {
                lemma_row(p, i + head.len(), met, more, closed, true);
                lemma_row(p, i + head.len(), met, more, closed, false);
                lemma_letters_row(
                    p,
                    i,
                    met,
                    t,
                    rest,
                    first,
                    tree_of(more, met.groups, true, closed),
                    met_behind(more, met),
                );
            },
            Bit::Any => {
                lemma_row(p, i + 3, met, more, closed, false);
                lemma_any_read(p, i, met, rest, first);
            },
            Bit::Held(Must::HasSolid) => {
                lemma_row(p, i + 11, one_met(met), more, closed, false);
                lemma_solid_read(p, i, met, rest, first);
            },
            Bit::Held(Must::EndsSolid) => {
                lemma_row(p, i + 9, one_met(met), more, closed, false);
                lemma_ends_read(p, i, met, rest, first);
            },
            Bit::Held(Must::Any) => {
                lemma_row(p, i + 5, one_met(met), more, closed, false);
                lemma_held_read(p, i, met, rest, first);
            },
        }
    }
}

/// Engines agree on a text and what stands behind it, and no group of it goes.
proof fn lemma_kept_letters(t: Text, rest: Tree, of: Kept)
    ensures
        agreed(Dialect::Kusto, letters_then(t, rest)) == agreed(Dialect::Kusto, rest),
        keeping(of, Seq::empty(), letters_then(t, rest)) == letters_then(
            t,
            keeping(of, Seq::empty(), rest),
        ),
    decreases t.len(),
{
    if t.len() > 0 {
        let item = one(t[0], Case::Exact);
        assert(agreed(Dialect::Kusto, item));
        assert(keeping(of, Seq::empty(), item) == item);
        lemma_kept_letters(t.skip(1), rest, of);
    }
}

/// Engines agree on such a tree, and what a group holds is kept where it is asked for.
proof fn lemma_kept(bits: Seq<Bit>, n: nat, seen: bool, closed: bool)
    ensures
        agreed(Dialect::Kusto, tree_of(bits, n, seen, closed)),
        keeping(
            if seen {
                Kept::All
            } else {
                Kept::None
            },
            Seq::empty(),
            tree_of(bits, n, true, closed),
        ) == tree_of(bits, n, seen, closed),
    decreases bits.len(),
{
    let of = if seen {
        Kept::All
    } else {
        Kept::None
    };
    let all = Tree::One(Seq::empty(), true);
    let inner = before(any_lazy(), Tree::Empty);
    let none = Seq::<(Text, nat)>::empty();
    assert(agreed(Dialect::Kusto, all));
    assert(agreed(Dialect::Kusto, any_lazy()));
    assert(agreed(Dialect::Kusto, Tree::Empty));
    assert(agreed(Dialect::Kusto, inner));
    assert(keeping(of, none, all) == all);
    assert(keeping(of, none, any_lazy()) == any_lazy());
    assert(keeping(of, none, Tree::Empty) == Tree::Empty);
    assert(keeping(of, none, inner) == inner);
    let end = Tree::At(Place::End);
    assert(agreed(Dialect::Kusto, end));
    assert(keeping(of, none, end) == end);
    if bits.len() > 0 {
        let m = if bits[0] is Held {
            n + 1
        } else {
            n
        };
        lemma_kept(bits.skip(1), m, seen, closed);
        if let Bit::Letters(t) = bits[0] {
            lemma_kept_letters(t, tree_of(bits.skip(1), n, true, closed), of);
            lemma_kept_letters(t, tree_of(bits.skip(1), n, seen, closed), of);
        }
        if bits[0] is Held {
            let number = if seen {
                Some(n + 1)
            } else {
                None
            };
            assert(agreed(Dialect::Kusto, held_any(number)));
            assert(kept(of, none, n + 1) == number);
            assert(keeping(of, none, held_any(Some(n + 1))) == held_any(number));
            if bits[0] == Bit::Held(Must::EndsSolid) {
                let last = before(no_space(), Tree::Empty);
                assert(agreed(Dialect::Kusto, no_space()));
                assert(keeping(of, none, no_space()) == no_space());
                assert(agreed(Dialect::Kusto, last) && keeping(of, none, last) == last);
                assert(agreed(Dialect::Kusto, to_solid()));
                assert(keeping(of, none, to_solid()) == to_solid());
                assert(agreed(Dialect::Kusto, group_tree(Must::EndsSolid, number)));
                assert(keeping(of, none, group_tree(Must::EndsSolid, Some(n + 1))) == group_tree(
                    Must::EndsSolid,
                    number,
                ));
            }
            if bits[0] == Bit::Held(Must::HasSolid) {
                let item = one(' ', Case::Exact);
                let solid = before(spaces(), behind_spaces());
                assert(agreed(Dialect::Kusto, item) && keeping(of, none, item) == item);
                assert(captures(item) == 0 && narrowest(item) == 1);
                assert(may_repeat(Dialect::Kusto, item, 0, None, How::Greedy));
                assert(agreed(Dialect::Kusto, spaces()) && keeping(of, none, spaces()) == spaces());
                assert(agreed(Dialect::Kusto, no_space()));
                assert(keeping(of, none, no_space()) == no_space());
                assert(agreed(Dialect::Kusto, behind_spaces()));
                assert(keeping(of, none, behind_spaces()) == behind_spaces());
                assert(agreed(Dialect::Kusto, solid) && keeping(of, none, solid) == solid);
                assert(agreed(Dialect::Kusto, group_tree(Must::HasSolid, number)));
                assert(keeping(of, none, group_tree(Must::HasSolid, Some(n + 1))) == group_tree(
                    Must::HasSolid,
                    number,
                ));
            }
        }
    }
}

/// `(?s)^` is read as its flag and the start of the text, and a row behind it.
proof fn lemma_head_read(p: Quoted, rest: Text, f0: Flags)
    requires
        ends_in(p, 0, seq!['(', '?', 's', ')', '^'] + rest),
        starts_well(rest),
        f0 == (Flags { dot: false, ..all_lines() }),
    ensures
        row(Dialect::Kusto, p, 0, f0, no_met(), true) == match row(
            Dialect::Kusto,
            p,
            5,
            all_lines(),
            no_met(),
            false,
        ) {
            Some((rest, k, f, met)) => Some((after_start(rest), k, f, met)),
            None => None,
        },
{
    let d = Dialect::Kusto;
    let f = all_lines();
    let met = no_met();
    let head = seq!['(', '?', 's', ')', '^'];
    lemma_behind(p, 0, head, rest);
    assert(p[0int] == (head[0], false));
    assert(p[1int] == (head[1], false));
    assert(p[2int] == (head[2], false));
    assert(p[3int] == (head[3], false));
    assert(p[4int] == (head[4], false));
    row_is(d, p, 0, f0, met, true);
    assert(passed(d, p, 0, f0) == Some(0nat));
    assert(starts_flags(p, 0));
    assert(flags(d, p, 3, f, true, true) == Some((f, 3nat)));
    assert(flags(d, p, 2, f0, true, false) == Some((f, 3nat)));
    row_is(d, p, 4, f, met, true);
    part_is(d, p, 4, f, met);
    assert(passed(d, p, 4, f) == Some(4nat));
    assert(part(d, p, 4, f, met) == Some((Tree::At(Place::Start), 5nat, met)));
    lemma_then_plain(p, 5, f, met, Tree::At(Place::Start), rest);
}

/// The whole text is read as the tree.
proof fn lemma_whole_read(bits: Seq<Bit>, closed: bool, f0: Flags)
    requires
        f0 == (Flags { dot: false, ..all_lines() }),
    ensures
        ({
            let p = entries(lazy_text(bits, closed));
            &&& unquoted(Dialect::Kusto, lazy_text(bits, closed), false) == Some(p)
            &&& alternatives(Dialect::Kusto, p, 0, f0, no_met()) == Some(
                (after_start(tree_of(bits, 0, true, closed)), p.len(), met_behind(bits, no_met())),
            )
        }),
{
    let d = Dialect::Kusto;
    let text = lazy_text(bits, closed);
    let rest = body(bits, closed);
    reveal_strlit("(?s)^");
    let head = "(?s)^"@;
    assert(head =~= seq!['(', '?', 's', ')', '^']);
    lemma_body_read(bits, closed);
    lemma_unquoted_head(d, head, rest);
    let p = entries(text);
    assert(entries(head) + entries(rest) =~= p);
    assert(ends_in(p, 0, head + rest));
    lemma_behind(p, 0, head, rest);
    lemma_body_starts_well(bits, closed);
    lemma_head_read(p, rest, f0);
    lemma_row(p, 5, no_met(), bits, closed, false);
    alternatives_is(d, p, 0, f0, no_met());
}

/// The reader reads such a pattern as its tree.
pub proof fn lemma_read(bits: Seq<Bit>, closed: bool, asks: Asks)
    requires
        !(asks is Every || asks is Groups),
    ensures
        read_pattern(
            Dialect::Kusto,
            lazy_text(bits, closed),
            Seq::empty(),
            Case::Exact,
            asks,
        ) matches Some(of) && of.tree == after_start(
            tree_of(bits, 0, asks is First || asks is Groups, closed),
        ) && of.groups == (if asks is First || asks is Groups {
            held(bits)
        } else {
            0
        }),
{
    let seen = asks is First || asks is Groups;
    let none = Seq::<char>::empty();
    let f0 = Flags {
        case: Case::Exact,
        dot: none.contains('s'),
        lines: none.contains('m'),
        spaced: none.contains('x'),
        swapped: false,
    };
    lemma_whole_read(bits, closed, f0);
    lemma_met_behind(bits, no_met());
    lemma_kept(bits, 0, seen, closed);
    let of = if seen {
        Kept::All
    } else {
        Kept::None
    };
    let start = Tree::At(Place::Start);
    assert(keeping(of, Seq::empty(), start) == start);
    assert(agreed(Dialect::Kusto, start));
    assert(agreed(Dialect::Kusto, after_start(tree_of(bits, 0, seen, closed))));
    reveal(read_pattern);
}

/// Such a pattern finds the first split of a text, or nothing where there is none.
pub proof fn lemma_matched(bits: Seq<Bit>, closed: bool, asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
    ensures
        regex_matches(
            Dialect::Kusto,
            lazy_text(bits, closed),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && ((all.len() > 0) == exists|o: Seq<Text>| #[trigger]
            reaches(bits, closed, s, 0, o)),
{
    let seen = asks is First || asks is Groups;
    lemma_read(bits, closed, asks);
    reveal(regex_matches);
    lemma_finds(
        bits,
        seen,
        closed,
        s,
        if seen {
            held(bits)
        } else {
            0
        },
    );
}

/// Which group a bit is: how many before it hold one, and itself.
pub open spec fn number_of_bit(bits: Seq<Bit>, i: int) -> nat {
    held(bits.take(i)) + 1
}

/// What a group holds behind a split: the part of its bit.
proof fn lemma_holds(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    closed: bool,
    s: Text,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
    i: int,
)
    requires
        0 <= i < bits.len(),
        bits[i] is Held,
        reaches(bits, closed, s, at, of),
        n + held(bits) <= groups.len(),
    ensures
        held(bits.take(i)) < held(bits),
        holds_of(bits, n, at, of, groups).len() == groups.len(),
        holds_of(bits, n, at, of, groups)[(n + held(bits.take(i))) as int] matches Some((from, to))
            && from <= to <= s.len() && s.subrange(from as int, to as int) == of[i],
    decreases bits.len(),
{
    let more = bits.skip(1);
    let to = at + of[0].len();
    if i == 0 {
        assert(bits.take(0) =~= Seq::<Bit>::empty());
        lemma_before_stays(more, n + 1, to, of.skip(1), groups.update(n as int, Some((at, to))), n);
    } else {
        assert(bits.take(i).skip(1) =~= more.take(i - 1));
        assert(bits.take(i)[0] == bits[0]);
        assert(more[i - 1] == bits[i]);
        assert(of.skip(1)[i - 1] == of[i]);
        if bits[0] is Held {
            lemma_holds(
                more,
                n + 1,
                to,
                closed,
                s,
                of.skip(1),
                groups.update(n as int, Some((at, to))),
                i - 1,
            );
        } else {
            lemma_holds(more, n, to, closed, s, of.skip(1), groups, i - 1);
        }
    }
}

/// What a group before some bits holds, they leave.
proof fn lemma_before_stays(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
    k: nat,
)
    requires
        k < n,
        n + held(bits) <= groups.len(),
    ensures
        holds_of(bits, n, at, of, groups).len() == groups.len(),
        holds_of(bits, n, at, of, groups)[k as int] == groups[k as int],
    decreases bits.len(),
{
    if bits.len() > 0 && of.len() > 0 {
        let to = at + of[0].len();
        if bits[0] is Held {
            let next = groups.update(n as int, Some((at, to)));
            lemma_before_stays(bits.skip(1), n + 1, to, of.skip(1), next, k);
        } else {
            lemma_before_stays(bits.skip(1), n, to, of.skip(1), groups, k);
        }
    }
}

/// Whether the groups of a match are the parts of a split.
pub open spec fn holds_parts(bits: Seq<Bit>, groups: Seq<Option<Text>>, of: Seq<Text>) -> bool {
    &&& groups.len() == held(bits) + 1
    &&& forall|i: int|
        0 <= i < bits.len() && #[trigger] bits[i] is Held ==> number_of_bit(bits, i) < groups.len()
            && groups[number_of_bit(bits, i) as int] == Some(of[i])
}

/// The first match of such a pattern holds the parts of the first split.
pub proof fn lemma_captured(bits: Seq<Bit>, closed: bool, s: Text)
    ensures
        regex_matches(
            Dialect::Kusto,
            lazy_text(bits, closed),
            Seq::empty(),
            Case::Exact,
            Asks::First,
            s,
        ) matches Some(all) && if all.len() == 0 {
            forall|o: Seq<Text>| !#[trigger] reaches(bits, closed, s, 0, o)
        } else {
            exists|o: Seq<Text>| #[trigger]
                is_first(bits, closed, s, 0, o) && holds_parts(bits, all[0].groups, o)
        },
{
    let asks = Asks::First;
    let n = held(bits);
    lemma_read(bits, closed, asks);
    reveal(regex_matches);
    lemma_finds(bits, true, closed, s, n);
    let t = after_start(tree_of(bits, 0, true, closed));
    let found = all_matches(Dialect::Kusto, t, s, n, false);
    let all = regex_matches(
        Dialect::Kusto,
        lazy_text(bits, closed),
        Seq::empty(),
        Case::Exact,
        asks,
        s,
    )->0;
    if found.len() > 0 {
        let none = fresh(0, n).groups;
        let o = choose|o: Seq<Text>| #[trigger]
            is_first(bits, closed, s, 0, o) && found[0].end.groups == holds_of(bits, 0, 0, o, none);
        lemma_holds_all(bits, 0, 0, o, none);
        assert forall|i: int|
            0 <= i < bits.len() && #[trigger] bits[i] is Held implies number_of_bit(bits, i)
            < all[0].groups.len() && all[0].groups[number_of_bit(bits, i) as int] == Some(o[i]) by {
            lemma_holds(bits, 0, 0, closed, s, o, none, i);
        }
        assert(holds_parts(bits, all[0].groups, o));
    }
}

/// There are as many groups behind it as before.
proof fn lemma_holds_all(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
)
    ensures
        holds_of(bits, n, at, of, groups).len() == groups.len(),
    decreases bits.len(),
{
    if bits.len() > 0 && of.len() > 0 {
        let to = at + of[0].len();
        if bits[0] is Held {
            lemma_holds_all(
                bits.skip(1),
                n + 1,
                to,
                of.skip(1),
                groups.update(n as int, Some((at, to))),
            );
        } else {
            lemma_holds_all(bits.skip(1), n, to, of.skip(1), groups);
        }
    }
}

// ------------------------------------------------------------------ checks
/// `*b` of "bb" is the whole text where it has to end there, and its first letter where not.
proof fn check_the_first_split_is_the_shortest()
    ensures
        reaches(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            true,
            seq!['b', 'b'],
            0,
            seq![seq!['b'], seq!['b']],
        ),
        !reaches(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            true,
            seq!['b', 'b'],
            0,
            seq![Seq::empty(), seq!['b']],
        ),
        reaches(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            false,
            seq!['b', 'b'],
            0,
            seq![Seq::empty(), seq!['b']],
        ),
        sooner(seq![Seq::empty(), seq!['b']], seq![seq!['b'], seq!['b']]),
{
    let bits = seq![Bit::Any, Bit::Letters(seq!['b'])];
    let s = seq!['b', 'b'];
    let b = seq!['b'];
    let none = Seq::<char>::empty();
    let last = bits.skip(1);
    assert(last =~= seq![Bit::Letters(b)]);
    assert(last.skip(1) =~= Seq::empty());
    assert(s.subrange(0, 1) =~= b);
    assert(s.subrange(1, 2) =~= b);
    assert(s.subrange(0, 0) =~= none);
    assert(seq![b, b].skip(1) =~= seq![b]);
    assert(seq![none, b].skip(1) =~= seq![b]);
    assert(seq![b].skip(1) =~= Seq::<Text>::empty());
    assert(reaches(last.skip(1), true, s, 2, seq![b].skip(1)));
    assert(!reaches(last.skip(1), true, s, 1, seq![b].skip(1)));
    assert(reaches(last.skip(1), false, s, 1, seq![b].skip(1)));
    assert(reaches(last, true, s, 1, seq![b]));
    assert(!reaches(last, true, s, 0, seq![b]));
    assert(reaches(last, false, s, 0, seq![b]));
}

} // verus!
