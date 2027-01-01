//! The part of `kvParse()`'s expression that takes a value, `"([^"]*)"|'([^']*)'|(plain)`
//! with `(?=[\s,]|$)` behind it (`strings.rs`, `Pairs`, with the defaults), on the text
//! behind a key's `=`: where the meaning reads a value there
//! ([`super::super::stages::parsed::kv_value`]), the first outcome of the expression's
//! tree holds that value in one of its three groups and nothing in the other two.
//!
//! What this does not say, and what has to be proved before `kvParse()` is: that
//! `opentide_semantics::perl::read_perl` reads the expression that the lowering builds
//! into a tree with this part in it, and that what stands before it (`(?:part[\s,]+)*`
//! and the key) leads to the `=` of the pair that the meaning picks.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    How, Part, Place, State, Tree, Want, and_go_on, and_hold, and_then, each, first_of, is_place,
    outcomes, passes, takes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{kv_bare, kv_end, kv_plain, kv_value, other_space, run};

verus! {

/// A class of characters as a tree has it: its parts, and whether it is negated.
pub ghost struct Class {
    /// The characters, ranges and named sets that the class lists.
    pub parts: Seq<Part>,
    /// Whether it is `[^…]`, which takes what no part does.
    pub negated: bool,
}

/// The classes that the expression is written with.
pub ghost struct Classes {
    /// `"`.
    pub double: Class,
    /// `'`.
    pub single: Class,
    /// `[^"]`.
    pub not_double: Class,
    /// `[^']`.
    pub not_single: Class,
    /// The characters of a value without quotes.
    pub plain: Class,
    /// `=`.
    pub equals: Class,
    /// `[.:!?]`.
    pub marks: Class,
    /// `[\s,]`.
    pub ends: Class,
}

/// Whether the class takes the character.
pub open spec fn taken(k: Class, c: char) -> bool {
    takes(k.parts, k.negated, c)
}

/// What each class takes, of the characters that matter here.
pub open spec fn fits(k: Classes) -> bool {
    &&& forall|c: char| #[trigger] taken(k.double, c) == (c == '"')
    &&& forall|c: char| #[trigger] taken(k.single, c) == (c == '\'')
    &&& forall|c: char| #[trigger] taken(k.not_double, c) == (c != '"')
    &&& forall|c: char| #[trigger] taken(k.not_single, c) == (c != '\'')
    &&& forall|c: char| kv_bare(c, '=') && !other_space(c) ==> #[trigger] taken(k.plain, c)
    &&& !taken(k.plain, ' ') && !taken(k.plain, ',') && !taken(k.plain, '=')
    &&& !taken(k.plain, '"') && !taken(k.plain, '\'')
    &&& forall|c: char| #[trigger] taken(k.equals, c) == (c == '=')
    &&& forall|c: char|
        (('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9')) ==> !#[trigger] taken(
            k.marks,
            c,
        )
    &&& taken(k.ends, ' ') && taken(k.ends, ',')
}

/// The tree that takes one character of the class.
pub open spec fn one(k: Class) -> Tree {
    Tree::One(k.parts, k.negated)
}

/// The class `least` or more times, greedy; `once` is the flag of [`Tree::Repeat`].
pub open spec fn many(k: Class, least: nat, once: bool) -> Tree {
    Tree::Repeat(Box::new(one(k)), least, None, How::Greedy, once)
}

/// The tree of `a` and then `b`.
pub open spec fn row(a: Tree, b: Tree) -> Tree {
    Tree::Row(Box::new(a), Box::new(b))
}

/// `"([^"]*)"`: the quote, the group, the quote.
pub open spec fn quoted(quote: Class, other: Class, number: nat, once: bool) -> Tree {
    row(one(quote), row(Tree::Group(Some(number), Box::new(many(other, 0, once))), one(quote)))
}

/// `(plain+(?:=plain+)*(?<![.:!?]))`.
pub open spec fn plain(k: Classes, once: bool) -> Tree {
    Tree::Group(
        Some(3nat),
        Box::new(
            row(
                many(k.plain, 1, once),
                row(
                    Tree::Repeat(
                        Box::new(row(one(k.equals), many(k.plain, 1, once))),
                        0,
                        None,
                        How::Greedy,
                        once,
                    ),
                    Tree::Behind(Box::new(one(k.marks)), true, 1, 1),
                ),
            ),
        ),
    )
}

/// The three forms of a value.
pub open spec fn forms(k: Classes, once: bool) -> Tree {
    Tree::Either(
        Box::new(quoted(k.double, k.not_double, 1, once)),
        Box::new(
            Tree::Either(
                Box::new(quoted(k.single, k.not_single, 2, once)),
                Box::new(plain(k, once)),
            ),
        ),
    )
}

/// A value, with `(?=[\s,]|$)` behind it; `last` is what `$` is read as.
pub open spec fn value(k: Classes, last: Place, once: bool) -> Tree {
    row(
        forms(k, once),
        Tree::Ahead(Box::new(Tree::Either(Box::new(one(k.ends)), Box::new(Tree::At(last)))), false),
    )
}

/// Where the longest run that a class takes ends.
pub open spec fn run_end(s: Text, at: nat, k: Class) -> nat
    decreases s.len() - at,
{
    if at < s.len() && taken(k, s[at as int]) {
        run_end(s, at + 1, k)
    } else {
        at
    }
}

/// The places from `end` down to `from`.
pub open spec fn down(groups: Seq<Option<(nat, nat)>>, from: nat, end: nat) -> Seq<State>
    decreases end - from,
{
    if from >= end {
        seq![State { at: from, groups }]
    } else {
        down(groups, from + 1, end).push(State { at: from, groups })
    }
}

/// [`down`] has one state for each place, the one at `end` first.
pub proof fn lemma_down_first(groups: Seq<Option<(nat, nat)>>, from: nat, end: nat)
    requires
        from <= end,
    ensures
        down(groups, from, end).len() == end - from + 1,
        forall|i: int|
            0 <= i <= end - from ==> #[trigger] down(groups, from, end)[i] == (State {
                at: (end - i) as nat,
                groups,
            }),
    decreases end - from,
{
    if from < end {
        lemma_down_first(groups, from + 1, end);
    }
}

proof fn lemma_each_single(x: State, then: spec_fn(State) -> Seq<State>)
    ensures
        each(seq![x], then) == then(x),
{
    assert(seq![x].skip(1) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
    assert(then(x) + Seq::<State>::empty() =~= then(x));
}

proof fn lemma_each_nothing(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] then(of[i])).len() == 0,
    ensures
        each(of, then) == Seq::<State>::empty(),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] then(rest[i])).len() == 0 by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_each_nothing(rest, then);
        assert(then(of[0]).len() == 0);
        assert(then(of[0]) + each(rest, then) =~= Seq::empty());
    }
}

/// The first outcome behind a run of outcomes is that of the first, where it has one.
proof fn lemma_first_of_each(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        of.len() > 0,
        then(of[0]).len() > 0,
    ensures
        each(of, then).len() > 0,
        each(of, then)[0] == then(of[0])[0],
{
}

/// A class takes one character, or leads nowhere.
pub proof fn lemma_one(k: Class, s: Text, st: State)
    ensures
        outcomes(one(k), s, st) == if st.at < s.len() && taken(k, s[st.at as int]) {
            seq![State { at: st.at + 1, groups: st.groups }]
        } else {
            Seq::<State>::empty()
        },
{
}

/// A class as often as it can, the longest first.
pub proof fn lemma_greedy(k: Class, s: Text, once: bool, later: bool, st: State)
    requires
        st.at <= s.len(),
    ensures
        passes(one(k), s, 0, None, false, once, later, st) == down(
            st.groups,
            st.at,
            run_end(s, st.at, k),
        ),
    decreases s.len() - st.at,
{
    let then = and_go_on(one(k), s, 0, None, false, once, later, st.at);
    lemma_one(k, s, st);
    if st.at < s.len() && taken(k, s[st.at as int]) {
        let next = State { at: st.at + 1, groups: st.groups };
        lemma_greedy(k, s, once, true, next);
        lemma_each_single(next, then);
        assert(then(next) == passes(one(k), s, 0, None, false, once, true, next));
        lemma_run_end(s, st.at + 1, k);
        assert(passes(one(k), s, 0, None, false, once, later, st) =~= down(
            st.groups,
            st.at + 1,
            run_end(s, st.at + 1, k),
        ).push(st));
    } else {
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
        assert(passes(one(k), s, 0, None, false, once, later, st) =~= seq![st]);
    }
}

/// The class takes all from `at` to [`run_end`], and not the character there.
pub proof fn lemma_run_end(s: Text, at: nat, k: Class)
    requires
        at <= s.len(),
    ensures
        at <= run_end(s, at, k) <= s.len(),
        forall|i: int| at <= i < run_end(s, at, k) ==> taken(k, #[trigger] s[i]),
        run_end(s, at, k) < s.len() ==> !taken(k, s[run_end(s, at, k) as int]),
    decreases s.len() - at,
{
    if at < s.len() && taken(k, s[at as int]) {
        lemma_run_end(s, at + 1, k);
    }
}

/// A run that a class takes up to a character that it does not take.
pub proof fn lemma_run_to(s: Text, at: nat, end: nat, k: Class)
    requires
        at <= end <= s.len(),
        forall|i: int| at <= i < end ==> taken(k, #[trigger] s[i]),
        end < s.len() ==> !taken(k, s[end as int]),
    ensures
        run_end(s, at, k) == end,
    decreases end - at,
{
    if at < end {
        assert(taken(k, s[at as int]));
        lemma_run_to(s, at + 1, end, k);
    }
}

/// A quoted value: one outcome, behind the closing quote, with the text between held.
proof fn lemma_quoted(
    quote: Class,
    other: Class,
    number: nat,
    once: bool,
    s: Text,
    st: State,
    close: nat,
    q: char,
)
    requires
        forall|c: char| #[trigger] taken(quote, c) == (c == q),
        forall|c: char| #[trigger] taken(other, c) == (c != q),
        st.at < close < s.len(),
        s[st.at as int] == q,
        s[close as int] == q,
        forall|i: int| st.at < i < close ==> #[trigger] s[i] != q,
        0 < number <= st.groups.len(),
    ensures
        outcomes(quoted(quote, other, number, once), s, st) == seq![
            State {
                at: close + 1,
                groups: st.groups.update(number - 1, Some(((st.at + 1) as nat, close))),
            },
        ],
{
    let from = (st.at + 1) as nat;
    let opened = State { at: from, groups: st.groups };
    let rep = many(other, 0, once);
    let group = Tree::Group(Some(number), Box::new(rep));
    let inner = row(group, one(quote));
    lemma_one(quote, s, st);
    assert(taken(quote, s[st.at as int]));
    lemma_each_single(opened, and_then(inner, s));
    assert(outcomes(quoted(quote, other, number, once), s, st) == outcomes(inner, s, opened));
    assert forall|i: int| from <= i < close implies taken(other, #[trigger] s[i]) by {
        assert(s[i] != q);
    }
    assert(!taken(other, s[close as int]));
    lemma_run_to(s, from, close, other);
    lemma_greedy(other, s, once, false, opened);
    assert(outcomes(rep, s, opened) == down(st.groups, from, close));
    let held = and_hold(number, from);
    let after = and_then(one(quote), s);
    let all = down(st.groups, from, close);
    lemma_down_first(st.groups, from, close);
    // Behind each place the group holds what lies up to there; only the longest is at
    // the closing quote.
    let last = State { at: close, groups: st.groups };
    let holds = State { at: close, groups: st.groups.update(number - 1, Some((from, close))) };
    let done = State { at: close + 1, groups: holds.groups };
    assert(all[0] == last);
    assert(held(last) =~= seq![holds]);
    lemma_one(quote, s, holds);
    assert(taken(quote, s[close as int]));
    let rest = all.skip(1);
    assert(each(all, held) == held(all[0]) + each(rest, held));
    let grouped = outcomes(group, s, opened);
    assert(grouped == each(all, held));
    lemma_each_held(rest, held, after, s, close, q, quote, number, from);
    lemma_each_split(holds, each(rest, held), after);
    assert(after(holds) =~= seq![done]);
    assert(seq![done] + Seq::<State>::empty() =~= seq![done]);
    assert(outcomes(inner, s, opened) == each(grouped, after));
}

proof fn lemma_each_split(x: State, rest: Seq<State>, then: spec_fn(State) -> Seq<State>)
    ensures
        each(seq![x] + rest, then) == then(x) + each(rest, then),
{
    assert((seq![x] + rest).skip(1) =~= rest);
}

/// Behind a place before the closing quote there is no quote.
proof fn lemma_each_held(
    of: Seq<State>,
    held: spec_fn(State) -> Seq<State>,
    after: spec_fn(State) -> Seq<State>,
    s: Text,
    close: nat,
    q: char,
    quote: Class,
    number: nat,
    from: nat,
)
    requires
        forall|c: char| #[trigger] taken(quote, c) == (c == q),
        held == and_hold(number, from),
        after == and_then(one(quote), s),
        close < s.len(),
        forall|i: int| from <= i < close ==> #[trigger] s[i] != q,
        forall|i: int| 0 <= i < of.len() ==> from <= (#[trigger] of[i]).at < close,
    ensures
        each(each(of, held), after) == Seq::<State>::empty(),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(each(of, held) =~= Seq::empty());
    } else {
        let rest = of.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies from <= (#[trigger] rest[i]).at
            < close by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_each_held(rest, held, after, s, close, q, quote, number, from);
        let x = of[0];
        let y = opentide_semantics::pattern::holding(x, number, from);
        assert(held(x) == seq![y]);
        assert(each(of, held) == seq![y] + each(rest, held));
        lemma_each_split(y, each(rest, held), after);
        assert(y.at == x.at);
        assert(s[y.at as int] != q);
        lemma_one(quote, s, y);
        assert(after(y) =~= Seq::<State>::empty());
    }
}

/// The meaning's `run` ends at the first character that is not of the kind.
pub proof fn lemma_run(s: Text, of: spec_fn(char) -> bool)
    ensures
        run(s, of) <= s.len(),
        forall|i: int| 0 <= i < run(s, of) ==> of(#[trigger] s[i]),
        run(s, of) < s.len() ==> !of(s[run(s, of) as int]),
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        let rest = s.skip(1);
        lemma_run(rest, of);
        assert forall|i: int| 0 <= i < run(s, of) implies of(#[trigger] s[i]) by {
            if i > 0 {
                assert(s[i] == rest[i - 1]);
            }
        }
        if run(s, of) < s.len() {
            assert(s[run(s, of) as int] == rest[run(rest, of) as int]);
        }
    }
}

/// A class at least once, where it takes the next character: the longest run first.
pub proof fn lemma_some(k: Class, s: Text, once: bool, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(many(k, 1, once), s, st) == if st.at < s.len() && taken(k, s[st.at as int]) {
            down(st.groups, st.at + 1, run_end(s, st.at + 1, k))
        } else {
            Seq::<State>::empty()
        },
{
    let then = and_go_on(one(k), s, 1, None, false, once, false, st.at);
    lemma_one(k, s, st);
    assert(outcomes(many(k, 1, once), s, st) == passes(one(k), s, 1, None, false, once, false, st));
    if st.at < s.len() && taken(k, s[st.at as int]) {
        let next = State { at: st.at + 1, groups: st.groups };
        lemma_greedy(k, s, once, true, next);
        lemma_each_single(next, then);
        assert(then(next) == passes(one(k), s, 0, None, false, once, true, next));
    } else {
        assert(each(Seq::<State>::empty(), then) =~= Seq::empty());
    }
}

/// A quoted form leads nowhere where its quote does not stand.
proof fn lemma_not_quoted(quote: Class, other: Class, number: nat, once: bool, s: Text, st: State)
    requires
        !(st.at < s.len() && taken(quote, s[st.at as int])),
    ensures
        outcomes(quoted(quote, other, number, once), s, st) == Seq::<State>::empty(),
{
    let inner = row(Tree::Group(Some(number), Box::new(many(other, 0, once))), one(quote));
    lemma_one(quote, s, st);
    assert(each(Seq::<State>::empty(), and_then(inner, s)) =~= Seq::empty());
}

/// The form without quotes leads nowhere where no character of a value stands.
proof fn lemma_not_plain(k: Classes, once: bool, s: Text, st: State)
    requires
        st.at < s.len(),
        !taken(k.plain, s[st.at as int]),
    ensures
        outcomes(plain(k, once), s, st) == Seq::<State>::empty(),
{
    let tail = row(
        Tree::Repeat(
            Box::new(row(one(k.equals), many(k.plain, 1, once))),
            0,
            None,
            How::Greedy,
            once,
        ),
        Tree::Behind(Box::new(one(k.marks)), true, 1, 1),
    );
    lemma_some(k.plain, s, once, st);
    let body = row(many(k.plain, 1, once), tail);
    assert(each(Seq::<State>::empty(), and_then(tail, s)) =~= Seq::empty());
    assert(outcomes(body, s, st) =~= Seq::<State>::empty());
    assert(each(Seq::<State>::empty(), and_hold(3, st.at)) =~= Seq::empty());
    assert(plain(k, once) == Tree::Group(Some(3nat), Box::new(body)));
}

/// The form without quotes, at a run that ends in no mark and before no `=`.
proof fn lemma_plain(k: Classes, once: bool, s: Text, st: State, end: nat)
    requires
        fits(k),
        st.at < end <= s.len(),
        forall|i: int| st.at <= i < end ==> taken(k.plain, #[trigger] s[i]),
        end < s.len() ==> !taken(k.plain, s[end as int]) && s[end as int] != '=',
        !taken(k.marks, s[end - 1]),
        st.groups.len() == 3,
    ensures
        outcomes(plain(k, once), s, st).len() > 0,
        outcomes(plain(k, once), s, st)[0] == (State {
            at: end,
            groups: st.groups.update(2, Some((st.at, end))),
        }),
{
    let more = row(one(k.equals), many(k.plain, 1, once));
    let rep = Tree::Repeat(Box::new(more), 0, None, How::Greedy, once);
    let behind = Tree::Behind(Box::new(one(k.marks)), true, 1, 1);
    let tail = row(rep, behind);
    let body = row(many(k.plain, 1, once), tail);
    let at_end = State { at: end, groups: st.groups };
    let from = (st.at + 1) as nat;
    // The run.
    assert(taken(k.plain, s[st.at as int]));
    lemma_some(k.plain, s, once, st);
    lemma_run_to(s, from, end, k.plain);
    lemma_down_first(st.groups, from, end);
    let runs = down(st.groups, from, end);
    assert(runs[0] == at_end);
    // No `=` behind it.
    lemma_one(k.equals, s, at_end);
    assert(outcomes(one(k.equals), s, at_end) =~= Seq::<State>::empty()) by {
        if end < s.len() {
            assert(!taken(k.equals, s[end as int]));
        }
    }
    assert(each(Seq::<State>::empty(), and_then(many(k.plain, 1, once), s)) =~= Seq::empty());
    assert(outcomes(more, s, at_end) =~= Seq::<State>::empty());
    let go = and_go_on(more, s, 0, None, false, once, false, end);
    assert(each(Seq::<State>::empty(), go) =~= Seq::empty());
    assert(outcomes(rep, s, at_end) == passes(more, s, 0, None, false, once, false, at_end));
    assert(passes(more, s, 0, None, false, once, false, at_end) =~= seq![at_end]);
    // No mark before it.
    let before = State { at: (end - 1) as nat, groups: st.groups };
    lemma_one(k.marks, s, before);
    assert(outcomes(one(k.marks), s, before) =~= Seq::<State>::empty());
    assert(!opentide_semantics::pattern::leads_here(one(k.marks), s, at_end, end, 1));
    assert(!opentide_semantics::pattern::leads_here(one(k.marks), s, at_end, (end - 1) as nat, 1));
    assert(outcomes(behind, s, at_end) =~= seq![at_end]);
    lemma_each_single(at_end, and_then(behind, s));
    assert(outcomes(tail, s, at_end) =~= seq![at_end]);
    // The whole.
    let then = and_then(tail, s);
    assert(then(runs[0]) =~= seq![at_end]);
    lemma_first_of_each(runs, then);
    let found = outcomes(body, s, st);
    assert(found == each(runs, then));
    let hold = and_hold(3, st.at);
    let held = State { at: end, groups: st.groups.update(2, Some((st.at, end))) };
    assert(hold(found[0]) =~= seq![held]);
    lemma_first_of_each(found, hold);
    assert(outcomes(plain(k, once), s, st) == each(found, hold));
}

/// Behind a value that ends the text, or stands before a space or a `,`, the
/// lookahead keeps the state.
proof fn lemma_ahead(k: Classes, last: Place, s: Text, x: State)
    requires
        fits(k),
        x.at <= s.len(),
        x.at == s.len() ==> is_place(last, s, x.at as int),
        x.at < s.len() ==> s[x.at as int] == ' ' || s[x.at as int] == ',',
    ensures
        outcomes(
            Tree::Ahead(
                Box::new(Tree::Either(Box::new(one(k.ends)), Box::new(Tree::At(last)))),
                false,
            ),
            s,
            x,
        ) == seq![x],
{
    let either = Tree::Either(Box::new(one(k.ends)), Box::new(Tree::At(last)));
    lemma_one(k.ends, s, x);
    let found = outcomes(either, s, x);
    assert(found == outcomes(one(k.ends), s, x) + outcomes(Tree::At(last), s, x));
    assert(found.len() > 0 && found[0].groups == x.groups) by {
        if x.at < s.len() {
            assert(taken(k.ends, s[x.at as int]));
        } else {
            assert(outcomes(Tree::At(last), s, x) =~= seq![x]);
        }
    }
    assert(first_of(found, Want::Any) == Some(found[0]));
}

/// Where the meaning reads a value behind a pair's `=`, the first outcome of the
/// expression's value there holds it, in one group of the three.
pub proof fn lemma_value(
    k: Classes,
    last: Place,
    once: bool,
    s: Text,
    st: State,
    v: Text,
    used: nat,
)
    requires
        fits(k),
        kv_plain(s),
        st.at <= s.len(),
        st.groups.len() == 3,
        is_place(last, s, s.len() as int),
        kv_value(s.skip(st.at as int), '=') == Some((v, used)),
    ensures
        outcomes(value(k, last, once), s, st).len() > 0,
        exists|group: int, a: nat, b: nat|
            {
                &&& 0 <= group < 3
                &&& a <= b <= s.len()
                &&& s.subrange(a as int, b as int) == v
                &&& (#[trigger] st.groups.update(group, Some((a, b)))) == outcomes(
                    value(k, last, once),
                    s,
                    st,
                )[0].groups
            },
{
    let rest = s.skip(st.at as int);
    let p = st.at;
    let ahead = Tree::Ahead(
        Box::new(Tree::Either(Box::new(one(k.ends)), Box::new(Tree::At(last)))),
        false,
    );
    let dq = quoted(k.double, k.not_double, 1, once);
    let sq = quoted(k.single, k.not_single, 2, once);
    let pl = plain(k, once);
    let either = forms(k, once);
    let all = outcomes(either, s, st);
    let others = Tree::Either(Box::new(sq), Box::new(pl));
    assert(outcomes(others, s, st) == outcomes(sq, s, st) + outcomes(pl, s, st));
    assert(all == outcomes(dq, s, st) + outcomes(others, s, st));
    let then = and_then(ahead, s);
    assert(outcomes(value(k, last, once), s, st) == each(all, then));
    if rest.len() > 0 && (rest[0] == '"' || rest[0] == '\'') {
        let q = rest[0];
        let inside = |c: char| c != q && c != '\\';
        let close = 1 + run(rest.skip(1), inside);
        lemma_run(rest.skip(1), inside);
        assert(close < rest.len() && rest[close as int] == q);
        let pc = (p + close) as nat;
        assert(s[p as int] == q && s[pc as int] == q);
        assert forall|i: int| p < i < pc implies #[trigger] s[i] != q by {
            assert(s[i] == rest.skip(1)[i - p - 1]);
            assert(inside(rest.skip(1)[i - p - 1]));
        }
        let number: nat = if q == '"' {
            1
        } else {
            2
        };
        let x = State {
            at: pc + 1,
            groups: st.groups.update(number - 1, Some(((p + 1) as nat, pc))),
        };
        assert(!taken(k.plain, s[p as int]));
        lemma_not_plain(k, once, s, st);
        if q == '"' {
            lemma_quoted(k.double, k.not_double, 1, once, s, st, pc, q);
            assert(!taken(k.single, s[p as int]));
            lemma_not_quoted(k.single, k.not_single, 2, once, s, st);
        } else {
            lemma_quoted(k.single, k.not_single, 2, once, s, st, pc, q);
            assert(!taken(k.double, s[p as int]));
            lemma_not_quoted(k.double, k.not_double, 1, once, s, st);
        }
        assert(all =~= seq![x]);
        assert(kv_end(rest, close + 1) is Some);
        if x.at < s.len() {
            assert(s[x.at as int] == rest[(close + 1) as int]);
        }
        lemma_ahead(k, last, s, x);
        lemma_each_single(x, then);
        assert(v == rest.subrange(1, close as int));
        assert(s.subrange((p + 1) as int, pc as int) =~= v);
        assert(st.groups.update(number - 1, Some(((p + 1) as nat, pc))) == outcomes(
            value(k, last, once),
            s,
            st,
        )[0].groups);
    } else {
        let bare = |c: char| kv_bare(c, '=');
        let n = run(rest, bare);
        lemma_run(rest, bare);
        assert(n > 0 && kv_end(rest, n) is Some);
        let end = (p + n) as nat;
        assert forall|i: int| p <= i < end implies taken(k.plain, #[trigger] s[i]) by {
            assert(s[i] == rest[i - p]);
            assert(bare(rest[i - p]));
            assert(!other_space(s[i]));
        }
        if end < s.len() {
            assert(s[end as int] == rest[n as int]);
        }
        assert(s[end - 1] == rest[n - 1]);
        lemma_plain(k, once, s, st, end);
        assert(taken(k.plain, s[p as int]));
        assert(s[p as int] == rest[0]);
        assert(!taken(k.double, s[p as int]) && !taken(k.single, s[p as int]));
        lemma_not_quoted(k.double, k.not_double, 1, once, s, st);
        lemma_not_quoted(k.single, k.not_single, 2, once, s, st);
        assert(all =~= outcomes(pl, s, st));
        let x = all[0];
        lemma_ahead(k, last, s, x);
        assert(then(x) =~= seq![x]);
        lemma_first_of_each(all, then);
        assert(v == rest.take(n as int));
        assert(s.subrange(p as int, end as int) =~= v);
        assert(st.groups.update(2, Some((p, end))) == outcomes(
            value(k, last, once),
            s,
            st,
        )[0].groups);
    }
}

} // verus!
