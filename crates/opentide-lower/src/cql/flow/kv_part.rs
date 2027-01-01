//! What the trees of `kvParse()`'s `part` and of its key and value find at a token of a
//! text that the meaning reads (`strings.rs`, `Pairs` and `kv_value`, with the
//! defaults: `=`, no `separatorPadding`, `excludeEmpty` off).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{
    How, Place, State, Tree, and_go_on, and_then, each, leads_here, outcomes, passes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{kv_bare, kv_end, kv_key, kv_plain, kv_value, other_space, run};
#[cfg(verus_keep_ghost)]
use super::kv_regex::{
    Class, Classes, down, fits, forms, lemma_down_first, lemma_one, lemma_run, lemma_run_end,
    lemma_run_to, lemma_some, many, one, row, run_end, taken, value,
};
#[cfg(verus_keep_ghost)]
use super::kv_repeat::{first, place, reaches, stops};

verus! {

/// The classes that `part` and the key are written with, beside those of the value.
pub ghost struct More {
    /// `[^\s,="'\\]`.
    pub word: Class,
    /// `[^\s,="'\\()\[\]{}<>;|&]`.
    pub key: Class,
    /// `[^"\\=]`, of a key in double quotes.
    pub key_double: Class,
    /// `[^'\\=]`, of a key in single quotes.
    pub key_single: Class,
    /// `[^"\\]`, of a value in double quotes.
    pub in_double: Class,
    /// `[^'\\]`, of a value in single quotes.
    pub in_single: Class,
    /// A space.
    pub space: Class,
    /// A character of the key, which stands for itself.
    pub exact: spec_fn(char) -> Class,
}

/// A character between words and pairs: a space or `,`.
pub open spec fn is_sep(c: char) -> bool {
    c == ' ' || c == ','
}

/// What a character of a word is here: the meaning's, but no `,`.
pub open spec fn in_word(c: char) -> bool {
    c != ' ' && c != ',' && c != '=' && c != '"' && c != '\'' && c != '\\'
}

/// What the classes of `part`, of the key and of the value must take and leave.
/// Nothing is asked of `key_double` and `key_single`.
pub open spec fn fits_more(k: Classes, m: More) -> bool {
    &&& fits(k)
    &&& forall|c: char| !other_space(c) ==> #[trigger] taken(k.ends, c) == is_sep(c)
    &&& forall|c: char| in_word(c) && !other_space(c) ==> #[trigger] taken(m.word, c)
    &&& !taken(m.word, ' ') && !taken(m.word, ',') && !taken(m.word, '=')
    &&& !taken(m.word, '"') && !taken(m.word, '\'')
    &&& forall|c: char| kv_key(c) ==> #[trigger] taken(m.key, c)
    &&& !taken(m.key, ' ') && !taken(m.key, ',') && !taken(m.key, '=')
    &&& !taken(m.key, '"') && !taken(m.key, '\'')
    &&& forall|c: char| #[trigger] taken(m.in_double, c) == (c != '"' && c != '\\')
    &&& forall|c: char| #[trigger] taken(m.in_single, c) == (c != '\'' && c != '\\')
    &&& forall|c: char| #[trigger] taken(m.space, c) == (c == ' ')
    &&& forall|c: char, d: char| #[trigger] taken((m.exact)(c), d) == (d == c)
}

/// The tree of `a|b`.
pub open spec fn either(a: Tree, b: Tree) -> Tree {
    Tree::Either(Box::new(a), Box::new(b))
}

/// A quoted form without a group.
pub open spec fn between(quote: Class, other: Class, least: nat, once: bool) -> Tree {
    row(one(quote), row(many(other, least, once), one(quote)))
}

/// `plain+(?:=plain+)*(?<![.:!?])`.
pub open spec fn raw(k: Classes, once: bool) -> Tree {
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
    )
}

/// ` = |=`.
pub open spec fn sign(k: Classes, m: More) -> Tree {
    either(row(one(m.space), row(one(k.equals), one(m.space))), one(k.equals))
}

/// The three forms of a key.
pub open spec fn keys(k: Classes, m: More, once: bool) -> Tree {
    either(
        between(k.double, m.key_double, 1, once),
        either(between(k.single, m.key_single, 1, once), many(m.key, 1, once)),
    )
}

/// A value inside `part`.
pub open spec fn given(k: Classes, m: More, once: bool) -> Tree {
    either(
        between(k.double, m.in_double, 0, once),
        either(between(k.single, m.in_single, 0, once), raw(k, once)),
    )
}

/// One part of a text: a pair, or a word.
pub open spec fn part(k: Classes, m: More, once: bool) -> Tree {
    either(row(keys(k, m, once), row(sign(k, m), given(k, m, once))), many(m.word, 1, once))
}

/// A text that stands for itself.
pub open spec fn literal(m: More, t: Text) -> Tree
    decreases t.len(),
{
    if t.len() == 0 {
        Tree::Empty
    } else {
        row(one((m.exact)(t[0])), literal(m, t.skip(1)))
    }
}

/// `t` with the quote `q` before and behind it.
pub open spec fn quoted_text(q: char, t: Text) -> Text {
    seq![q] + t + seq![q]
}

/// `(?<! = )(?:k|"k"|'k')(?: = |=)` and the value.
pub open spec fn rest(k: Classes, m: More, name: Text, last: Place, once: bool) -> Tree {
    row(
        Tree::Behind(Box::new(row(one(m.space), row(one(k.equals), one(m.space)))), true, 3, 3),
        row(
            either(
                literal(m, name),
                either(literal(m, quoted_text('"', name)), literal(m, quoted_text('\'', name))),
            ),
            row(sign(k, m), value(k, last, once)),
        ),
    )
}

// ---- What each leads to
proof fn lemma_row(a: Tree, b: Tree, s: Text, st: State)
    ensures
        outcomes(row(a, b), s, st) == each(outcomes(a, s, st), and_then(b, s)),
{
}

proof fn lemma_either(a: Tree, b: Tree, s: Text, st: State)
    ensures
        outcomes(either(a, b), s, st) == outcomes(a, s, st) + outcomes(b, s, st),
{
}

proof fn lemma_one_head(of: Seq<State>, then: spec_fn(State) -> Seq<State>)
    requires
        of.len() > 0,
    ensures
        each(of, then) == then(of[0]) + each(of.skip(1), then),
{
}

proof fn lemma_none(then: spec_fn(State) -> Seq<State>)
    ensures
        each(Seq::<State>::empty(), then) == Seq::<State>::empty(),
{
}

proof fn lemma_single(x: State, then: spec_fn(State) -> Seq<State>)
    ensures
        each(seq![x], then) == then(x),
{
    assert(seq![x].skip(1) =~= Seq::<State>::empty());
    lemma_none(then);
    lemma_one_head(seq![x], then);
    assert(then(x) + Seq::<State>::empty() =~= then(x));
}

/// What all of the parts of an [`each`] have, the whole has.
proof fn lemma_each_all(
    of: Seq<State>,
    then: spec_fn(State) -> Seq<State>,
    says: spec_fn(State) -> bool,
)
    requires
        forall|i: int, j: int|
            0 <= i < of.len() && 0 <= j < then(of[i]).len() ==> says(#[trigger] then(of[i])[j]),
    ensures
        forall|n: int| 0 <= n < each(of, then).len() ==> says(#[trigger] each(of, then)[n]),
    decreases of.len(),
{
    if of.len() > 0 {
        let others = of.skip(1);
        assert forall|i: int, j: int|
            0 <= i < others.len() && 0 <= j < then(others[i]).len() implies says(
            #[trigger] then(others[i])[j],
        ) by {
            assert(others[i] == of[i + 1]);
            assert(says(then(of[i + 1])[j]));
        }
        lemma_each_all(others, then, says);
        lemma_one_head(of, then);
        assert forall|n: int| 0 <= n < each(of, then).len() implies says(
            #[trigger] each(of, then)[n],
        ) by {
            if n < then(of[0]).len() {
                assert(says(then(of[0])[n]));
            } else {
                assert(each(of, then)[n] == each(others, then)[n - then(of[0]).len()]);
            }
        }
    }
}

/// What one of them leads to is in the whole.
proof fn lemma_each_has(of: Seq<State>, then: spec_fn(State) -> Seq<State>, i: int, y: State)
    requires
        0 <= i < of.len(),
        then(of[i]).contains(y),
    ensures
        each(of, then).contains(y),
    decreases of.len(),
{
    lemma_one_head(of, then);
    let others = of.skip(1);
    if i == 0 {
        let j = choose|j: int| 0 <= j < then(of[0]).len() && #[trigger] then(of[0])[j] == y;
        assert(each(of, then)[j] == y);
    } else {
        assert(others[i - 1] == of[i]);
        lemma_each_has(others, then, i - 1, y);
        let j = choose|j: int|
            0 <= j < each(others, then).len() && #[trigger] each(others, then)[j] == y;
        assert(each(of, then)[j + then(of[0]).len()] == y);
    }
}

/// A form in quotes leads nowhere where its quote does not stand.
proof fn lemma_no_quote(quote: Class, other: Class, least: nat, once: bool, s: Text, st: State)
    requires
        !(st.at < s.len() && taken(quote, s[st.at as int])),
    ensures
        outcomes(between(quote, other, least, once), s, st) == Seq::<State>::empty(),
{
    let inner = row(many(other, least, once), one(quote));
    lemma_one(quote, s, st);
    lemma_row(one(quote), inner, s, st);
    lemma_none(and_then(inner, s));
}

/// A value in quotes inside `part` ends behind the closing quote.
proof fn lemma_between(
    quote: Class,
    other: Class,
    once: bool,
    s: Text,
    st: State,
    close: nat,
    q: char,
)
    requires
        forall|c: char| #[trigger] taken(quote, c) == (c == q),
        forall|c: char| #[trigger] taken(other, c) == (c != q && c != '\\'),
        st.at < close < s.len(),
        s[st.at as int] == q,
        s[close as int] == q,
        forall|i: int| st.at < i < close ==> #[trigger] s[i] != q && s[i] != '\\',
    ensures
        ({
            let found = outcomes(between(quote, other, 0, once), s, st);
            &&& forall|n: int| 0 <= n < found.len() ==> #[trigger] found[n] == place(close + 1, st)
            &&& found.contains(place(close + 1, st))
        }),
{
    let from = (st.at + 1) as nat;
    let opened = place(from, st);
    let rep = many(other, 0, once);
    let inner = row(rep, one(quote));
    lemma_one(quote, s, st);
    assert(taken(quote, s[st.at as int]));
    lemma_row(one(quote), inner, s, st);
    lemma_single(opened, and_then(inner, s));
    assert forall|i: int| from <= i < close implies taken(other, #[trigger] s[i]) by {}
    lemma_run_to(s, from, close, other);
    super::kv_regex::lemma_greedy(other, s, once, false, opened);
    assert(outcomes(rep, s, opened) == down(st.groups, from, close));
    let all = down(st.groups, from, close);
    lemma_down_first(st.groups, from, close);
    let shut = and_then(one(quote), s);
    let done = place(close + 1, st);
    lemma_row(rep, one(quote), s, opened);
    assert(outcomes(between(quote, other, 0, once), s, st) == each(all, shut));
    assert forall|i: int, j: int|
        0 <= i < all.len() && 0 <= j < shut(all[i]).len() implies #[trigger] shut(all[i])[j]
        == done by {
        let x = all[i];
        lemma_one(quote, s, x);
        if x.at != close {
            assert(!taken(quote, s[x.at as int]));
        }
    }
    let says = |y: State| y == done;
    lemma_each_all(all, shut, says);
    assert(all[0] == place(close, st));
    lemma_one(quote, s, all[0]);
    assert(taken(quote, s[close as int]));
    assert(shut(all[0])[0] == done);
    lemma_each_has(all, shut, 0, done);
}

/// A value without quotes inside `part`: it stops in the value, or at its end.
proof fn lemma_raw(k: Classes, once: bool, s: Text, st: State, end: nat)
    requires
        fits(k),
        st.at < end <= s.len(),
        forall|i: int| st.at <= i < end ==> taken(k.plain, #[trigger] s[i]) && s[i] != '=',
        end < s.len() ==> !taken(k.plain, s[end as int]) && s[end as int] != '=',
        !taken(k.marks, s[end - 1]),
    ensures
        ({
            let found = outcomes(raw(k, once), s, st);
            &&& forall|n: int|
                0 <= n < found.len() ==> {
                    let y = #[trigger] found[n];
                    y == place(y.at, st) && st.at < y.at <= end
                }
            &&& found.contains(place(end, st))
        }),
{
    let more = row(one(k.equals), many(k.plain, 1, once));
    let rep = Tree::Repeat(Box::new(more), 0, None, How::Greedy, once);
    let behind = Tree::Behind(Box::new(one(k.marks)), true, 1, 1);
    let tail = row(rep, behind);
    let from = (st.at + 1) as nat;
    assert(taken(k.plain, s[st.at as int]));
    lemma_some(k.plain, s, once, st);
    lemma_run_to(s, from, end, k.plain);
    lemma_down_first(st.groups, from, end);
    let runs = down(st.groups, from, end);
    let then = and_then(tail, s);
    lemma_row(many(k.plain, 1, once), tail, s, st);
    // Behind a place of the run no `=` stands.
    assert forall|i: int| 0 <= i < runs.len() implies #[trigger] then(runs[i]) == outcomes(
        behind,
        s,
        runs[i],
    ) by {
        let x = runs[i];
        if x.at < end {
            assert(taken(k.plain, s[x.at as int]) && s[x.at as int] != '=');
        }
        assert(outcomes(one(k.equals), s, x) =~= Seq::<State>::empty()) by {
            lemma_one(k.equals, s, x);
            if x.at < s.len() {
                assert(!taken(k.equals, s[x.at as int]));
            }
        }
        lemma_row(one(k.equals), many(k.plain, 1, once), s, x);
        lemma_none(and_then(many(k.plain, 1, once), s));
        assert(outcomes(more, s, x) =~= Seq::<State>::empty());
        let go = and_go_on(more, s, 0, None, false, once, false, x.at);
        lemma_none(go);
        assert(outcomes(rep, s, x) == passes(more, s, 0, None, false, once, false, x));
        assert(outcomes(rep, s, x) =~= seq![x]);
        lemma_row(rep, behind, s, x);
        lemma_single(x, and_then(behind, s));
    }
    assert forall|i: int, j: int| 0 <= i < runs.len() && 0 <= j < then(runs[i]).len() implies {
        let y = #[trigger] then(runs[i])[j];
        y == place(y.at, st) && st.at < y.at <= end
    } by {
        assert(then(runs[i]) == outcomes(behind, s, runs[i]));
    }
    let says = |y: State| y == place(y.at, st) && st.at < y.at <= end;
    lemma_each_all(runs, then, says);
    // At the run's end, no mark stands before.
    let at_end = place(end, st);
    assert(runs[0] == at_end);
    let before = place((end - 1) as nat, st);
    lemma_one(k.marks, s, before);
    assert(outcomes(one(k.marks), s, before) =~= Seq::<State>::empty());
    assert(!leads_here(one(k.marks), s, at_end, end, 1));
    assert(!leads_here(one(k.marks), s, at_end, (end - 1) as nat, 1));
    assert(outcomes(behind, s, at_end) =~= seq![at_end]);
    assert(then(runs[0]) == seq![at_end]);
    assert(seq![at_end][0] == at_end);
    lemma_each_has(runs, then, 0, at_end);
}

/// The sign at a `=`, and elsewhere.
pub proof fn lemma_sign(k: Classes, m: More, s: Text, st: State)
    requires
        fits_more(k, m),
        st.at <= s.len(),
    ensures
        st.at < s.len() && s[st.at as int] == '=' ==> outcomes(sign(k, m), s, st) == seq![
            place(st.at + 1, st),
        ],
        !(st.at < s.len() && s[st.at as int] == '=') && !(st.at + 1 < s.len() && s[st.at as int]
            == ' ' && s[st.at + 1int] == '=') ==> outcomes(sign(k, m), s, st) == Seq::<
            State,
        >::empty(),
{
    let after = row(one(k.equals), one(m.space));
    let spaced = row(one(m.space), after);
    lemma_either(spaced, one(k.equals), s, st);
    lemma_one(m.space, s, st);
    lemma_one(k.equals, s, st);
    lemma_row(one(m.space), after, s, st);
    if st.at < s.len() && s[st.at as int] == ' ' {
        let x = place(st.at + 1, st);
        assert(taken(m.space, s[st.at as int]));
        lemma_single(x, and_then(after, s));
        lemma_one(k.equals, s, x);
        lemma_row(one(k.equals), one(m.space), s, x);
        if !(st.at + 1 < s.len() && s[st.at + 1int] == '=') {
            lemma_none(and_then(one(m.space), s));
            if x.at < s.len() {
                assert(!taken(k.equals, s[x.at as int]));
            }
            assert(outcomes(spaced, s, st) =~= Seq::<State>::empty());
        }
        assert(!taken(k.equals, s[st.at as int]));
    } else {
        if st.at < s.len() {
            assert(!taken(m.space, s[st.at as int]));
        }
        lemma_none(and_then(after, s));
        assert(outcomes(spaced, s, st) =~= Seq::<State>::empty());
    }
    if st.at < s.len() && s[st.at as int] == '=' {
        assert(taken(k.equals, s[st.at as int]));
        assert(outcomes(sign(k, m), s, st) =~= seq![place(st.at + 1, st)]);
    } else {
        if st.at < s.len() {
            assert(!taken(k.equals, s[st.at as int]));
        }
        if !(st.at + 1 < s.len() && s[st.at as int] == ' ' && s[st.at + 1int] == '=') {
            assert(outcomes(sign(k, m), s, st) =~= Seq::<State>::empty());
        }
    }
}

/// A key without quotes, at a run of its characters.
proof fn lemma_keys(k: Classes, m: More, once: bool, s: Text, st: State)
    requires
        fits_more(k, m),
        st.at < s.len(),
        s[st.at as int] != '"',
        s[st.at as int] != '\'',
    ensures
        outcomes(keys(k, m, once), s, st) == outcomes(many(m.key, 1, once), s, st),
{
    let dq = between(k.double, m.key_double, 1, once);
    let sq = between(k.single, m.key_single, 1, once);
    let bare = many(m.key, 1, once);
    assert(!taken(k.double, s[st.at as int]) && !taken(k.single, s[st.at as int]));
    lemma_no_quote(k.double, m.key_double, 1, once, s, st);
    lemma_no_quote(k.single, m.key_single, 1, once, s, st);
    lemma_either(sq, bare, s, st);
    lemma_either(dq, either(sq, bare), s, st);
    assert(outcomes(keys(k, m, once), s, st) =~= outcomes(bare, s, st));
}

/// No key begins at a separator or at the end.
pub proof fn lemma_keys_at_sep(k: Classes, m: More, once: bool, s: Text, st: State)
    requires
        fits_more(k, m),
        st.at <= s.len(),
        st.at < s.len() ==> is_sep(s[st.at as int]),
    ensures
        outcomes(keys(k, m, once), s, st) == Seq::<State>::empty(),
{
    let dq = between(k.double, m.key_double, 1, once);
    let sq = between(k.single, m.key_single, 1, once);
    let bare = many(m.key, 1, once);
    if st.at < s.len() {
        let c = s[st.at as int];
        assert(!taken(k.double, c) && !taken(k.single, c) && !taken(m.key, c));
    }
    lemma_no_quote(k.double, m.key_double, 1, once, s, st);
    lemma_no_quote(k.single, m.key_single, 1, once, s, st);
    lemma_some(m.key, s, once, st);
    lemma_either(sq, bare, s, st);
    lemma_either(dq, either(sq, bare), s, st);
    assert(outcomes(keys(k, m, once), s, st) =~= Seq::<State>::empty());
}

// ---- A token
/// A word of the text that stands alone, from `st.at` to `end`.
pub open spec fn word_at(s: Text, p: nat, end: nat) -> bool {
    &&& p < end <= s.len()
    &&& forall|i: int| p <= i < end ==> in_word(#[trigger] s[i])
    &&& end < s.len() ==> is_sep(s[end as int])
    &&& !(end + 1 < s.len() && s[end as int] == ' ' && s[end + 1int] == '=')
}

/// Where the meaning's value from `at` ends, without the `,` that it takes.
pub open spec fn value_end(s: Text, at: nat) -> nat {
    let rest = s.skip(at as int);
    if rest.len() > 0 && (rest[0] == '"' || rest[0] == '\'') {
        let q = rest[0];
        at + 2 + run(rest.skip(1), |c: char| c != q && c != '\\')
    } else {
        at + run(rest, |c: char| kv_bare(c, '='))
    }
}

/// A pair of the text: the key from `p` to `w`, and a value that the meaning reads.
pub open spec fn pair_at(s: Text, p: nat, w: nat, end: nat) -> bool {
    &&& p < w < s.len()
    &&& forall|i: int| p <= i < w ==> kv_key(#[trigger] s[i])
    &&& s[w as int] == '='
    &&& kv_value(s.skip(w + 1int), '=') is Some
    &&& end == value_end(s, w + 1)
    &&& w < end <= s.len()
    &&& end < s.len() ==> is_sep(s[end as int])
}

proof fn lemma_plain_chars(s: Text)
    requires
        kv_plain(s),
    ensures
        forall|i: int| 0 <= i < s.len() ==> !other_space(#[trigger] s[i]),
{
}

/// `part` at a word.
pub proof fn lemma_word(k: Classes, m: More, once: bool, s: Text, st: State, end: nat)
    requires
        fits_more(k, m),
        kv_plain(s),
        word_at(s, st.at, end),
    ensures
        stops(part(k, m, once), k.ends, s, st, end),
        reaches(part(k, m, once), s, st, end),
{
    lemma_plain_chars(s);
    let p = st.at;
    let from = (p + 1) as nat;
    let pair = row(keys(k, m, once), row(sign(k, m), given(k, m, once)));
    let word = many(m.word, 1, once);
    // The word's own run.
    assert forall|i: int| p <= i < end implies taken(m.word, #[trigger] s[i]) by {
        assert(in_word(s[i]));
        assert(!other_space(s[i]));
    }
    assert(taken(m.word, s[p as int]));
    lemma_some(m.word, s, once, st);
    assert(end < s.len() ==> !taken(m.word, s[end as int]));
    lemma_run_to(s, from, end, m.word);
    lemma_down_first(st.groups, from, end);
    let runs = down(st.groups, from, end);
    assert(outcomes(word, s, st) == runs);
    // No key of it has a sign behind it.
    assert(in_word(s[p as int]));
    lemma_keys(k, m, once, s, st);
    lemma_some(m.key, s, once, st);
    let sign_on = and_then(row(sign(k, m), given(k, m, once)), s);
    lemma_row(keys(k, m, once), row(sign(k, m), given(k, m, once)), s, st);
    assert(outcomes(pair, s, st) =~= Seq::<State>::empty()) by {
        let found = outcomes(keys(k, m, once), s, st);
        let never = |y: State| false;
        assert forall|i: int, j: int|
            0 <= i < found.len() && 0 <= j < sign_on(found[i]).len() implies #[trigger] never(
            sign_on(found[i])[j],
        ) by {
            let x = found[i];
            assert(taken(m.key, s[p as int]));
            lemma_run_end(s, from, m.key);
            lemma_down_first(st.groups, from, run_end(s, from, m.key));
            assert(x.groups == st.groups && from <= x.at <= run_end(s, from, m.key));
            assert(x.at <= end) by {
                if x.at > end {
                    assert(taken(m.key, s[end as int]));
                }
            }
            if x.at < end {
                assert(in_word(s[x.at as int]));
            }
            lemma_sign(k, m, s, x);
            lemma_row(sign(k, m), given(k, m, once), s, x);
            lemma_none(and_then(given(k, m, once), s));
        }
        lemma_each_all(found, sign_on, never);
        if each(found, sign_on).len() > 0 {
            assert(never(each(found, sign_on)[0]));
        }
    }
    lemma_either(pair, word, s, st);
    assert(outcomes(part(k, m, once), s, st) =~= runs);
    assert forall|i: int| 0 <= i < outcomes(part(k, m, once), s, st).len() implies {
        let x = #[trigger] outcomes(part(k, m, once), s, st)[i];
        &&& x.groups == st.groups
        &&& x.at <= s.len()
        &&& st.at < x.at
        &&& x.at == end || !(x.at < s.len() && taken(k.ends, s[x.at as int]))
    } by {
        let x = runs[i];
        if x.at < end {
            assert(in_word(s[x.at as int]));
            assert(!other_space(s[x.at as int]));
        }
    }
    assert(runs[0].at == end);
}

/// A value inside `part`, at a value that the meaning reads: it stops in the value, or
/// at its end.
proof fn lemma_given(k: Classes, m: More, once: bool, s: Text, st: State)
    requires
        fits_more(k, m),
        kv_plain(s),
        st.at < s.len(),
        kv_value(s.skip(st.at as int), '=') is Some,
    ensures
        ({
            let end = value_end(s, st.at);
            let found = outcomes(given(k, m, once), s, st);
            &&& st.at < end <= s.len()
            &&& forall|n: int|
                0 <= n < found.len() ==> {
                    let y = #[trigger] found[n];
                    &&& y == place(y.at, st)
                    &&& st.at < y.at <= end
                    &&& y.at == end || !(y.at < s.len() && taken(k.ends, s[y.at as int]))
                }
            &&& found.contains(place(end, st))
        }),
{
    lemma_plain_chars(s);
    let p = st.at;
    let after = s.skip(p as int);
    let end = value_end(s, p);
    let dq = between(k.double, m.in_double, 0, once);
    let sq = between(k.single, m.in_single, 0, once);
    let bare_form = raw(k, once);
    lemma_either(sq, bare_form, s, st);
    lemma_either(dq, either(sq, bare_form), s, st);
    let found = outcomes(given(k, m, once), s, st);
    if after.len() > 0 && (after[0] == '"' || after[0] == '\'') {
        let q = after[0];
        let inside = |c: char| c != q && c != '\\';
        let close = 1 + run(after.skip(1), inside);
        lemma_run(after.skip(1), inside);
        let pc = (p + close) as nat;
        assert(s[p as int] == q && s[pc as int] == q);
        assert forall|i: int| p < i < pc implies #[trigger] s[i] != q && s[i] != '\\' by {
            assert(s[i] == after.skip(1)[i - p - 1]);
            assert(inside(after.skip(1)[i - p - 1]));
        }
        assert(!taken(k.plain, s[p as int]));
        lemma_some(k.plain, s, once, st);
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
        lemma_row(many(k.plain, 1, once), tail, s, st);
        lemma_none(and_then(tail, s));
        assert(outcomes(bare_form, s, st) =~= Seq::<State>::empty());
        let mine = if q == '"' {
            outcomes(dq, s, st)
        } else {
            outcomes(sq, s, st)
        };
        if q == '"' {
            lemma_between(k.double, m.in_double, once, s, st, pc, q);
            assert(!taken(k.single, s[p as int]));
            lemma_no_quote(k.single, m.in_single, 0, once, s, st);
        } else {
            lemma_between(k.single, m.in_single, once, s, st, pc, q);
            assert(!taken(k.double, s[p as int]));
            lemma_no_quote(k.double, m.in_double, 0, once, s, st);
        }
        assert(found =~= mine);
        assert(end == pc + 1);
    } else {
        let bare = |c: char| kv_bare(c, '=');
        let n = run(after, bare);
        lemma_run(after, bare);
        assert(n > 0 && kv_end(after, n) is Some);
        assert(end == p + n);
        assert forall|i: int| p <= i < end implies taken(k.plain, #[trigger] s[i]) && s[i] != '='
            && !is_sep(s[i]) by {
            assert(s[i] == after[i - p]);
            assert(bare(after[i - p]));
            assert(!other_space(s[i]));
        }
        if end < s.len() {
            assert(s[end as int] == after[n as int]);
        }
        assert(s[end - 1] == after[n - 1]);
        lemma_raw(k, once, s, st, end);
        assert(s[p as int] == after[0]);
        assert(!taken(k.double, s[p as int]) && !taken(k.single, s[p as int]));
        lemma_no_quote(k.double, m.in_double, 0, once, s, st);
        lemma_no_quote(k.single, m.in_single, 0, once, s, st);
        assert(found =~= outcomes(bare_form, s, st));
        assert forall|i: int| 0 <= i < found.len() implies {
            let y = #[trigger] found[i];
            y.at == end || !(y.at < s.len() && taken(k.ends, s[y.at as int]))
        } by {
            let y = found[i];
            if y.at < end {
                assert(!is_sep(s[y.at as int]));
                assert(!other_space(s[y.at as int]));
            }
        }
    }
}

/// `part` at a pair.
pub proof fn lemma_pair(k: Classes, m: More, once: bool, s: Text, st: State, w: nat, end: nat)
    requires
        fits_more(k, m),
        kv_plain(s),
        pair_at(s, st.at, w, end),
    ensures
        stops(part(k, m, once), k.ends, s, st, end),
        reaches(part(k, m, once), s, st, end),
{
    lemma_plain_chars(s);
    let p = st.at;
    let from = (p + 1) as nat;
    let sv = row(sign(k, m), given(k, m, once));
    let pair = row(keys(k, m, once), sv);
    let word = many(m.word, 1, once);
    assert forall|i: int| p <= i < w implies taken(m.word, #[trigger] s[i]) && taken(m.key, s[i])
        && !taken(k.ends, s[i]) by {
        assert(kv_key(s[i]));
        assert(!other_space(s[i]));
        assert(in_word(s[i]));
    }
    // As a word it stops in the key.
    assert(taken(m.word, s[p as int]) && taken(m.key, s[p as int]));
    lemma_some(m.word, s, once, st);
    lemma_run_to(s, from, w, m.word);
    lemma_down_first(st.groups, from, w);
    let runs = down(st.groups, from, w);
    assert(outcomes(word, s, st) == runs);
    // As a pair the key is the whole run, and the value follows the sign.
    assert(kv_key(s[p as int]));
    lemma_keys(k, m, once, s, st);
    lemma_some(m.key, s, once, st);
    lemma_run_to(s, from, w, m.key);
    assert(outcomes(keys(k, m, once), s, st) == runs);
    let then = and_then(sv, s);
    lemma_row(keys(k, m, once), sv, s, st);
    let at_sign = place(w, st);
    let v = place(w + 1, st);
    assert(w + 1 < s.len()) by {
        if w + 1 >= s.len() {
            assert(s.skip(w + 1int).len() == 0);
            assert(run(s.skip(w + 1int), |c: char| kv_bare(c, '=')) == 0);
        }
    }
    lemma_given(k, m, once, s, v);
    let values = outcomes(given(k, m, once), s, v);
    assert forall|i: int| 0 <= i < runs.len() implies #[trigger] then(runs[i]) == if runs[i].at
        == w {
        values
    } else {
        Seq::<State>::empty()
    } by {
        let x = runs[i];
        lemma_sign(k, m, s, x);
        lemma_row(sign(k, m), given(k, m, once), s, x);
        if x.at == w {
            assert(x == at_sign);
            lemma_single(v, and_then(given(k, m, once), s));
        } else {
            assert(kv_key(s[x.at as int]));
            lemma_none(and_then(given(k, m, once), s));
        }
    }
    let says = |y: State|
        y.groups == st.groups && y.at <= s.len() && st.at < y.at && (y.at == end || !(y.at < s.len()
            && taken(k.ends, s[y.at as int])));
    assert forall|i: int, j: int| 0 <= i < runs.len() && 0 <= j < then(runs[i]).len() implies says(
        #[trigger] then(runs[i])[j],
    ) by {
        assert(then(runs[i]) == values);
    }
    lemma_each_all(runs, then, says);
    assert(runs[0] == at_sign);
    assert(then(runs[0]) == values);
    lemma_each_has(runs, then, 0, place(end, st));
    lemma_either(pair, word, s, st);
    let paired = outcomes(pair, s, st);
    assert forall|i: int| 0 <= i < outcomes(part(k, m, once), s, st).len() implies {
        let x = #[trigger] outcomes(part(k, m, once), s, st)[i];
        &&& x.groups == st.groups
        &&& x.at <= s.len()
        &&& st.at < x.at
        &&& x.at == end || !(x.at < s.len() && taken(k.ends, s[x.at as int]))
    } by {
        if i < paired.len() {
            assert(says(paired[i]));
        } else {
            let x = runs[i - paired.len()];
            if x.at < w {
                assert(!taken(k.ends, s[x.at as int]));
            } else {
                assert(x.at == w);
                assert(!other_space('='));
            }
        }
    }
    let n = choose|n: int| 0 <= n < paired.len() && #[trigger] paired[n] == place(end, st);
    assert(outcomes(part(k, m, once), s, st)[n] == place(end, st));
}

} // verus!
