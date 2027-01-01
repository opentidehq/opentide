//! The other way round: a text that matches the shape of a certain value is a plain one.
//! Both anchors are in each shape, so a match is a way from the start of the text to its
//! end, and what every way reads says what the text is.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::shapes::*;
#[cfg(verus_keep_ghost)]
use super::shapes_plain_real::*;
#[cfg(verus_keep_ghost)]
use super::shapes_real::*;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::text::fold;

verus! {

// ------------------------------------------------------------------ paths, back
/// What leads to a state out of each of some states leads there out of one of them.
pub(super) proof fn lemma_each_from(
    of: Seq<State>,
    then: spec_fn(State) -> Seq<State>,
    y: State,
) -> (x: State)
    requires
        each(of, then).contains(y),
    ensures
        of.contains(x),
        then(x).contains(y),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(each(of, then) =~= Seq::<State>::empty());
        of[0]
    } else {
        let head = of[0];
        let rest = of.skip(1);
        assert(of =~= seq![head] + rest);
        lemma_each_joined(seq![head], rest, then);
        lemma_each_one(head, then);
        let all = each(of, then);
        let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == y;
        if k < then(head).len() {
            assert(then(head)[k] == y);
            assert(of[0] == head);
            head
        } else {
            assert(each(rest, then)[k - then(head).len()] == y);
            let x = lemma_each_from(rest, then, y);
            let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == x;
            assert(of[i + 1] == x);
            x
        }
    }
}

pub(super) proof fn lemma_row_from(a: Tree, b: Tree, s: Text, st: State, y: State) -> (x: State)
    requires
        leads(before(a, b), s, st, y),
    ensures
        leads(a, s, st, x),
        leads(b, s, x, y),
{
    lemma_each_from(outcomes(a, s, st), and_then(b, s), y)
}

pub(super) proof fn lemma_either_from(a: Tree, b: Tree, s: Text, st: State, y: State)
    requires
        leads(Tree::Either(Box::new(a), Box::new(b)), s, st, y),
    ensures
        leads(a, s, st, y) || leads(b, s, st, y),
{
    let (of, then) = (outcomes(a, s, st), outcomes(b, s, st));
    let all = outcomes(Tree::Either(Box::new(a), Box::new(b)), s, st);
    assert(all == of + then);
    let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == y;
    if k < of.len() {
        assert(of[k] == y);
    } else {
        assert(then[k - of.len()] == y);
    }
}

pub(super) proof fn lemma_empty_from(s: Text, st: State, y: State)
    requires
        leads(Tree::Empty, s, st, y),
    ensures
        y == st,
{
    assert(outcomes(Tree::Empty, s, st) == seq![st]);
}

/// `$` leads nowhere but at the end of the text.
pub(super) proof fn lemma_end_from(s: Text, st: State, y: State)
    requires
        leads(before(Tree::At(Place::End), Tree::Empty), s, st, y),
    ensures
        y == st,
        st.at == s.len(),
{
    let x = lemma_row_from(Tree::At(Place::End), Tree::Empty, s, st, y);
    lemma_empty_from(s, x, y);
    reveal(is_place);
    assert(outcomes(Tree::At(Place::End), s, st) == if is_place(Place::End, s, st.at as int) {
        seq![st]
    } else {
        Seq::<State>::empty()
    });
}

pub(super) proof fn lemma_class_from(parts: Seq<Part>, s: Text, st: State, y: State)
    requires
        leads(Tree::One(parts, false), s, st, y),
    ensures
        st.at < s.len(),
        takes(parts, false, s[st.at as int]),
        y == moved(st, 1),
{
    let of = outcomes(Tree::One(parts, false), s, st);
    let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == y;
}

pub(super) proof fn lemma_char_from(c: char, s: Text, st: State, y: State)
    requires
        leads(one(c, Case::Exact), s, st, y),
    ensures
        st.at < s.len(),
        s[st.at as int] == c,
        y == moved(st, 1),
{
    lemma_one_taken(c, ' ');
    if let Tree::One(parts, negated) = one(c, Case::Exact) {
        let of = outcomes(one(c, Case::Exact), s, st);
        let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == y;
        assert(st.at < s.len() && takes(parts, negated, s[st.at as int]));
        lemma_one_taken(c, s[st.at as int]);
    }
}

/// A class repeated greedily leads behind as many of its characters as are allowed.
pub(super) proof fn lemma_run_from(
    parts: Seq<Part>,
    least: nat,
    most: Option<nat>,
    later: bool,
    s: Text,
    st: State,
    y: State,
) -> (n: nat)
    requires
        st.at <= s.len(),
        most matches Some(m) ==> least <= m,
        passes(Tree::One(parts, false), s, least, most, false, true, later, st).contains(y),
    ensures
        least <= n,
        most matches Some(m) ==> n <= m,
        y == moved(st, n),
        st.at + n <= s.len(),
        forall|k: int| st.at <= k < st.at + n ==> takes(parts, false, #[trigger] s[k]),
    decreases s.len() - st.at,
{
    let item = Tree::One(parts, false);
    let all = passes(item, s, least, most, false, true, later, st);
    let i = choose|i: int| 0 <= i < all.len() && #[trigger] all[i] == y;
    if most == Some(0nat) {
        assert(all == seq![st]);
        assert(moved(st, 0) == st);
        0
    } else {
        let go = and_go_on(item, s, least, most, false, true, later, st.at);
        let on = each(outcomes(item, s, st), go);
        assert(all == if least > 0 {
            on
        } else {
            on + seq![st]
        });
        if i < on.len() {
            assert(on[i] == y);
            let x = lemma_each_from(outcomes(item, s, st), go, y);
            lemma_class_from(parts, s, st, x);
            assert(go(x) == behind_pass(item, s, least, most, false, true, later, st.at, x));
            let fewer = less(Some(least))->0;
            let m = lemma_run_from(parts, fewer, less(most), true, s, x, y);
            assert(moved(x, m) == moved(st, m + 1));
            assert forall|k: int| st.at <= k < st.at + m + 1 implies takes(
                parts,
                false,
                #[trigger] s[k],
            ) by {
                if k > st.at {
                    assert(x.at <= k < x.at + m);
                }
            }
            m + 1
        } else {
            assert(moved(st, 0) == st);
            0
        }
    }
}

/// `[-+]?` stays, or leads behind a sign.
pub(super) proof fn lemma_sign_from(s: Text, st: State, y: State)
    requires
        st.at <= s.len(),
        leads(maybe_sign(), s, st, y),
    ensures
        y == st || (st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+') && y
            == moved(st, 1)),
{
    lemma_maybe_sign(s, st);
    let of = outcomes(maybe_sign(), s, st);
    let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == y;
}

/// Digits behind a class repeated.
pub(super) proof fn lemma_digits_from(least: nat, most: nat, s: Text, st: State, y: State) -> (n:
    nat)
    requires
        st.at <= s.len(),
        least <= most,
        leads(
            Tree::Repeat(
                Box::new(Tree::One(digit_class(), false)),
                least,
                Some(most),
                How::Greedy,
                true,
            ),
            s,
            st,
            y,
        ),
    ensures
        least <= n <= most,
        y == moved(st, n),
        st.at + n <= s.len(),
        forall|k: int| st.at <= k < st.at + n ==> is_decimal_digit(#[trigger] s[k]),
{
    let n = lemma_run_from(digit_class(), least, Some(most), false, s, st, y);
    assert forall|k: int| st.at <= k < st.at + n implies is_decimal_digit(#[trigger] s[k]) by {
        assert(takes(digit_class(), false, s[k]));
        lemma_takes(s[k]);
    }
    n
}

// ------------------------------------------------------------------ a match is a path
/// Where there are matches, the tree leads somewhere from some place.
proof fn lemma_matches_from(t: Tree, s: Text, groups: nat, at: nat, last: Option<nat>) -> (k: nat)
    requires
        matches_from(Dialect::Kusto, t, s, groups, at, last).len() > 0,
    ensures
        outcomes(t, s, fresh(k, groups)).len() > 0,
        k <= s.len(),
    decreases s.len() + 1 - at,
{
    let d = Dialect::Kusto;
    if at > s.len() {
        0
    } else if from_here(t, s, groups, at, Want::Any) is Some {
        assert(outcomes(t, s, fresh(at, groups)).len() > 0);
        at
    } else {
        lemma_matches_from(t, s, groups, at + 1, last)
    }
}

/// A pattern that is read as `^` and a tree has no match but where the tree leads
/// somewhere from the start of the text.
pub(super) proof fn lemma_only(
    pat: Text,
    rest: Tree,
    kept: Tree,
    met: Met,
    asks: Asks,
    s: Text,
) -> (y: State)
    requires
        asks is Part || asks is First,
        unquoted(Dialect::Kusto, pat, false) == Some(entries(pat)),
        alternatives(Dialect::Kusto, entries(pat), 0, flat(), no_met()) == Some(
            (after_start(rest), entries(pat).len(), met),
        ),
        !met.refers,
        met.names.len() == 0,
        keeping(
            if asks is First {
                Kept::All
            } else {
                Kept::None
            },
            met.names,
            after_start(rest),
        ) == after_start(kept),
        agreed(Dialect::Kusto, after_start(kept)),
        regex_matches(Dialect::Kusto, pat, Seq::empty(), Case::Exact, asks, s) matches Some(all)
            && all.len() > 0,
    ensures
        leads(
            kept,
            s,
            fresh(
                0,
                if asks is First {
                    met.groups
                } else {
                    0
                },
            ),
            y,
        ),
{
    let d = Dialect::Kusto;
    let none = Seq::<char>::empty();
    let groups = if asks is First {
        met.groups
    } else {
        0
    };
    let t = after_start(kept);
    assert(Flags {
        case: Case::Exact,
        dot: none.contains('s'),
        lines: none.contains('m'),
        spaced: none.contains('x'),
        swapped: false,
    } == flat());
    reveal(read_pattern);
    assert(read_pattern(d, pat, none, Case::Exact, asks) matches Some(of) && of.tree == t
        && of.groups == groups);
    reveal(regex_matches);
    assert(matches_from(d, t, s, groups, 0, None).len() > 0);
    let k = lemma_matches_from(t, s, groups, 0, None);
    let st = fresh(k, groups);
    let y = outcomes(t, s, st)[0];
    assert(leads(t, s, st, y));
    let x = lemma_row_from(Tree::At(Place::Start), kept, s, st, y);
    reveal(is_place);
    assert(outcomes(Tree::At(Place::Start), s, st) == if is_place(Place::Start, s, k as int) {
        seq![st]
    } else {
        Seq::<State>::empty()
    });
    assert(k == 0 && x == st);
    y
}

// ------------------------------------------------------------------ `long` and `int`
proof fn lemma_whole_read_text(most: nat, s: Text, st: State, y: State)
    requires
        st.at == 0,
        1 <= most,
        leads(whole_shaped(most), s, st, y),
    ensures
        plain_whole(s, most as int),
{
    let many = Tree::Repeat(
        Box::new(Tree::One(digit_class(), false)),
        1,
        Some(most),
        How::Greedy,
        true,
    );
    let end = before(Tree::At(Place::End), Tree::Empty);
    let x = lemma_row_from(maybe_sign(), before(many, end), s, st, y);
    lemma_sign_from(s, st, x);
    let z = lemma_row_from(many, end, s, x, y);
    let n = lemma_digits_from(1, most, s, x, z);
    lemma_end_from(s, z, y);
    assert(is_decimal_digit(s[x.at as int]));
    let u = without_sign(s);
    assert(u =~= s.skip(x.at as int));
    assert forall|k: int| 0 <= k < u.len() implies is_decimal_digit(#[trigger] u[k]) by {
        assert(u[k] == s[x.at + k]);
    }
}

/// Only a plain `long` has the shape of one, and only a plain `int` that of its own.
pub proof fn lemma_whole_plain(most: nat, asks: Asks, s: Text)
    requires
        most == 18 || most == 9,
        asks is Part || asks is First,
        regex_matches(
            Dialect::Kusto,
            if most == 18 {
                long_shape()
            } else {
                int_shape()
            },
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
    ensures
        plain_whole(s, most as int),
{
    let pat = if most == 18 {
        long_shape()
    } else {
        int_shape()
    };
    let high = if most == 18 {
        seq!['1', '8']
    } else {
        seq!['9']
    };
    reveal_strlit(r"^[-+]?[0-9]{1,18}$");
    reveal_strlit(r"^[-+]?[0-9]{1,9}$");
    assert(pat =~= seq!['^', '[', '-', '+', ']', '?', '[', '0', '-', '9', ']'] + (seq!['{'] + seq![
        '1',
    ] + seq![','] + high + seq!['}']) + seq!['$']);
    assert(seq!['1', '8'].drop_last() =~= seq!['1']);
    assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
    assert(seq!['9'].drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(crate::text::digits_value, 3);
    assert(crate::text::digits_value(seq!['1']) == 1);
    assert(crate::text::digits_value(high) == most);
    let met = no_met();
    lemma_whole_shape_read(pat, high, most);
    lemma_whole_kept(
        if asks is First {
            Kept::All
        } else {
            Kept::None
        },
        most,
    );
    assert(met.names =~= Seq::<(Text, nat)>::empty());
    let y = lemma_only(pat, whole_shaped(most), whole_shaped(most), met, asks, s);
    let st = fresh(
        0,
        if asks is First {
            met.groups
        } else {
            0
        },
    );
    lemma_whole_read_text(most, s, st, y);
}

// ------------------------------------------------------------------ `guid`
/// `-`, its digits, and what stands behind them.
proof fn lemma_hyphen_from(rest: Tree, n: nat, s: Text, st: State, y: State) -> (x: State)
    requires
        st.at <= s.len(),
        leads(hyphen_then(n, rest), s, st, y),
    ensures
        s.len() >= st.at + 1 + n,
        s[st.at as int] == '-',
        forall|k: int| st.at + 1 <= k < st.at + 1 + n ==> is_hex_character(#[trigger] s[k]),
        x == moved(moved(st, 1), n),
        leads(rest, s, x, y),
{
    let hyphen = one('-', Case::Exact);
    let many = Tree::Repeat(Box::new(Tree::One(hex_class(), false)), n, Some(n), How::Greedy, true);
    let a = lemma_row_from(hyphen, before(many, rest), s, st, y);
    lemma_char_from('-', s, st, a);
    let b = lemma_row_from(many, rest, s, a, y);
    lemma_hex_from(n, s, a, b);
    b
}

/// `n` hexadecimal digits and no other count.
proof fn lemma_hex_from(n: nat, s: Text, st: State, y: State)
    requires
        st.at <= s.len(),
        leads(
            Tree::Repeat(Box::new(Tree::One(hex_class(), false)), n, Some(n), How::Greedy, true),
            s,
            st,
            y,
        ),
    ensures
        st.at + n <= s.len(),
        forall|k: int| st.at <= k < st.at + n ==> is_hex_character(#[trigger] s[k]),
        y == moved(st, n),
{
    let m = lemma_run_from(hex_class(), n, Some(n), false, s, st, y);
    assert forall|k: int| st.at <= k < st.at + n implies is_hex_character(#[trigger] s[k]) by {
        assert(takes(hex_class(), false, s[k]));
        lemma_takes(s[k]);
    }
}

/// One pass of the group, and the passes behind it.
proof fn lemma_four_from(
    number: Option<nat>,
    count: nat,
    later: bool,
    s: Text,
    st: State,
    y: State,
) -> (x: State)
    requires
        st.at <= s.len(),
        count > 0,
        passes(
            Tree::Group(number, Box::new(hyphen_then(4, Tree::Empty))),
            s,
            count,
            Some(count),
            false,
            true,
            later,
            st,
        ).contains(y),
    ensures
        st.at + 5 <= s.len(),
        s[st.at as int] == '-',
        forall|k: int| st.at + 1 <= k < st.at + 5 ==> is_hex_character(#[trigger] s[k]),
        x.at == st.at + 5,
        passes(
            Tree::Group(number, Box::new(hyphen_then(4, Tree::Empty))),
            s,
            (count - 1) as nat,
            Some((count - 1) as nat),
            false,
            true,
            true,
            x,
        ).contains(y),
{
    let inner = hyphen_then(4, Tree::Empty);
    let group = Tree::Group(number, Box::new(inner));
    let go = and_go_on(group, s, count, Some(count), false, true, later, st.at);
    assert(passes(group, s, count, Some(count), false, true, later, st) == each(
        outcomes(group, s, st),
        go,
    ));
    let x = lemma_each_from(outcomes(group, s, st), go, y);
    let w = match number {
        Some(n) => {
            let then = and_hold(n, st.at);
            let w = lemma_each_from(outcomes(inner, s, st), then, x);
            assert(then(w) == seq![holding(w, n, st.at)]);
            assert(x == holding(w, n, st.at));
            w
        },
        None => x,
    };
    assert(x.at == w.at);
    let v = lemma_hyphen_from(Tree::Empty, 4, s, st, w);
    lemma_empty_from(s, v, w);
    assert(go(x) == behind_pass(group, s, count, Some(count), false, true, later, st.at, x));
    assert(less(Some(count)) == Some((count - 1) as nat));
    x
}

proof fn lemma_guid_read_text(number: Option<nat>, s: Text, st: State, y: State)
    requires
        st.at == 0,
        leads(guid_shaped(number), s, st, y),
    ensures
        plain_guid(s),
{
    let eight = Tree::Repeat(
        Box::new(Tree::One(hex_class(), false)),
        8,
        Some(8),
        How::Greedy,
        true,
    );
    let end = before(Tree::At(Place::End), Tree::Empty);
    let last = hyphen_then(12, end);
    let a = lemma_row_from(eight, before(thrice(number), last), s, st, y);
    lemma_hex_from(8, s, st, a);
    let e = lemma_row_from(thrice(number), last, s, a, y);
    let four = Tree::Group(number, Box::new(hyphen_then(4, Tree::Empty)));
    assert(outcomes(thrice(number), s, a) == passes(four, s, 3, Some(3nat), false, true, false, a));
    let b = lemma_four_from(number, 3, false, s, a, e);
    let c = lemma_four_from(number, 2, true, s, b, e);
    let g = lemma_four_from(number, 1, true, s, c, e);
    assert(passes(four, s, 0, Some(0nat), false, true, true, g) == seq![g]);
    assert(e == g);
    let z = lemma_hyphen_from(end, 12, s, e, y);
    lemma_end_from(s, z, y);
    assert(s.len() == 36);
    assert forall|k: int| 0 <= k < 36 implies if k == 8 || k == 13 || k == 18 || k == 23 {
        #[trigger] s[k] == '-'
    } else {
        is_hex_character(s[k])
    } by {}
}

/// Only a plain `guid` has the shape of one.
pub proof fn lemma_guid_plain(asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        regex_matches(
            Dialect::Kusto,
            guid_shape(),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
    ensures
        plain_guid(s),
{
    let grouped = one_met(no_met());
    let of = if asks is First {
        Kept::All
    } else {
        Kept::None
    };
    let number = if asks is First {
        Some(1nat)
    } else {
        None
    };
    let names = Seq::<(Text, nat)>::empty();
    assert(grouped.names =~= names);
    assert(kept(of, names, 1) == number);
    lemma_guid_shape_read();
    lemma_guid_kept(of, number);
    let y = lemma_only(
        guid_shape(),
        guid_shaped(Some(1nat)),
        guid_shaped(number),
        grouped,
        asks,
        s,
    );
    let st = fresh(
        0,
        if asks is First {
            grouped.groups
        } else {
            0
        },
    );
    lemma_guid_read_text(number, s, st, y);
}

// ------------------------------------------------------------------ `bool`
/// A word leads behind itself, where it stands.
proof fn lemma_word_from(w: Seq<(char, char)>, s: Text, st: State, y: State)
    requires
        st.at <= s.len(),
        leads(word_row(w), s, st, y),
    ensures
        word_at(s, st.at as int, w),
        y == moved(st, w.len()),
{
    lemma_word_outcomes(w, s, st);
    let of = outcomes(word_row(w), s, st);
    let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == y;
}

/// A text of a word's characters folds to its small letters.
proof fn lemma_unfolded(s: Text, word: Text, w: Seq<(char, char)>)
    requires
        word_at(s, 0, w),
        s.len() == w.len(),
        w.len() == word.len(),
        forall|k: int|
            0 <= k < w.len() ==> 'a' <= #[trigger] word[k] <= 'z' && w[k].1 == word[k]
                && w[k].0 as int == word[k] as int - 32,
    ensures
        fold(Case::Ascii, s) == word,
{
    let folded = fold(Case::Ascii, s);
    assert(folded.len() == s.len());
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] folded[k] == word[k] by {
        assert(folded[k] == crate::text::ascii_lower(s[k]));
        assert('a' <= word[k] <= 'z');
        assert(s[0 + k] == w[k].0 || s[0 + k] == w[k].1);
    }
    assert(folded =~= word);
}

proof fn lemma_bool_read_text(s: Text, st: State, y: State)
    requires
        st.at == 0,
        leads(bool_shaped(), s, st, y),
    ensures
        plain_bool(s),
{
    let end = before(Tree::At(Place::End), Tree::Empty);
    let x = lemma_row_from(bool_either(), end, s, st, y);
    lemma_end_from(s, x, y);
    let others = Tree::Either(Box::new(word_row(false_word())), Box::new(bool_number()));
    lemma_either_from(word_row(true_word()), others, s, st, x);
    if leads(word_row(true_word()), s, st, x) {
        lemma_word_from(true_word(), s, st, x);
        reveal_strlit("true");
        lemma_unfolded(s, "true"@, true_word());
    } else {
        lemma_either_from(word_row(false_word()), bool_number(), s, st, x);
        if leads(word_row(false_word()), s, st, x) {
            lemma_word_from(false_word(), s, st, x);
            reveal_strlit("false");
            lemma_unfolded(s, "false"@, false_word());
        } else {
            lemma_bool_number_text(s, st, x);
        }
    }
}

/// The third alternative, where it ends the text.
proof fn lemma_bool_number_text(s: Text, st: State, y: State)
    requires
        st.at == 0,
        y.at == s.len(),
        leads(bool_number(), s, st, y),
    ensures
        plain_whole(s, 18),
{
    let many = Tree::Repeat(
        Box::new(Tree::One(digit_class(), false)),
        1,
        Some(18nat),
        How::Greedy,
        true,
    );
    let x = lemma_row_from(maybe_sign(), before(many, Tree::Empty), s, st, y);
    lemma_sign_from(s, st, x);
    let z = lemma_row_from(many, Tree::Empty, s, x, y);
    let n = lemma_digits_from(1, 18, s, x, z);
    lemma_empty_from(s, z, y);
    assert(is_decimal_digit(s[x.at as int]));
    let u = without_sign(s);
    assert(u =~= s.skip(x.at as int));
    assert forall|k: int| 0 <= k < u.len() implies is_decimal_digit(#[trigger] u[k]) by {
        assert(u[k] == s[x.at + k]);
    }
}

/// Only a plain `bool` has the shape of one.
pub proof fn lemma_bool_plain(asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        regex_matches(
            Dialect::Kusto,
            bool_shape(),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
    ensures
        plain_bool(s),
{
    let of = if asks is First {
        Kept::All
    } else {
        Kept::None
    };
    assert(no_met().names =~= Seq::<(Text, nat)>::empty());
    lemma_bool_shape_read();
    lemma_bool_kept(of);
    let y = lemma_only(bool_shape(), bool_shaped(), bool_shaped(), no_met(), asks, s);
    lemma_bool_read_text(s, fresh(0, 0), y);
}

/// Only a plain `real` has the shape of one.
pub proof fn lemma_real_plain(asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        regex_matches(
            Dialect::Kusto,
            real_shape(),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
    ensures
        plain_real(s),
{
    let of = if asks is First {
        Kept::All
    } else {
        Kept::None
    };
    let first = if asks is First {
        Some(1nat)
    } else {
        None
    };
    let second = if asks is First {
        Some(2nat)
    } else {
        None
    };
    let third = if asks is First {
        Some(3nat)
    } else {
        None
    };
    let met = met_all();
    assert(met.names =~= Seq::<(Text, nat)>::empty());
    assert(!met.refers);
    assert(met.groups == 3);
    super::shapes_real::lemma_real_text();
    super::shapes_real::lemma_real_read();
    super::shapes_real::lemma_real_kept(of, first, second, third);
    let y = lemma_only(
        real_shape(),
        real_shaped(Some(1nat), Some(2nat), Some(3nat)),
        real_shaped(first, second, third),
        met,
        asks,
        s,
    );
    let st = fresh(
        0,
        if asks is First {
            met.groups
        } else {
            0
        },
    );
    lemma_real_read_text(first, second, third, s, st, y);
}

} // verus!
