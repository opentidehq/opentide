//! The shapes that say a captured value is certain, `^…$`: the texts that the lowering of
//! KQL's `parse` tests a capture with, which values are plain, and that each plain value
//! has its shape. The way back is in
//! `shapes_plain`. The proof for `real` is in
//! `shapes_real`.
// The module above allows this for its own enums.
#![cfg_attr(verus_keep_ghost, warn(missing_docs))]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::shapes_real::*;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::perl::{digits_here, plain};
#[cfg(verus_keep_ghost)]
use crate::text::fold;

verus! {

// ------------------------------------------------------------------ the texts
/// The shape of a certain `long`.
pub open spec fn long_shape() -> Text {
    r"^[-+]?[0-9]{1,18}$"@
}

/// The shape of a certain `int`.
pub open spec fn int_shape() -> Text {
    r"^[-+]?[0-9]{1,9}$"@
}

/// The shape of a certain `guid`.
pub open spec fn guid_shape() -> Text {
    r"^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$"@
}

/// The shape of a certain `real`.
pub open spec fn real_shape() -> Text {
    r"^[-+]?([0-9]{1,15}|[0-9]{0,15}\.[0-9]{1,15})([eE]([-+][0-9]{1,2}|[0-9]{2}))?$"@
}

/// The shape of a certain `bool`.
pub open spec fn bool_shape() -> Text {
    r"^(?:[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?[0-9]{1,18})$"@
}

// ------------------------------------------------------------------ the plain values
/// A digit from `0` to `9`.
pub open spec fn is_decimal_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

/// Digits, one at least.
pub open spec fn digit_run(t: Text) -> bool {
    t.len() > 0 && forall|k: int| 0 <= k < t.len() ==> is_decimal_digit(#[trigger] t[k])
}

/// The text after its leading `+` or `-`, if it has one.
pub open spec fn without_sign(t: Text) -> Text {
    if t.len() > 0 && (t[0] == '+' || t[0] == '-') {
        t.skip(1)
    } else {
        t
    }
}

/// Optional sign, then 1 to `most` digits.
pub open spec fn plain_whole(t: Text, most: int) -> bool {
    digit_run(without_sign(t)) && without_sign(t).len() <= most
}

/// 1 to 15 digits, or 0 to 15, a `.` and 1 to 15.
pub open spec fn plain_mantissa(t: Text) -> bool {
    (digit_run(t) && t.len() <= 15) || exists|d: int|
        0 <= d <= 15 && d < t.len() && #[trigger] t[d] == '.' && (forall|k: int|
            0 <= k < d ==> is_decimal_digit(#[trigger] t[k])) && digit_run(t.skip(d + 1)) && t.len()
            - d - 1 <= 15
}

/// `e` or `E`, then a sign and 1 or 2 digits, or 2 digits.
pub open spec fn plain_exponent(t: Text) -> bool {
    &&& t.len() >= 3 && t.len() <= 4
    &&& t[0] == 'e' || t[0] == 'E'
    &&& if t[1] == '+' || t[1] == '-' {
        digit_run(t.skip(2))
    } else {
        t.len() == 3 && digit_run(t.skip(1))
    }
}

/// Optional sign, a mantissa, then optionally an exponent.
pub open spec fn plain_real(t: Text) -> bool {
    let u = without_sign(t);
    plain_mantissa(u) || exists|at: int|
        0 <= at <= u.len() && plain_mantissa(#[trigger] u.take(at)) && plain_exponent(u.skip(at))
}

/// `true` or `false` in any ASCII case, or an optional sign and 1 to 18 digits.
pub open spec fn plain_bool(t: Text) -> bool {
    fold(Case::Ascii, t) == "true"@ || fold(Case::Ascii, t) == "false"@ || plain_whole(t, 18)
}

/// A digit, or a letter from `a` to `f` in either case.
pub open spec fn is_hex_character(c: char) -> bool {
    is_decimal_digit(c) || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
}

/// 32 hex characters, or those with a `-` after the 8th, 12th, 16th and 20th.
pub open spec fn guid_bare(t: Text) -> bool {
    ||| t.len() == 32 && forall|k: int| 0 <= k < 32 ==> is_hex_character(#[trigger] t[k])
    ||| t.len() == 36 && forall|k: int|
        0 <= k < 36 ==> if k == 8 || k == 13 || k == 18 || k == 23 {
            #[trigger] t[k] == '-'
        } else {
            is_hex_character(t[k])
        }
}

/// A certain `guid` is a bare one with its hyphens.
pub open spec fn plain_guid(t: Text) -> bool {
    t.len() == 36 && guid_bare(t)
}

// ------------------------------------------------------------------ paths
/// Whether a tree leads from a state to another.
pub(super) open spec fn leads(t: Tree, s: Text, st: State, x: State) -> bool {
    outcomes(t, s, st).contains(x)
}

pub(super) proof fn lemma_each_has(
    of: Seq<State>,
    then: spec_fn(State) -> Seq<State>,
    x: State,
    y: State,
)
    requires
        of.contains(x),
        then(x).contains(y),
    ensures
        each(of, then).contains(y),
    decreases of.len(),
{
    let head = of[0];
    let rest = of.skip(1);
    assert(of =~= seq![head] + rest);
    lemma_each_joined(seq![head], rest, then);
    lemma_each_one(head, then);
    let i = choose|i: int| 0 <= i < of.len() && #[trigger] of[i] == x;
    if i == 0 {
        let k = choose|k: int| 0 <= k < then(x).len() && #[trigger] then(x)[k] == y;
        assert(each(of, then)[k] == y);
    } else {
        assert(rest[i - 1] == x);
        lemma_each_has(rest, then, x, y);
        let k = choose|k: int|
            0 <= k < each(rest, then).len() && #[trigger] each(rest, then)[k] == y;
        assert(each(of, then)[then(head).len() + k] == y);
    }
}

pub(super) proof fn lemma_leads_row(a: Tree, b: Tree, s: Text, st: State, x: State, y: State)
    requires
        leads(a, s, st, x),
        leads(b, s, x, y),
    ensures
        leads(before(a, b), s, st, y),
{
    lemma_each_has(outcomes(a, s, st), and_then(b, s), x, y);
}

pub(super) proof fn lemma_leads_empty(s: Text, st: State)
    ensures
        leads(Tree::Empty, s, st, st),
{
    assert(outcomes(Tree::Empty, s, st)[0] == st);
}

/// The start and the end of the text.
pub(super) proof fn lemma_leads_place(of: Place, s: Text, st: State)
    requires
        of == Place::Start && st.at == 0 || of == Place::End && st.at == s.len(),
    ensures
        leads(Tree::At(of), s, st, st),
{
    reveal(is_place);
    assert(outcomes(Tree::At(of), s, st)[0] == st);
}

/// A class repeated greedily can stop behind any count of its characters that is allowed.
pub(super) proof fn lemma_leads_run(
    parts: Seq<Part>,
    least: nat,
    most: Option<nat>,
    later: bool,
    s: Text,
    st: State,
    n: nat,
)
    requires
        least <= n,
        most matches Some(m) ==> n <= m,
        st.at + n <= s.len(),
        forall|k: int| st.at <= k < st.at + n ==> takes(parts, false, #[trigger] s[k]),
    ensures
        passes(Tree::One(parts, false), s, least, most, false, true, later, st).contains(
            moved(st, n),
        ),
    decreases n,
{
    let item = Tree::One(parts, false);
    let all = passes(item, s, least, most, false, true, later, st);
    let go = and_go_on(item, s, least, most, false, true, later, st.at);
    if most == Some(0nat) {
        assert(moved(st, n) == st);
        assert(all[0] == st);
    } else if n == 0 {
        assert(moved(st, n) == st);
        assert(all == each(outcomes(item, s, st), go) + seq![st]);
        assert(all[all.len() - 1] == st);
    } else {
        let x = moved(st, 1);
        assert(takes(parts, false, s[st.at as int]));
        assert(outcomes(item, s, st) =~= seq![x]);
        assert(outcomes(item, s, st)[0] == x);
        let fewer = less(Some(least))->0;
        lemma_leads_run(parts, fewer, less(most), true, s, x, (n - 1) as nat);
        assert(moved(x, (n - 1) as nat) == moved(st, n));
        assert(go(x) == behind_pass(item, s, least, most, false, true, later, st.at, x));
        lemma_each_has(outcomes(item, s, st), go, x, moved(st, n));
        let on = each(outcomes(item, s, st), go);
        let k = choose|k: int| 0 <= k < on.len() && #[trigger] on[k] == moved(st, n);
        assert(all[k] == moved(st, n));
    }
}

/// `[-+]?` leads behind the sign where one stands, and else stays.
pub(super) proof fn lemma_leads_sign(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        leads(
            maybe_sign(),
            s,
            st,
            if st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+') {
                moved(st, 1)
            } else {
                st
            },
        ),
{
    lemma_maybe_sign(s, st);
    let of = outcomes(maybe_sign(), s, st);
    assert(of[0] == if st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+') {
        moved(st, 1)
    } else {
        st
    });
}

// ------------------------------------------------------------------ a shape matches
/// A pattern that is read as `^` and a tree that leads somewhere in a text has a match.
pub(super) proof fn lemma_found(
    pat: Text,
    rest: Tree,
    kept: Tree,
    met: Met,
    asks: Asks,
    s: Text,
    y: State,
)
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
    ensures
        regex_matches(Dialect::Kusto, pat, Seq::empty(), Case::Exact, asks, s) matches Some(all)
            && all.len() > 0,
{
    let d = Dialect::Kusto;
    let none = Seq::<char>::empty();
    let groups = if asks is First {
        met.groups
    } else {
        0
    };
    let st = fresh(0, groups);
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
    lemma_leads_place(Place::Start, s, st);
    lemma_leads_row(Tree::At(Place::Start), kept, s, st, st, y);
    assert(from_here(t, s, groups, 0, Want::Any) is Some) by {
        let of = outcomes(t, s, st);
        assert(of.len() > 0);
        assert(first_of(of, Want::Any) == Some(of[0]));
    }
    reveal(regex_matches);
    assert(matches_from(d, t, s, groups, 0, None).len() > 0);
}

// ------------------------------------------------------------------ the reader
/// The flags of a pattern that says none.
pub(super) open spec fn flat() -> Flags {
    Flags { dot: false, ..all_lines() }
}

/// The characters of a text that stands at a place.
proof fn lemma_chars(p: Quoted, i: nat, t: Text)
    requires
        stands_in(p, i, t),
    ensures
        forall|k: int| 0 <= k < t.len() ==> at(p, i + k as nat) == Some(#[trigger] t[k]),
{
    assert forall|k: int| 0 <= k < t.len() implies at(p, i + k as nat) == Some(#[trigger] t[k]) by {
        assert(p[i + k] == (t[k], false));
    }
}

/// An item, its repetition, and the row behind them.
pub(super) proof fn lemma_step(
    p: Quoted,
    i: nat,
    j: nat,
    k: nat,
    met: Met,
    within: Met,
    first: bool,
    t: Tree,
    u: Tree,
    rest: Tree,
    end: nat,
    after: Met,
)
    requires
        i < j <= k <= p.len(),
        at(p, i) != Some('|'),
        at(p, i) != Some(')'),
        !starts_flags(p, i),
        part(Dialect::Kusto, p, i, flat(), met) == Some((t, j, within)),
        repeated(Dialect::Kusto, p, j, flat(), t) == Some((u, k)),
        row(Dialect::Kusto, p, k, flat(), within, false) == Some((rest, end, flat(), after)),
    ensures
        row(Dialect::Kusto, p, i, flat(), met, first) == Some(
            (before(u, rest), end, flat(), after),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    row_is(d, p, i, f, met, first);
    assert(passed(d, p, i, f) == Some(i));
    then_is(d, p, j, f, within, t);
}

/// `^` in front of all: a row is read as the alternatives.
pub(super) proof fn lemma_start(p: Quoted, rest: Tree, met: Met)
    requires
        p.len() > 1,
        p[0int] == ('^', false),
        at(p, 1) == Some('[') || at(p, 1) == Some('('),
        row(Dialect::Kusto, p, 1, flat(), no_met(), false) == Some((rest, p.len(), flat(), met)),
    ensures
        alternatives(Dialect::Kusto, p, 0, flat(), no_met()) == Some(
            (after_start(rest), p.len(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let none = no_met();
    let start = Tree::At(Place::Start);
    row_is(d, p, 0, f, none, true);
    assert(passed(d, p, 0, f) == Some(0nat));
    assert(!starts_flags(p, 0));
    part_is(d, p, 0, f, none);
    assert(part(d, p, 0, f, none) == Some((start, 1nat, none)));
    then_is(d, p, 1, f, none, start);
    assert(passed(d, p, 1, f) == Some(1nat));
    assert(sign(p, 1) is None);
    alternatives_is(d, p, 0, f, none);
}

/// How many digits stand where a text of digits does, and no digit behind it.
proof fn lemma_digits_here(p: Quoted, i: nat, t: Text)
    requires
        stands_in(p, i, t),
        forall|k: int| 0 <= k < t.len() ==> is_decimal_digit(#[trigger] t[k]),
        at(p, i + t.len()) matches Some(c) && !is_decimal_digit(c),
    ensures
        digits_here(p, i) == t.len(),
    decreases t.len(),
{
    if t.len() > 0 {
        assert(p[i + 0int] == (t[0], false));
        assert(is_decimal_digit(t[0]));
        assert forall|k: int| 0 <= k < t.skip(1).len() implies p[i + 1int + k] == (#[trigger]
            t.skip(1)[k],
            false,
        ) by {
            assert(p[i + (k + 1)] == (t[k + 1], false));
        }
        assert forall|k: int| 0 <= k < t.skip(1).len() implies is_decimal_digit(
            #[trigger] t.skip(1)[k],
        ) by {
            assert(is_decimal_digit(t[k + 1]));
        }
        lemma_digits_here(p, i + 1, t.skip(1));
    }
}

/// `{least,most}`.
pub(super) proof fn lemma_counts(p: Quoted, i: nat, low: Text, high: Text)
    requires
        low.len() > 0,
        high.len() > 0,
        forall|k: int| 0 <= k < low.len() ==> is_decimal_digit(#[trigger] low[k]),
        forall|k: int| 0 <= k < high.len() ==> is_decimal_digit(#[trigger] high[k]),
        stands_in(p, i, seq!['{'] + low + seq![','] + high + seq!['}']),
    ensures
        sign(p, i) == Some(
            (
                crate::text::digits_value(low),
                Some(crate::text::digits_value(high)),
                true,
                i + low.len() + high.len() + 3,
            ),
        ),
{
    let open = seq!['{'];
    let comma = seq![','];
    let close = seq!['}'];
    lemma_stands(p, i, open + low + comma + high, close);
    lemma_stands(p, i, open + low + comma, high);
    lemma_stands(p, i, open + low, comma);
    lemma_stands(p, i, open, low);
    let first = i + 1 + low.len();
    let second = first + 1 + high.len();
    assert(p[i + 0int] == (open[0], false));
    assert(p[first + 0int] == (comma[0], false));
    assert(p[second + 0int] == (close[0], false));
    lemma_digits_here(p, i + 1, low);
    lemma_digits_here(p, first + 1, high);
    assert(plain(p, i + 1, first as nat) =~= low) by {
        assert forall|k: int| 0 <= k < low.len() implies plain(p, i + 1, first as nat)[k]
            == low[k] by {
            assert(p[i + 1int + k] == (low[k], false));
        }
    }
    assert(plain(p, first + 1, second as nat) =~= high) by {
        assert forall|k: int| 0 <= k < high.len() implies plain(p, first + 1, second as nat)[k]
            == high[k] by {
            assert(p[first + 1int + k] == (high[k], false));
        }
    }
}

/// An item that counts repeat, with nothing behind them that repeats.
pub(super) proof fn lemma_counted(p: Quoted, j: nat, t: Tree, least: nat, most: nat, k: nat)
    requires
        j < k <= p.len(),
        at(p, j) == Some('{'),
        sign(p, j) == Some((least, Some(most), true, k)),
        least <= most <= 1000,
        k == p.len() || at(p, k) == Some('|') || at(p, k) == Some('$') || at(p, k) == Some('(')
            || at(p, k) == Some(')') || at(p, k) == Some('[') || at(p, k) == Some('-') || at(p, k)
            == Some('\\'),
    ensures
        repeated(Dialect::Kusto, p, j, flat(), t) == Some(
            (Tree::Repeat(Box::new(t), least, Some(most), How::Greedy, true), k),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    assert(passed(d, p, j, f) == Some(j));
    assert(passed(d, p, k, f) == Some(k));
    assert(!doubtful_brace(p, k));
}

/// The end of a pattern, and `$` in front of it.
pub(super) proof fn lemma_last(p: Quoted, i: nat, met: Met)
    requires
        p.len() == i + 1,
        p[i + 0int] == ('$', false),
    ensures
        row(Dialect::Kusto, p, i, flat(), met, false) == Some(
            (before(Tree::At(Place::End), Tree::Empty), p.len(), flat(), met),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let t = Tree::At(Place::End);
    row_is(d, p, i + 1, f, met, false);
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(part(d, p, i, f, met) == Some((t, i + 1, met)));
    assert(sign(p, i + 1) is None);
    assert(repeated(d, p, i + 1, f, t) == Some((t, i + 1)));
    lemma_step(p, i, i + 1, i + 1, met, met, false, t, t, Tree::Empty, p.len(), met);
}

/// A text without a `\` is read as it stands.
pub(super) proof fn lemma_plain_text(t: Text)
    requires
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] != '\\',
    ensures
        unquoted(Dialect::Kusto, t, false) == Some(entries(t)),
{
    let d = Dialect::Kusto;
    let none = Seq::<char>::empty();
    assert(entries(none) =~= Seq::empty());
    assert(unquoted(d, none, false) == Some(entries(none)));
    lemma_unquoted_head(d, t, none);
    assert(t + none =~= t);
    assert(entries(t) + entries(none) =~= entries(t));
}

// ------------------------------------------------------------------ `long` and `int`
/// `[-+]?[0-9]{1,most}$`.
pub(super) open spec fn whole_shaped(most: nat) -> Tree {
    before(
        maybe_sign(),
        before(
            Tree::Repeat(
                Box::new(Tree::One(digit_class(), false)),
                1,
                Some(most),
                How::Greedy,
                true,
            ),
            before(Tree::At(Place::End), Tree::Empty),
        ),
    )
}

/// Engines agree on that tree, and no group of it goes.
pub(super) proof fn lemma_whole_kept(of: Kept, most: nat)
    requires
        1 <= most <= 1000,
    ensures
        agreed(Dialect::Kusto, after_start(whole_shaped(most))),
        keeping(of, Seq::empty(), after_start(whole_shaped(most))) == after_start(
            whole_shaped(most),
        ),
{
    let d = Dialect::Kusto;
    let names = Seq::<(Text, nat)>::empty();
    let digit = Tree::One(digit_class(), false);
    let at_end = Tree::At(Place::End);
    let at_start = Tree::At(Place::Start);
    assert(agreed(d, at_end) && keeping(of, names, at_end) == at_end);
    assert(agreed(d, at_start) && keeping(of, names, at_start) == at_start);
    assert(agreed(d, Tree::Empty) && keeping(of, names, Tree::Empty) == Tree::Empty);
    lemma_kept_class(Tree::One(sign_class(), false), of, 0, Some(1), How::Greedy);
    lemma_kept_class(digit, of, 1, Some(most), How::Greedy);
    let end = before(at_end, Tree::Empty);
    assert(agreed(d, end) && keeping(of, names, end) == end);
    let many = Tree::Repeat(Box::new(digit), 1, Some(most), How::Greedy, true);
    let second = before(many, end);
    assert(agreed(d, second) && keeping(of, names, second) == second);
    let whole = whole_shaped(most);
    assert(agreed(d, whole) && keeping(of, names, whole) == whole);
}

/// Such a pattern is read as that tree.
pub(super) proof fn lemma_whole_shape_read(pat: Text, high: Text, most: nat)
    requires
        pat == seq!['^', '[', '-', '+', ']', '?', '[', '0', '-', '9', ']'] + (seq!['{'] + seq!['1']
            + seq![','] + high + seq!['}']) + seq!['$'],
        high.len() > 0,
        forall|k: int| 0 <= k < high.len() ==> is_decimal_digit(#[trigger] high[k]),
        crate::text::digits_value(high) == most,
        1 <= most <= 1000,
    ensures
        unquoted(Dialect::Kusto, pat, false) == Some(entries(pat)),
        alternatives(Dialect::Kusto, entries(pat), 0, flat(), no_met()) == Some(
            (after_start(whole_shaped(most)), entries(pat).len(), no_met()),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let met = no_met();
    let p = entries(pat);
    let head = seq!['^', '[', '-', '+', ']', '?', '[', '0', '-', '9', ']'];
    let count = seq!['{'] + seq!['1'] + seq![','] + high + seq!['}'];
    let h = high.len();
    assert(count.len() == h + 4);
    assert(p.len() == h + 16);
    assert(stands_in(p, 0, pat));
    lemma_stands(p, 0, head + count, seq!['$']);
    lemma_stands(p, 0, head, count);
    assert forall|k: int| 0 <= k < 11 implies p[k] == (#[trigger] head[k], false) by {
        assert(p[0int + k] == (head[k], false));
    }
    assert(p[0int] == (head[0], false));
    assert(p[1int] == (head[1], false));
    assert(p[2int] == (head[2], false));
    assert(p[3int] == (head[3], false));
    assert(p[4int] == (head[4], false));
    assert(p[5int] == (head[5], false));
    assert(p[6int] == (head[6], false));
    assert(p[7int] == (head[7], false));
    assert(p[8int] == (head[8], false));
    assert(p[9int] == (head[9], false));
    assert(p[10int] == (head[10], false));
    assert(p[11int + 0int] == (count[0], false));
    assert(p[h + 15int] == (seq!['$'][0], false)) by {
        assert(p[0int + (head + count).len() + 0int] == (seq!['$'][0], false));
    }
    // The reader, from the end.
    let end = before(Tree::At(Place::End), Tree::Empty);
    lemma_last(p, h + 15, met);
    let digit = Tree::One(digit_class(), false);
    let many = Tree::Repeat(Box::new(digit), 1, Some(most), How::Greedy, true);
    lemma_digit_class_read(p, 6, met, f);
    let one_text = seq!['1'];
    assert(one_text.drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(crate::text::digits_value, 2);
    assert(crate::text::digits_value(one_text) == 1);
    lemma_counts(p, 11, one_text, high);
    lemma_counted(p, 11, digit, 1, most, h + 15);
    let second = before(many, end);
    lemma_step(p, 6, 11, h + 15, met, met, false, digit, many, end, p.len(), met);
    assert(stands_in(p, 1, sign_text())) by {
        assert forall|k: int| 0 <= k < 5 implies p[1int + k] == (#[trigger]
            sign_text()[k],
            false,
        ) by {
            assert(p[1int + k] == (head[1 + k], false));
        }
    }
    lemma_sign_part(p, 1, met, f);
    let sign_one = Tree::One(sign_class(), false);
    lemma_step(p, 1, 5, 6, met, met, false, sign_one, maybe_sign(), second, p.len(), met);
    lemma_start(p, whole_shaped(most), met);
    assert forall|k: int| 0 <= k < pat.len() implies pat[k] != '\\' by {
        if k >= 15 && k < h + 14 {
            assert(pat[k] == high[k - 14]) by {
                assert(pat[k] == count[k - 11]);
            }
            assert(is_decimal_digit(high[k - 14]));
        }
    }
    lemma_plain_text(pat);
}

proof fn lemma_whole_found(pat: Text, high: Text, most: nat, asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        pat == seq!['^', '[', '-', '+', ']', '?', '[', '0', '-', '9', ']'] + (seq!['{'] + seq!['1']
            + seq![','] + high + seq!['}']) + seq!['$'],
        high.len() > 0,
        forall|k: int| 0 <= k < high.len() ==> is_decimal_digit(#[trigger] high[k]),
        crate::text::digits_value(high) == most,
        1 <= most <= 1000,
        plain_whole(s, most as int),
    ensures
        regex_matches(Dialect::Kusto, pat, Seq::empty(), Case::Exact, asks, s) matches Some(all)
            && all.len() > 0,
{
    let d = Dialect::Kusto;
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
    let at_end = Tree::At(Place::End);
    let end = before(at_end, Tree::Empty);
    let many = Tree::Repeat(
        Box::new(Tree::One(digit_class(), false)),
        1,
        Some(most),
        How::Greedy,
        true,
    );
    let digit = Tree::One(digit_class(), false);
    let second = before(many, end);
    // The path: the sign, the digits, the end.
    let st = fresh(
        0,
        if asks is First {
            met.groups
        } else {
            0
        },
    );
    let n = (s.len() - without_sign(s).len()) as nat;
    let x = moved(st, n);
    let y = moved(x, without_sign(s).len());
    assert(without_sign(s) =~= s.skip(n as int));
    assert(is_decimal_digit(without_sign(s)[0]));
    lemma_leads_sign(s, st);
    assert(moved(st, 0) == st);
    assert forall|k: int| x.at <= k < y.at implies takes(digit_class(), false, #[trigger] s[k]) by {
        assert(without_sign(s)[k - n] == s[k]);
        assert(is_decimal_digit(without_sign(s)[k - n]));
        lemma_takes(s[k]);
    }
    lemma_leads_run(digit_class(), 1, Some(most), false, s, x, without_sign(s).len());
    assert(leads(many, s, x, y));
    lemma_leads_place(Place::End, s, y);
    lemma_leads_empty(s, y);
    lemma_leads_row(at_end, Tree::Empty, s, y, y, y);
    lemma_leads_row(many, end, s, x, y, y);
    lemma_leads_row(maybe_sign(), second, s, st, x, y);
    lemma_found(pat, whole_shaped(most), whole_shaped(most), met, asks, s, y);
}

/// A plain `long` has the shape of one, and a plain `int` that of its own.
pub proof fn lemma_whole_matches(most: nat, asks: Asks, s: Text)
    requires
        most == 18 || most == 9,
        asks is Part || asks is First,
        plain_whole(s, most as int),
    ensures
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
    lemma_whole_found(pat, high, most, asks, s);
}

// ------------------------------------------------------------------ `guid`
/// `-` and `n` hexadecimal digits, and what stands behind them.
pub(super) open spec fn hyphen_then(n: nat, rest: Tree) -> Tree {
    before(
        one('-', Case::Exact),
        before(
            Tree::Repeat(Box::new(Tree::One(hex_class(), false)), n, Some(n), How::Greedy, true),
            rest,
        ),
    )
}

/// `(-[0-9a-fA-F]{4}){3}`.
pub(super) open spec fn thrice(number: Option<nat>) -> Tree {
    Tree::Repeat(
        Box::new(Tree::Group(number, Box::new(hyphen_then(4, Tree::Empty)))),
        3,
        Some(3),
        How::Greedy,
        true,
    )
}

pub(super) open spec fn guid_shaped(number: Option<nat>) -> Tree {
    before(
        Tree::Repeat(Box::new(Tree::One(hex_class(), false)), 8, Some(8), How::Greedy, true),
        before(thrice(number), hyphen_then(12, before(Tree::At(Place::End), Tree::Empty))),
    )
}

/// `n` hexadecimal digits and no other count.
proof fn lemma_leads_hex(s: Text, st: State, n: nat)
    requires
        st.at + n <= s.len(),
        forall|k: int| st.at <= k < st.at + n ==> is_hex_character(#[trigger] s[k]),
    ensures
        leads(
            Tree::Repeat(Box::new(Tree::One(hex_class(), false)), n, Some(n), How::Greedy, true),
            s,
            st,
            moved(st, n),
        ),
{
    assert forall|k: int| st.at <= k < st.at + n implies takes(
        hex_class(),
        false,
        #[trigger] s[k],
    ) by {
        assert(is_hex_character(s[k]));
        lemma_takes(s[k]);
    }
    lemma_leads_run(hex_class(), n, Some(n), false, s, st, n);
}

/// `-`, its digits, and what stands behind them.
proof fn lemma_leads_hyphen(rest: Tree, n: nat, s: Text, st: State, y: State)
    requires
        st.at + 1 + n <= s.len(),
        s[st.at as int] == '-',
        forall|k: int| st.at + 1 <= k < st.at + 1 + n ==> is_hex_character(#[trigger] s[k]),
        leads(rest, s, moved(moved(st, 1), n), y),
    ensures
        leads(hyphen_then(n, rest), s, st, y),
{
    let x = moved(st, 1);
    let hyphen = one('-', Case::Exact);
    let many = Tree::Repeat(Box::new(Tree::One(hex_class(), false)), n, Some(n), How::Greedy, true);
    lemma_one_taken('-', s[st.at as int]);
    assert(outcomes(hyphen, s, st) =~= seq![x]);
    assert(outcomes(hyphen, s, st)[0] == x);
    lemma_leads_hex(s, x, n);
    lemma_leads_row(many, rest, s, x, moved(x, n), y);
    lemma_leads_row(hyphen, before(many, rest), s, st, x, y);
}

/// A pass of a repetition and the passes behind it.
proof fn lemma_leads_pass(a: Tree, least: nat, later: bool, s: Text, st: State, x: State, y: State)
    requires
        least > 0,
        leads(a, s, st, x),
        st.at < x.at <= s.len(),
        passes(a, s, (least - 1) as nat, Some((least - 1) as nat), false, true, true, x).contains(
            y,
        ),
    ensures
        passes(a, s, least, Some(least), false, true, later, st).contains(y),
{
    let go = and_go_on(a, s, least, Some(least), false, true, later, st.at);
    assert(less(Some(least)) == Some((least - 1) as nat));
    assert(go(x) == behind_pass(a, s, least, Some(least), false, true, later, st.at, x));
    lemma_each_has(outcomes(a, s, st), go, x, y);
}

/// One `-` and four hexadecimal digits as a group.
proof fn lemma_leads_four(number: Option<nat>, s: Text, st: State) -> (y: State)
    requires
        st.at + 5 <= s.len(),
        s[st.at as int] == '-',
        forall|k: int| st.at + 1 <= k < st.at + 5 ==> is_hex_character(#[trigger] s[k]),
    ensures
        leads(Tree::Group(number, Box::new(hyphen_then(4, Tree::Empty))), s, st, y),
        y.at == st.at + 5,
{
    let x = moved(moved(st, 1), 4);
    let inner = hyphen_then(4, Tree::Empty);
    lemma_leads_empty(s, x);
    lemma_leads_hyphen(Tree::Empty, 4, s, st, x);
    match number {
        Some(n) => {
            let then = and_hold(n, st.at);
            let y = holding(x, n, st.at);
            assert(then(x) == seq![y]);
            assert(then(x)[0] == y);
            lemma_each_has(outcomes(inner, s, st), then, x, y);
            y
        },
        None => x,
    }
}

proof fn lemma_guid_path(number: Option<nat>, s: Text, st: State) -> (y: State)
    requires
        st.at == 0,
        plain_guid(s),
    ensures
        leads(guid_shaped(number), s, st, y),
{
    assert forall|k: int|
        0 <= k < 36 && k != 8 && k != 13 && k != 18 && k != 23 implies is_hex_character(
        #[trigger] s[k],
    ) by {}
    assert(s[8] == '-' && s[13] == '-' && s[18] == '-' && s[23] == '-');
    let four = Tree::Group(number, Box::new(hyphen_then(4, Tree::Empty)));
    let a = moved(st, 8);
    lemma_leads_hex(s, st, 8);
    let b = lemma_leads_four(number, s, a);
    let c = lemma_leads_four(number, s, b);
    let e = lemma_leads_four(number, s, c);
    assert(passes(four, s, 0, Some(0nat), false, true, true, e)[0] == e);
    lemma_leads_pass(four, 1, true, s, c, e, e);
    lemma_leads_pass(four, 2, true, s, b, c, e);
    lemma_leads_pass(four, 3, false, s, a, b, e);
    assert(leads(thrice(number), s, a, e));
    let y = moved(moved(e, 1), 12);
    let at_end = Tree::At(Place::End);
    let end = before(at_end, Tree::Empty);
    lemma_leads_place(Place::End, s, y);
    lemma_leads_empty(s, y);
    lemma_leads_row(at_end, Tree::Empty, s, y, y, y);
    lemma_leads_hyphen(end, 12, s, e, y);
    lemma_leads_row(thrice(number), hyphen_then(12, end), s, a, e, y);
    let eight = Tree::Repeat(
        Box::new(Tree::One(hex_class(), false)),
        8,
        Some(8),
        How::Greedy,
        true,
    );
    lemma_leads_row(eight, before(thrice(number), hyphen_then(12, end)), s, st, a, y);
    y
}

/// `{n}`.
pub(super) proof fn lemma_count(p: Quoted, i: nat, count: Text)
    requires
        count.len() > 0,
        forall|k: int| 0 <= k < count.len() ==> is_decimal_digit(#[trigger] count[k]),
        stands_in(p, i, seq!['{'] + count + seq!['}']),
    ensures
        sign(p, i) == Some(
            (
                crate::text::digits_value(count),
                Some(crate::text::digits_value(count)),
                true,
                i + count.len() + 2,
            ),
        ),
{
    let open = seq!['{'];
    let close = seq!['}'];
    lemma_stands(p, i, open + count, close);
    lemma_stands(p, i, open, count);
    let first = i + 1 + count.len();
    assert(p[i + 0int] == (open[0], false));
    assert(p[first + 0int] == (close[0], false));
    lemma_digits_here(p, i + 1, count);
    assert(plain(p, i + 1, first as nat) =~= count) by {
        assert forall|k: int| 0 <= k < count.len() implies plain(p, i + 1, first as nat)[k]
            == count[k] by {
            assert(p[i + 1int + k] == (count[k], false));
        }
    }
}

spec fn hex_class_text() -> Text {
    seq!['[', '0', '-', '9', 'a', '-', 'f', 'A', '-', 'F', ']']
}

/// A class of hexadecimal digits and its `{n}`, the row behind them.
proof fn lemma_hex_step(
    p: Quoted,
    i: nat,
    count: Text,
    n: nat,
    met: Met,
    first: bool,
    rest: Tree,
    end: nat,
    after: Met,
)
    requires
        count.len() > 0,
        forall|k: int| 0 <= k < count.len() ==> is_decimal_digit(#[trigger] count[k]),
        crate::text::digits_value(count) == n,
        n <= 1000,
        stands_in(p, i, hex_class_text() + (seq!['{'] + count + seq!['}'])),
        i + count.len() + 13 < p.len(),
        p[i + count.len() + 13int] == ('$', false) || p[i + count.len() + 13int] == ('(', false)
            || p[i + count.len() + 13int] == (')', false),
        row(Dialect::Kusto, p, i + count.len() + 13, flat(), met, false) == Some(
            (rest, end, flat(), after),
        ),
    ensures
        row(Dialect::Kusto, p, i, flat(), met, first) == Some(
            (
                before(
                    Tree::Repeat(
                        Box::new(Tree::One(hex_class(), false)),
                        n,
                        Some(n),
                        How::Greedy,
                        true,
                    ),
                    rest,
                ),
                end,
                flat(),
                after,
            ),
        ),
{
    let f = flat();
    let class_text = hex_class_text();
    let braces = seq!['{'] + count + seq!['}'];
    assert(class_text.len() == 11);
    lemma_stands(p, i, class_text, braces);
    assert(p[i + 0int] == (class_text[0], false));
    assert(p[i + 1int] == (class_text[1], false));
    assert(p[i + 2int] == (class_text[2], false));
    assert(p[i + 3int] == (class_text[3], false));
    assert(p[i + 4int] == (class_text[4], false));
    assert(p[i + 5int] == (class_text[5], false));
    assert(p[i + 6int] == (class_text[6], false));
    assert(p[i + 7int] == (class_text[7], false));
    assert(p[i + 8int] == (class_text[8], false));
    assert(p[i + 9int] == (class_text[9], false));
    assert(p[i + 10int] == (class_text[10], false));
    assert(p[i + 11int + 0int] == (braces[0], false));
    let item = Tree::One(hex_class(), false);
    let k = i + count.len() + 13;
    lemma_hex_class(p, i, met, f);
    lemma_count(p, i + 11, count);
    lemma_counted(p, i + 11, item, n, n, k);
    let many = Tree::Repeat(Box::new(item), n, Some(n), How::Greedy, true);
    lemma_step(p, i, i + 11, k, met, met, first, item, many, rest, end, after);
}

/// `-` with a class behind it.
proof fn lemma_hyphen_read(p: Quoted, i: nat, met: Met)
    requires
        i + 1 < p.len(),
        p[i + 0int] == ('-', false),
        p[i + 1int] == ('[', false),
    ensures
        part(Dialect::Kusto, p, i, flat(), met) == Some((one('-', Case::Exact), i + 1, met)),
        repeated(Dialect::Kusto, p, i + 1, flat(), one('-', Case::Exact)) == Some(
            (one('-', Case::Exact), i + 1),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    reveal(among);
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(at(p, i) == Some('-'));
    assert(item(d, p, i, f, met) == Some((one('-', Case::Exact), i + 1, met)));
    assert(passed(d, p, i + 1, f) == Some(i + 1));
    assert(sign(p, i + 1) is None);
}

/// `(-[0-9a-fA-F]{4}){3}` is read as the group three times, what stands behind it as given.
proof fn lemma_guid_group_read(p: Quoted, behind_group: Tree)
    requires
        stands_in(
            p,
            15,
            seq!['(', '-'] + (hex_class_text() + (seq!['{'] + seq!['4'] + seq!['}'])) + seq![
                ')',
                '{',
                '3',
                '}',
                '-',
            ],
        ),
        row(Dialect::Kusto, p, 35, flat(), one_met(no_met()), false) == Some(
            (behind_group, p.len(), flat(), one_met(no_met())),
        ),
    ensures
        row(Dialect::Kusto, p, 15, flat(), no_met(), false) == Some(
            (before(thrice(Some(1nat)), behind_group), p.len(), flat(), one_met(no_met())),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let (n4, n3) = (seq!['4'], seq!['3']);
    let four = hex_class_text() + (seq!['{'] + n4 + seq!['}']);
    let open = seq!['(', '-'];
    let close = seq![')', '{', '3', '}', '-'];
    assert(four.len() == 14);
    lemma_stands(p, 15, open + four, close);
    lemma_stands(p, 15, open, four);
    assert(p[15int + 0int] == (open[0], false));
    assert(p[15int + 1int] == (open[1], false));
    assert(p[31int + 0int] == (close[0], false));
    assert(p[31int + 1int] == (close[1], false));
    assert(p[31int + 2int] == (close[2], false));
    assert(p[31int + 3int] == (close[3], false));
    assert(p[31int + 4int] == (close[4], false));
    assert(p[17int + 0int] == (four[0], false));
    assert(n4.drop_last() =~= Seq::<char>::empty());
    assert(n3.drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(crate::text::digits_value, 2);
    assert(crate::text::digits_value(n4) == 4);
    assert(crate::text::digits_value(n3) == 3);
    let met = no_met();
    let within = Met { groups: 1, ..met };
    let grouped = one_met(met);
    let hex = Tree::One(hex_class(), false);
    let hyphen = one('-', Case::Exact);
    // In the group.
    row_is(d, p, 31, f, within, false);
    assert(passed(d, p, 31, f) == Some(31nat));
    lemma_hex_step(p, 17, n4, 4, within, false, Tree::Empty, 31, within);
    let many4 = Tree::Repeat(Box::new(hex), 4, Some(4), How::Greedy, true);
    let four_then = before(many4, Tree::Empty);
    lemma_hyphen_read(p, 16, within);
    lemma_step(p, 16, 17, 17, within, within, true, hyphen, hyphen, four_then, 31, within);
    let inner = hyphen_then(4, Tree::Empty);
    alternatives_is(d, p, 16, f, within);
    enclosed_is(d, p, 16, f, within);
    assert(enclosed(d, p, 16, f, within) == Some((inner, 32nat, within)));
    // The group and its `{3}`.
    part_is(d, p, 15, f, met);
    assert(passed(d, p, 15, f) == Some(15nat));
    assert(opened(d, p, 15) == Some((Opened::Group(None), 16nat)));
    let group = Tree::Group(Some(1nat), Box::new(inner));
    assert(part(d, p, 15, f, met) == Some((group, 32nat, grouped)));
    let braces = seq!['{'] + n3 + seq!['}'];
    assert(stands_in(p, 32, braces)) by {
        assert forall|k: int| 0 <= k < 3 implies p[32int + k] == (#[trigger] braces[k], false) by {
            assert(p[31int + (k + 1)] == (close[k + 1], false));
        }
    }
    lemma_count(p, 32, n3);
    lemma_counted(p, 32, group, 3, 3, 35);
    lemma_step(
        p,
        15,
        32,
        35,
        met,
        grouped,
        false,
        group,
        thrice(Some(1nat)),
        behind_group,
        p.len(),
        grouped,
    );
}

/// `-[0-9a-fA-F]{12}$`, at the end.
proof fn lemma_guid_tail_read(p: Quoted)
    requires
        p.len() == 52,
        stands_in(
            p,
            35,
            seq!['-'] + (hex_class_text() + (seq!['{'] + seq!['1', '2'] + seq!['}'])) + seq!['$'],
        ),
    ensures
        row(Dialect::Kusto, p, 35, flat(), one_met(no_met()), false) == Some(
            (
                hyphen_then(12, before(Tree::At(Place::End), Tree::Empty)),
                p.len(),
                flat(),
                one_met(no_met()),
            ),
        ),
{
    let n12 = seq!['1', '2'];
    let twelve = hex_class_text() + (seq!['{'] + n12 + seq!['}']);
    let dash = seq!['-'];
    assert(twelve.len() == 15);
    lemma_stands(p, 35, dash + twelve, seq!['$']);
    lemma_stands(p, 35, dash, twelve);
    assert(p[35int + 0int] == (dash[0], false));
    assert(p[36int + 0int] == (twelve[0], false));
    assert(p[51int + 0int] == (seq!['$'][0], false));
    assert(n12.drop_last() =~= seq!['1']);
    assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(crate::text::digits_value, 3);
    assert(crate::text::digits_value(seq!['1']) == 1);
    assert(crate::text::digits_value(n12) == 12);
    let grouped = one_met(no_met());
    let end = before(Tree::At(Place::End), Tree::Empty);
    lemma_last(p, 51, grouped);
    lemma_hex_step(p, 36, n12, 12, grouped, false, end, p.len(), grouped);
    let hex = Tree::One(hex_class(), false);
    let many12 = Tree::Repeat(Box::new(hex), 12, Some(12), How::Greedy, true);
    let tail = before(many12, end);
    let hyphen = one('-', Case::Exact);
    lemma_hyphen_read(p, 35, grouped);
    lemma_step(p, 35, 36, 36, grouped, grouped, false, hyphen, hyphen, tail, p.len(), grouped);
}

/// The guid's shape is read as its tree, with its one group.
pub(super) proof fn lemma_guid_shape_read()
    ensures
        unquoted(Dialect::Kusto, guid_shape(), false) == Some(entries(guid_shape())),
        alternatives(Dialect::Kusto, entries(guid_shape()), 0, flat(), no_met()) == Some(
            (after_start(guid_shaped(Some(1nat))), entries(guid_shape()).len(), one_met(no_met())),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let pat = guid_shape();
    reveal_strlit(r"^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$");
    let class_text = hex_class_text();
    let (n8, n4, n12, n3) = (seq!['8'], seq!['4'], seq!['1', '2'], seq!['3']);
    let eight = class_text + (seq!['{'] + n8 + seq!['}']);
    let four = class_text + (seq!['{'] + n4 + seq!['}']);
    let twelve = class_text + (seq!['{'] + n12 + seq!['}']);
    let open = seq!['(', '-'];
    let close = seq![')', '{', '3', '}', '-'];
    let a = seq!['^'] + eight;
    let b = a + open;
    let c = b + four;
    let dd = c + close;
    let e = dd + twelve;
    assert(pat =~= e + seq!['$']);
    let p = entries(pat);
    assert(p.len() == 52);
    assert(stands_in(p, 0, pat));
    lemma_stands(p, 0, e, seq!['$']);
    lemma_stands(p, 0, dd, twelve);
    lemma_stands(p, 0, c, close);
    lemma_stands(p, 0, b, four);
    lemma_stands(p, 0, a, open);
    lemma_stands(p, 0, seq!['^'], eight);
    assert(p[0int + 0int] == (seq!['^'][0], false));
    assert(p[15int + 0int] == (open[0], false));
    assert(p[15int + 1int] == (open[1], false));
    assert(p[31int + 0int] == (close[0], false));
    assert(p[31int + 1int] == (close[1], false));
    assert(p[31int + 2int] == (close[2], false));
    assert(p[31int + 3int] == (close[3], false));
    assert(p[31int + 4int] == (close[4], false));
    assert(p[51int + 0int] == (seq!['$'][0], false));
    assert(p[17int + 0int] == (four[0], false));
    assert(p[36int + 0int] == (twelve[0], false));
    assert(p[1int + 0int] == (eight[0], false));
    // The counts.
    assert(n8.drop_last() =~= Seq::<char>::empty());
    assert(n4.drop_last() =~= Seq::<char>::empty());
    assert(n3.drop_last() =~= Seq::<char>::empty());
    assert(n12.drop_last() =~= seq!['1']);
    assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(crate::text::digits_value, 3);
    assert(crate::text::digits_value(n8) == 8);
    assert(crate::text::digits_value(n4) == 4);
    assert(crate::text::digits_value(n3) == 3);
    assert(crate::text::digits_value(seq!['1']) == 1);
    assert(crate::text::digits_value(n12) == 12);
    let met = no_met();
    let within = Met { groups: 1, ..met };
    let grouped = one_met(met);
    // Behind the group.
    let end = before(Tree::At(Place::End), Tree::Empty);
    let behind_group = hyphen_then(12, end);
    let last_text = seq!['-'] + (hex_class_text() + (seq!['{'] + n12 + seq!['}'])) + seq!['$'];
    assert(stands_in(p, 35, last_text)) by {
        assert forall|k: int| 0 <= k < 17 implies p[35int + k] == (#[trigger]
            last_text[k],
            false,
        ) by {
            assert(p[k + 35] == (pat[k + 35], false));
        }
    }
    lemma_guid_tail_read(p);
    let open_text = seq!['(', '-'] + (hex_class_text() + (seq!['{'] + seq!['4'] + seq!['}']));
    assert(stands_in(p, 15, open_text + seq![')', '{', '3', '}', '-'])) by {
        assert(open_text + seq![')', '{', '3', '}', '-'] =~= open + four + close);
        assert forall|k: int| 0 <= k < 21 implies p[15int + k] == (#[trigger]
            (open + four + close)[k],
            false,
        ) by {
            assert(p[k + 15] == (pat[k + 15], false));
        }
    }
    lemma_guid_group_read(p, behind_group);
    // The first eight, and the start.
    let behind = before(thrice(Some(1nat)), behind_group);
    lemma_hex_step(p, 1, n8, 8, met, false, behind, p.len(), grouped);
    lemma_start(p, guid_shaped(Some(1nat)), grouped);
    assert forall|k: int| 0 <= k < pat.len() implies pat[k] != '\\' by {}
    lemma_plain_text(pat);
}

/// Engines agree on that tree, and its group stays where it is asked for.
pub(super) proof fn lemma_guid_kept(of: Kept, number: Option<nat>)
    requires
        number == kept(of, Seq::empty(), 1),
    ensures
        agreed(Dialect::Kusto, after_start(guid_shaped(number))),
        keeping(of, Seq::empty(), after_start(guid_shaped(Some(1nat)))) == after_start(
            guid_shaped(number),
        ),
{
    let d = Dialect::Kusto;
    let names = Seq::<(Text, nat)>::empty();
    let hex = Tree::One(hex_class(), false);
    let hyphen = one('-', Case::Exact);
    assert(agreed(d, hyphen) && keeping(of, names, hyphen) == hyphen);
    lemma_kept_class(hex, of, 4, Some(4nat), How::Greedy);
    lemma_kept_class(hex, of, 8, Some(8nat), How::Greedy);
    lemma_kept_class(hex, of, 12, Some(12nat), How::Greedy);
    assert(agreed(d, Tree::Empty) && keeping(of, names, Tree::Empty) == Tree::Empty);
    let at_end = Tree::At(Place::End);
    let at_start = Tree::At(Place::Start);
    assert(agreed(d, at_end) && keeping(of, names, at_end) == at_end);
    assert(agreed(d, at_start) && keeping(of, names, at_start) == at_start);
    let end = before(at_end, Tree::Empty);
    assert(agreed(d, end) && keeping(of, names, end) == end);
    let many4 = Tree::Repeat(Box::new(hex), 4, Some(4), How::Greedy, true);
    let four_then = before(many4, Tree::Empty);
    assert(agreed(d, four_then) && keeping(of, names, four_then) == four_then);
    let inner = hyphen_then(4, Tree::Empty);
    assert(agreed(d, inner) && keeping(of, names, inner) == inner);
    let group = Tree::Group(Some(1nat), Box::new(inner));
    let kept_group = Tree::Group(number, Box::new(inner));
    assert(agreed(d, kept_group) && keeping(of, names, group) == kept_group);
    assert(narrowest(kept_group) >= 1) by {
        reveal_with_fuel(narrowest, 6);
    }
    assert(agreed(d, thrice(number)) && keeping(of, names, thrice(Some(1nat))) == thrice(number));
    let many12 = Tree::Repeat(Box::new(hex), 12, Some(12), How::Greedy, true);
    let tail = before(many12, end);
    assert(agreed(d, tail) && keeping(of, names, tail) == tail);
    let last = hyphen_then(12, end);
    assert(agreed(d, last) && keeping(of, names, last) == last);
    let behind = before(thrice(number), last);
    assert(agreed(d, behind) && keeping(of, names, before(thrice(Some(1nat)), last)) == behind);
    assert(agreed(d, guid_shaped(number)) && keeping(of, names, guid_shaped(Some(1nat)))
        == guid_shaped(number));
}

/// A plain `guid` has the shape of one.
pub proof fn lemma_guid_matches(asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        plain_guid(s),
    ensures
        regex_matches(
            Dialect::Kusto,
            guid_shape(),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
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
    let st = fresh(
        0,
        if asks is First {
            grouped.groups
        } else {
            0
        },
    );
    let y = lemma_guid_path(number, s, st);
    lemma_found(guid_shape(), guid_shaped(Some(1nat)), guid_shaped(number), grouped, asks, s, y);
}

// ------------------------------------------------------------------ `bool`
/// What either tree leads to, both together lead to.
pub(super) proof fn lemma_leads_either(a: Tree, b: Tree, s: Text, st: State, x: State)
    requires
        leads(a, s, st, x) || leads(b, s, st, x),
    ensures
        leads(Tree::Either(Box::new(a), Box::new(b)), s, st, x),
{
    let (of, then) = (outcomes(a, s, st), outcomes(b, s, st));
    let all = outcomes(Tree::Either(Box::new(a), Box::new(b)), s, st);
    assert(all == of + then);
    if of.contains(x) {
        let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == x;
        assert(all[k] == x);
    } else {
        let k = choose|k: int| 0 <= k < then.len() && #[trigger] then[k] == x;
        assert(all[of.len() + k] == x);
    }
}

/// `[-+]?[0-9]{1,18}`.
pub(super) open spec fn bool_number() -> Tree {
    before(
        maybe_sign(),
        before(
            Tree::Repeat(
                Box::new(Tree::One(digit_class(), false)),
                1,
                Some(18nat),
                How::Greedy,
                true,
            ),
            Tree::Empty,
        ),
    )
}

pub(super) open spec fn bool_either() -> Tree {
    Tree::Either(
        Box::new(word_row(true_word())),
        Box::new(Tree::Either(Box::new(word_row(false_word())), Box::new(bool_number()))),
    )
}

pub(super) open spec fn bool_shaped() -> Tree {
    before(bool_either(), before(Tree::At(Place::End), Tree::Empty))
}

/// A small letter's two forms, as they are folded.
proof fn lemma_folded(s: Text, word: Text, w: Seq<(char, char)>)
    requires
        fold(Case::Ascii, s) == word,
        w.len() == word.len(),
        forall|k: int|
            0 <= k < w.len() ==> 'a' <= #[trigger] word[k] <= 'z' && w[k].1 == word[k]
                && w[k].0 as int == word[k] as int - 32,
    ensures
        word_at(s, 0, w),
        s.len() == w.len(),
{
    let folded = fold(Case::Ascii, s);
    assert(folded.len() == s.len());
    assert forall|k: int| 0 <= k < w.len() implies s[0 + k] == (#[trigger] w[k]).0 || s[0 + k]
        == w[k].1 by {
        assert(folded[k] == crate::text::ascii_lower(s[k]));
        assert('a' <= word[k] <= 'z');
    }
}

/// A plain `bool` is `true`, `false` or a number, up to the end.
proof fn lemma_bool_path(s: Text, st: State) -> (y: State)
    requires
        st.at == 0,
        plain_bool(s),
    ensures
        leads(bool_shaped(), s, st, y),
{
    let either = bool_either();
    let others = Tree::Either(Box::new(word_row(false_word())), Box::new(bool_number()));
    let y = if fold(Case::Ascii, s) == "true"@ {
        reveal_strlit("true");
        lemma_folded(s, "true"@, true_word());
        let y = moved(st, 4);
        lemma_word_outcomes(true_word(), s, st);
        assert(outcomes(word_row(true_word()), s, st)[0] == y);
        lemma_leads_either(word_row(true_word()), others, s, st, y);
        y
    } else if fold(Case::Ascii, s) == "false"@ {
        reveal_strlit("false");
        lemma_folded(s, "false"@, false_word());
        let y = moved(st, 5);
        lemma_word_outcomes(false_word(), s, st);
        assert(outcomes(word_row(false_word()), s, st)[0] == y);
        lemma_leads_either(word_row(false_word()), bool_number(), s, st, y);
        lemma_leads_either(word_row(true_word()), others, s, st, y);
        y
    } else {
        let n = (s.len() - without_sign(s).len()) as nat;
        let x = moved(st, n);
        let y = moved(x, without_sign(s).len());
        assert(without_sign(s) =~= s.skip(n as int));
        assert(is_decimal_digit(without_sign(s)[0]));
        lemma_leads_sign(s, st);
        assert(moved(st, 0) == st);
        assert forall|k: int| x.at <= k < y.at implies takes(
            digit_class(),
            false,
            #[trigger] s[k],
        ) by {
            assert(without_sign(s)[k - n] == s[k]);
            assert(is_decimal_digit(without_sign(s)[k - n]));
            lemma_takes(s[k]);
        }
        lemma_leads_run(digit_class(), 1, Some(18nat), false, s, x, without_sign(s).len());
        let many = Tree::Repeat(
            Box::new(Tree::One(digit_class(), false)),
            1,
            Some(18nat),
            How::Greedy,
            true,
        );
        lemma_leads_empty(s, y);
        lemma_leads_row(many, Tree::Empty, s, x, y, y);
        lemma_leads_row(maybe_sign(), before(many, Tree::Empty), s, st, x, y);
        lemma_leads_either(word_row(false_word()), bool_number(), s, st, y);
        lemma_leads_either(word_row(true_word()), others, s, st, y);
        y
    };
    let at_end = Tree::At(Place::End);
    lemma_leads_place(Place::End, s, y);
    lemma_leads_empty(s, y);
    lemma_leads_row(at_end, Tree::Empty, s, y, y, y);
    lemma_leads_row(either, before(at_end, Tree::Empty), s, st, y, y);
    y
}

/// The third alternative.
proof fn lemma_bool_number_read(p: Quoted)
    requires
        stands_in(
            p,
            42,
            sign_text() + seq!['[', '0', '-', '9', ']'] + seq!['{', '1', ',', '1', '8', '}'] + seq![
                ')',
            ],
        ),
    ensures
        row(Dialect::Kusto, p, 42, flat(), no_met(), true) == Some(
            (bool_number(), 58nat, flat(), no_met()),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let met = no_met();
    let class = seq!['[', '0', '-', '9', ']'];
    let count = seq!['{', '1', ',', '1', '8', '}'];
    let close = seq![')'];
    assert(sign_text().len() == 5);
    lemma_stands(p, 42, sign_text() + class + count, close);
    lemma_stands(p, 42, sign_text() + class, count);
    lemma_stands(p, 42, sign_text(), class);
    assert(p[42int + 0int] == (sign_text()[0], false));
    assert(p[47int + 0int] == (class[0], false));
    assert(p[47int + 1int] == (class[1], false));
    assert(p[47int + 2int] == (class[2], false));
    assert(p[47int + 3int] == (class[3], false));
    assert(p[47int + 4int] == (class[4], false));
    assert(p[52int + 0int] == (count[0], false));
    assert(p[58int + 0int] == (close[0], false));
    let (low, high) = (seq!['1'], seq!['1', '8']);
    assert(count =~= seq!['{'] + low + seq![','] + high + seq!['}']);
    assert(low.drop_last() =~= Seq::<char>::empty());
    assert(high.drop_last() =~= low);
    reveal_with_fuel(crate::text::digits_value, 3);
    assert(crate::text::digits_value(low) == 1);
    assert(crate::text::digits_value(high) == 18);
    row_is(d, p, 58, f, met, false);
    assert(passed(d, p, 58, f) == Some(58nat));
    let digit = Tree::One(digit_class(), false);
    let many = Tree::Repeat(Box::new(digit), 1, Some(18nat), How::Greedy, true);
    lemma_digit_class_read(p, 47, met, f);
    lemma_counts(p, 52, low, high);
    lemma_counted(p, 52, digit, 1, 18, 58);
    lemma_step(p, 47, 52, 58, met, met, false, digit, many, Tree::Empty, 58, met);
    lemma_sign_part(p, 42, met, f);
    let sign_one = Tree::One(sign_class(), false);
    let tail = before(many, Tree::Empty);
    lemma_step(p, 42, 46, 47, met, met, true, sign_one, maybe_sign(), tail, 58, met);
}

/// The bool's shape is read as its tree.
pub(super) proof fn lemma_bool_shape_read()
    ensures
        unquoted(Dialect::Kusto, bool_shape(), false) == Some(entries(bool_shape())),
        alternatives(Dialect::Kusto, entries(bool_shape()), 0, flat(), no_met()) == Some(
            (after_start(bool_shaped()), entries(bool_shape()).len(), no_met()),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let met = no_met();
    let pat = bool_shape();
    reveal_strlit(r"^(?:[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?[0-9]{1,18})$");
    reveal_with_fuel(word_text, 6);
    let yes = word_text(true_word());
    let no = word_text(false_word());
    assert(yes.len() == 16);
    assert(no.len() == 20);
    let open = seq!['^', '(', '?', ':'];
    let bar = seq!['|'];
    let number = sign_text() + seq!['[', '0', '-', '9', ']'] + seq!['{', '1', ',', '1', '8', '}']
        + seq![')'];
    let a = open + yes;
    let b = a + bar;
    let c = b + no;
    let e = c + bar;
    assert(pat =~= e + number + seq!['$']);
    let p = entries(pat);
    assert(p.len() == 60);
    assert(stands_in(p, 0, pat));
    lemma_stands(p, 0, e + number, seq!['$']);
    lemma_stands(p, 0, e, number);
    lemma_stands(p, 0, c, bar);
    lemma_stands(p, 0, b, no);
    lemma_stands(p, 0, a, bar);
    lemma_stands(p, 0, open, yes);
    assert(p[0int + 0int] == (open[0], false));
    assert(p[0int + 1int] == (open[1], false));
    assert(p[0int + 2int] == (open[2], false));
    assert(p[0int + 3int] == (open[3], false));
    assert(p[20int + 0int] == (bar[0], false));
    assert(p[41int + 0int] == (bar[0], false));
    assert(p[59int + 0int] == (seq!['$'][0], false));
    assert(p[58int + 0int] == (number[16], false));
    lemma_bool_group_read(p);
    assert forall|k: int| 0 <= k < pat.len() implies pat[k] != '\\' by {}
    lemma_plain_text(pat);
}

/// The words and the number of that shape, and what is around them.
proof fn lemma_bool_group_read(p: Quoted)
    requires
        p.len() == 60,
        p[0int] == ('^', false),
        p[1int] == ('(', false),
        p[2int] == ('?', false),
        p[3int] == (':', false),
        p[20int] == ('|', false),
        p[41int] == ('|', false),
        p[58int] == (')', false),
        p[59int] == ('$', false),
        stands_in(p, 4, word_text(true_word())),
        word_text(true_word()).len() == 16,
        stands_in(p, 21, word_text(false_word())),
        word_text(false_word()).len() == 20,
        stands_in(
            p,
            42,
            sign_text() + seq!['[', '0', '-', '9', ']'] + seq!['{', '1', ',', '1', '8', '}'] + seq![
                ')',
            ],
        ),
    ensures
        alternatives(Dialect::Kusto, p, 0, flat(), no_met()) == Some(
            (after_start(bool_shaped()), p.len(), no_met()),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let met = no_met();
    assert(lettered(true_word()));
    assert(lettered(false_word()));
    lemma_word_read(p, 4, met, true_word(), true, f);
    lemma_word_read(p, 21, met, false_word(), true, f);
    lemma_bool_number_read(p);
    let others = Tree::Either(Box::new(word_row(false_word())), Box::new(bool_number()));
    alternatives_is(d, p, 42, f, met);
    assert(alternatives(d, p, 42, f, met) == Some((bool_number(), 58nat, met)));
    alternatives_is(d, p, 21, f, met);
    assert(alternatives(d, p, 21, f, met) == Some((others, 58nat, met)));
    alternatives_is(d, p, 4, f, met);
    assert(alternatives(d, p, 4, f, met) == Some((bool_either(), 58nat, met)));
    enclosed_is(d, p, 4, f, met);
    part_is(d, p, 1, f, met);
    assert(passed(d, p, 1, f) == Some(1nat));
    assert(opened(d, p, 1) == Some((Opened::Plain, 4nat)));
    assert(part(d, p, 1, f, met) == Some((bool_either(), 59nat, met)));
    lemma_last(p, 59, met);
    assert(passed(d, p, 59, f) == Some(59nat));
    assert(sign(p, 59) is None);
    let end = before(Tree::At(Place::End), Tree::Empty);
    lemma_step(p, 1, 59, 59, met, met, false, bool_either(), bool_either(), end, p.len(), met);
    lemma_start(p, bool_shaped(), met);
}

/// Engines agree on that tree, and no group of it goes.
pub(super) proof fn lemma_bool_kept(of: Kept)
    ensures
        agreed(Dialect::Kusto, after_start(bool_shaped())),
        keeping(of, Seq::empty(), after_start(bool_shaped())) == after_start(bool_shaped()),
{
    let d = Dialect::Kusto;
    let names = Seq::<(Text, nat)>::empty();
    let digit = Tree::One(digit_class(), false);
    let at_end = Tree::At(Place::End);
    let at_start = Tree::At(Place::Start);
    assert(agreed(d, at_end) && keeping(of, names, at_end) == at_end);
    assert(agreed(d, at_start) && keeping(of, names, at_start) == at_start);
    assert(agreed(d, Tree::Empty) && keeping(of, names, Tree::Empty) == Tree::Empty);
    lemma_kept_class(Tree::One(sign_class(), false), of, 0, Some(1), How::Greedy);
    lemma_kept_class(digit, of, 1, Some(18nat), How::Greedy);
    lemma_kept_word(true_word(), of);
    lemma_kept_word(false_word(), of);
    let many = Tree::Repeat(Box::new(digit), 1, Some(18nat), How::Greedy, true);
    let tail = before(many, Tree::Empty);
    assert(agreed(d, tail) && keeping(of, names, tail) == tail);
    assert(agreed(d, bool_number()) && keeping(of, names, bool_number()) == bool_number());
    let others = Tree::Either(Box::new(word_row(false_word())), Box::new(bool_number()));
    assert(agreed(d, others) && keeping(of, names, others) == others);
    assert(agreed(d, bool_either()) && keeping(of, names, bool_either()) == bool_either());
    let end = before(at_end, Tree::Empty);
    assert(agreed(d, end) && keeping(of, names, end) == end);
    assert(agreed(d, bool_shaped()) && keeping(of, names, bool_shaped()) == bool_shaped());
}

/// A plain `real` has the shape of one.
pub proof fn lemma_real_matches(asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        plain_real(s),
    ensures
        regex_matches(
            Dialect::Kusto,
            real_shape(),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
{
    lemma_real_found(asks, s);
}

/// A plain `bool` has the shape of one.
pub proof fn lemma_bool_matches(asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
        plain_bool(s),
    ensures
        regex_matches(
            Dialect::Kusto,
            bool_shape(),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && all.len() > 0,
{
    let of = if asks is First {
        Kept::All
    } else {
        Kept::None
    };
    assert(no_met().names =~= Seq::<(Text, nat)>::empty());
    lemma_bool_shape_read();
    lemma_bool_kept(of);
    let y = lemma_bool_path(s, fresh(0, 0));
    lemma_found(bool_shape(), bool_shaped(), bool_shaped(), no_met(), asks, s, y);
}

} // verus!
