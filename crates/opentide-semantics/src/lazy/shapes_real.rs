//! A plain `real` has its shape: the pattern is read as a sign, a group of the mantissa,
//! a group of the exponent that may be skipped, and the end; a plain value walks it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::shapes::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ------------------------------------------------------------------ the tree
/// `[0-9]{least,most}`.
pub(super) open spec fn digits_of(least: nat, most: nat) -> Tree {
    Tree::Repeat(Box::new(Tree::One(digit_class(), false)), least, Some(most), How::Greedy, true)
}

/// `[0-9]{1,15}`, the first alternative.
pub(super) open spec fn no_dot() -> Tree {
    before(digits_of(1, 15), Tree::Empty)
}

/// `[0-9]{0,15}\.[0-9]{1,15}`, the second.
pub(super) open spec fn with_dot() -> Tree {
    before(digits_of(0, 15), before(one('.', Case::Exact), no_dot()))
}

pub(super) open spec fn mantissa() -> Tree {
    Tree::Either(Box::new(no_dot()), Box::new(with_dot()))
}

/// `[-+][0-9]{1,2}`.
pub(super) open spec fn signed() -> Tree {
    before(Tree::One(sign_class(), false), before(digits_of(1, 2), Tree::Empty))
}

/// `[0-9]{2}`.
pub(super) open spec fn two() -> Tree {
    before(digits_of(2, 2), Tree::Empty)
}

pub(super) open spec fn power() -> Tree {
    Tree::Either(Box::new(signed()), Box::new(two()))
}

/// `[eE]` and the group behind it.
pub(super) open spec fn exponent(third: Option<nat>) -> Tree {
    before(Tree::One(e_class(), false), before(Tree::Group(third, Box::new(power())), Tree::Empty))
}

/// The group of the exponent, and `?`.
pub(super) open spec fn skippable(second: Option<nat>, third: Option<nat>) -> Tree {
    maybe(Tree::Group(second, Box::new(exponent(third))))
}

pub(super) open spec fn ending() -> Tree {
    before(Tree::At(Place::End), Tree::Empty)
}

pub(super) open spec fn real_shaped(
    first: Option<nat>,
    second: Option<nat>,
    third: Option<nat>,
) -> Tree {
    before(
        maybe_sign(),
        before(
            Tree::Group(first, Box::new(mantissa())),
            before(skippable(second, third), ending()),
        ),
    )
}

// ------------------------------------------------------------------ paths
/// A group leads as far as what is in it.
proof fn lemma_leads_group(number: Option<nat>, a: Tree, s: Text, st: State, x: State) -> (y: State)
    requires
        leads(a, s, st, x),
    ensures
        leads(Tree::Group(number, Box::new(a)), s, st, y),
        y.at == x.at,
{
    match number {
        Some(n) => {
            let then = and_hold(n, st.at);
            let y = holding(x, n, st.at);
            assert(then(x) == seq![y]);
            assert(then(x)[0] == y);
            lemma_each_has(outcomes(a, s, st), then, x, y);
            y
        },
        None => x,
    }
}

/// `?` takes its item once, where that takes something.
proof fn lemma_leads_once(a: Tree, s: Text, st: State, x: State)
    requires
        leads(a, s, st, x),
        st.at < x.at <= s.len(),
    ensures
        leads(maybe(a), s, st, x),
{
    let go = and_go_on(a, s, 0, Some(1nat), false, true, false, st.at);
    let all = passes(a, s, 0, Some(1nat), false, true, false, st);
    assert(outcomes(maybe(a), s, st) == all);
    assert(less(Some(0nat)) == Some(0nat));
    assert(less(Some(1nat)) == Some(0nat));
    assert(go(x) == behind_pass(a, s, 0, Some(1nat), false, true, false, st.at, x));
    assert(go(x) == seq![x]);
    assert(go(x)[0] == x);
    lemma_each_has(outcomes(a, s, st), go, x, x);
    let on = each(outcomes(a, s, st), go);
    let k = choose|k: int| 0 <= k < on.len() && #[trigger] on[k] == x;
    assert(all == on + seq![st]);
    assert(all[k] == x);
}

/// And not at all.
proof fn lemma_leads_skip(a: Tree, s: Text, st: State)
    ensures
        leads(maybe(a), s, st, st),
{
    let go = and_go_on(a, s, 0, Some(1nat), false, true, false, st.at);
    let all = passes(a, s, 0, Some(1nat), false, true, false, st);
    assert(outcomes(maybe(a), s, st) == all);
    assert(all == each(outcomes(a, s, st), go) + seq![st]);
    assert(all[all.len() - 1] == st);
}

/// One character of a class.
proof fn lemma_leads_one(parts: Seq<Part>, s: Text, st: State)
    requires
        st.at < s.len(),
        takes(parts, false, s[st.at as int]),
    ensures
        leads(Tree::One(parts, false), s, st, moved(st, 1)),
{
    let of = outcomes(Tree::One(parts, false), s, st);
    assert(of =~= seq![moved(st, 1)]);
    assert(of[0] == moved(st, 1));
}

/// Digits, as many as are allowed.
proof fn lemma_leads_digits(least: nat, most: nat, s: Text, st: State, n: nat)
    requires
        least <= n <= most,
        st.at + n <= s.len(),
        forall|k: int| st.at <= k < st.at + n ==> is_decimal_digit(#[trigger] s[k]),
    ensures
        leads(digits_of(least, most), s, st, moved(st, n)),
{
    assert forall|k: int| st.at <= k < st.at + n implies takes(
        digit_class(),
        false,
        #[trigger] s[k],
    ) by {
        assert(is_decimal_digit(s[k]));
        lemma_takes(s[k]);
    }
    lemma_leads_run(digit_class(), least, Some(most), false, s, st, n);
}

/// A plain mantissa without a `.` walks the first alternative.
proof fn lemma_no_dot_path(s: Text, st: State, n: nat)
    requires
        st.at + n <= s.len(),
        digit_run(s.subrange(st.at as int, st.at + n as int)),
        n <= 15,
    ensures
        leads(mantissa(), s, st, moved(st, n)),
{
    let t = s.subrange(st.at as int, st.at + n as int);
    assert forall|k: int| st.at <= k < st.at + n implies is_decimal_digit(#[trigger] s[k]) by {
        assert(t[k - st.at] == s[k]);
    }
    let y = moved(st, n);
    lemma_leads_digits(1, 15, s, st, n);
    lemma_leads_empty(s, y);
    lemma_leads_row(digits_of(1, 15), Tree::Empty, s, st, y, y);
    lemma_leads_either(no_dot(), with_dot(), s, st, y);
}

/// One with a `.` walks the second.
proof fn lemma_dot_path(s: Text, st: State, n: nat, d: int)
    requires
        st.at + n <= s.len(),
        0 <= d <= 15,
        d < n,
        s[st.at + d] == '.',
        forall|k: int| 0 <= k < d ==> is_decimal_digit(#[trigger] s[st.at + k]),
        digit_run(s.subrange(st.at + d + 1, st.at + n as int)),
        n - d - 1 <= 15,
    ensures
        leads(mantissa(), s, st, moved(st, n)),
{
    let m = (n - d - 1) as nat;
    let a = moved(st, d as nat);
    let b = moved(a, 1);
    let y = moved(b, m);
    assert(y == moved(st, n));
    assert forall|k: int| st.at <= k < st.at + d implies is_decimal_digit(#[trigger] s[k]) by {
        assert(is_decimal_digit(s[st.at + (k - st.at)]));
    }
    let t = s.subrange(st.at + d + 1, st.at + n as int);
    assert forall|k: int| b.at <= k < b.at + m implies is_decimal_digit(#[trigger] s[k]) by {
        assert(t[k - b.at] == s[k]);
    }
    lemma_leads_digits(1, 15, s, b, m);
    lemma_leads_empty(s, y);
    lemma_leads_row(digits_of(1, 15), Tree::Empty, s, b, y, y);
    lemma_one_taken('.', s[a.at as int]);
    let dot = one('.', Case::Exact);
    assert(outcomes(dot, s, a) =~= seq![b]);
    assert(outcomes(dot, s, a)[0] == b);
    lemma_leads_row(dot, no_dot(), s, a, b, y);
    lemma_leads_digits(0, 15, s, st, d as nat);
    lemma_leads_row(digits_of(0, 15), before(dot, no_dot()), s, st, a, y);
    lemma_leads_either(no_dot(), with_dot(), s, st, y);
}

proof fn lemma_mantissa_path(s: Text, st: State, n: nat)
    requires
        st.at + n <= s.len(),
        plain_mantissa(s.subrange(st.at as int, st.at + n as int)),
    ensures
        leads(mantissa(), s, st, moved(st, n)),
{
    let t = s.subrange(st.at as int, st.at + n as int);
    if digit_run(t) && t.len() <= 15 {
        lemma_no_dot_path(s, st, n);
    } else {
        let d = choose|d: int|
            0 <= d <= 15 && d < t.len() && #[trigger] t[d] == '.' && (forall|k: int|
                0 <= k < d ==> is_decimal_digit(#[trigger] t[k])) && digit_run(t.skip(d + 1))
                && t.len() - d - 1 <= 15;
        assert(t[d] == s[st.at + d]);
        assert forall|k: int| 0 <= k < d implies is_decimal_digit(#[trigger] s[st.at + k]) by {
            assert(t[k] == s[st.at + k]);
        }
        assert(t.skip(d + 1) =~= s.subrange(st.at + d + 1, st.at + n as int));
        lemma_dot_path(s, st, n, d);
    }
}

/// `e` and the group that ends where the text does.
proof fn lemma_power_path(third: Option<nat>, s: Text, st: State, y: State)
    requires
        st.at < s.len(),
        s[st.at as int] == 'e' || s[st.at as int] == 'E',
        leads(power(), s, moved(st, 1), y),
    ensures
        exists|z: State| #[trigger] leads(exponent(third), s, st, z) && z.at == y.at,
{
    let x = moved(st, 1);
    let e = Tree::One(e_class(), false);
    lemma_pair_takes('e', 'E', s[st.at as int]);
    assert(e_class() =~= pair_class('e', 'E'));
    lemma_leads_one(e_class(), s, st);
    let z = lemma_leads_group(third, power(), s, x, y);
    lemma_leads_empty(s, z);
    let group = Tree::Group(third, Box::new(power()));
    lemma_leads_row(group, Tree::Empty, s, x, z, z);
    lemma_leads_row(e, before(group, Tree::Empty), s, st, x, z);
}

/// A plain exponent walks its group to the end of the text.
proof fn lemma_exponent_path(third: Option<nat>, s: Text, st: State) -> (z: State)
    requires
        st.at <= s.len(),
        plain_exponent(s.skip(st.at as int)),
    ensures
        leads(exponent(third), s, st, z),
        z.at == s.len(),
        st.at < s.len(),
{
    let t = s.skip(st.at as int);
    assert(t[0] == s[st.at as int]);
    assert(t[1] == s[st.at + 1int]);
    let x = moved(st, 1);
    let from: nat = if t[1] == '+' || t[1] == '-' {
        2
    } else {
        1
    };
    let m = (t.len() - from) as nat;
    let a = moved(st, from);
    let y = moved(a, m);
    let digits = t.skip(from as int);
    assert forall|k: int| a.at <= k < a.at + m implies is_decimal_digit(#[trigger] s[k]) by {
        assert(digits[k - a.at] == s[k]);
    }
    lemma_leads_empty(s, y);
    if from == 2 {
        let least: nat = 1;
        lemma_leads_digits(1, 2, s, a, m);
        lemma_leads_row(digits_of(1, 2), Tree::Empty, s, a, y, y);
        lemma_takes(s[x.at as int]);
        lemma_leads_one(sign_class(), s, x);
        assert(moved(x, 1) == a);
        lemma_leads_row(
            Tree::One(sign_class(), false),
            before(digits_of(1, 2), Tree::Empty),
            s,
            x,
            a,
            y,
        );
        lemma_leads_either(signed(), two(), s, x, y);
    } else {
        assert(a == x);
        lemma_leads_digits(2, 2, s, x, m);
        lemma_leads_row(digits_of(2, 2), Tree::Empty, s, x, y, y);
        lemma_leads_either(signed(), two(), s, x, y);
    }
    lemma_power_path(third, s, st, y);
    choose|z: State| #[trigger] leads(exponent(third), s, st, z) && z.at == y.at
}

/// A plain `real` walks the tree: the two groups meet at the cut of `plain_real`.
proof fn lemma_real_path(
    first: Option<nat>,
    second: Option<nat>,
    third: Option<nat>,
    s: Text,
    st: State,
) -> (y: State)
    requires
        st.at == 0,
        plain_real(s),
    ensures
        leads(real_shaped(first, second, third), s, st, y),
{
    let u = without_sign(s);
    let n = (s.len() - u.len()) as nat;
    let x = moved(st, n);
    assert(u =~= s.skip(n as int));
    lemma_leads_sign(s, st);
    assert(moved(st, 0) == st);
    let group = Tree::Group(first, Box::new(mantissa()));
    let optional = skippable(second, third);
    let cut: int = if plain_mantissa(u) {
        u.len() as int
    } else {
        choose|at: int|
            0 <= at <= u.len() && plain_mantissa(#[trigger] u.take(at)) && plain_exponent(
                u.skip(at),
            )
    };
    assert(u.take(cut) =~= s.subrange(x.at as int, x.at + cut));
    if plain_mantissa(u) {
        assert(u.take(cut) =~= u);
    }
    lemma_mantissa_path(s, x, cut as nat);
    let z = lemma_leads_group(first, mantissa(), s, x, moved(x, cut as nat));
    let y = if plain_mantissa(u) {
        lemma_leads_skip(Tree::Group(second, Box::new(exponent(third))), s, z);
        z
    } else {
        assert(u.skip(cut) =~= s.skip(z.at as int));
        let w = lemma_exponent_path(third, s, z);
        let v = lemma_leads_group(second, exponent(third), s, z, w);
        lemma_leads_once(Tree::Group(second, Box::new(exponent(third))), s, z, v);
        v
    };
    assert(y.at == s.len());
    assert(leads(optional, s, z, y));
    let at_end = Tree::At(Place::End);
    lemma_leads_place(Place::End, s, y);
    lemma_leads_empty(s, y);
    lemma_leads_row(at_end, Tree::Empty, s, y, y, y);
    lemma_leads_row(optional, ending(), s, z, y, y);
    lemma_leads_row(group, before(optional, ending()), s, x, z, y);
    lemma_leads_row(maybe_sign(), before(group, before(optional, ending())), s, st, x, y);
    y
}

// ------------------------------------------------------------------ the reader
/// `\.`, a `[` behind it.
proof fn lemma_dot_read(p: Quoted, i: nat, met: Met)
    requires
        i + 2 < p.len(),
        p[i + 0int] == ('\\', false),
        p[i + 1int] == ('.', false),
        p[i + 2int] == ('[', false),
    ensures
        part(Dialect::Kusto, p, i, flat(), met) == Some((one('.', Case::Exact), i + 2, met)),
        repeated(Dialect::Kusto, p, i + 2, flat(), one('.', Case::Exact)) == Some(
            (one('.', Case::Exact), i + 2),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let dot = one('.', Case::Exact);
    reveal(among);
    assert(at(p, i) == Some('\\'));
    assert(at(p, i + 1) == Some('.'));
    assert(set_escape(d, p, i + 1, f) == Some(None::<(Part, nat)>));
    assert(place_escape(d, p, i + 1) is None);
    assert(reference(d, p, i + 1, met) == Some(None::<(nat, nat)>));
    assert(character(d, p, i + 1, false) == Some(('.', i + 2)));
    assert(escape(d, p, i + 1, f, met) == Some((dot, i + 2, met)));
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(passed(d, p, i + 2, f) == Some(i + 2));
    assert(sign(p, i + 2) is None);
}

/// `[-+]`, a `[` behind it.
proof fn lemma_pm_read(p: Quoted, i: nat, met: Met)
    requires
        i + 4 < p.len(),
        p[i + 0int] == ('[', false),
        p[i + 1int] == ('-', false),
        p[i + 2int] == ('+', false),
        p[i + 3int] == (']', false),
        p[i + 4int] == ('[', false),
    ensures
        part(Dialect::Kusto, p, i, flat(), met) == Some(
            (Tree::One(sign_class(), false), i + 4, met),
        ),
        repeated(Dialect::Kusto, p, i + 4, flat(), Tree::One(sign_class(), false)) == Some(
            (Tree::One(sign_class(), false), i + 4),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let minus = range('-', '-');
    let plus = range('+', '+');
    assert(member(d, p, i + 1, f) == Some((Member::Is('-'), i + 2)));
    assert(piece(d, p, i + 1, f) == Some((minus, i + 2)));
    assert(member(d, p, i + 2, f) == Some((Member::Is('+'), i + 3)));
    assert(piece(d, p, i + 2, f) == Some((plus, i + 3)));
    assert(pieces(d, p, i + 3, f, false) == Some((Seq::<Part>::empty(), false, i + 4)));
    assert(!stray_hyphen(p, i + 2, false));
    assert(pieces(d, p, i + 2, f, false) matches Some((parts, posix, k)) && parts =~= seq![plus]
        && !posix && k == i + 4);
    assert(!stray_hyphen(p, i + 1, true));
    assert(pieces(d, p, i + 1, f, true) matches Some((parts, posix, k)) && parts =~= sign_class()
        && !posix && k == i + 4);
    assert(class(d, p, i + 1, f) == Some((Tree::One(sign_class(), false), i + 4)));
    part_is(d, p, i, f, met);
    assert(passed(d, p, i, f) == Some(i));
    assert(passed(d, p, i + 4, f) == Some(i + 4));
    assert(sign(p, i + 4) is None);
}

/// `[0-9]` and its `{least,most}`, and the row behind them.
proof fn lemma_digits_step(
    p: Quoted,
    i: nat,
    low: Text,
    high: Text,
    least: nat,
    most: nat,
    met: Met,
    first: bool,
    rest: Tree,
    end: nat,
)
    requires
        low.len() > 0,
        high.len() > 0,
        forall|k: int| 0 <= k < low.len() ==> is_decimal_digit(#[trigger] low[k]),
        forall|k: int| 0 <= k < high.len() ==> is_decimal_digit(#[trigger] high[k]),
        crate::text::digits_value(low) == least,
        crate::text::digits_value(high) == most,
        least <= most <= 1000,
        stands_in(p, i, seq!['[', '0', '-', '9', ']']),
        stands_in(p, i + 5, seq!['{'] + low + seq![','] + high + seq!['}']),
        i + low.len() + high.len() + 8 < p.len(),
        p[i + low.len() + high.len() + 8int] == ('|', false) || p[i + low.len() + high.len() + 8int]
            == ('\\', false) || p[i + low.len() + high.len() + 8int] == (')', false),
        row(Dialect::Kusto, p, i + low.len() + high.len() + 8, flat(), met, false) == Some(
            (rest, end, flat(), met),
        ),
    ensures
        row(Dialect::Kusto, p, i, flat(), met, first) == Some(
            (before(digits_of(least, most), rest), end, flat(), met),
        ),
{
    let f = flat();
    let class = seq!['[', '0', '-', '9', ']'];
    let count = seq!['{'] + low + seq![','] + high + seq!['}'];
    assert(p[i + 0int] == (class[0], false));
    assert(p[i + 1int] == (class[1], false));
    assert(p[i + 2int] == (class[2], false));
    assert(p[i + 3int] == (class[3], false));
    assert(p[i + 4int] == (class[4], false));
    assert(p[i + 5int + 0int] == (count[0], false));
    let digit = Tree::One(digit_class(), false);
    let k = i + low.len() + high.len() + 8;
    lemma_digit_class_read(p, i, met, f);
    lemma_counts(p, i + 5, low, high);
    lemma_counted(p, i + 5, digit, least, most, k);
    lemma_step(p, i, i + 5, k, met, met, first, digit, digits_of(least, most), rest, end, met);
}

/// The counts that the shape writes.
proof fn lemma_numbers()
    ensures
        crate::text::digits_value(seq!['0']) == 0,
        crate::text::digits_value(seq!['1']) == 1,
        crate::text::digits_value(seq!['2']) == 2,
        crate::text::digits_value(seq!['1', '5']) == 15,
{
    assert(seq!['0'].drop_last() =~= Seq::<char>::empty());
    assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
    assert(seq!['2'].drop_last() =~= Seq::<char>::empty());
    assert(seq!['1', '5'].drop_last() =~= seq!['1']);
    reveal_with_fuel(crate::text::digits_value, 3);
}

/// What was met behind the mantissa's group.
pub(super) open spec fn met_one() -> Met {
    one_met(no_met())
}

/// Inside the exponent's group.
pub(super) open spec fn met_in_two() -> Met {
    Met { groups: 2, ..met_one() }
}

/// Inside the group in it.
pub(super) open spec fn met_in_three() -> Met {
    Met { groups: 3, ..met_one() }
}

pub(super) open spec fn met_three() -> Met {
    Met { closed: met_in_two().closed.push(3), ..met_in_three() }
}

pub(super) open spec fn met_all() -> Met {
    Met { closed: met_three().closed.push(2), ..met_three() }
}

/// `([-+][0-9]{1,2}|[0-9]{2})`.
proof fn lemma_power_read(p: Quoted)
    requires
        stands_in(
            p,
            49,
            seq!['(', '[', '-', '+', ']', '[', '0', '-', '9', ']', '{', '1', ',', '2', '}', '|']
                + seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')'],
        ),
    ensures
        part(Dialect::Kusto, p, 49, flat(), met_in_two()) == Some(
            (Tree::Group(Some(3nat), Box::new(power())), 74nat, met_three()),
        ),
        repeated(Dialect::Kusto, p, 74, flat(), Tree::Group(Some(3nat), Box::new(power()))) == Some(
            (Tree::Group(Some(3nat), Box::new(power())), 74nat),
        ),
        row(Dialect::Kusto, p, 74, flat(), met_three(), false) == Some(
            (Tree::Empty, 74nat, flat(), met_three()),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let head = seq!['(', '[', '-', '+', ']', '[', '0', '-', '9', ']', '{', '1', ',', '2', '}', '|'];
    let tail = seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')'];
    lemma_stands(p, 49, head, tail);
    assert(p[49int + 0int] == (head[0], false));
    assert(p[49int + 1int] == (head[1], false));
    assert(p[49int + 2int] == (head[2], false));
    assert(p[49int + 3int] == (head[3], false));
    assert(p[49int + 4int] == (head[4], false));
    assert(p[49int + 5int] == (head[5], false));
    assert(p[49int + 15int] == (head[15], false));
    assert(p[65int + 0int] == (tail[0], false));
    assert(p[65int + 1int] == (tail[1], false));
    assert(p[65int + 2int] == (tail[2], false));
    assert(p[65int + 3int] == (tail[3], false));
    assert(p[65int + 4int] == (tail[4], false));
    assert(p[65int + 5int] == (tail[5], false));
    assert(p[65int + 8int] == (tail[8], false));
    assert(p[65int + 9int] == (tail[9], false));
    let class = seq!['[', '0', '-', '9', ']'];
    assert(stands_in(p, 54, class)) by {
        assert forall|k: int| 0 <= k < 5 implies p[54int + k] == (#[trigger] class[k], false) by {
            assert(p[49int + (k + 5)] == (head[k + 5], false));
        }
    }
    let (low, high) = (seq!['1'], seq!['2']);
    let count = seq!['{'] + low + seq![','] + high + seq!['}'];
    assert(stands_in(p, 59, count)) by {
        assert forall|k: int| 0 <= k < 5 implies p[59int + k] == (#[trigger] count[k], false) by {
            assert(p[49int + (k + 10)] == (head[k + 10], false));
        }
    }
    let braces = seq!['{'] + high + seq!['}'];
    assert(stands_in(p, 70, braces)) by {
        assert forall|k: int| 0 <= k < 3 implies p[70int + k] == (#[trigger] braces[k], false) by {
            assert(p[65int + (k + 5)] == (tail[k + 5], false));
        }
    }
    lemma_numbers();
    let within = met_in_three();
    let digit = Tree::One(digit_class(), false);
    row_is(d, p, 64, f, within, false);
    assert(passed(d, p, 64, f) == Some(64nat));
    lemma_digits_step(p, 54, low, high, 1, 2, within, false, Tree::Empty, 64);
    let many = before(digits_of(1, 2), Tree::Empty);
    let sign_one = Tree::One(sign_class(), false);
    lemma_pm_read(p, 50, within);
    lemma_step(p, 50, 54, 54, within, within, true, sign_one, sign_one, many, 64, within);
    row_is(d, p, 73, f, within, false);
    assert(passed(d, p, 73, f) == Some(73nat));
    lemma_digit_class_read(p, 65, within, f);
    lemma_count(p, 70, high);
    lemma_counted(p, 70, digit, 2, 2, 73);
    lemma_step(
        p,
        65,
        70,
        73,
        within,
        within,
        true,
        digit,
        digits_of(2, 2),
        Tree::Empty,
        73,
        within,
    );
    alternatives_is(d, p, 65, f, within);
    assert(alternatives(d, p, 65, f, within) == Some((two(), 73nat, within)));
    alternatives_is(d, p, 50, f, within);
    assert(alternatives(d, p, 50, f, within) == Some((power(), 73nat, within)));
    enclosed_is(d, p, 50, f, within);
    part_is(d, p, 49, f, met_in_two());
    assert(passed(d, p, 49, f) == Some(49nat));
    assert(opened(d, p, 49) == Some((Opened::Group(None), 50nat)));
    assert(passed(d, p, 74, f) == Some(74nat));
    assert(sign(p, 74) is None);
    row_is(d, p, 74, f, met_three(), false);
}

/// `([eE](…))?$`.
proof fn lemma_exponent_read(p: Quoted)
    requires
        p.len() == 77,
        stands_in(
            p,
            44,
            seq!['(', '[', 'e', 'E', ']'] + seq![
                '(',
                '[',
                '-',
                '+',
                ']',
                '[',
                '0',
                '-',
                '9',
                ']',
                '{',
                '1',
                ',',
                '2',
                '}',
                '|',
            ] + seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')'] + seq!['?', '$'],
        ),
    ensures
        row(Dialect::Kusto, p, 44, flat(), met_one(), false) == Some(
            (before(skippable(Some(2nat), Some(3nat)), ending()), p.len(), flat(), met_all()),
        ),
{
    let d = Dialect::Kusto;
    let f = flat();
    let head = seq!['(', '[', 'e', 'E', ']'];
    let inner = seq!['(', '[', '-', '+', ']', '[', '0', '-', '9', ']', '{', '1', ',', '2', '}', '|']
        + seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')'];
    let last = seq!['?', '$'];
    assert(inner.len() == 26);
    assert(head + seq![
        '(',
        '[',
        '-',
        '+',
        ']',
        '[',
        '0',
        '-',
        '9',
        ']',
        '{',
        '1',
        ',',
        '2',
        '}',
        '|',
    ] + seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')'] + last =~= head + inner + last);
    lemma_stands(p, 44, head + inner, last);
    lemma_stands(p, 44, head, inner);
    assert(p[44int + 0int] == (head[0], false));
    assert(p[44int + 1int] == (head[1], false));
    assert(p[44int + 2int] == (head[2], false));
    assert(p[44int + 3int] == (head[3], false));
    assert(p[44int + 4int] == (head[4], false));
    assert(p[49int + 0int] == (inner[0], false));
    assert(p[49int + 1int] == (inner[1], false));
    assert(at(p, 49) == Some('('));
    assert(at(p, 50) == Some('['));
    assert(p[49int + 25int] == (inner[25], false));
    assert(at(p, 74) == Some(')'));
    assert(p[75int + 0int] == (last[0], false));
    assert(p[75int + 1int] == (last[1], false));
    assert(inner =~= seq![
        '(',
        '[',
        '-',
        '+',
        ']',
        '[',
        '0',
        '-',
        '9',
        ']',
        '{',
        '1',
        ',',
        '2',
        '}',
        '|',
    ] + seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')']);
    lemma_power_read(p);
    let third = Tree::Group(Some(3nat), Box::new(power()));
    let within = met_in_two();
    lemma_step(
        p,
        49,
        74,
        74,
        within,
        met_three(),
        false,
        third,
        third,
        Tree::Empty,
        74,
        met_three(),
    );
    let e = Tree::One(e_class(), false);
    let tail = before(third, Tree::Empty);
    lemma_pair_read(p, 45, within, 'e', 'E', f);
    assert(e_class() =~= pair_class('e', 'E'));
    assert(passed(d, p, 49, f) == Some(49nat));
    assert(sign(p, 49) is None);
    lemma_step(p, 45, 49, 49, within, within, true, e, e, tail, 74, met_three());
    alternatives_is(d, p, 45, f, within);
    enclosed_is(d, p, 45, f, within);
    assert(alternatives(d, p, 45, f, within) == Some((exponent(Some(3nat)), 74nat, met_three())));
    part_is(d, p, 44, f, met_one());
    assert(passed(d, p, 44, f) == Some(44nat));
    assert(opened(d, p, 44) == Some((Opened::Group(None), 45nat)));
    let second = Tree::Group(Some(2nat), Box::new(exponent(Some(3nat))));
    assert(part(d, p, 44, f, met_one()) == Some((second, 75nat, met_all())));
    assert(passed(d, p, 75, f) == Some(75nat));
    assert(passed(d, p, 76, f) == Some(76nat));
    assert(sign(p, 75) == Some((0nat, Some(1nat), false, 76nat)));
    assert(!doubtful_brace(p, 76));
    assert(repeated(d, p, 75, f, second) == Some((skippable(Some(2nat), Some(3nat)), 76nat)));
    lemma_last(p, 76, met_all());
    lemma_step(
        p,
        44,
        75,
        76,
        met_one(),
        met_all(),
        false,
        second,
        skippable(Some(2nat), Some(3nat)),
        ending(),
        p.len(),
        met_all(),
    );
}

/// `([0-9]{1,15}|[0-9]{0,15}\.[0-9]{1,15})`.
proof fn lemma_mantissa_read(p: Quoted)
    requires
        stands_in(
            p,
            6,
            seq!['(', '[', '0', '-', '9', ']', '{', '1', ',', '1', '5', '}', '|'] + seq![
                '[',
                '0',
                '-',
                '9',
                ']',
                '{',
                '0',
                ',',
                '1',
                '5',
                '}',
            ] + seq!['\\', '.', '[', '0', '-', '9', ']', '{', '1', ',', '1', '5', '}', ')', '('],
        ),
    ensures
        part(Dialect::Kusto, p, 6, flat(), no_met()) == Some(
            (Tree::Group(Some(1nat), Box::new(mantissa())), 44nat, met_one()),
        ),
        repeated(Dialect::Kusto, p, 44, flat(), Tree::Group(Some(1nat), Box::new(mantissa())))
            == Some((Tree::Group(Some(1nat), Box::new(mantissa())), 44nat)),
{
    let d = Dialect::Kusto;
    let f = flat();
    let head = seq!['(', '[', '0', '-', '9', ']', '{', '1', ',', '1', '5', '}', '|'];
    let middle = seq!['[', '0', '-', '9', ']', '{', '0', ',', '1', '5', '}'];
    let tail = seq!['\\', '.', '[', '0', '-', '9', ']', '{', '1', ',', '1', '5', '}', ')', '('];
    lemma_stands(p, 6, head + middle, tail);
    lemma_stands(p, 6, head, middle);
    assert(head.len() == 13);
    assert(middle.len() == 11);
    assert(p[6int + 0int] == (head[0], false));
    assert(p[6int + 1int] == (head[1], false));
    assert(p[6int + 12int] == (head[12], false));
    assert(p[30int + 0int] == (tail[0], false));
    assert(p[30int + 1int] == (tail[1], false));
    assert(p[30int + 2int] == (tail[2], false));
    assert(p[30int + 13int] == (tail[13], false));
    assert(p[30int + 14int] == (tail[14], false));
    let class = seq!['[', '0', '-', '9', ']'];
    let (zero, one_digit, many) = (seq!['0'], seq!['1'], seq!['1', '5']);
    let from_one = seq!['{'] + one_digit + seq![','] + many + seq!['}'];
    let from_none = seq!['{'] + zero + seq![','] + many + seq!['}'];
    assert(head =~= seq!['('] + class + from_one + seq!['|']);
    assert(middle =~= class + from_none);
    assert(tail =~= seq!['\\', '.'] + class + from_one + seq![')', '(']);
    assert(stands_in(p, 7, class) && stands_in(p, 12, from_one)) by {
        lemma_stands(p, 6, seq!['('] + class + from_one, seq!['|']);
        lemma_stands(p, 6, seq!['('] + class, from_one);
        lemma_stands(p, 6, seq!['('], class);
    }
    assert(stands_in(p, 19, class) && stands_in(p, 24, from_none)) by {
        lemma_stands(p, 19, class, from_none);
    }
    assert(stands_in(p, 32, class) && stands_in(p, 37, from_one)) by {
        lemma_stands(p, 30, seq!['\\', '.'] + class + from_one, seq![')', '(']);
        lemma_stands(p, 30, seq!['\\', '.'] + class, from_one);
        lemma_stands(p, 30, seq!['\\', '.'], class);
    }
    lemma_numbers();
    let within = Met { groups: 1, ..no_met() };
    row_is(d, p, 43, f, within, false);
    assert(passed(d, p, 43, f) == Some(43nat));
    lemma_digits_step(p, 32, one_digit, many, 1, 15, within, false, Tree::Empty, 43);
    let dot = one('.', Case::Exact);
    lemma_dot_read(p, 30, within);
    lemma_step(p, 30, 32, 32, within, within, false, dot, dot, no_dot(), 43, within);
    lemma_digits_step(p, 19, zero, many, 0, 15, within, true, before(dot, no_dot()), 43);
    row_is(d, p, 18, f, within, false);
    assert(passed(d, p, 18, f) == Some(18nat));
    lemma_digits_step(p, 7, one_digit, many, 1, 15, within, true, Tree::Empty, 18);
    alternatives_is(d, p, 19, f, within);
    assert(alternatives(d, p, 19, f, within) == Some((with_dot(), 43nat, within)));
    alternatives_is(d, p, 7, f, within);
    assert(alternatives(d, p, 7, f, within) == Some((mantissa(), 43nat, within)));
    enclosed_is(d, p, 7, f, within);
    part_is(d, p, 6, f, no_met());
    assert(passed(d, p, 6, f) == Some(6nat));
    assert(opened(d, p, 6) == Some((Opened::Group(None), 7nat)));
    assert(passed(d, p, 44, f) == Some(44nat));
    assert(sign(p, 44) is None);
}

/// The one `\` of the real's shape.
pub(super) proof fn lemma_real_text()
    ensures
        unquoted(Dialect::Kusto, real_shape(), false) == Some(entries(real_shape())),
        real_shape().len() == 77,
{
    let d = Dialect::Kusto;
    let pat = real_shape();
    reveal_strlit(r"^[-+]?([0-9]{1,15}|[0-9]{0,15}\.[0-9]{1,15})([eE]([-+][0-9]{1,2}|[0-9]{2}))?$");
    let front = pat.take(30);
    let end = pat.skip(32);
    assert(pat =~= front + (seq!['\\', '.'] + end));
    assert forall|k: int| 0 <= k < front.len() implies front[k] != '\\' by {}
    assert forall|k: int| 0 <= k < end.len() implies end[k] != '\\' by {}
    lemma_plain_text(end);
    lemma_unquoted_escape('.', end);
    let more = seq!['\\', '.'] + end;
    lemma_unquoted_head(d, front, more);
    assert(entries(front) + entries(more) =~= entries(front + more));
}

/// The real's shape is read as its tree, with its three groups.
pub(super) proof fn lemma_real_read()
    ensures
        alternatives(Dialect::Kusto, entries(real_shape()), 0, flat(), no_met()) == Some(
            (
                after_start(real_shaped(Some(1nat), Some(2nat), Some(3nat))),
                entries(real_shape()).len(),
                met_all(),
            ),
        ),
{
    let pat = real_shape();
    reveal_strlit(r"^[-+]?([0-9]{1,15}|[0-9]{0,15}\.[0-9]{1,15})([eE]([-+][0-9]{1,2}|[0-9]{2}))?$");
    let p = entries(pat);
    assert(p.len() == 77);
    let front = pat.subrange(0, 6);
    assert(stands_in(p, 0, pat));
    assert(stands_in(p, 6, pat.subrange(6, 45))) by {
        assert forall|k: int| 0 <= k < 39 implies p[6int + k] == (#[trigger]
            pat.subrange(6, 45)[k],
            false,
        ) by {}
    }
    assert(pat.subrange(6, 45) =~= seq![
        '(',
        '[',
        '0',
        '-',
        '9',
        ']',
        '{',
        '1',
        ',',
        '1',
        '5',
        '}',
        '|',
    ] + seq!['[', '0', '-', '9', ']', '{', '0', ',', '1', '5', '}'] + seq![
        '\\',
        '.',
        '[',
        '0',
        '-',
        '9',
        ']',
        '{',
        '1',
        ',',
        '1',
        '5',
        '}',
        ')',
        '(',
    ]);
    assert(stands_in(p, 44, pat.subrange(44, 77))) by {
        assert forall|k: int| 0 <= k < 33 implies p[44int + k] == (#[trigger]
            pat.subrange(44, 77)[k],
            false,
        ) by {}
    }
    assert(pat.subrange(44, 77) =~= seq!['(', '[', 'e', 'E', ']'] + seq![
        '(',
        '[',
        '-',
        '+',
        ']',
        '[',
        '0',
        '-',
        '9',
        ']',
        '{',
        '1',
        ',',
        '2',
        '}',
        '|',
    ] + seq!['[', '0', '-', '9', ']', '{', '2', '}', ')', ')'] + seq!['?', '$']);
    lemma_mantissa_read(p);
    lemma_exponent_read(p);
    lemma_real_front(p);
}

/// `^[-+]?` in front of the groups.
proof fn lemma_real_front(p: Quoted)
    requires
        p.len() == 77,
        p[0int] == ('^', false),
        p[1int] == ('[', false),
        p[2int] == ('-', false),
        p[3int] == ('+', false),
        p[4int] == (']', false),
        p[5int] == ('?', false),
        p[6int] == ('(', false),
        p[7int] == ('[', false),
        part(Dialect::Kusto, p, 6, flat(), no_met()) == Some(
            (Tree::Group(Some(1nat), Box::new(mantissa())), 44nat, met_one()),
        ),
        repeated(Dialect::Kusto, p, 44, flat(), Tree::Group(Some(1nat), Box::new(mantissa())))
            == Some((Tree::Group(Some(1nat), Box::new(mantissa())), 44nat)),
        row(Dialect::Kusto, p, 44, flat(), met_one(), false) == Some(
            (before(skippable(Some(2nat), Some(3nat)), ending()), p.len(), flat(), met_all()),
        ),
    ensures
        alternatives(Dialect::Kusto, p, 0, flat(), no_met()) == Some(
            (after_start(real_shaped(Some(1nat), Some(2nat), Some(3nat))), p.len(), met_all()),
        ),
{
    let f = flat();
    let met = no_met();
    let group = Tree::Group(Some(1nat), Box::new(mantissa()));
    let behind = before(skippable(Some(2nat), Some(3nat)), ending());
    lemma_step(p, 6, 44, 44, met, met_one(), false, group, group, behind, p.len(), met_all());
    assert(stands_in(p, 1, sign_text())) by {
        assert forall|k: int| 0 <= k < 5 implies p[1int + k] == (#[trigger]
            sign_text()[k],
            false,
        ) by {}
    }
    lemma_sign_part(p, 1, met, f);
    let sign_one = Tree::One(sign_class(), false);
    let tail = before(group, behind);
    lemma_step(p, 1, 5, 6, met, met, false, sign_one, maybe_sign(), tail, p.len(), met_all());
    lemma_start(p, real_shaped(Some(1nat), Some(2nat), Some(3nat)), met_all());
}

/// Engines agree on that tree, and its groups stay where they are asked for.
pub(super) proof fn lemma_real_kept(
    of: Kept,
    first: Option<nat>,
    second: Option<nat>,
    third: Option<nat>,
)
    requires
        first == kept(of, Seq::empty(), 1),
        second == kept(of, Seq::empty(), 2),
        third == kept(of, Seq::empty(), 3),
    ensures
        agreed(Dialect::Kusto, after_start(real_shaped(first, second, third))),
        keeping(of, Seq::empty(), after_start(real_shaped(Some(1nat), Some(2nat), Some(3nat))))
            == after_start(real_shaped(first, second, third)),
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
    lemma_kept_class(Tree::One(e_class(), false), of, 0, Some(1), How::Greedy);
    lemma_kept_class(digit, of, 0, Some(15nat), How::Greedy);
    lemma_kept_class(digit, of, 1, Some(15nat), How::Greedy);
    lemma_kept_class(digit, of, 1, Some(2nat), How::Greedy);
    lemma_kept_class(digit, of, 2, Some(2nat), How::Greedy);
    let dot = one('.', Case::Exact);
    assert(agreed(d, dot) && keeping(of, names, dot) == dot);
    assert(agreed(d, no_dot()) && keeping(of, names, no_dot()) == no_dot());
    let dotted = before(dot, no_dot());
    assert(agreed(d, dotted) && keeping(of, names, dotted) == dotted);
    assert(agreed(d, with_dot()) && keeping(of, names, with_dot()) == with_dot());
    assert(agreed(d, mantissa()) && keeping(of, names, mantissa()) == mantissa());
    let power_digits = before(digits_of(1, 2), Tree::Empty);
    assert(agreed(d, power_digits) && keeping(of, names, power_digits) == power_digits);
    assert(agreed(d, signed()) && keeping(of, names, signed()) == signed());
    assert(agreed(d, two()) && keeping(of, names, two()) == two());
    assert(agreed(d, power()) && keeping(of, names, power()) == power());
    assert(agreed(d, ending()) && keeping(of, names, ending()) == ending());
    lemma_real_kept_groups(of, first, second, third);
}

proof fn lemma_real_kept_groups(
    of: Kept,
    first: Option<nat>,
    second: Option<nat>,
    third: Option<nat>,
)
    requires
        first == kept(of, Seq::empty(), 1),
        second == kept(of, Seq::empty(), 2),
        third == kept(of, Seq::empty(), 3),
        agreed(Dialect::Kusto, power()),
        keeping(of, Seq::empty(), power()) == power(),
        agreed(Dialect::Kusto, mantissa()),
        keeping(of, Seq::empty(), mantissa()) == mantissa(),
        agreed(Dialect::Kusto, ending()),
        keeping(of, Seq::empty(), ending()) == ending(),
        agreed(Dialect::Kusto, Tree::One(e_class(), false)),
        keeping(of, Seq::empty(), Tree::One(e_class(), false)) == Tree::One(e_class(), false),
        agreed(Dialect::Kusto, maybe_sign()),
        keeping(of, Seq::empty(), maybe_sign()) == maybe_sign(),
        agreed(Dialect::Kusto, Tree::Empty),
        keeping(of, Seq::empty(), Tree::Empty) == Tree::Empty,
        agreed(Dialect::Kusto, Tree::At(Place::Start)),
        keeping(of, Seq::empty(), Tree::At(Place::Start)) == Tree::At(Place::Start),
    ensures
        agreed(Dialect::Kusto, after_start(real_shaped(first, second, third))),
        keeping(of, Seq::empty(), after_start(real_shaped(Some(1nat), Some(2nat), Some(3nat))))
            == after_start(real_shaped(first, second, third)),
{
    let d = Dialect::Kusto;
    let names = Seq::<(Text, nat)>::empty();
    let e = Tree::One(e_class(), false);
    let g3 = Tree::Group(third, Box::new(power()));
    assert(agreed(d, g3) && keeping(of, names, Tree::Group(Some(3nat), Box::new(power()))) == g3);
    let tail = before(g3, Tree::Empty);
    assert(agreed(d, tail) && keeping(
        of,
        names,
        before(Tree::Group(Some(3nat), Box::new(power())), Tree::Empty),
    ) == tail);
    assert(agreed(d, exponent(third)) && keeping(of, names, exponent(Some(3nat))) == exponent(
        third,
    ));
    let g2 = Tree::Group(second, Box::new(exponent(third)));
    assert(agreed(d, g2) && keeping(
        of,
        names,
        Tree::Group(Some(2nat), Box::new(exponent(Some(3nat)))),
    ) == g2);
    let optional = skippable(second, third);
    assert(agreed(d, optional) && keeping(of, names, skippable(Some(2nat), Some(3nat)))
        == optional);
    let behind = before(optional, ending());
    assert(agreed(d, behind) && keeping(
        of,
        names,
        before(skippable(Some(2nat), Some(3nat)), ending()),
    ) == behind);
    let g1 = Tree::Group(first, Box::new(mantissa()));
    assert(agreed(d, g1) && keeping(of, names, Tree::Group(Some(1nat), Box::new(mantissa())))
        == g1);
    let after = before(g1, behind);
    assert(agreed(d, after) && keeping(
        of,
        names,
        before(
            Tree::Group(Some(1nat), Box::new(mantissa())),
            before(skippable(Some(2nat), Some(3nat)), ending()),
        ),
    ) == after);
    assert(agreed(d, real_shaped(first, second, third)) && keeping(
        of,
        names,
        real_shaped(Some(1nat), Some(2nat), Some(3nat)),
    ) == real_shaped(first, second, third));
}

/// A plain `real` has the shape of one.
pub(super) proof fn lemma_real_found(asks: Asks, s: Text)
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
    lemma_real_text();
    lemma_real_read();
    lemma_real_kept(of, first, second, third);
    let st = fresh(
        0,
        if asks is First {
            met.groups
        } else {
            0
        },
    );
    let y = lemma_real_path(first, second, third, s, st);
    lemma_found(
        real_shape(),
        real_shaped(Some(1nat), Some(2nat), Some(3nat)),
        real_shaped(first, second, third),
        met,
        asks,
        s,
        y,
    );
}

} // verus!
