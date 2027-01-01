//! The same for `real`: digits with a `.` and an exponent or neither, hexadecimal digits,
//! `inf` and `nan`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// Where the exponent that may stand at a place ends; the place itself where none does.
pub open spec fn exponent_end(s: Text, at: nat) -> nat {
    if at < s.len() && (s[at as int] == 'e' || s[at as int] == 'E') {
        let from = if at + 1 < s.len() && (s[at + 1int] == '-' || s[at + 1int] == '+') {
            at + 2
        } else {
            at + 1
        };
        from + span(digit_class(), false, s, from)
    } else {
        at
    }
}

/// Where the longest digits and exponent that start at a place end.
pub open spec fn tail_end(s: Text, at: nat) -> nat {
    let n = span(digit_class(), false, s, at);
    if n == 0 {
        at
    } else {
        exponent_end(s, at + n)
    }
}

/// The exponent or none: every place from its end back to where it may start, but for those
/// it has none.
proof fn lemma_exponent(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        st.at <= exponent_end(s, st.at) <= s.len(),
        outcomes(before(maybe(exponent_row()), Tree::Empty), s, st) == range_down(
            st,
            st.at as int,
            exponent_end(s, st.at) as int,
            None,
        ),
{
    let item = exponent_row();
    let e = Tree::One(e_class(), false);
    let digits_then = before(any_digits(), Tree::Empty);
    let tail = before(maybe_sign(), digits_then);
    let end = exponent_end(s, st.at) as int;
    let has = st.at < s.len() && (s[st.at as int] == 'e' || s[st.at as int] == 'E');
    lemma_one_of(e_class(), false, s, st);
    if st.at < s.len() {
        lemma_pair_takes('e', 'E', s[st.at as int]);
        assert(e_class() =~= pair_class('e', 'E'));
    }
    assert(outcomes(item, s, st) == each(outcomes(e, s, st), and_then(tail, s)));
    if has {
        let x = moved(st, 1);
        lemma_each_one(x, and_then(tail, s));
        assert(outcomes(item, s, st) == outcomes(tail, s, x));
        lemma_maybe_sign(s, x);
        assert(outcomes(tail, s, x) == each(
            outcomes(maybe_sign(), s, x),
            and_then(digits_then, s),
        ));
        lemma_star_alone(digit_class(), s, x);
        lemma_span(digit_class(), false, s, x.at);
        if x.at < s.len() && (s[x.at as int] == '-' || s[x.at as int] == '+') {
            let y = moved(st, 2);
            assert(moved(x, 1) == y);
            lemma_star_alone(digit_class(), s, y);
            lemma_span(digit_class(), false, s, y.at);
            lemma_takes(s[x.at as int]);
            assert(span(digit_class(), false, s, x.at) == 0);
            assert(seq![y, x] =~= seq![y] + seq![x]);
            lemma_each_joined(seq![y], seq![x], and_then(digits_then, s));
            lemma_each_one(y, and_then(digits_then, s));
            lemma_each_one(x, and_then(digits_then, s));
            lemma_down_same(st, y, y.at as int, end);
            lemma_down_same(st, x, x.at as int, x.at as int);
            lemma_ranges_meet(st, x.at as int, x.at as int, end);
        } else {
            lemma_each_one(x, and_then(digits_then, s));
            lemma_down_same(st, x, x.at as int, end);
        }
        assert(outcomes(item, s, st) == range_down(st, st.at + 1int, end, None));
    } else {
        lemma_each_none(and_then(tail, s));
        assert(range_down(st, st.at + 1int, end, None) =~= Seq::<State>::empty());
        assert(outcomes(item, s, st) == range_down(st, st.at + 1int, end, None));
    }
    assert forall|i: int| 0 <= i < outcomes(item, s, st).len() implies st.at < (#[trigger] outcomes(
        item,
        s,
        st,
    )[i]).at <= s.len() by {
        lemma_range_at(st, st.at + 1int, end, i);
    }
    lemma_maybe_item(item, s, st);
    assert(there(st, st.at as int, None) == st);
    assert(range_down(st, st.at as int, st.at as int, None) =~= seq![st]) by {
        assert(range_down(st, st.at as int, st.at - 1, None) =~= Seq::<State>::empty());
    }
    lemma_ranges_meet(st, st.at as int, st.at as int, end);
    assert(outcomes(before(maybe(exponent_row()), Tree::Empty), s, st) == each(
        outcomes(maybe(exponent_row()), s, st),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(outcomes(maybe(exponent_row()), s, st), s);
}

/// Places where digits go on have no exponent behind them.
proof fn lemma_no_exponent(s: Text, st: State, low: int, high: int)
    requires
        0 <= low,
        high < s.len(),
        forall|k: int| low <= k <= high ==> is_digit(#[trigger] s[k]),
    ensures
        each(
            range_down(st, low, high, None),
            and_then(before(maybe(exponent_row()), Tree::Empty), s),
        ) == range_down(st, low, high, None),
    decreases high - low + 1,
{
    let then = and_then(before(maybe(exponent_row()), Tree::Empty), s);
    let of = range_down(st, low, high, None);
    assert forall|i: int| 0 <= i < of.len() implies then(#[trigger] of[i]) == seq![of[i]] by {
        lemma_range_at(st, low, high, i);
        let x = of[i];
        assert(is_digit(s[high - i]));
        lemma_exponent(s, x);
        assert(exponent_end(s, x.at) == x.at);
        assert(range_down(x, x.at as int, x.at - 1, None) =~= Seq::<State>::empty());
        assert(range_down(x, x.at as int, x.at as int, None) =~= seq![there(x, x.at as int, None)]);
        assert(there(x, x.at as int, None) == x);
        assert(then(x) == outcomes(before(maybe(exponent_row()), Tree::Empty), s, x));
    }
    lemma_each_kept(of, then);
}

/// `[0-9]+` and the exponent: one range.
proof fn lemma_number_tail(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        st.at <= tail_end(s, st.at) <= s.len(),
        outcomes(number_tail(), s, st) == range_down(
            st,
            st.at + 1int,
            tail_end(s, st.at) as int,
            None,
        ),
{
    let rest = before(maybe(exponent_row()), Tree::Empty);
    let then = and_then(rest, s);
    let n = span(digit_class(), false, s, st.at);
    let far = (st.at + n) as int;
    let end = tail_end(s, st.at) as int;
    lemma_span(digit_class(), false, s, st.at);
    lemma_digits(s, st);
    assert(outcomes(digit_row(), s, st) == each(
        outcomes(digits(), s, st),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(outcomes(digits(), s, st), s);
    assert(outcomes(number_tail(), s, st) == each(outcomes(digits(), s, st), then));
    if n > 0 {
        let x = there(st, far, None);
        let others = range_down(st, st.at + 1int, far - 1, None);
        assert forall|k: int| st.at + 1 <= k <= far - 1 implies is_digit(#[trigger] s[k]) by {
            assert(takes(digit_class(), false, s[k]));
            lemma_takes(s[k]);
        }
        lemma_no_exponent(s, st, st.at + 1int, far - 1);
        lemma_each_joined(seq![x], others, then);
        lemma_each_one(x, then);
        lemma_exponent(s, x);
        lemma_down_same(st, x, x.at as int, end);
        lemma_ranges_meet(st, st.at + 1int, far - 1, end);
    } else {
        lemma_each_none(then);
        assert(range_down(st, st.at + 1int, end, None) =~= Seq::<State>::empty());
        assert(range_down(st, st.at + 1int, far, None) =~= Seq::<State>::empty());
    }
}

/// `[0-9]*\.` leads behind the `.` that stands behind the digits, where one does.
proof fn lemma_dot_row(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        ({
            let far = (st.at + span(digit_class(), false, s, st.at)) as int;
            outcomes(dot_row(), s, st) == if far < s.len() && s[far] == '.' {
                seq![there(st, far + 1, None)]
            } else {
                Seq::<State>::empty()
            }
        }),
{
    let n = span(digit_class(), false, s, st.at);
    let far = (st.at + n) as int;
    let dot = before(one('.', Case::Exact), Tree::Empty);
    let then = and_then(dot, s);
    lemma_span(digit_class(), false, s, st.at);
    lemma_greedy(digit_class(), false, s, st, None, false);
    assert(outcomes(dot_row(), s, st) == each(outcomes(any_digits(), s, st), then));
    let x = there(st, far, None);
    let others = range_down(st, st.at as int, far - 1, None);
    assert forall|y: State| y.at < s.len() implies #[trigger] then(y) == if s[y.at as int] == '.' {
        seq![moved(y, 1)]
    } else {
        Seq::<State>::empty()
    } by {
        lemma_one_taken('.', s[y.at as int]);
        let item = one('.', Case::Exact);
        assert(outcomes(dot, s, y) == each(outcomes(item, s, y), and_then(Tree::Empty, s)));
        lemma_each_empty(outcomes(item, s, y), s);
    }
    assert forall|k: int| st.at <= k < far implies #[trigger] s[k] != '.' by {
        assert(takes(digit_class(), false, s[k]));
        lemma_takes(s[k]);
    }
    lemma_no_dot(s, st, st.at as int, far - 1);
    lemma_each_joined(seq![x], others, then);
    lemma_each_one(x, then);
    if far < s.len() && s[far] == '.' {
        assert(moved(x, 1) == there(st, far + 1, None));
        assert(then(x) + Seq::<State>::empty() =~= then(x));
    } else {
        if far == s.len() {
            let item = one('.', Case::Exact);
            assert(outcomes(item, s, x) == Seq::<State>::empty());
            assert(outcomes(dot, s, x) == each(outcomes(item, s, x), and_then(Tree::Empty, s)));
            lemma_each_none(and_then(Tree::Empty, s));
        }
        assert(then(x) == Seq::<State>::empty());
        assert(Seq::<State>::empty() + Seq::<State>::empty() =~= Seq::<State>::empty());
    }
}

/// Places where no `.` stands lead nowhere.
proof fn lemma_no_dot(s: Text, st: State, low: int, high: int)
    requires
        0 <= low,
        high < s.len(),
        forall|k: int| low <= k <= high ==> #[trigger] s[k] != '.',
    ensures
        each(
            range_down(st, low, high, None),
            and_then(before(one('.', Case::Exact), Tree::Empty), s),
        ) == Seq::<State>::empty(),
    decreases high - low + 1,
{
    let dot = before(one('.', Case::Exact), Tree::Empty);
    let then = and_then(dot, s);
    if low <= high {
        let x = there(st, high, None);
        let item = one('.', Case::Exact);
        lemma_no_dot(s, st, low, high - 1);
        lemma_each_joined(seq![x], range_down(st, low, high - 1, None), then);
        lemma_each_one(x, then);
        assert(s[high] != '.');
        lemma_one_taken('.', s[high]);
        assert(outcomes(item, s, x) == Seq::<State>::empty());
        assert(outcomes(dot, s, x) == each(outcomes(item, s, x), and_then(Tree::Empty, s)));
        lemma_each_none(and_then(Tree::Empty, s));
        assert(Seq::<State>::empty() + Seq::<State>::empty() =~= Seq::<State>::empty());
    } else {
        lemma_each_none(then);
    }
}

/// Where the ends of a mantissa that starts at a place lie: from the next place to `high1`,
/// and from `low2` to `high2` behind a `.`.
pub open spec fn mantissa_high1(s: Text, at: nat) -> nat {
    let far = at + span(digit_class(), false, s, at);
    if far < s.len() && s[far as int] == '.' {
        far
    } else {
        tail_end(s, at)
    }
}

pub open spec fn mantissa_low2(s: Text, at: nat) -> int {
    let far = at + span(digit_class(), false, s, at);
    if far < s.len() && s[far as int] == '.' {
        far + 2int
    } else {
        tail_end(s, at) + 1int
    }
}

pub open spec fn mantissa_high2(s: Text, at: nat) -> nat {
    let far = at + span(digit_class(), false, s, at);
    if far < s.len() && s[far as int] == '.' {
        tail_end(s, far + 1)
    } else {
        tail_end(s, at)
    }
}

/// A mantissa's tree leads to the ends behind the `.` first, and then to those without it.
proof fn lemma_mantissa(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        mantissa_high1(s, st.at) <= s.len(),
        mantissa_high2(s, st.at) <= s.len(),
        mantissa_high1(s, st.at) < mantissa_low2(s, st.at),
        outcomes(mantissa_row(), s, st) == range_down(
            st,
            mantissa_low2(s, st.at),
            mantissa_high2(s, st.at) as int,
            None,
        ) + range_down(st, st.at + 1int, mantissa_high1(s, st.at) as int, None),
{
    let n = span(digit_class(), false, s, st.at);
    let far = (st.at + n) as int;
    let tail = number_tail();
    let then = and_then(tail, s);
    let dot = far < s.len() && s[far] == '.';
    let item = dot_row();
    lemma_span(digit_class(), false, s, st.at);
    lemma_dot_row(s, st);
    assert forall|i: int| 0 <= i < outcomes(item, s, st).len() implies st.at < (#[trigger] outcomes(
        item,
        s,
        st,
    )[i]).at <= s.len() by {}
    lemma_maybe_item(item, s, st);
    assert(outcomes(mantissa_row(), s, st) == each(outcomes(maybe(item), s, st), then));
    lemma_number_tail(s, st);
    if dot {
        let y = there(st, far + 1, None);
        lemma_number_tail(s, y);
        lemma_each_joined(seq![y], seq![st], then);
        lemma_each_one(y, then);
        lemma_each_one(st, then);
        lemma_down_same(st, y, far + 2, tail_end(s, y.at) as int);
        // Without the `.` the digits end where it stands.
        lemma_takes('.');
        assert(tail_end(s, st.at) == far) by {
            if n > 0 {
                assert(exponent_end(s, far as nat) == far);
            }
        }
    } else {
        assert(Seq::<State>::empty() + seq![st] =~= seq![st]);
        lemma_each_one(st, then);
        let end = tail_end(s, st.at) as int;
        assert(range_down(st, end + 1, end, None) =~= Seq::<State>::empty());
        assert(Seq::<State>::empty() + range_down(st, st.at + 1int, end, None) =~= range_down(
            st,
            st.at + 1int,
            end,
            None,
        ));
    }
}

/// Where the ends of a real behind its sign lie, as two ranges: `real_low1..=real_high1`
/// and, further on, `real_low2..=real_high2`.
pub open spec fn real_named(s: Text, at: nat) -> bool {
    word_at(s, at as int, inf_word()) || word_at(s, at as int, nan_word())
}

pub open spec fn real_hex(s: Text, at: nat) -> bool {
    at + 2 <= s.len() && s[at as int] == '0' && (s[at + 1int] == 'x' || s[at + 1int] == 'X')
}

pub open spec fn real_low1(s: Text, at: nat) -> int {
    if real_named(s, at) {
        at + 3int
    } else {
        at + 1int
    }
}

pub open spec fn real_high1(s: Text, at: nat) -> int {
    if real_named(s, at) {
        at + 3int
    } else if real_hex(s, at) {
        number_end(s, at) as int
    } else {
        mantissa_high1(s, at) as int
    }
}

pub open spec fn real_low2(s: Text, at: nat) -> int {
    if real_named(s, at) || real_hex(s, at) {
        real_high1(s, at) + 1
    } else {
        mantissa_low2(s, at)
    }
}

pub open spec fn real_high2(s: Text, at: nat) -> int {
    if real_named(s, at) || real_hex(s, at) {
        real_high1(s, at)
    } else {
        mantissa_high2(s, at) as int
    }
}

/// Behind the sign: every end of a real, the further range first.
proof fn lemma_real_either(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        real_high1(s, st.at) <= s.len(),
        real_high2(s, st.at) <= s.len(),
        real_high1(s, st.at) < real_low2(s, st.at),
        outcomes(real_either(), s, st) == range_down(
            st,
            real_low2(s, st.at),
            real_high2(s, st.at),
            None,
        ) + range_down(st, real_low1(s, st.at), real_high1(s, st.at), None),
{
    let at = st.at;
    let inf = word_at(s, at as int, inf_word());
    let nan = word_at(s, at as int, nan_word());
    let hex = real_hex(s, at);
    let names = outcomes(name_row(), s, st);
    let mant = outcomes(mantissa_row(), s, st);
    let hexes = outcomes(hex_row(), s, st);
    let both = Tree::Either(Box::new(mantissa_row()), Box::new(name_row()));
    lemma_word_outcomes(inf_word(), s, st);
    lemma_word_outcomes(nan_word(), s, st);
    assert(names == outcomes(word_row(inf_word()), s, st) + outcomes(word_row(nan_word()), s, st));
    assert(outcomes(both, s, st) == mant + names);
    assert(outcomes(real_either(), s, st) == hexes + outcomes(both, s, st));
    lemma_mantissa(s, st);
    lemma_either_number(s, st);
    lemma_digits(s, st);
    lemma_span(digit_class(), false, s, at);
    assert(outcomes(either_number(), s, st) == hexes + outcomes(digit_row(), s, st));
    let n = span(digit_class(), false, s, at);
    // A name starts with a letter, which no number does.
    if inf {
        assert(s[at + 0int] == inf_word()[0].0 || s[at + 0int] == inf_word()[0].1);
    }
    if nan {
        assert(s[at + 0int] == nan_word()[0].0 || s[at + 0int] == nan_word()[0].1);
    }
    if inf || nan {
        lemma_takes(s[at as int]);
        assert(n == 0);
        assert(!hex);
        assert(number_end(s, at) == at);
        assert(tail_end(s, at) == at);
    }
    if hex {
        lemma_takes(s[at as int]);
        lemma_takes(s[at + 1int]);
        assert(span(digit_class(), false, s, at + 1) == 0);
        assert(n == 1);
        assert(tail_end(s, at) == at + 1);
        assert(range_down(st, at + 2int, at + 1int, None) =~= Seq::<State>::empty());
        assert(mant =~= range_down(st, at + 1int, at + 1int, None));
        assert(outcomes(digit_row(), s, st) == mant);
        assert(names =~= Seq::<State>::empty());
        assert(hexes + (mant + names) =~= hexes + outcomes(digit_row(), s, st));
        let end = number_end(s, at) as int;
        assert(range_down(st, end + 1, end, None) =~= Seq::<State>::empty());
        assert(Seq::<State>::empty() + range_down(st, at + 1int, end, None) =~= range_down(
            st,
            at + 1int,
            end,
            None,
        ));
    } else {
        // The digits alone are all that a number takes, so no hexadecimal one stands.
        assert(number_end(s, at) == at + n);
        assert(outcomes(either_number(), s, st) == outcomes(digit_row(), s, st));
        assert((hexes + outcomes(digit_row(), s, st)).len() == outcomes(digit_row(), s, st).len());
        assert(hexes =~= Seq::<State>::empty());
        if inf || nan {
            let x = at + 3int;
            assert(inf ==> !nan) by {
                if inf && nan {
                    assert(s[at + 0int] == nan_word()[0].0 || s[at + 0int] == nan_word()[0].1);
                }
            }
            assert(range_down(st, x, x - 1, None) =~= Seq::<State>::empty());
            assert(range_down(st, x, x, None) =~= seq![there(st, x, None)]);
            assert(range_down(st, x + 1, x, None) =~= Seq::<State>::empty());
            assert(range_down(st, at + 1int, at as int, None) =~= Seq::<State>::empty());
            assert(mant =~= Seq::<State>::empty()) by {
                lemma_takes(s[at as int]);
                assert(mantissa_high1(s, at) == at);
                assert(mantissa_high2(s, at) == at);
                assert(mantissa_low2(s, at) == at + 1);
                assert(range_down(st, at + 1int, at as int, None) =~= Seq::<State>::empty());
            }
            assert(hexes + (mant + names) =~= names);
            assert(names =~= range_down(st, x, x, None));
        } else {
            assert(names =~= Seq::<State>::empty());
            assert(hexes + (mant + names) =~= mant);
        }
    }
}

/// Digits and an exponent behind a place end where `is_exponent` says.
proof fn lemma_exponent_part(s: Text, at: nat, t: int)
    requires
        at <= t <= s.len(),
    ensures
        t == at || is_exponent(s.subrange(at as int, t)) ==> at <= t <= exponent_end(s, at),
        at < t <= exponent_end(s, at) ==> is_exponent(s.subrange(at as int, t)),
{
    let x = s.subrange(at as int, t);
    if t > at {
        assert(x[0] == s[at as int]);
        let r = x.skip(1);
        let sign = at + 1 < s.len() && (s[at + 1int] == '-' || s[at + 1int] == '+');
        let from = if sign {
            at + 2
        } else {
            at + 1
        };
        if r.len() > 0 {
            assert(r[0] == s[at + 1int]);
        }
        lemma_span(digit_class(), false, s, from);
        let n = span(digit_class(), false, s, from);
        assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
            lemma_takes(c);
        }
        if is_exponent(x) {
            let first = 1 + signs(r);
            if t > from + n {
                let k = from + n - at;
                assert(x[k] == s[(from + n) as int]);
                assert(is_digit(x[k]));
            }
        }
        if t <= exponent_end(s, at) {
            assert forall|k: int| 1 + signs(r) <= k < x.len() implies is_digit(#[trigger] x[k]) by {
                assert(x[k] == s[at + k]);
                assert(takes(digit_class(), false, s[at + k]));
            }
        }
    }
}

/// Digits and an exponent behind them end in the nearer range, or in the further.
proof fn lemma_plain_ends(s: Text, at: nat, t: int, k: int)
    requires
        at <= t <= s.len(),
        0 <= k <= t - at,
        is_decimal(s.subrange(at as int, t).take(k)),
        k == t - at || is_exponent(s.subrange(at as int, t).skip(k)),
    ensures
        at + 1 <= t <= mantissa_high1(s, at) || mantissa_low2(s, at) <= t <= mantissa_high2(s, at),
{
    let u = s.subrange(at as int, t);
    let n = span(digit_class(), false, s, at);
    let far = (at + n) as int;
    let dot = far < s.len() && s[far] == '.';
    lemma_span(digit_class(), false, s, at);
    assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
        lemma_takes(c);
    }
    let m = if dot {
        span(digit_class(), false, s, (far + 1) as nat)
    } else {
        0
    };
    if dot {
        lemma_span(digit_class(), false, s, (far + 1) as nat);
        assert(exponent_end(s, far as nat) == far);
    }
    let head = u.take(k);
    assert(u.skip(k) =~= s.subrange(at + k, t));
    if k < u.len() {
        assert(u.skip(k)[0] == s[at + k]);
    }
    lemma_exponent_part(s, (at + k) as nat, t);
    assert forall|i: int| at <= i < at + k implies is_digit(#[trigger] s[i]) by {
        assert(head[i - at] == s[i]);
    }
    if k > n {
        assert(is_digit(s[far]));
    }
    if k < n {
        assert(takes(digit_class(), false, s[at + k]));
        assert(k == u.len());
    }
}

/// So do digits with a `.` in front, and an exponent.
proof fn lemma_dotted_ends(s: Text, at: nat, t: int, k: int)
    requires
        at <= t <= s.len(),
        0 <= k <= t - at,
        is_mantissa(s.subrange(at as int, t).take(k)),
        !is_decimal(s.subrange(at as int, t).take(k)),
        k == t - at || is_exponent(s.subrange(at as int, t).skip(k)),
    ensures
        at + 1 <= t <= mantissa_high1(s, at) || mantissa_low2(s, at) <= t <= mantissa_high2(s, at),
{
    let u = s.subrange(at as int, t);
    let n = span(digit_class(), false, s, at);
    let far = (at + n) as int;
    let dot = far < s.len() && s[far] == '.';
    lemma_span(digit_class(), false, s, at);
    assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
        lemma_takes(c);
    }
    let m = if dot {
        span(digit_class(), false, s, (far + 1) as nat)
    } else {
        0
    };
    if dot {
        lemma_span(digit_class(), false, s, (far + 1) as nat);
        assert(exponent_end(s, far as nat) == far);
    }
    let head = u.take(k);
    assert(u.skip(k) =~= s.subrange(at + k, t));
    if k < u.len() {
        assert(u.skip(k)[0] == s[at + k]);
    }
    lemma_exponent_part(s, (at + k) as nat, t);
    let d = choose|d: int|
        0 <= d < head.len() && #[trigger] head[d] == '.' && (forall|i: int|
            0 <= i < d ==> is_digit(#[trigger] head[i])) && is_decimal(head.skip(d + 1));
    assert(head[d] == s[at + d]);
    if d < n {
        assert(takes(digit_class(), false, s[at + d]));
    }
    if d > n {
        assert(head[n as int] == s[far]);
        assert(is_digit(head[n as int]));
    }
    assert(d == n);
    let j = k - d - 1;
    assert forall|i: int| far + 1 <= i < at + k implies is_digit(#[trigger] s[i]) by {
        assert(head.skip(d + 1)[i - far - 1] == s[i]);
    }
    if j > m {
        assert(is_digit(s[far + 1 + m]));
    }
    if j < m {
        assert(takes(digit_class(), false, s[at + k]));
        assert(k == u.len());
    }
}

/// Each end in either range is a mantissa's, with its exponent.
proof fn lemma_decimal_ends(s: Text, at: nat, t: int)
    requires
        at <= t <= s.len(),
        at + 1 <= t <= mantissa_high1(s, at) || mantissa_low2(s, at) <= t <= mantissa_high2(s, at),
    ensures
        is_decimal_real(s.subrange(at as int, t)),
{
    let u = s.subrange(at as int, t);
    let n = span(digit_class(), false, s, at);
    let far = (at + n) as int;
    let dot = far < s.len() && s[far] == '.';
    lemma_span(digit_class(), false, s, at);
    assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
        lemma_takes(c);
    }
    let m = if dot {
        span(digit_class(), false, s, (far + 1) as nat)
    } else {
        0
    };
    if dot {
        lemma_span(digit_class(), false, s, (far + 1) as nat);
        assert(exponent_end(s, far as nat) == far);
    }
    // The longest digits before the end, and the exponent behind them.

    let behind = dot && far + 2 <= t;
    let stop = if behind {
        far + 1 + m
    } else {
        far
    };
    let k = if t <= stop {
        t - at
    } else {
        stop - at
    };
    assert(0 <= k <= u.len());
    let head = u.take(k);
    assert(u.skip(k) =~= s.subrange(at + k, t));
    if k < u.len() {
        lemma_exponent_part(s, (at + k) as nat, t);
    }
    if behind {
        let d = n as int;
        assert(head[d] == s[far]);
        assert forall|i: int| 0 <= i < d implies is_digit(#[trigger] head[i]) by {
            assert(head[i] == s[at + i]);
            assert(takes(digit_class(), false, s[at + i]));
        }
        assert forall|i: int| 0 <= i < head.skip(d + 1).len() implies is_digit(
            #[trigger] head.skip(d + 1)[i],
        ) by {
            assert(head.skip(d + 1)[i] == s[far + 1 + i]);
            assert(takes(digit_class(), false, s[far + 1 + i]));
        }
        assert(is_mantissa(head));
    } else {
        assert forall|i: int| 0 <= i < head.len() implies is_digit(#[trigger] head[i]) by {
            assert(head[i] == s[at + i]);
            assert(takes(digit_class(), false, s[at + i]));
        }
        assert(is_decimal(head));
    }
}

/// A mantissa with its exponent ends in one of the two ranges.
proof fn lemma_decimal_part(s: Text, at: nat, t: int)
    requires
        at <= t <= s.len(),
    ensures
        is_decimal_real(s.subrange(at as int, t)) <==> at + 1 <= t <= mantissa_high1(s, at)
            || mantissa_low2(s, at) <= t <= mantissa_high2(s, at),
{
    let u = s.subrange(at as int, t);
    if is_decimal_real(u) {
        let k = choose|k: int|
            0 <= k <= u.len() && is_mantissa(#[trigger] u.take(k)) && (k == u.len() || is_exponent(
                u.skip(k),
            ));
        if is_decimal(u.take(k)) {
            lemma_plain_ends(s, at, t, k);
        } else {
            lemma_dotted_ends(s, at, t, k);
        }
    }
    if at + 1 <= t <= mantissa_high1(s, at) || mantissa_low2(s, at) <= t <= mantissa_high2(s, at) {
        lemma_decimal_ends(s, at, t);
    }
}

/// A real that starts at a place ends behind its sign in one of the two ranges.
proof fn lemma_real_part(s: Text, at: nat, y: nat, t: int)
    requires
        at <= t <= s.len(),
        at <= s.len(),
        y == if at < s.len() && (s[at as int] == '-' || s[at as int] == '+') {
            at + 1
        } else {
            at
        },
    ensures
        is_real(s.subrange(at as int, t)) <==> real_low1(s, y) <= t <= real_high1(s, y)
            || real_low2(s, y) <= t <= real_high2(s, y),
{
    let part = s.subrange(at as int, t);
    let u = part.skip(signs(part));
    assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
        lemma_takes(c);
    }
    if y <= s.len() {
        lemma_span(digit_class(), false, s, y);
    }
    if t == at {
        assert(u =~= Seq::<char>::empty());
        assert(!is_decimal_real(u)) by {
            assert forall|k: int| 0 <= k <= u.len() implies !is_mantissa(#[trigger] u.take(k)) by {
                assert(u.take(k) =~= Seq::<char>::empty());
            }
        }
        lemma_decimal_part(s, y, y as int);
        if real_named(s, y) {
            assert(!is_word(u, inf_word()) && !is_word(u, nan_word()));
        }
    } else {
        assert(part[0] == s[at as int]);
        assert(signs(part) == y - at);
        assert(u =~= s.subrange(y as int, t));
        lemma_word_part(s, y, t, inf_word());
        lemma_word_part(s, y, t, nan_word());
        lemma_decimal_part(s, y, t);
        // A hexadecimal number.
        let hex = real_hex(s, y);
        let h = if hex {
            span(hex_class(), false, s, y + 2)
        } else {
            0
        };
        if hex {
            lemma_span(hex_class(), false, s, y + 2);
            lemma_takes(s[y as int]);
            lemma_takes(s[y + 1int]);
            assert(span(digit_class(), false, s, y + 1) == 0);
            assert(span(digit_class(), false, s, y) == 1);
            assert(tail_end(s, y) == y + 1);
        }
        assert forall|c: char| #[trigger] takes(hex_class(), false, c) == is_hex_digit(c) by {
            lemma_takes(c);
        }
        assert(is_hexadecimal(u) <==> hex && y + 2 <= t <= y + 2 + h) by {
            if is_hexadecimal(u) {
                assert(u[0] == s[y as int] && u[1] == s[y + 1int]);
                assert(hex);
                if t > y + 2 + h {
                    assert(u[h + 2int] == s[(y + 2 + h) as int]);
                    assert(takes(hex_class(), false, s[(y + 2 + h) as int]));
                }
            }
            if hex && y + 2 <= t <= y + 2 + h {
                assert(u[0] == s[y as int]);
                assert(u[1] == s[y + 1int]);
                assert forall|k: int| 2 <= k < u.len() implies is_hex_digit(#[trigger] u[k]) by {
                    assert(u[k] == s[y + k]);
                    assert(takes(hex_class(), false, s[y + k]));
                }
            }
        }
        if real_named(s, y) {
            if word_at(s, y as int, inf_word()) {
                assert(s[y + 0int] == inf_word()[0].0 || s[y + 0int] == inf_word()[0].1);
            } else {
                assert(s[y + 0int] == nan_word()[0].0 || s[y + 0int] == nan_word()[0].1);
            }
            assert(span(digit_class(), false, s, y) == 0);
            assert(tail_end(s, y) == y);
        }
    }
}

/// A sign starts no number and no name.
proof fn lemma_no_real_at_sign(s: Text, st: State)
    requires
        st.at < s.len(),
        s[st.at as int] == '-' || s[st.at as int] == '+',
    ensures
        outcomes(before(real_either(), Tree::Empty), s, st) == Seq::<State>::empty(),
{
    let after = before(real_either(), Tree::Empty);
    lemma_real_either(s, st);
    lemma_takes(s[st.at as int]);
    assert(!real_named(s, st.at)) by {
        if word_at(s, st.at as int, inf_word()) {
            assert(s[st.at + 0int] == inf_word()[0].0 || s[st.at + 0int] == inf_word()[0].1);
        }
        if word_at(s, st.at as int, nan_word()) {
            assert(s[st.at + 0int] == nan_word()[0].0 || s[st.at + 0int] == nan_word()[0].1);
        }
    }
    assert(span(digit_class(), false, s, st.at) == 0);
    assert(tail_end(s, st.at) == st.at);
    assert(range_down(st, st.at + 1int, st.at as int, None) =~= Seq::<State>::empty());
    assert(outcomes(real_either(), s, st) =~= Seq::<State>::empty());
    assert(outcomes(after, s, st) == each(
        outcomes(real_either(), s, st),
        and_then(Tree::Empty, s),
    ));
    lemma_each_none(and_then(Tree::Empty, s));
    assert(outcomes(after, s, st) == Seq::<State>::empty());
}

/// A real's tree leads to the places a token takes.
pub(super) proof fn lemma_real_places(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(real_row(), s, st) == met_down(
            Bit::Token(Kind::Real),
            s,
            st,
            None,
            s.len() as int,
        ),
{
    let sign = st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+');
    let y = if sign {
        moved(st, 1)
    } else {
        st
    };
    let low1 = real_low1(s, y.at);
    let high1 = real_high1(s, y.at);
    let low2 = real_low2(s, y.at);
    let high2 = real_high2(s, y.at);
    let after = before(real_either(), Tree::Empty);
    let want = range_down(st, low2, high2, None) + range_down(st, low1, high1, None);
    // Behind the sign.
    lemma_real_either(s, y);
    assert(outcomes(after, s, y) == each(outcomes(real_either(), s, y), and_then(Tree::Empty, s)));
    lemma_each_empty(outcomes(real_either(), s, y), s);
    lemma_down_same(st, y, low1, high1);
    lemma_down_same(st, y, low2, high2);
    // The sign.
    lemma_maybe_sign(s, st);
    assert(outcomes(real_row(), s, st) == each(outcomes(maybe_sign(), s, st), and_then(after, s)));
    if sign {
        lemma_no_real_at_sign(s, st);
        assert(seq![y, st] =~= seq![y] + seq![st]);
        lemma_each_joined(seq![y], seq![st], and_then(after, s));
        lemma_each_one(y, and_then(after, s));
        lemma_each_one(st, and_then(after, s));
        assert(outcomes(real_row(), s, st) =~= outcomes(after, s, y));
    } else {
        lemma_each_one(st, and_then(after, s));
    }
    assert(outcomes(real_row(), s, st) == want);
    assert forall|t: int| st.at <= t <= s.len() implies (#[trigger] meets(
        Bit::Token(Kind::Real),
        s.subrange(st.at as int, t),
    ) <==> low1 <= t <= high1 || low2 <= t <= high2) by {
        lemma_real_part(s, st.at, y.at, t);
    }
    lemma_down_two(Bit::Token(Kind::Real), s, st, None, low1, high1, low2, high2, s.len() as int);
}

} // verus!
