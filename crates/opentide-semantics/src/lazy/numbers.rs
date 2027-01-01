//! A whole number's tree leads to the ends of the tokens, the longest first.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A class repeated as often as it can be, and nothing behind it.
pub(super) proof fn lemma_star_alone(parts: Seq<Part>, s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(
            before(
                Tree::Repeat(Box::new(Tree::One(parts, false)), 0, None, How::Greedy, true),
                Tree::Empty,
            ),
            s,
            st,
        ) == range_down(st, st.at as int, (st.at + span(parts, false, s, st.at)) as int, None),
{
    lemma_greedy(parts, false, s, st, None, false);
    assert(outcomes(
        before(
            Tree::Repeat(Box::new(Tree::One(parts, false)), 0, None, How::Greedy, true),
            Tree::Empty,
        ),
        s,
        st,
    ) == each(
        outcomes(
            Tree::Repeat(Box::new(Tree::One(parts, false)), 0, None, How::Greedy, true),
            s,
            st,
        ),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(
        outcomes(
            Tree::Repeat(Box::new(Tree::One(parts, false)), 0, None, How::Greedy, true),
            s,
            st,
        ),
        s,
    );
}

pub(super) proof fn lemma_digits(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(digit_row(), s, st) == range_down(
            st,
            st.at + 1int,
            (st.at + span(digit_class(), false, s, st.at)) as int,
            None,
        ),
{
    let item = Tree::One(digit_class(), false);
    let go = and_go_on(item, s, 1, None, false, true, false, st.at);
    assert(outcomes(digits(), s, st) == passes(item, s, 1, None, false, true, false, st));
    assert(passes(item, s, 1, None, false, true, false, st) == each(outcomes(item, s, st), go));
    lemma_one_of(digit_class(), false, s, st);
    let high = (st.at + span(digit_class(), false, s, st.at)) as int;
    if st.at < s.len() && takes(digit_class(), false, s[st.at as int]) {
        let x = moved(st, 1);
        lemma_each_one(x, go);
        assert(go(x) == behind_pass(item, s, 1, None, false, true, false, st.at, x));
        assert(less(Some(1nat)) == Some(0nat));
        lemma_greedy(digit_class(), false, s, x, None, true);
        assert(x.at + span(digit_class(), false, s, x.at) == high);
        lemma_down_same(st, x, x.at as int, high);
    } else {
        lemma_each_none(go);
        assert(range_down(st, st.at + 1int, high, None) =~= Seq::<State>::empty());
    }
    assert(outcomes(digit_row(), s, st) == each(
        outcomes(digits(), s, st),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(outcomes(digits(), s, st), s);
}

/// Where the longest number without a sign that stands at a place ends; the place itself
/// where none does.
pub open spec fn number_end(s: Text, at: nat) -> nat {
    if at + 2 <= s.len() && s[at as int] == '0' && (s[at + 1int] == 'x' || s[at + 1int] == 'X') {
        at + 2 + span(hex_class(), false, s, at + 2)
    } else {
        at + span(digit_class(), false, s, at)
    }
}

/// Behind the sign: every end of a number, the furthest first.
pub(super) proof fn lemma_either_number(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        number_end(s, st.at) <= s.len(),
        outcomes(either_number(), s, st) == range_down(
            st,
            st.at + 1int,
            number_end(s, st.at) as int,
            None,
        ),
{
    let zero = one('0', Case::Exact);
    let x_one = Tree::One(x_class(), false);
    let tail = before(hex_digits(), Tree::Empty);
    let second = before(x_one, tail);
    lemma_digits(s, st);
    lemma_span(digit_class(), false, s, st.at);
    assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
        lemma_takes(c);
    }
    assert(outcomes(hex_row(), s, st) == each(outcomes(zero, s, st), and_then(second, s)));
    assert(outcomes(either_number(), s, st) == outcomes(hex_row(), s, st) + outcomes(
        digit_row(),
        s,
        st,
    ));
    if st.at < s.len() {
        lemma_one_taken('0', s[st.at as int]);
    }
    let hex = st.at + 2 <= s.len() && s[st.at as int] == '0' && (s[st.at + 1int] == 'x' || s[st.at
        + 1int] == 'X');
    if st.at < s.len() && s[st.at as int] == '0' {
        let y = moved(st, 1);
        assert(outcomes(zero, s, st) == seq![y]);
        lemma_each_one(y, and_then(second, s));
        assert(outcomes(second, s, y) == each(outcomes(x_one, s, y), and_then(tail, s)));
        lemma_one_of(x_class(), false, s, y);
        if y.at < s.len() {
            lemma_takes(s[y.at as int]);
        }
    } else {
        assert(outcomes(zero, s, st) == Seq::<State>::empty());
        lemma_each_none(and_then(second, s));
    }
    if hex {
        let y = moved(st, 1);
        let z = moved(st, 2);
        lemma_each_one(z, and_then(tail, s));
        lemma_star_alone(hex_class(), s, z);
        lemma_span(hex_class(), false, s, z.at);
        let end = (z.at + span(hex_class(), false, s, z.at)) as int;
        lemma_down_same(st, z, z.at as int, end);
        assert(outcomes(hex_row(), s, st) == range_down(st, st.at + 2int, end, None));
        // The digits alone take the `0` and no more.
        lemma_takes(s[st.at as int]);
        lemma_takes(s[y.at as int]);
        assert(span(digit_class(), false, s, y.at) == 0);
        assert(span(digit_class(), false, s, st.at) == 1);
        lemma_down_last(st, st.at + 1int, end);
        assert(range_down(st, st.at + 1int, st.at + 1int, None) =~= seq![
            there(st, st.at + 1int, None),
        ]) by {
            assert(range_down(st, st.at + 1int, st.at as int, None) =~= Seq::<State>::empty());
        }
    } else {
        if st.at < s.len() && s[st.at as int] == '0' {
            assert(outcomes(second, s, moved(st, 1)) =~= Seq::<State>::empty()) by {
                lemma_each_none(and_then(tail, s));
            }
        }
        assert(outcomes(hex_row(), s, st) =~= Seq::<State>::empty());
        assert(Seq::<State>::empty() + outcomes(digit_row(), s, st) =~= outcomes(
            digit_row(),
            s,
            st,
        ));
    }
}

/// A whole number that starts at a place ends behind its sign and no further than
/// `number_end`, and each such place ends one.
pub(super) proof fn lemma_whole_parts(s: Text, at: nat, y: nat)
    requires
        at <= s.len(),
        y == if at < s.len() && (s[at as int] == '-' || s[at as int] == '+') {
            at + 1
        } else {
            at
        },
    ensures
        forall|t: int|
            at <= t <= s.len() ==> (#[trigger] meets(
                Bit::Token(Kind::Whole),
                s.subrange(at as int, t),
            ) <==> y + 1 <= t <= number_end(s, y)),
{
    assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
        lemma_takes(c);
    }
    assert forall|c: char| #[trigger] takes(hex_class(), false, c) == is_hex_digit(c) by {
        lemma_takes(c);
    }
    let d = span(digit_class(), false, s, y);
    lemma_span(digit_class(), false, s, y);
    let hex = y + 2 <= s.len() && s[y as int] == '0' && (s[y + 1int] == 'x' || s[y + 1int] == 'X');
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
        assert(d == 1);
    }
    assert forall|t: int| at <= t <= s.len() implies (#[trigger] meets(
        Bit::Token(Kind::Whole),
        s.subrange(at as int, t),
    ) <==> y + 1 <= t <= number_end(s, y)) by {
        let part = s.subrange(at as int, t);
        let u = part.skip(signs(part));
        if t == at {
            assert(u =~= Seq::<char>::empty());
        } else {
            assert(part[0] == s[at as int]);
            assert(signs(part) == y - at);
            assert(u =~= s.subrange(y as int, t));
            if y + 1 <= t <= number_end(s, y) {
                if t <= y + d {
                    assert forall|k: int| 0 <= k < u.len() implies is_digit(#[trigger] u[k]) by {
                        assert(u[k] == s[y + k]);
                        assert(takes(digit_class(), false, s[y + k]));
                    }
                } else {
                    assert(hex);
                    assert(u[0] == s[y as int]);
                    assert(u[1] == s[y + 1int]);
                    assert forall|k: int| 2 <= k < u.len() implies is_hex_digit(
                        #[trigger] u[k],
                    ) by {
                        assert(u[k] == s[y + k]);
                        assert(takes(hex_class(), false, s[y + k]));
                    }
                }
            }
            if is_decimal(u) {
                if t > y + d {
                    assert(u[d as int] == s[(y + d) as int]);
                    assert(takes(digit_class(), false, s[(y + d) as int]));
                }
            }
            if is_hexadecimal(u) {
                assert(u[0] == s[y as int] && u[1] == s[y + 1int]);
                assert(hex);
                if t > y + 2 + h {
                    assert(u[h + 2int] == s[(y + 2 + h) as int]);
                    assert(takes(hex_class(), false, s[(y + 2 + h) as int]));
                }
            }
        }
    }
}

/// `[-+]?` leads past a sign and then stays, where one stands.
pub(super) proof fn lemma_maybe_sign(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(maybe_sign(), s, st) == if st.at < s.len() && (s[st.at as int] == '-'
            || s[st.at as int] == '+') {
            seq![moved(st, 1), st]
        } else {
            seq![st]
        },
{
    let item = Tree::One(sign_class(), false);
    let go = and_go_on(item, s, 0, Some(1), false, true, false, st.at);
    assert(outcomes(maybe_sign(), s, st) == passes(item, s, 0, Some(1), false, true, false, st));
    assert(passes(item, s, 0, Some(1), false, true, false, st) == each(outcomes(item, s, st), go)
        + seq![st]);
    lemma_one_of(sign_class(), false, s, st);
    if st.at < s.len() {
        lemma_takes(s[st.at as int]);
    }
    if st.at < s.len() && takes(sign_class(), false, s[st.at as int]) {
        let x = moved(st, 1);
        lemma_each_one(x, go);
        assert(go(x) == behind_pass(item, s, 0, Some(1), false, true, false, st.at, x));
        assert(less(Some(1nat)) == Some(0nat));
        assert(less(Some(0nat)) == Some(0nat));
        assert(go(x) == seq![x]);
        assert(seq![x] + seq![st] =~= seq![x, st]);
    } else {
        lemma_each_none(go);
        assert(Seq::<State>::empty() + seq![st] =~= seq![st]);
    }
}

/// `[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)` leads to each end of a number, the furthest first.
pub(super) proof fn lemma_whole_outcomes(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        ({
            let y = if st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+') {
                (st.at + 1) as nat
            } else {
                st.at
            };
            &&& number_end(s, y) <= s.len()
            &&& outcomes(whole_row(), s, st) == range_down(
                st,
                y + 1int,
                number_end(s, y) as int,
                None,
            )
        }),
{
    let after = before(either_number(), Tree::Empty);
    let sign = st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+');
    let y = if sign {
        moved(st, 1)
    } else {
        st
    };
    let end = number_end(s, y.at) as int;
    // Behind the sign.
    lemma_either_number(s, y);
    assert(outcomes(after, s, y) == each(
        outcomes(either_number(), s, y),
        and_then(Tree::Empty, s),
    ));
    lemma_each_empty(outcomes(either_number(), s, y), s);
    lemma_down_same(st, y, y.at + 1int, end);
    // The sign.
    lemma_maybe_sign(s, st);
    assert(outcomes(whole_row(), s, st) == each(outcomes(maybe_sign(), s, st), and_then(after, s)));
    if sign {
        // A sign is no number.
        lemma_either_number(s, st);
        assert forall|c: char| #[trigger] takes(digit_class(), false, c) == is_digit(c) by {
            lemma_takes(c);
        }
        assert(number_end(s, st.at) == st.at);
        assert(range_down(st, st.at + 1int, st.at as int, None) =~= Seq::<State>::empty());
        assert(outcomes(after, s, st) == each(
            outcomes(either_number(), s, st),
            and_then(Tree::Empty, s),
        ));
        lemma_each_none(and_then(Tree::Empty, s));
        assert(outcomes(after, s, st) == Seq::<State>::empty());
        assert(seq![y, st] =~= seq![y] + seq![st]);
        lemma_each_joined(seq![y], seq![st], and_then(after, s));
        lemma_each_one(y, and_then(after, s));
        lemma_each_one(st, and_then(after, s));
        assert(outcomes(whole_row(), s, st) =~= outcomes(after, s, y));
    } else {
        lemma_each_one(st, and_then(after, s));
    }
}

/// A whole number's tree leads to the places a token takes.
pub(super) proof fn lemma_whole_places(s: Text, st: State)
    requires
        st.at <= s.len(),
    ensures
        outcomes(whole_row(), s, st) == met_down(
            Bit::Token(Kind::Whole),
            s,
            st,
            None,
            s.len() as int,
        ),
{
    let y = if st.at < s.len() && (s[st.at as int] == '-' || s[st.at as int] == '+') {
        (st.at + 1) as nat
    } else {
        st.at
    };
    lemma_whole_outcomes(s, st);
    lemma_whole_parts(s, st.at, y);
    lemma_down_is(
        Bit::Token(Kind::Whole),
        s,
        st,
        None,
        y + 1int,
        number_end(s, y) as int,
        s.len() as int,
    );
}

} // verus!
