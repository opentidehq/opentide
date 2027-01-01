//! The four numbers of an address, and how the parts of `sort`'s patterns are walked.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{blanks, hex_length, whole};
#[cfg(verus_keep_ghost)]
use super::patterned::{
    Item, Pat, Sign, ascii_digit, fits, groups, has, is_one, items_have, leads, run_to, walk,
};
#[cfg(verus_keep_ghost)]
use super::text_parts::{
    lemma_mantissa_fits, lemma_mantissa_start, lemma_some_fits, mantissa_pat, power_pat,
    starts_decimal,
};
#[cfg(verus_keep_ghost)]
use super::text_rows::{
    lemma_blank_run, lemma_digit_run, lemma_end_leads, lemma_few_has, lemma_grouped_fits,
    lemma_hex_run, lemma_many_fits, lemma_maybe_one_leads, lemma_once_leads, lemma_one_item_leads,
    lemma_one_leads, lemma_one_then_fits, lemma_run, lemma_some_end_leads, lemma_wrapped,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::State;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, leading, split, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

// ---- The four numbers of an address
/// `(\d+)`.
pub(in crate::spl) open spec fn four_pat() -> Pat {
    held(then(Pat::Digit, Sign::Some, Pat::Nothing))
}

/// Whether `k` numbers with points between them stand from a place to the end of a text.
pub(in crate::spl) open spec fn dotted(t: Text, i: nat, k: nat) -> bool
    decreases k,
{
    let d = run_to(Pat::Digit, t, i);
    k > 0 && d > i && if k == 1 {
        d == t.len()
    } else {
        d < t.len() && t[d as int] == '.' && dotted(t, d + 1, (k - 1) as nat)
    }
}

/// A number and what follows it, which starts with no digit.
pub(in crate::spl) proof fn lemma_four_leads(b: Pat, t: Text, i: nat)
    requires
        i <= t.len(),
        forall|m: nat| m < t.len() && ascii_digit(t[m as int]) ==> !#[trigger] leads(b, t, m),
    ensures
        leads(then(four_pat(), Sign::Once, b), t, i) <==> i < run_to(Pat::Digit, t, i) && leads(
            b,
            t,
            run_to(Pat::Digit, t, i),
        ),
{
    let d = run_to(Pat::Digit, t, i);
    let digits = then(Pat::Digit, Sign::Some, Pat::Nothing);
    lemma_once_leads(four_pat(), b, t, i);
    lemma_run(Pat::Digit, t, i);
    assert forall|m: nat| #[trigger] fits(four_pat(), t, i, m) <==> i < m <= d by {
        lemma_grouped_fits(digits, t, i, m);
        lemma_some_fits(Pat::Digit, t, i, m);
    }
    if leads(then(four_pat(), Sign::Once, b), t, i) {
        let m = choose|m: nat| #[trigger] fits(four_pat(), t, i, m) && leads(b, t, m);
        if m < d {
            assert(has(Pat::Digit, t[m as int]));
        }
    }
    if i < d && leads(b, t, d) {
        assert(fits(four_pat(), t, i, d));
    }
}

pub(in crate::spl) proof fn lemma_dotted_leads(x: Pat, t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        leads(then(four_pat(), Sign::Once, then(Pat::Escaped('.'), Sign::Once, x)), t, i) <==> {
            let d = run_to(Pat::Digit, t, i);
            i < d && d < t.len() && t[d as int] == '.' && leads(x, t, d + 1)
        },
{
    let b = then(Pat::Escaped('.'), Sign::Once, x);
    assert forall|m: nat| m < t.len() && ascii_digit(t[m as int]) implies !#[trigger] leads(
        b,
        t,
        m,
    ) by {
        lemma_one_leads(Pat::Escaped('.'), x, t, m);
    }
    lemma_four_leads(b, t, i);
    lemma_one_leads(Pat::Escaped('.'), x, t, run_to(Pat::Digit, t, i));
}

pub(in crate::spl) proof fn lemma_last_leads(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        leads(then(four_pat(), Sign::Once, just(Pat::End)), t, i) <==> dotted(t, i, 1),
{
    assert forall|m: nat| m < t.len() && ascii_digit(t[m as int]) implies !#[trigger] leads(
        just(Pat::End),
        t,
        m,
    ) by {
        lemma_end_leads(t, m);
    }
    lemma_four_leads(just(Pat::End), t, i);
    lemma_end_leads(t, run_to(Pat::Digit, t, i));
}

/// The first part of a text between points.
pub(in crate::spl) proof fn lemma_part(t: Text, i: nat)
    requires
        i <= t.len(),
    ensures
        ({
            let parts = split(t.skip(i as int), "."@);
            let d = run_to(Pat::Digit, t, i);
            &&& i <= d <= t.len()
            &&& parts.len() >= 1
            &&& whole(parts[0]) is Some <==> i < d && (d == t.len() || t[d as int] == '.')
            &&& i < d && d == t.len() ==> parts == seq![t.subrange(i as int, d as int)]
            &&& d < t.len() && t[d as int] == '.' ==> parts == seq![
                t.subrange(i as int, d as int),
            ] + split(t.skip((d + 1) as int), "."@)
        }),
{
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
    let u = t.skip(i as int);
    let d = run_to(Pat::Digit, t, i);
    lemma_run(Pat::Digit, t, i);
    lemma_digit_run(t, i);
    lemma_find(u, '.', 0);
    assert forall|k: int| 0 <= k < d - i implies #[trigger] u[k] != '.' && ascii_digit(u[k]) by {
        assert(has(Pat::Digit, t[i + k]));
    }
    let parts = split(u, "."@);
    // a part that goes past the run has what is no digit in it
    assert forall|p: Text| p.len() > d - i && d < t.len() && t[d as int] != '.' && #[trigger] p[d
        - i] == t[d as int] implies whole(p) is None by {
        lemma_leading_all(p);
        assert(has(Pat::Digit, t[d as int]) == false);
    }
    match find(u, seq!['.'], 0) {
        Some(at) => {
            assert(at >= d - i);
            assert(parts == seq![u.take(at as int)] + split(u.skip((at + 1) as int), "."@));
            assert(parts[0] == u.take(at as int));
            if d < t.len() && t[d as int] == '.' {
                assert(u[d - i] == '.');
                assert(at == d - i);
                assert(u.take(at as int) =~= t.subrange(i as int, d as int));
                assert(u.skip((at + 1) as int) =~= t.skip((d + 1) as int));
            }
        },
        None => {
            assert(parts =~= seq![u]);
            if d < t.len() && t[d as int] == '.' {
                assert(u[d - i] == '.');
            }
            if d == t.len() {
                assert(u =~= t.subrange(i as int, d as int));
            }
        },
    }
    let p = parts[0];
    lemma_leading_all(p);
    if i < d && (d == t.len() || t[d as int] == '.') {
        assert(p =~= t.subrange(i as int, d as int));
        assert forall|k: int| 0 <= k < p.len() implies ascii_digit(#[trigger] p[k]) by {
            assert(p[k] == u[k]);
        }
    }
    if whole(p) is Some {
        if d == i && d < t.len() {
            assert(has(Pat::Digit, t[d as int]) == false);
            assert(p[0] == t[d as int]);
        }
        if d < t.len() && t[d as int] != '.' && p.len() > d - i {
            assert(p[d - i] == u[d - i]);
        }
        if d < t.len() && t[d as int] != '.' && p.len() <= d - i {
            assert(p.len() < u.len());
            assert(u[p.len() as int] == '.');
        }
    }
}

pub(in crate::spl) proof fn lemma_leading_all(p: Text)
    ensures
        leading(p) <= p.len(),
        leading(p) == p.len() <==> forall|k: int| 0 <= k < p.len() ==> ascii_digit(#[trigger] p[k]),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_leading_all(p.skip(1));
        if ascii_digit(p[0]) {
            if leading(p) == p.len() {
                assert forall|k: int| 0 <= k < p.len() implies ascii_digit(#[trigger] p[k]) by {
                    if k > 0 {
                        assert(p.skip(1)[k - 1] == p[k]);
                    }
                }
            }
            if forall|k: int| 0 <= k < p.len() ==> ascii_digit(#[trigger] p[k]) {
                assert forall|k: int| 0 <= k < p.skip(1).len() implies ascii_digit(
                    #[trigger] p.skip(1)[k],
                ) by {
                    assert(p.skip(1)[k] == p[k + 1]);
                }
            }
        }
    }
}

pub(in crate::spl) proof fn lemma_dotted_parts(t: Text, i: nat, k: nat)
    requires
        i <= t.len(),
        k > 0,
    ensures
        dotted(t, i, k) <==> split(t.skip(i as int), "."@).len() == k && forall|x: int|
            0 <= x < k ==> whole(#[trigger] split(t.skip(i as int), "."@)[x]) is Some,
    decreases k,
{
    let parts = split(t.skip(i as int), "."@);
    let d = run_to(Pat::Digit, t, i);
    lemma_part(t, i);
    if d < t.len() && t[d as int] == '.' {
        let more = split(t.skip((d + 1) as int), "."@);
        lemma_part(t, d + 1);
        assert(parts.len() == more.len() + 1);
        if k > 1 {
            lemma_dotted_parts(t, d + 1, (k - 1) as nat);
            if dotted(t, i, k) {
                assert forall|x: int| 0 <= x < k implies whole(#[trigger] parts[x]) is Some by {
                    if x > 0 {
                        assert(parts[x] == more[x - 1]);
                    }
                }
            }
            if parts.len() == k && forall|x: int| 0 <= x < k ==> whole(#[trigger] parts[x]) is Some {
                assert(whole(parts[0]) is Some);
                assert forall|x: int| 0 <= x < k - 1 implies whole(#[trigger] more[x]) is Some by {
                    assert(parts[x + 1] == more[x]);
                }
            }
        }
    } else {
        if parts.len() == k && forall|x: int| 0 <= x < k ==> whole(#[trigger] parts[x]) is Some {
            assert(whole(parts[0]) is Some);
        }
        if dotted(t, i, k) {
            assert(whole(parts[0]) is Some);
        }
    }
}

// ---- The walks
pub(in crate::spl) proof fn lemma_some_walks(a: Pat, n: nat, t: Text, st: State)
    requires
        is_one(a),
        st.at < run_to(a, t, st.at),
    ensures
        walk(then(a, Sign::Some, Pat::Nothing), n, t, st) == Some(
            State { at: run_to(a, t, st.at), groups: st.groups },
        ),
        groups(then(a, Sign::Some, Pat::Nothing)) == 0,
{
    reveal_with_fuel(walk, 2);
    reveal_with_fuel(groups, 2);
    let x = State { at: run_to(a, t, st.at), groups: st.groups };
    assert(fits(Pat::Nothing, t, x.at, x.at));
    assert(walk(Pat::Nothing, n + groups(a), t, x) == Some(x));
}

pub(in crate::spl) proof fn lemma_once_walks(a: Pat, b: Pat, n: nat, t: Text, st: State, x: State)
    requires
        walk(a, n, t, st) == Some(x),
    ensures
        walk(then(a, Sign::Once, b), n, t, st) == walk(b, n + groups(a), t, x),
{
    reveal_with_fuel(walk, 2);
}

pub(in crate::spl) proof fn lemma_held_walks(a: Pat, n: nat, t: Text, st: State, x: State)
    requires
        walk(a, n + 1, t, st) == Some(x),
    ensures
        walk(held(a), n, t, st) == Some(
            State { at: x.at, groups: x.groups.update(n as int, Some((st.at, x.at))) },
        ),
        groups(held(a)) == 1 + groups(a),
{
    reveal_with_fuel(walk, 2);
    reveal_with_fuel(groups, 2);
}

pub(in crate::spl) proof fn lemma_one_walks(a: Pat, n: nat, t: Text, st: State)
    requires
        is_one(a),
        st.at < t.len(),
        has(a, t[st.at as int]),
    ensures
        walk(a, n, t, st) == Some(State { at: st.at + 1, groups: st.groups }),
        groups(a) == 0,
{
}

pub(in crate::spl) proof fn lemma_start_walks(b: Pat, t: Text, st: State)
    requires
        st.at == 0,
    ensures
        walk(then(Pat::Start, Sign::Once, b), 0, t, st) == walk(b, 0, t, st),
{
    reveal_with_fuel(walk, 2);
    assert(fits(Pat::Start, t, 0, 0));
    assert(walk(Pat::Start, 0, t, st) == Some(st));
    assert(groups(Pat::Start) == 0);
    lemma_once_walks(Pat::Start, b, 0, t, st, st);
}

pub(in crate::spl) proof fn lemma_behind_blanks_walks(more: Pat, t: Text, g: Seq<Option<(nat, nat)>>)
    ensures
        walk(behind_blanks(more), 0, t, State { at: 0, groups: g }) == walk(
            more,
            0,
            t,
            State { at: blanks(t), groups: g },
        ),
        blanks(t) <= t.len(),
{
    let st = State { at: 0, groups: g };
    lemma_start_walks(then(blank(), Sign::Many, more), t, st);
    lemma_blank_run(t, 0);
    lemma_run(blank(), t, 0);
    assert(t.skip(0) =~= t);
    reveal_with_fuel(walk, 2);
    assert(groups(blank()) == 0);
}

/// `(\d+)` at a place with a digit.
pub(in crate::spl) proof fn lemma_four_walks(b: Pat, n: nat, t: Text, st: State)
    requires
        st.at < run_to(Pat::Digit, t, st.at),
    ensures
        walk(then(four_pat(), Sign::Once, b), n, t, st) == walk(
            b,
            n + 1,
            t,
            State {
                at: run_to(Pat::Digit, t, st.at),
                groups: st.groups.update(n as int, Some((st.at, run_to(Pat::Digit, t, st.at)))),
            },
        ),
{
    let digits = then(Pat::Digit, Sign::Some, Pat::Nothing);
    let x = State { at: run_to(Pat::Digit, t, st.at), groups: st.groups };
    lemma_some_walks(Pat::Digit, n + 1, t, st);
    lemma_held_walks(digits, n, t, st, x);
    let y = State { at: x.at, groups: st.groups.update(n as int, Some((st.at, x.at))) };
    lemma_once_walks(four_pat(), b, n, t, st, y);
}

pub(in crate::spl) proof fn lemma_dotted_walks(x: Pat, n: nat, t: Text, st: State)
    requires
        st.at < run_to(Pat::Digit, t, st.at),
        run_to(Pat::Digit, t, st.at) < t.len(),
        t[run_to(Pat::Digit, t, st.at) as int] == '.',
    ensures
        walk(then(four_pat(), Sign::Once, then(Pat::Escaped('.'), Sign::Once, x)), n, t, st)
            == walk(
            x,
            n + 1,
            t,
            State {
                at: run_to(Pat::Digit, t, st.at) + 1,
                groups: st.groups.update(n as int, Some((st.at, run_to(Pat::Digit, t, st.at)))),
            },
        ),
{
    let d = run_to(Pat::Digit, t, st.at);
    let y = State { at: d, groups: st.groups.update(n as int, Some((st.at, d))) };
    lemma_four_walks(then(Pat::Escaped('.'), Sign::Once, x), n, t, st);
    lemma_one_walks(Pat::Escaped('.'), n + 1, t, y);
    lemma_once_walks(Pat::Escaped('.'), x, n + 1, t, y, State { at: d + 1, groups: y.groups });
}

/// `0[xX]` and the digits behind them.
pub(in crate::spl) proof fn lemma_hex_tail_walks(t: Text, at: nat, g: Seq<Option<(nat, nat)>>)
    requires
        at + 2 <= t.len(),
        t[at as int] == '0',
        t[at + 1int] == 'x' || t[at + 1int] == 'X',
        hex_length(t.skip((at + 2) as int)) > 0,
        g.len() == 2,
    ensures
        ({
            let digits = then(hex_digits(), Sign::Some, Pat::Nothing);
            let after = then(
                Pat::One('0'),
                Sign::Once,
                then(ex(), Sign::Once, just(held(digits))),
            );
            let to = at + 2 + hex_length(t.skip((at + 2) as int));
            &&& to <= t.len()
            &&& walk(after, 1, t, State { at: at, groups: g }) == Some(
                State { at: to, groups: g.update(1, Some((at + 2, to))) },
            )
        }),
{
    let digits = then(hex_digits(), Sign::Some, Pat::Nothing);
    let tail = then(ex(), Sign::Once, just(held(digits)));
    let s1 = State { at: at, groups: g };
    let s2 = State { at: at + 1, groups: g };
    let s3 = State { at: at + 2, groups: g };
    lemma_one_walks(Pat::One('0'), 1, t, s1);
    lemma_once_walks(Pat::One('0'), tail, 1, t, s1, s2);
    lemma_few_has(t[at + 1int]);
    lemma_one_walks(ex(), 1, t, s2);
    lemma_once_walks(ex(), just(held(digits)), 1, t, s2, s3);
    lemma_hex_run(t, at + 2);
    lemma_run(hex_digits(), t, at + 2);
    let to = at + 2 + hex_length(t.skip((at + 2) as int));
    lemma_some_walks(hex_digits(), 2, t, s3);
    let s4 = State { at: to, groups: g };
    lemma_held_walks(digits, 1, t, s3, s4);
    let s5 = State { at: to, groups: g.update(1, Some((at + 2, to))) };
    lemma_once_walks(held(digits), Pat::Nothing, 1, t, s3, s5);
    assert(walk(Pat::Nothing, 2, t, s5) == Some(s5)) by {
        assert(fits(Pat::Nothing, t, to, to));
    }
}

/// The sign before the digits, which the first group holds.
pub(in crate::spl) proof fn lemma_hex_sign_walks(t: Text, b: nat, at: nat, g: Seq<Option<(nat, nat)>>)
    requires
        b < t.len(),
        at == b || (at == b + 1 && (t[b as int] == '+' || t[b as int] == '-')),
        at == b ==> t[b as int] == '0',
        at < t.len(),
        t[at as int] == '0',
        g.len() == 2,
    ensures
        ({
            let sign = then(plus_minus(), Sign::Maybe, Pat::Nothing);
            let after = then(
                Pat::One('0'),
                Sign::Once,
                then(
                    ex(),
                    Sign::Once,
                    just(held(then(hex_digits(), Sign::Some, Pat::Nothing))),
                ),
            );
            walk(then(held(sign), Sign::Once, after), 0, t, State { at: b, groups: g }) == walk(
                after,
                1,
                t,
                State { at: at, groups: g.update(0, Some((b, at))) },
            )
        }),
{
    let sign = then(plus_minus(), Sign::Maybe, Pat::Nothing);
    let after = then(
        Pat::One('0'),
        Sign::Once,
        then(ex(), Sign::Once, just(held(then(hex_digits(), Sign::Some, Pat::Nothing)))),
    );
    let s0 = State { at: b, groups: g };
    let x = State { at: at, groups: g };
    lemma_one_item_leads(plus_minus(), t, b);
    lemma_few_has(t[b as int]);
    assert(fits(Pat::Nothing, t, at, at));
    assert(walk(Pat::Nothing, 1, t, x) == Some(x));
    assert(walk(sign, 1, t, s0) == Some(x)) by {
        reveal_with_fuel(walk, 2);
        assert(groups(plus_minus()) == 0);
    }
    lemma_held_walks(sign, 0, t, s0, x);
    let s1 = State { at: at, groups: g.update(0, Some((b, at))) };
    lemma_once_walks(held(sign), after, 0, t, s0, s1);
    assert(groups(held(sign)) == 1) by {
        reveal_with_fuel(groups, 3);
    }
}

/// The digits and the point of a number are walked to where they end.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_mantissa_walks(t: Text, m: nat, g: Seq<Option<(nat, nat)>>)
    requires
        m <= t.len(),
        starts_decimal(t, m),
    ensures
        ({
            let u = t.skip(m as int);
            let whole = leading(u);
            let more = u.skip(whole as int);
            let length = if more.len() > 0 && more[0] == '.' && whole + leading(more.skip(1)) > 0 {
                whole + 1 + leading(more.skip(1))
            } else {
                whole
            };
            &&& length > 0
            &&& m + length <= t.len()
            &&& walk(mantissa_pat(), 1, t, State { at: m, groups: g }) == Some(
                State { at: m + length, groups: g },
            )
        }),
{
    let point = Pat::Escaped('.');
    let any = then(Pat::Digit, Sign::Many, Pat::Nothing);
    let more = then(Pat::Digit, Sign::Some, Pat::Nothing);
    let rest = then(point, Sign::Maybe, any);
    let a = then(Pat::Digit, Sign::Some, rest);
    let b = then(point, Sign::Once, more);
    assert(mantissa_pat() == either(a, b));
    let st = State { at: m, groups: g };
    let u = t.skip(m as int);
    let d = run_to(Pat::Digit, t, m);
    lemma_run(Pat::Digit, t, m);
    lemma_digit_run(t, m);
    let tail = u.skip(leading(u) as int);
    assert(tail =~= t.skip(d as int));
    lemma_mantissa_start(t, m);
    // the digits first, where there are any
    assert(leads(a, t, m) <==> m < d) by {
        if leads(a, t, m) {
            let k = choose|k: nat| #[trigger] fits(a, t, m, k);
            lemma_many_fits(Pat::Digit, Sign::Some, rest, t, m, k);
        }
        if m < d {
            lemma_mantissa_fits(t, m, d);
            if !fits(a, t, m, d) {
                assert(fits(mantissa_pat(), t, m, d) == (fits(a, t, m, d) || fits(b, t, m, d)));
                lemma_one_then_fits(point, more, t, m, d);
                assert(has(Pat::Digit, t[m as int]));
            }
        }
    }
    if m < d {
        let x = State { at: d, groups: g };
        let e = if d < t.len() && t[d as int] == '.' {
            run_to(Pat::Digit, t, d + 1)
        } else {
            d
        };
        let y = State { at: e, groups: g };
        assert(walk(rest, 1, t, x) == Some(y)) by {
            reveal_with_fuel(walk, 3);
            lemma_one_item_leads(point, t, d);
            assert(groups(point) == 0);
            if d < t.len() && t[d as int] == '.' {
                lemma_run(Pat::Digit, t, d + 1);
                assert(fits(Pat::Nothing, t, e, e));
            } else {
                lemma_run(Pat::Digit, t, d);
                assert(run_to(Pat::Digit, t, d) == d);
                assert(fits(Pat::Nothing, t, d, d));
            }
        }
        assert(walk(a, 1, t, st) == Some(y)) by {
            reveal_with_fuel(walk, 2);
            assert(groups(Pat::Digit) == 0);
        }
        assert(walk(mantissa_pat(), 1, t, st) == Some(y)) by {
            reveal_with_fuel(walk, 2);
        }
        if d < t.len() && t[d as int] == '.' {
            lemma_run(Pat::Digit, t, d + 1);
            lemma_digit_run(t, d + 1);
            assert(tail.skip(1) =~= t.skip((d + 1) as int));
        }
    } else {
        assert(leading(u) == 0);
        assert(t[m as int] == '.');
        let x = State { at: m + 1, groups: g };
        lemma_one_walks(point, 1, t, st);
        lemma_once_walks(point, more, 1, t, st, x);
        lemma_run(Pat::Digit, t, m + 1);
        lemma_run(Pat::Digit, t, m + 2);
        lemma_digit_run(t, m + 1);
        assert(has(Pat::Digit, t[m + 1int]));
        assert(run_to(Pat::Digit, t, m + 1) == run_to(Pat::Digit, t, m + 2));
        lemma_some_walks(Pat::Digit, 1, t, x);
        assert(tail.skip(1) =~= t.skip((m + 1) as int));
        assert(walk(mantissa_pat(), 1, t, st) == walk(b, 1, t, st)) by {
            reveal_with_fuel(walk, 2);
            assert(groups(a) == 0) by {
                reveal_with_fuel(groups, 6);
            }
        }
    }
}

/// The power of a number is walked to where it ends.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_power_walks(t: Text, k: nat, g: Seq<Option<(nat, nat)>>)
    requires
        k <= t.len(),
    ensures
        k + power_length(t.skip(k as int)) <= t.len(),
        walk(
            then(group(power_pat()), Sign::Maybe, Pat::Nothing),
            1,
            t,
            State { at: k, groups: g },
        ) == Some(State { at: k + power_length(t.skip(k as int)), groups: g }),
{
    let e = class(seq![Item::One('e'), Item::One('E')]);
    let digits = then(Pat::Digit, Sign::Some, Pat::Nothing);
    let signed = then(plus_minus(), Sign::Maybe, digits);
    let st = State { at: k, groups: g };
    let x = t.skip(k as int);
    let d = k + 1;
    let marked = k < t.len() && (t[k as int] == 'e' || t[k as int] == 'E');
    let sign = d < t.len() && (t[d as int] == '+' || t[d as int] == '-');
    let from = if sign {
        d + 1
    } else {
        d
    };
    let there = marked && from < t.len() && ascii_digit(t[from as int]);
    if k < t.len() {
        assert(x[0] == t[k as int]);
        assert(has(e, t[k as int]) == (t[k as int] == 'e' || t[k as int] == 'E')) by {
            reveal_with_fuel(items_have, 3);
        }
        if d < t.len() {
            lemma_few_has(t[d as int]);
        }
    }
    // whether there is a power
    lemma_one_leads(e, signed, t, k);
    if marked {
        lemma_maybe_one_leads(plus_minus(), digits, t, d);
        lemma_some_end_leads(Pat::Digit, t, d);
        if d < t.len() {
            lemma_some_end_leads(Pat::Digit, t, d + 1);
        }
    }
    assert(leads(power_pat(), t, k) <==> there);
    lemma_grouped_fits(power_pat(), t, k, k);
    lemma_wrapped(power_pat(), t, k);
    // its length
    if marked {
        let y = x.skip(1);
        assert(y =~= t.skip(d as int));
        if d < t.len() {
            assert(y[0] == t[d as int]);
            assert(y.skip(1) =~= t.skip((d + 1) as int));
        }
        assert(unsigned(y) =~= t.skip(from as int));
        if from <= t.len() {
            lemma_digit_run(t, from);
            lemma_run(Pat::Digit, t, from);
        }
        if from < t.len() {
            assert(t.skip(from as int)[0] == t[from as int]);
        }
    }
    let end = if there {
        run_to(Pat::Digit, t, from)
    } else {
        k
    };
    assert(k + power_length(x) == end);
    let done = State { at: end, groups: g };
    if there {
        let s1 = State { at: d, groups: g };
        let s2 = State { at: from, groups: g };
        lemma_run(Pat::Digit, t, from);
        lemma_run(Pat::Digit, t, from + 1);
        assert(has(Pat::Digit, t[from as int]));
        assert(run_to(Pat::Digit, t, from) == run_to(Pat::Digit, t, from + 1));
        lemma_some_walks(Pat::Digit, 1, t, s2);
        assert(walk(signed, 1, t, s1) == Some(done)) by {
            reveal_with_fuel(walk, 2);
            lemma_one_item_leads(plus_minus(), t, d);
            assert(groups(plus_minus()) == 0);
        }
        lemma_one_walks(e, 1, t, st);
        lemma_once_walks(e, signed, 1, t, st, s1);
    }
    assert(walk(then(group(power_pat()), Sign::Maybe, Pat::Nothing), 1, t, st) == Some(done)) by {
        reveal_with_fuel(walk, 3);
        assert(fits(Pat::Nothing, t, end, end));
        assert(fits(Pat::Nothing, t, k, k));
    }
}

} // verus!
