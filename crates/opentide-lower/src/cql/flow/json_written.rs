//! Every leaf of a value that a text reads has a value that `parseJson()` may write: a
//! number with a fraction or an exponent is read from a text that is that number and
//! nothing else.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::{
    exponent, items, lemma_unspaced, members, number as json_number, read_json, starts, unspaced,
    value,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    element_path, element_runs, huge, json_leaves, json_written, member_path, member_runs,
    said_value, unless_array,
};
#[cfg(verus_keep_ghost)]
use super::json_top::lemma_flat_all;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{json_text, reads_back, shown, whole_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;

verus! {

/// Whether each number of a value that has a fraction or an exponent has a text.
pub open spec fn writable(j: Json) -> bool
    decreases j,
{
    match j {
        Json::Real(r) => exists|t: Text| #[trigger]
            json_number(t) == Some((Json::Real(r), Seq::<char>::empty())),
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> writable(#[trigger] of[i]),
        Json::Object(of) => forall|i: int| 0 <= i < of.len() ==> writable((#[trigger] of[i]).1),
        _ => true,
    }
}

/// The digits at the start of the start of a text.
proof fn lemma_leading_take(s: Text, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        leading(s) <= s.len(),
        leading(s.take(n)) == if leading(s) <= n {
            leading(s)
        } else {
            n as nat
        },
    decreases s.len(),
{
    if s.len() > 0 {
        if n > 0 {
            lemma_leading_take(s.skip(1), n - 1);
            assert(s.take(n).skip(1) =~= s.skip(1).take(n - 1));
        } else {
            lemma_leading_take(s.skip(1), 0);
        }
    }
}

/// An exponent read alone is read whole.
proof fn lemma_exponent_alone(s: Text)
    ensures
        exponent(s) <= s.len(),
        exponent(s.take(exponent(s) as int)) == exponent(s),
{
    if s.len() > 0 {
        lemma_leading_take(s.skip(1), 0);
        if s.len() > 1 {
            lemma_leading_take(s.skip(2), 0);
        }
        let n = exponent(s) as int;
        if n > 0 {
            let sign: int = if s.len() > 1 && (s[1] == '+' || s[1] == '-') {
                2
            } else {
                1
            };
            let digits = leading(s.skip(sign));
            lemma_leading_take(s.skip(sign), digits as int);
            assert(s.take(n).skip(sign) =~= s.skip(sign).take(digits as int));
        }
    }
}

/// A start of a text that holds the digits after its sign, its fraction and its
/// exponent has the same ones.
#[verifier::spinoff_prover]
proof fn lemma_number_parts(s: Text, sign: int, point: int, decimals: int, after: int, long: int)
    requires
        0 <= sign <= 1,
        sign <= s.len(),
        point == sign + leading(s.skip(sign)),
        decimals == if point < s.len() && s[point] == '.' {
            leading(s.skip(point + 1)) as int
        } else {
            0
        },
        after == if decimals > 0 {
            point + 1 + decimals
        } else {
            point
        },
        long == after + exponent(s.skip(after)),
    ensures
        point <= after <= long <= s.len(),
        s.take(long).len() == long,
        leading(s.take(long).skip(sign)) == leading(s.skip(sign)),
        (if point < long && s.take(long)[point] == '.' {
            leading(s.take(long).skip(point + 1)) as int
        } else {
            0
        }) == decimals,
        exponent(s.take(long).skip(after)) == exponent(s.skip(after)),
{
    lemma_leading_take(s.skip(sign), 0);
    if point < s.len() {
        lemma_leading_take(s.skip(point + 1), 0);
    }
    assert(after <= s.len());
    lemma_exponent_alone(s.skip(after));
    let exp = exponent(s.skip(after)) as int;
    let t = s.take(long);
    lemma_leading_take(s.skip(sign), long - sign);
    assert(t.skip(sign) =~= s.skip(sign).take(long - sign));
    if point < long && t[point] == '.' {
        lemma_leading_take(s.skip(point + 1), long - point - 1);
        assert(t.skip(point + 1) =~= s.skip(point + 1).take(long - point - 1));
    }
    assert(t.skip(after) =~= s.skip(after).take(exp));
}

/// The text of a number with a fraction or an exponent reads as that number, alone.
#[verifier::spinoff_prover]
proof fn lemma_number_alone(s: Text)
    ensures
        json_number(s) matches Some((j, _)) ==> writable(j),
{
    if let Some((j, rest)) = json_number(s) {
        if let Json::Real(r) = j {
            let sign: int = if s.len() > 0 && s[0] == '-' {
                1
            } else {
                0
            };
            let point = sign + leading(s.skip(sign));
            let decimals: int = if point < s.len() && s[point] == '.' {
                leading(s.skip(point + 1)) as int
            } else {
                0
            };
            let after = if decimals > 0 {
                point + 1 + decimals
            } else {
                point
            };
            let long = after + exponent(s.skip(after));
            lemma_number_parts(s, sign, point, decimals, after, long);
            let t = s.take(long);
            assert(t.take(long) =~= t);
            assert(t.skip(long) =~= Seq::<char>::empty());
            assert(json_number(t) == Some((Json::Real(r), Seq::<char>::empty())));
        }
    }
}

proof fn lemma_value_writable(s: Text)
    ensures
        value(s) matches Some((j, _)) ==> writable(j),
    decreases s.len(), 2nat,
{
    lemma_unspaced(s);
    let t = unspaced(s);
    if t.len() > 0 {
        lemma_unspaced(t.skip(1));
        lemma_number_alone(t);
        lemma_items_writable(unspaced(t.skip(1)));
        lemma_members_writable(unspaced(t.skip(1)));
    }
}

proof fn lemma_items_writable(s: Text)
    ensures
        items(s) matches Some((all, _)) ==> forall|i: int|
            0 <= i < all.len() ==> writable(#[trigger] all[i]),
    decreases s.len(), 3nat,
{
    lemma_value_writable(s);
    if let Some((first, rest)) = value(s) {
        let rest = unspaced(rest);
        if !starts(rest, seq![']']) && starts(rest, seq![',']) && rest.len() <= s.len() {
            lemma_items_writable(rest.skip(1));
            if let Some((others, _)) = items(rest.skip(1)) {
                assert forall|i: int| 0 <= i < (seq![first] + others).len() implies writable(
                    #[trigger] (seq![first] + others)[i],
                ) by {
                    if i > 0 {
                        assert((seq![first] + others)[i] == others[i - 1]);
                    }
                }
            }
        }
    }
}

proof fn lemma_members_writable(s: Text)
    ensures
        members(s) matches Some((all, _)) ==> forall|i: int|
            0 <= i < all.len() ==> writable((#[trigger] all[i]).1),
    decreases s.len(), 3nat,
{
    lemma_unspaced(s);
    let s1 = unspaced(s);
    if starts(s1, seq!['"']) {
        if let Some((name, rest)) = opentide_semantics::grammar::string_rest(s1.skip(1)) {
            let rest = unspaced(rest);
            if starts(rest, seq![':']) && rest.len() <= s.len() {
                lemma_value_writable(rest.skip(1));
                if let Some((first, after)) = value(rest.skip(1)) {
                    let after = unspaced(after);
                    if !starts(after, seq!['}']) && starts(after, seq![',']) && after.len()
                        <= s.len() {
                        lemma_members_writable(after.skip(1));
                        if let Some((others, _)) = members(after.skip(1)) {
                            let all = seq![(name, first)] + others;
                            assert forall|i: int| 0 <= i < all.len() implies writable(
                                (#[trigger] all[i]).1,
                            ) by {
                                if i > 0 {
                                    assert(all[i] == others[i - 1]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The leaves of a value that is writable are.
proof fn lemma_leaves_writable(j: Json, at: Text)
    requires
        writable(j),
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> writable((#[trigger] json_leaves(j, at)[m]).1),
    decreases j,
{
    let says = |one: (Text, Json)| writable(one.1);
    match j {
        Json::List(of) => if of.len() > 0 {
            let parts = element_runs(of, at);
            assert forall|i: int, k: int|
                0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
                #[trigger] parts[i][k],
            ) by {
                lemma_leaves_writable(of[i], element_path(at, i as nat));
                assert(parts[i] == json_leaves(of[i], element_path(at, i as nat)));
            }
            lemma_flat_all(parts, says);
            assert forall|m: int| 0 <= m < json_leaves(j, at).len() implies writable(
                (#[trigger] json_leaves(j, at)[m]).1,
            ) by {
                assert(says(parts.flatten()[m]));
            }
        },
        Json::Object(of) => if of.len() > 0 {
            let parts = member_runs(of, at);
            assert forall|i: int, k: int|
                0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
                #[trigger] parts[i][k],
            ) by {
                assert(writable(of[i].1));
                lemma_leaves_writable(of[i].1, member_path(at, of[i].0));
                assert(parts[i] == json_leaves(of[i].1, member_path(at, of[i].0)));
            }
            lemma_flat_all(parts, says);
            assert forall|m: int| 0 <= m < json_leaves(j, at).len() implies writable(
                (#[trigger] json_leaves(j, at)[m]).1,
            ) by {
                assert(says(parts.flatten()[m]));
            }
        },
        _ => {},
    }
}

/// A value that a writable leaf may write.
pub open spec fn written_of(leaf: Json, e: Env, long: Value) -> Value {
    choose|v: Value| json_written(leaf, v, e, long)
}

/// Each leaf of what a text reads may write [`written_of`] it.
pub proof fn lemma_read_written(s: Text, e: Env)
    ensures
        read_json(s) matches Some(j) ==> forall|m: int, long: Value|
            0 <= m < json_leaves(j, Seq::empty()).len() ==> #[trigger] json_written(
                json_leaves(j, Seq::empty())[m].1,
                written_of(json_leaves(j, Seq::empty())[m].1, e, long),
                e,
                long,
            ),
{
    lemma_value_writable(s);
    if let Some(j) = read_json(s) {
        lemma_leaves_writable(j, Seq::empty());
        assert forall|m: int, long: Value|
            0 <= m < json_leaves(j, Seq::empty()).len() implies #[trigger] json_written(
            json_leaves(j, Seq::empty())[m].1,
            written_of(json_leaves(j, Seq::empty())[m].1, e, long),
            e,
            long,
        ) by {
            let leaf = json_leaves(j, Seq::empty())[m].1;
            let some = match leaf {
                Json::Null => Value::Missing,
                Json::Str(text) => Value::Str(text),
                Json::Int(n) => if fits(n) {
                    Value::Str(super::super::stages::parsed::whole_text(n))
                } else {
                    unless_array(whole_value(n), long)
                },
                Json::Bool(b) => said_value(e, Value::Bool(b)),
                Json::Real(r) => if huge(Value::Real(r)) {
                    unless_array(Value::Real(r), long)
                } else if is_finite(r) && reads_back(r) {
                    Value::Str(
                        choose|t: Text| #[trigger]
                            json_number(t) == Some((Json::Real(r), Seq::<char>::empty())),
                    )
                } else {
                    unless_array(Value::Real(r), Value::Str(json_text(shown(Value::Real(r)))))
                },
                _ => Value::Str(Seq::empty()),
            };
            assert(writable(leaf));
            assert(json_written(leaf, some, e, long));
        }
    }
}

} // verus!
