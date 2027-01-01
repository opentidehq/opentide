//! The first of the least or greatest of some values, by a list of what each counts as: where
//! that one stands in it, once it is sorted, is where the value stands in the list of values.
#[cfg(not(verus_keep_ghost))]
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_calls, lemma_one_again, made_call, plain_call,
};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, says_function, says_term, terms_say};
use crate::spl::table::whole;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, get, placed, position_of, present, some_missing, sorted,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Text, Value, key, keys, listed, one};
use vstd::prelude::*;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- The order of numbers and texts
/// Whether a value counts as a number or a text.
pub(super) open spec fn counts(v: Value) -> bool {
    key(v) is Number || key(v) is Str
}

/// How two values stand.
pub(super) open spec fn stand(a: Value, b: Value) -> Order {
    keys(key(a), key(b))
}

/// The order of a module's sort.
pub(super) open spec fn by_key() -> spec_fn(Value, Value) -> Order {
    |a: Value, b: Value| keys(key(a), key(b))
}

/// It is an order.
pub(super) proof fn lemma_stand(a: Value, b: Value, c: Value)
    requires
        counts(a),
        counts(b),
        counts(c),
    ensures
        stand(a, b) is Tied <==> key(a) == key(b),
        stand(a, b) is After <==> stand(b, a) is Before,
        !(stand(a, b) is After) && !(stand(b, c) is After) ==> !(stand(a, c) is After),
        !(stand(a, b) is After) && stand(b, c) is Before ==> stand(a, c) is Before,
        stand(a, b) is Before && !(stand(b, c) is After) ==> stand(a, c) is Before,
{
    if let (Key::Str(x), Key::Str(y)) = (key(a), key(b)) {
        lemma_texts(x, y);
    }
    if let (Key::Str(x), Key::Str(y)) = (key(b), key(c)) {
        lemma_texts(x, y);
    }
    if let (Key::Str(x), Key::Str(y)) = (key(a), key(c)) {
        lemma_texts(x, y);
    }
    if let (Key::Str(x), Key::Str(y), Key::Str(z)) = (key(a), key(b), key(c)) {
        if stand(a, b) is Before && stand(b, c) is Before {
            lemma_texts_go_on(x, y, z);
        }
    }
}

/// Whether one is better than another.
pub(super) open spec fn betters(o: Order, greatest: bool) -> bool {
    (greatest && o is After) || (!greatest && o is Before)
}

/// Where the first of the best stands.
pub(super) open spec fn first_best(of: Seq<Value>, greatest: bool) -> int
    decreases of.len(),
{
    if of.len() <= 1 {
        0
    } else {
        let before = first_best(of.drop_last(), greatest);
        if betters(stand(of.last(), of[before]), greatest) {
            of.len() - 1
        } else {
            before
        }
    }
}

/// None is better than it, and each before it is worse.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_first_best(of: Seq<Value>, greatest: bool)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> counts(#[trigger] of[i]),
    ensures
        0 <= first_best(of, greatest) < of.len(),
        forall|i: int|
            0 <= i < of.len() ==> !betters(
                stand(#[trigger] of[i], of[first_best(of, greatest)]),
                greatest,
            ),
        forall|i: int|
            0 <= i < first_best(of, greatest) ==> key(#[trigger] of[i]) != key(
                of[first_best(of, greatest)],
            ),
    decreases of.len(),
{
    let k = first_best(of, greatest);
    if of.len() == 1 {
        assert(counts(of[0]));
        lemma_stand(of[0], of[0], of[0]);
    } else {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies counts(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_first_best(rest, greatest);
        let b = first_best(rest, greatest);
        let last = of.last();
        assert(counts(of[of.len() - 1]) && counts(of[b]));
        lemma_stand(last, last, last);
        lemma_stand(last, of[b], last);
        assert forall|i: int| 0 <= i < of.len() implies !betters(
            stand(#[trigger] of[i], of[k]),
            greatest,
        ) by {
            assert(counts(of[i]));
            if i < rest.len() {
                assert(rest[i] == of[i] && rest[b] == of[b]);
                assert(!betters(stand(rest[i], rest[b]), greatest));
                lemma_stand(of[i], of[b], last);
                lemma_stand(last, of[b], of[i]);
                lemma_stand(of[i], last, of[b]);
            }
        }
        assert forall|i: int| 0 <= i < k implies key(#[trigger] of[i]) != key(of[k]) by {
            assert(rest[i] == of[i] && rest[b] == of[b]);
            assert(counts(of[i]));
            if k != b {
                assert(!betters(stand(rest[i], rest[b]), greatest));
                lemma_stand(of[i], last, of[b]);
            }
        }
    }
}

/// Where a value that counts as that one is first found.
proof fn lemma_position(of: Seq<Value>, v: Value, k: int, i: nat)
    requires
        i <= k < of.len(),
        key(of[k]) == key(v),
        forall|j: int| i <= j < k ==> key(#[trigger] of[j]) != key(v),
    ensures
        position_of(of, v, i) == int_value(k),
    decreases k - i,
{
    if i < k {
        assert(key(of[i as int]) != key(v));
        lemma_position(of, v, k, i + 1);
    }
}

// ---- What sorting puts first and last
/// One more, put in its place.
#[verifier::spinoff_prover]
proof fn lemma_placed(of: Seq<Value>, x: Value)
    requires
        counts(x),
        forall|i: int| 0 <= i < of.len() ==> counts(#[trigger] of[i]),
        forall|i: int| 0 <= i < of.len() ==> !(stand(of[0], #[trigger] of[i]) is After),
    ensures
        ({
            let r = placed(of, x, by_key());
            &&& r.len() == of.len() + 1
            &&& forall|i: int| 0 <= i < r.len() ==> counts(#[trigger] r[i])
            &&& forall|i: int| 0 <= i < r.len() ==> !(stand(r[0], #[trigger] r[i]) is After)
            &&& r[0] == (if of.len() > 0 && !(stand(of[0], x) is After) {
                of[0]
            } else {
                x
            })
            &&& r.last() == (if of.len() > 0 && stand(of.last(), x) is After {
                of.last()
            } else {
                x
            })
        }),
    decreases of.len(),
{
    let r = placed(of, x, by_key());
    lemma_stand(x, x, x);
    if of.len() > 0 {
        let last = of.last();
        assert(counts(of[of.len() - 1]) && counts(of[0]));
        assert(!(stand(of[0], of[of.len() - 1]) is After));
        lemma_stand(of[0], last, x);
        lemma_stand(x, of[0], last);
        lemma_stand(of[0], x, x);
        lemma_stand(last, x, x);
        if by_key()(last, x) is After {
            let rest = of.drop_last();
            assert forall|i: int| 0 <= i < rest.len() implies counts(#[trigger] rest[i]) && !(stand(
                rest[0],
                rest[i],
            ) is After) by {
                assert(rest[i] == of[i] && rest[0] == of[0]);
            }
            lemma_placed(rest, x);
            let less = placed(rest, x, by_key());
            assert(r == less.push(last));
            assert forall|i: int| 0 <= i < r.len() implies counts(#[trigger] r[i]) && !(stand(
                r[0],
                r[i],
            ) is After) by {
                assert(r[0] == less[0]);
                if i < less.len() {
                    assert(r[i] == less[i]);
                }
            }
        } else {
            assert(r == of.push(x));
            assert forall|i: int| 0 <= i < r.len() implies counts(#[trigger] r[i]) && !(stand(
                r[0],
                r[i],
            ) is After) by {
                if i < of.len() {
                    assert(r[i] == of[i]);
                }
            }
        }
    }
}

/// Sorted, the first counts as the least, and the last as the greatest.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sorted(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> counts(#[trigger] of[i]),
    ensures
        ({
            let r = sorted(of, by_key());
            &&& r.len() == of.len()
            &&& forall|i: int| 0 <= i < r.len() ==> counts(#[trigger] r[i])
            &&& forall|i: int| 0 <= i < r.len() ==> !(stand(r[0], #[trigger] r[i]) is After)
            &&& of.len() > 0 ==> key(r[0]) == key(of[first_best(of, false)]) && key(r.last())
                == key(of[first_best(of, true)])
        }),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_last();
        let x = of.last();
        assert forall|i: int| 0 <= i < rest.len() implies counts(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        assert(counts(of[of.len() - 1]));
        lemma_sorted(rest);
        let less = sorted(rest, by_key());
        lemma_placed(less, x);
        if rest.len() > 0 {
            lemma_first_best(rest, false);
            lemma_first_best(rest, true);
            let (a, b) = (rest[first_best(rest, false)], rest[first_best(rest, true)]);
            assert(a == of[first_best(rest, false)] && b == of[first_best(rest, true)]);
            lemma_stand(x, a, x);
            lemma_stand(a, x, a);
            lemma_stand(b, x, b);
            lemma_stand(x, b, x);
            assert(counts(less[0]) && counts(less[less.len() - 1]));
            assert(stand(less[0], x) == stand(a, x));
            assert(stand(less.last(), x) == stand(b, x));
            let r = sorted(of, by_key());
            assert(r == placed(less, x, by_key()));
            assert(key(r[0]) == key(of[first_best(of, false)]));
            assert(key(r.last()) == key(of[first_best(of, true)]));
        } else {
            assert(less.len() == 0);
            assert(of[0] == x);
            assert(sorted(of, by_key())[0] == x);
        }
    }
}

// ---- What the module's functions of lists give
/// The place of the best in a list that has each value as it counts.
pub(super) open spec fn picked_of(values: Seq<Value>, ranks: Seq<Value>, greatest: bool) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else {
        values[first_best(ranks, greatest)]
    }
}

/// The value at the place where the best stands, by the three calls that find it.
#[verifier::spinoff_prover]
proof fn lemma_picked(values: Seq<Value>, ranks: Seq<Value>, greatest: bool)
    requires
        values.len() == ranks.len(),
        fits(values.len() as int),
        forall|i: int| 0 <= i < ranks.len() ==> counts(#[trigger] ranks[i]),
    ensures
        ({
            let ordered = Value::List(sorted(ranks, by_key()));
            let best = get(
                ordered,
                Value::Int(
                    if greatest {
                        -1
                    } else {
                        0
                    },
                ),
            );
            let place = if best is Missing {
                Value::Missing
            } else {
                position_of(ranks, best, 0)
            };
            &&& ranks.len() == 0 <==> best is Missing
            &&& get(Value::List(values), place) == picked_of(values, ranks, greatest) || ranks.len()
                == 0
        }),
{
    lemma_sorted(ranks);
    let r = sorted(ranks, by_key());
    let at = Value::Int(
        if greatest {
            -1
        } else {
            0
        },
    );
    assert(one(at) == at);
    assert(listed(Value::List(r)) == r);
    let best = get(Value::List(r), at);
    if ranks.len() > 0 {
        let k = first_best(ranks, greatest);
        lemma_first_best(ranks, greatest);
        assert(best == if greatest {
            r.last()
        } else {
            r[0]
        });
        assert(counts(r[0]) && counts(r[r.len() - 1]));
        lemma_position(ranks, best, k, 0);
        assert(one(Value::Int(k)) == Value::Int(k));
        assert(listed(Value::List(values)) == values);
    }
}

/// The functions of lists that are called here.
spec fn of_lists(name: Text) -> Option<means::Function> {
    if name == "list_concat"@ {
        Some(means::Function::ListConcat)
    } else if name == "list_sort"@ {
        Some(means::Function::ListSort)
    } else if name == "index_of"@ {
        Some(means::Function::IndexOf)
    } else {
        None
    }
}

/// A call of one of them is read as it.
#[verifier::spinoff_prover]
proof fn lemma_read(name: Text, args: formal::Json, f: means::Function)
    requires
        of_lists(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == of_lists(name),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of"];
    reveal(says_function);
    reveal(form::function_form);
    lemma_calls(name, args);
}

/// The values of some values one after the other.
pub(super) open spec fn joined_up(values: Seq<Value>) -> Seq<Value> {
    present(values.map_values(|v: Value| listed(v)).flatten())
}

#[verifier::spinoff_prover]
proof fn lemma_joined(e: Env, values: Seq<Value>)
    ensures
        comes_out(e, means::Function::ListConcat, values, Value::List(joined_up(values))),
{
    reveal(call);
}

#[verifier::spinoff_prover]
proof fn lemma_ordered(e: Env, of: Seq<Value>)
    ensures
        comes_out(
            e,
            means::Function::ListSort,
            seq![Value::List(of)],
            Value::List(sorted(of, by_key())),
        ),
{
    let v = Value::List(of);
    let given = seq![v];
    assert(given[0] == v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::ListSort, given, false, inner) == Ok::<Value, Stop>(
            Value::List(sorted(of, by_key())),
        ) by {
        reveal(call);
        reveal(function);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_place(e: Env, of: Seq<Value>, v: Value)
    ensures
        comes_out(
            e,
            means::Function::IndexOf,
            seq![Value::List(of), v],
            if v is Missing {
                Value::Missing
            } else {
                position_of(of, v, 0)
            },
        ),
{
    let given = seq![Value::List(of), v];
    assert(given[0] == Value::List(of) && given[1] == v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::IndexOf, given, false, inner) == Ok::<Value, Stop>(
            if v is Missing {
                Value::Missing
            } else {
                position_of(of, v, 0)
            },
        ) by {
        reveal(call);
        reveal(function);
        if some_missing(given) {
            let i = choose|i: int| 0 <= i < given.len() && (#[trigger] given[i]) is Missing;
            assert(i == 1);
        } else {
            assert(!(given[1] is Missing));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_got(e: Env, of: Seq<Value>, at: Value)
    ensures
        comes_out(
            e,
            means::Function::Get,
            seq![Value::List(of), at],
            if at is Missing {
                Value::Missing
            } else {
                get(Value::List(of), at)
            },
        ),
{
    let given = seq![Value::List(of), at];
    assert(given[0] == Value::List(of) && given[1] == at);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::Get, given, false, inner) == Ok::<Value, Stop>(
            if at is Missing {
                Value::Missing
            } else {
                get(Value::List(of), at)
            },
        ) by {
        reveal(call);
        reveal(function);
        if some_missing(given) {
            let i = choose|i: int| 0 <= i < given.len() && (#[trigger] given[i]) is Missing;
            assert(i == 1);
        } else {
            assert(!(given[1] is Missing));
        }
    }
}

} // verus!

/// A call of a function of lists.
#[verus_spec(r =>
    requires
        of_lists(name@) is Some,
    ensures
        plainly(r.formal()),
        made_call(r, of_lists(name@)->0, args@),
)]
fn lists_call(name: &str, args: Vec<Term>) -> Term {
    proof_decl! { let ghost given = args@; }
    let r = Term::call(name, args);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == of_lists(name@)->0 && terms_say(each(given), xs)) by {
            lemma_read(name@, each(given), x->Call_0);
        }
    }
    r
}

/// The values of some terms one after the other, as one list.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, parts@, at, values)
            ==> worth(w, r, at, Value::List(joined_up(values))),
)]
pub(super) fn one_list(parts: Vec<Term>) -> Term {
    proof_decl! { let ghost given = parts@; }
    proof! { letters!["list_concat"]; }
    let r = lists_call("list_concat", parts);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>| #[trigger] all_worth(w, given, at, values)
            implies worth(w, r, at, Value::List(joined_up(values))) by {
            lemma_joined(w.env, values);
            lemma_call_worth(w, r, means::Function::ListConcat, given, at, values, Value::List(joined_up(values)));
        }
    }
    r
}

verus! {

/// Whether two terms are a list of values and one of what each of them counts as.
pub(super) open spec fn two_lists(
    w: World,
    values: Term,
    ranks: Term,
    at: Scope,
    of: Seq<Value>,
    by: Seq<Value>,
) -> bool {
    &&& worth(w, values, at, Value::List(of))
    &&& worth(w, ranks, at, Value::List(by))
    &&& of.len() == by.len()
    &&& fits(of.len() as int)
    &&& forall|i: int| 0 <= i < by.len() ==> counts(#[trigger] by[i])
}

} // verus!

/// The first of the best of some values, by a list of what each counts as.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, of: Seq<Value>, by: Seq<Value>| #[trigger] two_lists(w, values, ranks, at, of, by)
            ==> worth(w, r, at, picked_of(of, by, greatest)),
)]
pub(super) fn best_of(values: Term, ranks: Term, greatest: bool) -> Term {
    proof! { letters!["list_sort" "index_of" "list_concat" "split" "join" "size" "list" "get" "concat"]; }
    let sorts = vec![ranks.again()];
    proof_decl! { let ghost a = sorts@; }
    let ordered = lists_call("list_sort", sorts);
    let edge = whole(if greatest { -1 } else { 0 });
    let ends = vec![ordered, edge];
    proof_decl! { let ghost b = ends@; }
    let best = plain_call("get", ends);
    let places = vec![ranks, best];
    proof_decl! { let ghost c = places@; }
    let place = lists_call("index_of", places);
    let gets = vec![values, place];
    proof_decl! { let ghost d = gets@; }
    let r = plain_call("get", gets);
    proof! {
        let end = if greatest { -1int } else { 0 };
        assert forall|w: World, at: Scope, of: Seq<Value>, by: Seq<Value>| #[trigger] two_lists(w, values, ranks, at, of, by)
            implies worth(w, r, at, picked_of(of, by, greatest)) by {
            let sorted_by = Value::List(sorted(by, by_key()));
            let got = get(sorted_by, Value::Int(end));
            let found = if got is Missing { Value::Missing } else { position_of(by, got, 0) };
            lemma_picked(of, by, greatest);
            lemma_ordered(w.env, by);
            assert(worth(w, a[0], at, Value::List(by)));
            lemma_call_worth(w, ordered, means::Function::ListSort, a, at, seq![Value::List(by)], sorted_by);
            lemma_got(w.env, sorted(by, by_key()), Value::Int(end));
            assert(worth(w, b[0], at, sorted_by) && worth(w, b[1], at, Value::Int(end)));
            lemma_call_worth(w, best, means::Function::Get, b, at, seq![sorted_by, Value::Int(end)], got);
            lemma_place(w.env, by, got);
            assert(worth(w, c[0], at, Value::List(by)) && worth(w, c[1], at, got));
            lemma_call_worth(w, place, means::Function::IndexOf, c, at, seq![Value::List(by), got], found);
            lemma_got(w.env, of, found);
            assert(worth(w, d[0], at, Value::List(of)) && worth(w, d[1], at, found));
            lemma_call_worth(w, r, means::Function::Get, d, at, seq![Value::List(of), found], picked_of(of, by, greatest));
        }
    }
    r
}
