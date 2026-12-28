//! Functions of a value's elements and names (specs/mir.md, "Functions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{as_text as formal_text, json_text, shown};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Text, Value as Means, gathered, listed, one as formal_one, place, value_at,
};

use crate::as_text::as_json;
use crate::compared::same_text;
use crate::keyed::{again, all_again, alone, one};
use crate::lists::{extreme, present};
use crate::read::characters;
use crate::sized::whole;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};

/// The elements of a value: one that is no list is one element.
#[verus_spec(r =>
    ensures
        values_of(r) == listed(value_of(*of)),
)]
pub(crate) fn elements(of: &Value) -> Vec<Value> {
    match of {
        Value::List(all) => all_again(all),
        _ => alone(again(of)),
    }
}

verus! {

/// The elements of some values, one after the other.
pub open(crate) spec fn elements_of(of: Seq<Means>) -> Seq<Means> {
    of.map_values(|v: Means| listed(v)).flatten()
}

/// One list more adds its elements.
pub(crate) proof fn lemma_one_more<A>(of: Seq<Seq<A>>, last: Seq<A>)
    ensures
        of.push(last).flatten() == of.flatten() + last,
    decreases of.len(),
{
    let all = of.push(last);
    if of.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(all.drop_first().flatten() =~= Seq::empty());
        assert(all.flatten() == all.first() + all.drop_first().flatten());
        assert(all.flatten() =~= last);
        assert(of.flatten() + last =~= last);
    } else {
        lemma_one_more(of.drop_first(), last);
        assert(all.drop_first() =~= of.drop_first().push(last));
        assert(all.flatten() =~= of.flatten() + last);
    }
}

/// The same for the elements of values.
proof fn lemma_elements(of: Seq<Means>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        elements_of(of.take(i + 1)) == elements_of(of.take(i)) + listed(of[i]),
{
    let list = |v: Means| listed(v);
    lemma_one_more(of.take(i).map_values(list), listed(of[i]));
    assert(of.take(i + 1).map_values(list) =~= of.take(i).map_values(list).push(listed(of[i])));
}

} // verus!

/// The elements of some values, without `missing`.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::present(elements_of(values_of(*of))),
)]
pub fn list_concat(of: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0).map_values(|v: Means| listed(v)) =~= Seq::empty());
        assert(values_of(out) =~= formal::present(elements_of(all.take(0))));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            values_of(out) == formal::present(elements_of(all.take(i as int))),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = values_of(out); }
        let mut more = present(&elements(&of[i]));
        proof_decl! { let ghost new = values_of(more); }
        out.append(&mut more);
        proof! {
            assert(values_of(out) =~= was + new);
            assert(all[i as int] == value_of(of@[i as int]));
            lemma_elements(all, i as int);
            Seq::filter_distributes_over_add(
                elements_of(all.take(i as int)),
                listed(all[i as int]),
                |v: Means| !(v is Missing),
            );
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// What several values have, as one list: `missing` when none has any.
#[verus_spec(r =>
    ensures
        value_of(r) == gathered(values_of(*found)),
)]
pub(crate) fn gather(found: &Vec<Value>) -> Value {
    let all = list_concat(found);
    proof! { assert(values_of(all).len() == all@.len()); }
    if all.is_empty() {
        Value::Missing
    } else {
        Value::List(all)
    }
}

/// Each value, a list of one being that one.
#[verus_spec(r =>
    ensures
        values_of(r) == values_of(*of).map_values(|v: Means| formal_one(v)),
        r@.len() == of@.len(),
)]
pub(crate) fn ones(of: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            all == values_of(*of),
            all.len() == of@.len(),
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == formal_one(all[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(again(one(&of[i])));
        proof! { assert(all[i as int] == value_of(of@[i as int])); }
        i += 1;
    }
    proof! { assert(values_of(out) =~= all.map_values(|v: Means| formal_one(v))); }
    out
}

/// "The first value that is not `missing`"; with `empty`, nor an empty text.
#[verus_spec(r =>
    ensures
        ({
            let left = values_of(*of).filter(
                |v: Means| !(v is Missing) && !(empty && v == Means::Str(Seq::empty())),
            );
            value_of(r) == if left.len() == 0 {
                Means::Missing
            } else {
                left[0]
            }
        }),
)]
pub fn coalesce(of: &Vec<Value>, empty: bool) -> Value {
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(*of);
        let ghost says = |v: Means| !(v is Missing) && !(empty && v == Means::Str(Seq::empty()));
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0).filter(says) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            says == |v: Means| !(v is Missing) && !(empty && v == Means::Str(Seq::empty())),
            all.take(i as int).filter(says).len() == 0,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            assert(all[i as int] == value_of(of@[i as int]));
            assert(all =~= all.take(i as int) + all.skip(i as int));
            Seq::filter_distributes_over_add(all.take(i as int), all.skip(i as int), says);
        }
        if stays(&of[i], empty) {
            proof! {
                let rest = all.skip(i as int);
                assert(rest =~= seq![all[i as int]] + rest.skip(1));
                Seq::filter_distributes_over_add(seq![all[i as int]], rest.skip(1), says);
                reveal(Seq::filter);
                let first = seq![all[i as int]];
                assert(first.drop_last() =~= Seq::empty());
                assert(first.last() == all[i as int]);
                assert(first.filter(says) =~= first);
                assert(all.filter(says)[0] == all[i as int]);
            }
            return again(&of[i]);
        }
        proof! {
            reveal(Seq::filter);
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == all[i as int]);
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Value::Missing
}

/// Whether `coalesce` takes a value.
#[verus_spec(r =>
    ensures
        r == (!(value_of(*v) is Missing) && !(empty && value_of(*v) == Means::Str(Seq::empty()))),
)]
fn stays(v: &Value, empty: bool) -> bool {
    if matches!(v, Value::Missing) {
        return false;
    }
    if !empty {
        return true;
    }
    match v {
        Value::Str(s) => {
            let some = characters(s.as_str());
            proof! { assert(s@.len() == 0 ==> s@ =~= Seq::empty()); }
            !some.is_empty()
        }
        _ => true,
    }
}

/// The least or the greatest "of the arguments that are not `missing`";
/// `missing` for a list.
#[verus_spec(r =>
    ensures
        ({
            let left = formal::present(values_of(*of).map_values(|v: Means| formal_one(v)));
            value_of(r) == if exists|i: int|
                0 <= i < left.len() && (#[trigger] left[i]) is List {
                Means::Missing
            } else {
                formal::extreme(left, greatest)
            }
        }),
)]
pub fn most(of: &Vec<Value>, greatest: bool) -> Value {
    let left = present(&ones(of));
    if some_list(&left, 0) {
        Value::Missing
    } else {
        extreme(&left, greatest)
    }
}

/// Whether one of some values, from a place on, is a list.
#[verus_spec(r =>
    ensures
        r == exists|i: int| from <= i < values_of(*of).len() && (#[trigger] values_of(*of)[i]) is List,
)]
pub(crate) fn some_list(of: &Vec<Value>, from: usize) -> bool {
    let mut i = from;
    proof_decl! { let ghost all = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            all == values_of(*of),
            all.len() == of@.len(),
            forall|k: int| from <= k < i && k < all.len() ==> !((#[trigger] all[k]) is List),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(all[i as int] == value_of(of@[i as int])); }
        if matches!(of[i], Value::List(_)) {
            return true;
        }
        i += 1;
    }
    false
}

/// The value a map has under a name.
#[verus_spec(r =>
    ensures
        value_of(r) == value_at(record_of(*of), name@),
)]
pub(crate) fn at_name(of: &Vec<(String, Value)>, name: &str) -> Value {
    let wanted = characters(name);
    let mut i: usize = of.len();
    proof_decl! { let ghost all = record_of(*of); }
    proof! { assert(all.take(i as int) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            wanted@ == name@,
            all == record_of(*of),
            all.len() == of@.len(),
            place(all, name@) == place(all.take(i as int), name@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! {
            let upto = all.take(i + 1);
            assert(upto.drop_last() =~= all.take(i as int));
            assert(upto.last() == all[i as int]);
            assert(all[i as int] == (of@[i as int].0@, value_of(of@[i as int].1)));
        }
        if same_text(wanted.as_slice(), of[i].0.as_str()) {
            return again(&of[i].1);
        }
    }
    Value::Missing
}

/// What each element that is a map has under a name, as one list.
#[verus_spec(r =>
    ensures
        value_of(r) == gathered(
            listed(value_of(*of)).map_values(
                |x: Means|
                    if formal_one(x) is Map {
                        value_at(formal_one(x)->Map_0, name@)
                    } else {
                        Means::Missing
                    },
            ),
        ),
)]
fn of_each(of: &Value, name: &str) -> Value {
    let items = elements(of);
    let mut found: Vec<Value> = Vec::with_capacity(items.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(items);
        let ghost has = |x: Means|
            if formal_one(x) is Map {
                value_at(formal_one(x)->Map_0, name@)
            } else {
                Means::Missing
            };
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            found@.len() == i,
            all == values_of(items),
            all.len() == items@.len(),
            has == |x: Means|
                if formal_one(x) is Map {
                    value_at(formal_one(x)->Map_0, name@)
                } else {
                    Means::Missing
                },
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] found@[k]) == has(all[k]),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof! { assert(all[i as int] == value_of(items@[i as int])); }
        found.push(match one(&items[i]) {
            Value::Map(of) => at_name(of, name),
            _ => Value::Missing,
        });
        i += 1;
    }
    proof! { assert(values_of(found) =~= all.map_values(has)); }
    gather(&found)
}

/// "A whole number is a place in a list, from 0, negative from the end, also
/// where a map stands for the list of it. […] A text is a key of a map, and on a
/// list gives that key of each element. A key of another type finds nothing."
#[verus_spec(r =>
    ensures
        value_of(r) == formal::get(value_of(*v), value_of(*at)),
)]
pub fn get(v: &Value, at: &Value) -> Value {
    match one(at) {
        Value::Str(name) => match v {
            Value::Map(of) => at_name(of, name.as_str()),
            _ => of_each(v, name.as_str()),
        },
        Value::Int(_) | Value::Real(_) => {
            let Some(n) = whole(at) else {
                return Value::Missing;
            };
            let items = elements(v);
            let size = items.len();
            let n = i128::from(n) + if n < 0 { size as i128 } else { 0 };
            if 0 <= n && n < size as i128 {
                #[expect(clippy::cast_sign_loss, reason = "it is a place in the list")]
                let n = n as usize;
                proof! { assert(values_of(items)[n as int] == value_of(items@[n as int])); }
                again(&items[n])
            } else {
                Value::Missing
            }
        }
        _ => Value::Missing,
    }
}

/// "A map's keys as maps of one key."
#[verus_spec(r =>
    ensures
        value_of(r) == match value_of(*v) {
            Means::Map(r) => Means::List(
                r.map_values(|x: (Text, Means)| Means::Map(seq![x])),
            ),
            _ => Means::Missing,
        },
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
pub fn entries(v: &Value) -> Value {
    let Value::Map(of) = v else {
        return Value::Missing;
    };
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = record_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            all == record_of(*of),
            all.len() == of@.len(),
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == Means::Map(seq![all[k]]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let mut only: Vec<(String, Value)> = Vec::with_capacity(1);
        only.push((of[i].0.clone(), again(&of[i].1)));
        proof! {
            assert(all[i as int] == (of@[i as int].0@, value_of(of@[i as int].1)));
            assert(record_of(only) =~= seq![all[i as int]]);
        }
        out.push(Value::Map(only));
        i += 1;
    }
    proof! { assert(values_of(out) =~= all.map_values(|x: (Text, Means)| Means::Map(seq![x]))); }
    Value::List(out)
}

/// "The name of the value's type." A list that a function made is a `list`, one
/// of a single value too.
#[verus_spec(r =>
    ensures
        r@ == formal::type_name(value_of(*v)),
)]
pub fn type_name(v: &Value) -> &'static str {
    match v {
        Value::Missing => "missing",
        Value::Bool(_) => "bool",
        Value::Int(_) => "int",
        Value::Real(_) => "real",
        Value::Str(_) => "string",
        Value::Time(_) => "time",
        Value::Duration(_) => "duration",
        Value::Ip(..) => "ip",
        Value::List(_) => "list",
        Value::Map(_) => "map",
    }
}

/// A value as JSON.
#[verus_spec(r =>
    ensures
        r@ == json_text(shown(value_of(*v))),
)]
pub fn to_json(v: &Value) -> String {
    let mut out = String::new();
    as_json(&mut out, v);
    proof! { assert(out@ =~= json_text(shown(value_of(*v)))); }
    out
}

/// How long the shortest of some lists is.
#[verus_spec(r =>
    ensures
        r == formal::shortest(values_of(*of)),
)]
fn shortest(of: &Vec<Value>) -> usize {
    let mut least: usize = 0;
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            least == formal::shortest(all.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let many = match &of[i] {
            Value::List(items) => {
                proof! { assert(values_of(*items).len() == items@.len()); }
                items.len()
            }
            _ => 1,
        };
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
            assert(next[0] == all[0]);
        }
        if i == 0 || many <= least {
            least = many;
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    least
}

verus! {

/// The shortest list is no longer than any.
proof fn lemma_shortest(of: Seq<Means>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        formal::shortest(of) <= listed(of[i]).len(),
    decreases of.len(),
{
    if of.len() > 1 && i < of.len() - 1 {
        lemma_shortest(of.drop_last(), i);
    }
}

} // verus!

/// The elements that stand in one place of some lists.
#[verus_spec(r =>
    requires
        at < formal::shortest(values_of(*of)),
    ensures
        values_of(r) == values_of(*of).map_values(|x: Means| listed(x)[at as int]),
)]
fn abreast(of: &Vec<Value>, at: usize) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            all == values_of(*of),
            all.len() == of@.len(),
            at < formal::shortest(all),
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == listed(all[k])[at as int],
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            lemma_shortest(all, i as int);
            assert(all[i as int] == value_of(of@[i as int]));
        }
        match &of[i] {
            Value::List(items) => {
                proof! {
                    assert(values_of(*items).len() == items@.len());
                    assert(values_of(*items)[at as int] == value_of(items@[at as int]));
                }
                out.push(again(&items[at]));
            }
            only => out.push(again(only)),
        }
        i += 1;
    }
    proof! {
        assert(values_of(out) =~= all.map_values(|x: Means| listed(x)[at as int]));
    }
    out
}

/// The elements that stand side by side in some lists, "as long as the
/// shortest".
#[verus_spec(r =>
    ensures
        values_of(r) == Seq::new(
            formal::shortest(values_of(*of)),
            |i: int| Means::List(values_of(*of).map_values(|x: Means| listed(x)[i])),
        ),
)]
pub fn list_zip(of: &Vec<Value>) -> Vec<Value> {
    let many = shortest(of);
    let mut out: Vec<Value> = Vec::with_capacity(many);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many,
            many == formal::shortest(values_of(*of)),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == Means::List(
                values_of(*of).map_values(|x: Means| listed(x)[k]),
            ),
        decreases many - i,
    ))]
    while i < many {
        out.push(Value::List(abreast(of, i)));
        i += 1;
    }
    proof! {
        assert(values_of(out) =~= Seq::new(
            formal::shortest(values_of(*of)),
            |i: int| Means::List(values_of(*of).map_values(|x: Means| listed(x)[i])),
        ));
    }
    out
}
