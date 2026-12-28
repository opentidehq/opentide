//! The keys of a row (specs/mir.md, "Keys, order and frames"), from the values
//! of its key terms.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    self as formal, KeyedBy, RowKey, as_keys, choices, different_keys, lacks, product,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Means, key};
use opentide_semantics::words::{ListKey, MissingKey};

#[cfg(verus_keep_ghost)]
use crate::key_order::{lemma_whole, whole};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;
use crate::sized::whole as whole_number;
use crate::sorted_keys::place_of;
#[cfg(verus_keep_ghost)]
use crate::sorted_keys::{Keys, lemma_alone, lemma_more_sorted, sorts};
use crate::stand::same_key;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};

verus! {

/// Lists of values, each as the definition has it.
pub open spec fn lists_of(of: Seq<Vec<Value>>) -> Seq<Seq<Means>> {
    of.map_values(|v: Vec<Value>| values_of(v))
}

/// Keys, each as the definition has it.
pub open spec fn row_keys_of(of: Seq<Option<Vec<Value>>>) -> Seq<RowKey> {
    of.map_values(|k: Option<Vec<Value>>| row_key_of(k))
}

/// One of them.
pub open spec fn row_key_of(of: Option<Vec<Value>>) -> RowKey {
    match of {
        Some(values) => Some(values_of(values)),
        None => None,
    }
}

} // verus!

/// The same value again.
#[verus_spec(r =>
    ensures
        value_of(r) == value_of(*of),
    decreases *of,
)]
pub(crate) fn again(of: &Value) -> Value {
    match of {
        Value::Missing => Value::Missing,
        Value::Bool(b) => Value::Bool(*b),
        Value::Int(n) => Value::Int(*n),
        Value::Real(bits) => Value::Real(*bits),
        Value::Str(s) => Value::Str(s.clone()),
        Value::Time(n) => Value::Time(*n),
        Value::Duration(n) => Value::Duration(*n),
        Value::Ip(six, n) => Value::Ip(*six, *n),
        Value::List(all) => Value::List(all_again(all)),
        Value::Map(all) => Value::Map(map_again(all)),
    }
}

/// The same values again.
#[verus_spec(r =>
    ensures
        values_of(r) == values_of(*of),
        r@.len() == of@.len(),
    decreases *of,
)]
pub(crate) fn all_again(of: &Vec<Value>) -> Vec<Value> {
    let mut all: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] all@[k]) == value_of(of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(again(&of[i]));
        i += 1;
    }
    proof! { assert(values_of(all) =~= values_of(*of)); }
    all
}

/// A value as a `group` or a `payload` shows it: "a whole number that fits an
/// `int` as that `int`, also inside a list or a map".
#[verus_spec(r =>
    ensures
        value_of(r) == formal::with_ints(value_of(*of)),
    decreases *of,
)]
pub(crate) fn with_ints(of: &Value) -> Value {
    match of {
        Value::Real(_) => match whole_number(of) {
            Some(n) => Value::Int(n),
            None => again(of),
        },
        Value::List(all) => Value::List(all_with_ints(all)),
        Value::Map(all) => Value::Map(map_with_ints(all)),
        _ => again(of),
    }
}

/// The same of each of several.
#[verus_spec(r =>
    ensures
        values_of(r) == values_of(*of).map_values(|v: Means| formal::with_ints(v)),
        Means::List(values_of(r)) == formal::with_ints(Means::List(values_of(*of))),
        r@.len() == of@.len(),
    decreases *of,
)]
pub(crate) fn all_with_ints(of: &Vec<Value>) -> Vec<Value> {
    let mut all: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] all@[k]) == formal::with_ints(
                value_of(of@[k]),
            ),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(with_ints(&of[i]));
        i += 1;
    }
    proof! {
        assert(values_of(all) =~= values_of(*of).map_values(|v: Means| formal::with_ints(v)));
        assert(values_of(all) =~= formal::with_ints(Means::List(values_of(*of)))->List_0);
    }
    all
}

/// The same of each value of a map.
#[verus_spec(r =>
    ensures
        Means::Map(record_of(r)) == formal::with_ints(Means::Map(record_of(*of))),
    decreases *of,
)]
fn map_with_ints(of: &Vec<(String, Value)>) -> Vec<(String, Value)> {
    let mut all: Vec<(String, Value)> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == of@[k].0@
                && value_of(all@[k].1) == formal::with_ints(value_of(of@[k].1)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push((of[i].0.clone(), with_ints(&of[i].1)));
        i += 1;
    }
    proof! {
        assert(record_of(all) =~= formal::with_ints(Means::Map(record_of(*of)))->Map_0);
    }
    all
}

/// The same map again.
#[verus_spec(r =>
    ensures
        record_of(r) == record_of(*of),
    decreases *of,
)]
pub(crate) fn map_again(of: &Vec<(String, Value)>) -> Vec<(String, Value)> {
    let mut all: Vec<(String, Value)> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == of@[k].0@
                && value_of(all@[k].1) == value_of(of@[k].1),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push((of[i].0.clone(), again(&of[i].1)));
        i += 1;
    }
    proof! { assert(record_of(all) =~= record_of(*of)); }
    all
}

/// "A list of one value is that value."
#[verus_spec(r =>
    ensures
        value_of(*r) == opentide_semantics::value::one(value_of(*of)),
    decreases *of,
)]
pub(crate) fn one(of: &Value) -> &Value {
    match of {
        Value::List(all) if all.len() == 1 => {
            proof! { assert(values_of(*all)[0] == value_of(all@[0])); }
            one(&all[0])
        }
        _ => of,
    }
}

/// A list of one value.
#[verus_spec(r =>
    ensures
        values_of(r) == seq![value_of(v)],
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
pub(crate) fn alone(v: Value) -> Vec<Value> {
    let mut all = Vec::new();
    all.push(v);
    proof! { assert(values_of(all) =~= seq![value_of(v)]); }
    all
}

/// The values a key's one is taken from.
#[verus_spec(r =>
    ensures
        values_of(r) == choices(value_of(*of), list),
)]
fn choices_of(of: &Value, list: ListKey) -> Vec<Value> {
    let of = one(of);
    match (of, list) {
        (Value::List(_), ListKey::Missing) => alone(Value::Missing),
        (Value::List(items), ListKey::Each | ListKey::Every) => {
            if items.is_empty() {
                return alone(Value::Missing);
            }
            let mut all: Vec<Value> = Vec::with_capacity(items.len());
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= items@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> value_of(#[trigger] all@[k])
                        == opentide_semantics::value::one(value_of(items@[k])),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                all.push(again(one(&items[i])));
                i += 1;
            }
            proof! {
                assert(values_of(all) =~= values_of(*items).map_values(
                    |x: Means| opentide_semantics::value::one(x)));
            }
            all
        }
        _ => alone(again(of)),
    }
}

verus! {

/// A list's fronts, each with each value of one more column.
pub open spec fn widened(fronts: Seq<Seq<Means>>, last: Seq<Means>) -> Seq<Seq<Means>> {
    fronts.map_values(|front: Seq<Means>| last.map_values(|v: Means| front.push(v))).flatten()
}

/// With one front more.
proof fn lemma_widened(fronts: Seq<Seq<Means>>, front: Seq<Means>, last: Seq<Means>)
    ensures
        widened(fronts.push(front), last) == widened(fronts, last) + last.map_values(
            |v: Means| front.push(v),
        ),
{
    let each = |front: Seq<Means>| last.map_values(|v: Means| front.push(v));
    assert(fronts.push(front).map_values(each) =~= fronts.map_values(each).push(each(front)));
    fronts.map_values(each).lemma_flatten_push(each(front));
}

} // verus!

/// Puts one front with each value of a column behind some lists.
#[verus_spec(
    ensures
        lists_of(final(all)@) == lists_of(old(all)@) + values_of(*last).map_values(
            |v: Means| values_of(*front).push(v)),
)]
fn widen(all: &mut Vec<Vec<Value>>, front: &Vec<Value>, last: &Vec<Value>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= last@.len(),
            lists_of(all@) == lists_of(old(all)@) + values_of(*last).take(i as int).map_values(
                |v: Means| values_of(*front).push(v)),
        decreases last@.len() - i,
    ))]
    while i < last.len() {
        proof_decl! { let ghost was = lists_of(all@); }
        let mut wider = all_again(front);
        proof_decl! { let ghost narrow = wider; }
        wider.push(again(&last[i]));
        proof! {
            assert(values_of(wider) =~= values_of(narrow).push(value_of(last@[i as int])));
        }
        all.push(wider);
        proof! {
            let with = |v: Means| values_of(*front).push(v);
            assert(lists_of(all@) =~= was.push(values_of(wider)));
            assert(values_of(*last).take(i as int + 1).map_values(with) =~= values_of(*last).take(
                i as int).map_values(with).push(with(value_of(last@[i as int]))));
        }
        i += 1;
    }
    proof! { assert(values_of(*last).take(i as int) =~= values_of(*last)); }
}

/// Each way to take one value of every column.
#[verus_spec(r =>
    ensures
        lists_of(r@) == product(values_of(*of).map_values(|v: Means| choices(v, list))),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn all_ways(of: &Vec<Value>, list: ListKey) -> Vec<Vec<Value>> {
    let mut all: Vec<Vec<Value>> = Vec::new();
    all.push(Vec::new());
    let mut i: usize = 0;
    proof_decl! {
        let ghost columns = values_of(*of).map_values(|v: Means| choices(v, list));
    }
    proof! {
        assert(values_of(all@[0]) =~= Seq::empty());
        assert(lists_of(all@) =~= product(columns.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            columns == values_of(*of).map_values(|v: Means| choices(v, list)),
            lists_of(all@) == product(columns.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let one_more = choices_of(&of[i], list);
        let next = wider(&all, &one_more);
        proof! {
            let some = columns.take(i as int + 1);
            assert(some.drop_last() =~= columns.take(i as int));
            assert(some.last() == values_of(one_more));
        }
        all = next;
        i += 1;
    }
    proof! { assert(columns.take(i as int) =~= columns); }
    all
}

/// Each front with each value of one column more.
#[verus_spec(r =>
    ensures
        lists_of(r@) == widened(lists_of(fronts@), values_of(*last)),
)]
fn wider(fronts: &Vec<Vec<Value>>, last: &Vec<Value>) -> Vec<Vec<Value>> {
    let mut next: Vec<Vec<Value>> = Vec::new();
    let mut i: usize = 0;
    proof! {
        assert(lists_of(next@) =~= Seq::empty());
        assert(widened(lists_of(fronts@).take(0), values_of(*last)) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fronts@.len(),
            lists_of(next@) == widened(lists_of(fronts@).take(i as int), values_of(*last)),
        decreases fronts@.len() - i,
    ))]
    while i < fronts.len() {
        widen(&mut next, &fronts[i], last);
        proof! {
            let all = lists_of(fronts@);
            lemma_widened(all.take(i as int), all[i as int], values_of(*last));
            assert(all.take(i as int + 1) =~= all.take(i as int).push(all[i as int]));
        }
        i += 1;
    }
    proof! { assert(lists_of(fronts@).take(i as int) =~= lists_of(fronts@)); }
    next
}

/// Whether two lists of values are the same key.
#[verus_spec(r =>
    ensures
        r == (as_keys(values_of(*a)) == as_keys(values_of(*b))),
)]
pub(crate) fn same_keys(a: &Vec<Value>, b: &Vec<Value>) -> bool {
    proof_decl! { let ghost (x, y) = (as_keys(values_of(*a)), as_keys(values_of(*b))); }
    if a.len() != b.len() {
        proof! { assert(x.len() != y.len()); }
        return false;
    }
    // One whole number each is what a key mostly is, and a `sequence` asks
    // this of every pair of rows.
    if a.len() == 1 {
        if let (Value::Int(m), Value::Int(n)) = (&a[0], &b[0]) {
            proof! {
                assert(x[0] == key(value_of(a@[0])));
                assert(y[0] == key(value_of(b@[0])));
                lemma_two_to(1074, 0);
                let unit = two_to(1074) as int;
                assert((*m as int) * unit == (*n as int) * unit <==> m == n) by (nonlinear_arith)
                    requires unit > 0;
                if m == n {
                    assert(x =~= y);
                }
            }
            return *m == *n;
        }
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len() == b@.len(),
            x == as_keys(values_of(*a)),
            y == as_keys(values_of(*b)),
            forall|k: int| 0 <= k < i ==> #[trigger] x[k] == y[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        proof! {
            assert(x[i as int] == key(value_of(a@[i as int])));
            assert(y[i as int] == key(value_of(b@[i as int])));
        }
        if !same_key(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    proof! { assert(x =~= y); }
    true
}

/// The keys once each.
#[verus_spec(r =>
    ensures
        lists_of(r@) == different_keys(lists_of(of@)),
)]
pub(crate) fn once_each(of: &Vec<Vec<Value>>) -> Vec<Vec<Value>> {
    let mut all: Vec<Vec<Value>> = Vec::new();
    let mut sorted: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof! { assert(lists_of(all@) =~= different_keys(lists_of(of@).take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            lists_of(all@) == different_keys(lists_of(of@).take(i as int)),
            sorts(sorted@, all.keys()),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost was = lists_of(all@); }
        proof! {
            let some = lists_of(of@).take(i as int + 1);
            assert(some.drop_last() =~= lists_of(of@).take(i as int));
            assert(some.last() == values_of(of@[i as int]));
        }
        let count = all.len();
        let (place, found) = place_of(&sorted, &all, &of[i]);
        proof! {
            let one = of@[i as int];
            assert forall|g: int| 0 <= g < was.len() && (found ==> g != sorted@[place as int])
                implies as_keys(#[trigger] was[g]) != as_keys(values_of(one)) by {
                lemma_alone(sorted@, all.keys(), whole(one), place as int, found, g);
                lemma_whole(all@[g], one);
            }
            if found {
                let g = sorted@[place as int] as int;
                lemma_whole(all@[g], one);
                assert(was[g] == values_of(all@[g]));
            }
        }
        if !found {
            proof_decl! { let ghost before = all.keys(); }
            let one = all_again(&of[i]);
            proof! {
                lemma_whole(one, of@[i as int]);
                lemma_more_sorted(sorted@, before, whole(one), place as int);
            }
            sorted.insert(place, count);
            all.push(one);
            proof! {
                assert(lists_of(all@) =~= was.push(values_of(of@[i as int])));
                assert(all.keys() =~= before.push(whole(one)));
            }
        }
        i += 1;
    }
    proof! { assert(lists_of(of@).take(i as int) =~= lists_of(of@)); }
    all
}

/// Whether one of a key's values is missing.
#[verus_spec(r =>
    ensures
        r == lacks(values_of(*of)),
)]
fn has_missing(of: &Vec<Value>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] values_of(*of)[k]) is Missing),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(values_of(*of)[i as int] == value_of(of@[i as int])); }
        if matches!(of[i], Value::Missing) {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// What `missing_key` makes of each key.
pub open spec fn kept(found: Seq<Seq<Means>>, missing: MissingKey) -> Seq<RowKey> {
    match missing {
        MissingKey::Same => found.map_values(|k: Seq<Means>| Some(k)),
        MissingKey::Drop => found.filter(|k: Seq<Means>| !lacks(k)).map_values(
            |k: Seq<Means>| Some(k),
        ),
        MissingKey::Alone => found.map_values(
            |k: Seq<Means>|
                if lacks(k) {
                    None
                } else {
                    Some(k)
                },
        ),
    }
}

/// With one key more.
proof fn lemma_kept(found: Seq<Seq<Means>>, last: Seq<Means>, missing: MissingKey)
    ensures
        kept(found.push(last), missing) == if !lacks(last) || missing is Same {
            kept(found, missing).push(Some(last))
        } else if missing is Drop {
            kept(found, missing)
        } else {
            kept(found, missing).push(None)
        },
{
    reveal(Seq::filter);
    assert(found.push(last).drop_last() =~= found);
    let stays = |k: Seq<Means>| !lacks(k);
    let some = |k: Seq<Means>| Some(k);
    assert(found.push(last).filter(stays) == if lacks(last) {
        found.filter(stays)
    } else {
        found.filter(stays).push(last)
    });
    assert(found.filter(stays).push(last).map_values(some) =~= found.filter(stays).map_values(
        some,
    ).push(Some(last)));
    assert(kept(found.push(last), missing) =~= if !lacks(last) || missing is Same {
        kept(found, missing).push(Some(last))
    } else if missing is Drop {
        kept(found, missing)
    } else {
        kept(found, missing).push(None)
    });
}

} // verus!

/// The keys of a row whose key terms have these values; `None` for one that
/// stands alone.
#[verus_spec(r =>
    ensures
        forall|by: KeyedBy| by.missing == missing && by.list == list ==> row_keys_of(r@)
            == #[trigger] formal::keys_of(by, values_of(*of)),
)]
pub fn keys_of(of: &Vec<Value>, missing: MissingKey, list: ListKey) -> Vec<Option<Vec<Value>>> {
    let ways = all_ways(of, list);
    let found = match list {
        ListKey::Every => ways,
        _ => once_each(&ways),
    };
    let mut all: Vec<Option<Vec<Value>>> = Vec::new();
    let mut i: usize = 0;
    proof! {
        reveal(Seq::filter);
        assert(row_keys_of(all@) =~= kept(lists_of(found@).take(0), missing));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            row_keys_of(all@) == kept(lists_of(found@).take(i as int), missing),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof_decl! {
            let ghost was = row_keys_of(all@);
            let ghost here = values_of(found@[i as int]);
        }
        proof! {
            let some = lists_of(found@);
            assert(some.take(i as int + 1) =~= some.take(i as int).push(here));
            lemma_kept(some.take(i as int), here, missing);
        }
        if matches!(missing, MissingKey::Same) || !has_missing(&found[i]) {
            all.push(Some(all_again(&found[i])));
            proof! { assert(row_keys_of(all@) =~= was.push(Some(here))); }
        } else if matches!(missing, MissingKey::Alone) {
            all.push(None);
            proof! { assert(row_keys_of(all@) =~= was.push(None)); }
        }
        i += 1;
    }
    proof! { assert(lists_of(found@).take(i as int) =~= lists_of(found@)); }
    all
}
