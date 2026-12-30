//! The keys that a row of a step is read under are the join keys that it has.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::keys::{as_keys, choices, lacks, product};
use opentide_semantics::sequence::SequenceOf;
use opentide_semantics::value::{Key as Joined, Record, Value};
use opentide_semantics::words::{ListKey, MissingKey};
use vstd::prelude::*;

use crate::eql::meaning::steps::{Log, has_key, has_values};
use crate::eql::nodes::tables::lemma_column;
use crate::eql::nodes::tables::lemma_keys_under;
use crate::eql::nodes::tables::lemma_under_keys;
use crate::eql::steps::are_taken_apart;
use crate::told::unordered::{is_key, lemma_choice_missing, lemma_product_has};
use crate::told::windowed::values_of;
use opentide_eql::reading::Key;

verus! {

/// What a row with these values is read under: one value of each key.
proof fn lemma_is_key_product(
    missing: MissingKey,
    list: ListKey,
    values: Seq<Value>,
    k: Seq<Joined>,
)
    requires
        missing is Same || missing is Drop,
    ensures
        ({
            let columns = values.map_values(|v: Value| choices(v, list));
            is_key(missing, list, values, k) <==> exists|v: Seq<Value>|
                #![trigger product(columns).contains(v)]
                product(columns).contains(v) && (missing is Drop ==> !lacks(v)) && as_keys(v) == k
        }),
{
    let columns = values.map_values(|v: Value| choices(v, list));
    if is_key(missing, list, values, k) {
        let pick = |j: int|
            choose|c: int|
                0 <= c < choices(values[j], list).len() && opentide_semantics::value::key(
                    #[trigger] choices(values[j], list)[c],
                ) == k[j];
        assert forall|j: int| 0 <= j < k.len() implies (0 <= pick(j) < choices(
            values[j],
            list,
        ).len() && opentide_semantics::value::key(choices(values[j], list)[pick(j)])
            == #[trigger] k[j]) by {
            assert(crate::told::unordered::is_part(list, values[j], k[j]));
        }
        let v = Seq::new(k.len(), |j: int| choices(values[j], list)[pick(j)]);
        assert(v.len() == columns.len());
        assert forall|j: int| 0 <= j < v.len() implies columns[j].contains(#[trigger] v[j]) by {
            assert(columns[j] == choices(values[j], list));
            assert(columns[j][pick(j)] == v[j]);
        }
        lemma_product_has(columns, v);
        assert(as_keys(v) =~= k);
        if missing is Drop {
            assert(!lacks(v)) by {
                if lacks(v) {
                    let i = choose|i: int| 0 <= i < v.len() && (#[trigger] v[i]) is Missing;
                    lemma_choice_missing(values[i], list, pick(i));
                    assert(k[i] is Missing);
                }
            }
        }
    }
    if exists|v: Seq<Value>|
        #![trigger product(columns).contains(v)]
        product(columns).contains(v) && (missing is Drop ==> !lacks(v)) && as_keys(v) == k {
        let v = choose|v: Seq<Value>|
            #![trigger product(columns).contains(v)]
            product(columns).contains(v) && (missing is Drop ==> !lacks(v)) && as_keys(v) == k;
        lemma_product_has(columns, v);
        assert(k.len() == values.len());
        assert forall|j: int| 0 <= j < k.len() implies crate::told::unordered::is_part(
            list,
            values[j],
            #[trigger] k[j],
        ) by {
            assert(columns[j].contains(v[j]));
            let c = choose|c: int| 0 <= c < columns[j].len() && columns[j][c] == v[j];
            assert(columns[j] == choices(values[j], list));
            assert(opentide_semantics::value::key(choices(values[j], list)[c]) == k[j]);
        }
        if missing is Drop {
            assert forall|j: int| 0 <= j < k.len() implies !(#[trigger] k[j] is Missing) by {
                assert(columns[j].contains(v[j]));
                let c = choose|c: int| 0 <= c < columns[j].len() && columns[j][c] == v[j];
                assert(columns[j] == choices(values[j], list));
                lemma_choice_missing(values[j], list, c);
                assert(!(v[j] is Missing));
            }
        }
    }
}

/// A row that a step finds is read under the join keys that it has.
pub(in crate::eql) proof fn lemma_key_row(
    log: Log,
    keys: Seq<Key>,
    optional: bool,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
    k: Seq<Joined>,
)
    requires
        says.len() == keys.len(),
        forall|j: int, row: Record|
            0 <= j < says.len() ==> #[trigger] (says[j])(row)
                == crate::eql::meaning::steps::key_value(log, keys[j], row),
        forall|j: int| 0 <= j < keys.len() ==> (#[trigger] keys[j]).field is Some,
        !optional ==> forall|j: int|
            0 <= j < keys.len() ==> !(#[trigger] keys[j]).field->0.optional,
        optional ==> forall|j: int|
            0 <= j < keys.len() && !(#[trigger] keys[j]).field->0.optional ==> crate::told::there(
                crate::eql::meaning::steps::key_value(log, keys[j], row),
            ),
        are_taken_apart(log, keys, row),
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        says.len() == 0 ==> (s.missing is Same || s.missing is Drop),
    ensures
        is_key(s.missing, s.list, values_of(says, row), k) <==> has_key(log, keys, row, k),
{
    let values = values_of(says, row);
    if keys.len() == 0 {
        assert(values =~= Seq::<Value>::empty());
        if has_key(log, keys, row, k) {
            let w = choose|w: Seq<Value>| #[trigger]
                has_values(log, keys, row, w) && as_keys(w) == k;
            assert(w.len() == 0);
            assert(k =~= Seq::<Joined>::empty());
        }
        if k.len() == 0 {
            let none = Seq::<Value>::empty();
            assert(has_values(log, keys, row, none));
            assert(as_keys(none) =~= k);
        }
        assert(is_key(s.missing, s.list, values, k) <==> k.len() == 0);
    } else {
        lemma_under_keys(log, keys, optional, s, says, row, k);
        let columns = values.map_values(|v: Value| choices(v, s.list));
        assert forall|j: int, m: int| 0 <= j < columns.len() && 0 <= m < columns[j].len() implies !(
        (#[trigger] columns[j][m]) is List) by {
            assert(values[j] == (says[j])(row));
            lemma_column(log, keys[j], row);
        }
        lemma_keys_under(s, says, row, k, columns);
        lemma_is_key_product(s.missing, s.list, values, k);
    }
}

} // verus!
