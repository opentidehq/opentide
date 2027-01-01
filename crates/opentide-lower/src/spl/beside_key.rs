//! When two rows have one key for a command that leaves the rows as they are: `eventstats` and
//! `streamstats` take a list for one key, and leave a row alone that lacks a field.
//!
//! What is proved: a row that lacks a field after `by` is one that the module lets stand alone
//! ([`lemma_has_key`]), and two others have the same key there where Splunk says so
//! ([`lemma_same_key`]). Splunk goes by the texts, and a field has a text for each value.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::keys::{as_keys, lacks};
use opentide_semantics::value::{Key, Record, Text, Value, key, listed, one};
use vstd::prelude::*;

use super::counted_flow::{keys_read, lemma_field_held, lemma_texts_read, texts_read};
use super::flows::{asks_of, is_row};
use super::held::Whole;
use super::meaning::stages::rows::{field_of, key_of, row_key, texts_held};
use super::meaning::terms::text_of;
use super::meaning::{Layout, known_of};
use super::pins::is_held;
use super::table::Column;
use crate::told::plans::Ground;
use crate::told::windowed::{lemma_keys_ones, ones};

verus! {

/// Whether a value is a text, several, or none, and its texts are those that a field has.
spec fn is_texts_of(v: Value, u: Value) -> bool {
    &&& u is Missing <==> v is Missing
    &&& !(u is Missing) ==> {
        &&& listed(u).len() == texts_held(v).len()
        &&& forall|i: int|
            0 <= i < listed(u).len() ==> (#[trigger] listed(u)[i]) is Str && texts_held(v)[i]
                == Some(listed(u)[i]->Str_0)
        &&& u is List ==> u->List_0.len() > 1
        &&& u is List || u is Str
    }
}

/// What the module reads of a field as a key.
#[verifier::spinoff_prover]
proof fn lemma_texts_of(of: Column, v: Value)
    requires
        is_held(of, v),
    ensures
        is_texts_of(v, texts_read(of.kind, v)),
{
    hide(super::meaning::terms::text_of);
    lemma_texts_read(of, v);
    assert(one(v) == v);
}

/// Two such values are one key where the texts are the same.
#[verifier::spinoff_prover]
proof fn lemma_same_texts(v: Value, u: Value, x: Value, y: Value)
    requires
        is_texts_of(v, u),
        is_texts_of(x, y),
        !(u is Missing),
        !(y is Missing),
    ensures
        key(u) == key(y) <==> texts_held(v) == texts_held(x),
{
    hide(texts_held);
    reveal_with_fuel(key, 2);
    let (a, b) = (listed(u), listed(y));
    if texts_held(v) == texts_held(x) {
        assert(a =~= b) by {
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                assert(a[i] is Str && b[i] is Str);
                assert(texts_held(v)[i] == texts_held(x)[i]);
            }
        }
    }
    if key(u) == key(y) {
        if u is List {
            let (k, l) = (key(u)->List_0, key(y)->List_0);
            assert(key(u) is List && y is List);
            assert(a == u->List_0 && b == y->List_0);
            assert(k.len() == a.len() && l.len() == b.len());
            assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
                assert(k[i] == key(a[i]));
                assert(l[i] == key(b[i]));
                assert(a[i] is Str && b[i] is Str);
            }
        } else {
            assert(y is Str);
            assert(a[0] == u && b[0] == y);
        }
        assert(texts_held(v) =~= texts_held(x)) by {
            assert forall|i: int| 0 <= i < a.len() implies texts_held(v)[i] == texts_held(x)[i] by {
                assert(a[i] is Str && b[i] is Str);
            }
        }
    }
}

/// A row that lacks a key stands alone.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_has_key(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    row: Record,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        lacks(ones(keys_read(asks_of(g, of), cols, by)(row))) <==> row_key(
            asks_of(g, of),
            cols,
            by,
            row,
        ) is None,
{
    hide(is_row);
    let s = asks_of(g, of);
    let u = keys_read(s, cols, by)(row);
    assert forall|k: int| 0 <= k < by.len() implies ((#[trigger] ones(u)[k]) is Missing <==> key_of(
        field_of(s, cols, row, by[k]),
    ) is None) by {
        let known = known_of(cols, by[k]);
        lemma_field_held(g, of, cols, row, by[k]);
        lemma_texts_of(known, field_of(s, cols, row, by[k]));
        reveal_with_fuel(one, 2);
    }
    if lacks(ones(u)) {
        let k = choose|k: int| 0 <= k < ones(u).len() && (#[trigger] ones(u)[k]) is Missing;
        assert(key_of(field_of(s, cols, row, by[k])) is None);
    }
    if row_key(s, cols, by, row) is None {
        let k = choose|k: int|
            0 <= k < by.len() && key_of(field_of(s, cols, row, #[trigger] by[k])) is None;
        assert(ones(u)[k] is Missing);
    }
}

/// Two rows that have a key have one where Splunk says so.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_same_key(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    a: Record,
    b: Record,
)
    requires
        is_row(g, of, cols, a),
        is_row(g, of, cols, b),
        cols.elements == Map::<Text, Text>::empty(),
        row_key(asks_of(g, of), cols, by, a) is Some,
        row_key(asks_of(g, of), cols, by, b) is Some,
    ensures
        ({
            let s = asks_of(g, of);
            as_keys(keys_read(s, cols, by)(a)) == as_keys(keys_read(s, cols, by)(b)) <==> row_key(
                s,
                cols,
                by,
                a,
            ) == row_key(s, cols, by, b)
        }),
{
    hide(is_row);
    let s = asks_of(g, of);
    let (u, y) = (keys_read(s, cols, by)(a), keys_read(s, cols, by)(b));
    let (k, l) = (row_key(s, cols, by, a)->0, row_key(s, cols, by, b)->0);
    assert forall|i: int| 0 <= i < by.len() implies (#[trigger] as_keys(u)[i] == as_keys(y)[i]
        <==> k[i] == l[i]) by {
        let known = known_of(cols, by[i]);
        let (v, x) = (field_of(s, cols, a, by[i]), field_of(s, cols, b, by[i]));
        lemma_field_held(g, of, cols, a, by[i]);
        lemma_field_held(g, of, cols, b, by[i]);
        lemma_texts_of(known, v);
        lemma_texts_of(known, x);
        assert(!(key_of(v) is None) && !(key_of(x) is None));
        lemma_same_texts(v, u[i], x, y[i]);
    }
    if as_keys(u) == as_keys(y) {
        assert forall|i: int| 0 <= i < by.len() implies k[i] == l[i] by {
            assert(as_keys(u)[i] == as_keys(y)[i]);
        }
        assert(k =~= l);
    }
    if k == l {
        assert(as_keys(u) =~= as_keys(y));
    }
}

} // verus!
