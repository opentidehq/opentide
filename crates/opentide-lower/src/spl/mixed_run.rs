//! The rows of `sort` by fields of which nobody knows the kind: from the table before it, with the
//! texts, the kinds and the keys beside each row, to the rows in the order of the keys
//! ([`lemma_kept_keys`], [`lemma_keys_sort`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_one_twice, lemma_reads_itself, lemma_same_row};
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::firsts::lemma_reordered;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flows, is_row, is_run, keys_known, may_run, names,
    order_known, ways,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::mapped::{maps, no_names};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    field_of, in_order, picks, rearranged, rows_order, same_row, sorts,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, place_of};
#[cfg(verus_keep_ghost)]
use super::mixed_flows::{
    Beside, beside, each_beside, is_beside, lemma_beside_mapped, set_to, stands_beside,
};
#[cfg(verus_keep_ghost)]
use super::mixed_gathered::{has_both, has_kinds, kinds_held, text_held};
#[cfg(verus_keep_ghost)]
use super::mixed_keys::natural_worth;
#[cfg(verus_keep_ghost)]
use super::mixed_kinds::{are_kinds, has_word};
#[cfg(verus_keep_ghost)]
use super::mixed_order::{
    all_in_reach, as_said, key_in_reach, key_values, kinds_in, lemma_as_many, lemma_rows_stand,
    looked, looks_before, start, text_in, values_upto, way, ways_upto, width,
};
#[cfg(verus_keep_ghost)]
use super::mixed_said::sortable;
#[cfg(verus_keep_ghost)]
use super::pins::{
    field_json, is_read, lemma_held_keys, lemma_order_name, lemma_places_read, order_name,
    row_alike,
};
#[cfg(verus_keep_ghost)]
use super::table::{Running, Table, reads};
#[cfg(verus_keep_ghost)]
use super::text_kinds::{circles, goes_on};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

verus! {

// ---- The keys by what stands beside a row
/// The fields whose columns are looked at as a whole, among the first `n` keys.
pub(in crate::spl) open spec fn look_fields(cols: Layout, by: Seq<(Text, bool)>, n: nat) -> Seq<
    Text,
>
    decreases n,
{
    if n == 0 || n > by.len() {
        Seq::empty()
    } else if looked(cols, by[n - 1].0) {
        look_fields(cols, by, (n - 1) as nat).push(by[n - 1].0)
    } else {
        look_fields(cols, by, (n - 1) as nat)
    }
}

/// Each stands at the number of those before it.
pub(in crate::spl) proof fn lemma_look_field(cols: Layout, by: Seq<(Text, bool)>, n: nat, k: int)
    requires
        0 <= k < n <= by.len(),
    ensures
        look_fields(cols, by, n).len() == looks_before(cols, by, n),
        looks_before(cols, by, k as nat) <= looks_before(cols, by, n),
        looked(cols, by[k].0) ==> looks_before(cols, by, k as nat) < looks_before(cols, by, n)
            && look_fields(cols, by, n)[looks_before(cols, by, k as nat) as int] == by[k].0,
    decreases n,
{
    lemma_look_count(cols, by, n);
    lemma_look_count(cols, by, (n - 1) as nat);
    if k < n - 1 {
        lemma_look_field(cols, by, (n - 1) as nat, k);
    }
}

/// There are as many.
pub(in crate::spl) proof fn lemma_look_count(cols: Layout, by: Seq<(Text, bool)>, n: nat)
    ensures
        look_fields(cols, by, n).len() == looks_before(cols, by, n),
    decreases n,
{
    if n > 0 && n <= by.len() {
        lemma_look_count(cols, by, (n - 1) as nat);
    }
}

/// And each of them is the field of a key.
pub(in crate::spl) proof fn lemma_look_of(
    cols: Layout,
    by: Seq<(Text, bool)>,
    n: nat,
    l: int,
) -> (k: int)
    requires
        n <= by.len(),
        0 <= l < look_fields(cols, by, n).len(),
    ensures
        0 <= k < n,
        looked(cols, by[k].0),
        look_fields(cols, by, n)[l] == by[k].0,
    decreases n,
{
    let before = look_fields(cols, by, (n - 1) as nat);
    if l < before.len() {
        lemma_look_of(cols, by, (n - 1) as nat, l)
    } else {
        n - 1
    }
}

/// The values of the key at a place, by what stands beside the row.
pub(in crate::spl) open spec fn key_beside(
    cols: Layout,
    by: Seq<(Text, bool)>,
    row: Record,
    k: int,
) -> Seq<Value> {
    let name = by[k].0;
    if looked(cols, name) {
        let l = looks_before(cols, by, k as nat) as int;
        natural_worth(text_held(row, l), goes_on(|kind: Text| has_word(kinds_held(row, l), kind)))
    } else {
        seq![one(cell(row, place_of(cols, name)))]
    }
}

/// Those of the first `n` keys.
pub(in crate::spl) open spec fn values_beside(
    cols: Layout,
    by: Seq<(Text, bool)>,
    row: Record,
    n: nat,
) -> Seq<Value>
    decreases n,
{
    if n == 0 || n > by.len() {
        Seq::empty()
    } else {
        values_beside(cols, by, row, (n - 1) as nat) + key_beside(cols, by, row, n - 1)
    }
}

/// Whether what stands beside a row is what the terms of a key are said of.
pub(in crate::spl) open spec fn key_fits(
    cols: Layout,
    by: Seq<(Text, bool)>,
    row: Record,
    k: int,
) -> bool {
    looked(cols, by[k].0) ==> {
        let l = looks_before(cols, by, k as nat) as int;
        &&& sortable(text_held(row, l))
        &&& are_kinds(kinds_held(row, l))
        &&& !(kinds_held(row, l) is Missing)
        &&& !circles(|kind: Text| has_word(kinds_held(row, l), kind))
    }
}

/// The terms of the key at a place.
pub(in crate::spl) open spec fn terms_of(
    cols: Layout,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
    k: int,
) -> Seq<(Term, bool)> {
    let at = start(cols, by, k as nat) as int;
    keys.subrange(at, at + width(cols, by[k].0))
}

/// Whether the terms of a key are worth what it is, and go its way.
pub(in crate::spl) open spec fn key_said(
    cols: Layout,
    by: Seq<(Text, bool)>,
    k: int,
    of: Seq<(Term, bool)>,
) -> bool {
    &&& of.len() == width(cols, by[k].0)
    &&& forall|c: int| 0 <= c < of.len() ==> (#[trigger] of[c]).1 == by[k].1
    &&& forall|w: World, here: Scope, c: int|
        0 <= c < of.len() && is_plain_row(here.row) && key_fits(cols, by, here.row, k)
            ==> #[trigger] worth(w, of[c].0, here, key_beside(cols, by, here.row, k)[c])
}

/// The same of all keys.
pub(in crate::spl) open spec fn all_said(
    cols: Layout,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
    n: nat,
) -> bool {
    &&& keys.len() >= start(cols, by, n)
    &&& forall|k: int| 0 <= k < n ==> #[trigger] key_said(cols, by, k, terms_of(cols, by, keys, k))
}

/// So each term is worth its value, and goes its way.
proof fn lemma_each_term(
    w: World,
    here: Scope,
    cols: Layout,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
    n: nat,
)
    requires
        n <= by.len(),
        all_said(cols, by, keys, n),
        is_plain_row(here.row),
        forall|k: int| 0 <= k < n ==> #[trigger] key_fits(cols, by, here.row, k),
    ensures
        values_beside(cols, by, here.row, n).len() == start(cols, by, n),
        forall|i: int|
            0 <= i < start(cols, by, n) ==> #[trigger] worth(
                w,
                keys[i].0,
                here,
                values_beside(cols, by, here.row, n)[i],
            ),
    decreases n,
{
    hide(key_fits);
    hide(natural_worth);
    hide(goes_on);
    hide(worth);
    if n > 0 {
        let less = (n - 1) as nat;
        assert forall|k: int| 0 <= k < less implies #[trigger] key_said(
            cols,
            by,
            k,
            terms_of(cols, by, keys, k),
        ) by {}
        lemma_each_term(w, here, cols, by, keys, less);
        let of = terms_of(cols, by, keys, n - 1);
        assert(key_said(cols, by, n - 1, of));
        let at = start(cols, by, less) as int;
        let before = values_beside(cols, by, here.row, less);
        let more = key_beside(cols, by, here.row, n - 1);
        if looked(cols, by[n - 1].0) {
            let l = looks_before(cols, by, less) as int;
            super::mixed_order::lemma_four_values(
                text_held(here.row, l),
                goes_on(|kind: Text| has_word(kinds_held(here.row, l), kind)),
            );
        }
        assert(more.len() == width(cols, by[n - 1].0));
        assert(key_fits(cols, by, here.row, n - 1));
        assert forall|i: int| 0 <= i < start(cols, by, n) implies #[trigger] worth(
            w,
            keys[i].0,
            here,
            values_beside(cols, by, here.row, n)[i],
        ) by {
            if i < at {
                assert(worth(w, keys[i].0, here, before[i]));
            } else {
                let c = i - at;
                assert(of[c] == keys[i]);
                assert(worth(w, of[c].0, here, more[c]));
            }
        }
    }
}

/// The ways of the keys.
proof fn lemma_each_way(cols: Layout, by: Seq<(Text, bool)>, keys: Seq<(Term, bool)>, n: nat)
    requires
        n <= by.len(),
        all_said(cols, by, keys, n),
    ensures
        ways_upto(cols, by, n).len() == start(cols, by, n),
        forall|i: int|
            0 <= i < start(cols, by, n) ==> #[trigger] ways_upto(cols, by, n)[i] == way(keys[i].1),
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        assert forall|k: int| 0 <= k < less implies #[trigger] key_said(
            cols,
            by,
            k,
            terms_of(cols, by, keys, k),
        ) by {}
        lemma_each_way(cols, by, keys, less);
        let of = terms_of(cols, by, keys, n - 1);
        assert(key_said(cols, by, n - 1, of));
        let at = start(cols, by, less) as int;
        assert forall|i: int| 0 <= i < start(cols, by, n) implies #[trigger] ways_upto(
            cols,
            by,
            n,
        )[i] == way(keys[i].1) by {
            if i < at {
                assert(ways_upto(cols, by, n)[i] == ways_upto(cols, by, less)[i]);
            } else {
                assert(of[i - at] == keys[i]);
                assert(of[i - at].1 == by[n - 1].1);
            }
        }
    }
}

/// Each value is one that a column of the module's own can hold, and stays what it is there.
proof fn lemma_natural_flat(v: Value, more: bool)
    requires
        v is Str || v is Missing,
    ensures
        forall|c: int|
            0 <= c < 4 ==> is_flat(#[trigger] natural_worth(v, more)[c]) && one(
                natural_worth(v, more)[c],
            ) == natural_worth(v, more)[c],
{
    let of = natural_worth(v, more);
    assert forall|c: int| 0 <= c < 4 implies is_flat(#[trigger] of[c]) && one(of[c]) == of[c] by {
        if let Value::Str(t) = v {
            reveal(super::mixed_hex::sorting_worth);
        }
        assert(c == 0 || c == 1 || c == 2 || c == 3);
    }
}

/// The values by what stands beside a row are those of the row that it stands for.
#[verifier::spinoff_prover]
proof fn lemma_values_beside(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    was: Record,
    row: Record,
    n: nat,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        n <= by.len(),
        row_alike(row, was),
        all.contains(was),
        all_in_reach(asks_of(g, of), cols, by, all),
        has_both(of, cols, look_fields(cols, by, by.len()), look_fields(cols, by, by.len()).len())(
            g,
            all,
            was,
            row,
        ),
    ensures
        values_beside(cols, by, row, n) == values_upto(asks_of(g, of), cols, by, all, was, n),
        forall|k: int| 0 <= k < n ==> #[trigger] key_fits(cols, by, row, k),
    decreases n,
{
    hide(natural_worth);
    hide(has_word);
    hide(text_in);
    hide(all_in_reach);
    hide(has_both);
    hide(key_fits);
    hide(key_beside);
    hide(key_values);
    hide(row_alike);
    if n > 0 {
        lemma_values_beside(g, of, cols, by, all, was, row, (n - 1) as nat);
        lemma_key_beside(g, of, cols, by, all, was, row, n - 1);
    }
}

/// The same of one key.
#[verifier::spinoff_prover]
proof fn lemma_key_beside(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    all: Seq<Record>,
    was: Record,
    row: Record,
    k: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        0 <= k < by.len(),
        row_alike(row, was),
        all.contains(was),
        all_in_reach(asks_of(g, of), cols, by, all),
        has_both(of, cols, look_fields(cols, by, by.len()), look_fields(cols, by, by.len()).len())(
            g,
            all,
            was,
            row,
        ),
    ensures
        key_beside(cols, by, row, k) == key_values(asks_of(g, of), cols, all, was, by[k].0),
        key_fits(cols, by, row, k),
{
    hide(field_of);
    hide(place_of);
    hide(natural_worth);
    hide(has_word);
    hide(are_kinds);
    hide(sortable);
    hide(text_in);
    hide(all_in_reach);
    hide(circles);
    hide(goes_on);
    let s = asks_of(g, of);
    let fields = look_fields(cols, by, by.len());
    let name = by[k].0;
    if looked(cols, name) {
        lemma_look_field(cols, by, by.len(), k);
        let l = looks_before(cols, by, k as nat) as int;
        assert(fields[l] == name);
        let has = kinds_in(s, cols, all, name);
        assert(text_held(row, l) == as_said(text_in(s, cols, was, fields[l])));
        assert(has_kinds(kinds_held(row, l), kinds_in(s, cols, all, fields[l])));
        let held = |kind: Text| has_word(kinds_held(row, l), kind);
        assert(held =~= has) by {
            assert forall|kind: Text| #[trigger] held(kind) == has(kind) by {
                assert(has_word(kinds_held(row, l), kind) == has(kind));
            }
        }
        let i = choose|i: int| 0 <= i < all.len() && all[i] == was;
        assert(key_in_reach(s, cols, all[i], by[k].0) && !circles(has)) by {
            reveal(all_in_reach);
        }
        assert(sortable(text_held(row, l))) by {
            reveal(sortable);
        }
    } else {
        reveal(field_of);
        reveal(place_of);
        let place = place_of(cols, name);
        lemma_field_cell(s, cols, was, name);
        lemma_places_read(cols);
        assert(is_read(place));
        assert(cell(row, place) == cell(was, place));
    }
}

/// Each value is one that a column can hold, and stays what it is there.
proof fn lemma_values_flat(cols: Layout, by: Seq<(Text, bool)>, row: Record, n: nat)
    requires
        n <= by.len(),
        is_plain_row(row),
        forall|k: int| 0 <= k < n ==> #[trigger] key_fits(cols, by, row, k),
    ensures
        forall|i: int|
            0 <= i < values_beside(cols, by, row, n).len() ==> is_flat(
                #[trigger] values_beside(cols, by, row, n)[i],
            ) && one(values_beside(cols, by, row, n)[i]) == values_beside(cols, by, row, n)[i],
    decreases n,
{
    hide(natural_worth);
    hide(has_word);
    hide(are_kinds);
    hide(circles);
    hide(goes_on);
    hide(place_of);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_values_flat(cols, by, row, less);
        let before = values_beside(cols, by, row, less);
        let more = key_beside(cols, by, row, n - 1);
        assert(key_fits(cols, by, row, n - 1));
        assert forall|c: int| 0 <= c < more.len() implies is_flat(#[trigger] more[c]) && one(
            more[c],
        ) == more[c] by {
            if looked(cols, by[n - 1].0) {
                let l = looks_before(cols, by, less) as int;
                let way = goes_on(|kind: Text| has_word(kinds_held(row, l), kind));
                super::mixed_order::lemma_four_values(text_held(row, l), way);
                lemma_natural_flat(text_held(row, l), way);
            } else {
                let place = place_of(cols, by[n - 1].0);
                lemma_one_twice(cell(row, place));
                lemma_reads_itself(row, place);
            }
        }
        assert forall|i: int| 0 <= i < values_beside(cols, by, row, n).len() implies is_flat(
            #[trigger] values_beside(cols, by, row, n)[i],
        ) && one(values_beside(cols, by, row, n)[i]) == values_beside(cols, by, row, n)[i] by {
            if i < before.len() {
                assert(values_beside(cols, by, row, n)[i] == before[i]);
            } else {
                assert(values_beside(cols, by, row, n)[i] == more[i - before.len()]);
            }
        }
    }
}

// ---- The keys kept
/// Whether the keys of a row stand beside it, in columns of the module's own.
pub(in crate::spl) open spec fn has_keys(of: Whole, cols: Layout, by: Seq<(Text, bool)>) -> Beside {
    |g: Ground, all: Seq<Record>, was: Record, row: Record|
        forall|c: int|
            0 <= c < start(cols, by, by.len()) ==> #[trigger] key_kept(row, c) == values_upto(
                asks_of(g, of),
                cols,
                by,
                all,
                was,
                by.len(),
            )[c]
}

/// What a row has in the column of a key.
pub(in crate::spl) open spec fn key_kept(row: Record, c: int) -> Value {
    one(cell(row, order_name(c)))
}

/// Whether each table that is allowed has in the fields of some keys what something is said of.
pub(in crate::spl) open spec fn keys_fit(
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols ==> all_in_reach(asks_of(g, of), cols, by, f.rows)
}

/// A table whose keys are set beside its rows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_kept_keys(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
)
    requires
        ({
            let fields = look_fields(cols_of(from), by, by.len());
            flows(
                me,
                from,
                beside(
                    cols_of(from),
                    may,
                    has_both(me.whole(), cols_of(from), fields, fields.len()),
                ),
            )
        }),
        cols_of(from).elements == Map::<Text, Text>::empty(),
        from.order is Unknown,
        to.order == from.order,
        cols_of(to) == cols_of(from),
        keys.len() == start(cols_of(from), by, by.len()),
        all_said(cols_of(from), by, keys, by.len()),
        keys_fit(me.whole(), cols_of(from), by, may),
        maps(
            to.plan.formal(),
            from.plan.formal(),
            Seq::new(keys.len(), |k: int| (order_name(k), keys[k].0.formal())),
            None,
            no_names(),
        ),
    ensures
        flows(me, to, beside(cols_of(from), may, has_keys(me.whole(), cols_of(from), by))),
{
    hide(is_row);
    hide(cols_of);
    hide(all_said);
    hide(key_fits);
    hide(all_in_reach);
    hide(values_beside);
    hide(values_upto);
    hide(worth);
    let (of, cols) = (me.whole(), cols_of(from));
    let n = by.len();
    let fields = look_fields(cols, by, n);
    let so = has_both(of, cols, fields, fields.len());
    let next = has_keys(of, cols, by);
    let terms = keys.map_values(|k: (Term, bool)| k.0);
    let set = Seq::new(keys.len(), |k: int| (order_name(k), keys[k].0.formal()));
    let values = |g: Ground, row: Record| values_beside(cols, by, row, n);
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        lemma_order_name(i, j);
    }
    assert forall|i: int| 0 <= i < set.len() implies !is_read((#[trigger] set[i]).0) by {
        lemma_order_name(i, i);
    }
    assert forall|g: Ground, all: Seq<Record>, was: Record, row: Record| #[trigger]
        stands_beside(me, g, cols, may, so, all, was, row) implies is_plain_row(row)
        && values_beside(cols, by, row, n) == values_upto(asks_of(g, of), cols, by, all, was, n)
        && values_beside(cols, by, row, n).len() == keys.len() && (forall|k: int|
        0 <= k < n ==> #[trigger] key_fits(cols, by, row, k)) && (forall|i: int|
        0 <= i < keys.len() ==> is_flat(#[trigger] values_beside(cols, by, row, n)[i]) && one(
            values_beside(cols, by, row, n)[i],
        ) == values_beside(cols, by, row, n)[i]) by {
        assert(all_in_reach(asks_of(g, of), cols, by, Flow { rows: all, cols }.rows));
        lemma_values_beside(g, of, cols, by, all, was, row, n);
        assert(is_plain_row(row));
        lemma_values_flat(cols, by, row, n);
        lemma_as_many(asks_of(g, of), cols, by, all, was, n);
    }
    assert forall|w: World, here: Scope, all: Seq<Record>, was: Record, i: int|
        #![trigger stands_beside(me, ground(w), cols, may, so, all, was, here.row), terms[i]]
        has_plans(w, names(me)) && stands_beside(me, ground(w), cols, may, so, all, was, here.row)
            && 0 <= i < terms.len() implies worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        lemma_each_term(w, here, cols, by, keys, n);
        assert(worth(w, keys[i].0, here, values_beside(cols, by, here.row, n)[i]));
    }
    assert forall|g: Ground, all: Seq<Record>, was: Record, row: Record, r: Record|
        #![trigger stands_beside(me, g, cols, may, so, all, was, row), set_to(set, values(g, row), row, r)]
        stands_beside(me, g, cols, may, so, all, was, row) && set_to(
            set,
            values(g, row),
            row,
            r,
        ) implies next(g, all, was, r) by {
        assert forall|c: int| 0 <= c < start(cols, by, n) implies #[trigger] key_kept(r, c)
            == values_upto(asks_of(g, of), cols, by, all, was, n)[c] by {
            assert(cell(r, set[c].0) == values(g, row)[c]);
        }
    }
    lemma_beside_mapped(me, from, to, may, so, next, terms, set, values);
}

// ---- The rows in their order
/// Rows that are alike are the same to a search.
proof fn lemma_alike_same(cols: Layout, a: Record, b: Record)
    requires
        row_alike(a, b),
    ensures
        same_row(cols, a, b),
{
    lemma_places_read(cols);
    assert forall|n: Text| !opentide_semantics::value::own(n) implies (#[trigger] cell(
        a,
        n,
    ) is Missing <==> cell(b, n) is Missing) && one(cell(a, n)) == one(cell(b, n)) by {
        assert(is_read(n));
    }
    lemma_same_row(cols, a, b);
}

/// They stand as each other do.
proof fn lemma_alike_order(
    s: Searched,
    cols: Layout,
    by: Seq<(Text, bool)>,
    n: nat,
    a: Record,
    b: Record,
    x: Record,
    y: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        row_alike(a, x),
        row_alike(b, y),
    ensures
        rows_order(s, cols, by, n, a, b) == rows_order(s, cols, by, n, x, y),
    decreases n,
{
    if n > 0 && n <= by.len() {
        lemma_alike_order(s, cols, by, (n - 1) as nat, a, b, x, y);
        let name = by[n - 1].0;
        lemma_places_read(cols);
        assert(is_read(place_of(cols, name)));
        lemma_field_cell(s, cols, a, name);
        lemma_field_cell(s, cols, b, name);
        lemma_field_cell(s, cols, x, name);
        lemma_field_cell(s, cols, y, name);
    }
}

/// The tables that the rows of an allowed one make when they are sorted, but for what no search
/// reads.
pub(in crate::spl) open spec fn sorted_ones(
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        f.cols == cols && exists|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && sorts(
                asks_of(g, of),
                cols,
                by,
                before.rows,
                f.rows,
            )
}

/// The values of the keys that are kept.
pub(in crate::spl) open spec fn kept_at(n: nat) -> spec_fn(Ground, Record) -> Seq<Value> {
    |g: Ground, row: Record| Seq::new(n, |c: int| key_kept(row, c))
}

/// Rows with their keys beside them, in an order of the keys, are those of the table sorted.
#[verifier::spinoff_prover]
proof fn lemma_kept_sorts(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<(Text, bool)>,
    before: Seq<Record>,
    rows: Tuples,
    was: Seq<int>,
    found: Seq<int>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        all_in_reach(asks_of(g, of), cols, by, before),
        is_order(was, rows.len()),
        is_order(found, rows.len()),
        each_beside(g, has_keys(of, cols, by), before, flow_in(cols, rows, was).rows),
        is_sorted(
            rows,
            found,
            ways_upto(cols, by, by.len()),
            |row: Record| kept_at(start(cols, by, by.len()))(g, row),
        ),
    ensures
        sorts(asks_of(g, of), cols, by, before, flow_in(cols, rows, found).rows),
{
    hide(is_row);
    hide(rows_order);
    hide(all_in_reach);
    hide(values_upto);
    hide(ways_upto);
    hide(start);
    hide(stands);
    hide(key_kept);
    let n = by.len();
    let s = asks_of(g, of);
    let so = has_keys(of, cols, by);
    let (from, to) = (flow_in(cols, rows, was).rows, flow_in(cols, rows, found).rows);
    let places = found.map_values(|i: int| was.index_of(i));
    let value = |row: Record| kept_at(start(cols, by, n))(g, row);
    assert forall|i: int| 0 <= i < places.len() implies 0 <= #[trigger] places[i] < was.len()
        && was[places[i]] == found[i] && row_alike(to[i], before[places[i]]) && is_row(
        g,
        of,
        cols,
        before[places[i]],
    ) && value(to[i]) == values_upto(s, cols, by, before, before[places[i]], n) by {
        crate::told::arranged::lemma_order_has(was, rows.len(), found[i]);
        let q = places[i];
        assert(from[q] == rows[was[q]].row && to[i] == rows[found[i]].row);
        assert(is_beside(g, so, before, before[q], from[q]));
        super::pins::lemma_alike_row(g, of, cols, to[i], before[q]);
        lemma_as_many(s, cols, by, before, before[q], n);
        assert(value(to[i]) =~= values_upto(s, cols, by, before, before[q], n));
    }
    assert forall|i: int, j: int|
        0 <= i < places.len() && 0 <= j < places.len() && i != j implies places[i] != places[j] by {
        assert(was[places[i]] == found[i] && was[places[j]] == found[j]);
    }
    assert(rearranged(cols, before, to)) by {
        assert forall|i: int| 0 <= i < places.len() implies same_row(
            cols,
            #[trigger] to[i],
            before[places[i]],
        ) by {
            lemma_alike_same(cols, to[i], before[places[i]]);
        }
        assert(picks(cols, before, to, places));
    }
    assert(in_order(s, cols, by, to)) by {
        assert forall|i: int, j: int| 0 <= i < j < to.len() implies !(rows_order(
            s,
            cols,
            by,
            by.len(),
            #[trigger] to[i],
            #[trigger] to[j],
        ) is After) by {
            let (p, q) = (places[i], places[j]);
            assert(row_alike(to[i], before[p]) && row_alike(to[j], before[q]));
            lemma_alike_order(s, cols, by, n, to[i], to[j], before[p], before[q]);
            lemma_rows_stand(g, of, cols, by, before, p, q, n);
            lemma_as_many(s, cols, by, before, before[p], n);
            assert(rows[found[i]].row == to[i] && rows[found[j]].row == to[j]);
            assert(!(stands(
                ways_upto(cols, by, n),
                as_keys(value(rows[found[i]].row)),
                as_keys(value(rows[found[j]].row)),
                ways_upto(cols, by, n).len(),
            ) is After));
        }
    }
}

/// Whether the terms of an order read the keys that are kept, and go their ways.
pub(in crate::spl) open spec fn reads_kept(
    keys: Seq<(Term, bool)>,
    held: Seq<(Term, bool)>,
) -> bool {
    &&& held.len() == keys.len()
    &&& forall|k: int|
        0 <= k < keys.len() ==> {
            &&& (#[trigger] held[k]).1 == keys[k].1
            &&& reads(held[k].0, order_name(k))
            &&& held[k].0.formal() == field_json(order_name(k))
        }
}

/// The rows of such a table read in the order of its keys.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_keys_sort(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
    held: Seq<(Term, bool)>,
)
    requires
        flows(me, from, beside(cols_of(from), may, has_keys(me.whole(), cols_of(from), by))),
        cols_of(from).elements == Map::<Text, Text>::empty(),
        to.plan == from.plan,
        cols_of(to) == cols_of(from),
        to.order matches Running::By(all) && all@ == held,
        keys.len() == start(cols_of(from), by, by.len()),
        all_said(cols_of(from), by, keys, by.len()),
        keys_fit(me.whole(), cols_of(from), by, may),
        reads_kept(keys, held),
    ensures
        order_known(names(me), to.order, kept_at(keys.len())),
        table_of(
            to.plan.formal(),
            names(me),
            as_told(
                me.whole(),
                cols_of(to),
                to.order,
                kept_at(keys.len()),
                sorted_ones(me.whole(), cols_of(from), by, may),
            ),
        ),
        flows(me, to, sorted_ones(me.whole(), cols_of(from), by, may)),
{
    hide(is_row);
    hide(all_said);
    hide(all_in_reach);
    hide(has_keys);
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let n = keys.len();
    let so = has_keys(of, cols, by);
    let (with, more) = (beside(cols, may, so), sorted_ones(of, cols, by, may));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, with),
        );
    let next = kept_at(n);
    assert(keys_known(all, held, next)) by {
        let at = Seq::new(held.len(), |k: int| order_name(k));
        assert forall|g: Ground, row: Record| #[trigger]
            next(g, row) == Seq::new(held.len(), |k: int| one(cell(row, at[k]))) by {
            assert(next(g, row) =~= Seq::new(held.len(), |k: int| one(cell(row, at[k]))));
        }
        lemma_held_keys(all, held, at, next);
    }
    lemma_each_way(cols, by, keys, by.len());
    assert(ways(held) =~= ways_upto(cols, by, by.len()));
    assert forall|g: Ground, rows: Tuples, was: Seq<int>, found: Seq<int>|
        #![trigger with(g, flow_in(cols, rows, was)), may_run(g, to.order, next, rows, found)]
        (forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row))
            && is_order(was, rows.len()) && with(g, flow_in(cols, rows, was)) && may_run(
            g,
            to.order,
            next,
            rows,
            found,
        ) implies more(g, flow_in(cols, rows, found)) by {
        let f = flow_in(cols, rows, was);
        let before = choose|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && f.cols == cols && each_beside(
                g,
                so,
                before.rows,
                f.rows,
            );
        lemma_kept_sorts(g, of, cols, by, before.rows, rows, was, found);
    }
    lemma_reordered(
        all,
        of,
        cols,
        from.plan.formal(),
        from.order,
        values,
        with,
        to.order,
        next,
        more,
    );
    assert(order_known(all, to.order, next));
    assert(table_of(to.plan.formal(), all, as_told(of, cols_of(to), to.order, next, more)));
}

} // verus!
