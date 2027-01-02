//! An `mv-apply` whose pipeline works on all elements of a row at once, as one that groups,
//! sorts or takes does (#5243). The lowering passes the row's lists, and the columns that the
//! pipeline names, to a plan of its own, which runs for each row; what it gives comes back beside
//! the row.
//!
//! The pipeline of the plan has only the columns that are named, and KQL's has all of the row.
//! That both give the same under the names they share is said in [`super::unnamed_stages`]. Here
//! the rest is said: a row that comes back beside the row it was run for is the one that
//! `mv-apply` gives ([`lemma_back_together`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::as_map;
use opentide_semantics::nodes;
use opentide_semantics::value::{Record, Text, Value, column, in_order, over};
use vstd::prelude::*;

use super::applied_sparse::{dotless, lemma_alike_padded, lemma_put, padded, plain_columns};
use super::meaning::Tabled;
use super::meaning::tables::expanded::{list_key, merged, put_columns};
use super::meaning::tables::rows::{alike, has_column};
use super::tree::Expand;
use crate::told::applied::{
    lemma_keys, lemma_less_map, lemma_merged_map, lemma_over_in_order, lemma_over_map, less,
};

verus! {

// ------------------------------------------------------------------ one row
/// Whether a row `made` of the pipeline that has only some columns, those that `knows` names, is
/// the row `want` of the one that has all columns of `row`: the same under each name that is
/// known, and under every other what the row had.
pub(in crate::kql) open spec fn is_part_of(
    sub: Tabled,
    row: Record,
    want: Record,
    made: Record,
    knows: spec_fn(Text) -> bool,
) -> bool {
    &&& forall|name: Text| #[trigger]
        has_column(sub.columns, name) ==> if knows(name) {
            column(Value::Map(made), name) == column(Value::Map(want), name)
        } else {
            column(Value::Map(want), name) == column(Value::Map(row), name)
        }
    &&& forall|name: Text| #[trigger]
        as_map(made).contains_key(name) ==> has_column(sub.columns, name) && knows(name)
}

/// Whether these are the names to drop of a row before what the pipeline made comes beside it:
/// those of the lists, and of the columns that the pipeline has.
pub(in crate::kql) open spec fn makes_room(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    row: Record,
    gone: spec_fn(Text) -> bool,
    knows: spec_fn(Text) -> bool,
) -> bool {
    &&& forall|name: Text| #[trigger]
        gone(name) ==> list_key(t, x)(name) || (has_column(sub.columns, name) && knows(name))
    &&& forall|name: Text| #[trigger]
        as_map(row).contains_key(name) && (list_key(t, x)(name) || (has_column(sub.columns, name)
            && knows(name))) ==> gone(name)
    &&& forall|name: Text| #[trigger]
        has_column(sub.columns, name) && !knows(name) ==> !list_key(t, x)(name)
}

/// Whether names that the plan alone has are none of the row's nor of the pipeline's.
pub(in crate::kql) open spec fn are_own(
    sub: Tabled,
    row: Record,
    own: spec_fn(Text) -> bool,
) -> bool {
    forall|name: Text| #[trigger]
        own(name) ==> !as_map(row).contains_key(name) && !has_column(sub.columns, name)
}

/// What the plan gives of a row reads as what `mv-apply` gives.
pub(in crate::kql) proof fn lemma_back_together(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    row: Record,
    want: Record,
    made: Record,
    set: Record,
    gone: spec_fn(Text) -> bool,
    own: spec_fn(Text) -> bool,
    knows: spec_fn(Text) -> bool,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        plain_columns(sub.columns),
        in_order(row),
        is_part_of(sub, row, want, made, knows),
        makes_room(t, x, sub, row, gone, knows),
        are_own(sub, row, own),
        forall|name: Text| #[trigger] as_map(set).contains_key(name) ==> own(name),
    ensures
        alike(
            t.stored,
            merged(t, x, sub, row, want),
            less(nodes::merged(less(over(row, set), gone), made), own),
        ),
{
    let lists = list_key(t, x);
    let count = sub.columns.len();
    let kept = less(row, lists);
    lemma_less_map(row, lists);
    lemma_put(t, sub, kept, want, count);
    let out = put_columns(t, sub, kept, want, count);
    assert(merged(t, x, sub, row, want) == out);
    let wide = over(row, set);
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    let base = less(wide, gone);
    lemma_less_map(wide, gone);
    crate::told::applied::lemma_filter_in_order(wide, |c: (Text, Value)| !gone(c.0));
    assert forall|name: Text| #[trigger] as_map(base).contains_key(name) implies !as_map(
        made,
    ).contains_key(name) by {
        if as_map(made).contains_key(name) {
            assert(has_column(sub.columns, name) && knows(name));
            assert(!own(name));
            assert(as_map(row).contains_key(name));
        }
    }
    lemma_merged_map(base, made);
    let beside = nodes::merged(base, made);
    let plan = less(beside, own);
    lemma_less_map(beside, own);
    assert forall|key: Text|
        {
            &&& as_map(plan).contains_key(key) ==> #[trigger] as_map(out).contains_key(key)
                && as_map(out)[key] == as_map(plan)[key]
            &&& as_map(out).contains_key(key) && !as_map(plan).contains_key(key) ==> as_map(
                out,
            )[key] == Value::Missing && dotless(key)
        } by {
        lemma_one_name(t, x, sub, row, want, made, set, gone, own, knows, key);
    }
    assert(padded(out, plan));
    lemma_alike_padded(t.stored, out, plan);
}

/// The same under one name.
proof fn lemma_one_name(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    row: Record,
    want: Record,
    made: Record,
    set: Record,
    gone: spec_fn(Text) -> bool,
    own: spec_fn(Text) -> bool,
    knows: spec_fn(Text) -> bool,
    key: Text,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        plain_columns(sub.columns),
        in_order(row),
        is_part_of(sub, row, want, made, knows),
        makes_room(t, x, sub, row, gone, knows),
        are_own(sub, row, own),
        forall|name: Text| #[trigger] as_map(set).contains_key(name) ==> own(name),
        in_order(less(over(row, set), gone)),
        forall|name: Text| #[trigger]
            as_map(less(over(row, set), gone)).contains_key(name) ==> !as_map(made).contains_key(
                name,
            ),
    ensures
        ({
            let out = put_columns(t, sub, less(row, list_key(t, x)), want, sub.columns.len());
            let plan = less(nodes::merged(less(over(row, set), gone), made), own);
            &&& as_map(plan).contains_key(key) ==> as_map(out).contains_key(key) && as_map(out)[key]
                == as_map(plan)[key]
            &&& as_map(out).contains_key(key) && !as_map(plan).contains_key(key) ==> as_map(
                out,
            )[key] == Value::Missing && dotless(key)
        }),
{
    let lists = list_key(t, x);
    let count = sub.columns.len();
    let kept = less(row, lists);
    lemma_less_map(row, lists);
    lemma_put(t, sub, kept, want, count);
    let out = put_columns(t, sub, kept, want, count);
    let wide = over(row, set);
    lemma_over_map(row, set);
    let base = less(wide, gone);
    lemma_less_map(wide, gone);
    lemma_merged_map(base, made);
    let beside = nodes::merged(base, made);
    lemma_less_map(beside, own);
    let has = as_map(out).contains_key(key);
    assert(as_map(base).contains_key(key) == (as_map(wide).contains_key(key) && !gone(key)));
    if has_column(sub.columns, key) {
        let i = choose|i: int| 0 <= i < count && (#[trigger] sub.columns[i]).0 == key;
        assert(sub.columns[i].0 == key);
        assert(has && as_map(out)[key] == column(Value::Map(want), key));
        assert(dotless(key));
        assert(!own(key));
        let there = if knows(key) {
            made
        } else {
            row
        };
        super::applied_sparse::lemma_plain_column(there, key);
    } else {
        assert(!as_map(made).contains_key(key));
        assert(forall|i: int| 0 <= i < count ==> (#[trigger] sub.columns[i]).0 != key);
        assert(has == as_map(kept).contains_key(key));
    }
}

} // verus!
