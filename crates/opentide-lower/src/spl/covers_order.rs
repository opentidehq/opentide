//! What is said of the commands that order, cut or repeat the rows is said of some: each has a
//! stage that `staged::told_stage` names, over a table whose order `staged::runs_for` takes. A
//! definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::deduped::{dedup_in_reach, told_dedup};
#[cfg(verus_keep_ghost)]
use super::headed::told_cut;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::known_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{field_of, options_in, sort_count, whole};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Sort, Stage};
#[cfg(verus_keep_ghost)]
use super::sorted::{keys_in_reach, told_key, told_sort};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, runs_for, stands, told_stage};
#[cfg(verus_keep_ghost)]
use super::table::Running;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

verus! {

/// `5` is a whole number.
proof fn check_five()
    ensures
        whole("5"@) == Some(5nat),
{
    reveal_strlit("5");
    let t = "5"@;
    assert(t =~= seq!['5']);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(t.drop_last().len() == 0);
}

/// `head`, and `head 5`, over events, whatever is known of the columns.
proof fn check_head(cols: Layout, of: Stage, order: Running)
    requires
        of.name@ == "head"@,
        of.does matches Does::Head(cut) && !cut.other && (cut.number is None && !cut.parts || (
        cut.number matches Some(n) && n@ == "5"@)),
        of.options@.len() == 0,
        order is By,
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
{
    reveal(told_cut);
    check_five();
}

/// `dedup user`, whatever is known of the columns; and a row with a text there is one that it is
/// told of.
proof fn check_dedup(s: Searched, cols: Layout, of: Stage, order: Running, row: Record)
    requires
        of.does matches Does::Dedup(dedup) && !dedup.other && dedup.names@.len() == 1
            && dedup.names@[0]@ == "user"@ && dedup.keys@.len() == 0 && dedup.number is None,
        of.options@.len() == 0,
        order is By,
        field_of(s, cols, row, "user"@) == Value::Str("a"@),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_dedup);
    reveal(dedup_in_reach);
    reveal(keys_in_reach);
}

/// `10000` is a whole number.
proof fn check_no_number(of: Stage, sort: Sort)
    requires
        of.options@.len() == 0,
        sort.number is None,
    ensures
        sort_count(of, sort) == Some(10000nat),
        options_in(of, seq!["limit"@]),
{
}

/// `sort - count` where `count` is a number, and a row with a 5 there is one that it is told of.
proof fn check_sort(s: Searched, cols: Layout, of: Stage, sort: Sort, order: Running, row: Record)
    requires
        of.does == Does::Sort(sort),
        !sort.turned && sort.number is None && sort.keys@.len() == 1 && (sort.keys@[0] matches Some(
            k,
        ) && k.name@ == "count"@ && k.how is None && k.sign == Some(true)),
        of.options@.len() == 0,
        known_of(cols, "count"@).kind is Num,
        field_of(s, cols, row, "count"@) == Value::Int(5),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_sort);
    reveal(keys_in_reach);
    check_no_number(of, sort);
    let keys = sort.keys@;
    assert(told_key(cols, keys[0]));
    let t = opentide_semantics::text::int_text(5);
    assert(t =~= seq!['5']);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(t.drop_last().len() == 0);
    assert(t.skip(1).len() == 0);
}

} // verus!
