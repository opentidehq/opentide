//! What is said of the commands that order, cut or repeat the rows is said of some: each has a
//! stage that `staged::told_stage` names, over a table whose order `staged::runs_for` takes. A
//! definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::cells::cell;
#[cfg(verus_keep_ghost)]
use super::deduped::{dedup_in_reach, told_dedup};
#[cfg(verus_keep_ghost)]
use super::headed::told_cut;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{field_of, options_in, sort_count, starred, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::{column_of, known_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Makemv, Sort, Stage};
#[cfg(verus_keep_ghost)]
use super::revalued::{
    full_parts, lemma_all_kept, lemma_has_text, nomv_in_reach, split_in_reach, told_makemv,
    told_nomv,
};
#[cfg(verus_keep_ghost)]
use super::sorted::{keys_in_reach, told_key, told_sort};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, runs_for, stands, told_stage};
#[cfg(verus_keep_ghost)]
use super::table::Running;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, find, leading, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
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

/// `makemv delim="," user`, whatever is known of the columns; and a row with a text without a comma
/// there is one that it is told of.
proof fn check_makemv(s: Searched, cols: Layout, of: Stage, makemv: Makemv, row: Record)
    requires
        of.does == Does::Makemv(makemv),
        makemv.by matches Some(by) && by@ == seq![','],
        makemv.field matches Some(name) && name@ == "user"@,
        of.options@.len() == 0,
        !(known_of(cols, "user"@).kind is Time),
        field_of(s, cols, row, "user"@) == Value::Str(seq!['a']),
        cell(row, column_of("user"@)) == Value::Str(seq!['a']),
    ensures
        told_stage(cols, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_makemv);
    reveal(split_in_reach);
    check_user();
    let (t, by) = (seq!['a'], seq![',']);
    let v = Value::Str(t);
    lemma_has_text(super::table::any_text(), v);
    reveal_with_fuel(find, 3);
    assert(t.skip(0)[0] != by[0]);
    assert(find(t, by, 0) is None);
    assert(split(t, by) =~= seq![t]);
    let full = |s: Text| s.len() > 0;
    lemma_all_kept(seq![t], full);
    assert(full_parts(t, by) == seq![t]);
}

/// `user` is the name of a field.
proof fn check_user()
    ensures
        !starred("user"@),
        "user"@.len() > 0,
        "user"@ != "_time"@,
        "user"@ != "_indextime"@,
{
    reveal_strlit("user");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
}

/// `nomv user` of a column that `eval` made, and of one with one value.
proof fn check_nomv(s: Searched, cols: Layout, of: Stage, field: Option<String>, row: Record)
    requires
        of.does == Does::Nomv(field),
        field matches Some(name) && name@ == "user"@,
        of.options@.len() == 0,
        !(known_of(cols, "user"@).kind is Time),
        known_of(cols, "user"@).evaluated || !known_of(cols, "user"@).list,
        field_of(s, cols, row, "user"@) == Value::List(seq![Value::Str("a"@), Value::Str("b"@)]),
        cell(row, column_of("user"@)) == field_of(s, cols, row, "user"@),
    ensures
        told_stage(cols, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_nomv);
    reveal(nomv_in_reach);
    check_user();
}

} // verus!
