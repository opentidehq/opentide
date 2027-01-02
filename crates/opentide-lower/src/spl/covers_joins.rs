//! What is said of the commands that bring in other rows is said of some, as in
//! `covers_commands`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::appended::{can_mix, mix_of};
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::flattened::flat_cols;
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{Joining, is_file, joining, pair, woven as is_woven};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, expanded, has_column, put};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use super::nested::{meets, settles, single};
#[cfg(verus_keep_ghost)]
use super::nested_said::{asks_all, slash_in_text};
#[cfg(verus_keep_ghost)]
use super::paired::{is_joint, joined_column, times_apart};
#[cfg(verus_keep_ghost)]
use super::paired_said::can_join;
#[cfg(verus_keep_ghost)]
use super::plain::{Asks, Does, Given, Inputlookup, Lookup, Stage};
#[cfg(verus_keep_ghost)]
use super::spread_told::{spread_in_reach, told_spread};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, runs_for, stands, told_stage};
#[cfg(verus_keep_ghost)]
use super::table::{Column, Kind, Running, any_text, one_of};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

verus! {

/// `f.csv` is the name of a file, and `lab` is not.
proof fn check_file()
    ensures
        is_file("f.csv"@),
        !is_file("lab"@),
{
    reveal_strlit("f.csv");
    reveal_strlit(".csv");
    reveal_strlit("lab");
    assert("f.csv"@.skip(1) =~= ".csv"@);
}

/// `lookup f.csv k as h OUTPUT v as r`, where `r` holds no times.
proof fn check_lookup(cols: Layout, of: Stage, asks: Lookup)
    requires
        of.does == Does::Lookup(Some(asks)),
        of.options@.len() == 0,
        asks.name matches Some(name) && name@ == "f.csv"@,
        asks.keys@.len() == 1 && pair(asks.keys@[0]) == ("k"@, "h"@),
        asks.outputs@.len() == 1 && pair(asks.outputs@[0]) == ("v"@, "r"@),
        !cols.known.contains_key("r"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        stands(of, false),
{
    check_file();
    reveal_strlit("k");
    reveal_strlit("h");
    reveal_strlit("v");
    reveal_strlit("r");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("r"@.len() == 1 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
}

/// `| inputlookup f.csv` and `| inputlookup f.csv where a=b`.
proof fn check_inputlookup(cols: Layout, of: Stage, asks: Inputlookup)
    requires
        of.does == Does::Inputlookup(Some(asks)),
        of.options@.len() == 0,
        asks.name@ == "f.csv"@,
        asks.terms matches Some(search) ==> search.times@.len() == 0 && (search.terms matches Some(
            terms,
        ) && terms.asks matches Asks::Compare(c) && !c.is_time && c.field is Some && c.sign is Some
            && c.value matches Some(Given::Written(_))),
    ensures
        told_stage(cols, of),
        stands(of, true),
        !stands(of, false),
{
    check_file();
}

/// The tables of two `table a`, one with numbers in it and the other with texts.
proof fn check_append(a: Layout, b: Layout)
    requires
        a.closed && b.closed && a.clock is Gone && b.clock is Gone,
        a.elements == Map::<Text, Text>::empty(),
        b.elements == Map::<Text, Text>::empty(),
        a.known == Map::<Text, Column>::empty().insert("a"@, one_of(Kind::Num)),
        b.known == Map::<Text, Column>::empty().insert("a"@, one_of(Kind::Str)),
    ensures
        can_mix(a, b),
        mix_of(a, b, "a"@) == Some(any_text()),
{
    reveal_strlit("a");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("a"@.len() == 1 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
}

/// `join h [search … ]` asks for the first partner of each row, and drops a row that has none.
proof fn check_joining(of: Stage)
    requires
        of.options@.len() == 0,
    ensures
        joining(of) == Some(Joining { left: false, most: 1, over: true }),
{
    reveal_strlit("inner");
    reveal_strlit("left");
    reveal_strlit("outer");
}

/// The tables of `table h` and of a subsearch with numbers under `h` and lists under `v`.
proof fn check_join(a: Layout, b: Layout, r: Layout, to: Layout)
    requires
        a.closed && b.closed && r.closed && to.closed,
        a.clock is Gone && r.clock is Gone && to.clock is Gone,
        !a.arrival && !r.arrival && !to.arrival,
        a.elements == Map::<Text, Text>::empty(),
        b.elements == Map::<Text, Text>::empty(),
        r.elements == Map::<Text, Text>::empty(),
        to.elements == Map::<Text, Text>::empty(),
        a.known == Map::<Text, Column>::empty().insert("h"@, any_text()),
        b.known == Map::<Text, Column>::empty().insert("h"@, one_of(Kind::Num)).insert(
            "v"@,
            any_text(),
        ),
        r.known == Map::<Text, Column>::empty().insert("h"@, one_of(Kind::Num)).insert(
            "v"@,
            one_of(Kind::Text),
        ),
        to.known == Map::<Text, Column>::empty().insert("h"@, any_text()).insert(
            "v"@,
            one_of(Kind::Text),
        ),
    ensures
        can_join(a, b, r, to),
{
    reveal_strlit("h");
    reveal_strlit("v");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("h"@[0] == 'h' && "v"@[0] == 'v');
    assert("h"@.len() == 1 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
    assert(times_apart(a, b));
    assert(flat_cols(a, b, r));
    assert(joined_column(a, r, "h"@) == any_text());
    assert(joined_column(a, r, "v"@) == one_of(Kind::Text));
    assert(is_joint(a, r, to));
}

/// A column of times beside one of texts of the subsearch is left out.
proof fn check_times(a: Layout, b: Layout)
    requires
        a.known.contains_key("t"@) && a.known["t"@].kind is Time,
        !b.closed && !b.known.contains_key("t"@),
        b.elements == Map::<Text, Text>::empty(),
    ensures
        !times_apart(a, b),
{
    reveal_strlit("t");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("t"@[0] == 't' && "_indextime"@[0] == '_' && "_time"@[0] == '_');
}

/// The rows of two tables that say nothing of a column are woven, whatever their order.
proof fn check_woven(a: Record, b: Record, cols: Layout)
    requires
        cols.clock is Gone,
    ensures
        ({
            let both = seq![Flow { rows: seq![a], cols }, Flow { rows: seq![b], cols }];
            is_woven(both, cols, seq![b, a], seq![(1int, 0int), (0int, 0int)])
        }),
{
    let whence = seq![(1int, 0int), (0int, 0int)];
    assert(whence[0] == (1int, 0int) && whence[1] == (0int, 0int));
}

/// The columns of `[search … | table h _x]`: `h` alone is asked.
proof fn check_asked(cols: Layout)
    requires
        cols.closed && cols.elements == Map::<Text, Text>::empty(),
        cols.known == Map::<Text, Column>::empty().insert("h"@, any_text()).insert(
            "_x"@,
            any_text(),
        ),
    ensures
        asks_all(cols, seq!["h"@]),
{
    reveal_strlit("h");
    reveal_strlit("_x");
    assert("h"@[0] == 'h' && "_x"@[0] == '_');
    let all = seq!["h"@];
    assert(all[0] == "h"@);
}

/// A field that is not there meets no value, and any field meets a column without one.
proof fn check_met()
    ensures
        meets(Value::Missing, Value::Missing),
        !meets(Value::Missing, Value::Str("a"@)),
        single(Value::Missing) && single(Value::Str("a/b"@)) && slash_in_text(Value::Str("a/b"@)),
{
    reveal_strlit("a");
    let all = listed(one(Value::Missing));
    assert(all =~= seq![Value::Missing]);
}

/// A subsearch that gives no row settles that no row passes.
proof fn check_settled(g: Ground, whole: Whole, cols: Layout, of: On)
    ensures
        settles(
            g,
            whole,
            cols,
            seq!["h"@],
            of,
            |g: Ground, f: Flow| f == Flow { rows: Seq::empty(), cols },
            false,
        ),
{
}

/// `mvexpand user` of a row with two values, and of one without the field.
proof fn check_mvexpand(
    s: Searched,
    cols: Layout,
    of: Stage,
    order: Running,
    row: Record,
    bare: Record,
)
    requires
        of.does matches Does::Mvexpand(Some(name)) && name@ == "user"@,
        of.options@.len() == 0,
        order is By,
        !cols.closed,
        !cols.known.contains_key("user"@),
        is_plain_row(row) && is_plain_row(bare),
        cell(row, column_of("user"@)) == Value::List(seq![Value::Str("a"@), Value::Str("b"@)]),
        cell(bare, column_of("user"@)) is Missing,
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
        in_reach(s, cols, of, row),
        in_reach(s, cols, of, bare),
        // The two differ: the row without the field gets an empty text beside the other.
        expanded(
            has_column(s, of, "mvexpand"@, seq![row, bare], column_of("user"@), "user"@),
            column_of("user"@),
            0,
            bare,
        ) =~= seq![put(bare, column_of("user"@), Value::Str(Seq::empty()))],
        expanded(
            has_column(s, of, "mvexpand"@, seq![row, bare], column_of("user"@), "user"@),
            column_of("user"@),
            0,
            row,
        ).len() == 2,
{
    reveal(told_spread);
    reveal(spread_in_reach);
    reveal_strlit("user");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("user"@.len() == 4 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
    lemma_reads_itself(row, column_of("user"@));
    lemma_reads_itself(bare, column_of("user"@));
    assert(listed(Value::Missing) =~= seq![Value::Missing]);
    assert(seq![row, bare][0] == row);
    assert(!(at(row, column_of("user"@)) is Missing));
}

} // verus!
