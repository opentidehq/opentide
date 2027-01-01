//! What is said of the commands that bring in other rows is said of some, as in
//! `covers_commands`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::appended::{can_mix, mix_of};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{is_file, pair};
#[cfg(verus_keep_ghost)]
use super::plain::{Asks, Does, Given, Inputlookup, Lookup, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{stands, told_stage};
#[cfg(verus_keep_ghost)]
use super::table::{Column, Kind, any_text, one_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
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

} // verus!
