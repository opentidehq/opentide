//! What is said of a table of groups is said of some: `told_stats` has a `stats`. A definition
//! there that is emptied fails this.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::{is_plain_item, told_stats};
#[cfg(verus_keep_ghost)]
use super::counted_said::told_groups;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Function, Of, all_asked, function, names_of, said_again,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Item, Reads, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::told_stage;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// `count`.
spec fn is_count(item: Item) -> bool {
    &&& item.same is Some
    &&& item.asks matches Some(a) && a.function@ == "count"@ && a.of is None && a.alias is None
}

/// `values(a) as b`.
spec fn is_values(item: Item) -> bool {
    &&& item.same is Some
    &&& item.asks matches Some(a) && {
        &&& a.function@ == "values"@
        &&& a.of matches Some(Reads::Name(_, name)) && name@ == "a"@
        &&& a.alias matches Some(name) && name@ == "b"@
    }
}

/// The letters of the names.
proof fn letters()
    ensures
        "a"@ =~= seq!['a'],
        "b"@ =~= seq!['b'],
        "h"@ =~= seq!['h'],
        "c"@ =~= seq!['c'],
        "d"@ =~= seq!['d'],
        "count"@.len() == 5,
        "_time"@ =~= seq!['_', 't', 'i', 'm', 'e'],
        "_indextime"@.len() == 10,
{
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("h");
    reveal_strlit("c");
    reveal_strlit("d");
    reveal_strlit("count");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
}

/// What the two ask.
proof fn lemma_items(items: Seq<Item>)
    requires
        items.len() == 2,
        is_count(items[0]),
        is_values(items[1]),
    ensures
        is_plain_item(items[0]) && is_plain_item(items[1]),
        all_asked(items)[0].name == "count"@ && all_asked(items)[0].function is Count && all_asked(
            items,
        )[0].of is Rows,
        all_asked(items)[1].name == "b"@ && all_asked(items)[1].function is Values && all_asked(
            items,
        )[1].of is Field,
{
    letters();
    super::counted::lemma_words();
}

/// Its groups are said, where `h` holds no times.
#[verifier::spinoff_prover]
proof fn lemma_told_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows,
        all[1].name == "b"@ && all[1].function is Values && all[1].of is Field,
        !cols.known.contains_key("h"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1),
{
    letters();
    let by = seq!["h"@];
    assert(names_of(all) =~= seq!["count"@, "b"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
}

/// `stats count, values(a) as b by h`, where `h` holds no times.
#[verifier::spinoff_prover]
proof fn check_stats(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_count(items[0]),
        is_values(items[1]),
        !cols.known.contains_key("h"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(told_groups);
    hide(said_again);
    hide(is_plain_item);
    reveal(told_stats);
    lemma_items(items);
    lemma_told_groups(cols, all_asked(items));
}

/// `min(_time)`, `sum(b)` or `avg(b)`, with a name of its own.
spec fn is_of(item: Item, word: Text, of: Text, alias: Text) -> bool {
    &&& item.same is Some
    &&& item.asks matches Some(a) && {
        &&& a.function@ == word
        &&& a.of matches Some(Reads::Name(_, name)) && name@ == of
        &&& a.alias matches Some(name) && name@ == alias
    }
}

/// What the three ask.
#[verifier::spinoff_prover]
proof fn lemma_three(items: Seq<Item>)
    requires
        items.len() == 3,
        is_of(items[0], "min"@, "_time"@, "a"@),
        is_of(items[1], "sum"@, "b"@, "c"@),
        is_of(items[2], "avg"@, "b"@, "d"@),
    ensures
        is_plain_item(items[0]) && is_plain_item(items[1]) && is_plain_item(items[2]),
        all_asked(items)[0].name == "a"@ && all_asked(items)[0].function is Least && all_asked(
            items,
        )[0].of == Of::Field("_time"@),
        all_asked(items)[1].name == "c"@ && all_asked(items)[1].function is Sum && all_asked(
            items,
        )[1].of == Of::Field("b"@),
        all_asked(items)[2].name == "d"@ && all_asked(items)[2].function is Mean && all_asked(
            items,
        )[2].of == Of::Field("b"@),
{
    hide(function);
    letters();
    super::counted::lemma_words();
}

/// Its groups are said, where `h` and `b` hold no times and `_time` is the event's own.
#[verifier::spinoff_prover]
proof fn lemma_three_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 3,
        all[0].name == "a"@ && all[0].function is Least && all[0].of == Of::Field("_time"@),
        all[1].name == "c"@ && all[1].function is Sum && all[1].of == Of::Field("b"@),
        all[2].name == "d"@ && all[2].function is Mean && all[2].of == Of::Field("b"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.clock is Own,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1) && !said_again(all, 2),
{
    letters();
    let by = seq!["h"@];
    assert(names_of(all) =~= seq!["a"@, "c"@, "d"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(known_of(cols, "_time"@).kind is Time);
    assert(!(known_of(cols, "b"@).kind is Time));
}

/// `stats min(_time) as a, sum(b) as c, avg(b) as d by h`.
#[verifier::spinoff_prover]
proof fn check_numbers(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 3,
        is_of(items[0], "min"@, "_time"@, "a"@),
        is_of(items[1], "sum"@, "b"@, "c"@),
        is_of(items[2], "avg"@, "b"@, "d"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.clock is Own,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(told_groups);
    hide(said_again);
    hide(is_plain_item);
    reveal(told_stats);
    lemma_three(items);
    lemma_three_groups(cols, all_asked(items));
}

} // verus!
