//! What is said of a table of groups is said of some: `told_stats` has a `stats`, and
//! `told_besides` an `eventstats` and a `streamstats` over fields that the events may have. A definition
//! there that is emptied fails this.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::binned::{lemma_one_option, told_bin};
#[cfg(verus_keep_ghost)]
use super::charted::{chart_by, chart_in_reach};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::{is_plain_item, told_stats};
#[cfg(verus_keep_ghost)]
use super::counted_hours::times_stand;
#[cfg(verus_keep_ghost)]
use super::counted_percents::{lemma_percents, percents};
#[cfg(verus_keep_ghost)]
use super::counted_said::{keyed_groups, told_groups};
#[cfg(verus_keep_ghost)]
use super::counted_shares::lemma_two_shares;
#[cfg(verus_keep_ghost)]
use super::counted_tests::is_told_test;
#[cfg(verus_keep_ghost)]
use super::covers_chain::lemma_count_reached;
#[cfg(verus_keep_ghost)]
use super::expression::told_covered;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{option, options_in};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Function, Of, Span, all_asked, function, may_read, names_of, reads_back, said_again,
    time_span,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::{Unit, nanos, unit};
#[cfg(verus_keep_ghost)]
use super::meaning::values::known;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Counts, Does, Expr, Item, Reads, Stage, Word};
#[cfg(verus_keep_ghost)]
use super::staged::{runs_for, told_stage};
#[cfg(verus_keep_ghost)]
use super::table::Running;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fold, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

/// `count`.
pub(in crate::spl) open spec fn is_count(item: Item) -> bool {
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
        "x"@ =~= seq!['x'],
        "c"@ =~= seq!['c'],
        "d"@ =~= seq!['d'],
        "count"@.len() == 5,
        "_time"@ =~= seq!['_', 't', 'i', 'm', 'e'],
        "_indextime"@.len() == 10,
{
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("x");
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
        all_asked(items)[1].of == Of::Field("a"@),
{
    letters();
    super::counted::lemma_words();
}

/// Its groups are said, where `h` holds no times.
#[verifier::spinoff_prover]
proof fn lemma_keyed_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows,
        all[1].name == "b"@ && all[1].function is Values && all[1].of is Field,
        !cols.known.contains_key("h"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        keyed_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1),
{
    hide(known);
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
    hide(keyed_groups);
    hide(said_again);
    hide(is_plain_item);
    reveal(told_stats);
    lemma_items(items);
    lemma_keyed_groups(cols, all_asked(items));
}

/// What `count` asks.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_its_count(items: Seq<Item>)
    requires
        items.len() == 1,
        is_count(items[0]),
    ensures
        is_plain_item(items[0]),
        all_asked(items)[0].name == "count"@,
        all_asked(items)[0].function is Count,
        all_asked(items)[0].of is Rows,
{
    letters();
    super::counted::lemma_words();
}

/// Any rows are within what a `chart` of one `count` is proved for.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_chart_reach(
    s: Searched,
    cols: Layout,
    counts: Counts,
    rows: Seq<Record>,
)
    requires
        counts.items@.len() == 1,
        is_count(counts.items@[0]),
    ensures
        chart_in_reach(s, cols, counts, rows),
{
    hide(is_count);
    hide(super::meaning::stages::statistics::asked);
    lemma_its_count(counts.items@);
    lemma_count_reached(s, cols, chart_by(counts), all_asked(counts.items@), rows);
}

/// `stats count by x`, where `x` holds no times.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_count(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "x"@,
        ]),
        items.len() == 1,
        is_count(items[0]),
        !cols.known.contains_key("x"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        all_asked(items).len() == 1 && all_asked(items)[0].function is Count && all_asked(
            items,
        )[0].of is Rows,
{
    hide(known);
    hide(is_plain_item);
    hide(is_count);
    hide(super::meaning::stages::statistics::asked);
    letters();
    reveal(told_stats);
    lemma_its_count(items);
    let (by, all) = (seq!["x"@], all_asked(items));
    assert(names_of(all) =~= seq!["count"@]);
    assert(by[0] == "x"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(!said_again(all, 0));
    assert(keyed_groups(cols, by, all));
}

/// `stats count by _time` and `stats count by _time, h` of a table whose `_time` is a time, as it
/// is after `bin _time span=1h`.
#[verifier::spinoff_prover]
proof fn check_hours(cols: Layout, of: Stage, items: Seq<Item>, by: Seq<Text>)
    requires
        by == seq!["_time"@] || by == seq!["_time"@, "h"@],
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(names) && texts_of(names@) == by),
        items.len() == 1,
        is_count(items[0]),
        known_of(cols, "_time"@).kind is Time,
    ensures
        told_stage(cols, of),
        super::counted_said::has_clock(cols, by),
{
    hide(known);
    hide(known_of);
    hide(is_plain_item);
    hide(is_count);
    hide(super::meaning::stages::statistics::asked);
    letters();
    reveal(told_stats);
    lemma_its_count(items);
    let all = all_asked(items);
    assert(names_of(all) =~= seq!["count"@]);
    assert(by[0] == "_time"@);
    assert("_time"@[0] == '_' && "h"@[0] == 'h');
    assert(by.no_duplicates());
    assert(!said_again(all, 0));
    assert(!by.contains("count"@)) by {
        if by.contains("count"@) {
            let i = choose|i: int| 0 <= i < by.len() && by[i] == "count"@;
            assert("count"@[0] == 'c') by {
                reveal_strlit("count");
            }
        }
    }
    assert(keyed_groups(cols, by, all));
}

/// Rows of one hour are in reach of it.
proof fn check_one_hour(
    s: super::meaning::stages::Searched,
    cols: Layout,
    rows: Seq<Record>,
    hour: Value,
)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> super::meaning::stages::rows::field_of(
                s,
                cols,
                #[trigger] rows[i],
                "_time"@,
            ) == hour,
    ensures
        times_stand(s, cols, seq!["_time"@], rows),
{
    if hour is Time {
        super::counted_clock::lemma_same_text(super::meaning::terms::text_of(hour)->0);
    }
    assert forall|a: int, i: int|
        0 <= a < rows.len() && 0 <= i < 1 implies #[trigger] super::counted_hours::key_at(
        s,
        cols,
        seq!["_time"@],
        rows,
        a,
        i,
    ) == hour by {
        assert(rows[a] == rows[a]);
    }
}

/// The two may stand beside the events, which may have a `count` and a `b`.
#[verifier::spinoff_prover]
proof fn lemma_told_beside(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows,
        all[1].name == "b"@ && all[1].function is Values && all[1].of is Field,
        cols.known == Map::<Text, super::table::Column>::empty(),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        super::beside_rows::told_beside(cols, seq!["h"@], all),
{
    hide(known);
    letters();
    reveal_strlit("count");
    let by = seq!["h"@];
    lemma_keyed_groups(cols, all);
    assert forall|j: int| 0 <= j < all.len() implies super::beside_rows::is_written(
        cols,
        by,
        #[trigger] all[j],
    ) by {
        assert(j == 0 || j == 1);
    }
}

/// `eventstats count, values(a) as b by h` of events.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn check_eventstats(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "eventstats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_count(items[0]),
        is_values(items[1]),
        cols.known == Map::<Text, super::table::Column>::empty(),
        cols.elements == Map::<Text, Text>::empty(),
        !cols.closed,
    ensures
        told_stage(cols, of),
        super::meaning::may_have(cols, "b"@),
{
    hide(super::beside_rows::told_beside);
    hide(said_again);
    hide(is_plain_item);
    reveal(super::beside_rows::told_besides);
    lemma_items(items);
    lemma_keyed_groups(cols, all_asked(items));
    lemma_told_beside(cols, all_asked(items));
}

/// The two read no column that they write.
#[verifier::spinoff_prover]
proof fn lemma_reads_none(all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows,
        all[1].name == "b"@ && all[1].function is Values && all[1].of == Of::Field("a"@),
    ensures
        !reads_back(all),
{
    letters();
    assert("a"@[0] == 'a' && "b"@[0] == 'b');
    assert forall|j: int, k: int| 0 <= j < all.len() && 0 <= k < all.len() implies !may_read(
        #[trigger] all[j],
        (#[trigger] all[k]).name,
    ) by {
        assert(j == 0 || j == 1);
        assert(k == 0 || k == 1);
    }
}

/// `streamstats count, values(a) as b by h` of events, in a known order, with `current=f` too.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn check_streamstats(cols: Layout, of: Stage, items: Seq<Item>, order: Running)
    requires
        of.name@ == "streamstats"@,
        of.options@.len() == 0 || of.options@.len() == 1 && of.options@[0].name@ == "current"@
            && !of.options@[0].joins && of.options@[0].value@ == "f"@,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_count(items[0]),
        is_values(items[1]),
        cols.known == Map::<Text, super::table::Column>::empty(),
        cols.elements == Map::<Text, Text>::empty(),
        !cols.closed,
        order is By,
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        super::beside_seen::seen_of(of) == super::beside_seen::Seen::UpTo(
            of.options@.len() == 0,
            0,
        ),
{
    hide(super::beside_rows::told_beside);
    hide(said_again);
    hide(is_plain_item);
    hide(reads_back);
    hide(may_read);
    reveal(super::beside_rows::told_besides);
    reveal_strlit("eventstats");
    reveal_strlit("streamstats");
    reveal_strlit("t");
    reveal_strlit("true");
    reveal_strlit("1");
    reveal_strlit("f");
    reveal_strlit("allnum");
    reveal_strlit("current");
    reveal_strlit("global");
    reveal_strlit("window");
    assert(super::beside_seen::stream_options()[1] == "current"@);
    if of.options@.len() == 1 {
        assert(of.options@[0].name@ == "current"@);
        assert(option(of, "current"@) == Some("f"@));
    }
    assert(option(of, "allnum"@) is None);
    assert(option(of, "global"@) is None);
    assert(option(of, "window"@) is None);
    lemma_items(items);
    lemma_keyed_groups(cols, all_asked(items));
    lemma_told_beside(cols, all_asked(items));
    lemma_reads_none(all_asked(items));
}

/// `streamstats window=2 count` is said of too: the last rows of the table, of any key.
#[verifier::spinoff_prover]
proof fn check_window(of: Stage)
    requires
        of.name@ == "streamstats"@,
        of.options@.len() == 1 && of.options@[0].name@ == "window"@ && !of.options@[0].joins
            && of.options@[0].value@ == "2"@,
    ensures
        super::beside_seen::is_beside_stage(of),
        super::beside_seen::seen_of(of) == super::beside_seen::Seen::UpTo(true, 2),
        super::beside_seen::is_short(super::beside_seen::seen_of(of)),
{
    reveal_strlit("eventstats");
    reveal_strlit("streamstats");
    reveal_strlit("allnum");
    reveal_strlit("current");
    reveal_strlit("global");
    reveal_strlit("window");
    reveal_strlit("2");
    assert(super::beside_seen::stream_options()[3] == "window"@);
    assert(of.options@[0].name@ == "window"@);
    assert(option(of, "window"@) == Some("2"@));
    assert("window"@[0] != "global"@[0]);
    assert(option(of, "allnum"@) is None);
    assert(option(of, "global"@) is None);
    assert(option(of, "current"@) is None);
    let t = "2"@;
    assert(t =~= seq!['2']);
    reveal_with_fuel(digits_value, 3);
    reveal_with_fuel(leading, 3);
    assert(t.skip(1) =~= Seq::empty());
    assert(t.drop_last() =~= Seq::empty());
    assert(leading(t) == 1 && digits_value(t) == 2);
}

/// `streamstats global=f window=2 count, values(a) as b by h` is said of: a window for each key.
#[verifier::spinoff_prover]
proof fn check_window_by(cols: Layout, of: Stage, items: Seq<Item>, order: Running)
    requires
        of.name@ == "streamstats"@,
        of.options@.len() == 2,
        of.options@[0].name@ == "global"@ && !of.options@[0].joins && of.options@[0].value@ == "f"@,
        of.options@[1].name@ == "window"@ && !of.options@[1].joins && of.options@[1].value@ == "2"@,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_count(items[0]),
        is_values(items[1]),
        cols.known == Map::<Text, super::table::Column>::empty(),
        cols.elements == Map::<Text, Text>::empty(),
        !cols.closed,
        order is By,
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        super::beside_seen::seen_of(of) == super::beside_seen::Seen::UpTo(true, 2),
        super::beside_seen::is_short(super::beside_seen::seen_of(of)),
{
    hide(super::beside_rows::told_beside);
    hide(said_again);
    hide(is_plain_item);
    hide(super::beside_rows::copies_none);
    reveal(super::beside_rows::told_besides);
    reveal_strlit("eventstats");
    reveal_strlit("streamstats");
    reveal_strlit("f");
    reveal_strlit("2");
    reveal_strlit("allnum");
    reveal_strlit("current");
    reveal_strlit("global");
    reveal_strlit("window");
    assert(super::beside_seen::stream_options()[2] == "global"@);
    assert(super::beside_seen::stream_options()[3] == "window"@);
    assert(of.options@[0].name@ == "global"@ && of.options@[1].name@ == "window"@);
    assert("window"@[0] != "global"@[0]);
    assert("current"@[0] != "global"@[0] && "current"@[0] != "window"@[0]);
    assert("allnum"@[0] != "global"@[0] && "allnum"@[0] != "window"@[0]);
    assert(option(of, "global"@) == Some("f"@));
    assert(option(of, "window"@) == Some("2"@));
    assert(option(of, "allnum"@) is None);
    assert(option(of, "current"@) is None);
    assert("f"@ =~= seq!['f']);
    let t = "2"@;
    assert(t =~= seq!['2']);
    reveal_with_fuel(digits_value, 3);
    reveal_with_fuel(leading, 3);
    assert(t.skip(1) =~= Seq::empty());
    assert(t.drop_last() =~= Seq::empty());
    assert(leading(t) == 1 && digits_value(t) == 2);
    lemma_items(items);
    lemma_keyed_groups(cols, all_asked(items));
    lemma_told_beside(cols, all_asked(items));
    lemma_none_copied(all_asked(items));
}

/// `count` and `values` copy no value by its place in the window.
proof fn lemma_none_copied(asks: Seq<Asked>)
    requires
        asks.len() == 2,
        asks[0].function is Count,
        asks[1].function is Values,
    ensures
        super::beside_rows::copies_none(asks),
{
}

/// Two rows that differ in a field have one order, where the table is the one that is allowed.
#[verifier::spinoff_prover]
proof fn check_untied(cols: Layout, rows: Seq<Record>, name: Text)
    requires
        rows.len() == 2,
        super::pins::is_read(name),
        super::cells::cell(rows[0], name) != super::cells::cell(rows[1], name),
    ensures
        super::beside_seen::untied(cols, |g: Ground, f: Flow| f == Flow { rows, cols }),
{
    let may = |g: Ground, f: Flow| f == Flow { rows, cols };
    assert forall|g: Ground, a: Flow, b: Flow, o: Seq<int>|
        #![trigger may(g, a), may(g, b), is_order(o, a.rows.len())]
        may(g, a) && may(g, b) && a.cols == cols && b.cols == cols && is_order(o, a.rows.len())
            && super::beside_alike::rows_alike(
            b.rows,
            super::beside_seen::in_places(a.rows, o),
        ) implies forall|i: int| 0 <= i < o.len() ==> #[trigger] o[i] == i by {
        assert(super::pins::row_alike(b.rows[0], super::beside_seen::in_places(a.rows, o)[0]));
        assert(o[0] != o[1]);
        assert(0 <= o[0] < 2 && 0 <= o[1] < 2);
    }
}

/// `min(_time)`, `sum(b)` or `avg(b)`, with a name of its own.
pub(in crate::spl) open spec fn is_of(item: Item, word: Text, of: Text, alias: Text) -> bool {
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
        keyed_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1) && !said_again(all, 2),
{
    hide(known);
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
    hide(keyed_groups);
    hide(said_again);
    hide(is_plain_item);
    reveal(told_stats);
    lemma_three(items);
    lemma_three_groups(cols, all_asked(items));
}

/// `stats stdev(b) as c, var(b) as d by h`.
#[verifier::spinoff_prover]
proof fn check_spread(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_of(items[0], "stdev"@, "b"@, "c"@),
        is_of(items[1], "var"@, "b"@, "d"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(keyed_groups);
    hide(said_again);
    hide(is_plain_item);
    reveal(told_stats);
    lemma_spreads(items);
    lemma_spread_groups(cols, all_asked(items));
}

/// What the two ask.
#[verifier::spinoff_prover]
proof fn lemma_spreads(items: Seq<Item>)
    requires
        items.len() == 2,
        is_of(items[0], "stdev"@, "b"@, "c"@),
        is_of(items[1], "var"@, "b"@, "d"@),
    ensures
        is_plain_item(items[0]) && is_plain_item(items[1]),
        all_asked(items)[0].name == "c"@ && all_asked(items)[0].function is Deviation && all_asked(
            items,
        )[0].of == Of::Field("b"@),
        all_asked(items)[1].name == "d"@ && all_asked(items)[1].function is Variance && all_asked(
            items,
        )[1].of == Of::Field("b"@),
{
    hide(function);
    letters();
    super::counted::lemma_words();
}

/// Its groups are said, where `h` and `b` hold no times.
#[verifier::spinoff_prover]
proof fn lemma_spread_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "c"@ && all[0].function is Deviation && all[0].of == Of::Field("b"@),
        all[1].name == "d"@ && all[1].function is Variance && all[1].of == Of::Field("b"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        keyed_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1),
{
    hide(known);
    letters();
    let by = seq!["h"@];
    assert(names_of(all) =~= seq!["c"@, "d"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(!(known_of(cols, "b"@).kind is Time));
}

/// `perc95` and `p50` are percentiles of whole numbers of percent.
#[verifier::spinoff_prover]
proof fn lemma_percent_words()
    ensures
        percents("perc95"@) == Some(95int),
        percents("p50"@) == Some(50int),
        function("perc95"@) is Some && function("perc95"@)->0 is Percentile,
        function("p50"@) is Some && function("p50"@)->0 is Percentile,
        function("perc95"@) != function("p50"@),
{
    hide(function);
    reveal_strlit("perc95");
    reveal_strlit("p50");
    assert("perc95"@.skip(4) =~= seq!['9', '5']);
    assert("p50"@.skip(1) =~= seq!['5', '0']);
    lemma_percents("perc95"@);
    lemma_percents("p50"@);
    lemma_two_shares(95, 50);
}

/// `stats perc95(b) as c, p50(b) as d by h`.
#[verifier::spinoff_prover]
proof fn check_shares(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_of(items[0], "perc95"@, "b"@, "c"@),
        is_of(items[1], "p50"@, "b"@, "d"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(told_groups);
    hide(said_again);
    hide(function);
    hide(percents);
    reveal(told_stats);
    letters();
    lemma_percent_words();
    let all = all_asked(items);
    assert(all[0].name == "c"@ && all[0].of == Of::Field("b"@) && all[0].function is Percentile);
    assert(all[1].name == "d"@ && all[1].of == Of::Field("b"@) && all[1].function is Percentile);
    assert(is_plain_item(items[0]) && is_plain_item(items[1]));
    lemma_share_groups(cols, all);
}

/// Its groups are said, where `h` and `b` hold no times.
#[verifier::spinoff_prover]
proof fn lemma_share_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "c"@ && all[0].function is Percentile && all[0].of == Of::Field("b"@),
        all[1].name == "d"@ && all[1].function is Percentile && all[1].of == Of::Field("b"@),
        all[0].function != all[1].function,
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1),
{
    hide(known);
    letters();
    let by = seq!["h"@];
    assert(names_of(all) =~= seq!["c"@, "d"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(!(known_of(cols, "b"@).kind is Time));
}

/// `stats earliest(b) as c, latest(b) as d by h`.
#[verifier::spinoff_prover]
proof fn check_ends(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_of(items[0], "earliest"@, "b"@, "c"@),
        is_of(items[1], "latest"@, "b"@, "d"@),
        !cols.known.contains_key("h"@),
        cols.clock is Own,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(keyed_groups);
    hide(said_again);
    hide(is_plain_item);
    reveal(told_stats);
    lemma_two_ends(items);
    lemma_end_groups(cols, all_asked(items));
}

/// What the two ask.
#[verifier::spinoff_prover]
proof fn lemma_two_ends(items: Seq<Item>)
    requires
        items.len() == 2,
        is_of(items[0], "earliest"@, "b"@, "c"@),
        is_of(items[1], "latest"@, "b"@, "d"@),
    ensures
        is_plain_item(items[0]) && is_plain_item(items[1]),
        all_asked(items)[0].name == "c"@ && all_asked(items)[0].function is Earliest && all_asked(
            items,
        )[0].of == Of::Field("b"@),
        all_asked(items)[1].name == "d"@ && all_asked(items)[1].function is Latest && all_asked(
            items,
        )[1].of == Of::Field("b"@),
{
    hide(function);
    letters();
    super::counted::lemma_words();
}

/// Its groups are said, where `h` holds no time and each row has its own.
#[verifier::spinoff_prover]
proof fn lemma_end_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "c"@ && all[0].function is Earliest && all[0].of == Of::Field("b"@),
        all[1].name == "d"@ && all[1].function is Latest && all[1].of == Of::Field("b"@),
        !cols.known.contains_key("h"@),
        cols.clock is Own,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        keyed_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1),
{
    hide(known);
    letters();
    let by = seq!["h"@];
    assert(names_of(all) =~= seq!["c"@, "d"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
}

/// An aggregate of `b` under a name.
spec fn is_of_b(item: Item, word: Text, name: Text) -> bool {
    &&& item.same is Some
    &&& item.asks matches Some(a) && {
        &&& a.function@ == word
        &&& a.of matches Some(Reads::Name(_, of)) && of@ == "b"@
        &&& a.alias matches Some(alias) && alias@ == name
    }
}

/// `stats first(b) as c, last(b) as d by h`, of a table whose order is known.
#[verifier::spinoff_prover]
proof fn check_turns(cols: Layout, of: Stage, items: Seq<Item>, order: Running)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_of_b(items[0], "first"@, "c"@),
        is_of_b(items[1], "last"@, "d"@),
        order is By,
        !cols.known.contains_key("h"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        !runs_for(Running::Unknown, of),
{
    hide(function);
    hide(known);
    reveal(told_stats);
    letters();
    super::counted::lemma_words();
    let (by, all) = (seq!["h"@], all_asked(items));
    assert(all[0].name == "c"@ && all[0].function is First && all[0].of == Of::Field("b"@));
    assert(all[1].name == "d"@ && all[1].function is Last && all[1].of == Of::Field("b"@));
    assert(names_of(all) =~= seq!["c"@, "d"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(keyed_groups(cols, by, all));
    assert(!said_again(all, 0) && !said_again(all, 1));
    assert(is_plain_item(items[0]) && is_plain_item(items[1]));
    assert(super::counted_turns::by_turn(all[0].function));
}

/// `stats count, last(b) as d`, without keys.
#[verifier::spinoff_prover]
proof fn check_turn_alone(cols: Layout, of: Stage, items: Seq<Item>, order: Running)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && by@.len() == 0),
        items.len() == 2,
        is_count(items[0]),
        is_of_b(items[1], "last"@, "d"@),
        order is By,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
{
    hide(function);
    hide(known);
    reveal(told_stats);
    letters();
    super::counted::lemma_words();
    let (by, all) = (Seq::<Text>::empty(), all_asked(items));
    if let Does::Counts(counts) = of.does {
        assert(texts_of(counts.by->0@) =~= by);
    }
    assert(all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows);
    assert(all[1].name == "d"@ && all[1].function is Last && all[1].of == Of::Field("b"@));
    assert(names_of(all) =~= seq!["count"@, "d"@]);
    assert(super::counted_said::counts_always(all[0].function));
    assert(keyed_groups(cols, by, all));
    assert(!said_again(all, 0) && !said_again(all, 1));
    assert(is_plain_item(items[0]) && is_plain_item(items[1]));
}

/// `stats list(b) as c by h`, of a table whose order is known, where `b` has one value.
#[verifier::spinoff_prover]
proof fn check_list(cols: Layout, of: Stage, items: Seq<Item>, order: Running)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 1,
        is_of_b(items[0], "list"@, "c"@),
        order is By,
        !cols.known.contains_key("h"@),
        !known_of(cols, "b"@).list,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        !runs_for(Running::Unknown, of),
{
    hide(function);
    hide(known);
    reveal(told_stats);
    letters();
    super::counted::lemma_words();
    let (by, all) = (seq!["h"@], all_asked(items));
    assert(all[0].name == "c"@ && all[0].function is List && all[0].of == Of::Field("b"@));
    assert(names_of(all) =~= seq!["c"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(super::counted_lists::is_listed(cols, all[0]));
    assert(keyed_groups(cols, by, all));
    assert(!said_again(all, 0));
    assert(is_plain_item(items[0]));
    assert(super::counted_turns::by_order(all[0].function));
}

/// A row with a number of its own and a text.
spec fn numbered(n: int, t: Text) -> Record {
    seq![("n"@, Value::Int(n)), ("b"@, Value::Str(t))]
}

/// Whether a table has these two rows in an order by their numbers.
spec fn by_number(a: Record, b: Record) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        f.rows.to_multiset() == seq![a, b].to_multiset() && forall|i: int, j: int|
            0 <= i < j < f.rows.len() ==> (#[trigger] f.rows[i])[0].1->Int_0 <= (
            #[trigger] f.rows[j])[0].1->Int_0
}

/// A table in which no two rows tie has one list: the rows of two numbers in the order of these.
#[verifier::spinoff_prover]
proof fn check_settled(
    whole: super::held::Whole,
    cols: Layout,
    asks: Seq<Asked>,
    g: Ground,
    s: Text,
    t: Text,
)
    ensures
        super::counted_lists::lists_settled(
            whole,
            cols,
            asks,
            by_number(numbered(1, s), numbered(2, t)),
        ),
        by_number(numbered(1, s), numbered(2, t))(
            g,
            Flow { rows: seq![numbered(1, s), numbered(2, t)], cols },
        ),
{
    let (a, b) = (numbered(1, s), numbered(2, t));
    let rows = seq![a, b];
    assert(a[0].1 == Value::Int(1) && b[0].1 == Value::Int(2));
    assert forall|g: Ground, f: Flow| #[trigger] by_number(a, b)(g, f) implies f.rows == rows by {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;

        assert(f.rows.len() == f.rows.to_multiset().len() && rows.len()
            == rows.to_multiset().len());
        assert(rows[0] == a && rows[1] == b);
        vstd::seq_lib::to_multiset_contains(rows, a);
        vstd::seq_lib::to_multiset_contains(rows, b);
        vstd::seq_lib::to_multiset_contains(f.rows, a);
        vstd::seq_lib::to_multiset_contains(f.rows, b);
        let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == a;
        let j = choose|j: int| 0 <= j < f.rows.len() && f.rows[j] == b;
        assert(f.rows[i] == a && f.rows[j] == b && i != j);
        if j < i {
            assert(f.rows[j][0].1->Int_0 <= f.rows[i][0].1->Int_0);
        }
        assert(f.rows =~= rows);
    }
    assert(rows[0] == a && rows[1] == b);
}

/// `stats count(eval(c)) as c by h`, of a comparison that is proved.
#[verifier::spinoff_prover]
proof fn check_condition(cols: Layout, of: Stage, items: Seq<Item>, c: Expr)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 1,
        items[0].same is Some,
        items[0].asks matches Some(a) && a.function@ == "count"@ && (a.of matches Some(
            Reads::Call { word, inner, .. },
        ) && word@ == "eval"@ && inner == Some(c)) && (a.alias matches Some(name) && name@ == "c"@),
        c.says is Compare,
        told_covered(cols, c),
        !cols.known.contains_key("h"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(function);
    hide(known);
    reveal(told_stats);
    reveal(is_told_test);
    letters();
    super::counted::lemma_words();
    let (by, all) = (seq!["h"@], all_asked(items));
    assert(all[0].name == "c"@ && all[0].function is Count && all[0].of == Of::Says(c));
    assert(names_of(all) =~= seq!["c"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(keyed_groups(cols, by, all));
}

/// `bin _time span=1h`, and `bin _time span=1d as a`.
#[verifier::spinoff_prover]
proof fn check_bin(cols: Layout, of: Stage, words: Seq<Word>, by: Text)
    requires
        of.does matches Does::Bin(all) && all@ == words,
        of.options@.len() == 1,
        of.options@[0].name@ == "span"@ && !of.options@[0].joins && of.options@[0].value@ == by,
        by == seq!['1', 'h'] && words.len() == 1 || by == seq!['1', 'd'] && words.len() == 3
            && words[1].name@ == "as"@ && words[1].kind is Name && words[2].name@ == "a"@
            && words[2].kind is Name,
        words[0].name@ == "_time"@ && words[0].kind is Name,
        !cols.known.contains_key("a"@),
        cols.clock is Own,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    reveal(told_bin);
    letters();
    reveal_strlit("as");
    reveal_strlit("span");
    assert(seq!["span"@][0] == "span"@);
    lemma_one_option(of);
    assert(option(of, "span"@) == Some(by));
    assert(options_in(of, seq!["span"@]));
    lemma_one_run(by);
    if words.len() == 3 {
        assert(fold(Case::Ascii, words[1].name@) =~= "as"@);
    }
}

/// `1h` is an hour and `1d` a day.
pub(in crate::spl) proof fn lemma_one_run(by: Text)
    requires
        by == seq!['1', 'h'] || by == seq!['1', 'd'],
    ensures
        by[1] == 'h' ==> time_span(by) == Some(Span::Fixed(3600 * nanos())),
        by[1] == 'd' ==> time_span(by) == Some(Span::Days(1)),
{
    let end = seq![by[1]];
    assert(by.skip(1) =~= end);
    assert(leading(by) == 1) by {
        reveal_with_fuel(leading, 3);
    }
    assert(by.take(1) =~= seq!['1']);
    assert(digits_value(seq!['1']) == 1) by {
        reveal_with_fuel(digits_value, 3);
    }
    reveal_strlit("h");
    reveal_strlit("d");
    assert(fold(Case::Ascii, end) =~= end);
    assert(end =~= "h"@ || end =~= "d"@);
    assert(unit(end) == if by[1] == 'h' {
        Some(Unit::Fixed(3600 * nanos()))
    } else {
        Some(Unit::Days(1))
    });
}

} // verus!
