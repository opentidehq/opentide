//! The rows of several tables in one: `append`, `multisearch`.
//!
//! Two tables that can stand in one as they are go to `appended` and `woven`, which are proved.
//! What is here makes others so first: a time that is the event's own in one table alone is a
//! column of each, and a time beside something else is its seconds.
#[cfg(verus_keep_ghost)]
use super::Lowering;
use super::appended::appended;
#[cfg(verus_keep_ghost)]
use super::appended::{can_mix, is_mix, one_behind};
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::flows::{cols_of, flows};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, is_arrival, known_of};
use super::pins::put;
#[cfg(verus_keep_ghost)]
use super::pins::set_layout;
#[cfg(verus_keep_ghost)]
use super::table::one_of;
use super::table::{Clock, Column, Kind, Running, Table};
#[cfg(verus_keep_ghost)]
use super::woven::woven_from;
use super::woven::{newest_first, runs_by_time, woven};
use crate::cast::seconds;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

/// The rows of several tables. Where all only stream events, Splunk runs them as one search, so
/// the rows run as the events do; else those of each table come behind those of the one before.
// unproved(pending #5244): `appended` and `woven` are proved of two tables that can stand in one;
// that the times of others are made their seconds, and a union of three, are not.
pub(super) fn union(tables: Vec<Table>, streams: bool) -> Table {
    let tables: Vec<Table> = if tables.iter().all(Table::is_known) {
        tables.into_iter().map(Table::all_known).collect()
    } else {
        tables
    };
    let tables = match two(tables, streams) {
        Ok(both) => return both,
        Err(tables) => alike(tables),
    };
    let tables = match two(tables, streams) {
        Ok(both) => return both,
        Err(tables) => tables,
    };
    let mut columns = Columns::new();
    let closed = tables.iter().all(|t| t.closed);
    let clocks: Vec<Clock> = tables.iter().map(|t| t.clock).collect();
    let own_time = clocks.iter().all(|c| *c == Clock::Own);
    let arrival = keep_arrival(&tables);
    let order = if streams && tables.iter().all(|t| runs_by_time(&t.order)) {
        newest_first()
    } else {
        Running::Unknown
    };
    let mut plans = Vec::new();
    let mut times = Vec::new();
    for table in tables {
        if table.clock == Clock::Column {
            times.push(table.column("_time").kind);
        }
        for name in table.columns.names() {
            let Some(column) = table.columns.get(name) else {
                continue;
            };
            let both = columns.get(name);
            let made = match both {
                Some(both) if both.kind != column.kind => Column::TEXT,
                Some(both) => Column {
                    list: both.list || column.list,
                    evaluated: both.evaluated && column.evaluated,
                    ..column
                },
                None if closed => column,
                None => Column::TEXT,
            };
            columns.insert(name, made);
        }
        plans.push(table.plan);
    }
    let clock = if own_time {
        Clock::Own
    } else if clocks.iter().all(|c| *c == Clock::Gone) {
        Clock::Gone
    } else {
        Clock::Column
    };
    if clock == Clock::Column {
        let time = times.first().copied();
        let same = time.filter(|t| times.iter().all(|other| other == t));
        columns.insert("_time", Column::one(same.unwrap_or(Kind::Text)));
    }
    Table {
        plan: Plan::union(plans),
        columns,
        closed,
        clock,
        arrival,
        order,
        listed: None,
    }
}

/// The rows of two tables, where they are two and can stand in one as they are.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => tables@.len() == 2 && is_mix(cols_of(tables@[0]), cols_of(tables@[1]), cols_of(to))
                && (!streams ==> to.order is Unknown
                    && is_node(to.plan.formal(), "union"@, seq![("inputs"@, each(seq![tables@[0].plan, tables@[1].plan]))]))
                && forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                    #![trigger flows(me, tables@[0], x), flows(me, tables@[1], y)]
                    flows(me, tables@[0], x) && flows(me, tables@[1], y)
                        && (streams ==> (to.order is By || !(cols_of(tables@[0]).clock is Own)))
                        ==> flows(me, to, if streams { woven_from(x, y) } else { one_behind(x, y) }),
            Err(of) => of@ == tables@
                && (tables@.len() == 2 ==> !can_mix(cols_of(tables@[0]), cols_of(tables@[1]))),
        },
)]
fn two(tables: Vec<Table>, streams: bool) -> Result<Table, Vec<Table>> {
    if tables.len() != 2 {
        return Err(tables);
    }
    proof_decl! { let ghost all = tables@; }
    let mut tables = tables;
    let other = tables.pop().unwrap();
    let one = tables.pop().unwrap();
    let both = if streams {
        woven(one, other)
    } else {
        appended(one, other)
    };
    match both {
        Ok(to) => Ok(to),
        Err(two) => {
            let (one, other) = *two;
            let back = vec![one, other];
            proof! { assert(back@ =~= all); }
            Err(back)
        }
    }
}

/// Whether the time of indexing stays the event's own: in each table, or gone from it.
#[verus_spec(r =>
    ensures
        r == keeps_arrival(tables@),
)]
fn keep_arrival(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> keeps_its_arrival(#[trigger] tables@[k]),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        let t = &tables[i];
        if !(t.is_arrival("_indextime") || t.closed && !t.columns.contains_key("_indextime")) {
            proof! { assert(!keeps_its_arrival(tables@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// The tables with their times said in one way. Proved of the columns: each table's are those of
/// before but for times, and no column is a time in one table and may be something else in another.
#[verus_spec(r =>
    ensures
        r@.len() == tables@.len(),
        forall|i: int| 0 <= i < r@.len() ==> cols_of(#[trigger] r@[i])
            == counted_in(said_once(tables@), i),
        forall|i: int, j: int, name: Text| 0 <= i < r@.len() && 0 <= j < r@.len() ==>
            !(#[trigger] holds_times(cols_of(r@[i]), name) && #[trigger] has_other_than_time(cols_of(r@[j]), name)),
        forall|i: int| 0 <= i < r@.len() ==> {
            &&& !all_own(tables@) ==> !((#[trigger] r@[i]).clock is Own)
            &&& !keeps_arrival(tables@) ==> !is_arrival(cols_of(r@[i]), "_indextime"@)
        },
)]
fn alike(tables: Vec<Table>) -> Vec<Table> {
    let n = tables.len();
    // Rows with the event's own time beside rows with a column of that name have the column
    // alone, and so with the time of indexing.
    let own_time = have_own_time(tables.as_slice());
    let arrival = keep_arrival(tables.as_slice());
    proof_decl! { let ghost (given, once) = (tables@, said_once(tables@)); }
    let mut tables = tables;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            tables@.len() == n == given.len(),
            own_time == all_own(given),
            arrival == keeps_arrival(given),
            once == said_once(given),
            forall|k: int| 0 <= k < i ==> cols_of(#[trigger] tables@[k]) == once[k],
            forall|k: int| i <= k < n ==> #[trigger] tables@[k] == given[k],
        decreases n - i,
    ))]
    while i < n {
        let mut table = tables.remove(i);
        if !own_time && matches!(table.clock, Clock::Own) {
            let time = table.read("_time");
            table = put(table, "_time", time, Column::one(Kind::Time));
        }
        if !arrival && table.is_arrival("_indextime") {
            let time = table.read("_indextime");
            table = put(table, "_indextime", time, Column::one(Kind::Time));
        }
        proof! { assert(cols_of(table) == once[i as int]); }
        tables.insert(i, table);
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            tables@.len() == n == once.len(),
            forall|k: int| 0 <= k < i ==> cols_of(#[trigger] tables@[k]) == counted_in(once, k),
            forall|k: int| i <= k < n ==> cols_of(#[trigger] tables@[k]) == once[k],
        decreases n - i,
    ))]
    while i < n {
        proof_decl! { let ghost now = tables@; }
        proof! {
            assert forall|name: Text| #[trigger] some_other_in(now, name) == some_other(once, name) by {
                lemma_others(once, now, i as int, name);
            }
        }
        let counted = counted_names(tables.as_slice(), i);
        let mut table = tables.remove(i);
        proof_decl! { let ghost (was, names) = (once[i as int], texts_of(counted@)); }
        let mut k = 0;
        proof! {
            assert(names.take(0) =~= Seq::empty());
            assert(cols_of(table).known =~= converted(was, names.take(0)).known);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= counted@.len(),
                names == texts_of(counted@),
                names.no_duplicates(),
                forall|x: Text| #[trigger] names.contains(x) ==> was.known.contains_key(x),
                cols_of(table) == converted(was, names.take(k as int)),
            decreases counted@.len() - k,
        ))]
        while k < counted.len() {
            let name = counted[k].as_str();
            proof_decl! { let ghost done = names.take(k as int); }
            proof! {
                assert(names[k as int] == name@);
                assert(names.contains(name@));
                assert(!done.contains(name@));
                assert(names.take(k + 1) =~= done.push(name@));
                lemma_one_more(done, name@);
            }
            let evaluated = table.column(name).evaluated;
            let column = Column {
                evaluated,
                ..Column::one(Kind::Num)
            };
            let count = seconds(table.read(name));
            table = put(table, name, count, column);
            k += 1;
            proof! {
                assert(cols_of(table).known =~= converted(was, names.take(k as int)).known);
                assert(cols_of(table) == converted(was, names.take(k as int)));
            }
        }
        proof! {
            assert(names.take(counted@.len() as int) =~= names);
            lemma_same_names(was, names, once, i as int);
        }
        tables.insert(i, table);
        i += 1;
    }
    proof! {
        assert forall|a: int, b: int, name: Text| 0 <= a < n && 0 <= b < n implies
            !(#[trigger] holds_times(cols_of(tables@[a]), name) && #[trigger] has_other_than_time(cols_of(tables@[b]), name)) by {
            lemma_one_way(once, a, b, name);
        }
        assert forall|a: int| 0 <= a < n implies {
            &&& !all_own(given) ==> !((#[trigger] tables@[a]).clock is Own)
            &&& !keeps_arrival(given) ==> !is_arrival(cols_of(tables@[a]), "_indextime"@)
        } by {
            assert(cols_of(tables@[a]) == counted_in(once, a));
        }
    }
    tables
}

/// Whether each table has the event's own time.
#[verus_spec(r =>
    ensures
        r == all_own(tables@),
)]
fn have_own_time(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] tables@[k]).clock is Own,
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if !matches!(tables[i].clock, Clock::Own) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether some table may have something else than a time in a column.
#[verus_spec(r =>
    ensures
        r == some_other_in(tables@, name@),
)]
fn some_has_other(tables: &[Table], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> !has_other_than_time(cols_of(#[trigger] tables@[k]), name@),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if has_other(&tables[i], name) {
            return true;
        }
        i += 1;
    }
    false
}

/// The columns of one table that hold times and are something else in some table.
#[verus_spec(r =>
    requires
        at < tables@.len(),
    ensures
        texts_of(r@).no_duplicates(),
        forall|x: Text| #[trigger] texts_of(r@).contains(x)
            <==> holds_times(cols_of(tables@[at as int]), x) && some_other_in(tables@, x),
)]
fn counted_names(tables: &[Table], at: usize) -> Vec<String> {
    let names = tables[at].columns.names();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        assert(texts_of(out@) =~= Seq::empty());
        assert(texts_of(names@).take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < tables@.len(),
            i <= names@.len(),
            texts_of(names@).no_duplicates(),
            texts_of(out@).no_duplicates(),
            forall|x: Text| #[trigger] texts_of(names@).contains(x) <==> tables@[at as int].columns.known().contains_key(x),
            forall|x: Text| #[trigger] texts_of(out@).contains(x) <==> texts_of(names@).take(i as int).contains(x)
                && holds_times(cols_of(tables@[at as int]), x) && some_other_in(tables@, x),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof_decl! { let ghost (all, done, had) = (texts_of(names@), texts_of(names@).take(i as int), texts_of(out@)); }
        proof! {
            assert(all[i as int] == name@);
            assert(all.take(i + 1) =~= done.push(name@));
            lemma_one_more(done, name@);
            if done.contains(name@) {
                let k = choose|k: int| 0 <= k < done.len() && done[k] == name@;
                assert(all[k] == all[i as int]);
            }
        }
        if is_time(&tables[at], name) && some_has_other(tables, name) {
            out.push(names[i].clone());
            proof! {
                assert(texts_of(out@) =~= had.push(name@));
                lemma_one_more(had, name@);
                assert(!had.contains(name@));
                assert forall|a: int, b: int| 0 <= a < b < had.len() + 1 implies had.push(name@)[a] != had.push(name@)[b] by {
                    if b == had.len() {
                        assert(had.contains(had[a]));
                    }
                }
            }
        }
        i += 1;
    }
    proof! { assert(texts_of(names@).take(names@.len() as int) =~= texts_of(names@)); }
    out
}

/// Whether a column of a table holds times.
#[verus_spec(r =>
    ensures
        r == holds_times(cols_of(*table), name@),
)]
fn is_time(table: &Table, name: &str) -> bool {
    match table.columns.get(name) {
        Some(column) => matches!(column.kind, Kind::Time),
        None => false,
    }
}

/// Whether the rows of a table may have something else than a time in a column. `_time` and
/// `_indextime` are what the table knows of them, or nothing.
#[verus_spec(r =>
    ensures
        r == has_other_than_time(cols_of(*table), name@),
)]
fn has_other(table: &Table, name: &str) -> bool {
    match table.columns.get(name) {
        Some(column) => !matches!(column.kind, Kind::Time),
        None => !table.closed && name != "_time" && name != "_indextime",
    }
}

verus! {

/// Whether a column is known to hold times.
pub(super) open spec fn holds_times(cols: Layout, name: Text) -> bool {
    cols.known.contains_key(name) && cols.known[name].kind is Time
}

/// Whether rows may have something else than a time in a column.
pub(super) open spec fn has_other_than_time(cols: Layout, name: Text) -> bool {
    if cols.known.contains_key(name) {
        !(cols.known[name].kind is Time)
    } else {
        !cols.closed && name != "_time"@ && name != "_indextime"@
    }
}

/// Whether the time of indexing of a table is the event's own, or gone from it.
pub(super) open spec fn keeps_its_arrival(table: Table) -> bool {
    is_arrival(cols_of(table), "_indextime"@) || table.closed
        && !table.columns.known().contains_key("_indextime"@)
}

/// Whether that is so of each.
pub(super) open spec fn keeps_arrival(tables: Seq<Table>) -> bool {
    forall|i: int| 0 <= i < tables.len() ==> keeps_its_arrival(#[trigger] tables[i])
}

/// Whether each has the event's own time.
pub(super) open spec fn all_own(tables: Seq<Table>) -> bool {
    forall|i: int| 0 <= i < tables.len() ==> (#[trigger] tables[i]).clock is Own
}

/// The columns of each table once the times that are the event's own in one table and not in
/// another are columns of each.
pub(super) open spec fn said_once(tables: Seq<Table>) -> Seq<Layout> {
    let (own, arrival) = (all_own(tables), keeps_arrival(tables));
    tables.map_values(
        |t: Table|
            {
                let cols = cols_of(t);
                let timed = if !own && cols.clock is Own {
                    set_layout(cols, "_time"@, one_of(Kind::Time))
                } else {
                    cols
                };
                if !arrival && is_arrival(timed, "_indextime"@) {
                    set_layout(timed, "_indextime"@, one_of(Kind::Time))
                } else {
                    timed
                }
            },
    )
}

/// The columns once the times in these are their seconds.
pub(super) open spec fn converted(cols: Layout, done: Seq<Text>) -> Layout {
    Layout {
        known: cols.known.map_entries(
            |name: Text, c: Column|
                if done.contains(name) {
                    Column {
                        kind: Kind::Num,
                        list: false,
                        evaluated: known_of(cols, name).evaluated,
                    }
                } else {
                    c
                },
        ),
        clock: if done.contains("_time"@) {
            Clock::Column
        } else {
            cols.clock
        },
        arrival: cols.arrival && !done.contains("_indextime"@),
        ..cols
    }
}

/// Whether some table may have something else than a time in a column.
pub(super) open spec fn some_other(all: Seq<Layout>, name: Text) -> bool {
    exists|i: int| 0 <= i < all.len() && has_other_than_time(#[trigger] all[i], name)
}

/// That, of the tables.
pub(super) open spec fn some_other_in(tables: Seq<Table>, name: Text) -> bool {
    exists|i: int| 0 <= i < tables.len() && has_other_than_time(cols_of(#[trigger] tables[i]), name)
}

/// Whether a column of one table is to be its seconds.
pub(super) open spec fn is_counted(all: Seq<Layout>, at: int, name: Text) -> bool {
    holds_times(all[at], name) && some_other(all, name)
}

/// The columns of one table with its times that are something else elsewhere as seconds.
pub(super) open spec fn counted_in(all: Seq<Layout>, at: int) -> Layout {
    let cols = all[at];
    Layout {
        known: cols.known.map_entries(
            |name: Text, c: Column|
                if is_counted(all, at, name) {
                    Column {
                        kind: Kind::Num,
                        list: false,
                        evaluated: known_of(cols, name).evaluated,
                    }
                } else {
                    c
                },
        ),
        clock: if is_counted(all, at, "_time"@) {
            Clock::Column
        } else {
            cols.clock
        },
        arrival: cols.arrival && !is_counted(all, at, "_indextime"@),
        ..cols
    }
}

proof fn lemma_one_more(of: Seq<Text>, more: Text)
    ensures
        forall|x: Text| #[trigger] of.push(more).contains(x) <==> of.contains(x) || x == more,
{
    let all = of.push(more);
    assert(all[of.len() as int] == more);
    assert forall|x: Text| #[trigger] of.contains(x) implies all.contains(x) by {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
        assert(all[i] == x);
    }
}

proof fn lemma_same_names(was: Layout, names: Seq<Text>, all: Seq<Layout>, at: int)
    requires
        was == all[at],
        forall|x: Text| #[trigger] names.contains(x) <==> is_counted(all, at, x),
    ensures
        converted(was, names) == counted_in(all, at),
{
    assert(names.contains("_time"@) == is_counted(all, at, "_time"@));
    assert(names.contains("_indextime"@) == is_counted(all, at, "_indextime"@));
    assert forall|x: Text| was.known.contains_key(x) implies #[trigger] converted(
        was,
        names,
    ).known[x] == counted_in(all, at).known[x] by {
        assert(names.contains(x) == is_counted(all, at, x));
    }
    assert(converted(was, names).known =~= counted_in(all, at).known);
}

/// With some tables converted, what some table may have is what it was.
proof fn lemma_others(once: Seq<Layout>, now: Seq<Table>, done: int, name: Text)
    requires
        now.len() == once.len(),
        0 <= done <= now.len(),
        forall|k: int| 0 <= k < done ==> cols_of(#[trigger] now[k]) == counted_in(once, k),
        forall|k: int| done <= k < now.len() ==> cols_of(#[trigger] now[k]) == once[k],
    ensures
        some_other_in(now, name) == some_other(once, name),
{
    if some_other_in(now, name) {
        let k = choose|k: int|
            0 <= k < now.len() && has_other_than_time(cols_of(#[trigger] now[k]), name);
        if k < done && !is_counted(once, k, name) {
            assert(has_other_than_time(once[k], name));
        } else if k >= done {
            assert(has_other_than_time(once[k], name));
        }
    }
    if some_other(once, name) {
        let k = choose|k: int| 0 <= k < once.len() && has_other_than_time(#[trigger] once[k], name);
        assert(has_other_than_time(cols_of(now[k]), name));
    }
}

/// Once converted, no column is a time in one table and may be something else in another.
proof fn lemma_one_way(once: Seq<Layout>, a: int, b: int, name: Text)
    requires
        0 <= a < once.len(),
        0 <= b < once.len(),
    ensures
        !(holds_times(counted_in(once, a), name) && has_other_than_time(counted_in(once, b), name)),
{
    if holds_times(counted_in(once, a), name) && has_other_than_time(counted_in(once, b), name) {
        assert(holds_times(once[a], name) && !is_counted(once, a, name));
        if !is_counted(once, b, name) {
            assert(has_other_than_time(once[b], name));
        }
    }
}

} // verus!
