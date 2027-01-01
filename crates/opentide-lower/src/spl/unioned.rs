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
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_left_row, lemma_one_twice, lemma_put_cells, lemma_reads_itself,
    lemma_same_visible, lemma_time_names,
};
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
#[cfg(verus_keep_ghost)]
use super::expression::fields_as_splunk;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_row, lemma_wider_flow, names, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::laid_out;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::same_fields;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::on_row;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{self as lines, at, shown};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, column_of, place_of};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, is_arrival, known_of};
use super::pins::put;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_put_flow, loosely, put_from, row_alike, set_layout, written,
};
#[cfg(verus_keep_ghost)]
use super::table::one_of;
#[cfg(verus_keep_ghost)]
use super::table::reads;
use super::table::{Clock, Column, Kind, Running, Table};
#[cfg(verus_keep_ghost)]
use super::woven::woven_from;
use super::woven::{newest_first, runs_by_time, woven};
use crate::cast::seconds;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::own;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column as column_at, one};
use vstd::prelude::*;

/// The rows of several tables. Where all only stream events, Splunk runs them as one search, so
/// the rows run as the events do; else those of each table come behind those of the one before.
///
/// Proved of the rows: two closed tables, or two of which one is not known, that can stand in one
/// as they are, or as they are once their times are said one way and none is made seconds.
#[verus_spec(r =>
    ensures
        tables@.len() == 2 && left_as_are(tables@) ==> {
            let (a, b) = (tables@[0], tables@[1]);
            let (x0, y0) = (said_once(tables@)[0], said_once(tables@)[1]);
            &&& can_mix(cols_of(a), cols_of(b)) ==> forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                #![trigger flows(me, a, x), flows(me, b, y)]
                flows(me, a, x) && flows(me, b, y) && (streams ==> (r.order is By || !(cols_of(a).clock is Own)))
                    ==> flows(me, r, if streams { woven_from(x, y) } else { one_behind(x, y) })
            &&& !can_mix(cols_of(a), cols_of(b)) && can_mix(x0, y0) && none_counted(said_once(tables@), 0)
                && none_counted(said_once(tables@), 1)
                ==> forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                    #![trigger flows(me, a, x), flows(me, b, y)]
                    flows(me, a, x) && flows(me, b, y) && (streams ==> (r.order is By || !(x0.clock is Own)))
                        ==> flows(me, r, if streams {
                            woven_from(retimed(cols_of(a), x0, x), retimed(cols_of(b), y0, y))
                        } else {
                            one_behind(retimed(cols_of(a), x0, x), retimed(cols_of(b), y0, y))
                        })
        },
)]
pub(super) fn union(tables: Vec<Table>, streams: bool) -> Table {
    proof_decl! { let ghost given = tables@; }
    let tables = if are_all_known(tables.as_slice()) {
        each_all_known(tables)
    } else {
        tables
    };
    proof! {
        if left_as_are(given) {
            assert(tables@ =~= given);
        }
    }
    let tables = match two(tables, streams) {
        Ok(both) => return both,
        Err(tables) => alike(tables),
    };
    proof_decl! { let ghost once = tables@; }
    proof! {
        if given.len() == 2 && left_as_are(given) {
            let all = said_once(given);
            if none_counted(all, 0) && none_counted(all, 1) {
                assert(counted_in(all, 0).known =~= all[0].known);
                assert(counted_in(all, 1).known =~= all[1].known);
                assert(!is_counted(all, 0, "_time"@) && !is_counted(all, 1, "_time"@));
                assert(!is_counted(all, 0, "_indextime"@) && !is_counted(all, 1, "_indextime"@));
                assert(cols_of(once[0]) == all[0] && cols_of(once[1]) == all[1]);
            }
        }
    }
    match two(tables, streams) {
        Ok(both) => both,
        Err(tables) => mixed(tables, streams),
    }
}

/// Whether every column of each is known by name, but for some that begin with `_`.
#[verus_spec(r =>
    ensures
        r == all_are_listed(tables@),
)]
fn are_all_known(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            forall|k: int| 0 <= k < i ==> is_listed(#[trigger] tables@[k]),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if !tables[i].is_known() {
            proof! { assert(!is_listed(tables@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// Each table with every listed name a column.
#[verus_spec(r =>
    ensures
        r@.len() == tables@.len(),
        (forall|i: int| 0 <= i < tables@.len() ==> (#[trigger] tables@[i]).closed) ==> r@ == tables@,
)]
fn each_all_known(tables: Vec<Table>) -> Vec<Table> {
    let n = tables.len();
    proof_decl! { let ghost given = tables@; }
    let mut tables = tables;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            tables@.len() == n == given.len(),
            forall|k: int| i <= k < n ==> #[trigger] tables@[k] == given[k],
            (forall|k: int| 0 <= k < n ==> (#[trigger] given[k]).closed) ==> tables@ =~= given,
        decreases n - i,
    ))]
    while i < n {
        let table = tables.remove(i);
        tables.insert(i, table.all_known());
        i += 1;
    }
    tables
}

/// The rows of tables that cannot stand in one as they are: a column of two kinds is a text.
// The plan is not yet proved to give them.
#[verus_verify]
fn mixed(tables: Vec<Table>, streams: bool) -> Table {
    let mut columns = Columns::new();
    let closed = all_closed(tables.as_slice());
    let own_time = have_own_time(tables.as_slice());
    let gone = have_no_time(tables.as_slice());
    let arrival = keep_arrival(tables.as_slice());
    let order = if streams && all_run_by_time(tables.as_slice()) {
        newest_first()
    } else {
        Running::Unknown
    };
    let mut plans = Vec::new();
    let mut times: Vec<Kind> = Vec::new();
    let mut tables = tables;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases tables@.len(),
    ))]
    while !tables.is_empty() {
        let table = tables.remove(0);
        if matches!(table.clock, Clock::Column) {
            times.push(table.column("_time").kind);
        }
        let names = table.columns.names();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            let name = names[i].as_str();
            i += 1;
            let Some(column) = table.columns.get(name) else {
                continue;
            };
            let made = match columns.get(name) {
                Some(both) if !same_kind(both.kind, column.kind) => Column::TEXT,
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
    } else if gone {
        Clock::Gone
    } else {
        Clock::Column
    };
    if matches!(clock, Clock::Column) {
        let kind = one_kind(times.as_slice());
        columns.insert("_time", Column::one(kind));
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

/// Whether none has another column.
#[verus_verify]
fn all_closed(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if !tables[i].closed {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether none has a time.
#[verus_verify]
fn have_no_time(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if !matches!(tables[i].clock, Clock::Gone) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether each runs by the time of its events.
#[verus_verify]
fn all_run_by_time(tables: &[Table]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        if !runs_by_time(&tables[i].order) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_spec(r =>
    ensures
        r == (a == b),
)]
fn same_kind(a: Kind, b: Kind) -> bool {
    matches!(
        (a, b),
        (Kind::Text, Kind::Text)
            | (Kind::Num, Kind::Num)
            | (Kind::Time, Kind::Time)
            | (Kind::Str, Kind::Str)
    )
}

/// The kind that all of these are, or a text.
#[verus_verify]
fn one_kind(kinds: &[Kind]) -> Kind {
    if kinds.is_empty() {
        return Kind::Text;
    }
    let first = kinds[0];
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= kinds@.len(),
        decreases kinds@.len() - i,
    ))]
    while i < kinds.len() {
        if !same_kind(kinds[i], first) {
            return Kind::Text;
        }
        i += 1;
    }
    first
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
    let (Some(other), Some(one)) = (tables.pop(), tables.pop()) else {
        proof! { assert(false); }
        return Err(tables);
    };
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
        // The rows, of a table none of whose times has to be made seconds.
        forall|i: int, me: Lowering, may: spec_fn(Ground, Flow) -> bool|
            #![trigger flows(me, tables@[i], may), r@[i]]
            0 <= i < r@.len() && flows(me, tables@[i], may) && none_counted(said_once(tables@), i)
                ==> flows(me, r@[i], retimed(cols_of(tables@[i]), cols_of(r@[i]), may)),
)]
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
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
            forall|k: int, me: Lowering, may: spec_fn(Ground, Flow) -> bool|
                #![trigger flows(me, given[k], may), tables@[k]]
                0 <= k < i && flows(me, given[k], may)
                    ==> flows(me, tables@[k], retimed(cols_of(given[k]), cols_of(tables@[k]), may)),
        decreases n - i,
    ))]
    while i < n {
        proof_decl! { let ghost before = tables@; }
        let mut table = tables.remove(i);
        proof! {
            lemma_time_names();
            assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(me, given[i as int], may)
                implies flows(me, table, retimed(cols_of(given[i as int]), cols_of(table), may)) by {
                lemma_as_it_is(me, table, may);
            }
        }
        if !own_time && matches!(table.clock, Clock::Own) {
            let time = table.read("_time");
            proof_decl! { let ghost (was, says) = (table, time); }
            table = put(table, "_time", time, Column::one(Kind::Time));
            proof! {
                assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(me, given[i as int], may)
                    implies flows(me, table, retimed(cols_of(given[i as int]), cols_of(table), may)) by {
                    lemma_timed_put(me, was, table, cols_of(given[i as int]), may, "_time"@, "$time"@, says);
                }
            }
        }
        if !arrival && table.is_arrival("_indextime") {
            let time = table.read("_indextime");
            proof_decl! { let ghost (was, says) = (table, time); }
            table = put(table, "_indextime", time, Column::one(Kind::Time));
            proof! {
                assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(me, given[i as int], may)
                    implies flows(me, table, retimed(cols_of(given[i as int]), cols_of(table), may)) by {
                    lemma_timed_put(me, was, table, cols_of(given[i as int]), may, "_indextime"@, "$arrived"@, says);
                }
            }
        }
        proof! { assert(cols_of(table) == once[i as int]); }
        tables.insert(i, table);
        i += 1;
    }
    let mut i = 0;
    proof_decl! { let ghost middle = tables@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            tables@.len() == n == once.len() == middle.len(),
            forall|k: int| 0 <= k < n && (i <= k || none_counted(once, k)) ==> #[trigger] tables@[k] == middle[k],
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
        proof! {
            if none_counted(once, i as int) && counted@.len() > 0 {
                assert(texts_of(counted@)[0] == counted@[0]@);
                assert(texts_of(counted@).contains(counted@[0]@));
                assert(is_counted(once, i as int, counted@[0]@));
            }
        }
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
                none_counted(once, i as int) ==> counted@.len() == 0 && table == middle[i as int],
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
        assert forall|k: int, me: Lowering, may: spec_fn(Ground, Flow) -> bool|
            #![trigger flows(me, given[k], may), tables@[k]]
            0 <= k < n && flows(me, given[k], may) && none_counted(once, k)
                implies flows(me, tables@[k], retimed(cols_of(given[k]), cols_of(tables@[k]), may)) by {
            assert(tables@[k] == middle[k]);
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

/// Whether every column of a table is known by name, but for some that begin with `_`.
pub(super) open spec fn is_listed(table: Table) -> bool {
    table.closed || table.listed is Some
}

/// Whether that is so of each.
pub(super) open spec fn all_are_listed(tables: Seq<Table>) -> bool {
    forall|i: int| 0 <= i < tables.len() ==> is_listed(#[trigger] tables[i])
}

/// Whether `union` takes the tables as they are: all are closed, or one is not known.
pub(super) open spec fn left_as_are(tables: Seq<Table>) -> bool {
    !all_are_listed(tables) || forall|i: int|
        0 <= i < tables.len() ==> (#[trigger] tables[i]).closed
}

/// Whether no time of one table is to be its seconds.
pub(super) open spec fn none_counted(all: Seq<Layout>, at: int) -> bool {
    forall|name: Text| !#[trigger] is_counted(all, at, name)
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

// ---- The rows of a table whose times are made columns
/// The tables with the columns `to` whose rows have the fields of the rows of one that is allowed,
/// with the columns `from`.
pub(super) open spec fn retimed(
    from: Layout,
    to: Layout,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        f.cols == to && exists|was: Flow| #[trigger]
            may(g, was) && was.cols == from && same_rows_as(from, was.rows, to, f.rows)
}

/// Whether the rows of two tables have the same fields, one by one.
pub(super) open spec fn same_rows_as(
    from: Layout,
    was: Seq<Record>,
    to: Layout,
    rows: Seq<Record>,
) -> bool {
    rows.len() == was.len() && forall|j: int|
        0 <= j < rows.len() ==> same_fields(from, was[j], to, #[trigger] rows[j])
}

/// A table is its own, its times not yet made columns.
proof fn lemma_as_it_is(me: Lowering, table: Table, may: spec_fn(Ground, Flow) -> bool)
    requires
        flows(me, table, may),
    ensures
        flows(me, table, retimed(cols_of(table), cols_of(table), may)),
{
    let cols = cols_of(table);
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols && rows_in(g, me.whole(), f) implies retimed(cols, cols, may)(
        g,
        f,
    ) by {
        assert(same_rows_as(cols, f.rows, cols, f.rows));
    }
    lemma_wider_flow(me, table, may, retimed(cols, cols, may));
}

/// A row without the columns of the two times.
spec fn untimed(row: Record) -> Record {
    row.filter(|c: (Text, Value)| c.0 != "_time"@ && c.0 != "_indextime"@)
}

/// What is shown of a row without its times is what is shown of it, without them.
proof fn lemma_shown_untimed(row: Record)
    ensures
        shown(row).filter(
            |c: (Text, Value)| !seq![column_of("_time"@), column_of("_indextime"@)].contains(c.0),
        ) == shown(untimed(row)),
    decreases row.len(),
{
    lemma_time_names();
    let clocks = seq![column_of("_time"@), column_of("_indextime"@)];
    let p = |c: (Text, Value)| !clocks.contains(c.0);
    let q = |c: (Text, Value)| c.0 != "_time"@ && c.0 != "_indextime"@;
    let seen = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    let said = |c: (Text, Value)| (c.0, one(c.1));
    reveal(Seq::filter);
    if row.len() > 0 {
        let (rest, last) = (row.drop_last(), row.last());
        lemma_shown_untimed(rest);
        assert(clocks[0] == "_time"@ && clocks[1] == "_indextime"@);
        assert(p((last.0, one(last.1))) == q(last));
        assert(row =~= rest.push(last));
        lemma_filter_push(rest, last, seen);
        lemma_filter_push(rest, last, q);
        if q(last) {
            lemma_filter_push(untimed(rest), last, seen);
        }
        if seen(last) {
            assert(shown(row) =~= shown(rest).push(said(last)));
            lemma_filter_push(shown(rest), said(last), p);
            if q(last) {
                assert(shown(untimed(row)) =~= shown(untimed(rest)).push(said(last)));
            } else {
                assert(untimed(row) =~= untimed(rest));
            }
        } else {
            assert(shown(row) =~= shown(rest));
            if q(last) {
                assert(shown(untimed(row)) =~= shown(untimed(rest)));
            } else {
                assert(untimed(row) =~= untimed(rest));
            }
        }
    } else {
        assert(shown(row).filter(p) =~= shown(untimed(row)));
    }
}

proof fn lemma_filter_push<A>(of: Seq<A>, more: A, keep: spec_fn(A) -> bool)
    ensures
        of.push(more).filter(keep) == if keep(more) {
            of.filter(keep).push(more)
        } else {
            of.filter(keep)
        },
{
    reveal(Seq::filter);
    assert(of.push(more).drop_last() =~= of);
}

/// A time that is the event's own made a column leaves each row its fields.
proof fn lemma_timed_row(
    from: Layout,
    orig: Record,
    was: Record,
    mid: Layout,
    row: Record,
    after: Record,
    name: Text,
    place: Text,
)
    requires
        same_fields(from, orig, mid, was),
        is_plain_row(was),
        is_plain_row(row),
        is_plain_row(after),
        row_alike(was, row),
        name == "_time"@ && place == "$time"@ || name == "_indextime"@ && place == "$arrived"@,
        mid.elements == Map::<Text, Text>::empty(),
        place_of(mid, name) == place,
        row_alike(after, lines::put(row, column_of(name), one(cell(row, place)))),
    ensures
        same_fields(from, orig, set_layout(mid, name, one_of(Kind::Time)), after),
{
    let to = set_layout(mid, name, one_of(Kind::Time));
    let v = one(cell(row, place));
    lemma_time_names();
    lemma_reads_itself(row, place);
    lemma_put_cells(row, column_of(name), v);
    let put = lines::put(row, column_of(name), v);
    assert forall|n: Text| is_read(n) && n != name implies #[trigger] cell(after, n) == cell(
        was,
        n,
    ) by {
        assert(cell(after, n) == cell(put, n));
    }
    let (a, b) = (untimed(after), untimed(was));
    let q = |c: (Text, Value)| c.0 != "_time"@ && c.0 != "_indextime"@;
    lemma_left_row(after, q);
    lemma_left_row(was, q);
    assert forall|n: Text| !own(n) implies #[trigger] cell(a, n) == cell(b, n) by {
        lemma_left_row(after, q);
        lemma_left_row(was, q);
        assert(is_read(n));
    }
    lemma_same_visible(a, b);
    lemma_shown_untimed(after);
    lemma_shown_untimed(was);
    assert(shown(a) == shown(b));
    assert(is_read(name));
    assert(cell(after, name) == v);
    lemma_one_twice(cell(row, place));
    assert(is_read(place));
    assert(place_of(to, name) == name);
    lemma_reads_itself(after, name);
    lemma_reads_itself(was, place);
    assert(at(after, name) == one(v));
    assert(at(after, name) == at(was, place));
    assert forall|m: Text| m != name && (m == "_time"@ || m == "_indextime"@) implies at(
        after,
        #[trigger] place_of(to, m),
    ) == at(was, place_of(mid, m)) by {
        assert(place_of(to, m) == place_of(mid, m));
        let there = place_of(mid, m);
        assert(is_read(there) && there != name);
        lemma_reads_itself(after, there);
        lemma_reads_itself(was, there);
    }
}

/// One time that is the event's own made a column.
#[verifier::spinoff_prover]
proof fn lemma_timed_put(
    me: Lowering,
    from: Table,
    to: Table,
    orig: Layout,
    may: spec_fn(Ground, Flow) -> bool,
    name: Text,
    place: Text,
    term: Term,
)
    requires
        flows(me, from, retimed(orig, cols_of(from), may)),
        exists|pin: Table| #[trigger] put_from(from, pin, name, term, one_of(Kind::Time), to),
        reads(term, place),
        name == "_time"@ && place == "$time"@ && from.clock is Own || name == "_indextime"@ && place
            == "$arrived"@ && is_arrival(cols_of(from), name),
    ensures
        flows(me, to, retimed(orig, cols_of(to), may)),
        cols_of(to) == set_layout(cols_of(from), name, one_of(Kind::Time)),
{
    let (of, mid, column) = (me.whole(), cols_of(from), one_of(Kind::Time));
    let some = retimed(orig, mid, may);
    let value = |g: Ground, row: Record| one(cell(row, place));
    lemma_time_names();
    assert(is_read(place));
    let pin = choose|pin: Table| #[trigger] put_from(from, pin, name, term, column, to);
    assert(cols_of(to) == set_layout(mid, name, column));
    assert forall|g: Ground, a: Record, b: Record| row_alike(a, b) implies #[trigger] value(g, a)
        == #[trigger] value(g, b) by {
        assert(cell(a, place) == cell(b, place));
    }
    assert forall|w: World, here: Scope|
        has_plans(w, names(me)) && is_row(ground(w), of, mid, here.row) && is_among(
            loosely(some),
            ground(w),
            mid,
            here.row,
        ) implies #[trigger] worth(w, term, here, value(ground(w), here.row)) by {
        lemma_reads_itself(here.row, place);
        assert(worth(w, term, here, one(column_at(Value::Map(here.row), place))));
    }
    assert forall|g: Ground, row: Record| is_given(me, from, loosely(some), g, row) implies is_held(
        column,
        one(#[trigger] value(g, row)),
    ) by {
        lemma_reads_itself(row, place);
        lemma_one_twice(cell(row, place));
        let on = on_row(asks_of(g, of), mid, row);
        assert(laid_out(on) && fields_as_splunk(on));
        assert(meaning::read(on, place) == one(cell(row, place)));
        assert(meaning::field(on, name) == meaning::read(on, place));
        assert(as_splunk_holds(meaning::field(on, name)));
    }
    lemma_put_flow(me, from, to, name, term, column, value, some);
    let more = retimed(orig, cols_of(to), may);
    let done = written(loosely(some), name, column, value);
    assert forall|g: Ground, f: Flow| #[trigger]
        done(g, f) && f.cols == cols_of(to) && rows_in(g, of, f) implies more(g, f) by {
        let was0 = choose|was: Flow| #[trigger]
            loosely(some)(g, was) && f.cols == set_layout(was.cols, name, column) && f.rows.len()
                == was.rows.len() && forall|i: int|
                0 <= i < f.rows.len() ==> row_alike(
                    #[trigger] f.rows[i],
                    lines::put(was.rows[i], column_of(name), value(g, was.rows[i])),
                );
        let was1 = choose|was: Flow| #[trigger] some(g, was) && flow_alike(was0, was);
        let first = choose|was: Flow| #[trigger]
            may(g, was) && was.cols == orig && same_rows_as(orig, was.rows, mid, was1.rows);
        assert forall|j: int| 0 <= j < f.rows.len() implies same_fields(
            orig,
            first.rows[j],
            cols_of(to),
            #[trigger] f.rows[j],
        ) by {
            assert(row_alike(was0.rows[j], was1.rows[j]));
            assert(is_row(g, of, f.cols, f.rows[j]));
            assert(same_fields(orig, first.rows[j], mid, was1.rows[j]));
            lemma_timed_row(
                orig,
                first.rows[j],
                was1.rows[j],
                mid,
                was0.rows[j],
                f.rows[j],
                name,
                place,
            );
        }
        assert(same_rows_as(orig, first.rows, cols_of(to), f.rows));
    }
    lemma_wider_flow(me, to, done, more);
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
