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
use super::flows::{cols_of, flows};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Flow;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, is_arrival};
use super::pins::put;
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

/// The tables with their times said in one way.
// unproved(pending #5244)
fn alike(tables: Vec<Table>) -> Vec<Table> {
    // Rows with the event's own time beside rows with a column of that name have the column
    // alone, and so with the time of indexing.
    let own_time = tables.iter().all(|t| t.clock == Clock::Own);
    let arrival = keep_arrival(&tables);
    let mut tables: Vec<Table> = tables
        .into_iter()
        .map(|mut table| {
            if !own_time && table.clock == Clock::Own {
                let time = table.read("_time");
                table = put(table, "_time", time, Column::one(Kind::Time));
            }
            if !arrival && table.is_arrival("_indextime") {
                let time = table.read("_indextime");
                table = put(table, "_indextime", time, Column::one(Kind::Time));
            }
            table
        })
        .collect();
    for i in 0..tables.len() {
        let counted: Vec<String> = tables[i]
            .columns
            .names()
            .iter()
            .filter(|name| is_time(&tables[i], name) && tables.iter().any(|t| has_other(t, name)))
            .cloned()
            .collect();
        for name in counted {
            let evaluated = tables[i].column(&name).evaluated;
            let column = Column {
                evaluated,
                ..Column::one(Kind::Num)
            };
            let table = std::mem::replace(&mut tables[i], Table::nothing());
            let count = seconds(table.read(&name));
            tables[i] = put(table, &name, count, column);
        }
    }
    tables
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

} // verus!
