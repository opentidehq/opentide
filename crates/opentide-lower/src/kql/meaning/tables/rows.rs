//! Rows of a table of KQL, apart from what any stage makes of them: which rows
//! are one to KQL, every order of them, a stage that goes row by row, what a box
//! gives, and the columns of a row.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, kept_as};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Event, Fate, Stop, Tuple, each_row, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{reply, said_of_all, said_of_one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::event_row;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, own, with};
use vstd::prelude::*;

verus! {

/// The rows a table may have: each outcome that KQL may give, in each order it
/// may give them.
pub(in crate::kql) type Rows = spec_fn(Fate<Seq<Record>>) -> bool;

// ------------------------------------------------------------------ rows that are one
/// Whether KQL can read a column of this name, where a table stores its
/// columns so: every name but the module's own, and those its columns are
/// stored as (`TimeGenerated` as `$time`).
pub(in crate::kql) open spec fn shows(stored: Map<Text, Text>, name: Text) -> bool {
    !own(name) || exists|k: Text|
        #![trigger stored[k]]
        stored.dom().contains(k) && stored[k] == name
}

/// Whether two rows are one to KQL: each column it can read reads alike. "A
/// column that a row lacks reads as `missing`", so a null and no column are
/// one.
pub(in crate::kql) open spec fn alike(stored: Map<Text, Text>, a: Record, b: Record) -> bool {
    forall|name: Text|
        #![trigger column(Value::Map(a), name)]
        #![trigger column(Value::Map(b), name)]
        shows(stored, name) ==> column(Value::Map(a), name) == column(Value::Map(b), name)
}

/// The same of rows, one by one in their order.
pub(in crate::kql) open spec fn alike_rows(
    stored: Map<Text, Text>,
    a: Seq<Record>,
    b: Seq<Record>,
) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> alike(stored, #[trigger] a[i], b[i])
}

/// Whether an outcome is one of `may`'s, as KQL tells rows apart.
pub(in crate::kql) open spec fn read_as(
    stored: Map<Text, Text>,
    may: Rows,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    may(g) && match (g, f) {
        (Err(stop), _) => f == Err::<Seq<Record>, Stop>(stop),
        (Ok(a), Ok(b)) => alike_rows(stored, a, b),
        (Ok(_), Err(_)) => false,
    }
}

/// The outcomes of `may`, and every one that KQL can't tell from one of them.
pub(in crate::kql) open spec fn as_read(stored: Map<Text, Text>, may: Rows) -> Rows {
    |f: Fate<Seq<Record>>| exists|g: Fate<Seq<Record>>| #[trigger] read_as(stored, may, g, f)
}

// ------------------------------------------------------------------ orders
/// This one outcome.
pub(in crate::kql) open spec fn exactly(rows: Fate<Seq<Record>>) -> Rows {
    |f: Fate<Seq<Record>>| f == rows
}

/// Every outcome. Only where Kusto refuses the query, as its comment says.
pub(in crate::kql) open spec fn refused() -> Rows {
    |f: Fate<Seq<Record>>| true
}

/// The rows in an order: the row with each number, in turn.
pub(in crate::kql) open spec fn in_order_of(rows: Seq<Record>, order: Seq<int>) -> Seq<Record> {
    order.map_values(|i: int| rows[i])
}

/// Whether the rows of a table may come in any order: "rows have no order" before a `sort`.
pub(in crate::kql) open spec fn any_order(t: Tabled) -> bool {
    forall|rows: Seq<Record>, order: Seq<int>|
        #![trigger in_order_of(rows, order)]
        (t.may)(Ok(rows)) && is_order(order, rows.len()) ==> (t.may)(Ok(in_order_of(rows, order)))
}

/// Whether an engine may read the rows of a table in whatever order: no `sort` put them in one, or
/// they are as likely in any other.
pub(in crate::kql) open spec fn reads_freely(t: Tabled) -> bool {
    !t.sorted || any_order(t)
}

/// Whether `f` is an outcome of `may` in some order.
pub(in crate::kql) open spec fn reorders(
    may: Rows,
    g: Fate<Seq<Record>>,
    order: Seq<int>,
    f: Fate<Seq<Record>>,
) -> bool {
    may(g) && match g {
        Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
        Ok(rows) => is_order(order, rows.len()) && f == Ok::<Seq<Record>, Stop>(
            in_order_of(rows, order),
        ),
    }
}

/// "Rows have no order" but from `sort` and `top`: the outcomes of `may`, in
/// every order.
pub(in crate::kql) open spec fn in_any_order(may: Rows) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|g: Fate<Seq<Record>>, order: Seq<int>| #[trigger] reorders(may, g, order, f)
}

/// What a stage makes of each outcome of the rows before it; a stop stays.
pub(in crate::kql) open spec fn then(before: Rows, step: spec_fn(Seq<Record>) -> Rows) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|g: Fate<Seq<Record>>| #[trigger]
            before(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => step(rows)(f),
            }
}

/// Whether `pick` gives, for each of `n` rows, rows that `one` allows, and `f`
/// is all of them in turn.
pub(in crate::kql) open spec fn picks(
    n: nat,
    one: spec_fn(int, Fate<Seq<Record>>) -> bool,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    &&& forall|i: int| 0 <= i < n ==> one(i, #[trigger] pick(i))
    &&& f == each_row(n, pick)
}

/// A stage that goes row by row: what each of `n` rows gives, which `one` says,
/// in turn. A row that stops with [`Stop::Row`] goes, and a stop of the run
/// stops all ([`each_row`]).
pub(in crate::kql) open spec fn row_by_row(
    n: nat,
    one: spec_fn(int, Fate<Seq<Record>>) -> bool,
) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger] picks(n, one, pick, f)
}

/// What a value of one row gives: the row it makes, or its stop.
pub(in crate::kql) open spec fn made_row(v: Fate<Value>, make: spec_fn(Value) -> Record) -> Fate<
    Seq<Record>,
> {
    match v {
        Ok(v) => Ok(seq![make(v)]),
        Err(stop) => Err(stop),
    }
}

// ------------------------------------------------------------------ boxes
/// The rows of a box's answer.
pub(in crate::kql) open spec fn rows_of(t: Fate<Seq<Tuple>>) -> Fate<Seq<Record>> {
    match t {
        Ok(t) => Ok(t.map_values(|one: Tuple| one.row)),
        Err(stop) => Err(stop),
    }
}

/// Whether a box of this name, asked of tables of these rows, answers `f`.
pub(in crate::kql) open spec fn box_gives(
    q: Asked,
    name: Text,
    inputs: Seq<Seq<Record>>,
    ask: Ask,
    names: Option<Seq<Text>>,
    f: Fate<Seq<Record>>,
) -> bool {
    &&& ask.call.name == name
    &&& ask.inputs.len() == inputs.len()
    &&& forall|i: int|
        0 <= i < inputs.len() ==> (#[trigger] ask.inputs[i]).map_values(|one: Tuple| one.row)
            == inputs[i]
    &&& f == rows_of(said_of_all(reply(q.env, ask), names, ask.inputs))
}

/// What a box of this name gives, asked of these tables: whatever the
/// environment answers for it. A module has one where no page says what the
/// form gives; it is never taken for an answer of KQL's.
pub(in crate::kql) open spec fn boxed(q: Asked, name: Text, inputs: Seq<Seq<Record>>) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|ask: Ask, names: Option<Seq<Text>>| #[trigger]
            box_gives(q, name, inputs, ask, names, f)
}

/// Whether a box of this name, asked of one row, answers `g`.
pub(in crate::kql) open spec fn box_of_row(
    q: Asked,
    name: Text,
    row: Record,
    ask: Ask,
    names: Option<Seq<Text>>,
    behind: Set<Text>,
    g: Fate<Seq<Record>>,
) -> bool {
    &&& ask.call.name == name
    &&& g == rows_of(said_of_one(reply(q.env, ask), false, names, Tuple { row, behind }))
}

/// What a box of this name gives of each row, with more columns: whatever the
/// environment answers for it, row by row.
pub(in crate::kql) open spec fn boxed_each(q: Asked, name: Text, before: Seq<Record>) -> Rows {
    row_by_row(before.len(), boxed_at(q, name, before))
}

/// Whether `g` is what a box of this name gives of the row with this number.
pub(in crate::kql) open spec fn boxed_at(q: Asked, name: Text, before: Seq<Record>) -> spec_fn(
    int,
    Fate<Seq<Record>>,
) -> bool {
    |i: int, g: Fate<Seq<Record>>|
        exists|ask: Ask, names: Option<Seq<Text>>, behind: Set<Text>| #[trigger]
            box_of_row(q, name, before[i], ask, names, behind, g)
}

/// A table whose rows only a box of this name can say, of these tables: no
/// column is known of it.
pub(in crate::kql) open spec fn boxed_table(
    q: Asked,
    name: Text,
    inputs: Seq<Seq<Record>>,
) -> Tabled {
    Tabled {
        columns: Seq::empty(),
        open: true,
        stored: Map::empty(),
        may: boxed(q, name, inputs),
        given: q.given,
        untold: false,
        sorted: false,
    }
}

/// The same with these rows.
pub(in crate::kql) open spec fn with_rows(t: Tabled, may: Rows) -> Tabled {
    Tabled { may, ..t }
}

/// The table as it is, with every outcome: where Kusto refuses the query.
pub(in crate::kql) open spec fn refused_table(t: Tabled) -> Tabled {
    with_rows(t, refused())
}

// ------------------------------------------------------------------ events
/// The rows of the events of a table: "its fields, and four columns of the
/// module's own".
pub(in crate::kql) open spec fn events_of(events: Seq<Event>, name: Text) -> Seq<Record> {
    events.filter(|v: Event| v.source == name).map_values(|v: Event| event_row(v))
}

// ------------------------------------------------------------------ columns
/// The columns with one more, or another type for one of the name: it keeps
/// its place.
pub(in crate::kql) open spec fn set_column(columns: Seq<(Text, Type)>, name: Text, ty: Type) -> Seq<
    (Text, Type),
> {
    if exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name {
        columns.map_values(
            |c: (Text, Type)|
                if c.0 == name {
                    (name, ty)
                } else {
                    c
                },
        )
    } else {
        columns.push((name, ty))
    }
}

/// Whether some columns have this name.
pub(in crate::kql) open spec fn has_column(columns: Seq<(Text, Type)>, name: Text) -> bool {
    exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name
}

/// A row with a column set: a null is no column.
pub(in crate::kql) open spec fn set_value(
    stored: Map<Text, Text>,
    row: Record,
    name: Text,
    v: Value,
) -> Record {
    with(row, kept_as(stored, name), v)
}

/// A row of the columns with these names alone, each as `row` has it.
pub(in crate::kql) open spec fn only_columns(
    stored: Map<Text, Text>,
    row: Record,
    names: Seq<Text>,
) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        Seq::empty()
    } else {
        let name = kept_as(stored, names.last());
        with(only_columns(stored, row, names.drop_last()), name, column(Value::Map(row), name))
    }
}

/// The names of some columns.
pub(in crate::kql) open spec fn names_of(columns: Seq<(Text, Type)>) -> Seq<Text> {
    columns.map_values(|c: (Text, Type)| c.0)
}

/// The text of a whole number from 0, as KQL writes it in a name.
pub(in crate::kql) open spec fn number_text(n: nat) -> Text {
    opentide_core::duration::decimal_text(n)
}

} // verus!
