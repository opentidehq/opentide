//! What a pipeline of KQL gives, apart from its lowering: Microsoft's
//! pages of each operator (learn.microsoft.com/kusto/query/<operator>-operator),
//! the profile's answers (`data/catalogs/kql/mir/profile.toml`) and the measured
//! cases (`tests/cases/kql.json`) as definitions.
//!
//! A pipeline begins with a table, and each stage takes the rows of the one
//! before it and says which rows may come of them ([`step`]). A table is its
//! columns, as far as they are known, and its rows in each order KQL may give
//! them ([`Tabled`]). "Rows have no order but from `sort` and `top`": a table of
//! the workspace, a `union`, a `join`, a `summarize` and a `distinct` give
//! theirs in every order, and the stages that go row by row keep the order they
//! are given, as Microsoft's page of `serialize` says of them. Two rows are one
//! where every column KQL can read reads alike ([`rows::alike`]).
//!
//! What an expression means is `meaning`'s, which asks this of `toscalar`, of
//! `in (T)` and of a name of rows: the two are one recursion over the tree.
//!
//! Where no page or measured case says what a form gives, its rows are a box of
//! that place ([`rows::boxed`]): what the environment answers, and never an
//! answer of KQL's. Every outcome is allowed only where Kusto refuses the query,
//! and the comment there says how that is known.
//!
//! # Known differences
//!
//! - Two `union`s with no stage between them are one to Kusto, which then names a
//!   column of several types by the names before both. Here the second has the
//!   names that the first gave ([`joined::unioned`]).
//! - `materialize` and `as`: "the rows … can be referenced multiple times
//!   without recalculation". Here each reference asks the pipeline again, so two
//!   may read other rows where the engine picks them (`sample`, `take` of no
//!   order). Every outcome of Kusto's is allowed, and more.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::tree::{
    Argument, Body, Call, Does, Expr, Function, Gives, Item, Name, Of, Primary, Query, Says,
    Search, Source, Stage, Stands, Tabular,
};
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::values::{as_written, converted, real_of};
#[cfg(verus_keep_ghost)]
use super::{
    Asked, Bound, Tabled, constant, found, kept, kept_as, outside, table_named, test, type_of,
    value,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::May;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::Comes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Event, Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, fits_name, point, stored as stored_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, one, over, with};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod checks;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod expanded;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod finds;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod grouped;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod joined;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod keyed;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod named;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod parsed;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod rows;
#[cfg(verus_keep_ghost)]
pub(in crate::kql) mod shapes;

#[cfg(verus_keep_ghost)]
use finds::{own_table, searched_name, tag_first};
#[cfg(verus_keep_ghost)]
use named::{fresh, gives_many, made_names, made_rows, name_by, refuses_items};
#[cfg(verus_keep_ghost)]
use rows::{
    Rows, as_read, boxed, boxed_each, boxed_table, events_of, exactly, has_column, in_any_order,
    made_row, names_of, number_text, only_columns, refused, refused_table, row_by_row, set_column,
    set_value, then, with_rows,
};

verus! {

// ------------------------------------------------------------------ a row
/// What an expression of a stage is asked of, at a row of the rows before it.
pub(in crate::kql) open spec fn on_row(q: Asked, t: Tabled, row: Record) -> Asked {
    Asked {
        row,
        columns: t.columns,
        open: t.open,
        stored: t.stored,
        given: t.given,
        sides: Map::empty(),
        around: None,
        group: None,
        ..q
    }
}

/// The same with the rows around it, which a function that reads other rows
/// (`prev`, `row_number`) reads, in the order they come.
pub(in crate::kql) open spec fn at_row(q: Asked, t: Tabled, rows: Seq<Record>, i: int) -> Asked {
    Asked { around: Some((rows, i)), ..on_row(q, t, rows[i]) }
}

/// What a stage is asked of: what the stages before it gave names to.
pub(in crate::kql) open spec fn after(q: Asked, t: Tabled) -> Asked {
    Asked { given: t.given, ..outside(q) }
}

/// Whether a test of a row keeps it: "`where` drops what is not true".
pub(in crate::kql) open spec fn kept_row(may: May, row: Record, g: Fate<Seq<Record>>) -> bool {
    exists|t: Fate<Truth>| #[trigger]
        may(t) && g == match t {
            Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![row]),
            Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
        }
}

/// Whether `g` is what `where` keeps of the row with this number.
pub(in crate::kql) open spec fn where_at(
    q: Asked,
    t: Tabled,
    e: Expr,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases e, 3nat,
{
    |i: int, g: Fate<Seq<Record>>| kept_row(test(at_row(q, t, rows, i), e), rows[i], g)
}

/// What `where` makes of rows: those the test is true of, in their order.
pub(in crate::kql) open spec fn where_rows(q: Asked, t: Tabled, e: Expr) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases e, 4nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), where_at(q, t, e, rows))
}

/// A whole number that the query writes for a stage, with no row: its value.
pub(in crate::kql) open spec fn count_of(q: Asked, e: Option<Expr>) -> Option<int> {
    match e {
        Some(e) => match constant(q, e) {
            Some(Value::Int(n)) => Some(n),
            _ => None,
        },
        None => None,
    }
}

// ------------------------------------------------------------------ the pipeline
/// What a pipeline gives.
pub(in crate::kql) open spec fn tabled(q: Asked, t: Tabular) -> Tabled
    decreases t, 1nat, 0nat,
{
    staged(q, t, t.stages@.len())
}

/// What its table and its first `n` stages give.
pub(in crate::kql) open spec fn staged(q: Asked, t: Tabular, n: nat) -> Tabled
    decreases t, 0nat, n,
{
    // The columns are those of `shapes`, which asks nothing of rows.
    if 0 < n <= t.stages@.len() {
        let before = staged(q, t, (n - 1) as nat);
        let stage = t.stages@[n - 1];
        let made = if stage.is is Search {
            // What `$table` is, only the pipeline says.
            finds::searched(q, before, stage, searched_name(t, (n - 1) as nat))
        } else {
            step(q, before, stage)
        };
        let shape = shapes::shape_staged(q, t, n);
        Tabled {
            columns: shape.columns,
            open: shape.open,
            stored: shape.stored,
            beside: None,
            ..made
        }
    } else {
        let made = source(q, *t.source);
        let shape = shapes::shape_source(q, *t.source);
        Tabled {
            columns: shape.columns,
            open: shape.open,
            stored: shape.stored,
            beside: None,
            ..made
        }
    }
}

/// What a query gives: the rows of its last statement, its `let`s bound where
/// its names are, of the events the run sees.
pub(in crate::kql) open spec fn query(q: Asked, of: Query) -> Rows {
    tabled(q, of.body).may
}

// ------------------------------------------------------------------ the tables a pipeline begins with
/// A column of a table as an event's row gives it: its name, the row's column that
/// has its value, and whether it is a text.
pub(in crate::kql) ghost struct Kept {
    /// Its name.
    pub(in crate::kql) name: Text,
    /// The column of the event's row.
    pub(in crate::kql) of: Text,
    /// Whether it is a `string`.
    pub(in crate::kql) is_text: bool,
}

/// The value that such a column has: "a `string` is never null", so an absent text
/// is "".
pub(in crate::kql) open spec fn kept_value(k: Kept, row: Record) -> Value {
    let held = one(column(Value::Map(row), k.of));
    if k.is_text && held is Missing {
        Value::Str(Seq::empty())
    } else {
        held
    }
}

/// The name that a table has the time of its events under: "`Timestamp`" in
/// advanced hunting, where the table has it, else "`TimeGenerated`".
pub(in crate::kql) open spec fn clock_name(q: Asked, columns: Seq<(Text, Type)>) -> Text {
    if q.fields.dom().contains("Timestamp"@) && has_column(columns, "Timestamp"@) {
        "Timestamp"@
    } else {
        "TimeGenerated"@
    }
}

/// The module's own column that a table has under this name, where it has it and
/// the query names it.
pub(in crate::kql) open spec fn own_kept(q: Asked, columns: Seq<(Text, Type)>, name: Text) -> Seq<
    Kept,
> {
    if q.names.contains(name) && has_column(columns, name) && q.fields.dom().contains(name) {
        seq![Kept { name, of: q.fields[name], is_text: false }]
    } else {
        Seq::empty()
    }
}

/// The texts among the first `n` columns that the query names. `Type` is the name
/// of the table, which each event has.
pub(in crate::kql) open spec fn texts_kept(q: Asked, columns: Seq<(Text, Type)>, n: nat) -> Seq<
    Kept,
>
    decreases n,
{
    if 0 < n <= columns.len() {
        let before = texts_kept(q, columns, (n - 1) as nat);
        let (name, ty) = columns[n - 1];
        if ty == Type::Str && q.names.contains(name) && name != "Type"@ {
            before.push(Kept { name, of: name, is_text: true })
        } else {
            before
        }
    } else {
        Seq::empty()
    }
}

/// The columns that KQL has otherwise than the event: the time and the table's name
/// under KQL's names, and the texts.
pub(in crate::kql) open spec fn all_kept(q: Asked, columns: Seq<(Text, Type)>) -> Seq<Kept> {
    own_kept(q, columns, clock_name(q, columns)) + own_kept(q, columns, "Type"@) + texts_kept(
        q,
        columns,
        columns.len(),
    )
}

/// The row of an event as KQL has it. Of a column that the query does not name,
/// nobody can tell what it holds, so it is as the event has it.
pub(in crate::kql) open spec fn as_kql_has(kept: Seq<Kept>, row: Record) -> Record {
    over(row, Seq::new(kept.len(), |k: int| (kept[k].name, kept_value(kept[k], row))))
}

/// The type that the name of a custom table's column says: "the service adds a
/// suffix to the name": `_s` a string, `_d` a double, `_b` a Boolean, `_t` a
/// date and time, `_g` a GUID.
pub(in crate::kql) open spec fn suffix_type(name: Text) -> Type {
    if name.len() < 2 || name[name.len() - 2] != '_' {
        Type::Unknown
    } else if name.last() == 's' {
        Type::Str
    } else if name.last() == 'd' {
        Type::Real
    } else if name.last() == 'b' {
        Type::Bool
    } else if name.last() == 't' {
        Type::Time
    } else if name.last() == 'g' {
        Type::Guid
    } else {
        Type::Unknown
    }
}

/// Columns with one that each table has, where the query names it.
pub(in crate::kql) open spec fn with_own(
    q: Asked,
    columns: Seq<(Text, Type)>,
    name: Text,
    ty: Type,
) -> Seq<(Text, Type)> {
    if q.names.contains(name) && !has_column(columns, name) {
        columns.push((name, ty))
    } else {
        columns
    }
}

/// The same with each of the first `n` names of the query that says its type
/// and is none of them.
pub(in crate::kql) open spec fn with_suffixed(
    spelled: Seq<Text>,
    columns: Seq<(Text, Type)>,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= spelled.len() {
        let before = with_suffixed(spelled, columns, (n - 1) as nat);
        let name = spelled[n - 1];
        if suffix_type(name) != Type::Unknown && !has_column(columns, name) {
            before.push((name, suffix_type(name)))
        } else {
            before
        }
    } else {
        columns
    }
}

/// What is known of the columns of a table that the catalogue does not know in
/// full, `listed` being those it has.
pub(in crate::kql) open spec fn part_columns(q: Asked, listed: Seq<(Text, Type)>) -> Seq<
    (Text, Type),
> {
    let timed = with_own(q, listed, clock_name(q, listed), Type::Time);
    let own = with_own(q, timed, "Type"@, Type::Str);
    with_suffixed(q.spelled, own, q.spelled.len())
}

/// The columns that are known of a table of the workspace.
pub(in crate::kql) open spec fn workspace_columns(q: Asked, name: Text) -> Option<
    Seq<(Text, Type)>,
> {
    match (q.catalog)(name) {
        Some(columns) => Some(columns),
        None => match (q.listed)(name) {
            Some(listed) => Some(part_columns(q, listed)),
            None => None,
        },
    }
}

/// A table of the workspace: the events whose source has its name, in every
/// order. The catalogue says its columns; a table that it does not know in full
/// may have others. Of a name that is no one table none is known.
pub(in crate::kql) open spec fn workspace(q: Asked, name: Text) -> Tabled {
    match workspace_columns(q, name) {
        Some(columns) => Tabled {
            columns,
            open: (q.catalog)(name) is None,
            stored: Map::empty(),
            may: in_any_order(
                exactly(
                    Ok(
                        events_of(q.events, name).map_values(
                            |row: Record| as_kql_has(all_kept(q, columns), row),
                        ),
                    ),
                ),
            ),
            given: q.given,
            untold: false,
            sorted: false,
            beside: None,
        },
        None => Tabled {
            columns: Seq::empty(),
            open: true,
            stored: q.fields,
            may: in_any_order(exactly(Ok(events_of(q.events, name)))),
            given: q.given,
            untold: false,
            sorted: false,
            beside: None,
        },
    }
}

/// The events of every table whose name fits a pattern with `*`, in every
/// order ("`union T*`").
pub(in crate::kql) open spec fn fitting(q: Asked, pattern: Text) -> Tabled {
    Tabled {
        columns: Seq::empty(),
        open: true,
        stored: q.fields,
        may: in_any_order(
            exactly(
                Ok(
                    q.events.filter(|v: Event| fits_name(pattern, v.source)).map_values(
                        |v: Event| event_row(v),
                    ),
                ),
            ),
        ),
        given: q.given,
        untold: false,
        sorted: false,
        beside: None,
    }
}

/// What the pipeline of a `let` of the query's top level is asked as: such a `let` reads no
/// parameter of a function, so nothing is given to it, and it stands for the same in a
/// function's body as outside one.
pub(in crate::kql) open spec fn unbound(q: Asked) -> Asked {
    Asked { given: Map::empty(), ..outside(q) }
}

/// The same of a `let` written at `at`: one of the top level (`Asked::lets`), or one of a
/// function, which may read its parameters.
pub(in crate::kql) open spec fn let_asks(q: Asked, at: int, t: Tabular) -> Asked {
    if q.lets.contains_key(at) && q.lets[at] == t {
        unbound(q)
    } else {
        outside(q)
    }
}

/// What a name of rows stands for. A `let` of a table gives its pipeline's rows,
/// and what an `as` in it names stays in it, as measured ("`let Y = … | as X |
/// union X; union Y, X`" reads the `let`'s `X` last).
pub(in crate::kql) open spec fn named_table(q: Asked, n: Name) -> Tabled
    decreases n, 0nat, 0nat,
{
    match n.stands {
        Stands::Nothing => workspace(q, n.text@),
        Stands::Let(l) => match l.of {
            Of::Table(t) => Tabled {
                given: q.given,
                ..tabled(let_asks(q, l.at.start as int, t), t)
            },
            // "A function without parameters is called by its name alone."
            Of::Function(f) => if f.takes@.len() == 0 {
                match f.body {
                    Body::Table(t) => Tabled { given: q.given, ..tabled(outside(q), t) },
                    _ => refused_table(boxed_table(q, n.text@, Seq::empty())),
                }
            } else {
                // Kusto refuses a function with parameters that is not called.
                refused_table(boxed_table(q, n.text@, Seq::empty()))
            },
            // Kusto refuses a value where rows stand.
            _ => refused_table(boxed_table(q, n.text@, Seq::empty())),
        },
        Stands::Given(k) => if q.given.dom().contains(k as nat) {
            match q.given[k as nat] {
                Bound::Table(t) => Tabled { given: q.given, ..t },
                // Kusto refuses a value where rows stand.
                Bound::Value(..) => refused_table(boxed_table(q, n.text@, Seq::empty())),
            }
        } else {
            // What the tree numbers and nothing before it named: rows of the
            // name that the query does not say.
            boxed_table(q, n.text@, Seq::empty())
        },
    }
}

/// The table that the argument of a table's parameter names, at its place;
/// a box of the parameter's name where it names none.
pub(in crate::kql) open spec fn table_argument(
    q: Asked,
    c: Call,
    at: Option<nat>,
    parameter: Text,
) -> Tabled
    decreases c, 0nat, 0nat,
{
    let named = match at {
        Some(i) => if i < c.args@.len() {
            match c.args@[i as int] {
                Argument::Of(a) => table_named(q, a),
                Argument::Named(_, Some(a), _) => table_named(q, a),
                _ => None,
            }
        } else {
            None
        },
        None => None,
    };
    match named {
        Some(t) => t,
        None => boxed_table(q, parameter, Seq::empty()),
    }
}

/// What a function of the query's own gives as rows: its body, its arguments
/// bound to its parameters, the first of those that is a table being `input`
/// where an `invoke` gives it.
pub(in crate::kql) open spec fn called_table(q: Asked, e: Expr) -> Tabled
    decreases e, 0nat, 4nat,
{
    match e.says {
        Says::Call(c) => match c.stands {
            Stands::Let(l) => match l.of {
                Of::Function(f) => match f.body {
                    Body::Table(t) => Tabled {
                        given: q.given,
                        ..tabled(
                            Asked {
                                // A pipeline begins at no row, so neither do its arguments.
                                given: super::bound_call(outside(q), c, f.takes@.len(), 0),
                                ..outside(q)
                            },
                            t,
                        )
                    },
                    _ => boxed_table(q, c.name@, Seq::empty()),
                },
                // Kusto refuses a call of a name that is no function.
                _ => refused_table(boxed_table(q, c.name@, Seq::empty())),
            },
            // A function of the workspace, or of KQL, that gives rows: its
            // definition is not in the query.
            _ => boxed_table(q, c.name@, Seq::empty()),
        },
        _ => boxed_table(q, "call"@, Seq::empty()),
    }
}

/// Whether columns have a name each, and each another.
pub(in crate::kql) open spec fn named_apart(columns: Seq<(String, Type)>) -> bool {
    &&& forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).0@.len() > 0
    &&& forall|i: int, j: int|
        0 <= i < j < columns.len() ==> (#[trigger] columns[i]).0@ != (#[trigger] columns[j]).0@
}

/// Whether Kusto takes so many values for the columns of a `datatable`: whole rows of them, or
/// nothing at all.
pub(in crate::kql) open spec fn fills_rows(columns: Seq<(String, Type)>, n: nat) -> bool {
    &&& named_apart(columns)
    &&& if columns.len() == 0 {
        n == 0
    } else {
        n % columns.len() == 0
    }
}

/// The rows of `datatable`: its values in turn, so many to a row, each of its
/// column's type.
pub(in crate::kql) open spec fn written_table(q: Asked, s: Source) -> Tabled
    decreases s, 0nat, 2nat,
{
    match s.is {
        Primary::Written(columns, values) => {
            let width = columns@.len();
            let n = values@.len();
            if !fills_rows(columns@, n) {
                // Kusto refuses values that fill no whole row, a column without a name and
                // two of one name. It also refuses a value that is no literal, which here
                // comes to what it means.
                refused_table(
                    Tabled {
                        columns: columns_of(columns@),
                        open: false,
                        stored: Map::empty(),
                        may: refused(),
                        given: q.given,
                        untold: false,
                        sorted: false,
                        beside: None,
                    },
                )
            } else {
                Tabled {
                    columns: columns_of(columns@),
                    open: false,
                    stored: Map::empty(),
                    may: rows_from(
                        columns@,
                        written_cells(q, s),
                        if width == 0 {
                            0
                        } else {
                            n / width
                        },
                    ),
                    given: q.given,
                    untold: false,
                    sorted: false,
                    beside: None,
                }
            }
        },
        _ => refused_table(boxed_table(q, "datatable"@, Seq::empty())),
    }
}

/// What each value of a `datatable` comes to, converted to its column's type; one that the
/// query settles may be read as that type at once.
pub(in crate::kql) open spec fn written_cells(q: Asked, s: Source) -> Seq<Comes>
    decreases s, 0nat, 1nat,
{
    match s.is {
        Primary::Written(columns, values) => Seq::new(
            values@.len(),
            |i: int|
                if 0 <= i < values@.len() && columns@.len() > 0 {
                    let ty = columns@[i % columns@.len() as int].1;
                    let from = type_of(outside(q), values@[i]);
                    as_written(
                        converted(outside(q), value(outside(q), values@[i]), from, ty),
                        from,
                        ty,
                        constant(outside(q), values@[i]),
                    )
                } else {
                    |f: Fate<Value>| true
                },
        ),
        _ => Seq::empty(),
    }
}

/// Whether each cell is an outcome that its value may have.
pub(in crate::kql) open spec fn are_outcomes(may: Seq<Comes>, cells: Seq<Fate<Value>>) -> bool {
    &&& cells.len() == may.len()
    &&& forall|i: int| 0 <= i < may.len() ==> may[i](#[trigger] cells[i])
}

/// The tables of `n` rows that such cells may make.
pub(in crate::kql) open spec fn rows_from(
    columns: Seq<(String, Type)>,
    may: Seq<Comes>,
    n: nat,
) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|cells: Seq<Fate<Value>>| #[trigger]
            are_outcomes(may, cells) && f == rows_of_cells(columns, cells, n)
}

/// The rows of some cells, so many to a row; the first stop stops them.
pub(in crate::kql) open spec fn rows_of_cells(
    columns: Seq<(String, Type)>,
    cells: Seq<Fate<Value>>,
    n: nat,
) -> Fate<Seq<Record>>
    decreases n,
{
    if n == 0 {
        Ok(Seq::empty())
    } else {
        match rows_of_cells(columns, cells, (n - 1) as nat) {
            Err(stop) => Err(stop),
            Ok(done) => match row_of_cells(columns, cells, (n - 1) as nat, columns.len()) {
                Err(stop) => Err(stop),
                Ok(row) => Ok(done.push(row)),
            },
        }
    }
}

/// The row with this number of some cells: its first `k` columns.
pub(in crate::kql) open spec fn row_of_cells(
    columns: Seq<(String, Type)>,
    cells: Seq<Fate<Value>>,
    row: nat,
    k: nat,
) -> Fate<Record>
    decreases k,
{
    if k == 0 || k > columns.len() {
        Ok(Seq::empty())
    } else {
        match row_of_cells(columns, cells, row, (k - 1) as nat) {
            Err(stop) => Err(stop),
            Ok(done) => {
                let at = row * columns.len() + (k - 1);
                if at < cells.len() {
                    match cells[at as int] {
                        Err(stop) => Err(stop),
                        Ok(v) => Ok(set_value(Map::empty(), done, columns[k - 1].0@, v)),
                    }
                } else {
                    Ok(done)
                }
            },
        }
    }
}

/// The text of a whole name in the query's columns: the type's.
pub(in crate::kql) open spec fn columns_of(columns: Seq<(String, Type)>) -> Seq<(Text, Type)> {
    columns.map_values(|c: (String, Type)| (c.0@, c.1))
}

/// The rows of the files at the first `n` addresses of an `externaldata`, one
/// after the other; none where the query does not write an address.
pub(in crate::kql) open spec fn external_rows(q: Asked, s: Source, n: nat) -> Option<Seq<Record>>
    decreases s, 0nat, n,
{
    match s.is {
        Primary::External(_, files) => if 0 < n <= files@.len() {
            match (external_rows(q, s, (n - 1) as nat), constant(outside(q), files@[n - 1])) {
                (Some(done), Some(Value::Str(address))) => Some(done + (q.env.references)(address)),
                _ => None,
            }
        } else {
            Some(Seq::empty())
        },
        _ => None,
    }
}

/// "`externaldata`": the rows of the files at its addresses, which only the
/// environment holds, each with the columns it declares.
pub(in crate::kql) open spec fn external_table(q: Asked, s: Source) -> Tabled
    decreases s, 1nat, 0nat,
{
    match s.is {
        Primary::External(columns, files) => if files@.len() > 0 {
            match external_rows(q, s, files@.len()) {
                Some(rows) => Tabled {
                    columns: columns_of(columns@),
                    open: false,
                    stored: Map::empty(),
                    may: exactly(
                        Ok(
                            rows.map_values(
                                |r: Record|
                                    only_columns(
                                        Map::empty(),
                                        stored_row(r),
                                        names_of(columns_of(columns@)),
                                    ),
                            ),
                        ),
                    ),
                    given: q.given,
                    untold: false,
                    sorted: false,
                    beside: None,
                },
                _ => boxed_table(q, "externaldata"@, Seq::empty()),
            }
        } else {
            // Kusto refuses it without an address.
            refused_table(boxed_table(q, "externaldata"@, Seq::empty()))
        },
        _ => boxed_table(q, "externaldata"@, Seq::empty()),
    }
}

/// How many points `range` has from `from` to `to`, both counted, by `step`.
pub(in crate::kql) open spec fn range_count(from: Value, to: Value, step: Value) -> nat {
    let ((nf, df), (nt, dt), (ns, ds)) = (fraction(from), fraction(to), fraction(step));
    // (to - from) / step, as a fraction p / r.
    let p = (nt * df - nf * dt) * ds;
    let r = dt * df * ns;
    // Of a null bound or step, Kusto gives no row.
    if from is Missing || to is Missing || step is Missing {
        0
    } else if r == 0 {
        0
    } else if r > 0 && p >= 0 {
        (p / r + 1) as nat
    } else if r < 0 && p <= 0 {
        ((-p) / (-r) + 1) as nat
    } else {
        0
    }
}

/// The type of `range`'s column: a `real` where a bound or the step is one,
/// as measured (`range x from 1 to 3 step 1.0`), else its first bound's.
pub(in crate::kql) open spec fn range_type(from: Type, to: Type, by: Type) -> Type {
    if from == Type::Real || to == Type::Real || by == Type::Real {
        Type::Real
    } else {
        from
    }
}

/// A point of a `range` as its column's type.
pub(in crate::kql) open spec fn point_as(ty: Type, v: Value) -> Value {
    if ty == Type::Real && v is Int {
        real_of(v)
    } else {
        v
    }
}

/// "`range x from a to b step c`": a row for each of `a`, `a + c`, … that
/// does not pass `b`.
pub(in crate::kql) open spec fn ranged(q: Asked, s: Source) -> Tabled
    decreases s, 0nat, 0nat,
{
    match s.is {
        Primary::Points(name, from, to, by) => {
            let o = outside(q);
            let ty = range_type(type_of(o, *from), type_of(o, *to), type_of(o, *by));
            match (constant(o, *from), constant(o, *to), constant(o, *by)) {
                (Some(a), Some(b), Some(c)) => Tabled {
                    columns: seq![(name@, ty)],
                    open: false,
                    stored: Map::empty(),
                    may: exactly(
                        Ok(
                            Seq::new(
                                range_count(a, b, c),
                                |k: int|
                                    set_value(
                                        Map::empty(),
                                        Seq::empty(),
                                        name@,
                                        point_as(ty, point(a, c, k)),
                                    ),
                            ),
                        ),
                    ),
                    given: q.given,
                    untold: false,
                    sorted: false,
                    beside: None,
                },
                // Of bounds the query does not write, what each comes to.
                _ => Tabled {
                    columns: seq![(name@, ty)],
                    open: false,
                    stored: Map::empty(),
                    may: |f: Fate<Seq<Record>>|
                        exists|a: Fate<Value>, b: Fate<Value>, c: Fate<Value>| #[trigger]
                            ranged_of(
                                ty,
                                value(o, *from),
                                value(o, *to),
                                value(o, *by),
                                name@,
                                a,
                                b,
                                c,
                                f,
                            ),
                    given: q.given,
                    untold: false,
                    sorted: false,
                    beside: None,
                },
            }
        },
        _ => boxed_table(q, "range"@, Seq::empty()),
    }
}

/// Whether `f` is a `range` of bounds that come to these.
pub(in crate::kql) open spec fn ranged_of(
    ty: Type,
    from: Comes,
    to: Comes,
    by: Comes,
    name: Text,
    a: Fate<Value>,
    b: Fate<Value>,
    c: Fate<Value>,
    f: Fate<Seq<Record>>,
) -> bool {
    from(a) && to(b) && by(c) && match (a, b, c) {
        (Err(stop), _, _) => f == Err::<Seq<Record>, Stop>(stop),
        (_, Err(stop), _) => f == Err::<Seq<Record>, Stop>(stop),
        (_, _, Err(stop)) => f == Err::<Seq<Record>, Stop>(stop),
        (Ok(a), Ok(b), Ok(c)) => f == Ok::<Seq<Record>, Stop>(
            Seq::new(
                range_count(a, b, c),
                |k: int| set_value(Map::empty(), Seq::empty(), name, point_as(ty, point(a, c, k))),
            ),
        ),
    }
}

/// What a table of a `search` or a `find` is called in its column `$table`
/// (`source_` of `find`): a table of the workspace by its name, one the query
/// makes by its number ("`search_arg0`", "`find_arg0`", as measured).
pub(in crate::kql) open spec fn search_name(finds: bool, n: Name, i: nat) -> Text {
    match own_table(n) {
        Some(name) => name,
        None => if finds {
            "find_arg"@ + number_text(i)
        } else {
            "search_arg"@ + number_text(i)
        },
    }
}

/// The column of a `search` or a `find` that says which table a row is of.
pub(in crate::kql) open spec fn search_tag(sr: Search) -> Text {
    match sr.tag {
        Some(t) => t@,
        None => if sr.finds {
            "source_"@
        } else {
            "$$table"@
        },
    }
}

/// What a pipeline begins with.
pub(in crate::kql) open spec fn source(q: Asked, s: Source) -> Tabled
    decreases s, 4nat, 0nat,
{
    match s.is {
        Primary::Named(n) => named_table(q, n),
        Primary::Elsewhere(whole, own) => if whole@ == own@ && own@.contains('*') {
            fitting(q, own@)
        } else {
            // A table of another workspace or cluster: only the environment
            // has its rows.
            boxed_table(q, whole@, Seq::empty())
        },
        Primary::Of(t) => tabled(q, t),
        Primary::Print(items) => printed(q, s),
        Primary::Union(u) => joined::union_source(q, s),
        Primary::Written(..) => written_table(q, s),
        Primary::External(..) => external_table(q, s),
        Primary::Points(..) => ranged(q, s),
        Primary::Call(e) => called_table(q, *e),
        // `workspace("w").f(…)`: a function of another place.
        Primary::Qualified(e) => match e.says {
            Says::Call(c) => boxed_table(q, c.name@, Seq::empty()),
            _ => boxed_table(q, "workspace"@, Seq::empty()),
        },
        // "`materialize`": the rows of its pipeline. Every reader reads the
        // same rows; here each may read others where the engine picks (`take`,
        // `sample`): looser than Kusto, and said in the header.
        Primary::Once(t) => tabled(q, t),
        Primary::Search(..) => finds::search_source(q, s),
        Primary::Value(e) => match table_named(q, e) {
            Some(t) => t,
            // Kusto refuses a value where rows stand.
            None => refused_table(boxed_table(q, "value"@, Seq::empty())),
        },
        Primary::PrintsSeveral => boxed_table(q, "print"@, Seq::empty()),
        Primary::Unread(name) => boxed_table(q, name@, Seq::empty()),
    }
}

/// The expression of an item.
pub(in crate::kql) open spec fn item_expr(it: Item) -> Option<Expr> {
    match it.gives {
        Gives::Named(_, e) => e,
        Gives::Unnamed(e) => Some(e),
        Gives::Several(_, e) => e,
    }
}

// ------------------------------------------------------------------ print
/// "`print`": one row, of no table, of its items in turn; an item that nothing
/// names is `print_0`, `print_1`, … by its place. No item reads another, and Kusto
/// refuses two of one name, as measured.
pub(in crate::kql) open spec fn printed(q: Asked, s: Source) -> Tabled
    decreases s, 1nat, 0nat,
{
    match s.is {
        Primary::Print(items) => {
            let start = Tabled {
                columns: Seq::empty(),
                open: false,
                stored: Map::empty(),
                may: exactly(Ok(seq![Seq::empty()])),
                given: q.given,
                untold: false,
                sorted: false,
                beside: None,
            };
            let made = prints(q, s, start, items@.len());
            if stands_twice(items@) {
                refused_table(made)
            } else {
                made
            }
        },
        _ => boxed_table(q, "print"@, Seq::empty()),
    }
}

/// The name of an item of `print`.
pub(in crate::kql) open spec fn print_name(items: Seq<Item>, i: int) -> Text {
    match items[i].gives {
        Gives::Named(name, _) => name@,
        _ => "print_"@ + number_text(i as nat),
    }
}

/// Whether two items of `print` have one name.
pub(in crate::kql) open spec fn stands_twice(items: Seq<Item>) -> bool {
    exists|i: int, j: int|
        0 <= i < j < items.len() && #[trigger] print_name(items, i) == #[trigger] print_name(
            items,
            j,
        )
}

/// The row of `print` with its first `n` items.
pub(in crate::kql) open spec fn prints(q: Asked, s: Source, start: Tabled, n: nat) -> Tabled
    decreases s, 0nat, n,
{
    match s.is {
        Primary::Print(items) => if 0 < n <= items@.len() {
            let before = prints(q, s, start, (n - 1) as nat);
            let name = print_name(items@, n - 1);
            match items@[n - 1].gives {
                Gives::Named(_, Some(e)) => print_item(q, before, e, name),
                Gives::Unnamed(e) => print_item(q, before, e, name),
                // Kusto refuses an item without an expression; `(a, b) = f()`
                // is the function's, whose row a box gives.
                Gives::Named(_, None) => refused_table(before),
                Gives::Several(..) => Tabled {
                    open: true,
                    may: then(before.may, |rows: Seq<Record>| boxed_each(q, "print"@, rows)),
                    ..before
                },
            }
        } else {
            start
        },
        _ => start,
    }
}

/// One column more, of a value that is asked where no row is.
pub(in crate::kql) open spec fn print_item(q: Asked, t: Tabled, e: Expr, name: Text) -> Tabled
    decreases e, 5nat,
{
    Tabled {
        columns: set_column(t.columns, name, type_of(outside(q), e)),
        may: then(t.may, print_rows(q, t.stored, e, name)),
        ..t
    }
}

/// Each row with that value.
pub(in crate::kql) open spec fn print_rows(
    q: Asked,
    stored: Map<Text, Text>,
    e: Expr,
    name: Text,
) -> spec_fn(Seq<Record>) -> Rows
    decreases e, 4nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), print_at(q, stored, e, name, rows))
}

/// Whether `g` is what the row with this number gives.
pub(in crate::kql) open spec fn print_at(
    q: Asked,
    stored: Map<Text, Text>,
    e: Expr,
    name: Text,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases e, 3nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|v: Fate<Value>| #[trigger]
            value(outside(q), e)(v) && g == set_row(stored, rows[i], name, v)
}

// ------------------------------------------------------------------ extend, project
/// What a row of a stage that sets a column comes to: the row with the
/// value, or its stop.
pub(in crate::kql) open spec fn set_row(
    stored: Map<Text, Text>,
    row: Record,
    name: Text,
    v: Fate<Value>,
) -> Fate<Seq<Record>> {
    match v {
        Ok(v) => Ok(seq![set_value(stored, row, name, v)]),
        Err(stop) => Err(stop),
    }
}

/// Whether `g` is what the row with this number gives where a column is set
/// to an expression, asked of the row as it is.
pub(in crate::kql) open spec fn set_at(
    q: Asked,
    t: Tabled,
    e: Expr,
    name: Text,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases e, 3nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|v: Fate<Value>| #[trigger]
            value(at_row(q, t, rows, i), e)(v) && g == set_row(t.stored, rows[i], name, v)
}

/// What a stage that sets a column makes of rows, row by row.
pub(in crate::kql) open spec fn set_rows(q: Asked, t: Tabled, e: Expr, name: Text) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases e, 4nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), set_at(q, t, e, name, rows))
}

/// A column set to an expression in each row.
pub(in crate::kql) open spec fn set_item(q: Asked, t: Tabled, e: Expr, name: Text) -> Tabled
    decreases e, 5nat,
{
    Tabled {
        columns: set_column(t.columns, name, type_of(on_row(q, t, Seq::empty()), e)),
        may: then(t.may, set_rows(q, t, e, name)),
        ..t
    }
}

/// "`extend`": each row with what its items come to, each asked of the row as
/// it was: `extend a=a+1, b=a` gives `b` what `a` was, as measured. `(a, b) =
/// f(…)` is of a function that gives several values, whose rows a box gives.
pub(in crate::kql) open spec fn extended(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 1nat, 0nat,
{
    if refuses_items(before.columns, s) {
        refused_table(before)
    } else if gives_many(s) {
        Tabled {
            open: true,
            may: then(before.may, |rows: Seq<Record>| boxed_each(q, "extend"@, rows)),
            ..before
        }
    } else {
        with_rows(before, then(before.may, made_rows(q, before, s)))
    }
}

/// The columns of these names, with the types `t` gives them.
pub(in crate::kql) open spec fn columns_named(t: Tabled, names: Seq<Text>) -> Seq<(Text, Type)> {
    names.map_values(
        |name: Text|
            (
                name,
                match found(t.columns, name) {
                    Some(ty) => ty,
                    None => Type::Unknown,
                },
            ),
    )
}

/// A table with the columns of these names alone, in their order.
pub(in crate::kql) open spec fn only(made: Tabled, names: Seq<Text>) -> Tabled {
    Tabled {
        columns: columns_named(made, names),
        open: false,
        stored: made.stored,
        may: then(
            made.may,
            |rows: Seq<Record>|
                exactly(Ok(rows.map_values(|r: Record| only_columns(made.stored, r, names)))),
        ),
        given: made.given,
        untold: made.untold,
        sorted: made.sorted,
        beside: made.beside,
    }
}

/// "`project`": the columns it lists, alone, in its order, each asked of the
/// row as it was. So the columns that `distinct` lists, before it.
pub(in crate::kql) open spec fn projected(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    if refuses_items(before.columns, s) {
        refused_table(before)
    } else if gives_many(s) {
        only(
            Tabled {
                open: true,
                may: then(before.may, |rows: Seq<Record>| boxed_each(q, "extend"@, rows)),
                ..before
            },
            made_names(before.columns, s),
        )
    } else {
        Tabled {
            columns: shapes::shape_projected(q, before, s).columns,
            open: false,
            may: then(before.may, made_rows(q, before, s)),
            ..before
        }
    }
}

// ------------------------------------------------------------------ fewer columns
/// Whether a pattern with `*` takes a column of this name. As measured, none takes one whose name
/// begins with `$`, `*` and `$a*` neither (#6120).
pub(in crate::kql) open spec fn takes_name(pattern: Text, name: Text) -> bool {
    !(name.len() > 0 && name[0] == '$') && fits_name(pattern, name)
}

/// Whether a column is among those `project-away` or `project-keep` names, by
/// its name or a pattern with `*`.
pub(in crate::kql) open spec fn names_among(
    of: Seq<super::super::tree::Column>,
    name: Text,
) -> bool {
    exists|i: int|
        0 <= i < of.len() && match #[trigger] of[i] {
            super::super::tree::Column::Named(n) => n@ == name,
            super::super::tree::Column::Like(p) => takes_name(p@, name),
        }
}

/// Whether one names columns by a pattern.
pub(in crate::kql) open spec fn by_pattern(of: Seq<super::super::tree::Column>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is Like
}

/// A row without the columns some names name, or with only those.
pub(in crate::kql) open spec fn kept_columns(
    stored: Map<Text, Text>,
    row: Record,
    columns: Seq<(Text, Type)>,
    keep: bool,
) -> Record {
    if keep {
        only_columns(stored, row, names_of(columns))
    } else {
        row
    }
}

/// "`project-away`" (`keep` false) and "`project-keep`": of a table whose
/// columns are known, the others, or those alone. "A pattern of names over
/// columns nobody knows is a box" (the profile).
pub(in crate::kql) open spec fn fewer(
    q: Asked,
    before: Tabled,
    keep: bool,
    of: Seq<super::super::tree::Column>,
) -> Tabled {
    if before.open && by_pattern(of) {
        with_rows(
            Tabled { open: true, ..before },
            then(
                before.may,
                |rows: Seq<Record>|
                    boxed(
                        q,
                        if keep {
                            "project-keep"@
                        } else {
                            "project-away"@
                        },
                        seq![rows],
                    ),
            ),
        )
    } else {
        let left = before.columns.filter(is_left(of, keep));
        let named = listed_names(of);
        Tabled {
            columns: left,
            open: before.open && !keep,
            may: then(
                before.may,
                if keep {
                    kept_alone(
                        before.stored,
                        if before.open {
                            named
                        } else {
                            names_of(left)
                        },
                    )
                } else {
                    |rows: Seq<Record>|
                        exactly(
                            Ok(
                                rows.map_values(
                                    |r: Record|
                                        dropped(before.stored, r, left, before.columns, named),
                                ),
                            ),
                        )
                },
            ),
            ..before
        }
    }
}

/// Whether `project-away` (`keep` false) or `project-keep` leaves a column.
pub(in crate::kql) open spec fn is_left(of: Seq<super::super::tree::Column>, keep: bool) -> spec_fn(
    (Text, Type),
) -> bool {
    |c: (Text, Type)| names_among(of, c.0) == keep
}

/// "`project-reorder`": the columns named come first, each once and in the order of their names
/// in the stage, and the others after them as they were.
pub(in crate::kql) open spec fn moved(
    columns: Seq<(Text, Type)>,
    of: Seq<super::super::tree::Column>,
) -> Seq<(Text, Type)>
    decreases of.len(),
{
    if of.len() == 0 {
        columns
    } else {
        let first = seq![of[0]];
        columns.filter(is_left(first, true)) + moved(
            columns.filter(is_left(first, false)),
            of.drop_first(),
        )
    }
}

/// A `project-reorder` changes no row. Where it writes a pattern, what it gives is not told.
pub(in crate::kql) open spec fn reordered(
    before: Tabled,
    of: Seq<super::super::tree::Column>,
) -> Tabled {
    if by_pattern(of) {
        refused_table(before)
    } else {
        Tabled { columns: moved(before.columns, of), ..before }
    }
}

/// The names that they list, with an empty one for a pattern.
pub(in crate::kql) open spec fn listed_names(of: Seq<super::super::tree::Column>) -> Seq<Text> {
    Seq::new(
        of.len(),
        |i: int|
            match of[i] {
                super::super::tree::Column::Named(n) => n@,
                _ => Seq::empty(),
            },
    )
}

/// Each row with the columns of these names alone. As after a `project`, a row may lack one
/// that is null ([`named::same_but_nulls`]).
pub(in crate::kql) open spec fn kept_alone(stored: Map<Text, Text>, names: Seq<Text>) -> spec_fn(
    Seq<Record>,
) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            f matches Ok(out) && out.len() == rows.len() && forall|i: int|
                0 <= i < rows.len() ==> named::same_but_nulls(
                    #[trigger] out[i],
                    only_columns(stored, rows[i], names),
                )
}

/// A row without the known columns that are not `left`, nor the names `named`.
pub(in crate::kql) open spec fn dropped(
    stored: Map<Text, Text>,
    row: Record,
    left: Seq<(Text, Type)>,
    known: Seq<(Text, Type)>,
    named: Seq<Text>,
) -> Record {
    row.filter(
        |c: (Text, Value)|
            !(exists|i: int|
                0 <= i < known.len() && !has_column(left, (#[trigger] known[i]).0) && kept_as(
                    stored,
                    known[i].0,
                ) == c.0) && !(exists|j: int|
                0 <= j < named.len() && kept_as(stored, #[trigger] named[j]) == c.0),
    )
}

/// "`project-rename`": each new name has the value of its old one, all at
/// once, as measured (`project-rename a=b, b=a` swaps them).
pub(in crate::kql) open spec fn renamed(before: Tabled, pairs: Seq<(String, String)>) -> Tabled {
    let stored = before.stored.restrict(
        before.stored.dom().filter(
            |k: Text|
                !(exists|i: int|
                    0 <= i < pairs.len() && ((#[trigger] pairs[i]).1@ == k || pairs[i].0@ == k)),
        ),
    );
    Tabled {
        columns: before.columns.map_values(with_new_name(pairs)),
        stored,
        may: then(before.may, renamed_rows(before.stored, stored, pairs)),
        ..before
    }
}

/// The name of a column after a rename.
pub(in crate::kql) open spec fn new_name(pairs: Seq<(String, String)>, name: Text) -> Text {
    if exists|i: int| 0 <= i < pairs.len() && (#[trigger] pairs[i]).1@ == name {
        pairs[choose|i: int| 0 <= i < pairs.len() && (#[trigger] pairs[i]).1@ == name].0@
    } else {
        name
    }
}

/// A column with its name after a rename.
pub(in crate::kql) open spec fn with_new_name(pairs: Seq<(String, String)>) -> spec_fn(
    (Text, Type),
) -> (Text, Type) {
    |c: (Text, Type)| (new_name(pairs, c.0), c.1)
}

/// Each row with its columns renamed. A list of one may be read as its element, as where
/// `extend` gives a column the value of another ([`named::same_but_nulls`]).
pub(in crate::kql) open spec fn renamed_rows(
    old: Map<Text, Text>,
    new: Map<Text, Text>,
    pairs: Seq<(String, String)>,
) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            f matches Ok(out) && out.len() == rows.len() && forall|i: int|
                0 <= i < rows.len() ==> named::same_but_nulls(
                    #[trigger] out[i],
                    renamed_row(old, new, rows[i], pairs),
                )
}

/// A row with its columns renamed: each old one gone, each new one with the
/// old one's value.
pub(in crate::kql) open spec fn renamed_row(
    old: Map<Text, Text>,
    new: Map<Text, Text>,
    row: Record,
    pairs: Seq<(String, String)>,
) -> Record {
    let without = row.filter(
        |c: (Text, Value)|
            !(exists|i: int|
                0 <= i < pairs.len() && (kept_as(old, (#[trigger] pairs[i]).1@) == c.0 || kept_as(
                    new,
                    pairs[i].0@,
                ) == c.0)),
    );
    put_renamed(old, new, row, without, pairs, pairs.len())
}

/// The first `n` new columns of a rename, each with the old one's value.
pub(in crate::kql) open spec fn put_renamed(
    old: Map<Text, Text>,
    new: Map<Text, Text>,
    row: Record,
    into: Record,
    pairs: Seq<(String, String)>,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= pairs.len() {
        let p = pairs[n - 1];
        with(
            put_renamed(old, new, row, into, pairs, (n - 1) as nat),
            kept_as(new, p.0@),
            column(Value::Map(row), kept_as(old, p.1@)),
        )
    } else {
        into
    }
}

// ------------------------------------------------------------------ count, take, sort
/// "`count`": one row, of how many rows there are.
pub(in crate::kql) open spec fn counted(before: Tabled, name: Text) -> Tabled {
    Tabled {
        columns: seq![(name, Type::Long)],
        open: false,
        stored: Map::empty(),
        may: then(
            before.may,
            |rows: Seq<Record>|
                exactly(
                    Ok(
                        seq![
                            set_value(
                                Map::empty(),
                                Seq::empty(),
                                name,
                                Value::Int(rows.len() as int),
                            ),
                        ],
                    ),
                ),
        ),
        given: before.given,
        untold: false,
        sorted: false,
        beside: before.beside,
    }
}

/// "`take`" and "`limit`": so many of the rows as they come, all where there
/// are fewer. Rows that a `sort` ordered keep their order, so these are its
/// first.
pub(in crate::kql) open spec fn taken(before: Tabled, n: int) -> Tabled {
    with_rows(
        before,
        then(
            before.may,
            |rows: Seq<Record>|
                exactly(
                    Ok(
                        if n <= 0 {
                            Seq::empty()
                        } else if n >= rows.len() {
                            rows
                        } else {
                            rows.take(n)
                        },
                    ),
                ),
        ),
    )
}

/// "`sample`": so many of the rows, which the engine picks, in no order.
pub(in crate::kql) open spec fn sampled(before: Tabled, n: int) -> Tabled {
    Tabled { sorted: false, ..taken(with_rows(before, in_any_order(before.may)), n) }
}

/// Whether, of two rows' keys, the second is to come before the first: the
/// first key that differs decides, "nulls first" ascending, "last"
/// descending, unless the query says.
pub(in crate::kql) open spec fn comes_before(
    a: Seq<Value>,
    b: Seq<Value>,
    ways: Seq<(bool, bool)>,
    k: nat,
) -> bool
    decreases ways.len() - k,
{
    if k >= ways.len() || k >= a.len() || k >= b.len() {
        false
    } else {
        let (up, nulls_first) = ways[k as int];
        let (x, y) = (a[k as int], b[k as int]);
        let (nx, ny) = (is_null(x), is_null(y));
        if nx && ny {
            comes_before(a, b, ways, k + 1)
        } else if nx || ny {
            nx == nulls_first
        } else {
            match opentide_semantics::value::keys(key(x), key(y)) {
                opentide_semantics::value::Order::Tied => comes_before(a, b, ways, k + 1),
                opentide_semantics::value::Order::Before => up,
                opentide_semantics::value::Order::After => !up,
            }
        }
    }
}

/// Whether a value sorts as a null: "null and NaN values are always grouped
/// together".
pub(in crate::kql) open spec fn is_null(v: Value) -> bool {
    v is Missing || super::values::not_a_number(v)
}

/// Whether rows are in the order their keys say, each pair of them.
pub(in crate::kql) open spec fn in_sorted_order(
    keys: Seq<Seq<Value>>,
    order: Seq<int>,
    ways: Seq<(bool, bool)>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < j < order.len() ==> !comes_before(
            #[trigger] keys[order[j]],
            #[trigger] keys[order[i]],
            ways,
            0,
        )
}

/// The directions of a `sort`, `order` or `top`: "nulls first" ascending,
/// "nulls last" descending, unless the query says.
pub(in crate::kql) open spec fn ways_of(sorts: Seq<super::super::tree::Sort>) -> Seq<(bool, bool)> {
    sorts.map_values(
        |s: super::super::tree::Sort|
            (
                s.up,
                match s.nulls_first {
                    Some(first) => first,
                    None => s.up,
                },
            ),
    )
}

/// The sorts of a `sort`, an `order` or a `top`.
pub(in crate::kql) open spec fn sorts_of(s: Stage) -> Seq<super::super::tree::Sort> {
    match s.is {
        Does::Sort(sorts) => sorts@,
        Does::Top(_, sorts) => sorts@,
        _ => Seq::empty(),
    }
}

/// Whether a `top` has a key, and each says its value.
pub(in crate::kql) open spec fn has_keys(sorts: Seq<super::super::tree::Sort>) -> bool {
    &&& sorts.len() > 0
    &&& forall|j: int| 0 <= j < sorts.len() ==> (#[trigger] sorts[j]).by is Some
}

/// Whether a value is an outcome of the key with this number of a sort, at a
/// row.
pub(in crate::kql) open spec fn key_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    j: int,
    v: Fate<Value>,
) -> bool
    decreases s, 0nat, 0nat,
{
    match s.is {
        Does::Sort(sorts) | Does::Top(_, sorts) => 0 <= j < sorts@.len() && match sorts@[j].by {
            Some(by) => value(on_row(q, t, row), by)(v),
            None => false,
        },
        _ => false,
    }
}

/// The same of the row with a number.
pub(in crate::kql) open spec fn keyed(q: Asked, t: Tabled, s: Stage, rows: Seq<Record>) -> spec_fn(
    int,
    int,
    Fate<Value>,
) -> bool
    decreases s, 0nat, 1nat,
{
    |i: int, j: int, v: Fate<Value>| key_at(q, t, s, rows[i], j, v)
}

/// Whether `fates` are outcomes of the keys of a sort at each row, which `key` says, and `f`
/// the rows in their order (or the first stop).
pub(in crate::kql) open spec fn sorted_of(
    sorts: Seq<super::super::tree::Sort>,
    key: spec_fn(int, int, Fate<Value>) -> bool,
    rows: Seq<Record>,
    fates: Seq<Seq<Fate<Value>>>,
    order: Seq<int>,
    f: Fate<Seq<Record>>,
) -> bool {
    &&& fates.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> (#[trigger] fates[i]).len() == sorts.len() && forall|j: int|
            0 <= j < sorts.len() ==> key(i, j, #[trigger] fates[i][j])
    &&& match first_stop(fates, rows.len()) {
        Some(stop) => f == Err::<Seq<Record>, Stop>(stop),
        None => {
            &&& rows::reorders(exactly(Ok(rows)), Ok(rows), order, f)
            &&& in_sorted_order(
                fates.map_values(|k: Seq<Fate<Value>>| k.map_values(|v: Fate<Value>| v->Ok_0)),
                order,
                ways_of(sorts),
            )
        },
    }
}

/// The first stop of some rows' keys, a stop of the run before a row's.
pub(in crate::kql) open spec fn first_stop(fates: Seq<Seq<Fate<Value>>>, n: nat) -> Option<Stop>
    decreases n,
{
    if n == 0 || n > fates.len() {
        None
    } else {
        let last = fates[n - 1];
        let mine = if exists|j: int| 0 <= j < last.len() && (#[trigger] last[j]) is Err {
            Some(last[choose|j: int| 0 <= j < last.len() && (#[trigger] last[j]) is Err]->Err_0)
        } else {
            None
        };
        match (first_stop(fates, (n - 1) as nat), mine) {
            (Some(Stop::Row), Some(s)) => Some(s),
            (Some(s), _) => Some(s),
            (None, m) => m,
        }
    }
}

/// The rows in the order of a sort's keys; of rows tied, any order.
pub(in crate::kql) open spec fn in_keys_order(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 0nat, 2nat,
{
    Tabled {
        sorted: true,
        ..with_rows(
            before,
            then(
                before.may,
                |rows: Seq<Record>|
                    |f: Fate<Seq<Record>>|
                        exists|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
                            sorted_of(
                                sorts_of(s),
                                keyed(q, before, s, rows),
                                rows,
                                fates,
                                order,
                                f,
                            ),
            ),
        )
    }
}

/// "`sort`" and "`order`": the rows in the order of their keys. "`top n by
/// e`": the first `n` of them.
pub(in crate::kql) open spec fn sorted(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 1nat, 0nat,
{
    match s.is {
        Does::Sort(sorts) => if forall|j: int|
            0 <= j < sorts@.len() ==> (#[trigger] sorts@[j]).by is Some {
            in_keys_order(q, before, s)
        } else {
            // Kusto refuses `sort by` without a key.
            refused_table(before)
        },
        // Kusto refuses a `top` without a count or a key.
        Does::Top(n, sorts) => if n is None || !has_keys(sorts@) {
            refused_table(before)
        } else {
            match count_of(after(q, before), n) {
                Some(n) => taken(in_keys_order(q, before, s), n),
                // Of a count that the query does not write, a box of the stage.
                None => with_rows(
                    before,
                    then(before.may, |rows: Seq<Record>| boxed(q, "top"@, seq![rows])),
                ),
            }
        },
        _ => before,
    }
}

// ------------------------------------------------------------------ distinct
/// Whether two rows have the same values in some columns: "keys keep a null
/// as a value of its own", and a `string` that a row lacks is `""`.
pub(in crate::kql) open spec fn same_in(t: Tabled, a: Record, b: Record, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < names.len() ==> key(cell(t, a, #[trigger] names[i])) == key(cell(t, b, names[i]))
}

/// What a column holds in a row of a table: "the `string` data type doesn't
/// support null values".
pub(in crate::kql) open spec fn cell(t: Tabled, row: Record, name: Text) -> Value {
    let v = column(Value::Map(row), kept_as(t.stored, name));
    if v is Missing && found(t.columns, name) == Some(Type::Str) {
        Value::Str(Seq::empty())
    } else {
        v
    }
}

/// Whether a row is one of `rows` with the columns `names` alone.
pub(in crate::kql) open spec fn is_of_one(
    t: Tabled,
    rows: Seq<Record>,
    names: Seq<Text>,
    row: Record,
) -> bool {
    exists|j: int| 0 <= j < rows.len() && row == only_columns(t.stored, #[trigger] rows[j], names)
}

/// Whether some row of `out` is the same as a row in the columns `names`.
pub(in crate::kql) open spec fn has_same(
    t: Tabled,
    out: Seq<Record>,
    names: Seq<Text>,
    row: Record,
) -> bool {
    exists|i: int| 0 <= i < out.len() && same_in(t, #[trigger] out[i], row, names)
}

/// Whether `out` has one row for each different value of the columns `names`
/// among `rows`, each with those columns alone.
pub(in crate::kql) open spec fn distinct_of(
    t: Tabled,
    rows: Seq<Record>,
    names: Seq<Text>,
    out: Seq<Record>,
) -> bool {
    &&& forall|i: int| 0 <= i < out.len() ==> is_of_one(t, rows, names, #[trigger] out[i])
    &&& forall|j: int| 0 <= j < rows.len() ==> has_same(t, out, names, #[trigger] rows[j])
    &&& forall|i: int, k: int|
        0 <= i < k < out.len() ==> !same_in(t, #[trigger] out[i], #[trigger] out[k], names)
}

/// One row of each that are the same in their columns, in every order.
pub(in crate::kql) open spec fn deduplicated(t: Tabled) -> Tabled {
    let names = names_of(t.columns);
    with_rows(
        t,
        in_any_order(
            then(
                t.may,
                |rows: Seq<Record>|
                    |f: Fate<Seq<Record>>| f matches Ok(out) && distinct_of(t, rows, names, out),
            ),
        ),
    )
}

/// "`distinct`": a row for each different value of the columns it lists, of
/// all of them with `*`, in every order.
pub(in crate::kql) open spec fn distinct(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 3nat, 0nat,
{
    match s.is {
        Does::Distinct(star, items) => if star && items@.len() == 0 {
            if before.open {
                // Of columns nobody knows, which `*` compares no page here
                // can say.
                with_rows(
                    before,
                    then(before.may, |rows: Seq<Record>| boxed(q, "distinct"@, seq![rows])),
                )
            } else {
                deduplicated(before)
            }
        } else if !star {
            deduplicated(projected(q, before, s))
        } else {
            // Kusto refuses `*` beside columns.
            refused_table(before)
        },
        _ => before,
    }
}

/// "`sample-distinct n of e`": so many different values of `e`, which the
/// engine picks.
pub(in crate::kql) open spec fn sample_distinct(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 3nat, 0nat,
{
    match s.is {
        Does::SampleDistinct(n, of) => match (count_of(after(q, before), n), of) {
            (Some(n), Some(e)) => {
                let name = match name_by(before.columns, e) {
                    Some(name) => name,
                    None => fresh(before.columns),
                };
                sampled(deduplicated(only(set_item(q, before, e, name), seq![name])), n)
            },
            // Kusto refuses it without a constant count and a value.
            _ => refused_table(before),
        },
        _ => before,
    }
}

// ------------------------------------------------------------------ a stage
/// What a stage makes of the rows before it.
pub(in crate::kql) open spec fn step(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 4nat, 0nat,
{
    match s.is {
        // The stages that read the most come first: a proof reads down to the one it is about.
        Does::Distinct(..) => distinct(q, before, s),
        Does::Summarize(..) => grouped::summarized(q, before, s),
        Does::Where(Some(e)) => with_rows(before, then(before.may, where_rows(q, before, e))),
        // Kusto refuses `where` without a condition.
        Does::Where(None) => refused_table(before),
        Does::Extend(_) => extended(q, before, s),
        // "`serialize`": the rows as they are, now in an order.
        // It changes no row: it only says who reads the table.
        Does::Serialize | Does::Listed(_) => before,
        Does::Project(_) => projected(q, before, s),
        Does::Fewer(keep, of) => fewer(q, before, keep, of@),
        Does::Reorder(of, _) => reordered(before, of@),
        Does::Rename(pairs) => renamed(before, pairs@),
        Does::Count(name) => counted(before, name@),
        Does::Take(word, n) => match count_of(after(q, before), n) {
            Some(n) => if word@ == "sample"@ {
                sampled(before, n)
            } else if before.sorted {
                taken(before, n)
            } else {
                // "There is no guarantee which records are returned, unless the source data is
                // sorted."
                sampled(before, n)
            },
            // Of a count that the query does not write, a box of the stage.
            None => match n {
                Some(_) => with_rows(
                    before,
                    then(before.may, |rows: Seq<Record>| boxed(q, word@, seq![rows])),
                ),
                // Kusto refuses `take` without a count.
                None => refused_table(before),
            },
        },
        Does::Top(..) => sorted(q, before, s),
        Does::Sort(_) => sorted(q, before, s),
        Does::SampleDistinct(..) => sample_distinct(q, before, s),
        Does::Render => before,
        // "`as`": the rows stay; the name stands for them after it.
        Does::As(_, number) => match number {
            Some(k) => Tabled {
                given: before.given.insert(k as nat, Bound::Table(before)),
                ..before
            },
            None => before,
        },
        Does::Union(_) => joined::union_stage(q, before, s),
        Does::Join(_) => joined::joined(q, before, s),
        Does::Expand(_) => expanded::expanded(q, before, s),
        Does::Apply(..) => expanded::applied(q, before, s),
        Does::Parse(_) => parsed::parsed(q, before, s),
        // "`parse-kv`": what it reads of each row no page here says: a box,
        // row by row, of its columns.
        Does::ParseKv(columns) => keyed::keyed(q, before, columns_of(columns@)),
        Does::Search(..) => finds::searched(q, before, s, Some("search_arg0"@)),
        // "`invoke f()`": the rows of `f`, the rows before it its first
        // argument.
        Does::Invoke(c) => invoked(q, before, s),
        Does::Unread(name, keeps) => match keeps {
            super::super::tree::Keeps::Each => Tabled {
                open: true,
                may: then(before.may, |rows: Seq<Record>| boxed_each(q, name@, rows)),
                ..before
            },
            super::super::tree::Keeps::Any => Tabled {
                columns: Seq::empty(),
                open: true,
                stored: Map::empty(),
                may: then(before.may, |rows: Seq<Record>| boxed(q, name@, seq![rows])),
                given: before.given,
                untold: before.untold,
                sorted: false,
                beside: before.beside,
            },
        },
    }
}

/// "`T | invoke f(a, …)`" is `f(T, a, …)`: the rows of the function's body,
/// its first parameter the rows before it.
pub(in crate::kql) open spec fn invoked(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 0nat, 0nat,
{
    match s.is {
        Does::Invoke(c) => match c.stands {
            Stands::Let(l) => match l.of {
                Of::Function(f) => if f.takes@.len() > 0 && f.takes@[0].is_table {
                    match f.body {
                        Body::Table(t) => {
                            let given = super::bound_call(
                                after(q, before),
                                c,
                                f.takes@.len(),
                                1,
                            ).insert(f.takes@[0].number as nat, Bound::Table(before));
                            Tabled {
                                given: before.given,
                                ..tabled(Asked { given, ..outside(q) }, t)
                            }
                        },
                        _ => boxed_table(q, c.name@, seq![]),
                    }
                } else {
                    // Kusto refuses `invoke` of a function whose first
                    // parameter is no table.
                    refused_table(boxed_table(q, c.name@, Seq::empty()))
                },
                _ => refused_table(boxed_table(q, c.name@, Seq::empty())),
            },
            // A function of the workspace: its rows a box gives.
            _ => Tabled {
                columns: Seq::empty(),
                open: true,
                stored: Map::empty(),
                may: then(before.may, |rows: Seq<Record>| boxed(q, c.name@, seq![rows])),
                given: before.given,
                untold: before.untold,
                sorted: false,
                beside: before.beside,
            },
        },
        _ => before,
    }
}

} // verus!
