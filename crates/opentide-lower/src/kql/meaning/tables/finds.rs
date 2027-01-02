//! `search` and `find`: the tables they read, which of them a row is of, and
//! the columns they give.
//!
//! `find` without `project` is `project-smart`, as measured (Kusto emulator
//! 1.0.9860, 2026-12-30): "columns that appear explicitly in the predicate,
//! columns that are common to all the filtered tables", and "the rest of the
//! columns are packed into a property bag", `pack_`. Which tables the engine
//! leaves out first is its own ("tables that have none of the predicate's
//! columns", and also one of which a part of an `and` can't be true). So the
//! columns are said only where that decides nothing: each table is known and has
//! every column that the predicate reads, of one type. Of other tables only the
//! columns that all have are said ([`loosely`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{
    Argument, Body, Call, Does, Expr, Name, Of, Primary, Says, Search, Set, Source, Stage, Stands,
    Tabular, Union,
};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::texts::star;
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, found};
#[cfg(verus_keep_ghost)]
use super::rows::row_by_row;
#[cfg(verus_keep_ghost)]
use super::rows::{
    Rows, as_read, boxed_table, exactly, has_column, in_any_order, names_of, only_columns,
    set_value, then, with_rows,
};
#[cfg(verus_keep_ghost)]
use super::shapes::{self, named_shapes_of};
#[cfg(verus_keep_ghost)]
use super::{cell, columns_of, joined, named_table, search_name, search_tag, where_rows};
#[cfg(verus_keep_ghost)]
use super::{kept_row, on_row};
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::just;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Event, Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::event_row;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, with};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ which table a row is of
/// The columns with this one before them: the one that says which table a row
/// is of is the first.
pub(in crate::kql) open spec fn tag_first(columns: Seq<(Text, Type)>, tag: Text) -> Seq<
    (Text, Type),
> {
    seq![(tag, Type::Str)] + columns.filter(not_called(tag))
}

/// Whether a column has another name.
pub(in crate::kql) open spec fn not_called(name: Text) -> spec_fn((Text, Type)) -> bool {
    |c: (Text, Type)| c.0 != name
}

/// The table of the workspace that a name stands for: its own, or that of a
/// `let` of nothing else (`let A = T;`), as measured.
pub(in crate::kql) open spec fn own_table(n: Name) -> Option<Text>
    decreases n,
{
    match n.stands {
        Stands::Nothing => Some(n.text@),
        Stands::Let(l) => match l.of {
            Of::Table(t) => own_pipeline(t),
            _ => None,
        },
        _ => None,
    }
}

/// The same of a pipeline of no stages.
pub(in crate::kql) open spec fn own_pipeline(t: Tabular) -> Option<Text>
    decreases t,
{
    if t.stages@.len() == 0 {
        match t.source.is {
            Primary::Named(n) => own_table(n),
            Primary::Of(of) => own_pipeline(of),
            _ => None,
        }
    } else {
        None
    }
}

/// What a `search` calls the rows of a pipeline after its first `n` stages, in
/// `$table`, as measured: by what stands right before it, an earlier `search`
/// passed over. `Q` after `as Q`; of the source itself what [`source_name`]
/// says; after anything else "`search_arg0`". `None`: nothing is claimed of it,
/// any text.
pub(in crate::kql) open spec fn searched_name(t: Tabular, n: nat) -> Option<Text>
    decreases t, n,
{
    if 0 < n <= t.stages@.len() {
        match t.stages@[n - 1].is {
            Does::Search(..) => searched_name(t, (n - 1) as nat),
            Does::As(name, _) => Some(name@),
            Does::Union(u) => union_name(u),
            _ => Some("search_arg0"@),
        }
    } else {
        source_name(*t.source)
    }
}

/// The same of a `union`: of one that names its legs in a column, or keeps the
/// columns all have, "`search_arg0`"; of another each row is called by its own
/// leg, and nothing is claimed.
pub(in crate::kql) open spec fn union_name(u: Union) -> Option<Text> {
    if u.tag is None && !u.inner {
        None
    } else {
        Some("search_arg0"@)
    }
}

/// The same of a source: a table of the workspace by its name, a pipeline by the
/// same rule. Of a call of a function of the query, of `table("…")` and of a
/// table of another place nothing is claimed.
pub(in crate::kql) open spec fn source_name(s: Source) -> Option<Text>
    decreases s,
{
    match s.is {
        Primary::Named(n) => name_of_rows(n),
        Primary::Of(of) => searched_name(of, of.stages@.len()),
        Primary::Union(u) => union_name(u),
        Primary::Value(e) => match e.says {
            Says::Name(n) => name_of_rows(n),
            _ => Some("search_arg0"@),
        },
        Primary::Call(e) => match e.says {
            Says::Call(c) => if c.stands is Nothing && c.name@ != "table"@ {
                Some("search_arg0"@)
            } else {
                None
            },
            _ => None,
        },
        Primary::Elsewhere(..) | Primary::Unread(_) => None,
        _ => Some("search_arg0"@),
    }
}

/// The same of a name: a table of the workspace, or what a `let` stands for. Of
/// a parameter or the rows of an `as` nothing is claimed.
pub(in crate::kql) open spec fn name_of_rows(n: Name) -> Option<Text>
    decreases n,
{
    match n.stands {
        Stands::Nothing => Some(n.text@),
        Stands::Let(l) => match l.of {
            Of::Table(t) => searched_name(t, t.stages@.len()),
            Of::Function(f) => match f.body {
                Body::Table(t) => searched_name(t, t.stages@.len()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Rows with the name of their table.
pub(in crate::kql) open spec fn tagged_rows(may: Rows, tag: Text, called: Text) -> Rows {
    then(
        may,
        |rows: Seq<Record>|
            exactly(
                Ok(
                    rows.map_values(
                        |r: Record| set_value(Map::empty(), r, tag, Value::Str(called)),
                    ),
                ),
            ),
    )
}

/// Whether each row has a text under `tag`, the one of its place in `names`.
pub(in crate::kql) open spec fn each_called(
    rows: Seq<Record>,
    tag: Text,
    names: Seq<Text>,
    f: Fate<Seq<Record>>,
) -> bool {
    names.len() == rows.len() && f == Ok::<Seq<Record>, Stop>(
        Seq::new(rows.len(), |i: int| set_value(Map::empty(), rows[i], tag, Value::Str(names[i]))),
    )
}

/// The rows with the name of their table, or with any text where nothing is
/// claimed of it.
pub(in crate::kql) open spec fn called_rows(may: Rows, tag: Text, called: Option<Text>) -> Rows {
    match called {
        Some(called) => tagged_rows(may, tag, called),
        None => then(
            may,
            |rows: Seq<Record>|
                |f: Fate<Seq<Record>>|
                    exists|names: Seq<Text>| #[trigger] each_called(rows, tag, names, f),
        ),
    }
}

/// Whether the query, or who reads its rows, writes "`$table`".
pub(in crate::kql) open spec fn tags(q: Asked) -> bool {
    q.names.contains("$$table"@)
}

/// The text of an expression that is a literal text and no more: what a
/// `search` looks for in every column.
pub(in crate::kql) open spec fn text_alone(e: Expr) -> Option<Text> {
    match e.says {
        Says::Literal(literal) => match literal.value {
            Some((Constant::Text(text), _)) => Some(text@),
            _ => None,
        },
        _ => None,
    }
}

/// The operator that a word alone is looked for by.
pub(in crate::kql) open spec fn alone_by(exact: bool) -> Text {
    if exact {
        "has_cs"@
    } else {
        "has"@
    }
}

/// Whether `g` is what a `search` for a text alone keeps of the row with this
/// number: as `* has` of the columns the rows had before it, so that neither
/// `$table` nor its value is searched (measured: Kusto emulator, 2027-01-01).
pub(in crate::kql) open spec fn alone_at(
    q: Asked,
    before: Tabled,
    exact: bool,
    s: Text,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool {
    |i: int, g: Fate<Seq<Record>>|
        kept_row(
            star(
                on_row(q, before, rows[i]),
                alone_by(exact),
                just(Value::Str(s)),
                Type::Str,
                Some(Value::Str(s)),
            ),
            rows[i],
            g,
        )
}

/// What a `search` for a text alone makes of rows.
pub(in crate::kql) open spec fn alone_rows(
    q: Asked,
    before: Tabled,
    exact: bool,
    s: Text,
) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>| row_by_row(rows.len(), alone_at(q, before, exact, s, rows))
}

/// Each row with something in the column of this name.
pub(in crate::kql) open spec fn each_noted(
    rows: Seq<Record>,
    own: Text,
    vs: Seq<Value>,
    f: Fate<Seq<Record>>,
) -> bool {
    vs.len() == rows.len() && f == Ok::<Seq<Record>, Stop>(
        Seq::new(rows.len(), |i: int| with(rows[i], own, vs[i])),
    )
}

/// The rows with something there: what it is, is not said.
pub(in crate::kql) open spec fn noted_rows(own: Text) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>| exists|vs: Seq<Value>| #[trigger] each_noted(rows, own, vs, f)
}

/// "`search`" as a stage: the rows that what it looks for is true of. "The
/// output always includes a column called `$table`": it is added to the rows
/// found, and one that they have stays. Where nobody writes that name (see
/// [`tags`]), what it holds is left open ([`Tabled::untold`]).
pub(in crate::kql) open spec fn searched(
    q: Asked,
    before: Tabled,
    s: Stage,
    called: Option<Text>,
) -> Tabled
    decreases s, 3nat, 0nat,
{
    match s.is {
        Does::Search(exact, asks, _) => {
            let found = match asks {
                Some(e) => match text_alone(e) {
                    Some(s) => then(before.may, alone_rows(q, before, exact, s)),
                    None => then(before.may, where_rows(q, before, e)),
                },
                None => before.may,
            };
            let tagged = Tabled { columns: tag_first(before.columns, "$$table"@), ..before };
            if has_column(before.columns, "$$table"@) {
                with_rows(before, as_read(before.stored, found))
            } else if tags(q) {
                with_rows(tagged, as_read(tagged.stored, called_rows(found, "$$table"@, called)))
            } else {
                Tabled {
                    untold: true,
                    sorted: false,
                    ..with_rows(tagged, as_read(tagged.stored, then(found, noted_rows("$$table"@))))
                }
            }
        },
        _ => before,
    }
}

// ------------------------------------------------------------------ the columns of `find`
/// Whether every column that an expression reads is one of these.
pub(in crate::kql) open spec fn reads_only(columns: Seq<(Text, Type)>, e: Expr) -> bool
    decreases e, 1nat,
{
    match e.says {
        Says::All(of) => forall|i: int|
            0 <= i < of@.len() ==> reads_only(columns, #[trigger] of@[i]),
        Says::Any(of) => forall|i: int|
            0 <= i < of@.len() ==> reads_only(columns, #[trigger] of@[i]),
        Says::Not(c) => call_reads_only(columns, c),
        Says::Compare(_, a, b) => reads_only(columns, *a) && reads_only(columns, *b),
        Says::Among(_, a, set) => reads_only(columns, *a) && match set {
            Set::Listed(of) => forall|i: int|
                0 <= i < of@.len() ==> reads_only(columns, #[trigger] of@[i]),
            Set::Table(_) => true,
        },
        Says::Between(_, a, b, c) => reads_only(columns, *a) && reads_only(columns, *b)
            && reads_only(columns, *c),
        Says::Chain(a, of) => reads_only(columns, *a) && forall|i: int|
            0 <= i < of@.len() ==> reads_only(columns, (#[trigger] of@[i]).1),
        Says::Minus(a) => reads_only(columns, *a),
        Says::Plus(a) => reads_only(columns, *a),
        Says::Member(a, _) => reads_only(columns, *a),
        Says::Index(a, b) => reads_only(columns, *a) && reads_only(columns, *b),
        Says::Call(c) => call_reads_only(columns, c),
        Says::Name(n) => has_column(columns, n.text@) || !(n.stands is Nothing),
        Says::Scalar(_) | Says::Literal(_) | Says::Dynamic(_) | Says::Star => true,
        Says::Side(..) | Says::Unread(_) => false,
    }
}

/// The same of a call's arguments.
pub(in crate::kql) open spec fn call_reads_only(columns: Seq<(Text, Type)>, c: Call) -> bool
    decreases c, 0nat,
{
    forall|i: int|
        0 <= i < c.args@.len() ==> match #[trigger] c.args@[i] {
            Argument::Of(a) => reads_only(columns, a),
            Argument::Named(_, Some(a), _) => reads_only(columns, a),
            _ => true,
        }
}

/// Whether every table has this column, each of one type.
pub(in crate::kql) open spec fn in_all(legs: Seq<Tabled>, c: (Text, Type)) -> bool {
    forall|i: int| 0 <= i < legs.len() ==> found((#[trigger] legs[i]).columns, c.0) == Some(c.1)
}

/// The columns that every table has, in the first one's order.
pub(in crate::kql) open spec fn common(legs: Seq<Tabled>) -> Seq<(Text, Type)> {
    if legs.len() == 0 {
        Seq::empty()
    } else {
        legs[0].columns.filter(|c: (Text, Type)| in_all(legs, c))
    }
}

/// Whether a table has a column that is not one of `shared`.
pub(in crate::kql) open spec fn has_other(t: Tabled, shared: Seq<(Text, Type)>) -> bool {
    exists|i: int| 0 <= i < t.columns.len() && !has_column(shared, (#[trigger] t.columns[i]).0)
}

/// Whether a column of two of the tables has another type in each.
pub(in crate::kql) open spec fn clashes(legs: Seq<Tabled>) -> bool {
    exists|i: int, j: int, name: Text|
        0 <= i < legs.len() && 0 <= j < legs.len() && {
            &&& #[trigger] found(legs[i].columns, name) is Some
            &&& #[trigger] found(legs[j].columns, name) is Some
            &&& found(legs[i].columns, name) != found(legs[j].columns, name)
        }
}

/// Whether the columns of a `find` of these tables are said: see the head of
/// this file.
pub(in crate::kql) open spec fn is_said(legs: Seq<Tabled>, asks: Option<Expr>) -> bool {
    &&& forall|i: int| 0 <= i < legs.len() ==> !(#[trigger] legs[i]).open
    &&& asks matches Some(e) ==> reads_only(common(legs), e)
}

/// Whether a `find` gives a `pack_`: where some table has another column.
pub(in crate::kql) open spec fn packs(legs: Seq<Tabled>) -> bool {
    exists|i: int| 0 <= i < legs.len() && has_other(#[trigger] legs[i], common(legs))
}

/// The columns of a `find` without `project` of several tables.
pub(in crate::kql) open spec fn smart_columns(legs: Seq<Tabled>, tag: Text) -> Seq<(Text, Type)> {
    tag_first(
        if packs(legs) {
            common(legs).push(("pack_"@, Type::Dyn))
        } else {
            common(legs)
        },
        tag,
    )
}

/// The other columns of a row in a bag, of the first `n` columns of its
/// table; null where the table has no others.
pub(in crate::kql) open spec fn packed(
    t: Tabled,
    shared: Seq<(Text, Type)>,
    row: Record,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= t.columns.len() {
        let before = packed(t, shared, row, (n - 1) as nat);
        let name = t.columns[n - 1].0;
        if has_column(shared, name) {
            before
        } else {
            opentide_semantics::value::with(before, name, cell(t, row, name))
        }
    } else {
        Seq::empty()
    }
}

/// A row of a table as a `find` without `project` gives it.
pub(in crate::kql) open spec fn smart_row(
    t: Tabled,
    shared: Seq<(Text, Type)>,
    tag: Text,
    called: Text,
    row: Record,
) -> Record {
    let kept = only_columns(t.stored, row, names_of(shared));
    let packed = if has_other(t, shared) {
        set_value(Map::empty(), kept, "pack_"@, Value::Map(packed(t, shared, row, t.columns.len())))
    } else {
        kept
    };
    set_value(Map::empty(), packed, tag, Value::Str(called))
}

/// The rows a `find` without `project` finds in the first `n` of its tables.
pub(in crate::kql) open spec fn smart_rows(q: Asked, s: Source, n: nat) -> Rows
    decreases s, 0nat, n,
{
    match s.is {
        Primary::Search(sr) => if 0 < n <= sr.tables@.len() {
            let before = smart_rows(q, s, (n - 1) as nat);
            let name = sr.tables@[n - 1].1;
            let leg = named_table(q, name);
            let tag = search_tag(sr);
            let called = search_name(sr.finds, name, (n - 1) as nat);
            let shared = common(named_shapes_of(q, s, sr.tables@.len()));
            let kept = match sr.asks {
                Some(e) => then(leg.may, where_rows(q, leg, e)),
                None => leg.may,
            };
            let found = tagged_rows(kept, tag, called);
            let given = then(
                found,
                |rows: Seq<Record>|
                    exactly(
                        Ok(rows.map_values(|r: Record| smart_row(leg, shared, tag, called, r))),
                    ),
            );
            |f: Fate<Seq<Record>>|
                exists|a: Fate<Seq<Record>>, b: Fate<Seq<Record>>| #[trigger]
                    joined::both_rows(before, given, a, b, f, None)
        } else {
            exactly(Ok(Seq::empty()))
        },
        _ => exactly(Ok(Seq::empty())),
    }
}

/// Whether rows are those of `g` in these columns; of the others nothing is
/// said.
pub(in crate::kql) open spec fn loosely_of(
    may: Rows,
    stored: Map<Text, Text>,
    columns: Seq<(Text, Type)>,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    may(g) && match (g, f) {
        (Err(stop), _) => f == Err::<Seq<Record>, Stop>(stop),
        (Ok(a), Ok(b)) => a.len() == b.len() && forall|i: int, k: int|
            0 <= i < a.len() && 0 <= k < columns.len() ==> cell_of(
                stored,
                #[trigger] a[i],
                (#[trigger] columns[k]).0,
            ) == cell_of(stored, b[i], columns[k].0),
        (Ok(_), Err(_)) => false,
    }
}

/// What a row holds in a column that is stored so.
pub(in crate::kql) open spec fn cell_of(stored: Map<Text, Text>, row: Record, name: Text) -> Value {
    column(Value::Map(row), super::super::kept_as(stored, name))
}

/// The rows of `may`, of whose columns only these are said.
pub(in crate::kql) open spec fn loosely(
    may: Rows,
    stored: Map<Text, Text>,
    columns: Seq<(Text, Type)>,
) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|g: Fate<Seq<Record>>| #[trigger] loosely_of(may, stored, columns, g, f)
}

/// Whether a `find` is `project-smart` over several tables.
pub(in crate::kql) open spec fn is_smart(sr: Search) -> bool {
    sr.finds && sr.gives is None && sr.tables@.len() > 1
}

// ------------------------------------------------------------------ the tables
/// Some columns and those of others that they have not.
pub(in crate::kql) open spec fn with_others(
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
) -> Seq<(Text, Type)> {
    columns + more.filter(|c: (Text, Type)| !has_column(columns, c.0))
}

/// The tables of a `search` or `find` that names them, the first `n` of them
/// one after the other: the rows of each that what it looks for is true of,
/// asked before they have its table's name, then with that.
pub(in crate::kql) open spec fn searched_tables(q: Asked, s: Source, n: nat) -> Tabled
    decreases s, 0nat, n,
{
    match s.is {
        Primary::Search(sr) => if 0 < n <= sr.tables@.len() {
            let before = searched_tables(q, s, (n - 1) as nat);
            let name = sr.tables@[n - 1].1;
            let leg = named_table(q, name);
            let tag = search_tag(sr);
            let called = search_name(sr.finds, name, (n - 1) as nat);
            // As measured, a table that has a `$table` keeps it in a `search` (#6120).
            let keeps = !sr.finds && found(leg.columns, tag) == Some(Type::Str);
            let named = if keeps {
                None
            } else {
                Some((tag, called))
            };
            let all = shapes::shape_searched(q, s, sr.tables@.len());
            let asked = Tabled { columns: all.columns, open: all.open, stored: all.stored, ..leg };
            let kept = match sr.asks {
                Some(e) => then(leg.may, where_rows(q, asked, e)),
                None => leg.may,
            };
            Tabled {
                columns: with_others(before.columns, leg.columns),
                open: before.open || leg.open,
                stored: before.stored.union_prefer_right(leg.stored),
                may: |f: Fate<Seq<Record>>|
                    exists|a: Fate<Seq<Record>>, b: Fate<Seq<Record>>| #[trigger]
                        joined::both_rows(before.may, kept, a, b, f, named),
                given: q.given,
                untold: before.untold || leg.untold,
                sorted: false,
                beside: before.beside,
            }
        } else {
            Tabled {
                columns: Seq::empty(),
                open: false,
                stored: Map::empty(),
                may: exactly(Ok(Seq::empty())),
                given: q.given,
                untold: false,
                sorted: false,
                beside: None,
            }
        },
        _ => boxed_table(q, "search"@, Seq::empty()),
    }
}

/// "`search`" and "`find`" at the beginning of a pipeline: the rows of the
/// tables it names, of all where it names none, that what it looks for is true
/// of, in every order, with their tables' names. `find … project` keeps the
/// columns it lists.
pub(in crate::kql) open spec fn search_source(q: Asked, s: Source) -> Tabled
    decreases s, 1nat, 0nat,
{
    match s.is {
        Primary::Search(sr) => {
            let tag = search_tag(sr);
            let all = if sr.tables@.len() == 0 {
                let events = Tabled {
                    columns: Seq::empty(),
                    open: true,
                    stored: q.fields,
                    may: exactly(Ok(q.events.map_values(|v: Event| event_row(v)))),
                    given: q.given,
                    untold: false,
                    sorted: false,
                    beside: None,
                };
                let kept = match sr.asks {
                    Some(e) => then(events.may, where_rows(q, events, e)),
                    None => events.may,
                };
                with_rows(
                    events,
                    then(
                        kept,
                        |rows: Seq<Record>|
                            exactly(
                                Ok(
                                    rows.map_values(
                                        |r: Record|
                                            set_value(
                                                Map::empty(),
                                                r,
                                                tag,
                                                column(Value::Map(r), "$source"@),
                                            ),
                                    ),
                                ),
                            ),
                    ),
                )
            } else {
                searched_tables(q, s, sr.tables@.len())
            };
            let found = Tabled { columns: tag_first(all.columns, tag), ..all };
            let shown = match sr.gives {
                Some(columns) => {
                    let keep = tag_first(columns_of(columns@), tag);
                    Tabled {
                        columns: keep,
                        open: false,
                        stored: found.stored,
                        may: then(
                            found.may,
                            |rows: Seq<Record>|
                                exactly(
                                    Ok(
                                        rows.map_values(
                                            |r: Record|
                                                only_columns(found.stored, r, names_of(keep)),
                                        ),
                                    ),
                                ),
                        ),
                        given: q.given,
                        untold: false,
                        sorted: false,
                        beside: None,
                    }
                },
                None => found,
            };
            if is_smart(sr) {
                let legs = named_shapes_of(q, s, sr.tables@.len());
                if is_said(legs, sr.asks) && !clashes(legs) {
                    Tabled {
                        columns: smart_columns(legs, tag),
                        open: false,
                        stored: Map::empty(),
                        may: in_any_order(
                            as_read(Map::empty(), smart_rows(q, s, sr.tables@.len())),
                        ),
                        given: q.given,
                        untold: false,
                        sorted: false,
                        beside: None,
                    }
                } else {
                    Tabled {
                        columns: tag_first(common(legs), tag),
                        open: true,
                        stored: shown.stored,
                        may: in_any_order(
                            loosely(shown.may, shown.stored, tag_first(common(legs), tag)),
                        ),
                        given: q.given,
                        untold: false,
                        sorted: false,
                        beside: None,
                    }
                }
            } else {
                with_rows(shown, in_any_order(as_read(shown.stored, shown.may)))
            }
        },
        _ => boxed_table(q, "search"@, Seq::empty()),
    }
}

} // verus!
