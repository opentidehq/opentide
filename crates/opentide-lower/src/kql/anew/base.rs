//! The table that the plan of an `mv-apply` starts from (#5243): one row, of the columns that
//! the query writes, each with what the `apply` passes in for the row it runs for.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, as_map};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, column, one, over};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::datatable::{
    all_own, cell_gives, cells_set, lemma_reads_rows, lemma_row_fits, lemma_under_its_name,
    lemma_written_rows,
};
use super::super::frame::known;
use super::super::meaning::tables::rows::exactly;
use super::super::meaning::tables::{columns_of, named_apart};
use super::super::meaning::{Asked, Tabled, kept_as};
use super::super::staged::{all_fit, bare_rows, fits_row, gives, gives_so, runs, stood};
use super::super::types::Type;
use super::super::unnamed::rows_alike;
use super::super::unnamed_stages::shapes_alike;
use super::param_of;
use crate::form::{Term, Value as _};
use crate::made::nodes::{each_row, is_node};
use crate::made::{each, says_plan, says_term};
use crate::told::applied::{lemma_column_there, lemma_over_in_order, lemma_over_map};

verus! {

// ------------------------------------------------------------------ the one row
/// What a row has under each of some columns.
pub(in crate::kql) open spec fn cells_of(columns: Seq<(String, Type)>, row: Record) -> Seq<Value> {
    Seq::new(columns.len(), |c: int| column(Value::Map(row), columns[c].0@))
}

/// The row of those alone.
pub(in crate::kql) open spec fn part_of(columns: Seq<(String, Type)>, row: Record) -> Record {
    over(Seq::empty(), cells_set(columns, cells_of(columns, row), columns.len()))
}

/// Whether the parameters have what the row has under each of these columns.
pub(in crate::kql) open spec fn passes(
    params: Map<Text, Value>,
    columns: Seq<(String, Type)>,
    row: Record,
) -> bool {
    forall|c: int|
        0 <= c < columns.len() ==> params.contains_key(param_of((#[trigger] columns[c]).0@))
            && params[param_of(columns[c].0@)] == column(Value::Map(row), columns[c].0@)
}

/// The table of this row alone, which has these columns of `t`, where the parameters are these.
pub(in crate::kql) open spec fn one_of(
    t: Tabled,
    columns: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
) -> Tabled {
    Tabled {
        columns: known(columns),
        may: exactly(Ok(seq![part_of(columns, row)])),
        beside: Some(params),
        ..t
    }
}

/// The names of the columns.
pub(in crate::kql) open spec fn names_in(columns: Seq<(String, Type)>) -> ISet<Text> {
    ISet::new(
        |name: Text| exists|c: int| 0 <= c < columns.len() && (#[trigger] columns[c]).0@ == name,
    )
}

/// The row has each of the columns as the whole row does.
pub(in crate::kql) proof fn lemma_part(columns: Seq<(String, Type)>, row: Record, c: int)
    requires
        named_apart(columns),
        0 <= c < columns.len(),
    ensures
        column(Value::Map(part_of(columns, row)), columns[c].0@) == column(
            Value::Map(row),
            columns[c].0@,
        ),
{
    let set = cells_set(columns, cells_of(columns, row), columns.len());
    let none: Record = Seq::empty();
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    assert(set[c] == (columns[c].0@, column(Value::Map(row), columns[c].0@)));
    lemma_under_its_name(set, c);
    lemma_column_there(over(none, set), columns[c].0@);
}

/// Such a table is alike under the names of its columns.
pub(in crate::kql) proof fn lemma_one_alike(
    t: Tabled,
    columns: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        named_apart(columns),
        t.stored == Map::<Text, Text>::empty(),
        forall|c: int|
            0 <= c < columns.len() ==> super::super::meaning::found(
                t.columns,
                (#[trigger] columns[c]).0@,
            ) == Some(columns[c].1),
    ensures
        shapes_alike(one_of(t, columns, row, params), t, names_in(columns)),
        rows_alike(part_of(columns, row), row, t.stored, names_in(columns)),
{
    let n = names_in(columns);
    let mine = known(columns);
    assert forall|name: Text| #[trigger] n.contains(name) implies super::super::meaning::found(
        mine,
        name,
    ) == super::super::meaning::found(t.columns, name) && column(
        Value::Map(part_of(columns, row)),
        kept_as(t.stored, name),
    ) == column(Value::Map(row), kept_as(t.stored, name)) by {
        let c = choose|c: int| 0 <= c < columns.len() && (#[trigger] columns[c]).0@ == name;
        lemma_part(columns, row, c);
        assert(mine[c] == (name, columns[c].1));
        lemma_found_once(mine, c);
    }
}

/// A column is found where no other has its name.
pub(in crate::kql) proof fn lemma_found_once(columns: Seq<(Text, Type)>, c: int)
    requires
        0 <= c < columns.len(),
        forall|i: int, j: int|
            0 <= i < j < columns.len() ==> (#[trigger] columns[i]).0 != (#[trigger] columns[j]).0,
    ensures
        super::super::meaning::found(columns, columns[c].0) == Some(columns[c].1),
    decreases columns.len(),
{
    if c > 0 {
        let rest = columns.drop_first();
        assert(rest[c - 1] == columns[c]);
        assert(columns[0].0 != columns[c].0);
        lemma_found_once(rest, c - 1);
    }
}

// ------------------------------------------------------------------ the plan
/// The cells of such a row: the parameter of each column.
pub(in crate::kql) open spec fn passes_cells(
    cells: Seq<Term>,
    columns: Seq<(String, Type)>,
) -> bool {
    &&& cells.len() == columns.len()
    &&& forall|c: int, x: means_as::Term|
        0 <= c < cells.len() && #[trigger] says_term(cells[c].formal(), x) ==> x
            == means_as::Term::Param(param_of(columns[c].0@))
}

/// The `values` of the parameters gives the one row.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_one_stands(
    j: Json,
    names: Seq<String>,
    columns: Seq<(String, Type)>,
    cells: Vec<Term>,
    named: Seq<(Text, Json)>,
    q: Asked,
    t: Tabled,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        is_node(j, "values"@, seq![("columns"@, each(names)), ("rows"@, each_row(seq![cells]))]),
        names.len() == columns.len(),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i])@ == columns[i].0@,
        passes_cells(cells@, columns),
        passes(params, columns, row),
        named_apart(columns),
        all_own(columns),
        t.stored == Map::<Text, Text>::empty(),
        forall|c: int|
            0 <= c < columns.len() ==> super::super::meaning::found(
                t.columns,
                (#[trigger] columns[c]).0@,
            ) == Some(columns[c].1),
        fits_row(q, t, row),
        forall|c: int| 0 <= c < columns.len() ==> q.names.contains((#[trigger] columns[c]).0@),
    ensures
        gives(j, named, q, one_of(t, columns, row, params)),
{
    reveal(gives);
    let u = one_of(t, columns, row, params);
    let rows = seq![cells];
    let values = seq![cells_of(columns, row)];
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        lemma_reads_rows(j, p, names, columns, rows);
        if let means_as::Plan::Values { rows: read, .. } = p {
            assert forall|r: int, c: int|
                0 <= r < rows.len() && 0 <= c < columns.len() implies #[trigger] cell_gives(
                w,
                read,
                at,
                r,
                c,
            ) == Ok::<Value, Stop>(values[r][c]) by {
                assert(read[r].len() == rows[r]@.len());
                assert(says_term(rows[r]@[c].formal(), read[r][c]));
                assert(read[r][c] == means_as::Term::Param(param_of(columns[c].0@)));
                let here = at.part(9).part(r as nat).part(c as nat);
                assert(here.params == params);
                crate::told::fields::lemma_param_gives(
                    w,
                    param_of(columns[c].0@),
                    here,
                    values[r][c],
                );
                reveal(opentide_semantics::meaning::term);
            }
            lemma_written_rows(w, p, at, columns, rows, values);
            assert(Seq::new(
                rows.len(),
                |r: int| over(Seq::empty(), cells_set(columns, values[r], columns.len())),
            ) =~= seq![part_of(columns, row)]);
        }
        assert forall|c: int|
            0 <= c < columns.len() && (#[trigger] columns[c]).1 == Type::Str implies !(one(
            cells_of(columns, row)[c],
        ) is Missing) by {
            let name = columns[c].0@;
            assert(super::super::meaning::found(t.columns, name) == Some(Type::Str));
            assert(kept_as(t.stored, name) == name);
            lemma_column_there(row, name);
        }
        lemma_row_fits(
            q,
            Tabled { columns: columns_of(columns), ..u },
            columns,
            cells_of(columns, row),
        );
        assert(fits_row(q, u, part_of(columns, row)));
    }
}

} // verus!
