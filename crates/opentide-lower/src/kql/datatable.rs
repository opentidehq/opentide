//! What a `datatable` gives (#5243): the rows that the query writes, each value converted to
//! its column's type, as [`written_table`] says.
//!
//! What is asked of the values ([`covers_written`]): the walk of each is proved, each means the
//! same whatever row is at hand, and none stops or is a null in a `string` column.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Crumb, Fate, Scope, Stop, Tuple, as_map, each_row as rows_in_turn};
use opentide_semantics::equation::values_is;
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term, terms, written};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::unbacked;
use opentide_semantics::value::{Record, Text, Value, in_order, one, over};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

use super::Kql;

use super::frame::{
    asked, covered, goes_on, had_room, is_converted, is_nothing, known, lemma_given_here,
    means_term, walks_terms,
};
use super::meaning::tables::rows::has_column;
use super::meaning::tables::{
    are_outcomes, columns_of, named_apart, row_of_cells, rows_from, rows_of_cells, source,
    written_cells, written_table,
};
use super::meaning::values::{as_written, asks, converted};
use super::meaning::{
    Asked, Tabled, constant, found, kept_as, loose, outside, type_of, value, whole_type,
};
use super::own::constant_in;
use super::scalar::Row;
use super::sourced::{knows, lemma_as_map_last, makes, walks_source};
use super::staged::{
    all_apart, all_fit, at_work, bare, bare_rows, fits_row, gives, gives_so, sees, stood,
};
use super::tree::{Expr, Primary, Source};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::{each_row, is_node, lemma_values_says, rows_say, values_says};
use crate::made::{each, says_plan, says_term, terms_say};
use crate::told::applied::{lemma_over_in_order, lemma_over_map};
use crate::told::outcomes::{Comes, comes, worth_any};
use crate::told::plans::lemma_node;
use crate::told::{alike, lemma_each, lemma_each_one};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what is covered
/// What a value is asked of that stands outside every row, whatever row is at hand.
pub(in crate::kql) open spec fn beside(q: Asked, row: Record) -> Asked {
    Asked { row, ..outside(q) }
}

/// Whether the walk of a value is proved, and it means the same whatever row is at hand.
pub(in crate::kql) open spec fn covers_anywhere(q: Asked, e: Expr) -> bool {
    forall|row: Record|
        {
            let here = #[trigger] beside(q, row);
            &&& covered(here, e)
            &&& value(here, e) == value(outside(q), e)
            &&& type_of(here, e) == type_of(outside(q), e)
            &&& constant(here, e) == constant(outside(q), e)
        }
}

/// What a value comes to in a column of this type.
pub(in crate::kql) open spec fn cell(q: Asked, e: Expr, ty: Type) -> Comes {
    let (here, from) = (outside(q), type_of(outside(q), e));
    as_written(converted(here, value(here, e), from, ty), from, ty, constant(here, e))
}

/// Whether none of these stops, and none is a null in a `string` column.
pub(in crate::kql) open spec fn cell_fits(ty: Type, may: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger]
        may(f) ==> (f matches Ok(v) && (ty == Type::Str ==> !(one(v) is Missing)))
}

/// Whether each column is kept under its own name.
pub(in crate::kql) open spec fn all_own(columns: Seq<(String, Type)>) -> bool {
    forall|i: int| 0 <= i < columns.len() ==> doubled((#[trigger] columns[i]).0@) == columns[i].0@
}

/// Whether the proof covers a `datatable` of these columns and values.
pub(in crate::kql) open spec fn covers_written(
    q: Asked,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
) -> bool {
    &&& columns.len() > 0
    &&& values.len() % columns.len() == 0
    &&& named_apart(columns)
    &&& all_own(columns)
    &&& forall|i: int|
        0 <= i < values.len() ==> {
            &&& covers_anywhere(q, #[trigger] values[i])
            &&& goes_as(type_of(outside(q), values[i]), columns[i % columns.len() as int].1)
            &&& cell_fits(
                columns[i % columns.len() as int].1,
                cell(q, values[i], columns[i % columns.len() as int].1),
            )
        }
}

/// Whether a value of this type is one of that type without a row of the profile.
pub(in crate::kql) open spec fn goes_as(from: Type, to: Type) -> bool {
    from == to || loose(to) || (whole_type(from) && (to == Type::Long || to == Type::Real))
}

/// Such a value is the same whatever row is at hand.
proof fn lemma_goes_as(a: Asked, b: Asked, v: Comes, from: Type, to: Type)
    requires
        goes_as(from, to),
    ensures
        converted(a, v, from, to) == converted(b, v, from, to),
{
}

/// Cells are converted by the profile that the lowering follows, and by nothing else of it.
proof fn lemma_same_cells(
    a: Kql,
    b: Kql,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
)
    requires
        cells_of(a, columns, made, rows, Seq::empty()),
        a.s.follows() == b.s.follows(),
    ensures
        cells_of(b, columns, made, rows, Seq::empty()),
{
    reveal(cells_of);
}

/// Before the first value no row is there.
pub(in crate::kql) proof fn lemma_no_cells(
    k: Kql,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
)
    ensures
        cells_of(k, columns, made, Seq::empty(), Seq::empty()),
{
    reveal(cells_of);
}

// ------------------------------------------------------------------ what the lowering makes
/// The cell of a row at a column, of so many to a row.
pub(in crate::kql) open spec fn place(row: int, column: int, width: int) -> int {
    row * width + column
}

/// Whether the cells of some rows are these values, each converted to its column's type: the
/// rows that are full, and the one that is begun.
#[verifier::opaque]
pub(in crate::kql) open spec fn cells_of(
    k: Kql,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
    begun: Seq<Term>,
) -> bool {
    let (say, width) = (k.s.follows().says().rows, columns.len() as int);
    &&& forall|r: int, c: int|
        0 <= r < rows.len() && 0 <= c < width ==> is_converted(
            say,
            made[#[trigger] place(r, c, width)].0,
            made[place(r, c, width)].1,
            columns[c].1,
            rows[r]@[c],
        )
    &&& forall|c: int|
        0 <= c < begun.len() ==> is_converted(
            say,
            made[#[trigger] place(rows.len() as int, c, width)].0,
            made[place(rows.len() as int, c, width)].1,
            columns[c].1,
            begun[c],
        )
    &&& forall|r: int| 0 <= r < rows.len() ==> (#[trigger] rows[r])@.len() == width
}

/// Whether a pipeline begins with this `datatable`.
pub(in crate::kql) open spec fn is_written(
    of: Source,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
) -> bool {
    of.is matches Primary::Written(c, v) && c@ == columns && v@ == values
}

/// A cell's place says its row and its column.
pub(in crate::kql) proof fn lemma_place(row: int, column: int, width: int)
    requires
        0 <= column < width,
        0 <= row,
    ensures
        place(row, column, width) / width == row,
        place(row, column, width) % width == column,
        0 <= place(row, column, width),
{
    assert(0 <= row * width) by (nonlinear_arith)
        requires
            0 <= row,
            0 < width,
    ;
    lemma_fundamental_div_mod_converse(place(row, column, width), width, row, column);
}

/// The place after a cell's, and the first of the next row.
pub(in crate::kql) proof fn lemma_place_next(row: int, column: int, width: int)
    ensures
        place(row, column + 1, width) == place(row, column, width) + 1,
        place(row + 1, 0, width) == place(row, width, width),
{
    assert((row + 1) * width == row * width + width) by (nonlinear_arith);
}

/// It is one of the cells of so many rows.
proof fn lemma_place_within(row: int, column: int, width: int, rows: int)
    requires
        0 <= column < width,
        0 <= row < rows,
    ensures
        0 <= place(row, column, width) < rows * width,
{
    lemma_place(row, column, width);
    assert((row + 1) * width <= rows * width) by (nonlinear_arith)
        requires
            row + 1 <= rows,
            0 < width,
    ;
    assert((row + 1) * width == row * width + width) by (nonlinear_arith);
}

/// One more cell in the row that is begun, which then may be full.
pub(in crate::kql) proof fn lemma_one_more_cell(
    k: Kql,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
    begun: Seq<Term>,
    full: Vec<Term>,
)
    requires
        cells_of(k, columns, made, rows, full@),
        full@.len() == columns.len(),
    ensures
        cells_of(k, columns, made, rows.push(full), Seq::empty()),
{
    reveal(cells_of);
    let more = rows.push(full);
    let (say, width) = (k.s.follows().says().rows, columns.len() as int);
    assert forall|r: int, c: int| 0 <= r < more.len() && 0 <= c < width implies is_converted(
        say,
        made[#[trigger] place(r, c, width)].0,
        made[place(r, c, width)].1,
        columns[c].1,
        more[r]@[c],
    ) by {
        if r < rows.len() {
            assert(more[r] == rows[r]);
        } else {
            assert(more[r] == full);
            assert(place(r, c, width) == place(rows.len() as int, c, width));
        }
    }
    assert forall|r: int| 0 <= r < more.len() implies (#[trigger] more[r])@.len() == width by {
        if r < rows.len() {
            assert(more[r] == rows[r]);
        }
    }
}

/// One more cell in the row that is begun.
pub(in crate::kql) proof fn lemma_a_cell_more(
    k: Kql,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
    begun: Seq<Term>,
    one: Term,
)
    requires
        cells_of(k, columns, made, rows, begun),
        is_converted(
            k.s.follows().says().rows,
            made[place(rows.len() as int, begun.len() as int, columns.len() as int)].0,
            made[place(rows.len() as int, begun.len() as int, columns.len() as int)].1,
            columns[begun.len() as int].1,
            one,
        ),
    ensures
        cells_of(k, columns, made, rows, begun.push(one)),
{
    reveal(cells_of);
    let (say, width) = (k.s.follows().says().rows, columns.len() as int);
    let more = begun.push(one);
    assert forall|c: int| 0 <= c < more.len() implies is_converted(
        say,
        made[#[trigger] place(rows.len() as int, c, width)].0,
        made[place(rows.len() as int, c, width)].1,
        columns[c].1,
        more[c],
    ) by {
        if c < begun.len() {
            assert(more[c] == begun[c]);
        }
    }
}

/// Values that fill whole rows leave none begun.
pub(in crate::kql) proof fn lemma_all_full(rows: int, begun: int, width: int, all: int)
    requires
        0 <= begun < width,
        0 <= rows,
        place(rows, begun, width) == all,
        all % width == 0,
    ensures
        begun == 0,
        rows == all / width,
{
    lemma_place(rows, begun, width);
}

/// One more column with a name of its own.
pub(in crate::kql) proof fn lemma_one_more_apart(columns: Seq<(String, Type)>, i: int)
    requires
        0 <= i < columns.len(),
        named_apart(columns.take(i)),
        columns[i].0@.len() > 0,
        !has_column(known(columns).take(i), columns[i].0@),
    ensures
        named_apart(columns.take(i + 1)),
{
    let more = columns.take(i + 1);
    let less = columns.take(i);
    let before = known(columns).take(i);
    assert forall|j: int| 0 <= j < i implies (#[trigger] columns[j]).0@ != columns[i].0@ by {
        assert(before[j].0 == columns[j].0@);
    }
    assert forall|a: int| 0 <= a < more.len() implies (#[trigger] more[a]).0@.len() > 0 by {
        if a < i {
            assert(more[a] == less[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies (#[trigger] more[a]).0@ != (
    #[trigger] more[b]).0@ by {
        assert(more[a] == columns[a] && less[a] == columns[a]);
        if b < i {
            assert(less[b] == more[b]);
        }
    }
}

/// A column without a name, or with that of one before it.
pub(in crate::kql) proof fn lemma_no_more_apart(columns: Seq<(String, Type)>, i: int)
    requires
        0 <= i < columns.len(),
        columns[i].0@.len() == 0 || has_column(known(columns).take(i), columns[i].0@),
    ensures
        !named_apart(columns),
{
    let before = known(columns).take(i);
    if has_column(before, columns[i].0@) {
        let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j]).0 == columns[i].0@;
        assert(columns[j].0@ == columns[i].0@);
    }
}

// ------------------------------------------------------------------ the rows
/// The first `k` columns of a row with their values.
pub(in crate::kql) open spec fn cells_set(
    columns: Seq<(String, Type)>,
    values: Seq<Value>,
    k: nat,
) -> Record {
    Seq::new(k, |c: int| (columns[c].0@, values[c]))
}

/// A row of cells none of which stops.
proof fn lemma_a_row(
    columns: Seq<(String, Type)>,
    cells: Seq<Fate<Value>>,
    row: nat,
    values: Seq<Value>,
    k: nat,
)
    requires
        k <= columns.len(),
        all_own(columns),
        forall|c: int|
            0 <= c < k ==> {
                let at = #[trigger] place(row as int, c, columns.len() as int);
                &&& 0 <= at < cells.len()
                &&& cells[at] == Ok::<Value, Stop>(values[c])
            },
    ensures
        row_of_cells(columns, cells, row, k) == Ok::<Record, Stop>(
            over(Seq::empty(), cells_set(columns, values, k)),
        ),
    decreases k,
{
    let set = cells_set(columns, values, k);
    if k > 0 {
        let less = (k - 1) as nat;
        lemma_a_row(columns, cells, row, values, less);
        assert(set.drop_last() =~= cells_set(columns, values, less));
        assert(place(row as int, less as int, columns.len() as int) == row * columns.len() + less);
        assert(doubled(columns[less as int].0@) == columns[less as int].0@);
        assert(set.last() == (columns[less as int].0@, values[less as int]));
    }
}

/// Rows of cells none of which stops.
proof fn lemma_rows(
    columns: Seq<(String, Type)>,
    cells: Seq<Fate<Value>>,
    values: Seq<Seq<Value>>,
    n: nat,
)
    requires
        n <= values.len(),
        all_own(columns),
        forall|r: int, c: int|
            0 <= r < n && 0 <= c < columns.len() ==> {
                let at = #[trigger] place(r, c, columns.len() as int);
                &&& 0 <= at < cells.len()
                &&& cells[at] == Ok::<Value, Stop>(values[r][c])
            },
    ensures
        rows_of_cells(columns, cells, n) == Ok::<Seq<Record>, Stop>(
            Seq::new(n, |r: int| over(Seq::empty(), cells_set(columns, values[r], columns.len()))),
        ),
    decreases n,
{
    let of = |r: int| over(Seq::empty(), cells_set(columns, values[r], columns.len()));
    if n == 0 {
        assert(Seq::new(n, of) =~= Seq::<Record>::empty());
    } else {
        let less = (n - 1) as nat;
        lemma_rows(columns, cells, values, less);
        lemma_a_row(columns, cells, less, values[less as int], columns.len());
        assert(Seq::new(less, of).push(of(less as int)) =~= Seq::new(n, of));
    }
}

/// What a name stands for in a record each name of which is there once.
pub(in crate::kql) proof fn lemma_under_its_name(set: Record, i: int)
    requires
        0 <= i < set.len(),
        forall|a: int, b: int|
            0 <= a < b < set.len() ==> (#[trigger] set[a]).0 != (#[trigger] set[b]).0,
    ensures
        as_map(set).contains_key(set[i].0),
        as_map(set)[set[i].0] == set[i].1,
    decreases set.len(),
{
    lemma_as_map_last(set, set[i].0);
    if i < set.len() - 1 {
        let rest = set.drop_last();
        assert(rest[i] == set[i]);
        lemma_under_its_name(rest, i);
    }
}

/// The column of a type that is found is one of those with the name.
pub(in crate::kql) proof fn lemma_found_among(columns: Seq<(Text, Type)>, name: Text) -> (i: int)
    requires
        found(columns, name) is Some,
    ensures
        0 <= i < columns.len(),
        columns[i].0 == name,
        columns[i].1 == found(columns, name)->0,
    decreases columns.len(),
{
    if columns[0].0 == name {
        0
    } else {
        let rest = columns.drop_first();
        let i = lemma_found_among(rest, name);
        assert(rest[i] == columns[i + 1]);
        i + 1
    }
}

/// A row of such cells has the texts that its `string` columns say.
pub(in crate::kql) proof fn lemma_row_fits(
    q: Asked,
    t: Tabled,
    columns: Seq<(String, Type)>,
    values: Seq<Value>,
)
    requires
        named_apart(columns),
        all_own(columns),
        t.columns == columns_of(columns),
        t.stored == Map::<Text, Text>::empty(),
        forall|c: int|
            0 <= c < columns.len() && (#[trigger] columns[c]).1 == Type::Str ==> !(one(
                values[c],
            ) is Missing),
    ensures
        fits_row(q, t, over(Seq::empty(), cells_set(columns, values, columns.len()))),
{
    let set = cells_set(columns, values, columns.len());
    let none: Record = Seq::empty();
    let row = over(none, set);
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    assert forall|name: Text| #[trigger]
        found(t.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        row,
    ).contains_key(kept_as(t.stored, name)) && !(one(
        as_map(row)[kept_as(t.stored, name)],
    ) is Missing) by {
        let i = lemma_found_among(t.columns, name);
        assert(t.columns[i] == (columns[i].0@, columns[i].1));
        assert(doubled(columns[i].0@) == columns[i].0@);
        assert(set[i] == (name, values[i]));
        lemma_under_its_name(set, i);
    }
}

// ------------------------------------------------------------------ the plan
/// Names are read as they are written.
proof fn lemma_names_read(of: Seq<String>)
    ensures
        form::names(each(of)) matches Some(names) ==> names == of.map_values(|n: String| n@),
{
    if let Some(names) = form::names(each(of)) {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] names[i] == of[i]@ by {
            assert(each(of)->List_0[i] == formal::Json::Str(of[i]@));
        }
        assert(names =~= of.map_values(|n: String| n@));
    }
}

/// What such a plan is read as: its columns, and its cells in their rows.
pub(in crate::kql) open spec fn reads_rows(
    p: means_as::Plan,
    columns: Seq<(String, Type)>,
    rows: Seq<Vec<Term>>,
) -> bool {
    p matches means_as::Plan::Values { columns: names, rows: read } && {
        &&& names == Seq::new(columns.len(), |c: int| columns[c].0@)
        &&& read.len() == rows.len()
        &&& forall|r: int|
            0 <= r < rows.len() ==> (#[trigger] read[r]).len() == rows[r]@.len() && forall|c: int|
                0 <= c < rows[r]@.len() ==> says_term(rows[r]@[c].formal(), #[trigger] read[r][c])
    }
}

/// The plan that the lowering writes is read so.
pub(in crate::kql) proof fn lemma_reads_rows(
    j: formal::Json,
    p: means_as::Plan,
    names: Seq<String>,
    columns: Seq<(String, Type)>,
    rows: Seq<Vec<Term>>,
)
    requires
        says_plan(j, p),
        is_node(j, "values"@, seq![("columns"@, each(names)), ("rows"@, each_row(rows))]),
        names.len() == columns.len(),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i])@ == columns[i].0@,
    ensures
        reads_rows(p, columns, rows),
{
    reveal_strlit("node");
    reveal_strlit("columns");
    reveal_strlit("rows");
    assert("node"@.len() == 4 && "columns"@.len() == 7 && "rows"@.len() == 4);
    assert("node"@[0] == 'n' && "rows"@[0] == 'r');
    let of = seq![("columns"@, each(names)), ("rows"@, each_row(rows))];
    lemma_node(j, "values"@, of);
    assert(of[0].0 == "columns"@ && of[1].0 == "rows"@);
    assert(get(j, of[0].0) == Some(of[0].1));
    assert(get(j, of[1].0) == Some(of[1].1));
    lemma_values_says(j, p);
    lemma_names_read(names);
    if let means_as::Plan::Values { columns: read_names, rows: read } = p {
        assert(read_names =~= Seq::new(columns.len(), |c: int| columns[c].0@));
        let all = each_row(rows)->List_0;
        assert forall|r: int| 0 <= r < rows.len() implies (#[trigger] read[r]).len()
            == rows[r]@.len() && forall|c: int|
            0 <= c < rows[r]@.len() ==> says_term(rows[r]@[c].formal(), #[trigger] read[r][c]) by {
            assert(all[r] == each(rows[r]@));
            assert(terms_say(all[r], read[r]));
            assert forall|c: int| 0 <= c < rows[r]@.len() implies says_term(
                rows[r]@[c].formal(),
                #[trigger] read[r][c],
            ) by {
                assert(each(rows[r]@)->List_0[c] == rows[r]@[c].formal());
            }
        }
    }
}

/// What a cell's term gives, where a plan stands at `at`.
pub(in crate::kql) open spec fn cell_gives(
    w: World,
    read: Seq<Seq<means_as::Term>>,
    at: Scope,
    r: int,
    c: int,
) -> Fate<Value> {
    term(w, read[r][c], at.part(9).part(r as nat).part(c as nat))
}

/// The table of a plan whose cells never stop.
pub(in crate::kql) proof fn lemma_written_rows(
    w: World,
    p: means_as::Plan,
    at: Scope,
    columns: Seq<(String, Type)>,
    rows: Seq<Vec<Term>>,
    values: Seq<Seq<Value>>,
)
    requires
        reads_rows(p, columns, rows),
        values.len() == rows.len(),
        forall|r: int|
            0 <= r < rows.len() ==> (#[trigger] values[r]).len() == columns.len() && rows[r]@.len()
                == columns.len(),
        p matches means_as::Plan::Values { rows: read, .. } && forall|r: int, c: int|
            0 <= r < rows.len() && 0 <= c < columns.len() ==> #[trigger] cell_gives(
                w,
                read,
                at,
                r,
                c,
            ) == Ok::<Value, Stop>(values[r][c]),
    ensures
        table(w, p, at) matches Ok(of) && bare_rows(of) == Seq::new(
            rows.len(),
            |r: int| over(Seq::empty(), cells_set(columns, values[r], columns.len())),
        ),
{
    values_is(w, p, at);
    reveal(written);
    reveal(terms);
    if let means_as::Plan::Values { columns: names, rows: read } = p {
        let own = at.part(9);
        let of = |r: int| over(Seq::empty(), cells_set(columns, values[r], columns.len()));
        let tuples = Seq::new(rows.len(), |r: int| Tuple { row: of(r), behind: Set::empty() });
        let f = |i: int|
            if 0 <= i < read.len() {
                match terms(w, read[i], own.part(i as nat)) {
                    Err(stop) => Err(stop),
                    Ok(values) => Ok(
                        unbacked(
                            seq![
                                over(
                                    Seq::empty(),
                                    Seq::new(names.len(), |c: int| (names[c], values[c])),
                                ),
                            ],
                        ),
                    ),
                }
            } else {
                Ok(Seq::empty())
            };
        assert forall|r: int| 0 <= r < rows.len() implies #[trigger] f(r) == Ok::<Seq<Tuple>, Stop>(
            seq![tuples[r]],
        ) by {
            let here = own.part(r as nat);
            let g = |i: int|
                if 0 <= i < read[r].len() {
                    term(w, read[r][i], here.part(i as nat))
                } else {
                    Ok(Value::Missing)
                };
            lemma_each(read[r].len(), g);
            assert(terms(w, read[r], here) == opentide_semantics::env::each(read[r].len(), g));
            assert forall|c: int| 0 <= c < read[r].len() implies (#[trigger] g(c)) == Ok::<
                Value,
                Stop,
            >(values[r][c]) by {
                assert(cell_gives(w, read, at, r, c) == Ok::<Value, Stop>(values[r][c]));
            }
            let got = terms(w, read[r], here)->Ok_0;
            assert(got =~= values[r]) by {
                assert forall|c: int| 0 <= c < got.len() implies #[trigger] got[c]
                    == values[r][c] by {
                    assert(g(c) == Ok::<Value, Stop>(got[c]));
                }
            }
            assert(Seq::new(names.len(), |c: int| (names[c], got[c])) =~= cells_set(
                columns,
                values[r],
                columns.len(),
            ));
            assert(unbacked(seq![of(r)]) =~= seq![tuples[r]]);
        }
        lemma_each_one(rows.len(), f, tuples);
        assert(tuples.take(rows.len() as int) =~= tuples);
        assert forall|g: spec_fn(int) -> Fate<Seq<Tuple>>|
            (forall|i: int| #[trigger] g(i) == f(i)) implies #[trigger] rows_in_turn(read.len(), g)
            == rows_in_turn(read.len(), f) by {
            assert(g =~= f);
        }
        assert(bare_rows(tuples) =~= Seq::new(rows.len(), of));
    }
}

/// A value that is converted comes to what the conversion makes of its outcomes.
proof fn lemma_goes_over(
    q: Asked,
    w: World,
    at: Scope,
    made: (Term, Type),
    ty: Type,
    r: Term,
    may: Comes,
)
    requires
        asks(q, w, at),
        worth_any(w, made.0, at, may),
        is_converted(q.rows, made.0, made.1, ty, r),
    ensures
        worth_any(
            w,
            r,
            at,
            as_written(converted(q, may, made.1, ty), made.1, ty, constant_in(made.0)),
        ),
{
}

/// What is said of every place like this one is said of this one.
pub(in crate::kql) proof fn lemma_comes_here(
    w: World,
    r: Term,
    x: means_as::Term,
    at: Scope,
    may: Comes,
)
    requires
        worth_any(w, r, at, may),
        says_term(r.formal(), x),
    ensures
        may(term(w, x, at)),
{
    reveal(comes);
    assert(comes(w, x, at, may));
    assert(alike(at, at));
}

/// What a cell comes to where a plan stands.
proof fn lemma_a_cell(
    q: Asked,
    w: World,
    here: Scope,
    e: Expr,
    ty: Type,
    made: (Term, Type),
    r: Term,
    x: means_as::Term,
)
    requires
        sees(q, w),
        bare(here),
        covers_anywhere(q, e),
        goes_as(type_of(outside(q), e), ty),
        means_term(made, beside(q, here.row), w, here, e),
        is_converted(q.rows, made.0, made.1, ty, r),
        says_term(r.formal(), x),
    ensures
        cell(q, e, ty)(term(w, x, here)),
{
    let of = beside(q, here.row);
    assert(asks(of, w, here));
    assert(worth_any(w, made.0, here, value(of, e)));
    lemma_goes_as(of, outside(q), value(of, e), made.1, ty);
    lemma_goes_over(of, w, here, made, ty, r, value(of, e));
    assert(constant_in(made.0) == constant(outside(q), e));
    lemma_comes_here(w, r, x, here, cell(q, e, ty));
}

/// What the lowering makes of one value is what it means.
proof fn lemma_cell_there(
    k: Kql,
    after: Kql,
    row: Row,
    row1: Row,
    q: Asked,
    w: World,
    p: means_as::Plan,
    at: Scope,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
    r: int,
    c: int,
)
    requires
        covers_written(q, columns, values),
        knows(k, q),
        is_nothing(row),
        walks_terms(k, row, after, row1, values, made),
        had_room(k, after),
        cells_of(k, columns, made, rows, Seq::empty()),
        reads_rows(p, columns, rows),
        super::frame::plans_said(after.s.named(), w),
        sees(q, w),
        bare(at),
        0 <= r < rows.len(),
        0 <= c < columns.len(),
        0 <= place(r, c, columns.len() as int) < values.len(),
    ensures
        cell(q, values[place(r, c, columns.len() as int)], columns[c].1)(
            cell_gives(w, p->Values_rows, at, r, c),
        ),
{
    reveal(cells_of);
    let width = columns.len() as int;
    let read = p->Values_rows;
    let i = place(r, c, width);
    lemma_place(r, c, width);
    let here = at.part(9).part(r as nat).part(c as nat);
    let of = beside(q, here.row);
    assert(known(row.columns@) =~= of.columns);
    lemma_given_here(k.given@, q.given, q, here.row, k.s.named());
    super::sourced::lemma_at_hand(k, q);
    assert(asked(k, row, of));
    assert(asks(of, w, here));
    assert forall|j: int| 0 <= j < values.len() implies covered(of, #[trigger] values[j]) by {
        assert(covers_anywhere(q, values[j]));
    }
    assert(goes_with(unbound(q), k, after));
    assert(super::frame::ready(of, w, k, after));
    assert(means_term(made[i], of, w, here, values[i]));
    assert(says_term(rows[r]@[c].formal(), read[r][c]));
    lemma_a_cell(q, w, here, values[i], columns[c].1, made[i], rows[r]@[c], read[r][c]);
}

/// What the cells of a plan give, one row after the other.
spec fn cells_at(w: World, p: means_as::Plan, at: Scope, n: nat, width: nat) -> Seq<Fate<Value>> {
    Seq::new(n, |i: int| cell_gives(w, p->Values_rows, at, i / width as int, i % width as int))
}

/// What the lowering makes of its values is what they mean.
#[verifier::spinoff_prover]
proof fn lemma_values_give(
    k: Kql,
    after: Kql,
    row: Row,
    row1: Row,
    q: Asked,
    w: World,
    p: means_as::Plan,
    at: Scope,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
)
    requires
        covers_written(q, columns, values),
        knows(k, q),
        is_nothing(row),
        walks_terms(k, row, after, row1, values, made),
        had_room(k, after),
        cells_of(k, columns, made, rows, Seq::empty()),
        rows.len() == values.len() / columns.len(),
        reads_rows(p, columns, rows),
        super::frame::plans_said(after.s.named(), w),
        sees(q, w),
        bare(at),
    ensures
        rows.len() * columns.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> {
                let (f, ty) = (#[trigger]
                    cells_at(w, p, at, values.len(), columns.len())[i],
                    columns[i % columns.len() as int].1,
                );
                &&& cell(q, values[i], ty)(f)
                &&& f is Ok
                &&& ty == Type::Str ==> !(one(f->Ok_0) is Missing)
            },
{
    reveal(cells_of);
    let width = columns.len() as int;
    let read = p->Values_rows;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(values.len() as int, width);
    assert(rows.len() * width == values.len()) by (nonlinear_arith)
        requires
            values.len() == width * (values.len() as int / width) + values.len() as int % width,
            values.len() as int % width == 0,
            rows.len() == values.len() as int / width,
    ;
    let cells = cells_at(w, p, at, values.len(), columns.len());
    assert forall|r: int, c: int| 0 <= r < rows.len() && 0 <= c < width implies {
        let i = #[trigger] place(r, c, width);
        &&& 0 <= i < values.len()
        &&& cells[i] == cell_gives(w, read, at, r, c)
        &&& cell(q, values[i], columns[c].1)(cells[i])
    } by {
        lemma_place(r, c, width);
        lemma_place_within(r, c, width, rows.len() as int);
        lemma_cell_there(k, after, row, row1, q, w, p, at, columns, values, made, rows, r, c);
    }
    assert forall|i: int| 0 <= i < values.len() implies cell(q, values[i], columns[i % width].1)(
        #[trigger] cells[i],
    ) && cells[i] is Ok && (columns[i % width].1 == Type::Str ==> !(one(
        cells[i]->Ok_0,
    ) is Missing)) by {
        let (r, c) = (i / width, i % width);
        lemma_split(i, width, rows.len() as int);
        assert(place(r, c, width) == i);
        assert(covers_anywhere(q, values[i]));
    }
}

/// The table of a plan none of whose cells stops has the rows of those cells.
proof fn lemma_cells_make_rows(
    q: Asked,
    t: Tabled,
    w: World,
    p: means_as::Plan,
    at: Scope,
    columns: Seq<(String, Type)>,
    rows: Seq<Vec<Term>>,
    cells: Seq<Fate<Value>>,
)
    requires
        reads_rows(p, columns, rows),
        cells == cells_at(w, p, at, cells.len(), columns.len()),
        columns.len() > 0,
        cells.len() == rows.len() * columns.len(),
        named_apart(columns),
        all_own(columns),
        t.columns == columns_of(columns),
        t.stored == Map::<Text, Text>::empty(),
        forall|r: int| 0 <= r < rows.len() ==> (#[trigger] rows[r])@.len() == columns.len(),
        forall|i: int|
            0 <= i < cells.len() ==> (#[trigger] cells[i]) is Ok && (columns[i
                % columns.len() as int].1 == Type::Str ==> !(one(cells[i]->Ok_0) is Missing)),
    ensures
        table(w, p, at) matches Ok(of) && rows_of_cells(columns, cells, rows.len()) == Ok::<
            Seq<Record>,
            Stop,
        >(bare_rows(of)) && all_fit(q, t, bare_rows(of)),
{
    let width = columns.len() as int;
    let read = p->Values_rows;
    let got = Seq::new(
        rows.len(),
        |r: int| Seq::new(columns.len(), |c: int| cells[place(r, c, width)]->Ok_0),
    );
    assert forall|r: int, c: int| 0 <= r < rows.len() && 0 <= c < width implies {
        let i = #[trigger] place(r, c, width);
        &&& 0 <= i < cells.len()
        &&& cells[i] == cell_gives(w, read, at, r, c)
        &&& cells[i] == Ok::<Value, Stop>(got[r][c])
        &&& columns[c].1 == Type::Str ==> !(one(got[r][c]) is Missing)
    } by {
        lemma_place(r, c, width);
        lemma_place_within(r, c, width, rows.len() as int);
    }
    assert forall|r: int, c: int|
        0 <= r < rows.len() && 0 <= c < columns.len() implies #[trigger] cell_gives(
        w,
        read,
        at,
        r,
        c,
    ) == Ok::<Value, Stop>(got[r][c]) by {
        assert(cells[place(r, c, width)] == Ok::<Value, Stop>(got[r][c]));
    }
    lemma_written_rows(w, p, at, columns, rows, got);
    lemma_rows(columns, cells, got, rows.len());
    let all = bare_rows(table(w, p, at)->Ok_0);
    assert forall|r: int| 0 <= r < all.len() implies fits_row(q, t, #[trigger] all[r]) by {
        assert forall|c: int|
            0 <= c < columns.len() && (#[trigger] columns[c]).1 == Type::Str implies !(one(
            got[r][c],
        ) is Missing) by {
            assert(cells[place(r, c, width)] == Ok::<Value, Stop>(got[r][c]));
        }
        lemma_row_fits(q, t, columns, got[r]);
    }
}

/// What the values of a `datatable` come to, and the tables they make.
proof fn lemma_cells_written(q: Asked, s: Source, c: Vec<(String, Type)>, v: Vec<Expr>)
    requires
        s.is == Primary::Written(c, v),
        c@.len() > 0,
        v@.len() % c@.len() == 0,
        named_apart(c@),
    ensures
        written_cells(q, s).len() == v@.len(),
        forall|i: int|
            0 <= i < v@.len() ==> #[trigger] written_cells(q, s)[i] == cell(
                q,
                v@[i],
                c@[i % c@.len() as int].1,
            ),
        written_table(q, s).columns == columns_of(c@),
        written_table(q, s).stored == Map::<Text, Text>::empty(),
        written_table(q, s).may == rows_from(c@, written_cells(q, s), v@.len() / c@.len()),
{
}

/// Cells that are each what its value may be are outcomes of them all.
proof fn lemma_outcomes(
    q: Asked,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
    may: Seq<Comes>,
    cells: Seq<Fate<Value>>,
)
    requires
        may.len() == values.len(),
        cells.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> #[trigger] may[i] == cell(
                q,
                values[i],
                columns[i % columns.len() as int].1,
            ),
        forall|i: int|
            0 <= i < values.len() ==> cell(q, values[i], columns[i % columns.len() as int].1)(
                #[trigger] cells[i],
            ),
    ensures
        are_outcomes(may, cells),
{
    hide(cell);
    assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] cells[i]) by {
        let _ = may[i];
    }
}

/// The rows of such cells are ones that they may make.
proof fn lemma_among(columns: Seq<(String, Type)>, may: Seq<Comes>, cells: Seq<Fate<Value>>, n: nat)
    requires
        are_outcomes(may, cells),
    ensures
        rows_from(columns, may, n)(rows_of_cells(columns, cells, n)),
{
}

/// Cells that are what the values mean make a table that the `datatable` may be.
proof fn lemma_allows(
    q: Asked,
    s: Source,
    c: Vec<(String, Type)>,
    v: Vec<Expr>,
    cells: Seq<Fate<Value>>,
)
    requires
        s.is == Primary::Written(c, v),
        c@.len() > 0,
        v@.len() % c@.len() == 0,
        named_apart(c@),
        cells.len() == v@.len(),
        forall|i: int|
            0 <= i < v@.len() ==> cell(q, v@[i], c@[i % c@.len() as int].1)(#[trigger] cells[i]),
    ensures
        written_table(q, s).columns == columns_of(c@),
        written_table(q, s).stored == Map::<Text, Text>::empty(),
        (written_table(q, s).may)(rows_of_cells(c@, cells, v@.len() / c@.len())),
{
    lemma_cells_written(q, s, c, v);
    lemma_outcomes(q, c@, v@, written_cells(q, s), cells);
    lemma_among(c@, written_cells(q, s), cells, v@.len() / c@.len());
}

/// What the lowering makes of a `datatable` is what it means.
#[verifier::spinoff_prover]
proof fn lemma_written_gives(
    k: Kql,
    after: Kql,
    row: Row,
    row1: Row,
    q: Asked,
    w: World,
    p: means_as::Plan,
    at: Scope,
    s: Source,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
)
    requires
        s.is matches Primary::Written(c, v) && c@ == columns && v@ == values,
        covers_written(q, columns, values),
        knows(k, q),
        is_nothing(row),
        walks_terms(k, row, after, row1, values, made),
        had_room(k, after),
        cells_of(k, columns, made, rows, Seq::empty()),
        rows.len() == values.len() / columns.len(),
        reads_rows(p, columns, rows),
        super::frame::plans_said(after.s.named(), w),
        sees(q, w),
        stood(written_table(q, s), at),
    ensures
        gives_so(q, written_table(q, s), w, p, at),
{
    let width = columns.len() as int;
    let cells = cells_at(w, p, at, values.len(), columns.len());
    lemma_values_give(k, after, row, row1, q, w, p, at, columns, values, made, rows);
    if let Primary::Written(c, v) = s.is {
        lemma_allows(q, s, c, v, cells);
    }
    assert forall|r: int| 0 <= r < rows.len() implies (#[trigger] rows[r])@.len() == width by {
        reveal(cells_of);
    }
    let t = written_table(q, s);
    lemma_cells_make_rows(q, t, w, p, at, columns, rows, cells);
    assert(rows.len() == (values.len() / columns.len()) as nat);
}

/// A cell stands in a row and at a column.
proof fn lemma_split(i: int, width: int, rows: int)
    requires
        0 <= i < rows * width,
        0 < width,
    ensures
        0 <= i / width < rows,
        0 <= i % width < width,
        place(i / width, i % width, width) == i,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, width);
    assert(0 <= i / width < rows && i / width * width == width * (i / width)) by (nonlinear_arith)
        requires
            i == width * (i / width) + i % width,
            0 <= i % width < width,
            0 <= i < rows * width,
            0 < width,
    ;
}

/// A pipeline that begins with a `datatable`.
pub(in crate::kql) proof fn lemma_written(
    k: Kql,
    after: Kql,
    row: Row,
    row1: Row,
    r: Table,
    of: Source,
    names: Seq<String>,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
)
    requires
        of.is matches Primary::Written(c, v) && c@ == columns && v@ == values,
        is_nothing(row),
        walks_terms(k, row, after, row1, values, made),
        cells_of(after, columns, made, rows, Seq::empty()),
        columns.len() > 0,
        rows.len() == values.len() / columns.len(),
        names.len() == columns.len(),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i])@ == columns[i].0@,
        is_node(
            r.plan.formal(),
            "values"@,
            seq![("columns"@, each(names)), ("rows"@, each_row(rows))],
        ),
        known(r.columns@) == known(columns),
        !r.open,
        r.order@.len() == 0,
        r.split@.len() == 0,
        r.copies.keeps_none(),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && super::sourced::covers_source(
            q,
            of,
        ) implies makes(k, after, r, q, source(q, of)) by {
        let t = written_table(q, of);
        assert(source(q, of) == t);
        let here = Scope {
            row: Seq::empty(),
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site: arbitrary(),
        };
        let out = beside(q, here.row);
        assert(known(row.columns@) =~= out.columns);
        lemma_given_here(k.given@, q.given, q, here.row, k.s.named());
        super::sourced::lemma_at_hand(k, q);
        assert(asked(k, row, out));
        assert(asks(out, w, here));
        assert forall|j: int| 0 <= j < values.len() implies covered(out, #[trigger] values[j]) by {
            assert(covers_anywhere(q, values[j]));
        }
        assert(goes_with(unbound(q), k, after));
        lemma_same_cells(after, k, columns, made, rows);
        assert(t.columns =~= known(r.columns@));
        super::sourced::lemma_knows_on(k, after, q);
        assert(at_work(after, r, q, t));
        if had_room(k, after) {
            reveal(gives);
            assert forall|v: World, p: means_as::Plan, at: Scope|
                says_plan(r.plan.formal(), p) && super::staged::runs(q, v, after.s.named())
                    && stood(t, at) implies #[trigger] gives_so(q, t, v, p, at) by {
                lemma_reads_rows(r.plan.formal(), p, names, columns, rows);
                lemma_written_gives(
                    k,
                    after,
                    row,
                    row1,
                    q,
                    v,
                    p,
                    at,
                    of,
                    columns,
                    values,
                    made,
                    rows,
                );
            }
        }
    }
}

/// The same of every beginning that is this `datatable`.
pub(in crate::kql) proof fn lemma_written_any(
    k: Kql,
    after: Kql,
    row: Row,
    row1: Row,
    r: Table,
    names: Seq<String>,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
    made: Seq<(Term, Type)>,
    rows: Seq<Vec<Term>>,
)
    requires
        is_nothing(row),
        walks_terms(k, row, after, row1, values, made),
        cells_of(after, columns, made, rows, Seq::empty()),
        columns.len() > 0,
        rows.len() == values.len() / columns.len(),
        names.len() == columns.len(),
        forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i])@ == columns[i].0@,
        is_node(
            r.plan.formal(),
            "values"@,
            seq![("columns"@, each(names)), ("rows"@, each_row(rows))],
        ),
        known(r.columns@) == known(columns),
        !r.open,
        r.order@.len() == 0,
        r.split@.len() == 0,
        r.copies.keeps_none(),
    ensures
        forall|of: Source|
            is_written(of, columns, values) ==> #[trigger] walks_source(k, after, r, of),
{
    assert forall|of: Source| is_written(of, columns, values) implies #[trigger] walks_source(
        k,
        after,
        r,
        of,
    ) by {
        lemma_written(k, after, row, row1, r, of, names, columns, values, made, rows);
    }
}

// ------------------------------------------------------------------ checks
/// A `datatable` of one text and one number, `datatable (Host: string, Id: long) ["a", 1]`, is
/// covered.
proof fn check_a_row_is_covered(
    q: Asked,
    of: Source,
    columns: Seq<(String, Type)>,
    values: Seq<Expr>,
)
    requires
        of.is matches Primary::Written(c, v) && c@ == columns && v@ == values,
        columns.len() == 2,
        columns[0].0@ == "Host"@ && columns[0].1 == Type::Str,
        columns[1].0@ == "Id"@ && columns[1].1 == Type::Long,
        values.len() == 2,
        values[0].says matches super::tree::Says::Literal(a) && a.value matches Some((c, ty)) && ty
            == Type::Str && (c matches crate::form::Constant::Text(s) && s@ == "a"@),
        values[1].says matches super::tree::Says::Literal(a) && a.value == Some(
            (crate::form::Constant::Int(1), Type::Long),
        ),
    ensures
        super::sourced::covers_source(q, of),
{
    reveal_strlit("Host");
    reveal_strlit("Id");
    assert("Host"@.len() == 4 && "Id"@.len() == 2);
}

} // verus!
