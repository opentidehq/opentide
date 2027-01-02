//! What comes back beside a row (#5243): what the plan of an `mv-apply` whose pipeline makes its
//! rows anew gives of each row, and of all of them, is what KQL's meaning allows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, each_row};
use opentide_semantics::value::{Record, Text, Value, column, in_order, over};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::applied_all::lemma_back_together;
use super::super::applied_sparse::plain_columns;
use super::super::datatable::cells_set;
use super::super::frame::known;
use super::super::meaning::tables::expanded::{
    applied, applied_stages, applies, apply_at, apply_rows, as_named, expand_rows, expanded,
    expands, given_back, list_key, listed_columns, merged, outcomes, placed, stages_of, sub_table,
    well_listed,
};
use super::super::meaning::tables::named_apart;
use super::super::meaning::tables::rows::{
    alike, alike_rows, as_read, exactly, has_column, picks, read_as, row_by_row, then,
};
use super::super::meaning::{Asked, Tabled};
use super::super::staged::after_stages;
use super::super::tree::{Does, Expand, Stage};
use super::super::types::Type;
use super::super::unnamed::rows_alike;
use super::super::unnamed_stages::{grown_after, paired, shapes_alike};
use super::alone::{lemma_one_row, plain_pipeline};
use super::base::{cells_of, lemma_one_alike, names_in, one_of, part_of};
use super::full::{is_anew, lemma_full};
use super::hides;
use super::listed::{lemma_plain_lists, listed_names, plain_lists};
use super::plan::{back, given_row, held_of, is_hidden};
use super::tight::{all_keep, are_tight, keeps_to, lemma_tight_expanded, lemma_tight_stages};
use crate::told::applied::{
    lemma_filter_in_order, lemma_less_map, lemma_one_map, lemma_over_in_order, lemma_over_map, less,
};

verus! {

// ------------------------------------------------------------------ one row
/// A name that a list of columns has is that of one of them.
pub(in crate::kql) proof fn lemma_has_key(set: Record, name: Text)
    requires
        as_map(set).contains_key(name),
    ensures
        exists|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == name,
    decreases set.len(),
{
    reveal_with_fuel(as_map, 2);
    if set.len() > 0 {
        let rest = set.drop_last();
        if set.last().0 == name {
            assert(set[set.len() - 1].0 == name);
        } else {
            lemma_has_key(rest, name);
            let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name;
            assert(set[i] == rest[i]);
        }
    }
}

/// Whether the names that go are those of the lists and of what the pipeline gives.
pub(in crate::kql) open spec fn goes_first(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    gone: Seq<Text>,
) -> bool {
    forall|name: Text| #[trigger]
        gone.contains(name) <==> list_key(t, x)(name) || has_column(sub.columns, name)
}

/// Whether no column of the row, no list and nothing that the pipeline gives is hidden so.
pub(in crate::kql) open spec fn hides_well(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    columns: Seq<Text>,
    row: Record,
) -> bool {
    forall|name: Text| #[trigger]
        is_hidden(columns, name) ==> !as_map(row).contains_key(name) && !has_column(
            sub.columns,
            name,
        ) && !list_key(t, x)(name)
}

/// The names that go may go before or after the row takes what it passes on.
pub(in crate::kql) proof fn lemma_goes_before(columns: Seq<Text>, gone: Seq<Text>, row: Record)
    requires
        in_order(row),
        forall|name: Text| #[trigger] is_hidden(columns, name) ==> !gone.contains(name),
    ensures
        less(over(row, held_of(columns, row)), |name: Text| gone.contains(name)) == given_row(
            columns,
            gone,
            row,
        ),
        forall|name: Text| #[trigger]
            as_map(held_of(columns, row)).contains_key(name) ==> is_hidden(columns, name),
{
    let set = held_of(columns, row);
    let g = |name: Text| gone.contains(name);
    let keep = |c: (Text, Value)| !g(c.0);
    assert forall|name: Text| #[trigger] as_map(set).contains_key(name) implies is_hidden(
        columns,
        name,
    ) by {
        lemma_has_key(set, name);
        let c = choose|c: int| 0 <= c < set.len() && (#[trigger] set[c]).0 == name;
        assert(hides(columns[c]) == name);
    }
    let wide = over(row, set);
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    lemma_less_map(wide, g);
    lemma_filter_in_order(wide, keep);
    let kept = less(row, g);
    lemma_less_map(row, g);
    lemma_filter_in_order(row, keep);
    lemma_over_in_order(kept, set);
    lemma_over_map(kept, set);
    let (a, b) = (less(wide, g), over(kept, set));
    assert forall|name: Text|
        as_map(a).contains_key(name) == as_map(b).contains_key(name) && (as_map(a).contains_key(
            name,
        ) ==> #[trigger] as_map(a)[name] == as_map(b)[name]) by {
        if as_map(set).contains_key(name) {
            assert(is_hidden(columns, name));
            assert(!g(name));
        }
    }
    assert(as_map(a) =~= as_map(b));
    lemma_one_map(a, b);
}

/// What the plan gives back beside one row is the row that `mv-apply` gives.
#[verifier::spinoff_prover]
proof fn lemma_one_returned(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    columns: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
    want: Record,
    made: Record,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        plain_columns(sub.columns),
        in_order(row),
        goes_first(t, x, sub, gone),
        hides_well(t, x, sub, columns, row),
        keeps_to(made, sub.columns),
        forall|name: Text| #[trigger]
            has_column(sub.columns, name) ==> column(Value::Map(made), name) == column(
                Value::Map(want),
                name,
            ),
    ensures
        alike(t.stored, merged(t, x, sub, row, want), back(columns, gone, row, made)),
{
    hide(merged);
    let g = |name: Text| gone.contains(name);
    let own = |name: Text| is_hidden(columns, name);
    let knows = |name: Text| true;
    let set = held_of(columns, row);
    lemma_goes_before(columns, gone, row);
    lemma_back_together(t, x, sub, row, want, made, set, g, own, knows);
}

/// The row of some columns has no other.
proof fn lemma_part_keeps(columns: Seq<(String, Type)>, row: Record)
    ensures
        keeps_to(part_of(columns, row), known(columns)),
{
    let set = cells_set(columns, cells_of(columns, row), columns.len());
    let none: Record = Seq::empty();
    lemma_over_map(none, set);
    assert forall|name: Text| #[trigger]
        as_map(part_of(columns, row)).contains_key(name) implies has_column(
        known(columns),
        name,
    ) by {
        assert(as_map(set).contains_key(name));
        lemma_has_key(set, name);
        let c = choose|c: int| 0 <= c < set.len() && (#[trigger] set[c]).0 == name;
        assert(known(columns)[c].0 == name);
    }
}

/// Whether one outcome reads as another, as KQL tells rows apart.
pub(in crate::kql) open spec fn reads(
    stored: Map<Text, Text>,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    match (g, f) {
        (Err(a), Err(b)) => a == b,
        (Ok(a), Ok(b)) => alike_rows(stored, a, b),
        _ => false,
    }
}

/// What the pipeline's table is, over the one row that the parameters hold.
pub(in crate::kql) open spec fn ends_as(
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
) -> Tabled {
    match s.is {
        Does::Apply(_, of, _) => after_stages(
            q,
            expanded(q, one_of(t, cols, row, params), ex),
            of@,
            of@.len(),
        ),
        _ => t,
    }
}

/// Whether the proof covers such a stage of a table, where its plan passes on these columns.
pub(in crate::kql) open spec fn covers_anew(
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
) -> bool {
    let one = one_of(t, cols, row, params);
    let n = names_in(cols);
    &&& s.is matches Does::Apply(x, of, _) && {
        &&& ex.is == Does::Expand(x)
        &&& well_listed(one, x)
        &&& plain_lists(one, x, n)
        &&& plain_pipeline(q, expanded(q, one, ex), of@, listed_names(x, n))
        &&& is_anew(of@, of@.len())
    }
    &&& named_apart(cols)
    &&& t.stored == Map::<Text, Text>::empty()
    &&& forall|c: int|
        0 <= c < cols.len() ==> super::super::meaning::found(t.columns, (#[trigger] cols[c]).0@)
            == Some(cols[c].1)
}

/// The rows of that table have only its columns.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_ends_tight(
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
)
    requires
        covers_anew(q, t, s, ex, cols, row, params),
    ensures
        ({
            let was = ends_as(q, t, s, ex, cols, row, params);
            was.stored == Map::<Text, Text>::empty() && are_tight(was.may, was.columns)
        }),
{
    if let Does::Apply(x, of, _) = s.is {
        let one = one_of(t, cols, row, params);
        let n = names_in(cols);
        let len = x.lists@.len();
        lemma_plain_lists(one, one, x, n);
        lemma_part_keeps(cols, row);
        assert(are_tight(one.may, one.columns));
        assert(expanded(q, one, ex).may == then(one.may, expand_rows(q, one, ex)));
        assert(expanded(q, one, ex).columns == listed_columns(one, x, len));
        lemma_tight_expanded(q, one, ex, x, n);
        lemma_tight_stages(q, expanded(q, one, ex), of@, listed_names(x, n), of@.len());
    }
}

/// The pipeline over the one row has the columns that it has over what the row expands to.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_one_shape(
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
    rows: Seq<Record>,
)
    requires
        covers_anew(q, t, s, ex, cols, row, params),
        s.is matches Does::Apply(x, of, _) && shapes_alike(
            one_of(t, cols, row, params),
            t,
            names_in(cols),
        ),
    ensures
        s.is matches Does::Apply(x, of, _) && {
            let a = expanded(q, one_of(t, cols, row, params), ex);
            let made_of = applied_stages(q, sub_table(t, x, rows), s, stages_of(s));
            &&& ends_as(q, t, s, ex, cols, row, params).columns == made_of.columns
            &&& forall|name: Text| #[trigger]
                grown_after(q, a, of@, listed_names(x, names_in(cols)), of@.len()).contains(name)
            &&& as_named(t.columns, x, false) == x
        },
{
    hide(after_stages);
    hide(applied_stages);
    hide(shapes_alike);
    hide(super::super::unnamed_stages::plain_stage);
    if let Does::Apply(x, of, _) = s.is {
        let one = one_of(t, cols, row, params);
        let n = names_in(cols);
        let a = expanded(q, one, ex);
        let b = sub_table(t, x, rows);
        lemma_plain_lists(one, t, x, n);
        super::listed::lemma_columns_pair(one, t, x, n);
        assert(shapes_alike(a, b, listed_names(x, n))) by {
            reveal(shapes_alike);
        }
        super::super::applied_rows::lemma_applied_stages(q, b, s, of@.len());
        lemma_full(q, a, b, of@, listed_names(x, n), of@.len());
    }
}

/// What the plan gives beside one row, row by row of the pipeline's.
#[verifier::spinoff_prover]
proof fn lemma_each_returned(
    t: Tabled,
    x: Expand,
    sub: Tabled,
    columns: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
    made: Seq<Record>,
    want: Seq<Record>,
    names: ISet<Text>,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        !sub.open,
        plain_columns(sub.columns),
        in_order(row),
        goes_first(t, x, sub, gone),
        hides_well(t, x, sub, columns, row),
        all_keep(made, sub.columns),
        forall|name: Text| #[trigger] names.contains(name),
        paired(sub.stored, names, Ok::<Seq<Record>, Stop>(made), Ok::<Seq<Record>, Stop>(want)),
    ensures
        alike_rows(
            t.stored,
            given_back(t, x, sub, row, want),
            made.map_values(|m: Record| back(columns, gone, row, m)),
        ),
{
    hide(merged);
    hide(back);
    hide(alike);
    hide(goes_first);
    hide(hides_well);
    hide(keeps_to);
    hide(plain_columns);
    let told = made.map_values(|m: Record| back(columns, gone, row, m));
    let back_of = given_back(t, x, sub, row, want);
    assert forall|i: int| 0 <= i < back_of.len() implies alike(
        t.stored,
        #[trigger] back_of[i],
        told[i],
    ) by {
        assert(rows_alike(made[i], want[i], sub.stored, names));
        assert(keeps_to(made[i], sub.columns));
        assert forall|name: Text| #[trigger] has_column(sub.columns, name) implies column(
            Value::Map(made[i]),
            name,
        ) == column(Value::Map(want[i]), name) by {
            assert(names.contains(name));
            assert(super::super::meaning::kept_as(sub.stored, name) == name);
        }
        lemma_one_returned(t, x, sub, columns, gone, row, want[i], made[i]);
    }
}

/// What the pipeline makes of a row's expansion is, put back, what `mv-apply` makes of the row.
#[verifier::spinoff_prover]
proof fn lemma_it_applies(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    row: Record,
    sub: Fate<Seq<Record>>,
    h: Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Apply(y, _, _) && y == x,
        placed(t, x, false) == x,
        expands(q, t, s, row, sub),
        sub matches Ok(rows) ==> (applied_stages(q, sub_table(t, x, rows), s, stages_of(s)).may)(h),
    ensures
        match sub {
            Err(stop) => applies(q, t, s, row, sub, h, Err::<Seq<Record>, Stop>(stop)),
            Ok(rows) => applies(
                q,
                t,
                s,
                row,
                sub,
                h,
                match h {
                    Err(stop) => Err::<Seq<Record>, Stop>(stop),
                    Ok(made) => Ok::<Seq<Record>, Stop>(
                        given_back(
                            t,
                            x,
                            applied_stages(q, sub_table(t, x, rows), s, stages_of(s)),
                            row,
                            made,
                        ),
                    ),
                },
            ),
        },
{
    hide(merged);
}

/// What the plan gives of one row reads as what `mv-apply` makes of it.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_one_applied(
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    row: Record,
    params: Map<Text, Value>,
    columns: Seq<Text>,
    gone: Seq<Text>,
    e: Fate<Seq<Record>>,
) -> (r: (Fate<Seq<Record>>, Fate<Seq<Record>>, Fate<Seq<Record>>))
    requires
        covers_anew(q, t, s, ex, cols, row, params),
        ({
            let was = ends_as(q, t, s, ex, cols, row, params);
            &&& (was.may)(e)
            &&& !was.open
            &&& plain_columns(was.columns)
            &&& s.is matches Does::Apply(x, _, _) && goes_first(t, x, was, gone) && hides_well(
                t,
                x,
                was,
                columns,
                row,
            )
        }),
        in_order(row),
        !expands(q, t, s, row, Err(Stop::Row)),
    ensures
        applies(q, t, s, row, r.0, r.1, r.2),
        reads(
            t.stored,
            r.2,
            match e {
                Err(stop) => Err(stop),
                Ok(made) => Ok(made.map_values(|m: Record| back(columns, gone, row, m))),
            },
        ),
{
    hide(after_stages);
    hide(applies);
    hide(applied_stages);
    hide(merged);
    hide(given_back);
    hide(back);
    hide(expands);
    hide(alike_rows);
    hide(plain_columns);
    if let Does::Apply(x, of, _) = s.is {
        let one = one_of(t, cols, row, params);
        let n = names_in(cols);
        let m = listed_names(x, n);
        let was = ends_as(q, t, s, ex, cols, row, params);
        let a = expanded(q, one, ex);
        lemma_one_alike(t, cols, row, params);
        lemma_plain_lists(one, t, x, n);
        lemma_plain_lists(t, one, x, n);
        let (sub, h) = lemma_one_row(q, t, one, s, ex, n, row, part_of(cols, row), e);
        lemma_it_applies(q, t, s, x, row, sub, h);
        match sub {
            Err(stop) => (sub, h, Err(stop)),
            Ok(rows) => {
                let made_of = applied_stages(q, sub_table(t, x, rows), s, stages_of(s));
                lemma_one_shape(q, t, s, ex, cols, row, params, rows);
                let names = grown_after(q, a, of@, m, of@.len());
                let g = match h {
                    Err(stop) => Err::<Seq<Record>, Stop>(stop),
                    Ok(made) => Ok::<Seq<Record>, Stop>(given_back(t, x, made_of, row, made)),
                };
                assert(applies(q, t, s, row, sub, h, g));
                lemma_ends_tight(q, t, s, ex, cols, row, params);
                if let (Ok(made), Ok(want)) = (e, h) {
                    assert(made_of.stored == was.stored && made_of.open == was.open);
                    assert(all_keep(made, was.columns));
                    assert(goes_first(t, x, made_of, gone) && hides_well(
                        t,
                        x,
                        made_of,
                        columns,
                        row,
                    ));
                    lemma_each_returned(t, x, made_of, columns, gone, row, made, want, names);
                }
                (sub, h, g)
            },
        }
    } else {
        (e, e, e)
    }
}

// ------------------------------------------------------------------ all rows
/// Rows in turn read as others where each reads so.
proof fn lemma_each_reads(
    stored: Map<Text, Text>,
    n: nat,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    f: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> reads(stored, #[trigger] g(i), f(i)),
    ensures
        reads(stored, each_row(n, g), each_row(n, f)),
    decreases n,
{
    hide(alike);
    reveal_with_fuel(each_row, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_reads(stored, m, g, f);
        assert(reads(stored, g(n - 1), f(n - 1)));
        if let (Ok(a), Ok(b)) = (each_row(m, g), each_row(m, f)) {
            if let (Ok(x), Ok(y)) = (g(n - 1), f(n - 1)) {
                assert forall|i: int| 0 <= i < (a + x).len() implies alike(
                    stored,
                    #[trigger] (a + x)[i],
                    (b + y)[i],
                ) by {
                    if i < a.len() {
                        assert((a + x)[i] == a[i] && (b + y)[i] == b[i]);
                    } else {
                        assert((a + x)[i] == x[i - a.len()] && (b + y)[i] == y[i - b.len()]);
                    }
                }
            }
        }
    }
}

/// Whether what a plan gives of the row with this number reads as what `mv-apply` makes of it.
pub(in crate::kql) open spec fn is_returned(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    f: Fate<Seq<Record>>,
) -> bool {
    exists|sub: Fate<Seq<Record>>, h: Fate<Seq<Record>>, g: Fate<Seq<Record>>| #[trigger]
        applies(q, t, s, row, sub, h, g) && reads(t.stored, g, f)
}

/// One row's outcome, as the rows are asked by their numbers.
#[verifier::spinoff_prover]
proof fn lemma_one_allowed(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    f: Fate<Seq<Record>>,
) -> (g: Fate<Seq<Record>>)
    requires
        is_returned(q, t, s, rows[i], f),
    ensures
        apply_at(q, t, s, rows)(i, g),
        reads(t.stored, g, f),
{
    hide(reads);
    let (sub, h, made) = choose|sub: Fate<Seq<Record>>, h: Fate<Seq<Record>>, g: Fate<Seq<Record>>|
     #[trigger]
        applies(q, t, s, rows[i], sub, h, g) && reads(t.stored, g, f);
    assert(applies(q, t, s, rows[i], sub, h, made));
    assert(outcomes(sub, h));
    made
}

/// The outcomes of all rows in turn are one of the stage's.
#[verifier::spinoff_prover]
proof fn lemma_rows_allowed(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Apply(x, _, _) && well_listed(t, x),
        (t.may)(Ok(rows)),
        forall|i: int| 0 <= i < rows.len() ==> apply_at(q, t, s, rows)(i, #[trigger] g(i)),
        reads(t.stored, each_row(rows.len(), g), f),
    ensures
        (applied(q, t, s).may)(f),
{
    hide(alike_rows);
    hide(each_row);
    let one = apply_at(q, t, s, rows);
    let all = each_row(rows.len(), g);
    assert(picks(rows.len(), one, g, all));
    assert(row_by_row(rows.len(), one)(all));
    assert(apply_rows(q, t, s)(rows)(all));
    let may = then(t.may, apply_rows(q, t, s));
    assert((t.may)(Ok::<Seq<Record>, Stop>(rows)));
    assert(may(all));
    assert(read_as(t.stored, may, all, f));
    assert(applied(q, t, s).may == as_read(t.stored, may));
}

/// So what a plan gives of all rows is what the stage allows.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_all_applied(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    f: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Apply(x, _, _) && well_listed(t, x),
        (t.may)(Ok(rows)),
        forall|i: int| 0 <= i < rows.len() ==> is_returned(q, t, s, rows[i], #[trigger] f(i)),
    ensures
        (applied(q, t, s).may)(each_row(rows.len(), f)),
{
    hide(is_returned);
    hide(reads);
    hide(apply_at);
    hide(applied);
    hide(well_listed);
    let one = apply_at(q, t, s, rows);
    let g = |i: int| choose|g: Fate<Seq<Record>>| #[trigger] one(i, g) && reads(t.stored, g, f(i));
    assert forall|i: int| 0 <= i < rows.len() implies one(i, #[trigger] g(i)) && reads(
        t.stored,
        g(i),
        f(i),
    ) by {
        let made = lemma_one_allowed(q, t, s, rows, i, f(i));
        assert(one(i, made));
    }
    lemma_each_reads(t.stored, rows.len(), g, f);
    lemma_rows_allowed(q, t, s, rows, g, each_row(rows.len(), f));
}

} // verus!
