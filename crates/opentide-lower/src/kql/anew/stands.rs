//! What the plan of an `mv-apply` whose pipeline makes its rows anew gives is what KQL's
//! meaning allows of the whole table, and each of its rows has the texts that its columns say
//! (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, as_map, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::super::abreast::fate_of;
use super::super::applied_project::stays_of;
use super::super::applied_project_plan::lemma_found_stays;
use super::super::applied_sparse::plain_columns;
use super::super::extended::lemma_found_set;
use super::super::meaning::tables::expanded::{
    applied, applied_columns, apply_rows, expands, is_listed, list_key, list_name, well_listed,
};
use super::super::meaning::tables::named_apart;
use super::super::meaning::tables::rows::{as_read, has_column, read_as, then};
use super::super::meaning::tables::shapes::set_columns;
use super::super::meaning::{Asked, Tabled, found, kept_as};
use super::super::staged::{all_fit, bare, bare_rows, fits_row, gives, gives_so, runs, stood};
use super::super::tree::{Does, Expand, Stage};
use super::super::types::Type;
use super::base::{lemma_found_once, one_of, passes};
use super::listed::{lemma_plain_lists, plain_lists};
use super::plan::{
    back, given_row, given_to, held_of, is_hidden, lemma_hides_apart, lemma_passes_on,
    lemma_set_once, one_back, passes_on, there,
};
use super::returned::{
    covers_anew, ends_as, goes_first, hides_well, is_returned, lemma_all_applied,
    lemma_goes_before, lemma_has_key, lemma_one_applied, reads,
};
use super::tight::keeps_to;
use super::{hides, param_of};
use crate::made::says_plan;
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_less_map, lemma_merged_map,
    lemma_over_in_order, lemma_over_map, less,
};

verus! {

// ------------------------------------------------------------------ the columns
/// The names of the columns that the plan passes on.
pub(in crate::kql) open spec fn texts_of(cols: Seq<(String, Type)>) -> Seq<Text> {
    Seq::new(cols.len(), |c: int| cols[c].0@)
}

/// Whether no two columns have one name.
pub(in crate::kql) open spec fn apart(columns: Seq<(Text, Type)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < columns.len() ==> (#[trigger] columns[i]).0 != (#[trigger] columns[j]).0
}

/// What is found once columns are set: the last of its name, or what there was.
proof fn lemma_sets_found(columns: Seq<(Text, Type)>, more: Seq<(Text, Type)>, n: nat, name: Text)
    requires
        n <= more.len(),
        apart(more),
    ensures
        forall|i: int|
            0 <= i < n && (#[trigger] more[i]).0 == name ==> found(
                set_columns(columns, more, n),
                name,
            ) == Some(more[i].1),
        (forall|i: int| 0 <= i < n ==> (#[trigger] more[i]).0 != name) ==> found(
            set_columns(columns, more, n),
            name,
        ) == found(columns, name),
    decreases n,
{
    reveal_with_fuel(set_columns, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_sets_found(columns, more, m, name);
        lemma_found_set(set_columns(columns, more, m), more[n - 1].0, more[n - 1].1, name);
    }
}

/// Which columns `mv-apply` leaves, and of which type.
proof fn lemma_applied_found(t: Tabled, x: Expand, sub: Tabled, name: Text)
    requires
        apart(sub.columns),
    ensures
        found(applied_columns(t, x, sub), name) == if has_column(sub.columns, name) {
            found(sub.columns, name)
        } else if is_listed(t, x, name) {
            None
        } else {
            found(t.columns, name)
        },
{
    let gone = |c: Text| is_listed(t, x, c) && !has_column(sub.columns, c);
    let keep = |c: (Text, Type)| !is_listed(t, x, c.0) || has_column(sub.columns, c.0);
    assert(keep =~= stays_of(gone));
    lemma_found_stays(t.columns, name, gone);
    lemma_sets_found(t.columns.filter(keep), sub.columns, sub.columns.len(), name);
    if has_column(sub.columns, name) {
        let i = choose|i: int| 0 <= i < sub.columns.len() && (#[trigger] sub.columns[i]).0 == name;
        lemma_found_once(sub.columns, i);
    }
}

// ------------------------------------------------------------------ the rows
/// A row that comes back has the texts that the columns say.
#[verifier::spinoff_prover]
proof fn lemma_back_fits(
    q: Asked,
    t: Tabled,
    u: Tabled,
    x: Expand,
    sub: Tabled,
    columns: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
    made: Record,
)
    requires
        t.stored == Map::<Text, Text>::empty(),
        sub.stored == Map::<Text, Text>::empty(),
        u.stored == Map::<Text, Text>::empty(),
        u.columns == applied_columns(t, x, sub),
        apart(sub.columns),
        fits_row(q, t, row),
        fits_row(q, sub, made),
        keeps_to(made, sub.columns),
        goes_first(t, x, sub, gone),
        hides_well(t, x, sub, columns, row),
    ensures
        fits_row(q, u, back(columns, gone, row, made)),
{
    let set = held_of(columns, row);
    let g = |name: Text| gone.contains(name);
    let own = |name: Text| is_hidden(columns, name);
    let kept = less(row, g);
    let base = given_row(columns, gone, row);
    lemma_goes_before(columns, gone, row);
    lemma_less_map(row, g);
    lemma_filter_in_order(row, |c: (Text, Value)| !g(c.0));
    lemma_over_in_order(kept, set);
    lemma_over_map(kept, set);
    assert forall|name: Text| #[trigger] as_map(base).contains_key(name) implies !as_map(
        made,
    ).contains_key(name) by {
        if as_map(made).contains_key(name) {
            assert(has_column(sub.columns, name));
            assert(gone.contains(name));
            if as_map(set).contains_key(name) {
                assert(is_hidden(columns, name));
            }
        }
    }
    lemma_merged_map(base, made);
    let wide = nodes::merged(base, made);
    lemma_less_map(wide, own);
    lemma_filter_in_order(wide, |c: (Text, Value)| !own(c.0));
    let out = back(columns, gone, row, made);
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        out,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(out)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_applied_found(t, x, sub, name);
        assert(kept_as(u.stored, name) == name && kept_as(t.stored, name) == name && kept_as(
            sub.stored,
            name,
        ) == name);
        if has_column(sub.columns, name) {
            assert(found(sub.columns, name) == Some(Type::Str));
            assert(as_map(made).contains_key(name));
            assert(!own(name));
            assert(as_map(wide)[name] == as_map(made)[name]);
        } else {
            assert(found(t.columns, name) == Some(Type::Str));
            assert(as_map(row).contains_key(name));
            assert(!list_key(t, x)(name)) by {
                if list_key(t, x)(name) {
                    let k = choose|k: int|
                        0 <= k < x.lists@.len() && (list_name(
                            t,
                            (#[trigger] x.lists@[k]).0,
                        ) matches Some(of) && kept_as(t.stored, of) == name);
                    assert(list_name(t, x.lists@[k].0) == Some(name));
                }
            }
            assert(!gone.contains(name));
            assert(!own(name));
            assert(!as_map(set).contains_key(name));
            assert(as_map(base)[name] == as_map(row)[name]);
            assert(!as_map(made).contains_key(name));
            assert(as_map(wide)[name] == as_map(row)[name]);
        }
    }
}

/// What is true of every row that each of some gives is true of all.
proof fn lemma_each_fits(q: Asked, u: Tabled, n: nat, f: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i) matches Ok(made) ==> all_fit(q, u, made)),
    ensures
        each_row(n, f) matches Ok(all) ==> all_fit(q, u, all),
    decreases n,
{
    hide(fits_row);
    reveal_with_fuel(each_row, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_each_fits(q, u, m, f);
        if let (Ok(a), Ok(b)) = (each_row(m, f), f(n - 1)) {
            assert forall|i: int| 0 <= i < (a + b).len() implies fits_row(
                q,
                u,
                #[trigger] (a + b)[i],
            ) by {
                if i < a.len() {
                    assert((a + b)[i] == a[i]);
                } else {
                    assert((a + b)[i] == b[i - a.len()]);
                }
            }
        }
    }
}

// ------------------------------------------------------------------ the plan
/// The parameters have what the row has under each column.
proof fn lemma_passed(
    cols: Seq<(String, Type)>,
    columns: Seq<Text>,
    row: Record,
    before: Map<Text, Value>,
)
    requires
        columns == texts_of(cols),
        columns.no_duplicates(),
    ensures
        passes(before.union_prefer_right(as_map(given_to(columns, row))), cols, row),
{
    let set = Seq::new(
        columns.len(),
        |c: int| (param_of(columns[c]), column(Value::Map(row), columns[c])),
    );
    let none: Record = Seq::empty();
    lemma_over_map(none, set);
    lemma_hides_apart(columns);
    assert forall|c: int| 0 <= c < cols.len() implies as_map(given_to(columns, row)).contains_key(
        param_of((#[trigger] cols[c]).0@),
    ) && as_map(given_to(columns, row))[param_of(cols[c].0@)] == column(
        Value::Map(row),
        cols[c].0@,
    ) by {
        assert(columns[c] == cols[c].0@);
        lemma_set_once(set, c);
    }
}

/// Whether a row is one that the table may have.
pub(in crate::kql) open spec fn may_be_row(q: Asked, t: Tabled, row: Record) -> bool {
    exists|rows: Seq<Record>, i: int|
        0 <= i < rows.len() && #[trigger] rows[i] == row && (t.may)(Ok::<Seq<Record>, Stop>(rows))
            && all_fit(q, t, rows)
}

/// What the walk has shown of the plan of the pipeline, whichever row it runs for.
pub(in crate::kql) open spec fn runs_inside(
    inner: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    gone: Seq<Text>,
    shape: Seq<(Text, Type)>,
) -> bool {
    let columns = texts_of(cols);
    forall|row: Record, params: Map<Text, Value>|
        #![trigger ends_as(q, t, s, ex, cols, row, params)]
        may_be_row(q, t, row) && passes(params, cols, row) ==> {
            let was = ends_as(q, t, s, ex, cols, row, params);
            &&& covers_anew(q, t, s, ex, cols, row, params)
            &&& gives(inner, named, q, was)
            &&& was.columns == shape
            &&& was.stored == Map::<Text, Text>::empty()
            &&& !was.open
            &&& was.beside is Some ==> was.beside == Some(params)
            &&& s.is matches Does::Apply(x, _, _) && goes_first(t, x, was, gone) && hides_well(
                t,
                x,
                was,
                columns,
                row,
            )
            &&& !expands(q, t, s, row, Err(Stop::Row))
        }
}

/// What the plan gives of one row reads as what `mv-apply` makes of it, and fits its columns.
#[verifier::spinoff_prover]
proof fn lemma_one_run(
    inner: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    gone: Seq<Text>,
    shape: Seq<(Text, Type)>,
    u: Tabled,
    w: World,
    p: means_as::Plan,
    at: Scope,
    i: int,
    rows: Seq<Record>,
)
    requires
        0 <= i < rows.len(),
        (t.may)(Ok::<Seq<Record>, Stop>(rows)),
        all_fit(q, t, rows),
        runs_inside(inner, named, q, t, s, ex, cols, gone, shape),
        says_plan(inner, p),
        runs(q, w, named),
        bare(at),
        apart(shape),
        plain_columns(shape),
        texts_of(cols).no_duplicates(),
        t.stored == Map::<Text, Text>::empty(),
        u.stored == Map::<Text, Text>::empty(),
        s.is matches Does::Apply(x, _, _) && forall|sub: Tabled| #[trigger]
            applied_columns(t, x, sub) == u.columns || sub.columns != shape,
    ensures
        ({
            let columns = texts_of(cols);
            let f = one_back(w, p, at, columns, gone, rows);
            &&& is_returned(q, t, s, rows[i], f(i))
            &&& f(i) matches Ok(made) ==> all_fit(q, u, made)
        }),
{
    hide(back);
    hide(fits_row);
    hide(expands);
    let columns = texts_of(cols);
    let row = rows[i];
    assert(fits_row(q, t, row) && may_be_row(q, t, row));
    let here = there(at, i, columns, gone, row);
    let params = here.params;
    lemma_passed(cols, columns, row, at.part(0).params);
    assert(params == at.part(0).params.union_prefer_right(as_map(given_to(columns, row))));
    let was = ends_as(q, t, s, ex, cols, row, params);
    assert(stood(was, here));
    let e = fate_of(table(w, p, here));
    assert(gives_so(q, was, w, p, here)) by {
        reveal(gives);
    }
    assert((was.may)(e));
    assert(in_order(row)) by {
        reveal(fits_row);
    }
    let r = lemma_one_applied(q, t, s, ex, cols, row, params, columns, gone, e);
    let f = one_back(w, p, at, columns, gone, rows);
    if let (Ok(made), Does::Apply(x, _, _)) = (e, s.is) {
        super::returned::lemma_ends_tight(q, t, s, ex, cols, row, params);
        let out = f(i)->Ok_0;
        assert(applied_columns(t, x, was) == u.columns);
        assert forall|k: int| 0 <= k < out.len() implies fits_row(q, u, #[trigger] out[k]) by {
            assert(fits_row(q, was, made[k]));
            assert(keeps_to(made[k], was.columns));
            lemma_back_fits(q, t, u, x, was, columns, gone, row, made[k]);
        }
    }
    assert(super::super::meaning::tables::expanded::applies(q, t, s, row, r.0, r.1, r.2) && reads(
        t.stored,
        r.2,
        f(i),
    ));
}

/// The plan gives what `mv-apply` allows.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_stands_anew(
    from: formal::Json,
    to: formal::Json,
    inner: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    s: Stage,
    ex: Stage,
    cols: Seq<(String, Type)>,
    gone: Seq<Text>,
    shape: Seq<(Text, Type)>,
)
    requires
        gives(from, named, q, t),
        t.beside is None,
        t.stored == Map::<Text, Text>::empty(),
        runs_inside(inner, named, q, t, s, ex, cols, gone, shape),
        apart(shape),
        plain_columns(shape),
        texts_of(cols).no_duplicates(),
        s.is matches Does::Apply(x, _, _) && well_listed(t, x) && forall|sub: Tabled| #[trigger]
            applied_columns(t, x, sub) == applied(q, t, s).columns || sub.columns != shape,
        forall|p: means_as::Plan| #[trigger]
            says_plan(to, p) ==> exists|a: means_as::Plan, b: means_as::Plan| #[trigger]
                passes_on(p, a, b, texts_of(cols), gone) && says_plan(from, a) && says_plan(
                    inner,
                    b,
                ),
    ensures
        gives(to, named, q, applied(q, t, s)),
{
    hide(fits_row);
    hide(runs_inside);
    let u = applied(q, t, s);
    let columns = texts_of(cols);
    assert(u.stored == t.stored && u.beside == t.beside) by {
        reveal_with_fuel(applied, 1);
    }
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        let (a, b) = choose|a: means_as::Plan, b: means_as::Plan| #[trigger]
            passes_on(p, a, b, columns, gone) && says_plan(from, a) && says_plan(inner, b);
        let first = at.part(0).part(0).part(0);
        assert(stood(t, first));
        assert(gives_so(q, t, w, a, first)) by {
            reveal(gives);
        }
        if let Ok(tuples) = table(w, a, first) {
            let rows = bare_rows(tuples);
            assert forall|i: int| 0 <= i < tuples.len() implies in_order(
                (#[trigger] tuples[i]).row,
            ) by {
                assert(rows[i] == tuples[i].row);
                assert(fits_row(q, t, rows[i]));
                reveal(fits_row);
            }
        }
        lemma_passes_on(w, p, at, a, b, columns, gone);
        if let Ok(tuples) = table(w, a, first) {
            let rows = bare_rows(tuples);
            let f = one_back(w, b, at, columns, gone, rows);
            assert forall|i: int| 0 <= i < rows.len() implies is_returned(
                q,
                t,
                s,
                rows[i],
                #[trigger] f(i),
            ) && (f(i) matches Ok(made) ==> all_fit(q, u, made)) by {
                assert(fits_row(q, t, rows[i]));
                lemma_one_run(inner, named, q, t, s, ex, cols, gone, shape, u, w, b, at, i, rows);
            }
            lemma_all_applied(q, t, s, rows, f);
            lemma_each_fits(q, u, rows.len(), f);
        } else {
            let stop = fate_of(table(w, a, first))->Err_0;
            assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
            lemma_all_stopped(q, t, s, stop);
        }
    }
    reveal(gives);
}

/// Where the rows stop, `mv-apply` stops.
proof fn lemma_all_stopped(q: Asked, t: Tabled, s: Stage, stop: Stop)
    requires
        s.is matches Does::Apply(x, _, _) && well_listed(t, x),
        (t.may)(Err(stop)),
    ensures
        (applied(q, t, s).may)(Err(stop)),
{
    reveal_with_fuel(applied, 1);
    let e = Err::<Seq<Record>, Stop>(stop);
    let may = then(t.may, apply_rows(q, t, s));
    assert((t.may)(e));
    assert(may(e));
    assert(read_as(t.stored, may, e, e));
    assert(applied(q, t, s).may == as_read(t.stored, may));
}

} // verus!
