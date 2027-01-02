//! That a row has no column but those of its table (#5243), through the stages of an `mv-apply`
//! that makes its rows anew: an `apply` adds all that the row of its plan has.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, each_row, is_order};
use opentide_semantics::value::{Record, Text, Value, with};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::meaning::tables::expanded::{
    expand_at, expand_rows, expanded, expansion, listed_columns, listed_row, rows_expanded,
};
use super::super::meaning::tables::grouped::{self, gives_the_row, summary_row};
use super::super::meaning::tables::named::{made_at, made_names, made_rows, put_items};
use super::super::meaning::tables::rows::{
    Rows, has_column, in_any_order, in_order_of, picks, reorders, row_by_row, set_column, then,
};
use super::super::meaning::tables::shapes::{columns_typed, set_columns};
use super::super::meaning::tables::{at_row, where_at, where_rows};
use super::super::meaning::{Asked, Tabled};
use super::super::staged::after_stage;
use super::super::tree::{Does, Expand, Stage};
use super::super::types::Type;
use super::super::unnamed_stages::{ordered, plain_stage};
use super::listed::plain_lists;
use super::parted::{cut, how_many, lemma_after_with, rows_of, with_may};
use crate::told::applied::lemma_with_map;

verus! {

// ------------------------------------------------------------------ what is said
/// Whether a row has no column but these.
pub(in crate::kql) open spec fn keeps_to(row: Record, columns: Seq<(Text, Type)>) -> bool {
    forall|name: Text| #[trigger] as_map(row).contains_key(name) ==> has_column(columns, name)
}

/// Whether no row of some has another.
pub(in crate::kql) open spec fn all_keep(rows: Seq<Record>, columns: Seq<(Text, Type)>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> keeps_to(#[trigger] rows[i], columns)
}

/// Whether no row that there may be has another.
pub(in crate::kql) open spec fn are_tight(may: Rows, columns: Seq<(Text, Type)>) -> bool {
    forall|rows: Seq<Record>| #[trigger]
        may(Ok::<Seq<Record>, Stop>(rows)) ==> all_keep(rows, columns)
}

/// Whether the rows that a step makes of such rows are such.
spec fn stays_tight(
    step: spec_fn(Seq<Record>) -> Rows,
    columns: Seq<(Text, Type)>,
    after: Seq<(Text, Type)>,
) -> bool {
    forall|rows: Seq<Record>, out: Seq<Record>|
        all_keep(rows, columns) && #[trigger] step(rows)(Ok::<Seq<Record>, Stop>(out)) ==> all_keep(
            out,
            after,
        )
}

// ------------------------------------------------------------------ of rows
proof fn lemma_tight_then(
    may: Rows,
    step: spec_fn(Seq<Record>) -> Rows,
    columns: Seq<(Text, Type)>,
    after: Seq<(Text, Type)>,
)
    requires
        are_tight(may, columns),
        stays_tight(step, columns, after),
    ensures
        are_tight(then(may, step), after),
{
    assert forall|out: Seq<Record>| #[trigger]
        then(may, step)(Ok::<Seq<Record>, Stop>(out)) implies all_keep(out, after) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            may(g) && match g {
                Err(stop) => Ok::<Seq<Record>, Stop>(out) == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => step(rows)(Ok::<Seq<Record>, Stop>(out)),
            };
        let rows = g->Ok_0;
        assert(may(Ok::<Seq<Record>, Stop>(rows)));
    }
}

proof fn lemma_order_keeps(rows: Seq<Record>, order: Seq<int>, columns: Seq<(Text, Type)>)
    requires
        all_keep(rows, columns),
        is_order(order, rows.len()),
    ensures
        all_keep(in_order_of(rows, order), columns),
{
    assert forall|i: int| 0 <= i < order.len() implies keeps_to(
        #[trigger] in_order_of(rows, order)[i],
        columns,
    ) by {
        assert(0 <= order[i] < rows.len());
        assert(keeps_to(rows[order[i]], columns));
    }
}

proof fn lemma_tight_order(may: Rows, columns: Seq<(Text, Type)>)
    requires
        are_tight(may, columns),
    ensures
        are_tight(in_any_order(may), columns),
{
    assert forall|out: Seq<Record>| #[trigger]
        in_any_order(may)(Ok::<Seq<Record>, Stop>(out)) implies all_keep(out, columns) by {
        let (g, order) = choose|g: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
            reorders(may, g, order, Ok::<Seq<Record>, Stop>(out));
        let rows = g->Ok_0;
        assert(may(Ok::<Seq<Record>, Stop>(rows)));
        lemma_order_keeps(rows, order, columns);
    }
}

proof fn lemma_tight_cut(n: int, columns: Seq<(Text, Type)>)
    ensures
        stays_tight(cut(n), columns, columns),
{
}

/// What each of some rows gives, in turn.
pub(in crate::kql) proof fn lemma_each_keeps(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    rows: Seq<Record>,
    columns: Seq<(Text, Type)>,
)
    requires
        each_row(n, f) == Ok::<Seq<Record>, Stop>(rows),
        forall|k: int|
            0 <= k < n ==> (#[trigger] f(k) matches Ok(more) ==> all_keep(more, columns)),
    ensures
        all_keep(rows, columns),
    decreases n,
{
    reveal_with_fuel(each_row, 2);
    if n > 0 {
        let done = each_row((n - 1) as nat, f)->Ok_0;
        lemma_each_keeps((n - 1) as nat, f, done, columns);
        if let Ok(more) = f(n - 1) {
            assert(rows == done + more);
            assert forall|i: int| 0 <= i < rows.len() implies keeps_to(
                #[trigger] rows[i],
                columns,
            ) by {
                if i < done.len() {
                    assert(rows[i] == done[i]);
                } else {
                    assert(rows[i] == more[i - done.len()]);
                }
            }
        }
    }
}

proof fn lemma_by_row_keeps(
    n: nat,
    one: spec_fn(int, Fate<Seq<Record>>) -> bool,
    out: Seq<Record>,
    columns: Seq<(Text, Type)>,
)
    requires
        row_by_row(n, one)(Ok::<Seq<Record>, Stop>(out)),
        forall|k: int, more: Seq<Record>|
            0 <= k < n && #[trigger] one(k, Ok::<Seq<Record>, Stop>(more)) ==> all_keep(
                more,
                columns,
            ),
    ensures
        all_keep(out, columns),
{
    let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
        picks(n, one, pick, Ok::<Seq<Record>, Stop>(out));
    assert forall|k: int| 0 <= k < n implies (#[trigger] pick(k) matches Ok(more) ==> all_keep(
        more,
        columns,
    )) by {
        assert(one(k, pick(k)));
    }
    lemma_each_keeps(n, pick, out, columns);
}

// ------------------------------------------------------------------ of a row's columns
/// A column set in both.
proof fn lemma_set_keeps(row: Record, columns: Seq<(Text, Type)>, name: Text, ty: Type, v: Value)
    requires
        keeps_to(row, columns),
    ensures
        keeps_to(with(row, name, v), set_column(columns, name, ty)),
{
    lemma_with_map(row, name, v);
    lemma_set_has(columns, name, ty);
    assert forall|n: Text| #[trigger] as_map(with(row, name, v)).contains_key(n) implies has_column(
        set_column(columns, name, ty),
        n,
    ) by {
        if n != name {
            assert(as_map(row).contains_key(n));
        }
    }
}

/// Setting a column loses none.
proof fn lemma_set_has(columns: Seq<(Text, Type)>, name: Text, ty: Type)
    ensures
        has_column(set_column(columns, name, ty), name),
        forall|n: Text| #[trigger]
            has_column(columns, n) ==> has_column(set_column(columns, name, ty), n),
{
    let after = set_column(columns, name, ty);
    assert forall|n: Text| #[trigger] has_column(columns, n) implies has_column(after, n) by {
        let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == n;
        assert(after[i].0 == n);
    }
    if has_column(columns, name) {
    } else {
        assert(after[columns.len() as int].0 == name);
    }
}

proof fn lemma_sets_have(columns: Seq<(Text, Type)>, more: Seq<(Text, Type)>, n: nat)
    requires
        n <= more.len(),
    ensures
        forall|name: Text| #[trigger]
            has_column(columns, name) ==> has_column(set_columns(columns, more, n), name),
        forall|i: int|
            0 <= i < n ==> has_column(set_columns(columns, more, n), (#[trigger] more[i]).0),
    decreases n,
{
    reveal_with_fuel(set_columns, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_sets_have(columns, more, m);
        lemma_set_has(set_columns(columns, more, m), more[n - 1].0, more[n - 1].1);
    }
}

/// What items put into a row, of columns that there are.
proof fn lemma_items_keep(
    into: Record,
    names: Seq<Text>,
    vs: Seq<Fate<Value>>,
    n: nat,
    columns: Seq<(Text, Type)>,
)
    requires
        keeps_to(into, columns),
        forall|i: int| 0 <= i < names.len() ==> has_column(columns, #[trigger] names[i]),
    ensures
        keeps_to(put_items(Map::empty(), into, names, vs, n), columns),
    decreases n,
{
    reveal_with_fuel(put_items, 2);
    if 0 < n <= names.len() && n <= vs.len() {
        let m = (n - 1) as nat;
        lemma_items_keep(into, names, vs, m, columns);
        lemma_with_map(put_items(Map::empty(), into, names, vs, m), names[n - 1], vs[n - 1]->Ok_0);
    }
}

proof fn lemma_summary_keeps(
    names: Seq<Text>,
    values: Seq<Value>,
    n: nat,
    columns: Seq<(Text, Type)>,
)
    requires
        forall|i: int| 0 <= i < names.len() ==> has_column(columns, #[trigger] names[i]),
    ensures
        keeps_to(summary_row(names, values, n), columns),
    decreases n,
{
    reveal_with_fuel(summary_row, 2);
    if 0 < n <= names.len() && n <= values.len() {
        let m = (n - 1) as nat;
        lemma_summary_keeps(names, values, m, columns);
        lemma_with_map(summary_row(names, values, m), names[n - 1], values[n - 1]);
    }
}

// ------------------------------------------------------------------ of the lists
proof fn lemma_listed_keeps(
    t: Tabled,
    x: Expand,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        keeps_to(row, t.columns),
        t.stored == Map::<Text, Text>::empty(),
    ensures
        keeps_to(listed_row(t, x, row, cs, j, k), listed_columns(t, x, k)),
    decreases k,
{
    reveal_with_fuel(listed_row, 2);
    reveal_with_fuel(listed_columns, 2);
    if 0 < k <= x.lists@.len() {
        let m = (k - 1) as nat;
        lemma_listed_keeps(t, x, row, cs, j, m);
        if let Some(name) = super::super::meaning::tables::expanded::list_name(
            t,
            x.lists@[m as int].0,
        ) {
            lemma_set_keeps(
                listed_row(t, x, row, cs, j, m),
                listed_columns(t, x, m),
                name,
                match x.lists@[m as int].1 {
                    Some(to) => to,
                    None => Type::Dyn,
                },
                cs[m as int][j]->Ok_0,
            );
        }
    }
}

/// The expansion of a table whose rows have no column but its own.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_tight_expanded(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    n: ISet<Text>,
)
    requires
        s.is == Does::Expand(x),
        plain_lists(t, x, n),
        t.stored == Map::<Text, Text>::empty(),
        are_tight(t.may, t.columns),
        expanded(q, t, s).may == then(t.may, expand_rows(q, t, s)),
        expanded(q, t, s).columns == listed_columns(t, x, x.lists@.len()),
    ensures
        are_tight(expanded(q, t, s).may, expanded(q, t, s).columns),
{
    let after = expanded(q, t, s).columns;
    let step = expand_rows(q, t, s);
    assert forall|rows: Seq<Record>, out: Seq<Record>|
        all_keep(rows, t.columns) && #[trigger] step(rows)(
            Ok::<Seq<Record>, Stop>(out),
        ) implies all_keep(out, after) by {
        let one = expand_at(q, t, s, rows);
        assert forall|k: int, more: Seq<Record>|
            0 <= k < rows.len() && #[trigger] one(
                k,
                Ok::<Seq<Record>, Stop>(more),
            ) implies all_keep(more, after) by {
            lemma_one_expands(q, t, s, x, n, rows[k], more);
        }
        lemma_by_row_keeps(rows.len(), one, out, after);
    }
    lemma_tight_then(t.may, step, t.columns, after);
}

/// The rows of one.
#[verifier::spinoff_prover]
proof fn lemma_one_expands(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    n: ISet<Text>,
    row: Record,
    more: Seq<Record>,
)
    requires
        s.is == Does::Expand(x),
        plain_lists(t, x, n),
        t.stored == Map::<Text, Text>::empty(),
        keeps_to(row, t.columns),
        super::super::meaning::tables::expanded::expands(
            q,
            t,
            s,
            row,
            Ok::<Seq<Record>, Stop>(more),
        ),
    ensures
        all_keep(more, listed_columns(t, x, x.lists@.len())),
{
    super::listed::lemma_plain_lists(t, t, x, n);
    let after = listed_columns(t, x, x.lists@.len());
    let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        super::super::meaning::tables::expanded::list_values(q, t, s, row, vs)
            && #[trigger] expansion(q, t, x, row, vs, cs, Ok::<Seq<Record>, Stop>(more));
    let m = x.lists@.len();
    let f = rows_expanded(t, x, row, cs, m);
    let lists = Seq::new(
        m,
        |k: int| super::super::meaning::tables::expanded::elements(vs[k]->Ok_0, x.as_arrays),
    );
    let many = super::super::meaning::tables::expanded::longest(
        lists,
        super::super::meaning::tables::count_of(
            super::super::meaning::tables::after(q, t),
            x.limit,
        ),
    );
    assert(each_row(many, f) == Ok::<Seq<Record>, Stop>(more));
    assert forall|j: int| 0 <= j < many implies (#[trigger] f(j) matches Ok(rows) ==> all_keep(
        rows,
        after,
    )) by {
        lemma_listed_keeps(t, x, row, cs, j, m);
    }
    lemma_each_keeps(many, f, more, after);
}

// ------------------------------------------------------------------ of a stage
/// The names of the items are columns of what the stage makes.
proof fn lemma_items_have(columns: Seq<(Text, Type)>, names: Seq<Text>, types: Seq<Type>)
    ensures
        forall|i: int|
            0 <= i < names.len() ==> has_column(columns_typed(names, types), #[trigger] names[i]),
        forall|i: int|
            0 <= i < names.len() ==> has_column(
                set_columns(
                    columns,
                    columns_typed(names, types),
                    columns_typed(names, types).len(),
                ),
                #[trigger] names[i],
            ),
        forall|name: Text| #[trigger]
            has_column(columns, name) ==> has_column(
                set_columns(
                    columns,
                    columns_typed(names, types),
                    columns_typed(names, types).len(),
                ),
                name,
            ),
{
    let made = columns_typed(names, types);
    lemma_sets_have(columns, made, made.len());
    assert forall|i: int| 0 <= i < names.len() implies has_column(made, #[trigger] names[i]) by {
        assert(made[i].0 == names[i]);
    }
    assert forall|i: int| 0 <= i < names.len() implies has_column(
        set_columns(columns, made, made.len()),
        #[trigger] names[i],
    ) by {
        assert(made[i].0 == names[i]);
    }
}

/// `extend` and `project`.
#[verifier::spinoff_prover]
proof fn lemma_tight_items(q: Asked, t: Tabled, s: Stage, after: Seq<(Text, Type)>)
    requires
        s.is is Extend || s.is is Project,
        t.stored == Map::<Text, Text>::empty(),
        ({
            let names = made_names(t.columns, s);
            forall|i: int| 0 <= i < names.len() ==> has_column(after, #[trigger] names[i])
        }),
        s.is is Extend ==> forall|name: Text| #[trigger]
            has_column(t.columns, name) ==> has_column(after, name),
    ensures
        stays_tight(made_rows(q, t, s), t.columns, after),
{
    let step = made_rows(q, t, s);
    let names = made_names(t.columns, s);
    assert forall|rows: Seq<Record>, out: Seq<Record>|
        all_keep(rows, t.columns) && #[trigger] step(rows)(
            Ok::<Seq<Record>, Stop>(out),
        ) implies all_keep(out, after) by {
        let one = made_at(q, t, s, rows);
        assert forall|k: int, more: Seq<Record>|
            0 <= k < rows.len() && #[trigger] one(
                k,
                Ok::<Seq<Record>, Stop>(more),
            ) implies all_keep(more, after) by {
            lemma_one_made_keeps(q, t, s, after, rows, k, more);
        }
        lemma_by_row_keeps(rows.len(), one, out, after);
    }
}

/// What one row makes.
#[verifier::spinoff_prover]
proof fn lemma_one_made_keeps(
    q: Asked,
    t: Tabled,
    s: Stage,
    after: Seq<(Text, Type)>,
    rows: Seq<Record>,
    k: int,
    more: Seq<Record>,
)
    requires
        s.is is Extend || s.is is Project,
        t.stored == Map::<Text, Text>::empty(),
        ({
            let names = made_names(t.columns, s);
            forall|i: int| 0 <= i < names.len() ==> has_column(after, #[trigger] names[i])
        }),
        s.is is Extend ==> forall|name: Text| #[trigger]
            has_column(t.columns, name) ==> has_column(after, name),
        0 <= k < rows.len(),
        keeps_to(rows[k], t.columns),
        made_at(q, t, s, rows)(k, Ok::<Seq<Record>, Stop>(more)),
    ensures
        all_keep(more, after),
{
    hide(made_names);
    hide(super::parted::items_come);
    hide(made_at);
    let names = made_names(t.columns, s);
    let g = Ok::<Seq<Record>, Stop>(more);
    super::parted::lemma_comes_made(q, t, s, rows, k, g);
    let here = at_row(q, t, rows, k);
    let vs = choose|vs: Seq<Fate<Value>>|
        super::parted::items_come(here, super::super::meaning::tables::named::items_of(s), vs)
            && super::super::meaning::tables::named::is_made(
            s,
            g,
            #[trigger] super::super::meaning::tables::named::item_row(t, s, rows[k], vs),
        );
    let into: Record = if s.is is Extend {
        rows[k]
    } else {
        Seq::empty()
    };
    assert(keeps_to(into, after)) by {
        if s.is is Extend {
            assert forall|name: Text| #[trigger] as_map(into).contains_key(name) implies has_column(
                after,
                name,
            ) by {
                assert(has_column(t.columns, name));
            }
        }
    }
    lemma_items_keep(into, names, vs, names.len(), after);
    let want = super::super::meaning::tables::named::item_row(t, s, rows[k], vs);
    assert(want is Ok);
    assert(keeps_to(want->Ok_0[0], after));
    assert(more.len() == 1);
    assert(keeps_to(more[0], after)) by {
        if g != want {
            assert(super::super::meaning::tables::named::same_but_nulls(more[0], want->Ok_0[0]));
        }
    }
}

/// `where`.
#[verifier::spinoff_prover]
proof fn lemma_tight_where(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Where(Some(_)),
    ensures
        s.is matches Does::Where(Some(e)) && stays_tight(where_rows(q, t, e), t.columns, t.columns),
{
    if let Does::Where(Some(e)) = s.is {
        let step = where_rows(q, t, e);
        assert forall|rows: Seq<Record>, out: Seq<Record>|
            all_keep(rows, t.columns) && #[trigger] step(rows)(
                Ok::<Seq<Record>, Stop>(out),
            ) implies all_keep(out, t.columns) by {
            let one = where_at(q, t, e, rows);
            assert forall|k: int, more: Seq<Record>|
                0 <= k < rows.len() && #[trigger] one(
                    k,
                    Ok::<Seq<Record>, Stop>(more),
                ) implies all_keep(more, t.columns) by {
                assert(keeps_to(rows[k], t.columns));
            }
            lemma_by_row_keeps(rows.len(), one, out, t.columns);
        }
    }
}

/// `summarize`: the keys and what the aggregates give, under their names.
#[verifier::spinoff_prover]
proof fn lemma_tight_summary(q: Asked, t: Tabled, s: Stage, after: Seq<(Text, Type)>)
    requires
        s.is is Summarize,
        !gives_the_row(grouped::aggregates_of(s)),
        ({
            let names = grouped::summary_names(t, s);
            forall|i: int| 0 <= i < names.len() ==> has_column(after, #[trigger] names[i])
        }),
    ensures
        stays_tight(grouped::summaries(q, t, s, grouped::summary_names(t, s)), t.columns, after),
{
    let names = grouped::summary_names(t, s);
    let step = grouped::summaries(q, t, s, names);
    assert forall|rows: Seq<Record>, out: Seq<Record>|
        all_keep(rows, t.columns) && #[trigger] step(rows)(
            Ok::<Seq<Record>, Stop>(out),
        ) implies all_keep(out, after) by {
        let f = Ok::<Seq<Record>, Stop>(out);
        let (ks, groups, xs, vs) = choose|
            ks: Seq<Seq<Fate<Value>>>,
            groups: Seq<Seq<int>>,
            xs: Seq<Seq<Seq<Fate<Value>>>>,
            vs: Seq<Seq<Fate<Seq<Value>>>>,
        | #[trigger]
            grouped::of_as_many(rows, ks, groups, xs, vs) && grouped::summary_of(
                q,
                t,
                s,
                rows,
                names,
                ks,
                groups,
                xs,
                vs,
                f,
            );
        let width = grouped::keys_of(s).len();
        assert(out == grouped::rows_of(names, width, ks, groups, vs));
        assert forall|g: int| 0 <= g < out.len() implies keeps_to(#[trigger] out[g], after) by {
            let values = (if groups[g].len() > 0 {
                ks[groups[g][0]].map_values(|v: Fate<Value>| v->Ok_0)
            } else {
                Seq::new(width, |j: int| Value::Missing)
            }) + vs[g].map_values(|v: Fate<Seq<Value>>| v->Ok_0).flatten();
            lemma_summary_keeps(names, values, names.len(), after);
            assert(out[g] == summary_row(names, values, names.len()));
        }
    }
}

/// `top`: some of the rows.
#[verifier::spinoff_prover]
proof fn lemma_tight_ordered(q: Asked, t: Tabled, s: Stage)
    ensures
        stays_tight(ordered(q, t, s), t.columns, t.columns),
{
    let step = ordered(q, t, s);
    assert forall|rows: Seq<Record>, out: Seq<Record>|
        all_keep(rows, t.columns) && #[trigger] step(rows)(
            Ok::<Seq<Record>, Stop>(out),
        ) implies all_keep(out, t.columns) by {
        let (fates, order) = choose|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
            super::super::meaning::tables::sorted_of(
                super::super::meaning::tables::sorts_of(s),
                super::super::meaning::tables::keyed(q, t, s, rows),
                rows,
                fates,
                order,
                Ok::<Seq<Record>, Stop>(out),
            );
        lemma_order_keeps(rows, order, t.columns);
    }
}

/// A stage that is shown leaves no row a column that its table has not.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_tight_stage(q: Asked, t: Tabled, s: Stage, n: ISet<Text>)
    requires
        plain_stage(q, t, s, n),
        !(s.is is Sort),
        t.stored == Map::<Text, Text>::empty(),
        are_tight(t.may, t.columns),
    ensures
        after_stage(q, t, s).stored == Map::<Text, Text>::empty(),
        are_tight(after_stage(q, t, s).may, after_stage(q, t, s).columns),
{
    let u = after_stage(q, t, s);
    assert(with_may(t, t.may) == t);
    lemma_after_with(q, t, t.may, s, n);
    assert(u.may == rows_of(q, t, s, t.may));
    match s.is {
        Does::Where(Some(e)) => {
            lemma_tight_where(q, t, s);
            lemma_tight_then(t.may, where_rows(q, t, e), t.columns, t.columns);
        },
        Does::Take(word, c) => {
            let most = super::super::meaning::tables::count_of(
                super::super::meaning::tables::after(q, t),
                c,
            )->0;
            lemma_tight_cut(most, t.columns);
            lemma_tight_order(t.may, t.columns);
            lemma_tight_then(t.may, cut(most), t.columns, t.columns);
            lemma_tight_then(in_any_order(t.may), cut(most), t.columns, t.columns);
        },
        Does::Count(name) => {
            lemma_tight_count(name@, t.columns, u.columns);
            lemma_tight_then(t.may, how_many(name@), t.columns, u.columns);
        },
        Does::Summarize(..) => {
            let names = grouped::summary_names(t, s);
            assert forall|i: int| 0 <= i < names.len() implies has_column(
                u.columns,
                #[trigger] names[i],
            ) by {
                assert(u.columns[i].0 == names[i]);
            }
            lemma_picks_no_row(s, n);
            lemma_tight_summary(q, t, s, u.columns);
            lemma_tight_then(t.may, grouped::summaries(q, t, s, names), t.columns, u.columns);
            lemma_tight_order(then(t.may, grouped::summaries(q, t, s, names)), u.columns);
        },
        Does::Top(c, _) => {
            let most = super::super::meaning::tables::count_of(
                super::super::meaning::tables::after(q, t),
                c,
            )->0;
            lemma_tight_ordered(q, t, s);
            lemma_tight_then(t.may, ordered(q, t, s), t.columns, t.columns);
            lemma_tight_cut(most, t.columns);
            lemma_tight_then(then(t.may, ordered(q, t, s)), cut(most), t.columns, t.columns);
        },
        Does::Project(_) | Does::Extend(_) => {
            let names = made_names(t.columns, s);
            let types = super::super::meaning::tables::shapes::item_types(
                q,
                t,
                s,
                super::super::meaning::tables::named::items_of(s).len(),
            );
            lemma_items_have(t.columns, names, types);
            lemma_tight_items(q, t, s, u.columns);
            lemma_tight_then(t.may, made_rows(q, t, s), t.columns, u.columns);
        },
        _ => {},
    }
}

proof fn lemma_tight_count(name: Text, columns: Seq<(Text, Type)>, after: Seq<(Text, Type)>)
    requires
        after == seq![(name, Type::Long)],
    ensures
        stays_tight(how_many(name), columns, after),
{
    let none: Record = Seq::empty();
    assert(after[0].0 == name);
    assert forall|v: Value| keeps_to(#[trigger] with(none, name, v), after) by {
        lemma_with_map(none, name, v);
    }
}

/// None of the aggregates that are shown picks a row.
proof fn lemma_picks_no_row(s: Stage, n: ISet<Text>)
    requires
        plain_stage_summary(s, n),
    ensures
        !gives_the_row(grouped::aggregates_of(s)),
{
}

/// The `summarize`s that are shown.
spec fn plain_stage_summary(s: Stage, n: ISet<Text>) -> bool {
    super::super::unnamed_stages::plain_summary(s, n)
}

/// So do some stages.
pub(in crate::kql) proof fn lemma_tight_stages(
    q: Asked,
    t: Tabled,
    of: Seq<Stage>,
    n: ISet<Text>,
    k: nat,
)
    requires
        super::alone::plain_pipeline(q, t, of, n),
        k <= of.len(),
        t.stored == Map::<Text, Text>::empty(),
        are_tight(t.may, t.columns),
    ensures
        ({
            let u = super::super::staged::after_stages(q, t, of, k);
            &&& u.stored == Map::<Text, Text>::empty()
            &&& are_tight(u.may, u.columns)
        }),
    decreases k,
{
    hide(after_stage);
    hide(plain_stage);
    reveal_with_fuel(super::super::staged::after_stages, 2);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_tight_stages(q, t, of, n, m);
        lemma_tight_stage(
            q,
            super::super::staged::after_stages(q, t, of, m),
            of[m as int],
            super::super::unnamed_stages::grown_after(q, t, of, n, m),
        );
    }
}

} // verus!
