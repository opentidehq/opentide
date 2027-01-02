//! What `apply` gives: the rows that a plan gives for each row of another, with that
//! row's values passed in; and how the columns of a record come and go.
//!
//! What is proved: `apply` runs its plan once for each row of its input, or for as
//! many as `max` says, which the engine picks, and puts what each run gives one
//! after the other; a record's columns are what was set last, and leaving some of
//! them out before or after setting others gives the same.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::{lemma_column, lemma_place, read_from, same_in, stems};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Event, Table, as_map, is_order, picked, shuffled, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{apply_is, giving};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_left, lemma_listed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Reads, Sets, first_in, last_in, set};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::sets;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{
    self, event_row, merged, named, names_it, source, staying, stored,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, column, holds, in_order, over, texts, value_at, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clock, Edges, PastApply};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::rows::within;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What the parameters of an `apply` are, where its terms give these values.
pub open spec fn passed_in(params: Seq<(Text, means::Term)>, values: Seq<Value>) -> Record {
    over(Seq::empty(), Seq::new(params.len(), |k: int| (params[k].0, values[k])))
}

/// Whether one place is in a run of an `apply` at another: with no row at hand, and
/// what the `apply` passes in as parameters more.
pub open spec fn is_run_of(here: Scope, at: Scope, given: Record) -> bool {
    &&& here.row == Record::empty()
    &&& here.of == at.of
    &&& here.elements == at.elements
    &&& here.params == at.params.union_prefer_right(as_map(given))
}

/// Whether these are the numbers of rows that an `apply` runs for: every one in turn,
/// or, of more than it may run for, as many as that, each once.
pub open spec fn is_run_for(of: Seq<int>, many: nat, max: Option<nat>) -> bool {
    match max {
        Some(most) if most < many => {
            &&& of.len() == most
            &&& forall|i: int| 0 <= i < of.len() ==> 0 <= #[trigger] of[i] < many
            &&& forall|i: int, j: int|
                0 <= i < j < of.len() ==> #[trigger] of[i] != #[trigger] of[j]
        },
        _ => of == Seq::new(many, |i: int| i),
    }
}

/// The rows of a run beside the row that it is for.
pub open spec fn beside(of: Tuple, found: Table) -> Table {
    found.map_values(
        |r: Tuple| Tuple { row: merged(of.row, r.row), behind: of.behind.union(r.behind) },
    )
}

/// The numbers of the rows that an `apply` runs for, at a site.
pub open spec fn runs_of(e: Env, site: Site, many: nat, max: Option<nat>) -> Seq<int> {
    if max is Some && max->0 < many {
        shuffled(e, site.at(Crumb::Part(0)), Seq::new(many, |i: int| i)).take(max->0 as int)
    } else {
        Seq::new(many, |i: int| i)
    }
}

/// Those are numbers that it may run for.
proof fn lemma_runs(e: Env, site: Site, many: nat, max: Option<nat>)
    ensures
        is_run_for(runs_of(e, site, many, max), many, max),
        forall|k: int|
            0 <= k < runs_of(e, site, many, max).len() ==> 0 <= #[trigger] runs_of(
                e,
                site,
                many,
                max,
            )[k] < many,
{
    if max is Some && max->0 < many {
        let all = Seq::new(many, |i: int| i);
        let order = picked(e, site.at(Crumb::Part(0)), many);
        assert(is_order(order, many)) by {
            assert(is_order(Seq::new(many, |i: int| i), many));
        }
        assert(shuffled(e, site.at(Crumb::Part(0)), all) =~= order);
    }
}

/// An `apply` whose plan gives rows for every row, and keeps no row without one,
/// gives those of each run beside its row.
proof fn lemma_apply_node(
    e: Env,
    table: Table,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
    given: spec_fn(int) -> Record,
    found: spec_fn(int) -> Table,
)
    requires
        !left,
        past != Some(PastApply::Fail),
        forall|i: int|
            0 <= i < table.len() ==> set(
                Seq::empty(),
                params,
                #[trigger] at.on(i as nat, table[i].row).part(0),
            ) == Ok::<Record, Stop>(given(i)),
        forall|i: int|
            0 <= i < table.len() ==> inner(
                Scope {
                    row: Seq::empty(),
                    ..(#[trigger] at.on(i as nat, table[i].row)).part(1).given(given(i))
                },
            ) == Ok::<Table, Stop>(found(i)),
    ensures
        nodes::apply(e, table, params, inner, left, max, past, at) == Ok::<Table, Stop>(
            Seq::new(
                runs_of(e, at.site, table.len(), max).len(),
                |k: int|
                    beside(
                        table[runs_of(e, at.site, table.len(), max)[k]],
                        found(runs_of(e, at.site, table.len(), max)[k]),
                    ),
            ).flatten(),
        ),
{
    reveal(nodes::apply);
    let rows = runs_of(e, at.site, table.len(), max);
    lemma_runs(e, at.site, table.len(), max);
    let out = Seq::new(rows.len(), |k: int| beside(table[rows[k]], found(rows[k])));
    let f = |k: int|
        {
            let t = table[rows[k]];
            let here = at.on(rows[k] as nat, t.row);
            match set(Seq::empty(), params, here.part(0)) {
                Err(stop) => Err(stop),
                Ok(given) => match inner(Scope { row: Seq::empty(), ..here.part(1).given(given) }) {
                    Err(stop) => Err(stop),
                    Ok(found) => Ok(
                        if found.len() == 0 && left {
                            seq![t]
                        } else {
                            found.map_values(
                                |r: Tuple|
                                    Tuple {
                                        row: merged(t.row, r.row),
                                        behind: t.behind.union(r.behind),
                                    },
                            )
                        },
                    ),
                },
            }
        };
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<Table, Stop>(
        out[k],
    ) by {
        let i = rows[k];
        let here = at.on(i as nat, table[i].row);
        assert(set(Seq::empty(), params, here.part(0)) == Ok::<Record, Stop>(given(i)));
        assert(inner(Scope { row: Seq::empty(), ..here.part(1).given(given(i)) }) == Ok::<
            Table,
            Stop,
        >(found(i)));
        assert(f(k)->Ok_0 =~= out[k]);
    }
    lemma_all_rows_given(rows.len(), f, out);
    assert(out.take(rows.len() as int) =~= out);
    assert(nodes::apply(e, table, params, inner, left, max, past, at) == each_row(rows.len(), f));
}

/// What the terms of an `apply` pass in for a row.
pub(crate) proof fn lemma_passed(
    w: World,
    params: Seq<(Text, means::Term)>,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        within(here, at),
        forall|x: Scope, k: int|
            within(x, at) && 0 <= k < params.len() ==> #[trigger] gives(
                w,
                params[k].1,
                x,
                values(x.row)[k],
            ),
    ensures
        set(Seq::empty(), sets(w, params), here) == Ok::<Record, Stop>(
            passed_in(params, values(here.row)),
        ),
{
    reveal(sets);
    let of = sets(w, params);
    let terms = of.map_values(|s: (Text, Reads)| s.1);
    let f = |i: int| (terms[i])(here.part(i as nat));
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        values(here.row)[i],
    ) by {
        let x = here.part(i as nat);
        assert(gives(w, params[i].1, x, values(x.row)[i]));
        reveal(gives);
        assert(alike(x, x));
    }
    lemma_each(terms.len(), f);
    let found = each(terms.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] found[i] == values(
        here.row,
    )[i] by {
        assert(f(i) == Ok::<Value, Stop>(found[i]));
    }
    assert(Seq::new(of.len(), |i: int| (of[i].0, found[i])) =~= Seq::new(
        params.len(),
        |k: int| (params[k].0, values(here.row)[k]),
    ));
}

/// Where no row stops, the rows of each come one after the other.
pub(crate) proof fn lemma_all_rows_given<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    of: Seq<Seq<T>>,
)
    requires
        n <= of.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(of[k]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int).flatten()),
    decreases n,
{
    if n == 0 {
        assert(of.take(0).flatten() =~= Seq::<T>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_all_rows_given(k, f, of);
        assert(f(k as int) == Ok::<Seq<T>, Stop>(of[k as int]));
        of.take(k as int).lemma_flatten_push(of[k as int]);
        assert(of.take(k as int).push(of[k as int]) =~= of.take(n as int));
    }
}

/// "The plan's rows for each input row": `values` says what is passed in for a row,
/// `gives_so` what is known of the rows that the plan gives for it.
pub proof fn lemma_apply_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    gives_so: spec_fn(Record, Table) -> bool,
)
    requires
        p matches means::Plan::Apply { params, plan, left, max, past, .. } && {
            &&& !left
            &&& past is Some ==> !(taken(w.env, past->Some_0) is Fail)
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < params.len() ==> #[trigger] gives(
                    w,
                    params[k].1,
                    here,
                    values(here.row)[k],
                )
            &&& forall|here: Scope, row: Record| #[trigger]
                is_run_of(here, at, passed_in(params, values(row))) ==> (table(
                    w,
                    *plan,
                    here,
                ) matches Ok(found) && gives_so(row, found))
        },
    ensures
        p matches means::Plan::Apply { input, max, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|runs: Seq<int>, found: Seq<Table>|

                #![trigger runs.len(), found.len()]
                {
                    &&& is_run_for(
                        runs,
                        rows.len(),
                        match max {
                            Some(max) => Some(taken(w.env, max)),
                            None => None,
                        },
                    )
                    &&& found.len() == runs.len()
                    &&& forall|k: int|
                        0 <= k < runs.len() ==> gives_so(rows[runs[k]].row, #[trigger] found[k])
                    &&& out == Seq::new(
                        runs.len(),
                        |k: int| beside(rows[runs[k]], found[k]),
                    ).flatten()
                },
        },
{
    let every = |row: Record| true;
    assert forall|here: Scope, row: Record| #[trigger]
        is_run_of(here, at, passed_in(p->Apply_params, values(row))) && every(row) implies (table(
        w,
        *p->Apply_plan,
        here,
    ) matches Ok(found) && gives_so(row, found)) by {}
    lemma_apply_among_tells(w, p, at, values, every, gives_so);
}

/// The same, where the plan is known to give rows only for those rows that `among`
/// holds of, as every input row is.
pub proof fn lemma_apply_among_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    among: spec_fn(Record) -> bool,
    gives_so: spec_fn(Record, Table) -> bool,
)
    requires
        p matches means::Plan::Apply { params, plan, left, max, past, .. } && {
            &&& !left
            &&& past is Some ==> !(taken(w.env, past->Some_0) is Fail)
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < params.len() ==> #[trigger] gives(
                    w,
                    params[k].1,
                    here,
                    values(here.row)[k],
                )
            &&& forall|here: Scope, row: Record| #[trigger]
                is_run_of(here, at, passed_in(params, values(row))) && among(row) ==> (table(
                    w,
                    *plan,
                    here,
                ) matches Ok(found) && gives_so(row, found))
        },
        p matches means::Plan::Apply { input, .. } && (table(w, *input, at.part(0)) matches Ok(rows)
            ==> forall|i: int| 0 <= i < rows.len() ==> among((#[trigger] rows[i]).row)),
    ensures
        p matches means::Plan::Apply { input, max, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|runs: Seq<int>, found: Seq<Table>|

                #![trigger runs.len(), found.len()]
                {
                    &&& is_run_for(
                        runs,
                        rows.len(),
                        match max {
                            Some(max) => Some(taken(w.env, max)),
                            None => None,
                        },
                    )
                    &&& found.len() == runs.len()
                    &&& forall|k: int|
                        0 <= k < runs.len() ==> gives_so(rows[runs[k]].row, #[trigger] found[k])
                    &&& out == Seq::new(
                        runs.len(),
                        |k: int| beside(rows[runs[k]], found[k]),
                    ).flatten()
                },
        },
{
    apply_is(w, p, at);
    if let means::Plan::Apply { input, params, plan, left, max, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let most = match max {
                Some(max) => Some(taken(w.env, max)),
                None => None,
            };
            let here = at.part(9);
            let given = |i: int| passed_in(params, values(rows[i].row));
            let run = |i: int|
                Scope {
                    row: Seq::empty(),
                    ..here.on(i as nat, rows[i].row).part(1).given(given(i))
                };
            let found = |i: int| table(w, *plan, run(i))->Ok_0;
            assert forall|i: int| 0 <= i < rows.len() implies set(
                Seq::empty(),
                sets(w, params),
                #[trigger] here.on(i as nat, rows[i].row).part(0),
            ) == Ok::<Record, Stop>(given(i)) by {
                lemma_passed(w, params, at, here.on(i as nat, rows[i].row).part(0), values);
            }
            assert forall|i: int| 0 <= i < rows.len() implies giving(w, *plan)(
                Scope {
                    row: Seq::empty(),
                    ..(#[trigger] here.on(i as nat, rows[i].row)).part(1).given(given(i))
                },
            ) == Ok::<Table, Stop>(found(i)) && gives_so(rows[i].row, found(i)) by {
                assert(among(rows[i].row));
                assert(is_run_of(run(i), at, passed_in(params, values(rows[i].row))));
            }
            lemma_apply_node(
                w.env,
                rows,
                sets(w, params),
                giving(w, *plan),
                left,
                most,
                taken_if(w.env, past),
                here,
                given,
                found,
            );
            lemma_runs(w.env, here.site, rows.len(), most);
            let runs = runs_of(w.env, here.site, rows.len(), most);
            let all = Seq::new(runs.len(), |k: int| found(runs[k]));
            assert forall|k: int| 0 <= k < runs.len() implies gives_so(
                rows[runs[k]].row,
                #[trigger] all[k],
            ) by {
                let i = runs[k];
                assert(here.on(i as nat, rows[i].row).row == rows[i].row);
            }
            let out = Seq::new(runs.len(), |k: int| beside(rows[runs[k]], all[k])).flatten();
            assert(Seq::new(runs.len(), |k: int| beside(rows[runs[k]], found(runs[k])))
                =~= Seq::new(runs.len(), |k: int| beside(rows[runs[k]], all[k])));
            assert(table(w, p, at) == Ok::<Table, Stop>(out));
            assert(runs.len() == runs.len() && all.len() == runs.len());
        }
    }
}

// ---- Columns
/// A record without the columns of these names.
pub open spec fn less(r: Record, gone: spec_fn(Text) -> bool) -> Record {
    r.filter(|c: (Text, Value)| !gone(c.0))
}

/// A record's map has the names that the record holds, with what stands there.
pub proof fn lemma_keys(r: Record, name: Text)
    ensures
        as_map(r).contains_key(name) <==> holds(r, name),
        holds(r, name) ==> as_map(r)[name] == value_at(r, name),
    decreases r.len(),
{
    lemma_place(r, name);
    if r.len() > 0 {
        lemma_keys(r.drop_last(), name);
        lemma_place(r.drop_last(), name);
    }
}

/// The same of the names that the record lists.
pub proof fn lemma_key_at(r: Record, name: Text)
    ensures
        as_map(r).contains_key(name) <==> exists|i: int|
            0 <= i < r.len() && (#[trigger] r[i]).0 == name,
{
    lemma_keys(r, name);
    lemma_listed(r, name);
}

/// A column that is set is in the map under its name, whatever the record.
pub proof fn lemma_with_map(r: Record, name: Text, v: Value)
    ensures
        as_map(with(r, name, v)) == as_map(r).insert(name, v),
    decreases r.len(),
{
    let all = with(r, name, v);
    if r.len() == 0 {
        assert(all.drop_last() =~= r);
    } else {
        let rest = r.drop_last();
        let last = r.last();
        lemma_texts(last.0, name);
        match texts(last.0, name) {
            Order::Before => {
                assert(all.drop_last() =~= r);
            },
            Order::Tied => {
                assert(all.drop_last() =~= rest);
                assert(as_map(rest).insert(name, v) =~= as_map(r).insert(name, v));
            },
            Order::After => {
                lemma_with_map(rest, name, v);
                assert(all.drop_last() =~= with(rest, name, v));
                assert(as_map(rest).insert(name, v).insert(last.0, last.1) =~= as_map(r).insert(
                    name,
                    v,
                ));
            },
        }
    }
}

/// The names of a record go up after one more column is set.
pub proof fn lemma_with_in_order(r: Record, name: Text, v: Value)
    requires
        in_order(r),
    ensures
        in_order(with(r, name, v)),
    decreases r.len(),
{
    let all = with(r, name, v);
    if r.len() > 0 {
        let rest = r.drop_last();
        let last = r.last();
        assert(in_order(rest));
        assert(last == r[r.len() - 1]);
        lemma_texts(last.0, name);
        match texts(last.0, name) {
            Order::Before => {
                assert forall|i: int, j: int| 0 <= i < j < all.len() implies texts(
                    (#[trigger] all[i]).0,
                    (#[trigger] all[j]).0,
                ) is Before by {
                    if j == r.len() && i < r.len() - 1 {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                        lemma_texts_go_on(r[i].0, last.0, name);
                    }
                }
            },
            Order::Tied => {
                assert forall|i: int, j: int| 0 <= i < j < all.len() implies texts(
                    (#[trigger] all[i]).0,
                    (#[trigger] all[j]).0,
                ) is Before by {
                    assert(all[i] == r[i]);
                    if j == r.len() - 1 {
                        assert(texts(r[i].0, r[j].0) is Before);
                    } else {
                        assert(all[j] == r[j]);
                    }
                }
            },
            Order::After => {
                lemma_with_in_order(rest, name, v);
                lemma_with_map(rest, name, v);
                lemma_texts(name, last.0);
                let before = with(rest, name, v);
                assert(all == before.push(last));
                assert forall|i: int, j: int| 0 <= i < j < all.len() implies texts(
                    (#[trigger] all[i]).0,
                    (#[trigger] all[j]).0,
                ) is Before by {
                    if j == before.len() {
                        let n = before[i].0;
                        assert(all[i] == before[i]);
                        lemma_key_at(before, n);
                        if n != name {
                            lemma_key_at(rest, n);
                            let q = choose|q: int|
                                0 <= q < rest.len() && (#[trigger] rest[q]).0 == n;
                            assert(r[q] == rest[q]);
                            assert(texts(r[q].0, r[r.len() - 1].0) is Before);
                        }
                    } else {
                        assert(all[i] == before[i] && all[j] == before[j]);
                    }
                }
            },
        }
    }
}

/// In a record whose names go up, every name but the last is before the last.
proof fn lemma_last_greatest(r: Record, name: Text)
    requires
        in_order(r),
        as_map(r).contains_key(name),
        r.len() > 0,
        name != r.last().0,
    ensures
        texts(name, r.last().0) is Before,
{
    lemma_key_at(r, name);
    let i = choose|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name;
    assert(texts(r[i].0, r[r.len() - 1].0) is Before);
}

/// Without its last column, such a record's map is without that name.
proof fn lemma_without_last(r: Record)
    requires
        in_order(r),
        r.len() > 0,
    ensures
        in_order(r.drop_last()),
        as_map(r.drop_last()) == as_map(r).remove(r.last().0),
{
    let rest = r.drop_last();
    let n = r.last().0;
    lemma_key_at(rest, n);
    if as_map(rest).contains_key(n) {
        let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == n;
        assert(r[i] == rest[i]);
        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
        lemma_texts(n, n);
    }
    assert(as_map(r).remove(n) =~= as_map(rest));
}

/// The columns of a record that a filter leaves are its own, and their names still
/// go up.
pub proof fn lemma_filter_in_order(r: Record, keep: spec_fn((Text, Value)) -> bool)
    ensures
        forall|i: int|
            #![trigger r.filter(keep)[i]]
            0 <= i < r.filter(keep).len() ==> exists|q: int|
                0 <= q < r.len() && #[trigger] r[q] == r.filter(keep)[i],
        in_order(r) ==> in_order(r.filter(keep)),
    decreases r.len(),
{
    reveal(Seq::filter);
    let out = r.filter(keep);
    if r.len() > 0 {
        let rest = r.drop_last();
        let last = r.last();
        lemma_filter_in_order(rest, keep);
        let before = rest.filter(keep);
        assert(out == if keep(last) {
            before.push(last)
        } else {
            before
        });
        assert forall|i: int| #![trigger out[i]] 0 <= i < out.len() implies exists|q: int|
            0 <= q < r.len() && #[trigger] r[q] == out[i] by {
            if i < before.len() {
                assert(out[i] == before[i]);
                let q = choose|q: int| 0 <= q < rest.len() && #[trigger] rest[q] == before[i];
                assert(r[q] == out[i]);
            } else {
                assert(r[r.len() - 1] == out[i]);
            }
        }
        if in_order(r) {
            assert(in_order(rest));
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies texts(
                (#[trigger] out[i]).0,
                (#[trigger] out[j]).0,
            ) is Before by {
                assert(out[i] == before[i]);
                if j < before.len() {
                    assert(out[j] == before[j]);
                } else {
                    let q = choose|q: int| 0 <= q < rest.len() && #[trigger] rest[q] == before[i];
                    assert(r[q] == rest[q]);
                    assert(texts(r[q].0, r[r.len() - 1].0) is Before);
                }
            }
        }
    }
}

/// A filter that keeps every column leaves the record as it is.
proof fn lemma_all_stay(r: Record, keep: spec_fn((Text, Value)) -> bool)
    requires
        forall|i: int| 0 <= i < r.len() ==> keep(#[trigger] r[i]),
    ensures
        r.filter(keep) == r,
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let rest = r.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies keep(#[trigger] rest[i]) by {
            assert(rest[i] == r[i]);
        }
        lemma_all_stay(rest, keep);
        assert(keep(r[r.len() - 1]));
        assert(rest.push(r.last()) =~= r);
    }
}

/// Each column that is set keeps the names going up.
proof fn lemma_over_keeps_order(r: Record, other: Record)
    requires
        in_order(r),
    ensures
        in_order(over(r, other)),
    decreases other.len(),
{
    if other.len() > 0 {
        lemma_over_keeps_order(r, other.drop_last());
        lemma_with_in_order(over(r, other.drop_last()), other.last().0, other.last().1);
    }
}

/// The names of a record that is filled a column at a time go up, and each is once.
pub proof fn lemma_over_in_order(r: Record, set: Record)
    requires
        in_order(r),
    ensures
        in_order(over(r, set)),
{
    lemma_over_keeps_order(r, set);
}

/// Two records in order with one map are one, last column first.
pub proof fn lemma_one_map(a: Record, b: Record)
    requires
        in_order(a),
        in_order(b),
        as_map(a) == as_map(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(as_map(b).contains_key(b.last().0));
        }
        assert(a =~= b);
    } else {
        let x = a.last();
        assert(as_map(a).contains_key(x.0) && as_map(a)[x.0] == x.1);
        assert(b.len() > 0);
        let y = b.last();
        assert(as_map(b).contains_key(y.0) && as_map(b)[y.0] == y.1);
        if x.0 != y.0 {
            lemma_last_greatest(a, y.0);
            lemma_last_greatest(b, x.0);
            lemma_texts_go_on(x.0, y.0, x.0);
            lemma_texts(x.0, x.0);
        }
        assert(x == y);
        lemma_without_last(a);
        lemma_without_last(b);
        lemma_one_map(a.drop_last(), b.drop_last());
        assert(a =~= a.drop_last().push(x));
        assert(b =~= b.drop_last().push(y));
    }
}

/// Records whose names go up are the same when they have the same columns.
pub proof fn lemma_same_columns(a: Record, b: Record)
    requires
        in_order(a),
        in_order(b),
        as_map(a) == as_map(b),
    ensures
        a == b,
{
    lemma_one_map(a, b);
}

/// The map of a record with columns set, whatever the record.
pub proof fn lemma_over_union(r: Record, other: Record)
    ensures
        as_map(over(r, other)) == as_map(r).union_prefer_right(as_map(other)),
    decreases other.len(),
{
    if other.len() == 0 {
        assert(as_map(r).union_prefer_right(as_map(other)) =~= as_map(r));
    } else {
        let rest = other.drop_last();
        let last = other.last();
        lemma_over_union(r, rest);
        lemma_with_map(over(r, rest), last.0, last.1);
        assert(as_map(r).union_prefer_right(as_map(rest)).insert(last.0, last.1) =~= as_map(
            r,
        ).union_prefer_right(as_map(other)));
    }
}

/// What stands under each name after some are set: what was set last, or what there
/// was.
pub proof fn lemma_over_map(r: Record, set: Record)
    requires
        in_order(r),
    ensures
        as_map(over(r, set)) == as_map(r).union_prefer_right(as_map(set)),
{
    lemma_over_union(r, set);
}

/// What stands under each name once some columns are gone: what did, for every
/// other name.
pub proof fn lemma_less_map(r: Record, gone: spec_fn(Text) -> bool)
    ensures
        forall|n: Text| #[trigger]
            as_map(less(r, gone)).contains_key(n) <==> as_map(r).contains_key(n) && !gone(n),
        forall|n: Text|
            as_map(less(r, gone)).contains_key(n) ==> #[trigger] as_map(less(r, gone))[n] == as_map(
                r,
            )[n],
        as_map(less(r, gone)) == as_map(r).remove_keys(as_map(r).dom().filter(gone)),
{
    let left = |c: (Text, Value)| !gone(c.0);
    assert forall|n: Text|
        (#[trigger] as_map(less(r, gone)).contains_key(n) <==> as_map(r).contains_key(n) && !gone(
            n,
        )) && (as_map(less(r, gone)).contains_key(n) ==> as_map(less(r, gone))[n] == as_map(
            r,
        )[n]) by {
        lemma_left(r, left, n);
        lemma_keys(r, n);
        lemma_keys(less(r, gone), n);
    }
    assert(as_map(less(r, gone)) =~= as_map(r).remove_keys(as_map(r).dom().filter(gone)));
}

/// Columns that go may go before or after others are set.
pub proof fn lemma_less_over(r: Record, set: Record, gone: spec_fn(Text) -> bool)
    requires
        in_order(r),
    ensures
        in_order(less(r, gone)),
        less(over(r, set), gone) == over(less(r, gone), less(set, gone)),
{
    let left = |c: (Text, Value)| !gone(c.0);
    lemma_filter_in_order(r, left);
    lemma_over_in_order(r, set);
    lemma_filter_in_order(over(r, set), left);
    lemma_over_in_order(less(r, gone), less(set, gone));
    lemma_less_map(r, gone);
    lemma_less_map(set, gone);
    lemma_less_map(over(r, set), gone);
    lemma_over_map(r, set);
    lemma_over_union(less(r, gone), less(set, gone));
    let a = as_map(less(over(r, set), gone));
    let b = as_map(over(less(r, gone), less(set, gone)));
    assert(a =~= b);
    lemma_same_columns(less(over(r, set), gone), over(less(r, gone), less(set, gone)));
}

/// A column that a record has by its whole name is read from there; so is any name
/// that none of its columns is a prefix of, from none.
pub proof fn lemma_column_there(r: Record, name: Text)
    requires
        in_order(r),
        as_map(r).contains_key(name),
    ensures
        column(Value::Map(r), name) == as_map(r)[name],
{
    reveal(column);
    lemma_keys(r, name);
}

/// The names that a `keep` does not list.
pub open spec fn not_listed(keep: means::Naming) -> spec_fn(Text) -> bool {
    |name: Text| !keep.names.contains(name)
}

/// With nothing to `drop`, a row stays whole where there is no `keep`, and a `keep`
/// with no patterns leaves just the columns that it lists.
pub proof fn lemma_staying_less(r: Record, keep: means::Naming, drop: means::Naming)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(r, None, drop) == r,
        keep.like.len() == 0 ==> staying(r, Some(keep), drop) == less(r, not_listed(keep)),
{
    lemma_staying_is(r, None, drop);
    lemma_staying_is(r, Some(keep), drop);
    lemma_all_stay(r, stays(None, drop));
    if keep.like.len() == 0 {
        let left = |c: (Text, Value)| !(not_listed(keep))(c.0);
        assert(stays(Some(keep), drop) =~= left);
    }
}

/// With no `keep` and no patterns, a row is without the columns that `drop` names.
pub proof fn lemma_staying_dropped(r: Record, drop: means::Naming)
    requires
        drop.like.len() == 0,
    ensures
        staying(r, None, drop) == less(r, |name: Text| drop.names.contains(name)),
{
    lemma_staying_is(r, None, drop);
    let gone = |name: Text| drop.names.contains(name);
    let left = |c: (Text, Value)| !gone(c.0);
    assert(stays(None, drop) =~= left);
}

/// Whether a column stays under `keep` and `drop`.
spec fn stays(keep: Option<means::Naming>, drop: means::Naming) -> spec_fn((Text, Value)) -> bool {
    |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        }
}

/// What stays of a row is what that filter leaves of it.
proof fn lemma_staying_is(r: Record, keep: Option<means::Naming>, drop: means::Naming)
    ensures
        staying(r, keep, drop) == r.filter(stays(keep, drop)),
{
    let same = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(r, keep, drop) == r.filter(same));
    assert(same =~= stays(keep, drop));
}

/// Two rows with no name in common are one row with the columns of both, its names
/// still going up.
pub proof fn lemma_merged_map(a: Record, b: Record)
    requires
        in_order(a),
        forall|n: Text| #[trigger] as_map(a).contains_key(n) ==> !as_map(b).contains_key(n),
    ensures
        in_order(merged(a, b)),
        as_map(merged(a, b)) == as_map(a).union_prefer_right(as_map(b)),
{
    let wins = |c: (Text, Value)| !(value_at(b, c.0) is Missing) || !holds(a, c.0);
    assert forall|i: int| 0 <= i < b.len() implies wins(#[trigger] b[i]) by {
        lemma_key_at(b, b[i].0);
        lemma_keys(a, b[i].0);
    }
    lemma_all_stay(b, wins);
    assert(merged(a, b) == over(a, b));
    lemma_over_in_order(a, b);
    lemma_over_map(a, b);
}

/// A name reads the same once columns have gone that it could not be read from:
/// neither its own, nor one that is a prefix of it up to a dot.
pub proof fn lemma_column_less(r: Record, gone: spec_fn(Text) -> bool, name: Text)
    requires
        forall|c: Text| #[trigger] read_from(name, c) ==> !gone(c),
    ensures
        column(Value::Map(less(r, gone)), name) == column(Value::Map(r), name),
{
    let left = |c: (Text, Value)| !gone(c.0);
    assert forall|c: Text| #[trigger] stems(name).names.contains(c) implies same_in(
        less(r, gone),
        r,
        c,
    ) by {
        assert(read_from(name, c));
        lemma_left(r, left, c);
    }
    lemma_column(less(r, gone), r, stems(name), name);
}

// ---- The rows of events
/// The row of an event has its names going up where its fields do.
pub proof fn lemma_event_row_in_order(v: Event)
    requires
        in_order(v.fields),
    ensures
        in_order(event_row(v)),
{
    lemma_filter_in_order(v.fields, |c: (Text, Value)| !(c.1 is Missing));
    let fields = stored(v.fields);
    let time = with(fields, "$time"@, Value::Time(v.time));
    let arrived = with(time, "$arrived"@, Value::Time(v.arrived));
    let id = with(arrived, "$id"@, Value::Str(v.id));
    lemma_with_in_order(fields, "$time"@, Value::Time(v.time));
    lemma_with_in_order(time, "$arrived"@, Value::Time(v.arrived));
    lemma_with_in_order(arrived, "$id"@, Value::Str(v.id));
    lemma_with_in_order(id, "$source"@, Value::Str(v.source));
}

/// So has each row of a source, where each event's fields do. Nothing that admits a
/// world says they do, so a caller has to ask it of the trace.
pub proof fn lemma_source_in_order(
    events: Seq<Event>,
    names: Seq<Text>,
    clock: Clock,
    from: Value,
    to: Value,
    edges: Edges,
)
    requires
        forall|i: int| 0 <= i < events.len() ==> in_order(#[trigger] events[i].fields),
    ensures
        forall|i: int|
            0 <= i < source(events, names, clock, from, to, edges).len() ==> in_order(
                (#[trigger] source(events, names, clock, from, to, edges)[i]).row,
            ),
{
    let out = source(events, names, clock, from, to, edges);
    assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) by {
        let read = |v: Event|
            {
                let at = if clock is Time {
                    v.time
                } else {
                    v.arrived
                };
                &&& named(names, v.source)
                &&& match one(from) {
                    Value::Time(t) => t < at || (t == at && first_in(edges)),
                    _ => true,
                }
                &&& match one(to) {
                    Value::Time(t) => at < t || (t == at && last_in(edges)),
                    _ => true,
                }
            };
        let those = events.filter(read);
        assert(out == those.map_values(
            |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) },
        ));
        lemma_among_events(events, read, i);
        let q = choose|q: int| 0 <= q < events.len() && #[trigger] events[q] == those[i];
        assert(in_order(events[q].fields));
        lemma_event_row_in_order(those[i]);
    }
}

/// An event that a filter leaves is one of those it had.
proof fn lemma_among_events(events: Seq<Event>, keep: spec_fn(Event) -> bool, i: int)
    requires
        0 <= i < events.filter(keep).len(),
    ensures
        exists|q: int| 0 <= q < events.len() && #[trigger] events[q] == events.filter(keep)[i],
    decreases events.len(),
{
    reveal(Seq::filter);
    let rest = events.drop_last();
    if i < rest.filter(keep).len() {
        lemma_among_events(rest, keep, i);
        let q = choose|q: int| 0 <= q < rest.len() && #[trigger] rest[q] == rest.filter(keep)[i];
        assert(events[q] == events.filter(keep)[i]);
    } else {
        assert(events[events.len() - 1] == events.filter(keep)[i]);
    }
}

} // verus!
