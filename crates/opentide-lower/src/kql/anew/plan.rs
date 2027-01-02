//! What an `mv-apply` is lowered to whose pipeline makes its rows anew (#5243): a `map` that
//! gives each column that the pipeline reads a name of its own and drops what the pipeline
//! writes, an `apply` that passes those to the plan of the pipeline, and a `map` that drops them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map, each_row};
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{merged, names_it, staying};
use opentide_semantics::value::{Record, Text, Value, column, in_order, over};
use vstd::prelude::*;

use super::super::abreast::fate_of;
use super::super::staged::bare_rows;
use super::super::types::Type;
use super::run::{lemma_apply_each, run_at, run_gives};
use super::{hides, param_of};
use crate::told::applied::{
    beside, lemma_less_map, lemma_over_in_order, lemma_over_map, lemma_same_columns, less,
    passed_in,
};
use crate::told::gives as term_gives;
use crate::told::rows::{lemma_each_row_alike, lemma_map_on, set_on, within};

verus! {

// ------------------------------------------------------------------ the three nodes
/// Whether a name is one of those.
pub(in crate::kql) open spec fn is_hidden(columns: Seq<Text>, name: Text) -> bool {
    exists|c: int| 0 <= c < columns.len() && hides(#[trigger] columns[c]) == name
}

/// Whether a plan passes these columns of each row of `from` to `inner`, and gives what that
/// gives beside the row, without the columns `gone`.
pub(in crate::kql) open spec fn passes_on(
    p: means_as::Plan,
    from: means_as::Plan,
    inner: means_as::Plan,
    columns: Seq<Text>,
    gone: Seq<Text>,
) -> bool {
    p matches means_as::Plan::Map { input: run, set: none, keep, drop } && {
        &&& keep is None && none.len() == 0 && drop.like.len() == 0
        &&& drop.names == columns.map_values(|c: Text| hides(c))
        &&& *run matches means_as::Plan::Apply { input: given, params, plan, left, max, .. } && {
            &&& !left && max is None && *plan == inner
            &&& params == columns.map_values(
                |c: Text| (param_of(c), means_as::Term::Held(hides(c), None)),
            )
            &&& *given matches means_as::Plan::Map { input, set, keep: all, drop: out } && {
                &&& *input == from && all is None && out.like.len() == 0 && out.names == gone
                &&& set == columns.map_values(
                    |c: Text| (hides(c), means_as::Term::Held(c, None)),
                )
            }
        }
    }
}

/// The columns of a row that are passed on, under the names that hold them.
pub(in crate::kql) open spec fn held_of(columns: Seq<Text>, row: Record) -> Record {
    Seq::new(columns.len(), |c: int| (hides(columns[c]), column(Value::Map(row), columns[c])))
}

/// The row that the `apply` runs for.
pub(in crate::kql) open spec fn given_row(
    columns: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
) -> Record {
    over(less(row, |name: Text| gone.contains(name)), held_of(columns, row))
}

/// What the `apply` passes in for it.
pub(in crate::kql) open spec fn given_to(columns: Seq<Text>, row: Record) -> Record {
    over(
        Seq::empty(),
        Seq::new(columns.len(), |c: int| (param_of(columns[c]), column(Value::Map(row), columns[c]))),
    )
}

/// What comes back beside it.
pub(in crate::kql) open spec fn back(
    columns: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
    made: Record,
) -> Record {
    less(merged(given_row(columns, gone, row), made), |name: Text| is_hidden(columns, name))
}

/// The place where the pipeline's plan runs for the row with this number, in such a plan at `at`.
pub(in crate::kql) open spec fn there(
    at: Scope,
    i: int,
    columns: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
) -> Scope {
    run_at(at.part(0), i, given_row(columns, gone, row), given_to(columns, row))
}

/// What such a plan gives of one row.
pub(in crate::kql) open spec fn one_back(
    w: World,
    inner: means_as::Plan,
    at: Scope,
    columns: Seq<Text>,
    gone: Seq<Text>,
    rows: Seq<Record>,
) -> spec_fn(int) -> Fate<Seq<Record>> {
    |i: int|
        match fate_of(table(w, inner, there(at, i, columns, gone, rows[i]))) {
            Err(stop) => Err(stop),
            Ok(made) => Ok(made.map_values(|r: Record| back(columns, gone, rows[i], r))),
        }
}

// ------------------------------------------------------------------ what they give
/// A column as the row has it.
proof fn lemma_held_gives(w: World, name: Text, here: Scope, v: Value)
    requires
        column(Value::Map(here.row), name) == v,
    ensures
        term_gives(w, means_as::Term::Held(name, None), here, v),
{
    reveal(crate::told::gives);
    assert forall|there: Scope| #[trigger] crate::told::alike(there, here) implies (term(
        w,
        means_as::Term::Held(name, None),
        there,
    ) matches Ok(u) && u == v) by {
        reveal(term);
    }
}

/// What is set is read back.
proof fn lemma_reads_back(columns: Seq<Text>, gone: Seq<Text>, row: Record, c: int)
    requires
        0 <= c < columns.len(),
        columns.no_duplicates(),
        in_order(row),
    ensures
        column(Value::Map(given_row(columns, gone, row)), hides(columns[c])) == column(
            Value::Map(row),
            columns[c],
        ),
{
    let kept = less(row, |name: Text| gone.contains(name));
    let set = held_of(columns, row);
    crate::told::applied::lemma_filter_in_order(
        row,
        |c: (Text, Value)| !(|name: Text| gone.contains(name))(c.0),
    );
    lemma_over_map(kept, set);
    lemma_over_in_order(kept, set);
    lemma_hides_apart(columns);
    lemma_set_once(set, c);
    crate::told::applied::lemma_column_there(over(kept, set), hides(columns[c]));
}

/// Two columns are held under two names.
pub(in crate::kql) proof fn lemma_hides_apart(columns: Seq<Text>)
    requires
        columns.no_duplicates(),
    ensures
        forall|a: int, b: int|
            0 <= a < columns.len() && 0 <= b < columns.len() && hides(#[trigger] columns[a])
                == hides(#[trigger] columns[b]) ==> a == b,
        forall|a: int, b: int|
            0 <= a < columns.len() && 0 <= b < columns.len() && param_of(#[trigger] columns[a])
                == param_of(#[trigger] columns[b]) ==> a == b,
{
    let (one, two) = ("param::"@, "row::"@);
    assert forall|a: int, b: int|
        0 <= a < columns.len() && 0 <= b < columns.len() && param_of(#[trigger] columns[a])
            == param_of(#[trigger] columns[b]) implies a == b by {
        assert((two + columns[a]).skip(two.len() as int) =~= columns[a]);
        assert((two + columns[b]).skip(two.len() as int) =~= columns[b]);
    }
    assert forall|a: int, b: int|
        0 <= a < columns.len() && 0 <= b < columns.len() && hides(#[trigger] columns[a]) == hides(
            #[trigger] columns[b],
        ) implies a == b by {
        assert((one + param_of(columns[a])).skip(one.len() as int) =~= param_of(columns[a]));
        assert((one + param_of(columns[b])).skip(one.len() as int) =~= param_of(columns[b]));
    }
}

/// A name that is set once has what it is set to.
pub(in crate::kql) proof fn lemma_set_once(set: Record, c: int)
    requires
        0 <= c < set.len(),
        forall|a: int, b: int|
            0 <= a < set.len() && 0 <= b < set.len() && (#[trigger] set[a]).0 == (
            #[trigger] set[b]).0 ==> a == b,
    ensures
        as_map(set).contains_key(set[c].0),
        as_map(set)[set[c].0] == set[c].1,
    decreases set.len(),
{
    reveal_with_fuel(as_map, 2);
    let rest = set.drop_last();
    if c < rest.len() {
        assert(rest[c] == set[c]);
        assert forall|a: int, b: int|
            0 <= a < rest.len() && 0 <= b < rest.len() && (#[trigger] rest[a]).0 == (
            #[trigger] rest[b]).0 implies a == b by {
            assert(rest[a] == set[a] && rest[b] == set[b]);
        }
        lemma_set_once(rest, c);
        assert(set[c].0 != set.last().0);
    }
}

/// The first `map`.
#[verifier::spinoff_prover]
proof fn lemma_given(
    w: World,
    p: means_as::Plan,
    at: Scope,
    from: means_as::Plan,
    columns: Seq<Text>,
    gone: Seq<Text>,
)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && *input == from && keep is None
            && drop.like.len() == 0 && drop.names == gone && set == columns.map_values(
            |c: Text| (hides(c), means_as::Term::Held(c, None)),
        ),
    ensures
        table(w, p, at) == match table(w, from, at.part(0)) {
            Err(stop) => Err::<Tuples, Stop>(stop),
            Ok(rows) => Ok(
                rows.map_values(
                    |t: Tuple| Tuple { row: given_row(columns, gone, t.row), ..t },
                ),
            ),
        },
{
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let values = |row: Record|
            Seq::new(columns.len(), |c: int| column(Value::Map(row), columns[c]));
        let good = |row: Record| true;
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] term_gives(
            w,
            set[k].1,
            here,
            values(here.row)[k],
        ) by {
            lemma_held_gives(w, columns[k], here, values(here.row)[k]);
        }
        lemma_map_on(w, p, at, values, good);
        if let Ok(rows) = table(w, from, at.part(0)) {
            assert forall|row: Record| #[trigger]
                set_on(row, set, keep, drop, values(row)) == given_row(columns, gone, row) by {
                lemma_drops_gone(row, drop, gone);
                assert(Seq::new(set.len(), |k: int| (set[k].0, values(row)[k])) =~= held_of(
                    columns,
                    row,
                ));
            }
            assert(rows.map_values(
                |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, values(t.row)), ..t },
            ) =~= rows.map_values(|t: Tuple| Tuple { row: given_row(columns, gone, t.row), ..t }));
        }
    }
}

/// Two that tell the same of each column of a row keep the same of it.
proof fn lemma_filter_alike(
    row: Record,
    a: spec_fn((Text, Value)) -> bool,
    b: spec_fn((Text, Value)) -> bool,
)
    requires
        forall|i: int| 0 <= i < row.len() ==> a(#[trigger] row[i]) == b(row[i]),
    ensures
        row.filter(a) == row.filter(b),
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        let rest = row.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies a(#[trigger] rest[i]) == b(rest[i]) by {
            assert(rest[i] == row[i]);
        }
        lemma_filter_alike(rest, a, b);
        assert(a(row[row.len() - 1]) == b(row[row.len() - 1]));
    }
}

/// What a `map` drops by name.
proof fn lemma_drops_gone(row: Record, drop: means_as::Naming, gone: Seq<Text>)
    requires
        drop.like.len() == 0,
        drop.names == gone,
    ensures
        staying(row, None, drop) == less(row, |name: Text| gone.contains(name)),
{
    crate::told::applied::lemma_staying_dropped(row, drop);
}

/// The last `map`.
#[verifier::spinoff_prover]
proof fn lemma_last(w: World, p: means_as::Plan, at: Scope, columns: Seq<Text>)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && set.len() == 0 && keep is None
            && drop.like.len() == 0 && drop.names == columns.map_values(|c: Text| hides(c)),
    ensures
        p matches means_as::Plan::Map { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err::<Tuples, Stop>(stop),
            Ok(rows) => Ok(
                rows.map_values(
                    |t: Tuple|
                        Tuple { row: less(t.row, |name: Text| is_hidden(columns, name)), ..t },
                ),
            ),
        },
{
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let values = |row: Record| Seq::<Value>::empty();
        let good = |row: Record| true;
        lemma_map_on(w, p, at, values, good);
        let hidden = |name: Text| is_hidden(columns, name);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            assert forall|row: Record| #[trigger]
                set_on(row, set, keep, drop, values(row)) == less(row, hidden) by {
                let none = Seq::new(set.len(), |k: int| (set[k].0, values(row)[k]));
                assert(none =~= Seq::empty());
                assert(over(staying(row, keep, drop), none) == staying(row, keep, drop)) by {
                    reveal_with_fuel(over, 1);
                }
                lemma_drops_gone(row, drop, drop.names);
                let a = |c: (Text, Value)| !(|name: Text| drop.names.contains(name))(c.0);
                let b = |c: (Text, Value)| !hidden(c.0);
                assert forall|i: int| 0 <= i < row.len() implies a(#[trigger] row[i]) == b(
                    row[i],
                ) by {
                    lemma_is_hidden(columns, row[i].0);
                }
                lemma_filter_alike(row, a, b);
            }
            assert(rows.map_values(
                |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, values(t.row)), ..t },
            ) =~= rows.map_values(|t: Tuple| Tuple { row: less(t.row, hidden), ..t }));
        }
    }
}

proof fn lemma_is_hidden(columns: Seq<Text>, name: Text)
    ensures
        columns.map_values(|c: Text| hides(c)).contains(name) <==> is_hidden(columns, name),
{
    let all = columns.map_values(|c: Text| hides(c));
    if all.contains(name) {
        let c = choose|c: int| 0 <= c < all.len() && all[c] == name;
        assert(hides(columns[c]) == name);
    }
    if is_hidden(columns, name) {
        let c = choose|c: int| 0 <= c < columns.len() && hides(#[trigger] columns[c]) == name;
        assert(all[c] == name);
    }
}

/// Rows in turn, each of them changed alike.
proof fn lemma_each_changed<T, U>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<U>>,
    make: spec_fn(T) -> U,
)
    requires
        forall|i: int|
            0 <= i < n ==> #[trigger] g(i) == match f(i) {
                Err(stop) => Err::<Seq<U>, Stop>(stop),
                Ok(of) => Ok(of.map_values(make)),
            },
    ensures
        each_row(n, g) == match each_row(n, f) {
            Err(stop) => Err::<Seq<U>, Stop>(stop),
            Ok(of) => Ok(of.map_values(make)),
        },
    decreases n,
{
    reveal_with_fuel(each_row, 2);
    if n == 0 {
        assert(Seq::<T>::empty().map_values(make) =~= Seq::<U>::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_each_changed(m, f, g, make);
        assert(g(n - 1) == match f(n - 1) {
            Err(stop) => Err::<Seq<U>, Stop>(stop),
            Ok(of) => Ok(of.map_values(make)),
        });
        if let Ok(done) = each_row(m, f) {
            if let Ok(more) = f(n - 1) {
                assert((done + more).map_values(make) =~= done.map_values(make) + more.map_values(
                    make,
                ));
            }
        }
    }
}

/// The three together: each row in turn, with what the plan gives of it beside it.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_passes_on(
    w: World,
    p: means_as::Plan,
    at: Scope,
    from: means_as::Plan,
    inner: means_as::Plan,
    columns: Seq<Text>,
    gone: Seq<Text>,
)
    requires
        passes_on(p, from, inner, columns, gone),
        columns.no_duplicates(),
        table(w, from, at.part(0).part(0).part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row),
    ensures
        fate_of(table(w, p, at)) == match fate_of(table(w, from, at.part(0).part(0).part(0))) {
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => each_row(rows.len(), one_back(w, inner, at, columns, gone, rows)),
        },
{
    let run = *p->Map_input;
    let at1 = at.part(0);
    lemma_last(w, p, at, columns);
    if let means_as::Plan::Apply { input: given, params, plan, .. } = run {
        lemma_given(w, *given, at1.part(0), from, columns, gone);
        let values = |row: Record|
            Seq::new(columns.len(), |c: int| column(Value::Map(row), hides(columns[c])));
        assert forall|here: Scope, k: int|
            within(here, at1) && 0 <= k < params.len() implies #[trigger] term_gives(
            w,
            params[k].1,
            here,
            values(here.row)[k],
        ) by {
            lemma_held_gives(w, hides(columns[k]), here, values(here.row)[k]);
        }
        lemma_apply_each(w, run, at1, values);
        if let Ok(rows) = table(w, from, at1.part(0).part(0)) {
            let bare = bare_rows(rows);
            let wide = table(w, *given, at1.part(0))->Ok_0;
            let f = |i: int|
                run_gives(w, *plan, at1, i, wide[i], passed_in(params, values(wide[i].row)));
            let g = one_back(w, inner, at, columns, gone, bare);
            let make = |t: Tuple| less(t.row, |name: Text| is_hidden(columns, name));
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] g(i) == match f(i) {
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
                Ok(of) => Ok(of.map_values(make)),
            } by {
                let row = rows[i].row;
                assert(bare[i] == row);
                assert(wide[i].row == given_row(columns, gone, row));
                assert(passed_in(params, values(wide[i].row)) == given_to(columns, row)) by {
                    assert forall|c: int| 0 <= c < columns.len() implies values(
                        wide[i].row,
                    )[c] == column(Value::Map(row), columns[c]) by {
                        lemma_reads_back(columns, gone, row, c);
                    }
                    assert(Seq::new(
                        params.len(),
                        |k: int| (params[k].0, values(wide[i].row)[k]),
                    ) =~= Seq::new(
                        columns.len(),
                        |c: int| (param_of(columns[c]), column(Value::Map(row), columns[c])),
                    ));
                }
                if let Ok(found) = table(w, inner, there(at, i, columns, gone, row)) {
                    assert(beside(wide[i], found).map_values(make) =~= bare_rows(found).map_values(
                        |r: Record| back(columns, gone, row, r),
                    ));
                }
            }
            lemma_each_changed(rows.len(), f, g, make);
            if let Ok(all) = each_row(rows.len(), f) {
                assert(bare_rows(
                    all.map_values(
                        |t: Tuple|
                            Tuple { row: less(t.row, |name: Text| is_hidden(columns, name)), ..t },
                    ),
                ) =~= all.map_values(make));
            }
        }
    }
}

} // verus!
