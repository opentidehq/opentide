//! The rows of a query above its `group`, or above its joins where nothing is grouped: the
//! columns of `outcome`, one after the other, and the rows for which `condition` is met.
//!
//! What is proved ([`lemma_found_rows`]): each row below has in the result the value that the
//! pages say each variable holds after its line (`held_by`), and stays just where every line of
//! `condition` holds of those values (`condition_met`), in the order of the rows. It asks of each
//! row what [`is_found`] says: that what the terms read is there, and that the row with its
//! columns fits.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::algebra::seqs::lemma_filter_map;
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, over};
use opentide_yaral::reading::{Line, Part};
use vstd::prelude::*;

use super::conditions::{
    are_conditions, asks_row, is_filtered, is_sifted, lemma_condition_keeps, lines_ready, nodes,
    plan_under, scope_under, tests_of,
};
use super::fits::fits;
use super::meaning::asked::Asked;
use super::meaning::stages::conditions::condition_met;
use super::meaning::{holds, value};
use super::node_rows::readable_as;
use super::shape::APART;
use super::sifted::{
    lemma_terms_read, lemma_turned_rows, pairs_with, reads_name, sets_turned, turned, turned_told,
};
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term, Value as _};
use crate::made::{each_says, says, says_plan, says_term};
use crate::told::rows::within;
use crate::told::{alike, gives, kept, tells, true_when, worth};

verus! {

// ---- What the pages ask
/// A variable that a line of `outcome` assigns, and its expression.
pub(super) type Assigned = (Text, Part);

/// What the variables hold after some lines, each read with those before it.
pub(super) open spec fn held_by(q: Asked, lines: Seq<Assigned>) -> Map<Text, Value>
    decreases lines.len(),
{
    if lines.len() == 0 {
        q.held
    } else {
        let before = held_by(q, lines.drop_last());
        let (x, of) = lines.last();
        before.insert(x, value(Asked { held: before, ..q }, of, 0))
    }
}

/// What the pages ask of a row after the first `n` lines.
pub(super) open spec fn ask_by(q: Asked, lines: Seq<Assigned>, n: int) -> Asked {
    Asked { held: held_by(q, lines.take(n)), ..q }
}

/// The value that each line gives its variable.
pub(super) open spec fn values_by(q: Asked, lines: Seq<Assigned>) -> Seq<Value> {
    Seq::new(lines.len(), |i: int| value(ask_by(q, lines, i), lines[i].1, 0))
}

// ---- The plan
/// The columns without where they are written.
pub(super) open spec fn sets_of(columns: Seq<(String, Term, ByteSpan)>) -> Seq<(String, Term)> {
    columns.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1))
}

/// Whether a plan is another with these columns set in each row, one after the other, and these
/// filters above them.
pub(super) open spec fn stands_over(
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term, ByteSpan)>,
    filters: Seq<(Predicate, ByteSpan)>,
) -> bool {
    exists|m: formal::Json| #[trigger]
        sets_turned(m, from, sets_of(columns)) && forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> is_sifted(m, filters, p)
}

/// Filters say the same wherever they are written.
pub(super) proof fn lemma_sifted_alike(
    from: formal::Json,
    a: Seq<(Predicate, ByteSpan)>,
    b: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
)
    requires
        tests_of(a) == tests_of(b),
        is_sifted(from, a, p),
    ensures
        is_sifted(from, b, p),
{
    assert(tests_of(a).len() == a.len() && tests_of(b).len() == b.len());
    if a.len() <= APART {
        lemma_filtered_alike(from, a, b, p);
    }
}

proof fn lemma_filtered_alike(
    from: formal::Json,
    a: Seq<(Predicate, ByteSpan)>,
    b: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
)
    requires
        tests_of(a) == tests_of(b),
        is_filtered(from, a, p),
    ensures
        is_filtered(from, b, p),
    decreases a.len(),
{
    let (x, y) = (tests_of(a), tests_of(b));
    assert(x.len() == a.len() && y.len() == b.len());
    if a.len() > 0 {
        assert(x[a.len() - 1] == a.last().0 && y[b.len() - 1] == b.last().0);
        assert(tests_of(a.drop_last()) =~= x.drop_last());
        assert(tests_of(b.drop_last()) =~= y.drop_last());
        lemma_filtered_alike(from, a.drop_last(), b.drop_last(), *p->Filter_input);
    }
}

/// Whether a predicate is one that the module reads.
pub(super) open spec fn is_test(of: Predicate) -> bool {
    exists|t: means::Predicate| #[trigger] says(of.formal(), t)
}

/// Under the filters is the plan that they stand on.
proof fn lemma_filters_under(
    from: formal::Json,
    filters: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
    at: Scope,
)
    requires
        is_filtered(from, filters, p),
    ensures
        says_plan(from, plan_under(p, filters.len())),
        within(scope_under(at, filters.len()), at),
        forall|k: int| 0 <= k < filters.len() ==> is_test((#[trigger] filters[k]).0),
    decreases filters.len(),
{
    if filters.len() > 0 {
        let less = filters.drop_last();
        lemma_filters_under(from, less, *p->Filter_input, at.part(0));
        assert(says(filters.last().0.formal(), p->Filter_condition));
        assert forall|k: int| 0 <= k < filters.len() implies is_test((#[trigger] filters[k]).0) by {
            if k < less.len() {
                assert(less[k] == filters[k]);
            }
        }
    }
}

/// The same where many filters are one.
proof fn lemma_sifted_under(
    from: formal::Json,
    filters: Seq<(Predicate, ByteSpan)>,
    p: means::Plan,
    at: Scope,
)
    requires
        is_sifted(from, filters, p),
    ensures
        says_plan(from, plan_under(p, nodes(filters))),
        within(scope_under(at, nodes(filters)), at),
        forall|k: int| 0 <= k < filters.len() ==> is_test((#[trigger] filters[k]).0),
{
    if filters.len() > APART {
        reveal_with_fuel(plan_under, 2);
        reveal_with_fuel(scope_under, 2);
        let ps = p->Filter_condition->All_0;
        let tests = tests_of(filters);
        assert forall|k: int| 0 <= k < filters.len() implies is_test((#[trigger] filters[k]).0) by {
            assert(tests[k] == filters[k].0);
            assert(says(tests[k].formal(), ps[k]));
        }
    } else {
        lemma_filters_under(from, filters, p, at);
    }
}

// ---- One row
/// Whether some values are those of the columns on a row: each term has its value there where
/// the columns that it reads are set.
pub(super) open spec fn are_told(
    w: World,
    columns: Seq<(String, Term)>,
    at: Scope,
    row: Record,
) -> spec_fn(Seq<Value>) -> bool {
    |values: Seq<Value>| turned_told(w, columns, at, row, values)
}

/// The columns have one value each.
proof fn lemma_one_told(
    w: World,
    columns: Seq<(String, Term)>,
    at: Scope,
    row: Record,
    a: Seq<Value>,
    b: Seq<Value>,
    n: nat,
)
    requires
        turned_told(w, columns, at, row, a),
        turned_told(w, columns, at, row, b),
        forall|k: int| 0 <= k < columns.len() ==> readable_as((#[trigger] columns[k]).1),
        n <= columns.len(),
    ensures
        a.take(n as int) == b.take(n as int),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_one_told(w, columns, at, row, a, b, i as nat);
        let (x, y) = (pairs_with(columns, a).take(i), pairs_with(columns, b).take(i));
        assert(x =~= y) by {
            assert forall|k: int| 0 <= k < i implies x[k] == y[k] by {
                assert(a.take(i)[k] == b.take(i)[k]);
            }
        }
        let s = Scope { row: over(row, x), ..at };
        assert(columns[i] == columns[i]);
        assert(worth(w, columns[i].1, s, a[i]));
        assert(worth(w, columns[i].1, s, b[i]));
        assert(readable_as(columns[i].1));
        let t = choose|t: means::Term| #[trigger] says_term(columns[i].1.formal(), t);
        assert(gives(w, t, s, a[i]) && gives(w, t, s, b[i]));
        assert(a[i] == b[i]) by {
            reveal(gives);
            assert(alike(s, s));
        }
        assert(a.take(n as int) =~= a.take(i).push(a[i]));
        assert(b.take(n as int) =~= b.take(i).push(b[i]));
    }
}

/// Whether a row is one that `condition` is asked of with this: what the lines read is there,
/// and the row fits wherever it is read.
pub(super) open spec fn is_asked(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    lines: Seq<Line>,
    row: Record,
    q: Asked,
) -> bool {
    &&& lines_ready(first, ctx, q, lines)
    &&& forall|here: Scope|
        within(here, at) && #[trigger] here.row == row ==> fits(l, ctx, q, w, here)
}

/// What is asked of one row in two ways is met in both or in neither: the filters tell it.
proof fn lemma_one_met(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    lines: Seq<Line>,
    row: Record,
    a: Asked,
    b: Asked,
)
    requires
        are_conditions(first, l, ctx, filters, of, lines),
        forall|k: int| 0 <= k < filters.len() ==> is_test((#[trigger] filters[k]).0),
        is_asked(first, l, ctx, w, at, lines, row, a),
        is_asked(first, l, ctx, w, at, lines, row, b),
    ensures
        condition_met(a, lines) == condition_met(b, lines),
{
    hide(fits);
    hide(lines_ready);
    hide(condition_met);
    let here = Scope { row, ..at };
    assert(within(here, at) && here.row == row);
    assert(fits(l, ctx, a, w, here) && fits(l, ctx, b, w, here));
    assert forall|k: int| 0 <= k < of.len() implies holds(a, #[trigger] of[k], 0) == holds(
        b,
        of[k],
        0,
    ) by {
        assert(true_when(w, filters[k].0, here, holds(a, of[k], 0)));
        assert(true_when(w, filters[k].0, here, holds(b, of[k], 0)));
        assert(is_test(filters[k].0));
        let t = choose|t: means::Predicate| #[trigger] says(filters[k].0.formal(), t);
        assert(tells(w, t, here, holds(a, of[k], 0)));
        assert(tells(w, t, here, holds(b, of[k], 0)));
        reveal(tells);
        assert(alike(here, here));
    }
}

/// Whether a row below is that of these values: each column that a line makes has the value of
/// its variable, and with them the row fits what the pages ask after the lines.
pub(super) open spec fn is_found(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    columns: Seq<(String, Term)>,
    lines: Seq<Assigned>,
    condition: Seq<Line>,
    row: Record,
    q: Asked,
) -> bool {
    let values = values_by(q, lines);
    &&& turned_told(w, columns, at, row, values)
    &&& is_asked(
        first,
        l,
        ctx,
        w,
        at,
        condition,
        over(row, pairs_with(columns, values)),
        ask_by(q, lines, lines.len() as int),
    )
}

/// The same of each row, with what is asked of it.
pub(super) open spec fn are_found(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    at: Scope,
    columns: Seq<(String, Term)>,
    lines: Seq<Assigned>,
    condition: Seq<Line>,
    rows: Table,
    asks: Seq<Asked>,
) -> bool {
    &&& asks.len() == rows.len()
    &&& forall|n: int|
        0 <= n < rows.len() ==> is_found(
            first,
            l,
            ctx,
            w,
            at,
            columns,
            lines,
            condition,
            (#[trigger] rows[n]).row,
            asks[n],
        )
}

// ---- The rows
/// The places of the rows that the condition is met for, after the lines of `outcome`.
pub(super) open spec fn places_met(
    asks: Seq<Asked>,
    lines: Seq<Assigned>,
    condition: Seq<Line>,
) -> Seq<int> {
    Seq::new(asks.len(), |n: int| n).filter(
        |n: int| condition_met(ask_by(asks[n], lines, lines.len() as int), condition),
    )
}

/// A row with the columns of `outcome`.
pub(super) open spec fn with_values(
    columns: Seq<(String, Term)>,
    lines: Seq<Assigned>,
    t: Tuple,
    q: Asked,
) -> Tuple {
    Tuple { row: over(t.row, pairs_with(columns, values_by(q, lines))), ..t }
}

/// The rows that the condition leaves, with those columns.
pub(super) open spec fn rows_left(
    columns: Seq<(String, Term)>,
    lines: Seq<Assigned>,
    condition: Seq<Line>,
    rows: Table,
    asks: Seq<Asked>,
) -> Table {
    places_met(asks, lines, condition).map_values(
        |n: int| with_values(columns, lines, rows[n], asks[n]),
    )
}

/// What is kept of some rows is kept of their places.
proof fn lemma_kept_places(rows: Table, keep: spec_fn(Record) -> bool, met: spec_fn(int) -> bool)
    requires
        forall|n: int| 0 <= n < rows.len() ==> keep((#[trigger] rows[n]).row) == met(n),
    ensures
        kept(rows, keep) == Seq::new(rows.len(), |n: int| n).filter(met).map_values(
            |n: int| rows[n],
        ),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let all = Seq::new(rows.len(), |n: int| n);
    if rows.len() > 0 {
        let less = rows.drop_last();
        let few = Seq::new(less.len(), |n: int| n);
        assert forall|n: int| 0 <= n < less.len() implies keep((#[trigger] less[n]).row) == met(
            n,
        ) by {
            assert(less[n] == rows[n]);
        }
        lemma_kept_places(less, keep, met);
        assert(all.drop_last() =~= few);
        assert(all.last() == rows.len() - 1);
        let some = few.filter(met);
        assert forall|k: int| 0 <= k < some.len() implies 0 <= #[trigger] some[k] < less.len() by {
            opentide_semantics::algebra::seqs::lemma_filter_has(few, met, some[k]);
            assert(some.contains(some[k]));
            let i = choose|i: int| 0 <= i < few.len() && few[i] == some[k];
            assert(few[i] == i);
        }
        assert(some.map_values(|n: int| less[n]) =~= some.map_values(|n: int| rows[n]));
        let last = rows.len() - 1;
        assert(keep(rows[last].row) == met(last));
        assert(some.push(last).map_values(|n: int| rows[n]) =~= some.map_values(
            |n: int| rows[n],
        ).push(rows[last]));
    } else {
        assert(kept(rows, keep) =~= Seq::empty());
        assert(all.filter(met) =~= Seq::empty());
        assert(all.filter(met).map_values(|n: int| rows[n]) =~= Seq::empty());
    }
}

/// The rows of `outcome` and `condition` over some rows: each has the value that the pages say
/// each variable holds, and those stay for which the condition is met.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_found_rows(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term, ByteSpan)>,
    lines: Seq<Assigned>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    condition: Seq<Line>,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
        stands_over(j, from, columns, filters),
        says_plan(j, p),
        are_conditions(first, l, ctx, filters, of, condition),
    ensures
        says_plan(from, source.0),
        within(source.1, at),
        table(w, source.0, source.1) matches Err(stop) ==> table(w, p, at) == Err::<Table, Stop>(
            stop,
        ),
        table(w, source.0, source.1) matches Ok(rows) ==> forall|asks: Seq<Asked>| #[trigger]
            are_found(first, l, ctx, w, at, sets_of(columns), lines, condition, rows, asks)
                ==> table(w, p, at) == Ok::<Table, Stop>(
                rows_left(sets_of(columns), lines, condition, rows, asks),
            ),
{
    hide(fits);
    hide(lines_ready);
    hide(condition_met);
    hide(turned_told);
    hide(are_conditions);
    let set = sets_of(columns);
    let m = choose|m: formal::Json| #[trigger]
        sets_turned(m, from, set) && forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> is_sifted(m, filters, p);
    assert(is_sifted(m, filters, p));
    let n = nodes(filters);
    let (mid, there) = (plan_under(p, n), scope_under(at, n));
    lemma_sifted_under(m, filters, p, at);
    lemma_terms_read(m, from, set, mid);
    let good = |row: Record| exists|v: Seq<Value>| #[trigger] are_told(w, set, at, row)(v);
    let values = |row: Record| choose|v: Seq<Value>| #[trigger] are_told(w, set, at, row)(v);
    assert forall|row: Record| #[trigger] good(row) implies turned_told(
        w,
        set,
        at,
        row,
        values(row),
    ) by {
        let v = choose|v: Seq<Value>| #[trigger] are_told(w, set, at, row)(v);
        assert(are_told(w, set, at, row)(v));
    }
    let source = lemma_turned_rows(w, m, from, set, mid, there, at, values, good);
    let asked = |row: Record|
        choose|q: Asked| #[trigger] is_asked(first, l, ctx, w, at, condition, row, q);
    match table(w, source.0, source.1) {
        Err(stop) => {
            lemma_condition_keeps(first, l, ctx, w, at, filters, of, condition, asked, m, p);
        },
        Ok(rows) => {
            assert forall|asks: Seq<Asked>| #[trigger]
                are_found(first, l, ctx, w, at, set, lines, condition, rows, asks) implies table(
                w,
                p,
                at,
            ) == Ok::<Table, Stop>(rows_left(set, lines, condition, rows, asks)) by {
                lemma_rows_found(
                    first,
                    l,
                    ctx,
                    w,
                    m,
                    set,
                    lines,
                    filters,
                    of,
                    condition,
                    p,
                    at,
                    rows,
                    asks,
                    values,
                    good,
                    asked,
                );
            }
        },
    }
    source
}

/// The same of one table.
#[verifier::spinoff_prover]
proof fn lemma_rows_found(
    first: Lowering,
    l: Lowering,
    ctx: Ctx,
    w: World,
    m: formal::Json,
    set: Seq<(String, Term)>,
    lines: Seq<Assigned>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    condition: Seq<Line>,
    p: means::Plan,
    at: Scope,
    rows: Table,
    asks: Seq<Asked>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    asked: spec_fn(Record) -> Asked,
)
    requires
        is_sifted(m, filters, p),
        are_conditions(first, l, ctx, filters, of, condition),
        forall|k: int| 0 <= k < set.len() ==> readable_as((#[trigger] set[k]).1),
        forall|k: int| 0 <= k < filters.len() ==> is_test((#[trigger] filters[k]).0),
        good == (|row: Record| exists|v: Seq<Value>| #[trigger] are_told(w, set, at, row)(v)),
        forall|row: Record| #[trigger] good(row) ==> turned_told(w, set, at, row, values(row)),
        forall|row: Record, q: Asked| #[trigger]
            is_asked(first, l, ctx, w, at, condition, row, q) ==> is_asked(
                first,
                l,
                ctx,
                w,
                at,
                condition,
                row,
                asked(row),
            ),
        (forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row)) ==> table(
            w,
            plan_under(p, nodes(filters)),
            scope_under(at, nodes(filters)),
        ) == Ok::<Table, Stop>(rows.map_values(turned(set, values))),
        are_found(first, l, ctx, w, at, set, lines, condition, rows, asks),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(rows_left(set, lines, condition, rows, asks)),
{
    hide(fits);
    hide(lines_ready);
    hide(condition_met);
    hide(turned_told);
    hide(are_conditions);
    let made = rows.map_values(turned(set, values));
    let last = lines.len() as int;
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) && values(
        rows[i].row,
    ) == values_by(asks[i], lines) by {
        let row = rows[i].row;
        let mine = values_by(asks[i], lines);
        assert(is_found(first, l, ctx, w, at, set, lines, condition, row, asks[i]));
        assert(are_told(w, set, at, row)(mine));
        assert(good(row));
        assert(mine.len() == set.len() && values(row).len() == set.len()) by {
            reveal(turned_told);
        }
        lemma_one_told(w, set, at, row, mine, values(row), set.len());
        assert(mine.take(set.len() as int) =~= mine);
        assert(values(row).take(set.len() as int) =~= values(row));
    }
    assert forall|i: int| 0 <= i < made.len() implies made[i] == with_values(
        set,
        lines,
        rows[i],
        asks[i],
    ) && is_asked(
        first,
        l,
        ctx,
        w,
        at,
        condition,
        (#[trigger] made[i]).row,
        ask_by(asks[i], lines, last),
    ) by {
        assert(good(rows[i].row));
        assert(is_found(first, l, ctx, w, at, set, lines, condition, rows[i].row, asks[i]));
    }
    assert forall|i: int| 0 <= i < made.len() implies asks_row(
        first,
        l,
        ctx,
        w,
        at,
        asked,
        condition,
        (#[trigger] made[i]).row,
    ) && condition_met(asked(made[i].row), condition) == condition_met(
        ask_by(asks[i], lines, last),
        condition,
    ) by {
        let row = made[i].row;
        let q = ask_by(asks[i], lines, last);
        assert(is_asked(first, l, ctx, w, at, condition, row, q));
        assert(is_asked(first, l, ctx, w, at, condition, row, asked(row)));
        lemma_one_met(first, l, ctx, w, at, filters, of, condition, row, asked(row), q);
    }
    lemma_condition_keeps(first, l, ctx, w, at, filters, of, condition, asked, m, p);
    let met = |n: int| condition_met(ask_by(asks[n], lines, last), condition);
    let keep = |row: Record| condition_met(asked(row), condition);
    lemma_kept_places(made, keep, met);
    let places = places_met(asks, lines, condition);
    assert(Seq::new(made.len(), |n: int| n) =~= Seq::new(asks.len(), |n: int| n));
    assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k] < rows.len() by {
        let all = Seq::new(asks.len(), |n: int| n);
        opentide_semantics::algebra::seqs::lemma_filter_has(all, met, places[k]);
        assert(places.contains(places[k]));
        let i = choose|i: int| 0 <= i < all.len() && all[i] == places[k];
        assert(all[i] == i);
    }
    assert(places.map_values(|n: int| made[n]) =~= rows_left(set, lines, condition, rows, asks));
}

} // verus!
