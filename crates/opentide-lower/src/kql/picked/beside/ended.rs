//! The columns that a `map` makes after the `window`, beside a picked row (#5243): what an
//! aggregate of no value is in KQL, where a module's aggregate gives something else.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use crate::kql::grouped::saids_of;
use crate::kql::grouped::what_asks;
use opentide_semantics::env::{Scope, Stop, Table as Tuples, as_map};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::super::super::Kql;
use super::super::super::extended::item_value;
use super::super::super::frame::had_room;
use super::super::super::grouped::{
    all_suit, ends_one, ends_so, finish_of, is_ready, made_ty, reads_ty, rest_of, said,
};
use super::super::super::meaning::tables::grouped::{aggregates_of, keys_of, rows_at};
use super::super::super::meaning::{Asked, Tabled};
use super::super::super::projected::lemma_filled;
use super::super::super::sourced::lemma_map_read;
use super::super::super::staged::{at_work, bare_rows, gives, runs, stood};
use super::super::super::tabular::after::{finishes, has_there};
use super::super::super::tabular::picked::per_of;
use super::super::super::tree::{Item, Stage};
use super::super::super::types::Table;
use super::super::{few_of, groups_rows, picked_by, shown_of};
use super::kept::{
    added, is_row_beside, is_said_beside, is_windowed, lemma_beside_typed, rows_covered,
};
use super::window::lemma_beside_window;
use super::*;
use crate::form::{Term, Value as _};
use crate::made::{says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_over_in_order, lemma_over_map, lemma_same_columns, lemma_staying_less,
};
use crate::told::outcomes::{comes, just, worth_any};
use crate::told::rows::{lemma_map_on, within};
use crate::told::{alike, gives as term_gives};

verus! {

/// The values of the others, as they are after.
pub(super) open spec fn ended_said(q: Asked, t: Tabled, aggs: Seq<Item>, raw: Seq<Value>) -> Seq<
    Value,
> {
    Seq::new(raw.len(), |j: int| finish_of(q, t, what_asks(item_value(others_of(aggs)[j])), raw[j]))
}

/// Whether the column made after the `window` can read what one of the others gives.
pub(super) open spec fn is_ready_of(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    j: int,
    v: Value,
) -> bool {
    let e = item_value(others_of(aggs)[j]);
    is_ready(what_asks(e).which, reads_ty(q, t, what_asks(e)), v)
}

/// Whether these are what the `window` adds of some rows.
pub(super) open spec fn is_raw_said(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    rows: Seq<Record>,
    raw: Seq<Value>,
) -> bool {
    &&& raw.len() == others_of(aggs).len()
    &&& is_said_beside(q, t, aggs, rows, ended_said(q, t, aggs, raw))
    &&& forall|j: int|
        0 <= j < others_of(aggs).len() ==> is_ready_of(q, t, aggs, j, #[trigger] raw[j])
}

/// Whether this is the row `i` as the `window` gives it.
pub(super) open spec fn is_raw_row(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    i: int,
    row: Record,
) -> bool {
    exists|g: int, raw: Seq<Value>|
        {
            &&& 0 <= g < members.len()
            &&& members[g].contains(i)
            &&& #[trigger] is_raw_said(q, t, aggs, rows_at(all, members[g]), raw)
            &&& row == over(all[i], added(aggs, raw))
        }
}

/// `is_windowed`, before the columns made after the `window`.
pub(super) open spec fn is_raw_windowed(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
    out: Seq<Record>,
) -> bool {
    let pick = the_pick(aggs);
    &&& groups_rows(t, all, few_of(picked_by(keys, pick), shown_of(pick)), members)
    &&& which.len() == all.len()
    &&& out.len() == all.len()
    &&& which.no_duplicates()
    &&& forall|i: int| 0 <= i < all.len() ==> #[trigger] which.contains(i)
    &&& forall|k: int|
        #![trigger which[k]]
        #![trigger out[k]]
        0 <= k < out.len() ==> 0 <= which[k] < all.len() && is_raw_row(
            q,
            t,
            aggs,
            all,
            members,
            which[k],
            out[k],
        )
}

/// What is set after the `window`, at a row of it.
spec fn ends_at(q: Asked, t: Tabled, aggs: Seq<Item>, from: Seq<int>, row: Record) -> Seq<
    (Text, Value),
> {
    Seq::new(
        from.len(),
        |j: int|
            (
                other_names(aggs)[from[j]],
                finish_of(
                    q,
                    t,
                    what_asks(item_value(others_of(aggs)[from[j]])),
                    one(column(Value::Map(row), other_names(aggs)[from[j]])),
                ),
            ),
    )
}

/// Whether the columns made after the `window` can read a row of it.
spec fn can_end(q: Asked, t: Tabled, aggs: Seq<Item>, from: Seq<int>) -> spec_fn(Record) -> bool {
    |row: Record|
        forall|j: int|
            0 <= j < from.len() ==> is_ready_of(
                q,
                t,
                aggs,
                #[trigger] from[j],
                one(column(Value::Map(row), other_names(aggs)[from[j]])),
            )
}

/// Whether the columns made are those of the aggregates that ask for one.
spec fn ends_picked(q: Asked, t: Tabled, aggs: Seq<Item>, from: Seq<int>) -> bool {
    &&& forall|j: int|
        0 <= j < from.len() ==> 0 <= #[trigger] from[j] < others_of(aggs).len() && rest_of(
            what_asks(item_value(others_of(aggs)[from[j]])).which,
            reads_ty(q, t, what_asks(item_value(others_of(aggs)[from[j]]))),
        ) is Some
    &&& forall|i: int, j: int| 0 <= i < j < from.len() ==> #[trigger] from[i] < #[trigger] from[j]
    &&& forall|k: int|
        0 <= k < others_of(aggs).len() && rest_of(
            what_asks(item_value(others_of(aggs)[k])).which,
            reads_ty(q, t, what_asks(item_value(#[trigger] others_of(aggs)[k]))),
        ) is Some ==> from.contains(k)
}

/// The names of the others differ.
proof fn lemma_names_differ(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_beside(keys, aggs),
    ensures
        other_names(aggs).len() == others_of(aggs).len(),
        forall|i: int, j: int|
            0 <= i < j < other_names(aggs).len() ==> #[trigger] other_names(aggs)[i]
                != #[trigger] other_names(aggs)[j],
{
    let first = picked_by(keys, the_pick(aggs)) + named_in(shown_of(the_pick(aggs)));
    let mine = other_names(aggs);
    assert forall|i: int, j: int| 0 <= i < j < mine.len() implies #[trigger] mine[i]
        != #[trigger] mine[j] by {
        assert(names_beside(keys, aggs)[first.len() + i] == mine[i]);
        assert(names_beside(keys, aggs)[first.len() + j] == mine[j]);
    }
}

/// A row of the `window` with the columns made after it is the row in with the values as they
/// are after.
#[verifier::spinoff_prover]
proof fn lemma_ends_row(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    from: Seq<int>,
    base: Record,
    raw: Seq<Value>,
    row: Record,
)
    requires
        picks_beside(keys, aggs),
        ends_picked(q, t, aggs, from),
        in_order(base),
        raw.len() == others_of(aggs).len(),
        forall|j: int|
            0 <= j < others_of(aggs).len() ==> is_ready_of(q, t, aggs, j, #[trigger] raw[j]),
        row == over(base, added(aggs, raw)),
    ensures
        can_end(q, t, aggs, from)(row),
        over(row, ends_at(q, t, aggs, from, row)) == over(
            base,
            added(aggs, ended_said(q, t, aggs, raw)),
        ),
{
    lemma_names_differ(keys, aggs);
    let mine = other_names(aggs);
    let after = ended_said(q, t, aggs, raw);
    let (a, b) = (added(aggs, raw), added(aggs, after));
    let ends = ends_at(q, t, aggs, from, row);
    let titles = Seq::new(from.len(), |j: int| mine[from[j]]);
    lemma_over_in_order(base, a);
    lemma_over_in_order(base, b);
    lemma_over_in_order(row, ends);
    lemma_over_map(base, a);
    lemma_over_map(base, b);
    lemma_over_map(row, ends);
    assert forall|i: int, j: int| 0 <= i < j < titles.len() implies #[trigger] titles[i]
        != #[trigger] titles[j] by {
        assert(mine[from[i]] != mine[from[j]]);
    }
    lemma_filled(a, mine);
    lemma_filled(b, mine);
    lemma_filled(ends, titles);
    assert forall|k: int| 0 <= k < mine.len() implies column(Value::Map(row), #[trigger] mine[k])
        == raw[k] by {
        assert(as_map(a).contains_key(mine[k]));
        lemma_column_there(row, mine[k]);
    }
    assert forall|j: int| 0 <= j < from.len() implies is_ready_of(
        q,
        t,
        aggs,
        #[trigger] from[j],
        one(column(Value::Map(row), mine[from[j]])),
    ) && ends[j].1 == after[from[j]] by {
        assert(is_ready_of(q, t, aggs, from[j], raw[from[j]]));
    }
    let (x, y) = (as_map(over(row, ends)), as_map(over(base, b)));
    assert forall|c: Text|
        #![trigger x.dom().contains(c)]
        #![trigger y.dom().contains(c)]
        x.dom().contains(c) == y.dom().contains(c) && (x.dom().contains(c) ==> x[c] == y[c]) by {
        if as_map(ends).contains_key(c) {
            let j = choose|j: int|
                0 <= j < ends.len() && #[trigger] titles[j] == c && as_map(ends)[c] == ends[j].1;
            assert(mine[from[j]] == c);
            assert(as_map(b).contains_key(mine[from[j]]));
        } else if as_map(b).contains_key(c) {
            let k = choose|k: int|
                0 <= k < b.len() && #[trigger] mine[k] == c && as_map(b)[c] == b[k].1;
            assert(is_ready_of(q, t, aggs, k, raw[k]));
            if from.contains(k) {
                let j = choose|j: int| 0 <= j < from.len() && from[j] == k;
                assert(titles[j] == c);
                assert(as_map(ends).contains_key(titles[j]));
            }
            assert(as_map(a).contains_key(mine[k]));
            assert(raw[k] == after[k]);
        } else if as_map(a).contains_key(c) {
            let k = choose|k: int|
                0 <= k < a.len() && #[trigger] mine[k] == c && as_map(a)[c] == a[k].1;
            assert(as_map(b).contains_key(mine[k]));
        }
    }
    assert(x.dom() =~= y.dom());
    assert(x =~= y);
    lemma_same_columns(over(row, ends), over(base, b));
}

/// A term that may come to one value alone gives it.
proof fn lemma_gives_one(w: World, r: Term, x: means_as::Term, here: Scope, v: Value)
    requires
        worth_any(w, r, here, just(v)),
        says_term(r.formal(), x),
    ensures
        term_gives(w, x, here, v),
{
    assert(comes(w, x, here, just(v)));
    reveal(comes);
    reveal(term_gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies (
    opentide_semantics::meaning::term(w, x, there) matches Ok(u) && u == v) by {
        assert(just(v)(opentide_semantics::meaning::term(w, x, there)));
    }
}

/// The `map` after the `window` makes of its rows those with the values as they are after.
#[verifier::spinoff_prover]
proof fn lemma_beside_mapped(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    set: Seq<(String, Term)>,
    from: Seq<int>,
    calls: Seq<Made>,
    p: means_as::Plan,
    at: Scope,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
)
    requires
        picks_beside(keys, aggs),
        ends_picked(q, t, aggs, from),
        ends_so(set, from, other_names(aggs), calls, saids_of(values_in(others_of(aggs)))),
        calls.len() == others_of(aggs).len(),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                what_asks(item_value(others_of(aggs)[k])),
            ),
        p matches means_as::Plan::Map { input, set: made, keep, drop } && {
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& made.len() == set.len()
            &&& forall|i: int|
                0 <= i < made.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                    set[i].1.formal(),
                    made[i].1,
                )
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> rows_covered(
                q,
                t,
                keys,
                aggs,
                all,
            ) && is_raw_windowed(q, t, keys, aggs, all, members, which, bare_rows(rows))
        },
    ensures
        match table(w, *p->Map_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && is_windowed(
                q,
                t,
                keys,
                aggs,
                all,
                members,
                which,
                bare_rows(out),
            ),
        },
{
    let names = other_names(aggs);
    let values = |row: Record|
        Seq::new(
            from.len(),
            |j: int|
                finish_of(
                    q,
                    t,
                    what_asks(item_value(others_of(aggs)[from[j]])),
                    one(column(Value::Map(row), names[from[j]])),
                ),
        );
    let good = can_end(q, t, aggs, from);
    if let means_as::Plan::Map { input, set: made, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let mid = bare_rows(rows);
            assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
                assert(mid[i] == rows[i].row);
                let c = which[i];
                assert(is_raw_row(q, t, aggs, all, members, c, mid[i]));
                let (g, raw) = choose|g: int, raw: Seq<Value>|
                    {
                        &&& 0 <= g < members.len()
                        &&& members[g].contains(c)
                        &&& #[trigger] is_raw_said(q, t, aggs, rows_at(all, members[g]), raw)
                        &&& mid[i] == over(all[c], added(aggs, raw))
                    };
                assert(picks_at_good(q, t, keys, aggs, all[c]));
                lemma_ends_row(q, t, keys, aggs, from, all[c], raw, mid[i]);
            }
        }
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < made.len() implies #[trigger] term_gives(
            w,
            made[k].1,
            here,
            values(here.row)[k],
        ) by {
            let m = from[k];
            let name = names[m];
            let v = one(column(Value::Map(here.row), name));
            assert(is_ready_of(q, t, aggs, from[k], v));
            assert(ends_one(set[k], names[m], calls[m], what_asks(item_value(others_of(aggs)[m]))));
            assert(made_ty(calls[m]) == reads_ty(q, t, what_asks(item_value(others_of(aggs)[m]))));
            let rest = rest_of(
                what_asks(item_value(others_of(aggs)[m])).which,
                made_ty(calls[m]),
            )->0;
            assert(has_there(w, here, name, v) && rest.takes(v));
            lemma_gives_one(w, set[k].1, made[k].1, here, rest.made(v));
        }
        lemma_map_on(w, p, at, values, good);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let mid = bare_rows(rows);
            let last = table(w, p, at)->Ok_0;
            let out = bare_rows(last);
            assert forall|c: int|
                #![trigger which[c]]
                #![trigger out[c]]
                0 <= c < out.len() implies 0 <= which[c] < all.len() && is_row_beside(
                q,
                t,
                aggs,
                all,
                members,
                which[c],
                out[c],
            ) by {
                let row = rows[c].row;
                assert(mid[c] == row);
                let i = which[c];
                assert(is_raw_row(q, t, aggs, all, members, i, mid[c]));
                let (g, raw) = choose|g: int, raw: Seq<Value>|
                    {
                        &&& 0 <= g < members.len()
                        &&& members[g].contains(i)
                        &&& #[trigger] is_raw_said(q, t, aggs, rows_at(all, members[g]), raw)
                        &&& mid[c] == over(all[i], added(aggs, raw))
                    };
                assert(picks_at_good(q, t, keys, aggs, all[i]));
                lemma_ends_row(q, t, keys, aggs, from, all[i], raw, row);
                lemma_staying_less(row, drop, drop);
                assert(Seq::new(made.len(), |k: int| (made[k].0, values(row)[k])) =~= ends_at(
                    q,
                    t,
                    aggs,
                    from,
                    row,
                )) by {
                    assert forall|k: int| 0 <= k < made.len() implies #[trigger] made[k].0
                        == names[from[k]] by {
                        assert(ends_one(
                            set[k],
                            names[from[k]],
                            calls[from[k]],
                            what_asks(item_value(others_of(aggs)[from[k]])),
                        ));
                    }
                }
                assert(out[c] == over(row, ends_at(q, t, aggs, from, row)));
                assert(is_said_beside(
                    q,
                    t,
                    aggs,
                    rows_at(all, members[g]),
                    ended_said(q, t, aggs, raw),
                ));
            }
        }
    }
}

/// A row that may come is in order.
spec fn picks_at_good(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>, row: Record) -> bool {
    in_order(row)
}

/// With no column made after the `window`, its rows are as they are after.
proof fn lemma_beside_unmapped(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    which: Seq<int>,
    out: Seq<Record>,
)
    requires
        ends_picked(q, t, aggs, Seq::empty()),
        is_raw_windowed(q, t, keys, aggs, all, members, which, out),
    ensures
        is_windowed(q, t, keys, aggs, all, members, which, out),
{
    assert forall|c: int| #![trigger which[c]] #![trigger out[c]] 0 <= c < out.len() implies 0
        <= which[c] < all.len() && is_row_beside(q, t, aggs, all, members, which[c], out[c]) by {
        let i = which[c];
        assert(is_raw_row(q, t, aggs, all, members, i, out[c]));
        let (g, raw) = choose|g: int, raw: Seq<Value>|
            {
                &&& 0 <= g < members.len()
                &&& members[g].contains(i)
                &&& #[trigger] is_raw_said(q, t, aggs, rows_at(all, members[g]), raw)
                &&& out[c] == over(all[i], added(aggs, raw))
            };
        assert forall|j: int| 0 <= j < raw.len() implies #[trigger] ended_said(q, t, aggs, raw)[j]
            == raw[j] by {
            let others = others_of(aggs);
            assert(!Seq::<int>::empty().contains(j));
            assert(rest_of(
                what_asks(item_value(others[j])).which,
                reads_ty(q, t, what_asks(item_value(others[j]))),
            ) is None);
        }
        assert(ended_said(q, t, aggs, raw) =~= raw);
        assert(is_said_beside(q, t, aggs, rows_at(all, members[g]), raw));
    }
}

/// The columns that the walk made are those that ask for one.
proof fn lemma_beside_picked(
    q: Asked,
    t: Tabled,
    aggs: Seq<Item>,
    set: Seq<(String, Term)>,
    from: Seq<int>,
    calls: Seq<Made>,
)
    requires
        ends_so(set, from, other_names(aggs), calls, saids_of(values_in(others_of(aggs)))),
        calls.len() == others_of(aggs).len(),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                what_asks(item_value(others_of(aggs)[k])),
            ),
    ensures
        ends_picked(q, t, aggs, from),
{
    assert forall|j: int| 0 <= j < from.len() implies 0 <= #[trigger] from[j] < others_of(
        aggs,
    ).len() && rest_of(
        what_asks(item_value(others_of(aggs)[from[j]])).which,
        reads_ty(q, t, what_asks(item_value(others_of(aggs)[from[j]]))),
    ) is Some by {
        let m = from[j];
        assert(ends_one(
            set[j],
            other_names(aggs)[m],
            calls[m],
            what_asks(item_value(others_of(aggs)[m])),
        ));
        assert(made_ty(calls[m]) == reads_ty(q, t, what_asks(item_value(others_of(aggs)[m]))));
    }
    assert forall|k: int|
        0 <= k < others_of(aggs).len() && rest_of(
            what_asks(item_value(others_of(aggs)[k])).which,
            reads_ty(q, t, what_asks(item_value(#[trigger] others_of(aggs)[k]))),
        ) is Some implies from.contains(k) by {
        assert(made_ty(calls[k]) == reads_ty(q, t, what_asks(item_value(others_of(aggs)[k]))));
    }
}

/// (W) The rows of the `window`, with the columns made after it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_beside_completed(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
    w: World,
    window: opentide_semantics::json::Json,
    node: opentide_semantics::json::Json,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
        had_room(k, after),
        gives(from.plan.formal(), after.s.named(), q, t),
        is_window_of(
            window,
            from.plan.formal(),
            per_of(walked.made, shown_of(the_pick(aggregates_of(s)))),
            walked.aggs,
        ),
        is_completed(node, window, walked.set),
        says_plan(node, p),
        runs(q, w, after.s.named()),
        stood(t, at),
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|all: Seq<Record>, members: Seq<Seq<int>>, which: Seq<int>|
                #![trigger is_windowed(q, t, keys_of(s), aggregates_of(s), all, members, which, bare_rows(out))]
                rows_covered(q, t, keys_of(s), aggregates_of(s), all) && is_windowed(
                    q,
                    t,
                    keys_of(s),
                    aggregates_of(s),
                    all,
                    members,
                    which,
                    bare_rows(out),
                ),
        },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let set = walked.set;
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_beside_typed(k, from, after, s, walked, to, q, t, w);
    assert(from.copies.keeps_none() && from.order@.len() == 0);
    assert(ends_so(
        set,
        walked.ends,
        other_names(aggs),
        walked.calls,
        saids_of(values_in(others_of(aggs))),
    ));
    lemma_beside_picked(q, t, aggs, set, walked.ends, walked.calls);
    if set.len() > 0 {
        lemma_map_read(node, window, set, p);
    }
    let (pw, atw) = if set.len() == 0 {
        (p, at)
    } else {
        (*p->Map_input, at.part(0))
    };
    lemma_beside_window(k, from, after, s, walked, to, q, t, w, window, pw, atw);
    match table(w, pw, atw) {
        Err(stop) => {
            if set.len() > 0 {
                lemma_beside_mapped(
                    q,
                    t,
                    keys,
                    aggs,
                    w,
                    set,
                    walked.ends,
                    walked.calls,
                    p,
                    at,
                    Seq::empty(),
                    Seq::empty(),
                    Seq::empty(),
                );
            }
        },
        Ok(rows) => {
            let (all, members, which) = choose|
                all: Seq<Record>,
                members: Seq<Seq<int>>,
                which: Seq<int>,
            |
                #![trigger is_raw_windowed(q, t, keys, aggs, all, members, which, bare_rows(rows))]
                rows_covered(q, t, keys, aggs, all) && is_raw_windowed(
                    q,
                    t,
                    keys,
                    aggs,
                    all,
                    members,
                    which,
                    bare_rows(rows),
                );
            if set.len() == 0 {
                assert(walked.ends =~= Seq::empty());
                lemma_beside_unmapped(q, t, keys, aggs, all, members, which, bare_rows(rows));
            } else {
                lemma_beside_mapped(
                    q,
                    t,
                    keys,
                    aggs,
                    w,
                    set,
                    walked.ends,
                    walked.calls,
                    p,
                    at,
                    all,
                    members,
                    which,
                );
            }
        },
    }
}

} // verus!
