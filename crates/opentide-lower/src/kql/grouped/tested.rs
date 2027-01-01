//! What an aggregate that counts asks of each row, a test where it has one, and that the count a
//! module gives of a group is the one that KQL's `summarize` allows (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred};
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::{item_value, values_in};
use super::super::frame::{asked, goes_on, had_room};
use super::super::meaning::tables::grouped::{
    aggregate, aggregated_of, keeps, member, of_each_row, of_group, places, rows_at, stop_of,
    tests_at,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::values::asks;
use super::super::meaning::{self, Asked, Tabled, test, value};
use super::super::scalar::Row;
use super::super::staged::{bare, bare_rows, fits_row, lemma_fits, reads_table, sees};
use super::super::tree::{Argument, Expr, Item, Says};
use super::rows::may_say;
use super::told::is_good;
use super::*;
use crate::cql::flow::folds_count::lemma_counting;
use crate::form::{Agg, Predicate, Value as _};
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
use crate::made::{dressed, put_in, says};
use crate::told::exact::{comes_to, may_be};
use crate::told::groups::counted;
use crate::told::{alike, tells};

verus! {

// ------------------------------------------------------------------ what it asks of a row
/// Whether a row is one whose keys and aggregates are covered.
pub(super) open spec fn is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
) -> spec_fn(Record) -> bool {
    |row: Record| is_good(q, t, keys)(row) && covers_calls(on_row(q, t, row), values_in(aggs))
}

/// What a test comes to at a row, where that is one outcome.
pub(super) open spec fn truth_at(q: Asked, t: Tabled, p: Expr, row: Record) -> Truth {
    choose|b: Truth| #[trigger] settles_on(test(on_row(q, t, row), p), b)
}

/// The rows that an aggregate counts, where it has a test: those that it is true of.
pub(super) open spec fn reads_where(q: Asked, t: Tabled, e: Expr) -> Option<
    spec_fn(Record) -> bool,
> {
    match tested(e) {
        Some(p) => Some(|row: Record| truth_at(q, t, p, row) is True),
        None => None,
    }
}

/// Whether its test may come to that at a row: it may come to something at all.
pub(super) open spec fn has_its_truth(q: Asked, t: Tabled, e: Expr, row: Record) -> bool {
    tested(e) matches Some(p) ==> test(on_row(q, t, row), p)(
        Ok::<Truth, Stop>(truth_at(q, t, p, row)),
    )
}

/// A walk of covered aggregates at such a row.
pub(super) proof fn lemma_calls_mean(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    aggs: Seq<Item>,
    made: Seq<Option<Predicate>>,
    q: Asked,
    t: Tabled,
    row: Record,
    w: World,
    here: Scope,
)
    requires
        walks_calls(k, row0, after, row1, values_in(aggs), made),
        reads_table(k, row0, q, t),
        fits_row(q, t, row),
        covers_calls(on_row(q, t, row), values_in(aggs)),
        sees(q, w),
        bare(here),
        here.row == row,
    ensures
        goes_on(k, after),
        had_room(k, after) ==> forall|n: int|
            0 <= n < aggs.len() ==> means_call(
                #[trigger] made[n],
                on_row(q, t, row),
                w,
                here,
                values_in(aggs)[n],
            ),
{
    let one = on_row(q, t, row);
    lemma_fits(q, t, row);
    assert(asked(k, row0, one));
    assert(asks(one, w, here));
}

/// What the module asks of a row is whether the test is true of it.
pub(super) proof fn lemma_test_tells(
    q: Asked,
    t: Tabled,
    e: Expr,
    meets: Option<Predicate>,
    w: World,
    here: Scope,
    c: means_as::Predicate,
)
    requires
        covers_call(on_row(q, t, here.row), e),
        means_call(meets, on_row(q, t, here.row), w, here, e),
        meets matches Some(p) && says(p.formal(), c),
    ensures
        reads_where(q, t, e) matches Some(is) && tells(w, c, here, is(here.row)),
        has_its_truth(q, t, e, here.row),
{
    let p = tested(e)->0;
    let may = test(on_row(q, t, here.row), p);
    let b = truth_at(q, t, p, here.row);
    assert(settles_on(may, b));
    assert(may_be(w, meets->0, here, may));
    assert(comes_to(w, c, here, may));
    reveal(comes_to);
    reveal(tells);
    assert forall|there: Scope| #[trigger] alike(there, here) implies pred(w, c, there) == Ok::<
        Truth,
        Stop,
    >(b) by {
        assert(may(pred(w, c, there)));
    }
    assert(alike(here, here));
    assert(may(pred(w, c, here)));
}

// ------------------------------------------------------------------ what a module reads
/// Whether an aggregate of a module counts the rows, those alone that meet this where it is
/// there.
pub(super) open spec fn is_counting(a: means_as::Aggregate, meets: Option<Predicate>) -> bool {
    &&& a.agg is Count
    &&& !a.each
    &&& a.order is None
    &&& a.estimate is None
    &&& a.of is None
    &&& match (meets, a.condition) {
        (Some(p), Some(c)) => says(p.formal(), c),
        (None, None) => true,
        _ => false,
    }
}

/// What such an aggregate is read as.
pub(super) proof fn lemma_count_read(
    j: formal::Json,
    name: Text,
    meets: Option<Predicate>,
    a: means_as::Aggregate,
)
    requires
        says_aggregate(j, a),
        count_json(j, name, meets),
    ensures
        a.name == name,
        is_counting(a, meets),
{
    if let Some(p) = meets {
        let base = aggregate_json(name, Agg::Rows);
        let bare = choose|bare: formal::Json|
            put_in(base, "where"@, p.formal(), bare) && #[trigger] dressed(j, bare);
        lemma_count_where(j, name, p, bare, a);
    } else {
        lemma_counting(j, name, None, a);
    }
}

/// The same of one with a condition.
proof fn lemma_count_where(
    j: formal::Json,
    name: Text,
    p: Predicate,
    bare: formal::Json,
    a: means_as::Aggregate,
)
    requires
        says_aggregate(j, a),
        put_in(aggregate_json(name, Agg::Rows), "where"@, p.formal(), bare),
        dressed(j, bare),
    ensures
        a.name == name,
        is_counting(a, Some(p)),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "at" "via" "written"
        "count"];
    let base = aggregate_json(name, Agg::Rows);
    let all = seq![("name"@, formal::Json::Str(name)), ("agg"@, formal::Json::Str("count"@))];
    assert(base->Object_0 =~= all);
    crate::made::lemma_absent(all);
    crate::made::lemma_there(all, 0);
    crate::made::lemma_there(all, 1);
    assert(get(bare, "name"@) == get(base, "name"@));
    assert(get(bare, "agg"@) == get(base, "agg"@));
    assert(get(bare, "of"@) == get(base, "of"@));
    assert(get(bare, "elements"@) == get(base, "elements"@));
    assert(get(bare, "order"@) == get(base, "order"@));
    assert(get(bare, "estimate"@) == get(base, "estimate"@));
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(bare, "name"@));
    assert(get(j, "agg"@) == get(bare, "agg"@));
    assert(get(j, "of"@) == get(bare, "of"@));
    assert(get(j, "where"@) == get(bare, "where"@));
    assert(get(j, "elements"@) == get(bare, "elements"@));
    assert(get(j, "order"@) == get(bare, "order"@));
    assert(get(j, "estimate"@) == get(bare, "estimate"@));
    reveal(opentide_semantics::form::agg);
}

// ------------------------------------------------------------------ what it says of a group
/// So many of some numbers are kept as of their places, where the two tests agree.
proof fn lemma_as_many(of: Seq<int>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> a(#[trigger] of[i]) == b(i),
    ensures
        of.filter(a).len() == places(of.len()).filter(b).len(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies a(#[trigger] less[i]) == b(i) by {
            assert(less[i] == of[i]);
        }
        lemma_as_many(less, a, b);
        assert(places(of.len()).drop_last() =~= places(less.len()));
        assert(a(of[of.len() - 1]) == b(of.len() - 1));
    }
}

/// What the module counts of a group is what `count()` or `countif(p)` may give of it.
pub(super) proof fn lemma_said_of(q: Asked, t: Tabled, it: Item, rows: Tuples, members: Seq<int>)
    requires
        aggregate_name(it) is Some,
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> has_its_truth(q, t, item_value(it), (#[trigger] rows[i]).row),
    ensures
        may_say(
            q,
            t,
            it,
            rows_at(bare_rows(rows), members),
            Value::Int(counted(rows, members, reads_where(q, t, item_value(it))).len() as int),
        ),
{
    let e = item_value(it);
    let few = rows_at(bare_rows(rows), members);
    let at = of_group(q, t, few);
    let n = members.len();
    lemma_count_named(t, e);
    assert(value(at, e) == meaning::plain(at, e));
    assert(meaning::plain(at, e) == meaning::call(at, e));
    assert(meaning::call(at, e) == aggregate(at, e));
    if let Some(p) = tested(e) {
        letters!["count" "countif"];
        let is = reads_where(q, t, e)->0;
        let ps = Seq::new(n, |i: int| Ok::<Truth, Stop>(truth_at(q, t, p, rows[members[i]].row)));
        let xs = Seq::new(n, |i: int| Ok::<Value, Stop>(Value::Missing));
        let v = Value::Int(counted(rows, members, Some(is)).len() as int);
        assert forall|i: int| 0 <= i < n implies test(member(at, few[i]), p)(#[trigger] ps[i]) by {
            assert(few[i] == rows[members[i]].row);
            assert(member(at, few[i]) == on_row(q, t, few[i]));
            assert(has_its_truth(q, t, e, rows[members[i]].row));
        }
        assert(tests_at(at, e, 0, ps));
        assert(stop_of(xs) is None && stop_of(ps) is None);
        let a = |i: int| is(rows[i].row);
        let b = keeps(Some(ps));
        lemma_as_many(members, a, b);
        assert(counted(rows, members, Some(is)) =~= members.filter(a));
        assert(of_each_row(n, xs, ps));
        assert(aggregated_of(at, e, n, false, Some(0int), None, None, xs, ps, Ok(v)));
    }
}

} // verus!
