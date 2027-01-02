//! `take` in a run of stages (#5243): the first rows by their places are the first rows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, gives as term_gives, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Order as Stood, Record, Text, Value, column, key, keys, one};
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::arithmetic::mul::lemma_mul_strict_inequality;
use vstd::prelude::*;

use super::{By, at, carries_at, covers_way, has_place, real_stage, rows_at, walks_in_run, walks_way};
use crate::form::{Order, Value as _};
use crate::kql::Kql;
use crate::kql::cut::{
    is_cut, keeps_so_many, lemma_first_rows, lemma_written_count, orders_by, written_count,
};
use crate::kql::meaning::tables::rows::in_order_of;
use crate::kql::meaning::tables::{after, count_of, taken};
use crate::kql::meaning::{Asked, Tabled};
use crate::kql::ordered::{are_placed, are_put, goes_up, lemma_placed, place, put, with_places};
use crate::kql::sorted::order_is_read;
use crate::kql::staged::{
    at_work, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands, stood,
};
use crate::kql::tree::{Does, Expr, Stage};
use crate::kql::types::Table;
use crate::made::nodes::{is_node, lemma_order_key, lemma_set};
use crate::made::says_plan;
use crate::told::applied::lemma_with_map;
use crate::told::first_in;
use crate::told::firsts::lemma_firsts_node;
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_on, stands as stand};

verus! {

/// What the column of the places gives of a row.
spec fn own() -> spec_fn(Record) -> Seq<Value> {
    |row: Record| seq![one(column(Value::Map(row), place()))]
}

/// Of two places the greater stands after the other.
#[verifier::spinoff_prover]
proof fn lemma_places_stand(by: Seq<(Dir, Place)>, a: int, b: int)
    requires
        by.len() == 1,
        by[0].0 is Asc,
        a > b,
    ensures
        stand(by, as_keys(seq![Value::Int(a)]), as_keys(seq![Value::Int(b)]), 1) is After,
{
    let by_two = opentide_semantics::value::two_to(1074);
    reveal_with_fuel(stand, 2);
    lemma_two_to_is_there(1074);
    lemma_mul_strict_inequality(b, a, by_two);
    let (x, y) = (as_keys(seq![Value::Int(a)]), as_keys(seq![Value::Int(b)]));
    assert(x[0] == key(Value::Int(a)) && y[0] == key(Value::Int(b)));
    assert(keys(x[0], y[0]) is After);
}

proof fn lemma_two_to_is_there(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    if 0 < n {
        lemma_two_to_is_there((n - 1) as nat);
    }
}

/// Numbers of an order that go up are each the one of its place.
proof fn lemma_up_is_same(of: Seq<int>, n: nat, i: int)
    requires
        is_order(of, n),
        goes_up(of),
        0 <= i < n,
    ensures
        of[i] >= i,
    decreases i,
{
    if 0 < i {
        lemma_up_is_same(of, n, i - 1);
        assert(of[i - 1] < of[i]);
    }
}

proof fn lemma_up_is_no_more(of: Seq<int>, n: nat, i: int)
    requires
        is_order(of, n),
        goes_up(of),
        0 <= i < n,
    ensures
        of[i] <= i,
    decreases n - i,
{
    if i + 1 < n {
        lemma_up_is_no_more(of, n, i + 1);
        assert(of[i] < of[i + 1]);
    } else {
        assert(0 <= of[i] < n);
    }
}

/// Rows that are in the order of their places stay as they are.
#[verifier::spinoff_prover]
proof fn lemma_order_is_same(
    rows: Tuples,
    bare: Seq<Record>,
    nums: Seq<int>,
    found: Seq<int>,
    by: Seq<(Dir, Place)>,
)
    requires
        are_put(bare_rows(rows), bare, nums),
        goes_up(nums),
        is_order(found, rows.len()),
        is_sorted(rows, found, by, own()),
        by.len() == 1,
        by[0].0 is Asc,
    ensures
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] found[i] == i,
{
    assert forall|i: int| 0 <= i < rows.len() implies own()((#[trigger] rows[i]).row) == seq![
        Value::Int(nums[i]),
    ] by {
        assert(bare_rows(rows)[i] == put(bare[i], nums[i]));
        lemma_with_map(bare[i], place(), Value::Int(nums[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < found.len() implies #[trigger] found[i]
        < #[trigger] found[j] by {
        let (a, b) = (found[i], found[j]);
        assert(0 <= a < rows.len() && 0 <= b < rows.len() && a != b);
        if a > b {
            assert(nums[b] < nums[a]);
            lemma_places_stand(by, nums[a], nums[b]);
            assert(own()(rows[a].row) == seq![Value::Int(nums[a])]);
            assert(own()(rows[b].row) == seq![Value::Int(nums[b])]);
        }
    }
    assert(goes_up(found));
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] found[i] == i by {
        lemma_up_is_same(found, rows.len(), i);
        lemma_up_is_no_more(found, rows.len(), i);
    }
}

/// The first of some rows with their places are the first rows, with theirs.
#[verifier::spinoff_prover]
proof fn lemma_first_placed(q: Asked, t: Tabled, n: nat, rows: Tuples, found: Seq<int>)
    requires
        are_placed(t.may, bare_rows(rows)),
        is_order(found, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] found[i] == i,
    ensures
        are_placed(taken(t, n as int).may, bare_rows(first_in(rows, found, n))),
{
    let of = bare_rows(rows);
    let (bare, nums) = choose|bare: Seq<Record>, nums: Seq<int>| #[trigger]
        are_put(of, bare, nums) && goes_up(nums) && (t.may)(Ok(bare));
    let some = bare_rows(first_in(rows, found, n));
    let m = if n < rows.len() {
        n
    } else {
        rows.len()
    };
    let (few, those) = (bare.take(m as int), nums.take(m as int));
    lemma_first_rows(rows, found, n);
    assert(in_order_of(of, found) =~= of);
    assert(some =~= of.take(m as int));
    assert(are_put(some, few, those));
    assert(goes_up(those));
    let g = Ok::<Seq<Record>, Stop>(bare);
    assert((t.may)(g));
    if n == 0 {
        assert(few =~= Seq::empty());
    } else if n >= rows.len() {
        assert(few =~= bare);
    }
    assert((taken(t, n as int).may)(Ok::<Seq<Record>, Stop>(few)));
    lemma_placed(taken(t, n as int).may, some, few, those);
}

/// A `keep` in the order of the places gives the first rows, at one place.
#[verifier::spinoff_prover]
proof fn lemma_first_here(q: Asked, t: Tabled, n: nat, w: World, p: means_as::Plan, at: Scope)
    requires
        p matches means_as::Plan::Keep { input, n: count, per, order, ties, past } && gives_so(
            q,
            with_places(t),
            w,
            *input,
            at.part(0),
        ) && count == means_as::Choice::Set(n) && per.terms.len() == 0 && ties
            == means_as::Choice::Set(KeepTies::Pick) && past == means_as::Choice::Set(PastKeep::Cut)
            && (order matches means_as::Choice::Set(by) && by.len() == 1 && by[0].by
            == means_as::Term::Field(place(), None) && directions(w.env, by)[0].0 is Asc),
    ensures
        gives_so(q, with_places(taken(t, n as int)), w, p, at),
{
    let u = taken(t, n as int);
    assert forall|here: Scope, j: int|
        crate::told::within(here, at) && 0 <= j < p->Keep_order->Set_0.len()
            implies #[trigger] term_gives(
        w,
        p->Keep_order->Set_0[j].by,
        here,
        own()(here.row)[j],
    ) by {
        reveal(term);
        reveal(term_gives);
    }
    lemma_keep_sorted_on(w, p, at, own(), |row: Record| true);
    if let means_as::Plan::Keep { input, order, .. } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
                assert((u.may)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let by = directions(w.env, order->Set_0);
                let made = table(w, p, at)->Ok_0;
                let found = choose|found: Seq<int>| #[trigger]
                    is_order(found, rows.len()) && is_sorted(rows, found, by, own()) && made
                        == first_in(rows, found, n);
                assert(are_placed(t.may, of));
                let (bare, nums) = choose|bare: Seq<Record>, nums: Seq<int>| #[trigger]
                    are_put(of, bare, nums) && goes_up(nums) && (t.may)(Ok(bare));
                lemma_order_is_same(rows, bare, nums, found, by);
                lemma_first_placed(q, t, n, rows, found);
                assert forall|i: int| 0 <= i < bare_rows(made).len() implies fits_row(
                    q,
                    with_places(u),
                    #[trigger] bare_rows(made)[i],
                ) by {
                    assert(found[i] == i);
                    assert(bare_rows(made)[i] == of[i]);
                    assert(fits_row(q, with_places(t), of[i]));
                }
            },
        }
    }
}

/// What the lowering makes of such a `take` gives the first rows, wherever it stands.
#[verifier::spinoff_prover]
proof fn lemma_first_plan(
    q: Asked,
    t: Tabled,
    n: u32,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        has_place(from),
        is_cut(from, to, n),
        gives(from.plan.formal(), named, q, with_places(t)),
    ensures
        gives(to.plan.formal(), named, q, with_places(taken(t, n as int))),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
    let u = with_places(taken(t, n as int));
    let order = choose|order: Order| #[trigger]
        orders_by(from.order@, order) && is_node(
            r,
            "keep"@,
            seq![
                ("input"@, j),
                ("n"@, n.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        );
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        lemma_firsts_node(r, j, n, order, p);
        if let means_as::Plan::Keep { input, order: said, .. } = p {
            let by = said->Set_0;
            lemma_order_key(order.0@[0], by[0]);
            let way = from.order@[0];
            lemma_set::<Dir>(way.1, by[0].dir);
            assert(by[0].by == means_as::Term::Field(place(), None));
            assert(gives_so(q, with_places(t), w, *input, at.part(0)));
            lemma_first_here(q, t, n as nat, w, p, at);
        }
    }
}

/// `take` keeps the places of the rows that stay.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_take_within(
    ordered: bool,
    k: Kql,
    from: Table,
    after_it: Kql,
    to: Table,
    word: Text,
    n: Option<Expr>,
    s: Stage,
)
    requires
        s.is matches Does::Take(w, e) && w@ == word && e == n,
        keeps_so_many(n) && word != "sample"@ ==> after_it == k && is_cut(
            from,
            to,
            written_count(n->0)->0 as u32,
        ),
    ensures
        walks_in_run(ordered, k, from, after_it, to, s),
{
    hide(stands);
    reveal(walks_way);
    assert forall|q: Asked, w: World, t: Tabled, none: By|
        #![trigger at_work(k, at(from, none, true), q, rows_at(t, true)), sees(q, w)]
        at_work(k, at(from, none, true), q, rows_at(t, true)) && sees(q, w) && none@.len() == 0
            && has_place(from) && covers_way(ordered, true, q, t, s) && ordered == order_is_read(
            q.names,
        ) implies carries_at(k, from, true, after_it, to, true, q, t, real_stage(q, t, s), none) by {
        let e = n->0;
        let many = written_count(e)->0;
        lemma_written_count(after(q, t), e);
        assert(count_of(after(q, t), n) == Some(many));
        let u = taken(t, many);
        assert(real_stage(q, t, s) == u);
        let (a, b) = (at(from, none, true), at(to, none, true));
        assert(at_work(k, b, q, with_places(u)));
        if stands(k, a, q, with_places(t)) {
            reveal(stands);
            lemma_first_plan(q, t, many as u32, k.s.named(), from, to);
        }
        assert(carries(k, a, k, b, q, with_places(t), with_places(u)));
    }
}

} // verus!
