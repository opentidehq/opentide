//! `take`, `limit` and `sample` (#5243): the lowering of a stage that lets so many rows stay
//! gives rows that KQL's meaning allows.
//!
//! A `keep` with no order takes any rows of its input, whichever its engine picks. So does KQL's
//! `take`: "there is no guarantee which records are returned, unless the source data is sorted".
//! It is covered of every table that no `sort` put in an order. `sample` picks too, and is covered
//! of every table.
//!
//! The count is a number that the query writes, or a `let` of one ([`written_count`]), of 32
//! bits. Of `take -1` a module has a box, and Kusto no rows; of a count that 32 bits do not
//! hold it has a box too, and Kusto all rows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

use super::Kql;
pub(in crate::kql) use super::meaning::tables::rows::any_order;
use super::meaning::tables::rows::{exactly, in_any_order, in_order_of, reorders, with_rows};
use super::meaning::tables::{after, count_of, sampled, taken};
use super::meaning::{Asked, Tabled, constant};
use super::staged::{
    after_stage, at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands,
    stood, walks_stage,
};
use super::tree::{Does, Expr, Of, Says, Stage, Stands};
use super::types::{Table, Type};
use crate::form::{Constant, Order, Value as _};
use crate::made::nodes::is_node;
use crate::made::{says_plan, says_term};
use crate::told::first_in;
use crate::told::firsts::lemma_firsts_node;
use crate::told::rows::lemma_keep_sorted_on;

verus! {

// ------------------------------------------------------------------ what is covered
/// The number that the query writes for a stage: a whole number, or a `let` of one.
pub(in crate::kql) open spec fn written_count(e: Expr) -> Option<int>
    decreases e,
{
    match e.says {
        Says::Literal(literal) => match literal.value {
            Some((Constant::Int(n), _)) => Some(n as int),
            _ => None,
        },
        Says::Name(name) => match name.stands {
            Stands::Let(one) => match one.of {
                Of::Value(value) => written_count(value),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether a count is one that a `keep` can have.
pub(in crate::kql) open spec fn keeps_so_many(n: Option<Expr>) -> bool {
    n matches Some(e) && written_count(e) matches Some(n) && 0 <= n <= u32::MAX
}

/// Whether the proof covers a `take`, a `limit` or a `sample` of this table.
pub(in crate::kql) open spec fn covers_take(t: Tabled, word: Text, n: Option<Expr>) -> bool {
    &&& keeps_so_many(n)
    &&& word == "sample"@ || !t.sorted
}

/// The number that the query writes is the count that the meaning reads.
pub(in crate::kql) proof fn lemma_written_count(q: Asked, e: Expr)
    requires
        q.columns.len() == 0,
        written_count(e) is Some,
    ensures
        constant(q, e) == Some(Value::Int(written_count(e)->0)),
    decreases e,
{
    if let Says::Name(name) = e.says {
        if let Stands::Let(one) = name.stands {
            if let Of::Value(value) = one.of {
                lemma_written_count(super::meaning::outside(q), value);
            }
        }
    }
}

// ------------------------------------------------------------------ the plan
/// Whether the keys of an order are these columns, each in its direction.
pub(in crate::kql) open spec fn orders_by(by: Seq<(String, Dir, Place)>, order: Order) -> bool {
    &&& order.0@.len() == by.len()
    &&& forall|i: int|
        0 <= i < by.len() ==> {
            let key = #[trigger] order.0@[i];
            &&& forall|x: means_as::Term| #[trigger]
                says_term(key.0.formal(), x) ==> x == means_as::Term::Field(by[i].0@, None)
            &&& key.1.formal() == by[i].1.formal()
            &&& key.2.formal() == by[i].2.formal()
        }
}

/// Whether a table is the first rows of another, in the order that it has.
pub(in crate::kql) open spec fn is_cut(from: Table, to: Table, n: u32) -> bool {
    &&& to == (Table { plan: to.plan, ..from })
    &&& exists|order: Order| #[trigger]
        orders_by(from.order@, order) && is_node(
            to.plan.formal(),
            "keep"@,
            seq![
                ("input"@, from.plan.formal()),
                ("n"@, n.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        )
}

/// The first rows of a table in an order are the first of its rows in that order.
pub(in crate::kql) proof fn lemma_first_rows(rows: Tuples, order: Seq<int>, n: nat)
    requires
        is_order(order, rows.len()),
    ensures
        bare_rows(first_in(rows, order, n)) == (if n == 0 {
            Seq::empty()
        } else if n >= rows.len() {
            in_order_of(bare_rows(rows), order)
        } else {
            in_order_of(bare_rows(rows), order).take(n as int)
        }),
{
    let all = in_order_of(bare_rows(rows), order);
    let some = bare_rows(first_in(rows, order, n));
    assert forall|i: int| 0 <= i < some.len() implies some[i] == #[trigger] all[i] by {
        assert(0 <= order[i] < rows.len());
    }
    if n == 0 {
        assert(some =~= Seq::empty());
    } else if n >= rows.len() {
        assert(some =~= all);
    } else {
        assert(some =~= all.take(n as int));
    }
}

/// A `keep` with no order gives what `take` allows of a table whose rows are allowed as they
/// come in any order, at one place.
proof fn lemma_cut_here(
    q: Asked,
    t: Tabled,
    s: Tabled,
    n: nat,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.columns == t.columns,
        s.stored == t.stored,
        forall|stop: Stop| #[trigger]
            (t.may)(Err::<Seq<Record>, Stop>(stop)) ==> (s.may)(Err::<Seq<Record>, Stop>(stop)),
        forall|rows: Seq<Record>, order: Seq<int>|
            #![trigger in_order_of(rows, order)]
            (t.may)(Ok(rows)) && is_order(order, rows.len()) ==> (s.may)(
                Ok(in_order_of(rows, order)),
            ),
        p matches means_as::Plan::Keep { input, n: count, per, order, ties, past } && gives_so(
            q,
            t,
            w,
            *input,
            at.part(0),
        ) && count == means_as::Choice::Set(n) && per.terms.len() == 0 && ties
            == means_as::Choice::Set(KeepTies::Pick) && past == means_as::Choice::Set(PastKeep::Cut)
            && (order matches means_as::Choice::Set(keys) && keys.len() == 0),
    ensures
        gives_so(q, taken(s, n as int), w, p, at),
{
    let u = taken(s, n as int);
    let none = |row: Record| Seq::<Value>::empty();
    lemma_keep_sorted_on(w, p, at, none, |row: Record| true);
    if let means_as::Plan::Keep { input, order, .. } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
                assert((s.may)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let made = table(w, p, at)->Ok_0;
                let found = choose|found: Seq<int>| #[trigger]
                    is_order(found, rows.len()) && crate::told::rows::is_sorted(
                        rows,
                        found,
                        crate::told::rows::directions(w.env, order->Set_0),
                        none,
                    ) && made == first_in(rows, found, n);
                lemma_first_rows(rows, found, n);
                let all = in_order_of(of, found);
                let g = Ok::<Seq<Record>, Stop>(all);
                assert((t.may)(Ok::<Seq<Record>, Stop>(of)));
                assert((s.may)(g));
                assert(all.len() == rows.len());
                assert((u.may)(Ok::<Seq<Record>, Stop>(bare_rows(made))));
                assert forall|i: int| 0 <= i < bare_rows(made).len() implies fits_row(
                    q,
                    u,
                    #[trigger] bare_rows(made)[i],
                ) by {
                    assert(0 <= found[i] < rows.len());
                    assert(made[i] == rows[found[i]]);
                    assert(of[found[i]] == bare_rows(made)[i]);
                    assert(fits_row(q, t, of[found[i]]));
                }
            },
        }
    }
}

/// The plan of such a table gives what the stage allows.
proof fn lemma_cut_plan(
    q: Asked,
    t: Tabled,
    s: Tabled,
    n: u32,
    named: Seq<(Text, formal::Json)>,
    from: Table,
    to: Table,
)
    requires
        s.columns == t.columns,
        s.stored == t.stored,
        s.beside == t.beside,
        forall|stop: Stop| #[trigger]
            (t.may)(Err::<Seq<Record>, Stop>(stop)) ==> (s.may)(Err::<Seq<Record>, Stop>(stop)),
        forall|rows: Seq<Record>, order: Seq<int>|
            #![trigger in_order_of(rows, order)]
            (t.may)(Ok(rows)) && is_order(order, rows.len()) ==> (s.may)(
                Ok(in_order_of(rows, order)),
            ),
        from.order@.len() == 0,
        is_cut(from, to, n),
        gives(from.plan.formal(), named, q, t),
    ensures
        gives(to.plan.formal(), named, q, taken(s, n as int)),
{
    reveal(gives);
    let (j, r) = (from.plan.formal(), to.plan.formal());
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
        says_plan(r, p) && runs(q, w, named) && stood(
            taken(s, n as int),
            at,
        ) implies #[trigger] gives_so(q, taken(s, n as int), w, p, at) by {
        lemma_firsts_node(r, j, n, order, p);
        if let means_as::Plan::Keep { input, .. } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            lemma_cut_here(q, t, s, n as nat, w, p, at);
        }
    }
}

/// What the lowering of `take`, `limit` and `sample` makes is such a `keep` of the table it
/// had.
pub(in crate::kql) proof fn lemma_cut(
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
        keeps_so_many(n) && from.copies.keeps_none() && from.order@.len() == 0 ==> after_it == k
            && is_cut(from, to, written_count(n->0)->0 as u32),
    ensures
        walks_stage(k, from, after_it, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && super::staged::covers_stage(
            q,
            t,
            s,
        ) implies carries(k, from, after_it, to, q, t, after_stage(q, t, s)) by {
        let e = n->0;
        let many = written_count(e)->0;
        lemma_written_count(after(q, t), e);
        assert(count_of(after(q, t), n) == Some(many));
        let of = with_rows(t, in_any_order(t.may));
        let cut = taken(of, many);
        let u = Tabled { sorted: false, ..cut };
        assert(after_stage(q, t, s) == u);
        assert(at_work(k, to, q, u));
        if stands(k, from, q, t) {
            assert forall|stop: Stop| #[trigger] (t.may)(Err::<Seq<Record>, Stop>(stop)) implies (
            of.may)(Err::<Seq<Record>, Stop>(stop)) by {
                let g = Err::<Seq<Record>, Stop>(stop);
                assert(reorders(t.may, g, Seq::empty(), g));
            }
            assert forall|rows: Seq<Record>, order: Seq<int>|
                #![trigger in_order_of(rows, order)]
                (t.may)(Ok(rows)) && is_order(order, rows.len()) implies (of.may)(
                Ok(in_order_of(rows, order)),
            ) by {
                let g = Ok::<Seq<Record>, Stop>(rows);
                assert(reorders(t.may, g, order, Ok(in_order_of(rows, order))));
            }
            lemma_cut_plan(q, t, of, many as u32, k.s.named(), from, to);
            assert(gives(to.plan.formal(), k.s.named(), q, cut));
            reveal(gives);
            assert forall|w: World, p: means_as::Plan, at: Scope|
                says_plan(to.plan.formal(), p) && runs(q, w, k.s.named()) && bare(
                    at,
                ) implies #[trigger] gives_so(q, u, w, p, at) by {
                assert(gives_so(q, cut, w, p, at));
            }
        }
    }
}

/// A `take` after a `sort` is not covered: it gives the first rows, and the plan any.
proof fn check_a_take_of_sorted_rows_is_left(q: Asked, t: Tabled, by: Stage, s: Stage)
    requires
        by.is is Sort,
        s.is matches Does::Take(word, n) && word@ == "take"@,
    ensures
        !super::staged::covers_stage(q, after_stage(q, t, by), s),
{
    reveal_strlit("take");
    reveal_strlit("sample");
    assert("take"@.len() != "sample"@.len());
}

} // verus!
