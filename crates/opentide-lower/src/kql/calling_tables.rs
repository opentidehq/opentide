//! A pipeline that begins with a call of a function of the query's own whose body is a table
//! (#5243): the body is asked outside every row, with the values of the call's arguments for
//! its parameters, and is walked as any pipeline is.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::Kql;
use super::called::{enters, fits_call};
use super::frame::{
    asked, covered, given_always, given_everywhere, is_nothing, keeps_hand, moment, ready,
};
use super::meaning::tables::shapes::{shape_called, shape_source};
use super::meaning::tables::unbound;
use super::meaning::tables::{self, source, tabled};
use super::meaning::values::asks;
use super::meaning::{self, Asked, Tabled, bound_call, outside, own_function, type_of};
use super::scalar::Row;
use super::sorted::sorts;
use super::sourced::{
    at_hand, covers_source, covers_tabular, covers_workspace, hand, knows, lemma_at_hand,
    lemma_knows_at_hand, lemma_knows_on, lemma_remembers_alike, makes, piped, remembers,
    same_columns, walks_source, walks_tabular,
};
use super::staged::{all_apart, at_work, extends, gives, moves_on, sees, stood, typed_split};
use super::tree::{
    Argument, Body, Call, Expr, Function, Name, Of, Primary, Says, Source, Stands, Tabular,
};
use super::types::{Table, Type};
use crate::form::Value as _;

#[cfg(verus_keep_ghost)]
use super::frame::hand_goes;
verus! {

/// What the body of such a function is asked as: outside every row, with its parameters.
pub(in crate::kql) open spec fn in_body(q: Asked, c: Call) -> Asked {
    Asked { given: bound_call(outside(q), c, own_function(c)->0.takes@.len(), 0), ..outside(q) }
}

/// Whether the arguments of a call fit and are given the same, whatever a row holds.
pub(in crate::kql) open spec fn fits_at(q: Asked, c: Call, row: Record) -> bool {
    let (o, n) = (outside(q), own_function(c)->0.takes@.len());
    let there = Asked { row, ..o };
    fits_call(there, c) && bound_call(there, c, n, 0) == bound_call(o, c, n, 0)
}

/// The calls that give a table that are covered: of a function of the query's own whose body
/// is a pipeline without a `sort`, with arguments as a value's call has them
/// ([`fits_call`]). The columns of the body are those that the types of the parameters give.
pub(in crate::kql) open spec fn covers_table_call(q: Asked, e: Expr) -> bool
    decreases e,
{
    match e.says {
        Says::Call(c) => match c.stands {
            Stands::Let(l) => match l.of {
                Of::Function(f) => match f.body {
                    Body::Table(t) => {
                        &&& fits_call(outside(q), c)
                        &&& forall|row: Record| #[trigger] fits_at(q, c, row)
                        &&& !sorts(t.stages@)
                        &&& covers_tabular(in_body(q, c), t)
                        &&& same_columns(
                            shape_called(q, e),
                            Tabled { given: q.given, ..tabled(in_body(q, c), t) },
                        )
                    },
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// Whether an expression is a call of a function of the query's own whose body is a table.
pub(in crate::kql) open spec fn is_own_table(e: Expr) -> bool {
    e.says matches Says::Call(c) && own_function(c) matches Some(f) && f.body is Table
}

/// What is covered has the columns of its shape.
proof fn lemma_call_columns(q: Asked, e: Expr)
    requires
        covers_table_call(q, e),
    ensures
        same_columns(shape_called(q, e), tables::called_table(q, e)),
{
}

/// What such a beginning stands for.
proof fn lemma_call_is(q: Asked, of: Source, e: Expr)
    requires
        of.is matches Primary::Call(x) && *x == e,
    ensures
        shape_source(q, of) == shape_called(q, e),
        source(q, of) == tables::called_table(q, e),
{
}

/// The columns of such a call are those of its shape.
pub(in crate::kql) proof fn lemma_call_shape(q: Asked, of: Source, e: Expr)
    requires
        of.is matches Primary::Call(x) && *x == e,
        covers_table_call(q, e),
    ensures
        same_columns(shape_source(q, of), source(q, of)),
{
    hide(covers_table_call);
    hide(same_columns);
    hide(shape_source);
    hide(source);
    lemma_call_columns(q, e);
    lemma_call_is(q, of, e);
}

/// Where too much is made nothing is said but that the walk goes on.
pub(in crate::kql) proof fn lemma_too_much(k: Kql, after: Kql, r: Table, of: Source)
    requires
        k.work >= super::MOST_WORK,
        after.work >= k.work,
        after.s == k.s,
        after.given@ == k.given@,
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        assert(after.s.named() =~= k.s.named());
    }
}

/// A call that is covered fits.
pub(in crate::kql) proof fn lemma_unfit(
    k: Kql,
    row: Row,
    inner: Kql,
    after: Kql,
    r: Table,
    of: Source,
    e: Expr,
    c: Call,
)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) is Some,
        is_nothing(row),
        enters(k, row, inner, c, false),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        assert(covers_table_call(q, e));
        lemma_entered(k, row, inner, false, q, w, of, e, c);
    }
}

/// Where an argument had no room, or too much is made of them, the body is not read.
pub(in crate::kql) proof fn lemma_full_inside(
    k: Kql,
    row: Row,
    inner: Kql,
    after: Kql,
    r: Table,
    of: Source,
    e: Expr,
    c: Call,
)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) is Some,
        is_nothing(row),
        enters(k, row, inner, c, true),
        inner.work >= super::MOST_WORK || inner.s.large().len() != k.s.large().len(),
        after.work >= inner.work,
        after.s == inner.s,
        k.given@.len() <= inner.given@.len() ==> after.given@ == inner.given@.take(
            k.given@.len() as int,
        ),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        assert(covers_table_call(q, e));
        lemma_entered(k, row, inner, true, q, w, of, e, c);
    }
}

/// With no room for one more expansion the call is marked as too large.
pub(in crate::kql) proof fn lemma_no_room(
    k: Kql,
    row: Row,
    inner: Kql,
    after: Kql,
    r: Table,
    of: Source,
    e: Expr,
    c: Call,
)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) is Some,
        is_nothing(row),
        enters(k, row, inner, c, true),
        after.s.large().len() > inner.s.large().len(),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        assert(covers_table_call(q, e));
        lemma_entered(k, row, inner, true, q, w, of, e, c);
    }
}

/// What entering the function of a covered call leaves: each parameter has its value, at
/// every row, so the body is known as the walk knows a query.
proof fn lemma_entered(
    k: Kql,
    row: Row,
    inner: Kql,
    fits: bool,
    q: Asked,
    w: World,
    of: Source,
    e: Expr,
    c: Call,
)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) is Some,
        is_nothing(row),
        enters(k, row, inner, c, fits),
        knows(k, q),
        sees(q, w),
        all_apart(k.s.named()),
        fits_call(outside(q), c),
        forall|row: Record| #[trigger] fits_at(q, c, row),
    ensures
        fits,
        inner.s.follows() == k.s.follows(),
        extends(k.s.named(), inner.s.named()),
        all_apart(inner.s.named()),
        inner.s.large().len() >= k.s.large().len(),
        inner.work >= k.work,
        inner.names == k.names,
        inner.told == k.told,
        inner.ordered == k.ordered,
        inner.catalog == k.catalog,
        hand_goes(unbound(q), k, inner),
        k.given@.len() <= inner.given@.len(),
        inner.given@.take(k.given@.len() as int) == k.given@,
        inner.s.large().len() == k.s.large().len() && inner.work < super::MOST_WORK
            ==> given_everywhere(inner.given@, in_body(q, c).given, q, inner.s.named()),
{
    let o = outside(q);
    let bound = in_body(q, c).given;
    let at = opentide_semantics::env::Scope {
        row: Record::empty(),
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: arbitrary(),
    };
    assert(fits_call(o, c));
    assert(known_is_empty(row));
    reveal(given_always);
    assert(given_everywhere(k.given@, q.given, q, k.s.named()));
    assert(super::frame::given_holds(
        k.given@,
        q.given,
        (q.env, q.own, q.now, at.row, k.s.named(), q.events),
    ));
    super::frame::lemma_given_values(
        k.given@,
        q.given,
        (q.env, q.own, q.now, at.row, k.s.named(), q.events),
    );
    lemma_at_hand(k, q);
    assert(unbound(o) == unbound(q));
    assert(asked(k, row, o));
    assert(asks(o, w, at));
    assert(fits && all_apart(inner.s.named()));
    let v = super::frame::lemma_run_with(o, w, inner.s.named());
    assert(asks(o, v, at));
    assert(ready(o, v, k, inner) <== inner.s.large().len() == k.s.large().len() && inner.work
        < super::MOST_WORK) by {
        assert(super::frame::given_holds(
            k.given@,
            q.given,
            (q.env, q.own, q.now, o.row, k.s.named(), q.events),
        ));
    }
    if inner.s.large().len() == k.s.large().len() && inner.work < super::MOST_WORK {
        assert forall|x: Record| #[trigger]
            super::frame::given_holds(
                inner.given@,
                bound,
                (q.env, q.own, q.now, x, inner.s.named(), q.events),
            ) by {
            let there = Asked { row: x, ..o };
            let here = opentide_semantics::env::Scope { row: x, ..at };
            assert(fits_at(q, c, x));
            assert(asked(k, row, there));
            assert(asks(there, v, here));
            assert(super::frame::given_holds(
                k.given@,
                q.given,
                (q.env, q.own, q.now, x, k.s.named(), q.events),
            ));
            assert(ready(there, v, k, inner));
            assert(moment(there, inner.s.named()) == (
                q.env,
                q.own,
                q.now,
                x,
                inner.s.named(),
                q.events,
            ));
        }
    }
}

/// A row of nothing has no column.
spec fn known_is_empty(row: Row) -> bool {
    super::frame::known(row.columns@) =~= Seq::empty()
}

/// What the walk of a pipeline promises, said of the pipeline as the meaning has it.
proof fn lemma_walks_body(begun: Kql, done: Kql, bare: Table, there: Asked, w: World, t: Tabular)
    requires
        walks_tabular(begun, done, bare, t),
        knows(begun, there),
        sees(there, w),
        all_apart(begun.s.named()),
        covers_tabular(there, t),
        !sorts(t.stages@),
    ensures
        makes(begun, done, bare, there, tabled(there, t)),
{
    hide(knows);
    super::sourced::lemma_staged(there, t, t.stages@.len());
    assert(makes(begun, done, bare, there, piped(there, t)));
}

/// What the walk knows it knows of the body too: the tables it made are of the `let`s of the
/// top level, which stand for the same in the body ([`unbound`]).
proof fn lemma_knows_there(k: Kql, begun: Kql, q: Asked, there: Asked)
    requires
        knows(k, q),
        there == (Asked { given: there.given, ..outside(q) }),
        given_everywhere(begun.given@, there.given, q, begun.s.named()),
        begun.names == k.names,
        begun.told == k.told,
        begun.ordered == k.ordered,
        begun.catalog == k.catalog,
        hand_goes(unbound(q), k, begun),
        begun.s.follows() == k.s.follows(),
        extends(k.s.named(), begun.s.named()),
    ensures
        knows(begun, there),
{
    let mid = Kql { given: k.given, ..begun };
    assert(hand(mid) == hand(begun));
    lemma_knows_on(k, mid, q);
    lemma_remembers_alike(begun.s.named(), begun.made@, q, there);
    assert(given_everywhere(begun.given@, there.given, there, begun.s.named()));
}

/// The rows of a call of such a function are those of its body.
#[verifier::spinoff_prover]
proof fn lemma_call_gives(q: Asked, e: Expr, c: Call, t: Tabular)
    requires
        e.says matches Says::Call(x) && x == c,
        own_function(c) matches Some(f) && f.body == Body::Table(t),
    ensures
        tables::called_table(q, e) == (Tabled { given: q.given, ..tabled(in_body(q, c), t) }),
{
    // Only that it is the same body matters, not what its stages give.
    hide(tables::staged);
}

/// What the coverage of such a call says.
#[verifier::spinoff_prover]
proof fn lemma_call_asks(q: Asked, e: Expr, c: Call, t: Tabular)
    requires
        e.says matches Says::Call(x) && x == c,
        own_function(c) matches Some(f) && f.body == Body::Table(t),
        covers_table_call(q, e),
    ensures
        fits_call(outside(q), c),
        forall|row: Record| #[trigger] fits_at(q, c, row),
        covers_tabular(in_body(q, c), t),
        !sorts(t.stages@),
{
    // What each of them says does not matter here: it is the same word on both sides.
    hide(super::staged::covers_stage);
    hide(covers_source);
    hide(tabled);
    hide(sorts);
    hide(same_columns);
    hide(fits_call);
    hide(fits_at);
    hide(shape_called);
}

/// A call as the source of a pipeline is covered where the call is.
#[verifier::spinoff_prover]
proof fn lemma_source_call(q: Asked, of: Source, e: Expr)
    requires
        of.is matches Primary::Call(x) && *x == e,
        covers_source(q, of),
    ensures
        covers_table_call(q, e),
{
}

/// And its rows are those of the call.
#[verifier::spinoff_prover]
proof fn lemma_source_called(q: Asked, of: Source, e: Expr)
    requires
        of.is matches Primary::Call(x) && *x == e,
    ensures
        source(q, of) == tables::called_table(q, e),
{
}

/// What the proof asks of a covered call.
#[verifier::spinoff_prover]
proof fn lemma_covered_call(q: Asked, of: Source, e: Expr, c: Call, t: Tabular)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) matches Some(f) && f.body == Body::Table(t),
        covers_source(q, of),
    ensures
        fits_call(outside(q), c),
        forall|row: Record| #[trigger] fits_at(q, c, row),
        covers_tabular(in_body(q, c), t),
        !sorts(t.stages@),
        source(q, of) == (Tabled { given: q.given, ..tabled(in_body(q, c), t) }),
{
    // What a pipeline covers and gives is the same word on both sides: it is not opened here.
    hide(covers_tabular);
    hide(tabled);
    hide(sorts);
    hide(fits_call);
    hide(fits_at);
    hide(shape_called);
    hide(covers_source);
    hide(covers_table_call);
    hide(source);
    hide(tables::called_table);
    hide(own_function);
    lemma_source_call(q, of, e);
    lemma_source_called(q, of, e);
    lemma_call_asks(q, e, c, t);
    lemma_call_gives(q, e, c, t);
}

/// The walk of a covered call is that of its body.
pub(in crate::kql) proof fn lemma_called_source(
    k: Kql,
    row: Row,
    inner: Kql,
    begun: Kql,
    done: Kql,
    after: Kql,
    bare: Table,
    r: Table,
    of: Source,
    e: Expr,
    c: Call,
    t: Tabular,
)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) matches Some(f) && f.body == Body::Table(t),
        is_nothing(row),
        enters(k, row, inner, c, true),
        super::frame::reads_alike(inner, begun),
        begun.s.follows() == inner.s.follows(),
        begun.s.named() == inner.s.named(),
        begun.s.large() == inner.s.large(),
        begun.work == inner.work,
        inner.s.large().len() == k.s.large().len(),
        inner.work < super::MOST_WORK,
        walks_tabular(begun, done, bare, t),
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == done.s.large(),
        after.work >= done.work,
        after.names == done.names,
        after.told == done.told,
        after.ordered == done.ordered,
        after.catalog == done.catalog,
        keeps_hand(done, after),
        k.given@.len() <= done.given@.len() ==> after.given@ == done.given@.take(
            k.given@.len() as int,
        ),
        r.plan == bare.plan,
        r.columns == bare.columns,
        r.open == bare.open,
        r.order == bare.order,
        r.copies == bare.copies,
        typed_split(bare.split@) ==> typed_split(r.split@),
    ensures
        walks_source(k, after, r, of),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, of) implies makes(
        k,
        after,
        r,
        q,
        source(q, of),
    ) by {
        lemma_covered_call(q, of, e, c, t);
        lemma_entered(k, row, inner, true, q, w, of, e, c);
        let there = in_body(q, c);
        let tt = tabled(there, t);
        lemma_begun(k, inner, begun, q, w, there);
        lemma_walks_body(begun, done, bare, there, w, t);
        lemma_result(k, begun, done, after, bare, r, q, there, tt);
    }
}

/// What the walk knows once the function is entered it knows of its body.
proof fn lemma_begun(k: Kql, inner: Kql, begun: Kql, q: Asked, w: World, there: Asked)
    requires
        knows(k, q),
        sees(q, w),
        all_apart(k.s.named()),
        there == (Asked { given: there.given, ..outside(q) }),
        inner.s.follows() == k.s.follows(),
        extends(k.s.named(), inner.s.named()),
        all_apart(inner.s.named()),
        inner.names == k.names,
        inner.told == k.told,
        inner.ordered == k.ordered,
        inner.catalog == k.catalog,
        hand_goes(unbound(q), k, inner),
        given_everywhere(inner.given@, there.given, q, inner.s.named()),
        super::frame::reads_alike(inner, begun),
        begun.s.follows() == inner.s.follows(),
        begun.s.named() == inner.s.named(),
    ensures
        knows(begun, there),
        sees(there, w),
        all_apart(begun.s.named()),
        hand_goes(unbound(q), k, begun),
{
    if at_hand(hand(k), unbound(q)) {
        assert(at_hand(hand(inner), unbound(q)));
        assert(at_hand(hand(begun), unbound(q)));
    }
    lemma_knows_there(k, begun, q, there);
}

/// What the walk of the body leaves is what the call gives, once its parameters end.
proof fn lemma_result(
    k: Kql,
    begun: Kql,
    done: Kql,
    after: Kql,
    bare: Table,
    r: Table,
    q: Asked,
    there: Asked,
    tt: Tabled,
)
    requires
        knows(k, q),
        there == (Asked { given: there.given, ..outside(q) }),
        makes(begun, done, bare, there, tt),
        begun.s.follows() == k.s.follows(),
        extends(k.s.named(), begun.s.named()),
        hand_goes(unbound(q), k, begun),
        all_apart(begun.s.named()),
        begun.s.large().len() == k.s.large().len(),
        begun.work >= k.work,
        k.given@.len() <= begun.given@.len(),
        begun.given@.take(k.given@.len() as int) == k.given@,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == done.s.large(),
        after.work >= done.work,
        after.names == done.names,
        after.told == done.told,
        after.ordered == done.ordered,
        after.catalog == done.catalog,
        hand_goes(unbound(q), done, after),
        k.given@.len() <= done.given@.len() ==> after.given@ == done.given@.take(
            k.given@.len() as int,
        ),
        r.plan == bare.plan,
        r.columns == bare.columns,
        r.open == bare.open,
        r.order == bare.order,
        r.copies == bare.copies,
        typed_split(bare.split@) ==> typed_split(r.split@),
    ensures
        makes(k, after, r, q, Tabled { given: q.given, ..tt }),
{
    let u = Tabled { given: q.given, ..tt };
    if after.s.large().len() == k.s.large().len() {
        assert(moves_on(begun, done));
        assert(moves_on(k, after));
        if after.work < super::MOST_WORK {
            assert(at_work(done, bare, there, tt));
            assert(extends(k.s.named(), done.s.named()));
            super::frame::lemma_given_always_later(
                k.given@,
                q.given,
                q,
                k.s.named(),
                done.s.named(),
            );
            lemma_at_hand(done, there);
            assert(unbound(there) == unbound(q));
            assert(at_hand(hand(after), unbound(q)));
            lemma_knows_at_hand(after, q);
            assert(knows(after, q));
            assert(at_work(after, r, q, u));
            if super::frame::had_room(k, after) {
                assert(super::frame::had_room(begun, done));
                lemma_gives_given(bare.plan.formal(), after.s.named(), there, q, tt, u);
            }
        }
    }
}

/// What a plan gives does not ask what the numbers stand for.
proof fn lemma_gives_given(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    p: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        gives(j, named, q, t),
        q.env == p.env,
        q.own == p.own,
        q.now == p.now,
        q.events == p.events,
        q.names == p.names,
        u == (Tabled { given: u.given, ..t }),
    ensures
        gives(j, named, p, u),
{
    reveal(gives);
    assert forall|
        w: World,
        plan: opentide_semantics::module::Plan,
        at: opentide_semantics::env::Scope,
    |
        crate::made::says_plan(j, plan) && super::staged::runs(p, w, named) && stood(
            u,
            at,
        ) implies #[trigger] super::staged::gives_so(p, u, w, plan, at) by {
        assert(super::staged::runs(q, w, named));
        assert(super::staged::gives_so(q, t, w, plan, at));
        if let Ok(rows) = opentide_semantics::meaning::table(w, plan, at) {
            let all = super::staged::bare_rows(rows);
            assert forall|i: int| 0 <= i < all.len() implies super::staged::fits_row(
                p,
                u,
                #[trigger] all[i],
            ) by {
                assert(super::staged::fits_row(q, t, all[i]));
            }
        }
    }
}

// ------------------------------------------------------------------ that it covers something
/// So are the arguments of `f(3)`, `f` a function of one `long`: they fit, and are given the
/// same at every row.
proof fn check_its_arguments_fit(q: Asked, c: Call, f: Function, a: Expr)
    requires
        own_function(c) == Some(f),
        c.args@ == seq![Argument::Of(a)],
        a.says matches Says::Literal(l) && l.value == Some(
            (crate::form::Constant::Int(3), Type::Long),
        ),
        f.takes@.len() == 1,
        !f.takes@[0].is_table,
        f.takes@[0].ty == Some(Type::Long),
        f.lets@.len() == 0,
    ensures
        fits_call(outside(q), c),
        forall|row: Record| #[trigger] fits_at(q, c, row),
{
    let o = outside(q);
    assert(covered(o, a));
    assert(type_of(o, a) == Type::Long);
    assert(super::frame::is_apart(f)) by {
        reveal(super::frame::is_apart);
    }
    assert(c.args@[0] == Argument::Of(a));
    assert forall|row: Record| #[trigger] fits_at(q, c, row) by {
        let there = Asked { row, ..o };
        assert(covered(there, a));
        assert(type_of(there, a) == Type::Long);
        assert(meaning::value(there, a) == meaning::value(o, a));
        assert(meaning::constant(there, a) == meaning::constant(o, a));
        reveal_with_fuel(meaning::positional, 3);
        reveal_with_fuel(bound_call, 2);
        assert(bound_call(there, c, 1, 0) =~= bound_call(o, c, 1, 0));
    }
}

/// So is its body `T`, a table of the workspace that is covered, with its columns.
proof fn check_its_body_is_covered(there: Asked, t: Tabular, name: Name)
    requires
        t.stages@.len() == 0,
        t.source.is matches Primary::Named(n) && n == name && name.stands is Nothing,
        covers_workspace(there, name.text@),
    ensures
        covers_tabular(there, t),
        !sorts(t.stages@),
        same_columns(tables::shapes::shape(there, t), tabled(there, t)),
{
    assert(covers_source(there, *t.source));
    super::sorted::lemma_blends_itself(source(there, *t.source).may);
    assert(covers_tabular(there, t));
    super::sourced::lemma_staged(there, t, 0);
}

/// The columns of a table do not ask what a parameter has.
proof fn check_its_columns_ask_no_parameter(a: Asked, b: Asked, t: Tabular, name: Name)
    requires
        t.stages@.len() == 0,
        t.source.is matches Primary::Named(n) && n == name && name.stands is Nothing,
        a == (Asked { given: a.given, ..b }),
    ensures
        tables::shapes::shape(a, t).columns == tables::shapes::shape(b, t).columns,
        tables::shapes::shape(a, t).open == tables::shapes::shape(b, t).open,
        tables::shapes::shape(a, t).stored == tables::shapes::shape(b, t).stored,
{
    reveal_with_fuel(tables::shapes::shape, 2);
    reveal_with_fuel(tables::shapes::shape_staged, 2);
}

/// So is `let f = (n: long) { T }; f(3)`.
proof fn check_a_table_call_is_covered(
    q: Asked,
    of: Source,
    e: Expr,
    c: Call,
    f: Function,
    a: Expr,
    t: Tabular,
    name: Name,
)
    requires
        of.is matches Primary::Call(x) && *x == e,
        e.says matches Says::Call(x) && x == c,
        own_function(c) == Some(f),
        c.args@ == seq![Argument::Of(a)],
        a.says matches Says::Literal(l) && l.value == Some(
            (crate::form::Constant::Int(3), Type::Long),
        ),
        f.takes@.len() == 1,
        !f.takes@[0].is_table,
        f.takes@[0].ty == Some(Type::Long),
        f.lets@.len() == 0,
        f.body == Body::Table(t),
        t.stages@.len() == 0,
        t.source.is matches Primary::Named(n) && n == name && name.stands is Nothing,
        covers_workspace(outside(q), name.text@),
    ensures
        covers_source(q, of),
{
    check_its_arguments_fit(q, c, f, a);
    let there = in_body(q, c);
    assert(covers_workspace(there, name.text@));
    check_its_body_is_covered(there, t, name);
    check_its_columns_ask_no_parameter(
        Asked { given: tables::shapes::shape_bound(q, c, 1, 0), ..outside(q) },
        there,
        t,
        name,
    );
    assert(same_columns(shape_called(q, e), Tabled { given: q.given, ..tabled(there, t) }));
    assert(covers_table_call(q, e));
}

/// A `let` of the top level stands in a function's body for what it stands for outside it:
/// `let T = D; let f = () { T }; f()` reads `T`.
proof fn check_a_let_is_read_in_a_body(q: Asked, c: Call, of: Source, value: Tabular)
    requires
        of.is matches Primary::Named(name) && name.stands matches Stands::Let(one) && one.of
            == Of::Table(value) && q.lets.contains_key(one.at.start as int)
            && q.lets[one.at.start as int] == value,
        !sorts(value.stages@),
        covers_tabular(unbound(q), value),
    ensures
        covers_source(in_body(q, c), of),
        source(in_body(q, c), of).may == tabled(unbound(q), value).may,
{
    assert(unbound(in_body(q, c)) == unbound(q));
    reveal_with_fuel(covers_source, 2);
}

} // verus!
