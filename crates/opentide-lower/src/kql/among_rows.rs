//! `in` and `!in` of a text and the texts of a table: the walk's steps put together.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::Kql;
use super::compared::no_list;
use super::frame::plans_said;
use super::frame::{
    asked, covered, gives_texts, goes_on, goes_with, holds_texts, is_rows, known, lemma_ready_at,
    means, means_term, no_stop, ready, test_may, walks, walks_term,
};
use super::meaning::tables::{tabled, unbound};
use super::meaning::texts::{among, column_members};
use super::meaning::values::asks;
use super::meaning::{self, Asked, Tabled, constant, outside, type_of};
use super::own::constant_in;
use super::rows::no_constant;
use super::scalar::{Expressed, Row};
use super::scalars::{reads_texts, tells_rows, texts_listed};
use super::sorted::sorts;
use super::sourced::{
    at_hand, gives_no_value, hand, lemma_staged, piped, reads_well, sound, walks_body,
};
use super::staged::{all_fit, bare, gives, sees};
use super::tree::{Expr, Says, Set, Tabular};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Predicate, Term, Value as _};
use crate::made::says;
use crate::profile::RowsSay;
use crate::told::exact::{comes_to, lemma_wider, may_be};
use crate::told::outcomes::{Comes, worth_any};

verus! {

/// A walk that goes with what was at hand twice does so.
proof fn lemma_with_then(u: Asked, a: Kql, b: Kql, c: Kql)
    requires
        goes_with(u, a, b),
        goes_with(u, b, c),
    ensures
        goes_with(u, a, c),
{
}

/// One that goes on does so with what was at hand for each query.
proof fn lemma_on_with(u: Asked, a: Kql, b: Kql)
    requires
        goes_on(a, b),
    ensures
        goes_with(u, a, b),
{
    assert(at_hand(hand(a), u) ==> at_hand(hand(b), u));
}

/// What a covered `in` of a table says of the query, once its left side is walked.
proof fn lemma_left_walked(
    k: Kql,
    k1: Kql,
    row0: Row,
    row1: Row,
    of: Expr,
    left: Expr,
    t: Tabular,
    l: (Term, Type),
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says matches Says::Among(_, a, Set::Table(b)) && *a == left && *b == t,
        walks_term(k, row0, k1, row1, left, l),
        asked(k, row0, q),
        asks(q, w, at),
        covered(q, of),
        is_rows(known(row0.columns@), t),
    ensures
        goes_with(unbound(q), k, k1),
        row1 == row0,
        at_hand(hand(k1), unbound(q)),
        sees(q, w),
        reads_well(outside(q), t),
        piped(outside(q), t).columns[0].1 == Type::Str,
        type_of(q, left) == Type::Str,
        is_rows(q.columns, t),
        no_list(meaning::value(q, left), false),
        no_stop(meaning::value(q, left)),
        gives_texts(meaning::value(q, left)),
        holds_texts(outside(q), piped(outside(q), t)),
        of.says matches Says::Among(op, _, _) && (op@ == "in"@ || op@ == "!in"@),
{
    assert(covered(q, left));
    assert((q.reads)(q.given, t));
    let u = unbound(q);
    assert(sound(u)) by {
        reveal(at_hand);
    }
    reveal(sound);
    assert((u.reads)(q.given, t));
    assert(Asked { given: q.given, ..u } == outside(q));
}

/// What the walk of the table leaves, asked where the `in` stands.
proof fn lemma_set_walked(k1: Kql, mid: Kql, table: Table, t: Tabular, q: Asked, w: World)
    requires
        walks_body(k1, mid, table, t),
        sees(q, w),
        at_hand(hand(k1), unbound(q)),
        reads_well(outside(q), t),
    ensures
        goes_with(unbound(q), k1, mid),
        piped(outside(q), t).columns == known(table.columns@),
        piped(outside(q), t).stored == Map::<Text, Text>::empty(),
        piped(outside(q), t).columns.len() > 0,
        gives(table.plan.formal(), mid.s.named(), outside(q), piped(outside(q), t)),
{
    assert(gives_no_value(q.given));
}

/// A table that sorts nothing is walked as it means, and its members are those of its column.
proof fn lemma_set_members(q: Asked, of: Expr, t: Tabular)
    requires
        of.says matches Says::Among(_, _, Set::Table(b)) && *b == t,
        is_rows(q.columns, t),
        reads_well(outside(q), t),
    ensures
        meaning::members(q, of) == column_members(piped(outside(q), t)),
        piped(outside(q), t).beside is None,
{
    let there = outside(q);
    let n = t.stages@.len();
    lemma_staged(there, t, n);
    assert forall|i: int| 0 <= i < n implies !((#[trigger] t.stages@[i]).is is Sort) by {}
    assert(piped(there, t) == tabled(there, t));
}

/// What the test of the values may be, the test of the expression may be.
proof fn lemma_set_test(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    op: String,
    left: Expr,
    t: Tabular,
    r: Predicate,
)
    requires
        of.says matches Says::Among(o, a, Set::Table(b)) && o == op && *a == left && *b == t,
        op@ == "in"@ || op@ == "!in"@,
        type_of(q, left) == Type::Str,
        may_be(
            w,
            r,
            at,
            among(
                q,
                op@,
                meaning::value(q, left),
                Type::Str,
                constant(q, left),
                meaning::members(q, of),
            ),
        ),
    ensures
        means(Expressed::Test(r), q, w, at, of),
{
    let may = among(
        q,
        op@,
        meaning::value(q, left),
        Type::Str,
        constant(q, left),
        meaning::members(q, of),
    );
    assert(!(left.says is Star));
    if let Says::Among(_, _, set) = of.says {
        assert(!meaning::refused_among(q, op@, Type::Str, set));
    }
    assert(meaning::test(q, of) == meaning::shaped(q, of));
    assert forall|f: Fate<Truth>| #[trigger] may(f) implies test_may(q, of)(f) by {}
    assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        test_may(q, of),
    ) by {
        lemma_wider(w, p, at, may, test_may(q, of));
    }
}

/// A table that `in` looks in, where the walk had no room for it or named no plan of it: the
/// query is one box.
pub(in crate::kql) proof fn lemma_in_rows_unread(
    k: Kql,
    k1: Kql,
    after: Kql,
    row0: Row,
    row1: Row,
    of: Expr,
    l: (Term, Type),
    r: Expressed,
)
    requires
        of.says matches Says::Among(_, left, _) && walks_term(k, row0, k1, row1, *left, l),
        goes_on(k1, after),
        after.s.large().len() > k1.s.large().len(),
    ensures
        walks(k, row0, after, row1, of, r),
{
    if let Says::Among(_, left, set) = of.says {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row0, q), asks(q, w, at)]
            asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies {
            &&& goes_with(unbound(q), k, after)
            &&& row1 == row0
            &&& !ready(q, w, k, after)
        } by {
            assert(goes_with(unbound(q), k, k1));
            lemma_on_with(unbound(q), k1, after);
            lemma_with_then(unbound(q), k, k1, after);
        }
    }
}

/// The same where only the steps after the table was read had no room.
pub(in crate::kql) proof fn lemma_in_rows_unnamed(
    k: Kql,
    k1: Kql,
    mid: Kql,
    after: Kql,
    row0: Row,
    row1: Row,
    of: Expr,
    l: (Term, Type),
    table: Table,
    r: Expressed,
)
    requires
        of.says matches Says::Among(_, left, Set::Table(t)) && walks_term(
            k,
            row0,
            k1,
            row1,
            *left,
            l,
        ) && walks_body(k1, mid, table, *t) && is_rows(known(row0.columns@), *t),
        goes_on(mid, after),
        after.s.large().len() > mid.s.large().len() || table.columns@.len() == 0
            || table.columns@[0].1 != Type::Str || l.1 != Type::Str,
    ensures
        walks(k, row0, after, row1, of, r),
{
    if let Says::Among(_, left, Set::Table(t)) = of.says {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row0, q), asks(q, w, at)]
            asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies {
            &&& goes_with(unbound(q), k, after)
            &&& row1 == row0
            &&& !ready(q, w, k, after)
        } by {
            lemma_left_walked(k, k1, row0, row1, of, *left, *t, l, q, w, at);
            lemma_set_walked(k1, mid, table, *t, q, w);
            lemma_on_with(unbound(q), mid, after);
            lemma_with_then(unbound(q), k1, mid, after);
            lemma_with_then(unbound(q), k, k1, after);
            if ready(q, w, k, after) {
                lemma_ready_at(q, w, k, k1, after);
                assert(means_term(l, q, w, at, *left));
                assert(l.1 == Type::Str);
            }
        }
    }
}

/// The same, asked of one query.
proof fn lemma_in_rows_at(
    k: Kql,
    k1: Kql,
    mid: Kql,
    after: Kql,
    row0: Row,
    row1: Row,
    of: Expr,
    left: Expr,
    t: Tabular,
    l: (Term, Type),
    table: Table,
    x: Term,
    r: Predicate,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says matches Says::Among(op, a, Set::Table(b)) && *a == left && *b == t && tells_rows(
            after.s.follows().says().rows,
            op@,
            l,
            x,
            r,
        ),
        walks_term(k, row0, k1, row1, left, l),
        walks_body(k1, mid, table, t),
        goes_on(mid, after),
        l.1 == Type::Str,
        table.columns@.len() > 0,
        table.columns@[0].1 == Type::Str,
        reads_texts(mid, after, table, x),
        asked(k, row0, q),
        asks(q, w, at),
        covered(q, of),
        is_rows(known(row0.columns@), t),
    ensures
        goes_with(unbound(q), k, after),
        row1 == row0,
        ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of),
{
    lemma_left_walked(k, k1, row0, row1, of, left, t, l, q, w, at);
    lemma_set_walked(k1, mid, table, t, q, w);
    lemma_on_with(unbound(q), mid, after);
    lemma_with_then(unbound(q), k1, mid, after);
    lemma_with_then(unbound(q), k, k1, after);
    if ready(q, w, k, after) {
        lemma_ready_at(q, w, k, k1, after);
        lemma_left_means(k, k1, row0, row1, left, l, q, w, at);
        let u = piped(outside(q), t);
        assert(bare(at));
        lemma_set_members(q, of, t);
        lemma_rows_listed(mid, after, table, x, q, u, w, at);
        assert(q.rows == after.s.follows().says().rows);
        if let Says::Among(op, _, _) = of.says {
            lemma_rows_said(q.rows, op@, l, x, r, q, w, at, meaning::value(q, left), u);
            assert(constant_in(l.0) == constant(q, left));
            lemma_set_test(q, w, at, of, op, left, t, r);
        }
    }
}

/// What the left side's walk made means it.
proof fn lemma_left_means(
    k: Kql,
    k1: Kql,
    row0: Row,
    row1: Row,
    left: Expr,
    l: (Term, Type),
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        walks_term(k, row0, k1, row1, left, l),
        asked(k, row0, q),
        asks(q, w, at),
        covered(q, left),
        ready(q, w, k, k1),
    ensures
        worth_any(w, l.0, at, meaning::value(q, left)),
        constant_in(l.0) == constant(q, left),
        l.1 == type_of(q, left),
{
    assert(means_term(l, q, w, at, left));
}

/// The list that was read is of the table's texts.
proof fn lemma_rows_listed(
    mid: Kql,
    after: Kql,
    table: Table,
    x: Term,
    q: Asked,
    u: Tabled,
    w: World,
    at: Scope,
)
    requires
        reads_texts(mid, after, table, x),
        gives(table.plan.formal(), mid.s.named(), outside(q), u),
        sees(q, w),
        bare(at),
        plans_said(after.s.named(), w),
        u.columns == known(table.columns@),
        u.stored == Map::<Text, Text>::empty(),
        u.beside is None,
        u.columns.len() > 0,
        doubled(u.columns[0].0) == u.columns[0].0,
        q.names.contains(u.columns[0].0),
        holds_texts(outside(q), u),
    ensures
        worth_any(w, x, at, texts_listed(q, u, u.columns[0].0)),
{
    let there = outside(q);
    assert(holds_texts(there, u));
    assert(sees(there, w));
    // Each way names `asks` there, which the reader's promise is found by.
    if asks(there, w, at) {
        assert(worth_any(w, x, at, texts_listed(there, u, u.columns[0].0)));
    } else {
        assert(worth_any(w, x, at, texts_listed(there, u, u.columns[0].0)));
    }
    lemma_listed_outside(q, u, u.columns[0].0);
}

/// [`tells_rows`], of one table.
proof fn lemma_rows_said(
    rows: RowsSay,
    op: Text,
    l: (Term, Type),
    x: Term,
    r: Predicate,
    q: Asked,
    w: World,
    at: Scope,
    a: Comes,
    u: Tabled,
)
    requires
        tells_rows(rows, op, l, x, r),
        l.1 == Type::Str,
        no_constant(x.formal()),
        op == "in"@ || op == "!in"@,
        q.rows == rows,
        asks(q, w, at),
        worth_any(w, l.0, at, a),
        no_list(a, false),
        no_stop(a),
        gives_texts(a),
        u.columns.len() > 0,
        u.columns[0].1 == Type::Str,
        u.stored == Map::<Text, Text>::empty(),
        doubled(u.columns[0].0) == u.columns[0].0,
        q.names.contains(u.columns[0].0),
        worth_any(w, x, at, texts_listed(q, u, u.columns[0].0)),
    ensures
        may_be(w, r, at, among(q, op, a, Type::Str, constant_in(l.0), column_members(u))),
{
}

/// The texts of a table are listed the same outside of every row.
proof fn lemma_listed_outside(q: Asked, t: Tabled, name: Text)
    ensures
        texts_listed(outside(q), t, name) == texts_listed(q, t, name),
{
    assert forall|rows: Seq<Record>| #[trigger]
        all_fit(outside(q), t, rows) == all_fit(q, t, rows) by {
        assert(outside(q).names == q.names);
    }
    assert(texts_listed(outside(q), t, name) =~= texts_listed(q, t, name));
}

/// `in` and `!in` of a text and the texts of a table: what the steps make is what KQL says.
pub(in crate::kql) proof fn lemma_in_rows(
    k: Kql,
    k1: Kql,
    mid: Kql,
    after: Kql,
    row0: Row,
    row1: Row,
    of: Expr,
    l: (Term, Type),
    table: Table,
    x: Term,
    r: Predicate,
)
    requires
        of.says matches Says::Among(op, left, Set::Table(t)) && (op@ == "in"@ || op@ == "!in"@)
            && walks_term(k, row0, k1, row1, *left, l) && walks_body(k1, mid, table, *t) && is_rows(
            known(row0.columns@),
            *t,
        ) && tells_rows(after.s.follows().says().rows, op@, l, x, r),
        goes_on(mid, after),
        l.1 == Type::Str,
        table.columns@.len() > 0,
        table.columns@[0].1 == Type::Str,
        reads_texts(mid, after, table, x),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    if let Says::Among(_, left, Set::Table(t)) = of.says {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row0, q), asks(q, w, at)]
            asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies {
            &&& goes_with(unbound(q), k, after)
            &&& row1 == row0
            &&& ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of)
        } by {
            lemma_in_rows_at(
                k,
                k1,
                mid,
                after,
                row0,
                row1,
                of,
                *left,
                *t,
                l,
                table,
                x,
                r,
                q,
                w,
                at,
            );
        }
    }
}

} // verus!
