//! What a `range` at the beginning of a pipeline gives (#5243): a row for each point, as
//! [`ranged`] says.
//!
//! What is covered ([`covers_points`]): the two ends and the step are whole numbers that the
//! query writes, of the column's type; the step is above 0; there are at most 10,000 points;
//! and the end plus four steps still fits the type. With fewer, Kusto's count wraps around and
//! goes on without end, as measured.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Scope, Stop, Tuple};
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::point;
use opentide_semantics::number::fraction;
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value, in_order, over, with};
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

use super::Kql;
use super::datatable::{
    beside, covers_anywhere, lemma_found_among, lemma_reads_rows, lemma_written_rows, reads_rows,
};
use super::frame::{
    asked, covered, goes_on, had_room, is_nothing, known, lemma_given_here, walks_term,
};
use super::meaning::tables::rows::set_value;
use super::meaning::tables::shapes::shape_source;
use super::meaning::tables::{point_as, range_count, range_type, ranged, source};
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled, constant, found, kept_as, outside, type_of};
use super::own::constant_int;
use super::scalar::Row;
use super::sourced::{covers_source, knows, makes, walks_source};
use super::staged::{
    all_apart, all_fit, at_work, bare, bare_rows, fits_row, gives, gives_so, runs, sees, stood,
};
use super::tree::{Expr, Primary, Source};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Constant, Term, Value as _};
use crate::made::nodes::{each_row, is_node};
use crate::made::{each, says_plan, says_term};
use crate::told::{lemma_constant_worth, value_in, worth};
use opentide_semantics::json as formal;

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what is covered
/// The most that a column of this type holds.
pub(in crate::kql) open spec fn most(ty: Type) -> int {
    if ty == Type::Int {
        i32::MAX as int
    } else {
        i64::MAX as int
    }
}

/// The whole number that the query writes here.
pub(in crate::kql) open spec fn written(q: Asked, e: Expr) -> int {
    constant(outside(q), e)->0->Int_0
}

/// Whether the walk of an end is proved, and the query writes a whole number here.
pub(in crate::kql) open spec fn is_end(q: Asked, e: Expr) -> bool {
    &&& covers_anywhere(q, e)
    &&& constant(outside(q), e) matches Some(Value::Int(_))
}

/// Whether the proof covers a `range` of this column from `from` to `to` by `by`.
pub(in crate::kql) open spec fn covers_points(
    q: Asked,
    name: Text,
    from: Expr,
    to: Expr,
    by: Expr,
) -> bool {
    let (ty, second, third) = (
        type_of(outside(q), from),
        type_of(outside(q), to),
        type_of(outside(q), by),
    );
    let (a, b, c) = (written(q, from), written(q, to), written(q, by));
    &&& doubled(name) == name
    &&& is_end(q, from) && is_end(q, to) && is_end(q, by)
    &&& ty == Type::Long && (second == Type::Long || second == Type::Int) && (third == Type::Long
        || third == Type::Int) || ty == Type::Int && second == Type::Int && third == Type::Int
    &&& c > 0
    &&& b - a < 10_000 * c
    &&& name.len() > 0
    &&& b + 4 * c <= most(ty)
}

/// The shape of a `range` and what it stands for have the same columns.
pub(in crate::kql) proof fn lemma_range_shape(q: Asked, s: Source)
    requires
        s.is is Points,
        covers_source(q, s),
    ensures
        shape_source(q, s).columns == source(q, s).columns,
        shape_source(q, s).open == source(q, s).open,
        shape_source(q, s).stored == source(q, s).stored,
        shape_source(q, s).given == source(q, s).given,
{
    assert(source(q, s) == ranged(q, s));
}

// ------------------------------------------------------------------ the points
/// Whether a term is worth this whole number.
pub(in crate::kql) open spec fn is_point(t: Term, n: int) -> bool {
    forall|w: World, at: Scope| #[trigger] worth(w, t, at, Value::Int(n))
}

/// Whether the rows are the points from `a` by `by`.
pub(in crate::kql) open spec fn are_points(rows: Seq<Vec<Term>>, a: int, by: int) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> (#[trigger] rows[i])@.len() == 1 && is_a_point(
            rows[i]@[0],
            a + i * by,
        )
}

/// [`is_point`], for the code that makes the rows.
pub(in crate::kql) closed spec fn is_a_point(t: Term, n: int) -> bool {
    is_point(t, n)
}

pub(in crate::kql) proof fn lemma_a_point(t: Term, n: i64)
    requires
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(t.formal(), x) ==> (x matches opentide_semantics::module::Term::Const(v)
                && crate::made::constant_says(Constant::Int(n).says(), v)),
    ensures
        is_a_point(t, n as int),
{
    assert forall|w: World, at: Scope| #[trigger] worth(w, t, at, Value::Int(n as int)) by {
        assert(value_in(Constant::Int(n)) == Some(Value::Int(n as int)));
        lemma_constant_worth(w, Constant::Int(n), t, at);
    }
}

pub(in crate::kql) proof fn lemma_one_more_point(
    was: Seq<Vec<Term>>,
    is: Seq<Vec<Term>>,
    a: int,
    by: int,
)
    requires
        are_points(was, a, by),
        is.len() == was.len() + 1,
        is.drop_last() == was,
        is.last()@.len() == 1,
        is_a_point(is.last()@[0], a + was.len() * by),
    ensures
        are_points(is, a, by),
{
    assert forall|i: int| 0 <= i < is.len() implies (#[trigger] is[i])@.len() == 1 && is_a_point(
        is[i]@[0],
        a + i * by,
    ) by {
        if i < was.len() {
            assert(is[i] == is.drop_last()[i]);
        }
    }
}

/// Whether a plan is the rows of these columns.
pub(in crate::kql) open spec fn is_values(
    j: formal::Json,
    names: Seq<String>,
    rows: Seq<Vec<Term>>,
) -> bool {
    is_node(j, "values"@, seq![("columns"@, each(names)), ("rows"@, each_row(rows))])
}

/// Whether a table is that of the points from `a` to `b` by `by`, in a column of this name.
pub(in crate::kql) open spec fn is_points_table(
    r: Table,
    name: Text,
    ty: Type,
    a: int,
    b: int,
    by: int,
) -> bool {
    &&& known(r.columns@) == seq![(name, ty)]
    &&& !r.open
    &&& r.order@.len() == 0
    &&& r.split@.len() == 0
    &&& r.copies.keeps_none()
    &&& exists|names: Seq<String>, rows: Seq<Vec<Term>>|
        {
            &&& #[trigger] is_values(r.plan.formal(), names, rows)
            &&& names.len() == 1
            &&& names[0]@ == name
            &&& are_points(rows, a, by)
            &&& rows.len() > 0 ==> a + (rows.len() - 1) * by <= b
            &&& b + by <= i64::MAX ==> a + rows.len() * by > b
        }
}

/// So many points as the meaning counts.
proof fn lemma_count(a: int, b: int, c: int, n: int)
    requires
        c > 0,
        n >= 0,
        n > 0 ==> a + (n - 1) * c <= b,
        a + n * c > b,
    ensures
        range_count(Value::Int(a), Value::Int(b), Value::Int(c)) == n,
{
    assert(fraction(Value::Int(a)) == (a, 1int));
    assert(fraction(Value::Int(b)) == (b, 1int));
    assert(fraction(Value::Int(c)) == (c, 1int));
    let p = b - a;
    assert((b * 1 - a * 1) * 1 == p && 1 * 1 * c == c) by (nonlinear_arith)
        requires
            p == b - a,
    ;
    if n == 0 {
        assert(0 * c == 0) by (nonlinear_arith);
    } else {
        assert(n * c == (n - 1) * c + c && (n - 1) * c >= 0) by (nonlinear_arith)
            requires
                n >= 1,
                c > 0,
        ;
        lemma_fundamental_div_mod_converse(p, c, n - 1, p - (n - 1) * c);
    }
}

// ------------------------------------------------------------------ the walk of the ends
/// What the walk of an end gave, where there was room.
proof fn lemma_an_end(
    k: Kql,
    after: Kql,
    row: Row,
    row1: Row,
    e: Expr,
    made: (Term, Type),
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        walks_term(k, row, after, row1, e, made),
        asked(k, row, q),
        asks(q, w, at),
        covered(q, e),
    ensures
        goes_with(unbound(q), k, after),
        row1 == row,
        had_room(k, after) && crate::kql::frame::ready(q, w, k, after) ==> {
            &&& made.1 == type_of(q, e)
            &&& constant(q, e) matches Some(Value::Int(n)) ==> constant_int(made.0) == Some(n)
        },
{
}

/// The same of the three, of a `range` that is covered: each is read as what the query writes.
proof fn lemma_the_ends(
    k0: Kql,
    k1: Kql,
    k2: Kql,
    k3: Kql,
    r0: Row,
    r1: Row,
    r2: Row,
    r3: Row,
    s: Source,
    made: ((Term, Type), (Term, Type), (Term, Type)),
    q: Asked,
    w: World,
)
    requires
        s.is matches Primary::Points(name, from, to, by) && walks_term(
            k0,
            r0,
            k1,
            r1,
            *from,
            made.0,
        ) && walks_term(k1, r1, k2, r2, *to, made.1) && walks_term(k2, r2, k3, r3, *by, made.2),
        is_nothing(r0),
        knows(k0, q),
        super::staged::all_apart(k0.s.named()),
        sees(q, w),
        covers_source(q, s),
    ensures
        goes_with(unbound(q), k0, k3),
        had_room(k0, k3) ==> (s.is matches Primary::Points(name, from, to, by) && made.0.1
            == type_of(outside(q), *from) && constant_int(made.0.0) == Some(written(q, *from))
            && constant_int(made.1.0) == Some(written(q, *to)) && constant_int(made.2.0) == Some(
            written(q, *by),
        )),
{
    if let Primary::Points(name, from, to, by) = s.is {
        let here = Scope {
            row: Seq::empty(),
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site: arbitrary(),
        };
        let out = beside(q, here.row);
        assert(known(r0.columns@) =~= out.columns);
        lemma_given_here(k0.given@, q.given, q, here.row, k0.s.named());
        super::sourced::lemma_at_hand(k0, q);
        assert(asked(k0, r0, out));
        assert(asks(out, w, here));
        assert(covers_points(q, name@, *from, *to, *by));
        assert(covers_anywhere(q, *from));
        assert(covers_anywhere(q, *to));
        assert(covers_anywhere(q, *by));
        // Each end is walked on, whatever the plans; then read in a run that has them all.
        lemma_an_end(k0, k1, r0, r1, *from, made.0, out, w, here);
        assert(asked(k1, r1, out));
        lemma_an_end(k1, k2, r1, r2, *to, made.1, out, w, here);
        assert(asked(k2, r2, out));
        lemma_an_end(k2, k3, r2, r3, *by, made.2, out, w, here);
        let v = super::frame::lemma_run_with(q, w, k3.s.named());
        assert(asks(out, v, here));
        lemma_an_end(k0, k1, r0, r1, *from, made.0, out, v, here);
        lemma_an_end(k1, k2, r1, r2, *to, made.1, out, v, here);
        lemma_an_end(k2, k3, r2, r3, *by, made.2, out, v, here);
        if had_room(k0, k3) {
            assert(crate::kql::frame::ready(out, v, k0, k3));
            assert(goes_with(unbound(q), k1, k3));
            crate::kql::frame::lemma_ready_at(out, v, k0, k1, k3);
            crate::kql::frame::lemma_ready_at(out, v, k1, k2, k3);
        }
    }
}

// ------------------------------------------------------------------ the plan
/// The row of one point.
spec fn one_point(name: Text, v: int) -> Record {
    with(Seq::empty(), name, Value::Int(v))
}

/// The rows of the points from `a` by `c`.
spec fn point_rows(name: Text, n: nat, a: int, c: int) -> Seq<Record> {
    Seq::new(n, |k: int| one_point(name, a + k * c))
}

/// A row of one column is what setting it over no row gives.
proof fn lemma_over_one(name: Text, v: Value)
    ensures
        over(Seq::empty(), seq![(name, v)]) == with(Seq::empty(), name, v),
        in_order(with(Seq::empty(), name, v)),
{
    let set = seq![(name, v)];
    assert(set.drop_last() =~= Seq::empty());
    reveal_with_fuel(over, 2);
    crate::told::applied::lemma_over_in_order(Seq::empty(), set);
}

/// What a term is worth, its expression gives where it stands.
proof fn lemma_worth_here(w: World, t: Term, x: means_as::Term, at: Scope, v: Value)
    requires
        worth(w, t, at, v),
        says_term(t.formal(), x),
    ensures
        term(w, x, at) == Ok::<Value, Stop>(v),
{
    assert(crate::told::gives(w, x, at, v));
    reveal(crate::told::gives);
    assert(crate::told::alike(at, at));
}

/// The plan gives a row of each point.
proof fn lemma_points_plan(
    w: World,
    p: means_as::Plan,
    at: Scope,
    j: formal::Json,
    names: Seq<String>,
    rows: Seq<Vec<Term>>,
    name: String,
    ty: Type,
    a: int,
    c: int,
)
    requires
        says_plan(j, p),
        is_values(j, names, rows),
        names.len() == 1,
        names[0]@ == name@,
        are_points(rows, a, c),
    ensures
        opentide_semantics::meaning::table(w, p, at) matches Ok(of) && bare_rows(of) == point_rows(
            name@,
            rows.len(),
            a,
            c,
        ),
{
    let columns = seq![(name, ty)];
    lemma_reads_rows(j, p, names, columns, rows);
    let values = Seq::new(rows.len(), |i: int| seq![Value::Int(a + i * c)]);
    assert forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k
            < columns.len() implies #[trigger] super::datatable::cell_gives(
        w,
        p->Values_rows,
        at,
        i,
        k,
    ) == Ok::<Value, Stop>(values[i][k]) by {
        assert(rows[i]@.len() == 1);
        assert(is_a_point(rows[i]@[0], a + i * c));
        let cell = at.part(9).part(i as nat).part(k as nat);
        let x = p->Values_rows[i][k];
        assert(k == 0);
        assert(says_term(rows[i]@[0].formal(), x));
        lemma_worth_here(w, rows[i]@[0], x, cell, Value::Int(a + i * c));
    }
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] values[i]).len() == columns.len()
        && rows[i]@.len() == columns.len() by {
        assert(rows[i]@.len() == 1);
    }
    lemma_written_rows(w, p, at, columns, rows, values);
    let got = bare_rows(opentide_semantics::meaning::table(w, p, at)->Ok_0);
    assert(got =~= point_rows(name@, rows.len(), a, c)) by {
        assert forall|k: int| 0 <= k < rows.len() implies got[k] == #[trigger] point_rows(
            name@,
            rows.len(),
            a,
            c,
        )[k] by {
            let set = super::datatable::cells_set(columns, values[k], columns.len());
            assert(set =~= seq![(name@, Value::Int(a + k * c))]);
            lemma_over_one(name@, Value::Int(a + k * c));
        }
    }
}

/// Such rows are what the meaning says.
proof fn lemma_points_meant(
    q: Asked,
    s: Source,
    from: Expr,
    to: Expr,
    by: Expr,
    n: nat,
    a: int,
    b: int,
    c: int,
)
    requires
        s.is matches Primary::Points(n, x, y, z) && doubled(n@) == n@ && *x == from && *y == to
            && *z == by,
        type_of(outside(q), from) == Type::Long || type_of(outside(q), from) == Type::Int,
        range_type(type_of(outside(q), from), type_of(outside(q), to), type_of(outside(q), by))
            == type_of(outside(q), from),
        constant(outside(q), from) == Some(Value::Int(a)),
        constant(outside(q), to) == Some(Value::Int(b)),
        constant(outside(q), by) == Some(Value::Int(c)),
        c > 0,
        n > 0 ==> a + (n - 1) * c <= b,
        a + n * c > b,
        fits(a),
        fits(b),
    ensures
        s.is matches Primary::Points(name, ..) && (ranged(q, s).may)(Ok(point_rows(name@, n, a, c)))
            && all_fit(q, ranged(q, s), point_rows(name@, n, a, c)),
{
    if let Primary::Points(name, ..) = s.is {
        let o = outside(q);
        let ty = type_of(o, from);
        lemma_count(a, b, c, n as int);
        let t = ranged(q, s);
        let got = point_rows(name@, n, a, c);
        let points = Seq::new(
            n,
            |k: int|
                set_value(
                    Map::empty(),
                    Seq::empty(),
                    name@,
                    point_as(ty, point(Value::Int(a), Value::Int(c), k)),
                ),
        );
        assert(fraction(Value::Int(a)) == (a, 1int));
        assert(fraction(Value::Int(c)) == (c, 1int));
        assert(kept_as(Map::<Text, Text>::empty(), name@) == name@);
        assert(got =~= points) by {
            assert forall|k: int| 0 <= k < n implies got[k] == #[trigger] points[k] by {
                lemma_within(k, n as int, c);
                assert(fits(a + k * c));
                assert(point(Value::Int(a), Value::Int(c), k) == Value::Int(a + k * c));
            }
        }
        assert((t.may)(Ok(got)));
        assert(t.columns == seq![(name@, ty)]);
        assert(t.stored == Map::<Text, Text>::empty());
        lemma_points_fit(q, t, name@, ty, n, a, c);
    }
}

/// A row of a point has no text to be.
proof fn lemma_points_fit(q: Asked, t: Tabled, name: Text, ty: Type, n: nat, a: int, c: int)
    requires
        t.columns == seq![(name, ty)],
        ty != Type::Str,
    ensures
        all_fit(q, t, point_rows(name, n, a, c)),
{
    let got = point_rows(name, n, a, c);
    assert forall|k: int| 0 <= k < got.len() implies fits_row(q, t, #[trigger] got[k]) by {
        lemma_over_one(name, Value::Int(a + k * c));
        assert forall|other: Text| #[trigger] found(t.columns, other) != Some(Type::Str) by {
            if found(t.columns, other) is Some {
                let i = lemma_found_among(t.columns, other);
            }
        }
    }
}

/// The `k`th of `n` steps is no further than the last.
proof fn lemma_within(k: int, n: int, c: int)
    requires
        0 <= k < n,
        c > 0,
    ensures
        0 <= k * c <= (n - 1) * c,
{
    assert(0 <= k * c <= (n - 1) * c) by (nonlinear_arith)
        requires
            0 <= k <= n - 1,
            c > 0,
    ;
}

/// A `range` that is written out is what the query means.
pub(in crate::kql) proof fn lemma_points_written(
    k0: Kql,
    k1: Kql,
    k2: Kql,
    k3: Kql,
    r0: Row,
    r1: Row,
    r2: Row,
    r3: Row,
    r: Table,
    s: Source,
    made: ((Term, Type), (Term, Type), (Term, Type)),
    a: i64,
    b: i64,
    c: i64,
)
    requires
        s.is matches Primary::Points(name, from, to, by) && walks_term(
            k0,
            r0,
            k1,
            r1,
            *from,
            made.0,
        ) && walks_term(k1, r1, k2, r2, *to, made.1) && walks_term(k2, r2, k3, r3, *by, made.2)
            && is_points_table(r, name@, made.0.1, a as int, b as int, c as int),
        is_nothing(r0),
        constant_int(made.0.0) == Some(a as int),
        constant_int(made.1.0) == Some(b as int),
        constant_int(made.2.0) == Some(c as int),
    ensures
        walks_source(k0, k3, r, s),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k0, q), sees(q, w)]
        knows(k0, q) && sees(q, w) && all_apart(k0.s.named()) && covers_source(q, s) implies makes(
        k0,
        k3,
        r,
        q,
        source(q, s),
    ) by {
        lemma_the_ends(k0, k1, k2, k3, r0, r1, r2, r3, s, made, q, w);
        if let Primary::Points(name, from, to, by) = s.is {
            if had_room(k0, k3) {
                assert(covers_points(q, name@, *from, *to, *by));
                let t = source(q, s);
                let ty = made.0.1;
                assert(t == ranged(q, s));
                assert(range_type(ty, type_of(outside(q), *to), type_of(outside(q), *by)) == ty);
                assert(t.columns =~= known(r.columns@));
                super::sourced::lemma_knows_on(k0, k3, q);
                assert(at_work(k3, r, q, t));
                reveal(gives);
                assert forall|v: World, p: means_as::Plan, at: Scope|
                    says_plan(r.plan.formal(), p) && runs(q, v, k3.s.named()) && stood(
                        t,
                        at,
                    ) implies #[trigger] gives_so(q, t, v, p, at) by {
                    let (names, rows) = choose|names: Seq<String>, rows: Seq<Vec<Term>>|
                        {
                            &&& #[trigger] is_values(r.plan.formal(), names, rows)
                            &&& names.len() == 1
                            &&& names[0]@ == name@
                            &&& are_points(rows, a as int, c as int)
                            &&& rows.len() > 0 ==> a + (rows.len() - 1) * c <= b
                            &&& b + c <= i64::MAX ==> a + rows.len() * c > b
                        };
                    lemma_points_plan(
                        v,
                        p,
                        at,
                        r.plan.formal(),
                        names,
                        rows,
                        name,
                        ty,
                        a as int,
                        c as int,
                    );
                    assert(constant(outside(q), *from) == Some(Value::Int(a as int)));
                    assert(constant(outside(q), *to) == Some(Value::Int(b as int)));
                    assert(constant(outside(q), *by) == Some(Value::Int(c as int)));
                    lemma_points_meant(
                        q,
                        s,
                        *from,
                        *to,
                        *by,
                        rows.len(),
                        a as int,
                        b as int,
                        c as int,
                    );
                }
            }
        }
    }
}

/// No `range` that is covered is left unwritten while there is room.
pub(in crate::kql) proof fn lemma_points_boxed(
    k0: Kql,
    k1: Kql,
    k2: Kql,
    k3: Kql,
    r0: Row,
    r1: Row,
    r2: Row,
    r3: Row,
    r: Table,
    s: Source,
    made: ((Term, Type), (Term, Type), (Term, Type)),
)
    requires
        s.is matches Primary::Points(name, from, to, by) && walks_term(
            k0,
            r0,
            k1,
            r1,
            *from,
            made.0,
        ) && walks_term(k1, r1, k2, r2, *to, made.1) && walks_term(k2, r2, k3, r3, *by, made.2),
        is_nothing(r0),
        !(constant_int(made.0.0) matches Some(a) && constant_int(made.1.0) matches Some(b)
            && constant_int(made.2.0) matches Some(c) && c > 0 && b - a < 10_000 * c),
    ensures
        walks_source(k0, k3, r, s),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k0, q), sees(q, w)]
        knows(k0, q) && sees(q, w) && all_apart(k0.s.named()) && covers_source(q, s) implies makes(
        k0,
        k3,
        r,
        q,
        source(q, s),
    ) by {
        lemma_the_ends(k0, k1, k2, k3, r0, r1, r2, r3, s, made, q, w);
        if let Primary::Points(name, from, to, by) = s.is {
            assert(covers_points(q, name@, *from, *to, *by));
            assert(!had_room(k0, k3));
        }
    }
}

// ------------------------------------------------------------------ checks
/// `range x from 1 to 5 step 2` is covered.
proof fn check_a_range_is_covered(q: Asked, s: Source, name: String, a: Expr, b: Expr, c: Expr)
    requires
        s.is matches Primary::Points(n, x, y, z) && n == name && *x == a && *y == b && *z == c,
        name@ == "x"@,
        a.says matches super::tree::Says::Literal(l) && l.value == Some(
            (Constant::Int(1), Type::Long),
        ),
        b.says matches super::tree::Says::Literal(l) && l.value == Some(
            (Constant::Int(5), Type::Long),
        ),
        c.says matches super::tree::Says::Literal(l) && l.value == Some(
            (Constant::Int(2), Type::Long),
        ),
    ensures
        covers_source(q, s),
{
    reveal_strlit("x");
    assert(doubled(name@) == name@);
}

} // verus!
