//! What the walk of an expression promises (#5243): what a lowering at work is asked as, and
//! for which expressions what it makes is said to be what the query means.
//!
//! `meaning` reads the query's tree and never the lowering. Here is what ties the two: an
//! `Asked` that is asked of the row the walk reads ([`asked`]), and the expressions that the
//! proof covers so far ([`covered`]), by what they say and by what the row holds. Of any
//! other expression nothing is claimed, whatever [`Kql::expr`](super::Kql) makes of it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Text, Value, column, one};
use vstd::prelude::*;

use super::Kql;
use super::compared::{
    brought_of, counts_ticks, fits, left_read, no_list, relation_of, right_read, said_of2,
};
use super::meaning::texts::text_operator;
use super::meaning::values::{
    anything_said, as_written, asks, compared_sides, converted, equality, reading, written,
};
use super::meaning::{self, Asked, constant, found, is_test, kept_as, loose, number_type, type_of};
use super::own::constant_in;
use super::scalar::{Expressed, Row};
use super::tree::{Argument, Expr, Says};
use super::types::Type;
use crate::esql::value::doubled;
use crate::form::{Constant, Predicate, Term, Value as _};
use crate::made::{
    constant_says, dressed, each_says, lemma_dressed_term, plainly, says, says_term,
};
use crate::profile::RowsSay;
use crate::told::exact::{
    May, all_of, any_of, comes_to, lemma_all_comes, lemma_any_comes, lemma_dressed_may,
    lemma_not_comes, lemma_wider, may_be, not_of,
};
use crate::told::outcomes::{
    Comes, as_truth, as_value, comes, just, lemma_bool_comes, lemma_plain_comes, lemma_truth_again,
    lemma_truth_of_comes, lemma_wider_worth, told_truth, worth_any,
};
use crate::told::{lemma_constant_is, value_in};

/// Shows what a literal is, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ------------------------------------------------------------------ the row
/// The columns of a row, as a meaning names them.
pub(in crate::kql) open spec fn known(columns: Seq<(String, Type)>) -> Seq<(Text, Type)> {
    columns.map_values(|c: (String, Type)| (c.0@, c.1))
}

/// Whether a row holds what KQL says its columns hold: "a `string` is never null", so a
/// column of that type has a text. A lowering reads the column as it is, and an event with
/// no such text is not KQL's.
pub(in crate::kql) open spec fn has_its_strings(q: Asked) -> bool {
    forall|name: Text| #[trigger]
        found(q.columns, name) == Some(Type::Str) ==> !(one(
            column(Value::Map(q.row), kept_as(q.stored, name)),
        ) is Missing)
}

/// Whether a meaning is asked of the row that a walk reads, with the rows of the profile that
/// the walk goes by. The row is one of a table alone: of no side of a `join`, with no window,
/// no aggregate and no text looked for in the whole of it.
pub(in crate::kql) open spec fn asked(k: Kql, row: Row, q: Asked) -> bool {
    &&& q.rows == k.s.follows().says().rows
    &&& q.columns == known(row.columns@)
    &&& q.open == row.open
    &&& q.stored == Map::<Text, Text>::empty()
    &&& row.side is None
    &&& row.search is None
    &&& has_its_strings(q)
}

// ------------------------------------------------------------------ what is covered
/// Whether a comparison is said of these two sides: [`super::compared::said_of2`], by what the
/// query says and not by the terms made of it. Left out, beside what that leaves out: a text
/// at the left of a value of another type.
pub(in crate::kql) open spec fn compares(q: Asked, op: Text, left: Expr, right: Expr) -> bool {
    compares_as(
        q,
        op,
        (meaning::value(q, left), type_of(q, left), constant(q, left)),
        (meaning::value(q, right), type_of(q, right), constant(q, right)),
    )
}

/// [`compares`] of what each side comes to, its type and the constant it is.
pub(in crate::kql) open spec fn compares_as(
    q: Asked,
    op: Text,
    left: (Comes, Type, Option<Value>),
    right: (Comes, Type, Option<Value>),
) -> bool {
    let (a, ta, ca) = left;
    let (b, tb, cb) = right;
    let eq = equality(op);
    &&& !(eq && counts_ticks(ta, tb))
    &&& tb == Type::Bool && number_type(ta) ==> !(cb matches Some(Value::Real(_)))
    &&& ta == Type::Str ==> tb == Type::Str || (loose(tb) && !(cb matches Some(Value::Real(_))))
    &&& brought_of(q, op, a, ta, b, tb) matches Some((x, y)) ==> fits(x, y, ta, tb, eq)
    &&& left_read(op, ta, tb, ca) matches Some((to, w)) ==> fits(just(w), b, ta, tb, eq)
    &&& right_read(op, ta, tb, cb) matches Some(v) ==> fits(a, just(v), ta, tb, eq)
}

/// The expressions of which a walk's answer is proved: literals, the columns of the row,
/// `and`, `or`, `not`, and comparisons of these where [`compares`].
pub(in crate::kql) open spec fn covered(q: Asked, e: Expr) -> bool
    decreases e, 0nat,
{
    match e.says {
        Says::All(of) => forall|i: int| 0 <= i < of@.len() ==> holds(q, #[trigger] of@[i]),
        Says::Any(of) => forall|i: int| 0 <= i < of@.len() ==> holds(q, #[trigger] of@[i]),
        Says::Not(call) => call.args@.len() == 1 && match call.args@[0] {
            Argument::Of(of) => holds(q, of),
            _ => false,
        },
        Says::Compare(op, left, right) => {
            &&& relation_of(op@) is Some
            &&& covered(q, *left)
            &&& covered(q, *right)
            &&& compares(q, op@, *left, *right)
        },
        Says::Name(name) => found(q.columns, name.text@) is Some && doubled(name.text@)
            == name.text@,
        Says::Literal(of) => of.value matches Some((c, _)) && value_in(c) is Some,
        _ => false,
    }
}

/// The same of an expression that is asked as a test: one that is no test by its shape is a
/// `bool`.
pub(in crate::kql) open spec fn holds(q: Asked, e: Expr) -> bool
    decreases e, 1nat,
{
    covered(q, e) && type_of(q, e) == Type::Bool
}

// ------------------------------------------------------------------ what a step promises
/// Whether a walk goes on by what it went by, and has what it had of its limits' marks.
pub(in crate::kql) open spec fn goes_on(before: Kql, after: Kql) -> bool {
    &&& after.s.follows() == before.s.follows()
    &&& after.s.large().len() >= before.s.large().len()
    &&& after.work >= before.work
}

/// Whether a walk met no limit from here to there: no part was too large for a module
/// (`Session::too_large`), and not too much was made (`Kql::is_too_much`), after which the
/// query is one box.
pub(in crate::kql) open spec fn had_room(before: Kql, after: Kql) -> bool {
    after.s.large().len() == before.s.large().len() && after.work < super::MOST_WORK
}

/// Whether what was made is what the query means by an expression: a value has its type and
/// comes to its outcomes, and is a constant just where the query settles it; a test comes to
/// its truth values.
pub(in crate::kql) open spec fn means(
    r: Expressed,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
) -> bool {
    match r {
        Expressed::Value(t, ty) => {
            &&& worth_any(w, t, at, meaning::value(q, of))
            &&& is_valued(t, ty, q, of)
        },
        Expressed::Test(p) => is_test(of) && may_be(w, p, at, meaning::test(q, of)),
    }
}

/// What a term says of itself beside what it comes to.
pub(in crate::kql) open spec fn is_valued(
    t: crate::form::Term,
    ty: Type,
    q: Asked,
    of: Expr,
) -> bool {
    &&& ty == type_of(q, of)
    &&& get(t.formal(), "row"@) is None
    &&& constant_in(t) == constant(q, of)
    &&& get(t.formal(), "const"@) is Some ==> constant(q, of) is Some
}

/// What each step of the walk promises of the expression it reads: where the walk had room,
/// what it made is what the query means.
pub(in crate::kql) open spec fn walks(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Expressed,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && covered(q, of) ==> {
            &&& goes_on(before, after)
            &&& row1 == row0
            &&& had_room(before, after) ==> means(r, q, w, at, of)
        }
}

/// Whether a term is one that no other step takes for the whole row.
pub(in crate::kql) open spec fn is_part(r: Expressed) -> bool {
    r matches Expressed::Value(t, _) ==> plainly(t.formal())
}

} // verus!

verus! {

// ------------------------------------------------------------------ the same of terms and tests
/// [`walks`] of a step that gives a term and its type.
pub(in crate::kql) open spec fn walks_term(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: (Term, Type),
) -> bool {
    walks(before, row0, after, row1, of, Expressed::Value(r.0, r.1))
}

/// The same of a step that gives a predicate.
pub(in crate::kql) open spec fn walks_test(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && holds(q, of) ==> {
            &&& goes_on(before, after)
            &&& row1 == row0
            &&& had_room(before, after) ==> may_be(w, r, at, meaning::test(q, of))
        }
}

/// The same of the tests of several expressions.
pub(in crate::kql) open spec fn walks_each(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    r: Seq<Predicate>,
) -> bool {
    &&& r.len() == of.len()
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> holds(q, #[trigger] of[i])) ==> {
            &&& goes_on(before, after)
            &&& row1 == row0
            &&& had_room(before, after) ==> forall|i: int|
                0 <= i < of.len() ==> may_be(w, #[trigger] r[i], at, meaning::test(q, of[i]))
        }
}

/// What a comparison of two terms promises, whatever the terms are of.
pub(in crate::kql) open spec fn tells_compared(
    before: Kql,
    after: Kql,
    op: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
) -> bool {
    &&& goes_on(before, after)
    &&& relation_of(op) is Some && get(left.0.formal(), "row"@) is None && !(left.1 == Type::Str
        && right.1 == Type::Real) ==> {
        &&& after == before
        &&& r is Test
        &&& forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
            #![trigger asks(q, w, at), worth_any(w, left.0, at, a), worth_any(w, right.0, at, b)]
            q.rows == before.s.follows().says().rows && asks(q, w, at) && worth_any(
                w,
                left.0,
                at,
                a,
            ) && worth_any(w, right.0, at, b) && said_of2(
                q,
                op,
                a,
                left.1,
                b,
                right.1,
                left.0,
                right.0,
            ) ==> may_be(
                w,
                test_in(r),
                at,
                compared_sides(
                    q,
                    op,
                    a,
                    left.1,
                    constant_in(left.0),
                    b,
                    right.1,
                    constant_in(right.0),
                ),
            )
    }
}

/// The term of what is a value.
pub(in crate::kql) open spec fn term_in(r: Expressed) -> Term {
    match r {
        Expressed::Value(t, _) => t,
        _ => arbitrary(),
    }
}

/// The predicate of what is a test.
pub(in crate::kql) open spec fn test_in(r: Expressed) -> Predicate {
    match r {
        Expressed::Test(p) => p,
        _ => arbitrary(),
    }
}

/// Whether a term is a predicate as a value.
pub(in crate::kql) open spec fn is_bool_of(t: Term, p: Predicate) -> bool {
    &&& get(t.formal(), "const"@) is None
    &&& get(t.formal(), "row"@) is None
    &&& forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> (x matches means_as::Term::Bool(o) && says(p.formal(), *o))
}

/// Whether a term is a column of the row, or of a side of it.
pub(in crate::kql) open spec fn is_column(t: Term, name: Text, side: Option<&'static str>) -> bool {
    &&& get(t.formal(), "const"@) is None
    &&& get(t.formal(), "row"@) is None
    &&& side is None ==> forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> x == means_as::Term::Field(name, None)
}

/// What a term is as one of another type ([`super::convert::converted`]).
pub(in crate::kql) open spec fn is_converted(
    rows: RowsSay,
    term: Term,
    from: Type,
    to: Type,
    r: Term,
) -> bool {
    &&& plainly(r.formal())
    &&& forall|q: Asked, w: World, at: Scope, may: Comes|
        #![trigger asks(q, w, at), worth_any(w, term, at, may)]
        q.rows == rows && asks(q, w, at) && worth_any(w, term, at, may) ==> worth_any(
            w,
            r,
            at,
            as_written(converted(q, may, from, to), from, to, constant_in(term)),
        )
}

// ------------------------------------------------------------------ the steps
/// A constant that the query settles is what the expression comes to.
proof fn lemma_settled_value(q: Asked, e: Expr)
    requires
        covered(q, e),
        constant(q, e) is Some,
    ensures
        meaning::value(q, e) == just(constant(q, e)->0),
        !is_test(e),
{
}

/// Of a test by its shape nothing is settled, and it is a `bool`.
proof fn lemma_test_settles_nothing(q: Asked, e: Expr)
    requires
        is_test(e),
    ensures
        constant(q, e) is None,
        type_of(q, e) == Type::Bool,
{
}

/// What an expression made is, as a term.
pub(in crate::kql) proof fn lemma_as_term(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    was: Expressed,
    r: (Term, Type),
)
    requires
        walks(k, row0, after, row1, of, was),
        was matches Expressed::Value(t, ty) ==> r == (t, ty),
        was matches Expressed::Test(p) ==> is_bool_of(r.0, p) && r.1 == Type::Bool,
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    if let Expressed::Test(p) = was {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row0, q), asks(q, w, at)]
            asked(k, row0, q) && asks(q, w, at) && covered(q, of) && had_room(
                k,
                after,
            ) implies means(Expressed::Value(r.0, r.1), q, w, at, of) by {
            assert(means(was, q, w, at, of));
            lemma_test_settles_nothing(q, of);
            assert forall|x: means_as::Term| #[trigger] says_term(r.0.formal(), x) implies comes(
                w,
                x,
                at,
                meaning::value(q, of),
            ) by {
                let o = match x {
                    means_as::Term::Bool(o) => o,
                    _ => arbitrary(),
                };
                lemma_bool_comes(w, *o, at, meaning::test(q, of));
            }
        }
    }
}

/// What an expression made is, as a predicate.
pub(in crate::kql) proof fn lemma_as_test(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    was: Expressed,
    whole: Option<Term>,
    bare: Predicate,
    r: Predicate,
)
    requires
        walks(k, row0, after, row1, of, was),
        dressed(r.formal(), bare.formal()),
        was matches Expressed::Test(p) ==> bare == p,
        was matches Expressed::Value(t, ty) ==> (whole matches Some(u) && is_converted(
            after.s.follows().says().rows,
            t,
            ty,
            Type::Bool,
            u,
        ) && is_truth_of(bare, u)),
    ensures
        walks_test(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && holds(q, of) && had_room(k, after) implies may_be(
        w,
        r,
        at,
        meaning::test(q, of),
    ) by {
        assert(means(was, q, w, at, of));
        if let Expressed::Value(t, ty) = was {
            let u = whole->0;
            let v = meaning::value(q, of);
            assert(worth_any(
                w,
                u,
                at,
                as_written(converted(q, v, ty, Type::Bool), ty, Type::Bool, constant_in(t)),
            ));
            if constant(q, of) is Some {
                lemma_settled_value(q, of);
            }
            lemma_truth_of_value(
                q,
                w,
                at,
                of,
                u,
                bare,
                as_written(v, Type::Bool, Type::Bool, constant(q, of)),
            );
        }
        lemma_dressed_may(w, r, bare, at, meaning::test(q, of));
    }
}

/// Whether a predicate is the truth of a term.
pub(in crate::kql) open spec fn is_truth_of(p: Predicate, t: Term) -> bool {
    forall|x: means_as::Predicate| #[trigger]
        says(p.formal(), x) ==> (x matches means_as::Predicate::Truth(y) && says_term(
            t.formal(),
            y,
        ))
}

/// The truth of a `bool` that is what an expression means is what its test means.
proof fn lemma_truth_of_value(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    t: Term,
    p: Predicate,
    may: Comes,
)
    requires
        worth_any(w, t, at, may),
        is_truth_of(p, t),
        type_of(q, of) == Type::Bool,
        forall|f: Fate<Value>| #[trigger] may(f) ==> meaning::value(q, of)(f),
    ensures
        may_be(w, p, at, meaning::test(q, of)),
{
    broadcast use lemma_truth_again;

    let told = meaning::test(q, of);
    assert forall|x: means_as::Predicate| #[trigger] says(p.formal(), x) implies comes_to(
        w,
        x,
        at,
        told,
    ) by {
        let y = match x {
            means_as::Predicate::Truth(y) => y,
            _ => arbitrary(),
        };
        lemma_truth_of_comes(w, y, at, may);
        assert forall|t: Fate<Truth>| #[trigger] told_truth(may)(t) implies told(t) by {
            let f = choose|f: Fate<Value>| #[trigger] may(f) && t == as_truth(f);
            assert(meaning::value(q, of)(f));
            if is_test(of) {
                let s = choose|s: Fate<Truth>| #[trigger]
                    meaning::shaped(q, of)(s) && f == as_value(s);
                assert(as_truth(as_value(s)) == s);
            }
        }
        lemma_wider(w, x, at, told_truth(may), told);
    }
}

/// Where an expression is says nothing of what it means.
pub(in crate::kql) proof fn lemma_placed(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    bare: Expressed,
    r: Expressed,
)
    requires
        walks(k, row0, after, row1, of, bare),
        r is Test == bare is Test,
        bare matches Expressed::Value(t, ty) ==> (r matches Expressed::Value(u, uy) && uy == ty
            && dressed(u.formal(), t.formal())),
        bare matches Expressed::Test(p) ==> (r matches Expressed::Test(o) && dressed(
            o.formal(),
            p.formal(),
        )),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) && had_room(k, after) implies means(
        r,
        q,
        w,
        at,
        of,
    ) by {
        assert(means(bare, q, w, at, of));
        match bare {
            Expressed::Value(t, ty) => {
                let u = term_in(r);
                reveal_strlit("at");
                reveal_strlit("via");
                reveal_strlit("written");
                reveal_strlit("row");
                reveal_strlit("const");
                reveal_strlit("type");
                reveal(opentide_semantics::form::constant);
                assert(get(u.formal(), "const"@) == get(t.formal(), "const"@));
                assert(get(u.formal(), "type"@) == get(t.formal(), "type"@));
                assert(get(u.formal(), "row"@) == get(t.formal(), "row"@));
                assert forall|x: means_as::Term| #[trigger] says_term(u.formal(), x) implies comes(
                    w,
                    x,
                    at,
                    meaning::value(q, of),
                ) by {
                    lemma_dressed_term(u.formal(), t.formal(), x);
                }
            },
            Expressed::Test(p) => {
                lemma_dressed_may(w, test_in(r), p, at, meaning::test(q, of));
            },
        }
    }
}

/// How deep a walk is says nothing of what it reads, and what was too large is a mark.
pub(in crate::kql) proof fn lemma_level(
    k: Kql,
    deeper: Kql,
    row0: Row,
    done: Kql,
    after: Kql,
    row1: Row,
    of: Expr,
    read: Expressed,
    r: Expressed,
)
    requires
        walks(deeper, row0, done, row1, of, read),
        deeper.s == k.s && deeper.work == k.work,
        goes_on(done, after),
        r == read && after.s == done.s && after.work == done.work || after.s.large().len()
            > done.s.large().len(),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, after) && row1
        == row0 && (had_room(k, after) ==> means(r, q, w, at, of)) by {
        assert(asked(deeper, row0, q));
    }
}

/// A literal is its value.
pub(in crate::kql) proof fn lemma_literal(k: Kql, row: Row, of: Expr, t: Term, ty: Type)
    requires
        of.says matches Says::Literal(literal) && literal.value matches Some((c, said)) && said
            == ty && is_constant(t, c),
    ensures
        walks(k, row, k, row, of, Expressed::Value(t, ty)),
{
    let literal = match of.says {
        Says::Literal(literal) => literal,
        _ => arbitrary(),
    };
    let c = (literal.value->0).0;
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies means(
        Expressed::Value(t, ty),
        q,
        w,
        at,
        of,
    ) by {
        let v = value_in(c)->0;
        assert(written(c) == Some(v));
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            just(v),
        ) by {
            let u = match x {
                means_as::Term::Const(u) => u,
                _ => arbitrary(),
            };
            lemma_constant_is(c, u);
            lemma_plain_comes(w, x, at);
        }
        assert(constant_in(t) == Some(v));
    }
}

/// Whether a term writes a constant and nothing else.
pub(in crate::kql) open spec fn is_constant(t: Term, c: Constant) -> bool {
    &&& get(t.formal(), "row"@) is None
    &&& get(t.formal(), "const"@) is Some
    &&& value_in(c) is Some ==> constant_in(t) == value_in(c)
    &&& forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> (x matches means_as::Term::Const(v) && constant_says(
            c.says(),
            v,
        ))
}

/// A name of a column is what the row has there.
pub(in crate::kql) proof fn lemma_named(k: Kql, row: Row, after: Kql, of: Expr, r: Expressed)
    requires
        of.says matches Says::Name(name) && (found(known(row.columns@), name.text@) matches Some(ty)
            ==> after == k && (r matches Expressed::Value(t, got) && got == ty && is_column(
            t,
            name.text@,
            row.side,
        ))),
    ensures
        walks(k, row, after, row, of, r),
{
    let name = match of.says {
        Says::Name(name) => name,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, after) && means(
        r,
        q,
        w,
        at,
        of,
    ) by {
        let ty = found(q.columns, name.text@)->0;
        let t = term_in(r);
        let held = column(Value::Map(q.row), name.text@);
        assert(kept_as(q.stored, name.text@) == name.text@);
        assert(meaning::value(q, of) == meaning::read(q, name.text@, ty));
        let may = meaning::value(q, of);
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            may,
        ) by {
            assert(x == means_as::Term::Field(name.text@, None));
            lemma_plain_comes(w, x, at);
            assert(may(Ok::<Value, Stop>(one(held)))) by {
                if loose(ty) {
                    assert(just(held)(Ok::<Value, Stop>(held)));
                    assert(reading(held, false, one(held)));
                }
            }
            lemma_wider_worth(w, x, at, just(one(held)), may);
        }
    }
}

/// What is said of each part is said of what the module's list of them reads as.
proof fn lemma_parts_come(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    es: Seq<Expr>,
    parts: Seq<Predicate>,
    ps: Seq<means_as::Predicate>,
)
    requires
        match of.says {
            Says::All(has) | Says::Any(has) => es == has@,
            _ => false,
        },
        parts.len() == es.len(),
        each_says(parts, ps),
        forall|i: int|
            0 <= i < es.len() ==> may_be(w, #[trigger] parts[i], at, meaning::test(q, es[i])),
    ensures
        ps.len() == meaning::tests(q, of).len(),
        forall|i: int|
            0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, meaning::tests(q, of)[i]),
{
    assert forall|i: int| 0 <= i < ps.len() implies comes_to(
        w,
        #[trigger] ps[i],
        at,
        meaning::tests(q, of)[i],
    ) by {
        assert(says(parts[i].formal(), ps[i]));
        assert(may_be(w, parts[i], at, meaning::test(q, es[i])));
        assert(meaning::tests(q, of)[i] == meaning::test(q, es[i]));
    }
}

/// `and` is all of its parts' tests.
pub(in crate::kql) proof fn lemma_every(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    parts: Seq<Predicate>,
    r: Predicate,
)
    requires
        of.says matches Says::All(es) && walks_each(k, row0, after, row1, es@, parts),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::All(ps) && each_says(
                parts,
                ps,
            )),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    let es = match of.says {
        Says::All(es) => es,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, after) && row1
        == row0 && (had_room(k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        if had_room(k, after) {
            let may = meaning::tests(q, of);
            assert(meaning::test(q, of) == all_of(may));
            assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                at,
                all_of(may),
            ) by {
                let ps = match p {
                    means_as::Predicate::All(ps) => ps,
                    _ => arbitrary(),
                };
                lemma_parts_come(q, w, at, of, es@, parts, ps);
                lemma_all_comes(w, ps, at, may);
            }
        }
    }
}

/// `or` is any of its parts' tests.
pub(in crate::kql) proof fn lemma_some(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    parts: Seq<Predicate>,
    r: Predicate,
)
    requires
        of.says matches Says::Any(es) && walks_each(k, row0, after, row1, es@, parts),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::Any(ps) && each_says(
                parts,
                ps,
            )),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    let es = match of.says {
        Says::Any(es) => es,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, after) && row1
        == row0 && (had_room(k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        if had_room(k, after) {
            let may = meaning::tests(q, of);
            assert(meaning::test(q, of) == any_of(may));
            assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                at,
                any_of(may),
            ) by {
                let ps = match p {
                    means_as::Predicate::Any(ps) => ps,
                    _ => arbitrary(),
                };
                lemma_parts_come(q, w, at, of, es@, parts, ps);
                lemma_any_comes(w, ps, at, may);
            }
        }
    }
}

/// `not` turns its argument's test.
pub(in crate::kql) proof fn lemma_negated(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    one: Expr,
    part: Predicate,
    r: Predicate,
)
    requires
        of.says matches Says::Not(call) && call.args@.len() > 0 && call.args@[0] == Argument::Of(
            one,
        ),
        walks_test(k, row0, after, row1, one, part),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::Not(o) && says(
                part.formal(),
                *o,
            )),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, after) && row1
        == row0 && (had_room(k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        assert(holds(q, one));
        if had_room(k, after) {
            let may = meaning::test(q, one);
            assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                at,
                not_of(may),
            ) by {
                let o = match p {
                    means_as::Predicate::Not(o) => o,
                    _ => arbitrary(),
                };
                lemma_not_comes(w, *o, at, may);
            }
        }
    }
}

/// The tests of some expressions, and of one more.
pub(in crate::kql) proof fn lemma_one_more(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    of: Seq<Expr>,
    i: int,
    made: Seq<Predicate>,
    one: Predicate,
)
    requires
        0 <= i < of.len(),
        walks_each(k, row0, k1, row1, of.take(i), made),
        walks_test(k1, row1, k2, row2, of[i], one),
    ensures
        walks_each(k, row0, k2, row2, of.take(i + 1), made.push(one)),
{
    let more = of.take(i + 1);
    let all = made.push(one);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|j: int|
            0 <= j < more.len() ==> holds(q, #[trigger] more[j])) implies goes_on(k, k2) && row2
        == row0 && (had_room(k, k2) ==> forall|j: int|
        0 <= j < more.len() ==> may_be(w, #[trigger] all[j], at, meaning::test(q, more[j]))) by {
        assert forall|j: int| 0 <= j < i implies holds(q, #[trigger] of.take(i)[j]) by {
            assert(more[j] == of.take(i)[j]);
        }
        assert(more[i] == of[i]);
        assert(asked(k1, row1, q));
        if had_room(k, k2) {
            assert(had_room(k, k1) && had_room(k1, k2));
            assert forall|j: int| 0 <= j < more.len() implies may_be(
                w,
                #[trigger] all[j],
                at,
                meaning::test(q, more[j]),
            ) by {
                if j < i {
                    assert(all[j] == made[j]);
                    assert(more[j] == of.take(i)[j]);
                }
            }
        }
    }
}

/// The operators that compare values are none of texts.
proof fn lemma_no_text_operator(op: Text)
    requires
        relation_of(op) is Some,
    ensures
        op != "matches regex"@,
        text_operator(op) is None,
{
    letters!["==" "!=" "<>" "<" "<=" ">" ">=" "matches regex" "!contains" "!contains_cs" "!endswith" "!endswith_cs" "!has" "!has_cs" "!hasprefix" "!hasprefix_cs" "!hassuffix" "!hassuffix_cs" "!startswith" "!startswith_cs" "!~" ":" "=~" "contains" "contains_cs" "containscs" "endswith" "endswith_cs" "has" "has_cs" "hasprefix" "hasprefix_cs" "hassuffix" "hassuffix_cs" "letters_digits" "like" "likecs" "notcontains" "notcontainscs" "notlike" "notlikecs" "startswith" "startswith_cs"];
}

/// What KQL says of a comparison by its two sides, when neither is `*` or guessed.
proof fn lemma_test_of_sides(q: Asked, of: Expr, op: Text, l: Expr, h: Expr)
    requires
        of.says matches Says::Compare(o, x, y) && o@ == op && *x == l && *y == h,
        !(l.says is Star),
        !(h.says is Star),
        !meaning::guessed(q, l),
        op != "matches regex"@,
        text_operator(op) is None,
    ensures
        equality(op) && type_of(q, l) == Type::Dyn && type_of(q, h) == Type::Dyn ==> meaning::test(
            q,
            of,
        ) == anything_said(),
        !(equality(op) && type_of(q, l) == Type::Dyn && type_of(q, h) == Type::Dyn)
            ==> meaning::test(q, of) == compared_sides(
            q,
            op,
            meaning::value(q, l),
            type_of(q, l),
            constant(q, l),
            meaning::value(q, h),
            type_of(q, h),
            constant(q, h),
        ),
{
    hide(compared_sides);
    hide(text_operator);
    hide(equality);
    assert(meaning::test(q, of) == meaning::shaped(q, of));
}

/// What the proof covers is neither `*` nor guessed.
proof fn lemma_plain_side(q: Asked, e: Expr)
    requires
        covered(q, e),
    ensures
        !(e.says is Star),
        !meaning::guessed(q, e),
{
}

/// Where the proof covers a comparison by what the query says, it does by the terms made.
proof fn lemma_said_of_sides(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    left: Term,
    right: Term,
)
    requires
        compares_as(q, op, (a, ta, constant_in(left)), (b, tb, constant_in(right))),
    ensures
        said_of2(q, op, a, ta, b, tb, left, right),
        !(ta == Type::Str && tb == Type::Real),
{
    hide(brought_of);
    hide(left_read);
    hide(right_read);
    hide(fits);
    hide(constant_in);
    hide(counts_ticks);
}

/// One comparison: of two sides that are what the query means, what is made is too.
proof fn lemma_sides_compared(
    k3: Kql,
    k2: Kql,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        covered(q, of),
        asks(q, w, at),
        q.rows == k3.s.follows().says().rows,
        had_room(k3, k2),
        of.says matches Says::Compare(op, l, h) && means(
            Expressed::Value(left.0, left.1),
            q,
            w,
            at,
            *l,
        ) && means(Expressed::Value(right.0, right.1), q, w, at, *h) && tells_compared(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ),
    ensures
        means(r, q, w, at, of),
{
    hide(compared_sides);
    hide(compares_as);
    hide(said_of2);
    hide(worth_any);
    hide(may_be);
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    let (a, b) = (meaning::value(q, *l), meaning::value(q, *h));
    assert(compares(q, op@, *l, *h) && relation_of(op@) is Some);
    assert(covered(q, *l) && covered(q, *h));
    lemma_plain_side(q, *l);
    lemma_plain_side(q, *h);
    lemma_no_text_operator(op@);
    lemma_said_of_sides(q, op@, a, left.1, b, right.1, left.0, right.0);
    lemma_test_of_sides(q, of, op@, *l, *h);
    let made = compared_sides(
        q,
        op@,
        a,
        left.1,
        constant_in(left.0),
        b,
        right.1,
        constant_in(right.0),
    );
    assert(worth_any(w, left.0, at, a) && worth_any(w, right.0, at, b));
    assert(may_be(w, test_in(r), at, made));
    lemma_may_be_wider(w, test_in(r), at, made, meaning::test(q, of));
}

/// What a predicate may come to, it may of a wider set.
proof fn lemma_may_be_wider(w: World, r: Predicate, at: Scope, some: May, more: May)
    requires
        may_be(w, r, at, some),
        forall|t: Fate<Truth>| #[trigger] some(t) ==> more(t),
    ensures
        may_be(w, r, at, more),
{
    assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        more,
    ) by {
        lemma_wider(w, p, at, some, more);
    }
}

/// Two sides that are what the query means, compared.
pub(in crate::kql) proof fn lemma_two_compared(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k3: Kql,
    row2: Row,
    k2: Kql,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        of.says matches Says::Compare(op, l, h) && walks_term(k, row0, k1, row1, *l, left)
            && walks_term(k1, row1, k3, row2, *h, right) && tells_compared(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ),
    ensures
        walks(k, row0, k2, row2, of, r),
{
    hide(compares);
    hide(means);
    hide(tells_compared);
    hide(meaning::test);
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, k2) && row2 == row0
        && (had_room(k, k2) ==> means(r, q, w, at, of)) by {
        assert(asked(k1, row1, q));
        assert(covered(q, *l) && covered(q, *h));
        assert(goes_on(k, k1) && goes_on(k1, k3));
        assert(goes_on(k3, k2)) by {
            reveal(tells_compared);
        }
        if had_room(k, k2) {
            assert(had_room(k, k1) && had_room(k1, k3) && had_room(k3, k2));
            lemma_sides_compared(k3, k2, q, w, at, of, left, right, r);
        }
    }
}

/// What is covered is met: `N == 5`, `N` a column of type `long` whose value is no list, is.
proof fn lemma_a_number_is_covered(q: Asked, e: Expr, left: Expr, right: Expr)
    requires
        e.says matches Says::Compare(op, l, h) && op@ == "=="@ && *l == left && *h == right,
        left.says matches Says::Name(name) && found(q.columns, name.text@) == Some(Type::Long)
            && doubled(name.text@) == name.text@,
        right.says matches Says::Literal(of) && of.value == Some((Constant::Int(5), Type::Long)),
        no_list(meaning::value(q, left), false),
    ensures
        covered(q, e),
{
    assert(covered(q, left));
    assert(covered(q, right));
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    assert(constant(q, left) is None);
    assert(b == just(Value::Int(5)));
    assert(no_list(b, false)) by {
        assert(one(Value::Int(5)) == Value::Int(5));
    }
    assert(brought_of(q, "=="@, a, Type::Long, b, Type::Long) == Some((a, b)));
    assert(compares(q, "=="@, left, right));
}

} // verus!
