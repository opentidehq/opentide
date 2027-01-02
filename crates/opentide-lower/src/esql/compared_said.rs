//! What a comparison says, and what its lowering has to be: the question
//! `meaning` puts of two values, turned round where the lowering puts the
//! literal on the right, and what the engine is taken to answer of it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Compare, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, folded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, one, turned as order_turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;

#[cfg(verus_keep_ghost)]
use super::cased_proof::{casing_side, reads_proved, reads_under};
#[cfg(verus_keep_ghost)]
use super::compared_proof::{
    agrees_pair, asked, equal_premise, equal_truth, held, held_each, lemma_any_one,
    lemma_one_twice, lemma_text_value, outright, plain_address,
};
#[cfg(verus_keep_ghost)]
use super::condition_proof::{lemma_kept, lemma_steady};
#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, compare_of, covered, everywhere, fits, gives_expr, keeps, proved, read_as_meant,
    said_of, shaped, steady, steady_under, takes_row, text_of, truth_of, typed, waits,
    written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::ordered_proof::order_meets;
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::rows::lemma_key_turn;
#[cfg(verus_keep_ghost)]
use crate::told::{plain, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};

verus! {

// What `meaning` asks -------------------------------------------------------------
/// Whether `meaning` answers a comparison by the rule of letter case: one side is
/// a call of `TO_LOWER` or `TO_UPPER` and the other a text that reads no row.
pub(super) open spec fn casing_branch(q: Asked, op: Compare, left: Expr, right: Expr) -> bool {
    (op is Eq || op is Ne) && ((meaning::is_casing(left) && meaning::row_free(right)
        && meaning::value(q, right) is Str) || (meaning::is_casing(right) && meaning::row_free(left)
        && meaning::value(q, left) is Str))
}

/// Whether `meaning` answers a comparison of a test of a casing with `true` or
/// `false` by that test (`BooleanFunctionEqualsElimination.java`).
pub(super) open spec fn bool_quirk(q: Asked, op: Compare, left: Expr, right: Expr) -> bool {
    (op is Eq || op is Ne) && (((meaning::folds(q, right, true) || meaning::folds(q, right, false))
        && meaning::one_test(q, left) is Some) || ((meaning::folds(q, left, true) || meaning::folds(
        q,
        left,
        false,
    )) && meaning::one_test(q, right) is Some))
}

/// What a comparison says where nothing but the types and the texts of its two
/// sides is read.
pub(super) open spec fn generic(q: Asked, op: Compare, left: Expr, right: Expr) -> Truth {
    meaning::negate_if(
        op is Ne,
        meaning::compared(
            q,
            op,
            meaning::value(q, left),
            meaning::type_of(q.cols, left),
            meaning::text_literal(left),
            meaning::value(q, right),
            meaning::type_of(q.cols, right),
            meaning::text_literal(right),
            meaning::order_id(q, left, right),
        ),
    )
}

/// What a comparison among several of an `OR` is read as: a test of a casing
/// that the engine computes, or one that reads no casing, or one whose computed
/// answer is what it holds (`steady`).
#[verifier::opaque]
pub(super) open spec fn reads_alike(
    q: Asked,
    of: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
) -> bool {
    meaning::cased_test(of) is Some || !casing_branch(q, op, left, right)
        || meaning::computed_equals(q, of) == meaning::holds(q, of)
}

/// What the engine answers of a part's text under a `NOT`: the box of the text
/// with `NOT` before it, which takes the event's row.
pub(super) open spec fn negated_asked(q: Asked, of: Expr) -> Value {
    meaning::boxed(
        q,
        "NOT"@.push(' ') + meaning::source_at(q.text, of.at),
        seq![Value::Map(visible(q.row))],
    )
}

/// What a box of `NOT` and the text of a part is, where `meaning` asks the engine
/// of it ([`gives_opaque`]'s kind).
pub(super) open spec fn gives_opaque_not(l: Lower<'_>, r: Val, of: Expr) -> bool {
    &&& r.ty is Unknown && !r.one
    &&& plainly(r.term.formal())
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, negated_asked(q, of))]
        fits(l, q, w, at) && takes_row(of) ==> stays_worth(w, r.term, at, negated_asked(q, of))
}

/// What a text beside a value has to be for the engine to read it as the value's
/// type: it does not refuse a date or an address that is none, and beside a
/// column of no known type that holds a boolean it is one.
pub(super) open spec fn text_agrees(ty: Ty, v: Value, s: Text) -> bool {
    &&& ty is Time ==> meaning::dated(s) is Some
    &&& ty is Ip ==> meaning::addressed(s) is Some
    &&& ty is Unknown && one(v) is Bool ==> fold(Case::Ascii, s) == "true"@ || fold(Case::Ascii, s)
        == "false"@
}

/// Whatever the reader says holds of an expression that reads no row: it names
/// no column.
pub(super) open spec fn named_free(of: Expr) -> bool {
    meaning::row_free(of) ==> !of.has_name
}

/// What the lowering takes of a comparison, where `meaning` and the engine are
/// not known to give what it gives:
///
/// - `*` and a map of options are no operands, and the reader names the columns
///   an expression reads;
/// - a comparison of a test with `true` or `false` is the engine's rewrite of
///   that test, which the lowering reads as the comparison it is;
/// - a whole number beside a fraction is one that a `double` holds (`alike_as_doubles`);
/// - an address is held as Elasticsearch holds it, and a text is read as it is
///   meant (`read_as_meant`: `"::ffff:1.2.3.4"` is not);
/// - a text beside a `date` or an `ip` is one of them, where Elasticsearch does
///   not refuse it, and beside a boolean of no known type `true` or `false`;
/// - what the engine answers when it is asked of two values does not depend on
///   which of the two stands first, and is a truth value or none;
/// - asked of two values of which one is null, it answers null;
/// - an order is of two values that Elasticsearch orders ([`order_meets`]).
#[verifier::opaque]
pub(super) open spec fn agrees_compared(q: Asked, e: Expr) -> bool {
    e.says matches Says::Compare(op, left, right) ==> {
        let (l, r) = (*left, *right);
        let (a, b) = (meaning::value(q, l), meaning::value(q, r));
        let (ta, tb) = (meaning::type_of(q.cols, l), meaning::type_of(q.cols, r));
        let (at, bt) = (meaning::text_literal(l), meaning::text_literal(r));
        &&& !written_only(l) && !written_only(r)
        &&& named_free(l) && named_free(r)
        &&& !bool_quirk(q, op, l, r)
        &&& plain_address(a) && plain_address(b) && super::compared_proof::alike_as_doubles(a, b)
        &&& at matches Some(s) ==> read_as_meant(s) && text_agrees(tb, b, s)
        &&& bt matches Some(s) ==> read_as_meant(s) && text_agrees(
            ta,
            a,
            s,
        )
        // What std reads as an IPv4 address the engine reads as no date.
        &&& at matches Some(s) ==> ipv4_text(s) ==> !meaning::finer(s)
        &&& bt matches Some(s) ==> ipv4_text(s) ==> !meaning::finer(s)
        &&& !(op is Eq || op is Ne) ==> order_meets(
            q,
            a,
            ta,
            at,
            b,
            tb,
            bt,
            meaning::order_id(q, l, r),
        )
        &&& meaning::boxed(q, meaning::sign_of(meaning::turned(op)), seq![b, a]) == meaning::boxed(
            q,
            meaning::sign_of(op),
            seq![a, b],
        )
        &&& a is Missing || b is Missing ==> meaning::as_truth(
            meaning::boxed(q, meaning::sign_of(op), seq![a, b]),
        ) is Unknown
        &&& (op is Eq || op is Ne) && meaning::asks_outright(ta, at, tb, bt) ==> {
            let said = one(meaning::boxed(q, "=="@, seq![a, b]));
            said is Bool || said is Missing
        }
    }
}

// What a comparison is ------------------------------------------------------------
/// A test of a casing is a comparison of the casing, and the other way round.
pub(super) proof fn lemma_cased_test_is_branch(q: Asked, e: Expr, op: Compare, l: Expr, r: Expr)
    requires
        compare_of(e, op, l, r),
        meaning::cased_test(e) is Some,
    ensures
        casing_branch(q, op, l, r),
        op is Eq,
{
    lemma_text_value(q, l);
    lemma_text_value(q, r);
}

/// The operator of the test of the other side.
pub(super) open spec fn turned_op(m: means::Op) -> means::Op {
    match m {
        means::Op::Lt => means::Op::Gt,
        means::Op::Le => means::Op::Ge,
        means::Op::Gt => means::Op::Lt,
        means::Op::Ge => means::Op::Le,
        _ => m,
    }
}

/// `not` twice is what it was.
pub(super) proof fn lemma_not_twice(t: Truth)
    ensures
        not(not(t)) == t,
{
}

/// What the module's comparison of two values says of the same two the other
/// way round.
pub(super) proof fn lemma_compare_turned(
    e: Env,
    own: Map<Text, Text>,
    m: means::Op,
    a: Value,
    b: Value,
)
    requires
        m is Eq || m is Lt || m is Le || m is Gt || m is Ge,
    ensures
        compare(e, own, plain(turned_op(m), Case::Exact), b, a) == compare(
            e,
            own,
            plain(m, Case::Exact),
            a,
            b,
        ),
{
    let (x, y) = (one(a), one(b));
    let (kx, ky) = (key(folded(Case::Exact, x)), key(folded(Case::Exact, y)));
    lemma_key_turn(kx, ky);
    assert(keys(ky, kx) == order_turned(keys(kx, ky)));
    assert(one(x) == x && one(y) == y) by {
        lemma_one_twice(a);
        lemma_one_twice(b);
    }
}

/// `meaning`'s comparison of two values and of the same two the other way round.
pub(super) proof fn lemma_meet_turned(q: Asked, op: Compare, a: Value, b: Value)
    ensures
        meaning::meet(q, meaning::turned(op), b, a) == meaning::meet(q, op, a, b),
{
    let (x, y) = (one(a), one(b));
    if x is Missing || y is Missing || x is List || y is List {
    } else {
        match (x, y) {
            (Value::Ip(p, n), Value::Ip(r, m)) => {},
            _ => {
                lemma_compare_turned(q.env, q.own, meaning::test_op(op), x, y);
                assert(meaning::test_op(meaning::turned(op)) == turned_op(meaning::test_op(op)));
            },
        }
    }
}

/// `!=` asks what `==` asks.
pub(super) proof fn lemma_compared_ne(
    q: Asked,
    a: Value,
    ta: Ty,
    at: Option<Text>,
    b: Value,
    tb: Ty,
    bt: Option<Text>,
    l: Text,
)
    ensures
        meaning::compared(q, Compare::Ne, a, ta, at, b, tb, bt, l) == meaning::compared(
            q,
            Compare::Eq,
            a,
            ta,
            at,
            b,
            tb,
            bt,
            l,
        ),
{
    reveal(meaning::compared);
}

/// Which mapping an equality is of changes nothing of it.
pub(super) proof fn lemma_compared_left_free(
    q: Asked,
    op: Compare,
    a: Value,
    ta: Ty,
    at: Option<Text>,
    b: Value,
    tb: Ty,
    bt: Option<Text>,
    l1: Text,
    l2: Text,
)
    requires
        op is Eq || op is Ne,
    ensures
        meaning::compared(q, op, a, ta, at, b, tb, bt, l1) == meaning::compared(
            q,
            op,
            a,
            ta,
            at,
            b,
            tb,
            bt,
            l2,
        ),
{
    reveal(meaning::compared);
}

/// What `meaning` asks of two values, and of the same two the other way round.
pub(super) proof fn lemma_compared_turned(
    q: Asked,
    op: Compare,
    a: Value,
    ta: Ty,
    at: Option<Text>,
    b: Value,
    tb: Ty,
    bt: Option<Text>,
    l1: Text,
    l2: Text,
)
    requires
        meaning::boxed(q, meaning::sign_of(meaning::turned(op)), seq![b, a]) == meaning::boxed(
            q,
            meaning::sign_of(op),
            seq![a, b],
        ),
        !(op is Eq || op is Ne) && meaning::order_by_mapping(a, ta, at, b, tb, bt) ==> second(
            q.env,
            l1,
        ) == second(q.env, l2),
    ensures
        meaning::compared(q, meaning::turned(op), b, tb, bt, a, ta, at, l2) == meaning::compared(
            q,
            op,
            a,
            ta,
            at,
            b,
            tb,
            bt,
            l1,
        ),
{
    reveal(meaning::compared);
    match (at, bt) {
        (None, Some(s)) => {
            lemma_meet_turned(q, op, a, meaning::beside_unknown(a, s));
            lemma_meet_turned(q, op, a, meaning::converted(ta, b));
            lemma_meet_turned(q, op, a, b);
        },
        (Some(s), None) => {
            lemma_meet_turned(q, op, meaning::beside_unknown(b, s), b);
            lemma_meet_turned(q, op, meaning::converted(tb, a), b);
            lemma_meet_turned(q, op, a, b);
        },
        _ => {
            lemma_meet_turned(q, op, a, b);
        },
    }
}

// What the lowering of an equality says ---------------------------------------------
/// `meaning`'s question of a comparison that is nothing of letter case.
#[verifier::spinoff_prover]
proof fn lemma_comparison_generic(q: Asked, op: Compare, left: Expr, right: Expr)
    requires
        !casing_branch(q, op, left, right),
    ensures
        meaning::comparison(
            q,
            op,
            left,
            right,
            meaning::value(q, left),
            meaning::value(q, right),
            meaning::uncased(q, left),
            meaning::uncased(q, right),
        ) == generic(q, op, left, right),
{
    reveal(meaning::comparison);
}

/// Of a comparison that is no test of a casing, no rule works on it.
#[verifier::spinoff_prover]
proof fn lemma_one_test_none(q: Asked, e: Expr, op: Compare, left: Expr, right: Expr)
    requires
        compare_of(e, op, left, right),
        !casing_branch(q, op, left, right),
        !bool_quirk(q, op, left, right),
    ensures
        meaning::one_test(q, e) is None,
{
    reveal(meaning::one_test);
}

/// A comparison holds as `meaning` asks it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_holds_generic(q: Asked, e: Expr, op: Compare, left: Expr, right: Expr)
    requires
        compare_of(e, op, left, right),
        !casing_branch(q, op, left, right),
        !bool_quirk(q, op, left, right),
    ensures
        meaning::holds(q, e) == generic(q, op, left, right),
{
    reveal_with_fuel(meaning::value, 2);
    lemma_comparison_generic(q, op, left, right);
    meaning::lemma_truth_of_value(generic(q, op, left, right));
    assert(meaning::value(q, e) == meaning::as_value(generic(q, op, left, right)));
}

/// `NOT` of a comparison is the comparison the other way.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_negation_generic(q: Asked, e: Expr, op: Compare, left: Expr, right: Expr)
    requires
        compare_of(e, op, left, right),
        !casing_branch(q, op, left, right),
        !bool_quirk(q, op, left, right),
        !meaning::lone_in(e),
    ensures
        meaning::negation_truth(q, e) == not(generic(q, op, left, right)),
{
    lemma_one_test_none(q, e, op, left, right);
    lemma_holds_generic(q, e, op, left, right);
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    let (ta, tb) = (meaning::type_of(q.cols, left), meaning::type_of(q.cols, right));
    let (at, bt) = (meaning::text_literal(left), meaning::text_literal(right));
    let l = meaning::order_id(q, left, right);
    lemma_compared_ne(q, a, ta, at, b, tb, bt, l);
    lemma_not_twice(meaning::compared(q, Compare::Eq, a, ta, at, b, tb, bt, l));
    match op {
        Compare::Eq => {
            lemma_comparison_generic(q, Compare::Ne, left, right);
        },
        Compare::Ne => {
            lemma_comparison_generic(q, Compare::Eq, left, right);
        },
        _ => {},
    }
}

/// What `meaning` says of a comparison, where it is nothing of letter case.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_said_generic(
    q: Asked,
    e: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    stands: Stands,
)
    requires
        compare_of(e, op, left, right),
        !casing_branch(q, op, left, right),
        !bool_quirk(q, op, left, right),
        !meaning::lone_in(e),
    ensures
        said_of(q, e, stands) == generic(q, op, left, right),
{
    lemma_holds_generic(q, e, op, left, right);
    lemma_negation_generic(q, e, op, left, right);
    if meaning::cased_test(e) is Some {
        lemma_cased_test_is_branch(q, e, op, left, right);
    }
    lemma_not_twice(generic(q, op, left, right));
    assert(meaning::filtered(q, e) == meaning::holds(q, e));
}

/// What `meaning` says of one of several comparisons of a casing for a text: the
/// engine computes the casing.
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub(super) proof fn lemma_said_computed(
    q: Asked,
    e: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    stands: Stands,
)
    requires
        compare_of(e, op, left, right),
        stands.several && !stands.under_not,
        meaning::cased_test(e) is Some,
    ensures
        said_of(q, e, stands) == generic(q, op, left, right),
{
    lemma_cased_test_is_branch(q, e, op, left, right);
    reveal(meaning::computed_equals);
}

/// What the engine is asked of two sides is asked either way round, and the
/// question of an equality is the same of a side and of the other.
pub(super) proof fn lemma_asks_alike(ta: Ty, at: Option<Text>, tb: Ty, bt: Option<Text>)
    ensures
        meaning::asks_outright(ta, at, tb, bt) == meaning::asks_outright(tb, bt, ta, at),
{
}

/// What `equal` says of a value beside another is what `meaning` asks of the two.
pub(super) proof fn lemma_equal_truth_is(
    q: Asked,
    first: Val,
    second: Val,
    va: Value,
    vb: Value,
    l: Text,
)
    ensures
        equal_truth(q, first, seq![second], va, seq![vb]) == meaning::compared(
            q,
            Compare::Eq,
            va,
            first.ty,
            text_of(first),
            vb,
            second.ty,
            text_of(second),
            l,
        ),
{
    let values = seq![second];
    reveal(meaning::compared);
    assert(outright(first, values) == meaning::asks_outright(
        first.ty,
        text_of(first),
        second.ty,
        text_of(second),
    )) by {
        if meaning::asks_outright(first.ty, text_of(first), second.ty, text_of(second)) {
            assert(meaning::asks_outright(
                first.ty,
                text_of(first),
                values[0].ty,
                text_of(values[0]),
            ));
        }
    }
    if !outright(first, values) {
        let f = super::compared_proof::each_compared(q, first, values, va, seq![vb]);
        let each = Seq::new(values.len(), f);
        assert(each =~= seq![f(0)]);
        lemma_any_one(f(0));
        lemma_compared_left_free(
            q,
            Compare::Eq,
            va,
            first.ty,
            text_of(first),
            vb,
            second.ty,
            text_of(second),
            "esql:mapping"@,
            l,
        );
    } else {
        assert(seq![va] + seq![vb] =~= seq![va, vb]);
    }
}

/// An equality of two sides, the first of them as the lowering has it, is what
/// `meaning` asks of the sides.
pub(super) proof fn lemma_equal_generic(
    q: Asked,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    first: Val,
    second: Val,
    swap: bool,
)
    requires
        op is Eq || op is Ne,
        lv.ty == meaning::type_of(q.cols, left),
        rv.ty == meaning::type_of(q.cols, right),
        text_of(lv) == meaning::text_literal(left),
        text_of(rv) == meaning::text_literal(right),
        first == if swap {
            rv
        } else {
            lv
        },
        second == if swap {
            lv
        } else {
            rv
        },
        meaning::boxed(
            q,
            meaning::sign_of(meaning::turned(op)),
            seq![meaning::value(q, right), meaning::value(q, left)],
        ) == meaning::boxed(
            q,
            meaning::sign_of(op),
            seq![meaning::value(q, left), meaning::value(q, right)],
        ),
    ensures
        meaning::negate_if(
            op is Ne,
            equal_truth(
                q,
                first,
                seq![second],
                if swap {
                    meaning::value(q, right)
                } else {
                    meaning::value(q, left)
                },
                seq![
                    if swap {
                        meaning::value(q, left)
                    } else {
                        meaning::value(q, right)
                    },
                ],
            ),
        ) == generic(q, op, left, right),
{
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    let (ta, tb) = (meaning::type_of(q.cols, left), meaning::type_of(q.cols, right));
    let (at, bt) = (meaning::text_literal(left), meaning::text_literal(right));
    let l = meaning::order_id(q, left, right);
    let m = "esql:mapping"@;
    if op is Ne {
        lemma_compared_ne(q, a, ta, at, b, tb, bt, l);
    }
    lemma_compared_left_free(q, Compare::Eq, a, ta, at, b, tb, bt, l, m);
    if swap {
        lemma_equal_truth_is(q, rv, lv, b, a, m);
        assert(meaning::sign_of(meaning::turned(op)) == "=="@ && meaning::sign_of(op) == "=="@) by {
            reveal_strlit("==");
        }
        lemma_compared_turned(q, Compare::Eq, a, ta, at, b, tb, bt, m, m);
    } else {
        lemma_equal_truth_is(q, lv, rv, a, b, m);
    }
}

/// What `meaning` says of a comparison, wherever it stands: what the lowering
/// of an equality computes, where nothing of letter case is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_said_whole(
    q: Asked,
    e: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    whole: Stands,
)
    requires
        compare_of(e, op, left, right),
        !bool_quirk(q, op, left, right),
        steady_under(q, whole, e),
        (whole.several && !whole.under_not && op is Eq) || !casing_branch(q, op, left, right),
        !meaning::lone_in(e),
    ensures
        said_of(q, e, whole) == generic(q, op, left, right),
{
    reveal(reads_alike);
    if !casing_branch(q, op, left, right) {
        lemma_said_generic(q, e, op, left, right, whole);
    } else if meaning::cased_test(e) is Some {
        lemma_said_computed(q, e, op, left, right, whole);
    } else {
        // The engine computes both texts, which the parent of the comparison says
        // it does where it chooses (`steady_under`).
        assert(meaning::computed_equals(q, e) == meaning::holds(q, e));
        assert(meaning::filtered(q, e) == meaning::holds(q, e));
        reveal(meaning::computed_equals);
        lemma_compared_left_free(
            q,
            op,
            meaning::value(q, left),
            meaning::type_of(q.cols, left),
            meaning::text_literal(left),
            meaning::value(q, right),
            meaning::type_of(q.cols, right),
            meaning::text_literal(right),
            meaning::mapping_id(q, left),
            meaning::mapping_id(q, left),
        );
    }
}

/// What the lowering gives of an operand is worth what `meaning` says of it.
#[verifier::spinoff_prover]
proof fn lemma_side_worth(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_expr(l, r, of, stands),
        !written_only(of),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        plainly(r.term.formal()),
        r.one ==> !(meaning::value(q, of) is List),
{
    hide(covered);
    hide(fits);
    hide(steady);
    hide(typed);
    hide(shaped);
    hide(meaning::value);
    hide(stays_worth);
}

/// The operands of a comparison are held as `meaning` has them, where the
/// condition is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sides_held(
    before: Lower<'_>,
    l1: Lower<'_>,
    l2: Lower<'_>,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    stands: Stands,
    whole: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        compare_of(expr, op, left, right),
        proved(expr),
        keeps(before, l1),
        keeps(l1, l2),
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        gives_expr(l1, lv, left, stands),
        gives_expr(l2, rv, right, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
    ensures
        asked(q, w),
        agrees_compared(q, expr),
        !bool_quirk(q, op, left, right),
        held(w, at, lv, meaning::value(q, left)),
        held(w, at, rv, meaning::value(q, right)),
        shaped(q.cols, lv, left),
        shaped(q.cols, rv, right),
{
    lemma_kept(before, l1, q, w, at);
    lemma_kept(l1, l2, q, w, at);
    reveal_with_fuel(everywhere, 2);
    assert(covered(q, whole.choosing, left));
    assert(covered(q, whole.choosing, right));
    assert(agrees_compared(q, expr));
    reveal(agrees_compared);
    assert(proved(left) && proved(right));
    assert(steady(q, whole, left) && steady(q, whole, right));
    lemma_steady(q, whole, stands, left);
    lemma_steady(q, whole, stands, right);
    lemma_side_worth(l1, lv, left, stands, q, w, at);
    lemma_side_worth(l2, rv, right, stands, q, w, at);
    lemma_side_shape(l1, lv, left, stands, q, w, at);
    lemma_side_shape(l2, rv, right, stands, q, w, at);
}

/// What the lowering knows of an operand is what `meaning` does.
#[verifier::spinoff_prover]
proof fn lemma_side_shape(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_expr(l, r, of, stands),
        !written_only(of),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
    ensures
        shaped(q.cols, r, of),
{
    assert(l.aggs is None);
    assert(q.cols == cols_of(l.env));
    assert(typed(q.cols, of));
}

/// What `equal` takes of the values of two operands, `first` and `second`.
pub(super) proof fn lemma_equal_premise(
    q: Asked,
    e: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    first: Val,
    second: Val,
    swap: bool,
)
    requires
        compare_of(e, op, left, right),
        op is Eq || op is Ne,
        agrees_compared(q, e),
        lv.ty == meaning::type_of(q.cols, left),
        rv.ty == meaning::type_of(q.cols, right),
        text_of(lv) == meaning::text_literal(left),
        text_of(rv) == meaning::text_literal(right),
        first == if swap {
            rv
        } else {
            lv
        },
        second == if swap {
            lv
        } else {
            rv
        },
        text_of(first) is Some ==> text_of(second) is Some,
    ensures
        equal_premise(
            q,
            first,
            seq![second],
            if swap {
                meaning::value(q, right)
            } else {
                meaning::value(q, left)
            },
            seq![
                if swap {
                    meaning::value(q, left)
                } else {
                    meaning::value(q, right)
                },
            ],
        ),
{
    reveal(agrees_compared);
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    let (ta, tb) = (meaning::type_of(q.cols, left), meaning::type_of(q.cols, right));
    let (at, bt) = (meaning::text_literal(left), meaning::text_literal(right));
    lemma_text_value(q, left);
    lemma_text_value(q, right);
    lemma_asks_alike(ta, at, tb, bt);
    let (va, vb) = if swap {
        (b, a)
    } else {
        (a, b)
    };
    assert forall|i: int| 0 <= i < 1 implies agrees_pair(
        first.ty,
        text_of(first),
        va,
        (#[trigger] seq![second][i]).ty,
        text_of(seq![second][i]),
        seq![vb][i],
    ) by {
        assert(seq![second][i] == second);
        assert(seq![vb][i] == vb);
    }
    assert(outright(first, seq![second]) == meaning::asks_outright(
        first.ty,
        text_of(first),
        second.ty,
        text_of(second),
    )) by {
        if meaning::asks_outright(first.ty, text_of(first), second.ty, text_of(second)) {
            assert(meaning::asks_outright(
                first.ty,
                text_of(first),
                seq![second][0].ty,
                text_of(seq![second][0]),
            ));
        }
    }
    assert(seq![va] + seq![vb] =~= seq![va, vb]);
    if swap {
        assert(seq![b, a] =~= seq![va, vb]);
    }
}

/// What `recased` leaves where it gives none: the comparison reads no casing but
/// the one that an `OR` of equalities computes, where the reader names a column
/// in every expression that reads a row.
#[verifier::opaque]
pub(super) open spec fn reads_no_casing(
    op: Compare,
    left: Expr,
    right: Expr,
    several: bool,
    under_not: bool,
) -> bool {
    named_free(left) && named_free(right) ==> (several && !under_not && op is Eq) || !(op is Eq
        || op is Ne) || forall|q: Asked| !casing_branch(q, op, left, right)
}

/// What is left of a comparison that `recased` leaves alone for what it is.
pub(super) proof fn lemma_none_guard(
    op: Compare,
    left: Expr,
    right: Expr,
    several: bool,
    under_not: bool,
)
    requires
        (several && !under_not && op is Eq) || !(op is Eq || op is Ne),
    ensures
        reads_no_casing(op, left, right, several, under_not),
{
    reveal(reads_no_casing);
}

/// Where neither side is read as a casing, the engine reads none in the comparison.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_none_taken(
    op: Compare,
    left: Expr,
    right: Expr,
    several: bool,
    under_not: bool,
)
    requires
        !(meaning::is_casing(left) && (!meaning::is_casing(right) || !right.has_name)),
        !(meaning::is_casing(right) && (!meaning::is_casing(left) || !left.has_name)),
    ensures
        reads_no_casing(op, left, right, several, under_not),
{
    reveal(reads_no_casing);
}

/// Where the side that is read as a casing is beside one that is null or names a
/// column, the engine reads no casing in the comparison.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_none_beside(
    op: Compare,
    casing: Expr,
    beside: Expr,
    left: Expr,
    right: Expr,
    several: bool,
    under_not: bool,
)
    requires
        casing == left && beside == right || casing == right && beside == left,
        meaning::is_casing(casing),
        !meaning::is_casing(beside) || !beside.has_name,
        beside.says is Null || beside.has_name,
    ensures
        reads_no_casing(op, left, right, several, under_not),
{
    reveal(reads_no_casing);
    if named_free(left) && named_free(right) {
        assert forall|q: Asked| !casing_branch(q, op, left, right) by {
            reveal_with_fuel(meaning::value, 1);
        }
    }
}

/// What is read under the casing of a comparison that is proved is proved.
pub(super) proof fn lemma_reads_proved(e: Expr, op: Compare, left: Expr, right: Expr)
    requires
        compare_of(e, op, left, right),
        proved(e),
    ensures
        reads_proved(casing_side(left, right)),
{
    reveal_with_fuel(everywhere, 2);
    let side = casing_side(left, right);
    assert(side == left || side == right);
    assert(proved(side));
    assert forall|x: Expr| #[trigger] reads_under(side, x) && !meaning::is_casing(x) implies proved(
        x,
    ) by {
        assert(everywhere(side, |e: Expr| !waits(e)));
    }
}

/// The operands of a comparison that is proved are proved.
pub(super) proof fn lemma_sides_proved(e: Expr, op: Compare, left: Expr, right: Expr)
    requires
        compare_of(e, op, left, right),
        proved(e),
    ensures
        proved(left),
        proved(right),
{
    reveal_with_fuel(everywhere, 2);
}

/// Whether a text is an IPv4 address: one that std reads so (`ipv4_of`).
pub(super) uninterp spec fn ipv4_text(text: Text) -> bool;

/// Whether the lowering asks of an IPv4 text beside this one also the address that
/// it maps to: a value that may hold addresses is compared with it.
pub(super) open spec fn ipv4_alt(first: Val, second: Val) -> bool {
    (first.ty is Ip || first.ty is Unknown) && (text_of(second) matches Some(s) && ipv4_text(s))
}

/// Whether an address is one of IPv6 that an IPv4 one maps to.
pub(super) open spec fn mapped_address(a: Value) -> bool {
    a matches Value::Ip(true, n) && 0xffff_0000_0000 <= n <= 0xffff_ffff_ffff
}

/// Whether a value of the lowering is the mapped address `a`, wherever it stands.
pub(super) open spec fn maps_to(of: Val, a: Value) -> bool {
    &&& mapped_address(a)
    &&& forall|w: World, at: Scope| #[trigger] held(w, at, of, a)
}

/// Whether the others that `equal` is given are an IPv4 text beside an address or a
/// value of no known type, and then the mapped address of it.
pub(super) open spec fn also_mapped(of: Val, values: Seq<Val>) -> bool {
    &&& values.len() == 2
    &&& of.ty is Ip || of.ty is Unknown
    &&& text_of(of) is None
    &&& text_of(values[0]) matches Some(s) && !meaning::finer(s)
    &&& text_of(values[1]) is None && !(values[1].ty is Vector)
    &&& exists|a: Value| #[trigger] maps_to(values[1], a)
}

/// What `equal` and `negated_if` made of two operands: `r_eq` is the equality of
/// the first beside the second, as `equal` gives it, and `r` is that or its
/// `not`.
#[verifier::opaque]
pub(super) open spec fn equal_made(
    lv: Val,
    rv: Val,
    op: Compare,
    r: Predicate,
    r_eq: Predicate,
    swap: bool,
    first: Val,
    second: Val,
) -> bool {
    &&& first == if swap {
        rv
    } else {
        lv
    }
    &&& second == if swap {
        lv
    } else {
        rv
    }
    &&& text_of(first) is Some ==> text_of(
        second,
    ) is Some
    // What is asked of a text beside its mapped address too takes these of the two.
    &&& (ipv4_alt(first, second) ==> text_of(first) is None && !meaning::finer(text_of(second)->0))
        ==> forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
        #![trigger stays_truth(w, r_eq, at, equal_truth(q, first, seq![second], v, vs))]
        asked(q, w) && held(w, at, first, v) && held_each(w, at, seq![second], vs) && equal_premise(
            q,
            first,
            seq![second],
            v,
            vs,
        ) ==> stays_truth(w, r_eq, at, equal_truth(q, first, seq![second], v, vs))
    &&& forall|w: World, at: Scope, t: Truth| #[trigger]
        stays_truth(w, r_eq, at, t) ==> stays_truth(w, r, at, meaning::negate_if(op is Ne, t))
}

/// Whether some equality of the two operands, either way round, is what `r` is.
pub(super) open spec fn finished(lv: Val, rv: Val, op: Compare, r: Predicate) -> bool {
    exists|r_eq: Predicate, swap: bool, first: Val, second: Val| #[trigger]
        equal_made(lv, rv, op, r, r_eq, swap, first, second)
}

/// An equality of two operands is what `meaning` says of the comparison.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truth_equal(
    before: Lower<'_>,
    l1: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    stands: Stands,
    whole: Stands,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        proved(expr),
        keeps(before, l1),
        keeps(l1, l2),
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        gives_expr(l1, lv, left, stands),
        gives_expr(l2, rv, right, stands),
        finished(lv, rv, op, r),
        reads_no_casing(op, left, right, whole.several, whole.under_not),
    ensures
        truth_of(before, r, expr, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        lemma_truth_equal_at(
            before,
            l1,
            l2,
            r,
            expr,
            op,
            left,
            right,
            lv,
            rv,
            stands,
            whole,
            q,
            w,
            at,
        );
    }
}

/// [`lemma_truth_equal`] where the condition is asked.
#[verifier::spinoff_prover]
proof fn lemma_truth_equal_at(
    before: Lower<'_>,
    l1: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    stands: Stands,
    whole: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        proved(expr),
        keeps(before, l1),
        keeps(l1, l2),
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        gives_expr(l1, lv, left, stands),
        gives_expr(l2, rv, right, stands),
        finished(lv, rv, op, r),
        reads_no_casing(op, left, right, whole.several, whole.under_not),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
    ensures
        stays_truth(w, r, at, said_of(q, expr, whole)),
{
    super::condition_proof::lemma_no_lone(expr);
    lemma_sides_held(before, l1, l2, expr, op, left, right, lv, rv, stands, whole, q, w, at);
    reveal(reads_no_casing);
    reveal(equal_made);
    reveal(agrees_compared);
    lemma_text_value(q, left);
    lemma_text_value(q, right);
    let (r_eq, swap, first, second) = choose|r_eq: Predicate, swap: bool, first: Val, second: Val|
     #[trigger]
        equal_made(lv, rv, op, r, r_eq, swap, first, second);
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    let (va, vb) = if swap {
        (b, a)
    } else {
        (a, b)
    };
    lemma_equal_premise(q, expr, op, left, right, lv, rv, first, second, swap);
    assert(ipv4_alt(first, second) ==> text_of(first) is None && !meaning::finer(
        text_of(second)->0,
    ));
    assert(asked(q, w));
    assert(held(w, at, lv, a));
    assert(held(w, at, rv, b));
    assert(held_each(w, at, seq![second], seq![vb]));
    assert(held(w, at, first, va));
    lemma_equal_generic(q, op, left, right, lv, rv, first, second, swap);
    let said = equal_truth(q, first, seq![second], va, seq![vb]);
    assert(stays_truth(w, r_eq, at, said));
    assert(stays_truth(w, r, at, meaning::negate_if(op is Ne, said)));
    lemma_said_whole(q, expr, op, left, right, whole);
}

} // verus!
