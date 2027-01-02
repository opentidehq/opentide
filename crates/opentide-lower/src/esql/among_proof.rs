//! The proofs of `IN`: of tuples, which the engine is asked, and of values,
//! which are compared as `==` compares them.
//!
//! Only ghost code: a normal build has none of it.

#[cfg(verus_keep_ghost)]
use crate::form::{Argument, Boxed};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, asks, gives, lemma_asks_worth, worth};
#[cfg(verus_keep_ghost)]
use crate::told::{argument_gives, lemma_box_gives};
#[cfg(verus_keep_ghost)]
use crate::words::{Depends, OnFailure, Repeats};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Compare, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cased_proof::{
    agrees_cased, cased_said, casing_of, casing_side, reads_proved, reads_under, takes_casing,
};
#[cfg(verus_keep_ghost)]
use super::compared_proof::{
    agrees_pair, asked, each_compared, equal_premise, equal_truth, held, held_each, lemma_any_one,
    lemma_text_value, outright,
};
#[cfg(verus_keep_ghost)]
use super::condition_proof::{
    lemma_given_worth, lemma_proved_in, lemma_stays_not, lemma_stays_truth_of, lemma_steady,
};
#[cfg(verus_keep_ghost)]
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::expr::Stands;
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_same_state;
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, cased_texts, cols_of, covered, everywhere, fits, gives_each, gives_expr, keeps,
    proved, said_of, shaped, steady, steady_under, takes_row, text_of, truth_of, typed,
    written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};

verus! {

// What the lowering is told ---------------------------------------------------------
/// Whether the operands of an `IN` are proved. An `IN` of a query is not: it
/// waits for the whole query (S6).
pub(super) open spec fn operands_proved(of: Expr) -> bool {
    match of.says {
        Says::In(x, _, values) => proved(*x) && all_proved(values@),
        Says::InTuples(operands, _) => all_proved(operands@),
        Says::InQuery(x, _, _) => proved(*x),
        _ => false,
    }
}

/// What the stands of an `IN` are. Of the `IN` of values, `several` is told of
/// one that says one text of a casing and is not under a `NOT`: that is what
/// `AND` and `OR` give a part that shares its operand ([`meaning::one_of_several`]).
/// Of another, `meaning` says what is computed (`computed_equals`), and it
/// differs from what the lowering gives. An `IN` with no casing ([`plain_in`]) is the
/// same wherever it stands, and one of texts that differ is never one of several
/// (`steady_under`).
pub(super) open spec fn among_stands(of: Expr, stands: Stands) -> bool {
    of.says is InTuples || of.says is InQuery || computed_in(of) || (stands.several ==> {
        &&& of.says matches Says::In(_, negated, values) && !negated && values@.len() == 1
        &&& meaning::cased_test(of) is Some
        &&& !stands.under_not
    })
}

/// Whether an expression is an `IN` with no casing on either side.
pub(super) open spec fn plain_in(of: Expr) -> bool {
    of.says matches Says::In(x, _, values) && !meaning::is_casing(*x) && forall|i: int|
        0 <= i < values@.len() ==> !meaning::is_casing(#[trigger] values@[i])
}

/// Whether an `IN` of values is compared value by value as it is written: no side is a casing, or
/// its texts differ ([`cased_texts`]).
pub(super) open spec fn computed_in(of: Expr) -> bool {
    plain_in(of) || cased_texts(of)
}

/// Whether an expression is an operand of an `IN`: what stands before it, one of
/// its values.
pub(super) open spec fn operand_of(of: Expr, part: Expr) -> bool {
    match of.says {
        Says::In(x, _, values) => part == *x || exists|i: int|
            0 <= i < values@.len() && #[trigger] values@[i] == part,
        Says::InTuples(operands, _) => exists|i: int|
            0 <= i < operands@.len() && #[trigger] operands@[i] == part,
        _ => false,
    }
}

// What `meaning` says of an `IN` ------------------------------------------------------
/// The values of the values of an `IN`.
pub(super) open spec fn in_each(q: Asked, values: Seq<Expr>) -> Seq<Value> {
    Seq::new(values.len(), |i: int| meaning::value(q, values[i]))
}

/// What the value of `x` says of an `IN` of these values: the engine says how
/// they compare where it is asked, and else the value is compared with each.
pub(super) open spec fn in_plain(q: Asked, x: Expr, values: Seq<Expr>) -> Truth {
    let v = meaning::value(q, x);
    let each = in_each(q, values);
    if exists|i: int|
        0 <= i < values.len() && meaning::asks_outright(
            meaning::type_of(q.cols, x),
            meaning::text_literal(x),
            meaning::type_of(q.cols, #[trigger] values[i]),
            meaning::text_literal(values[i]),
        ) {
        meaning::as_truth(meaning::boxed(q, "=="@, seq![v] + each))
    } else {
        meaning::among(
            Seq::new(
                values.len(),
                |i: int|
                    meaning::compared(
                        q,
                        Compare::Eq,
                        v,
                        meaning::type_of(q.cols, x),
                        meaning::text_literal(x),
                        each[i],
                        meaning::type_of(q.cols, values[i]),
                        meaning::text_literal(values[i]),
                        meaning::mapping_id(q, x),
                    ),
            ),
        )
    }
}

/// What an `IN` of values says, with the engine comparing as `==` does.
pub(super) open spec fn in_truth(q: Asked, of: Expr) -> Truth {
    match of.says {
        Says::In(x, negated, values) => meaning::negate_if(negated, in_plain(q, *x, values@)),
        _ => Truth::Unknown,
    }
}

/// Whether `meaning` reads an `IN` of one value as a comparison of a casing with
/// a text, which the engine does not compute.
pub(super) open spec fn casing_branch(q: Asked, x: Expr, v: Expr) -> bool {
    (meaning::is_casing(x) && meaning::row_free(v) && meaning::value(q, v) is Str) || (
    meaning::is_casing(v) && meaning::row_free(x) && meaning::value(q, x) is Str)
}

/// Whether an `IN` says one text of a casing, which [`Lower::one_of`] gives to
/// `equal_in_case`, unless it is one of several parts.
pub(super) open spec fn casing_text(of: Expr) -> bool {
    of.says matches Says::In(x, _, values) && values@.len() == 1 && meaning::is_casing(*x)
        && meaning::text_literal(values@[0]) is Some
}

/// Whether the lowering takes the left of an `IN` of one value for the casing
/// that the engine compares: as `recased` takes a side of `==`.
pub(super) open spec fn in_left_casing(x: Expr, v: Expr) -> bool {
    meaning::is_casing(x) && (!meaning::is_casing(v) || !v.has_name)
}

/// The same of the value, where the left is not taken.
pub(super) open spec fn in_right_casing(x: Expr, v: Expr) -> bool {
    !in_left_casing(x, v) && meaning::is_casing(v) && (!meaning::is_casing(x) || !x.has_name)
}

/// The side of an `IN` of one value that the lowering takes for the casing.
pub(super) open spec fn in_casing_side(x: Expr, v: Expr) -> Expr {
    if in_left_casing(x, v) {
        x
    } else {
        v
    }
}

/// The side beside it.
pub(super) open spec fn in_beside(x: Expr, v: Expr) -> Expr {
    if in_left_casing(x, v) {
        v
    } else {
        x
    }
}

/// Whether the lowering takes a side of an `IN` of one value for a casing.
pub(super) open spec fn in_casing_read(of: Expr) -> bool {
    of.says matches Says::In(x, _, values) && values@.len() == 1 && (in_left_casing(*x, values@[0])
        || in_right_casing(*x, values@[0]))
}

/// Whether the lowering gives an `IN` to the comparison of a casing: a side is
/// one, and what stands beside it is a text, or a part that names no column,
/// which the engine is asked of. It is not one of several parts.
pub(super) open spec fn in_handled(of: Expr, stands: Stands) -> bool {
    !stands.several && in_casing_read(of) && match of.says {
        Says::In(x, _, values) => {
            let beside = in_beside(*x, values@[0]);
            meaning::text_literal(beside) is Some || (!(beside.says is Null) && !beside.has_name)
        },
        _ => false,
    }
}

/// The text of the condition `NOT (…)` over a part, which the engine is asked
/// where an `IN` stands right under a `NOT`.
pub(super) open spec fn not_asked_text(src: Text) -> Text {
    "NOT ("@ + src.push(')')
}

/// What the engine answers to `NOT (…)` over an `IN`, as it is asked of the row.
pub(super) open spec fn not_ask(q: Asked, of: Expr) -> Value {
    meaning::boxed(
        q,
        not_asked_text(meaning::source_at(q.text, of.at)),
        seq![Value::Map(visible(q.row))],
    )
}

/// Whether an `IN` of one value takes a part for the engine's comparison of a
/// casing beside a text, and what stands under that casing is proved. An `IN` of a casing
/// waits ([`super::fits::waits`]): this is what its comparison needs of it alone.
pub(super) open spec fn casing_reads_proved(of: Expr) -> bool {
    in_casing_read(of) ==> match of.says {
        Says::In(x, _, values) => reads_proved(in_casing_side(*x, values@[0])),
        _ => true,
    }
}

/// Whether an `IN` of one value is a casing beside what is no text, which the
/// engine is asked of as it is written.
pub(super) open spec fn in_box(of: Expr) -> bool {
    in_casing_read(of) && match of.says {
        Says::In(x, _, values) => meaning::text_literal(in_beside(*x, values@[0])) is None,
        _ => false,
    }
}

/// Whether a condition is one test of a casing for a text, `==`, `!=` or an `IN` or `NOT IN` of
/// one value, and what stands under the casing is proved. Such a test waits as a part of another
/// condition ([`super::fits::waits`]), since the engine joins it to what stands beside it. What
/// it says where it is the whole condition of a `WHERE`, or all that a `NOT` stands over, is
/// proved ([`tests_casing`]).
pub(super) open spec fn one_casing(of: Expr) -> bool {
    match of.says {
        Says::Compare(op, left, right) => takes_casing(op, *left, *right) && reads_proved(
            casing_side(*left, *right),
        ),
        Says::In(x, _, values) => in_casing_read(of) && casing_reads_proved(of)
            && meaning::text_literal(in_beside(*x, values@[0])) is Some,
        _ => false,
    }
}

/// Whether a condition is a test of a casing ([`one_casing`]), or `NOT` of one:
/// `WHERE TO_LOWER(s) == "a"`, `WHERE NOT TO_UPPER(s) IN ("A")`.
pub(super) open spec fn tests_casing(of: Expr) -> bool {
    one_casing(of) || (of.says matches Says::Not(x) && one_casing(*x))
}

/// What `one_of` needs of an `IN` for its predicate to be what `meaning` says: of
/// one that the lowering gives to a casing (`in_handled`), what the casing reads
/// is proved, and of any other that its operands are, none of them a casing but of texts that
/// differ.
pub(super) open spec fn reads_proved_in(of: Expr, stands: Stands) -> bool {
    if in_handled(of, stands) {
        casing_reads_proved(of)
    } else {
        operands_proved(of) && (of.says is In ==> computed_in(of))
    }
}

/// What the lowering takes of an `IN`, and of the engine.
///
/// - Neither `*` nor a map of options stands in it, and its list is not empty: Elasticsearch
///   refuses those.
/// - Of a list of two values or more, none is a list of several: Elasticsearch 9.5.6 leaves
///   such a value out of the comparison, unless every one is so, and the lowering takes the
///   comparison with it for null
///   ([#5738](https://github.com/opentidehq/opentide/issues/5738)). `NOT ("a" IN (s, t))`
///   keeps a row where `s` is `["b", "c"]` and `t` is `"d"`.
/// - No value of the list is null on every row. Under a `NOT`, compared with a condition and
///   as `NOT IN` the engine takes such an `IN` for null, also where another value is the one
///   asked for (#5738).
/// - Each value is read as `==` reads it ([`agrees_pair`]), and the engine says
///   how they compare with a boolean or a null, and that a null compares as null.
/// - An expression that names a column reads the row (`has_name`).
/// - A casing beside a text is as `agrees_cased` says, on either side. Beside
///   what is no text of the query and names no column
///   (`TO_LOWER(s) IN (CONCAT("", "k"))`), the engine is asked the `IN` as the
///   query writes it, and it answers as `meaning` does. Right under a `NOT` it is
///   asked `NOT (…)` over the `IN` (`not_ask`) and answers what `negation_truth`
///   says: it is not the `not` of its answer to the `IN`, since `NOT
///   TO_LOWER(s) IN (CONCAT("", "K"))` drops a row without `s`, where the `IN`
///   alone is false there too.
/// - Of tuples, `*` and a map are refused as well. Elasticsearch 9.5.6 refuses
///   every tuple `IN`, `(a, b) IN ((1, 2))` and `(a, b) IN (FROM …)` alike
///   (`no viable alternative at input '(a,'`), so what the lowering asks of them
///   is never answered and the proof of `InTuples` claims nothing of the vendor.
#[verifier::opaque]
pub(super) open spec fn agrees_among(q: Asked, of: Expr) -> bool {
    &&& of.says matches Says::In(x, _, values) ==> {
        &&& values@.len() > 0
        &&& !written_only(*x)
        &&& forall|i: int| 0 <= i < values@.len() ==> !written_only(#[trigger] values@[i])
        &&& !super::fits::lists_null(q, of)
        &&& forall|i: int|
            0 <= i < values@.len() ==> values@.len() > 1 ==> !(one(
                meaning::value(q, #[trigger] values@[i]),
            ) is List)
        &&& forall|i: int|
            0 <= i < values@.len() ==> agrees_pair(
                meaning::type_of(q.cols, *x),
                meaning::text_literal(*x),
                meaning::value(q, *x),
                meaning::type_of(q.cols, #[trigger] values@[i]),
                meaning::text_literal(values@[i]),
                meaning::value(q, values@[i]),
            )
        &&& (exists|i: int|
            0 <= i < values@.len() && meaning::asks_outright(
                meaning::type_of(q.cols, *x),
                meaning::text_literal(*x),
                meaning::type_of(q.cols, #[trigger] values@[i]),
                meaning::text_literal(values@[i]),
            )) ==> one(
            meaning::boxed(q, "=="@, seq![meaning::value(q, *x)] + in_each(q, values@)),
        ) is Bool || one(
            meaning::boxed(q, "=="@, seq![meaning::value(q, *x)] + in_each(q, values@)),
        ) is Missing
        &&& meaning::value(q, *x) is Missing ==> meaning::as_truth(
            meaning::boxed(q, "=="@, seq![meaning::value(q, *x)] + in_each(q, values@)),
        ) == Truth::Unknown
        &&& x.has_name ==> !meaning::row_free(*x)
        &&& forall|i: int|
            0 <= i < values@.len() ==> ((#[trigger] values@[i]).has_name ==> !meaning::row_free(
                values@[i],
            ))
        &&& in_casing_read(of) ==> {
            let casing = in_casing_side(*x, values@[0]);
            let beside = in_beside(*x, values@[0]);
            &&& meaning::text_literal(beside) matches Some(s) ==> agrees_cased(
                q,
                casing,
                meaning::uncased(q, casing),
                s,
                casing_of(casing, true),
            )
            &&& meaning::text_literal(beside) is None && !(beside.says is Null) && !beside.has_name
                ==> {
                &&& takes_row(of)
                &&& meaning::as_truth(meaning::opaque(q, of)) == meaning::holds(q, of)
                &&& meaning::as_truth(not_ask(q, of)) == meaning::negation_truth(q, of)
            }
        }
    }
    &&& of.says matches Says::InTuples(operands, _) ==> forall|i: int|
        0 <= i < operands@.len() ==> !written_only(#[trigger] operands@[i])
}

// What stands under an `IN` ------------------------------------------------------------
/// What is covered of an `IN` is covered of what stands in it.
pub(super) proof fn lemma_covered_operand(q: Asked, choosing: bool, of: Expr, part: Expr)
    requires
        covered(q, choosing, of),
        operand_of(of, part),
    ensures
        covered(q, choosing, part),
{
    reveal_with_fuel(everywhere, 2);
    match of.says {
        Says::In(x, _, values) => {
            if part != *x {
                let i = choose|i: int| 0 <= i < values@.len() && values@[i] == part;
                assert(values@[i] == part);
            }
        },
        Says::InTuples(operands, _) => {
            let i = choose|i: int| 0 <= i < operands@.len() && operands@[i] == part;
            assert(operands@[i] == part);
        },
        _ => {},
    }
}

/// What is steady under an `IN` is steady in what stands in it.
pub(super) proof fn lemma_steady_operand(q: Asked, stands: Stands, of: Expr, part: Expr)
    requires
        steady_under(q, stands, of),
        operand_of(of, part),
    ensures
        steady(q, stands, part),
{
    match of.says {
        Says::In(x, _, values) => {
            if part != *x {
                let i = choose|i: int| 0 <= i < values@.len() && values@[i] == part;
                assert(values@[i] == part);
            }
        },
        Says::InTuples(operands, _) => {
            let i = choose|i: int| 0 <= i < operands@.len() && operands@[i] == part;
            assert(operands@[i] == part);
        },
        _ => {},
    }
}

/// An `IN` with no part that waits has operands that are proved, and its stands
/// are what this proof takes.
pub(super) proof fn lemma_proved_among(of: Expr, stands: Stands)
    requires
        proved(of),
        of.says is In || of.says is InQuery || of.says is InTuples,
    ensures
        operands_proved(of),
        reads_proved_in(of, stands),
        among_stands(of, stands),
{
    reveal_with_fuel(everywhere, 2);
    if let Says::In(x, _, values) = of.says {
        lemma_proved_in(of);
        assert forall|i: int| 0 <= i < values@.len() implies !meaning::is_casing(
            #[trigger] values@[i],
        ) by {
            assert(proved(values@[i]));
        }
    }
    if let Says::InTuples(operands, _) = of.says {
        assert forall|i: int| 0 <= i < operands@.len() implies proved(#[trigger] operands@[i]) by {
            assert(everywhere(operands@[i], |e: Expr| !super::fits::waits(e)));
        }
    }
}

// An `IN` of tuples -----------------------------------------------------------------------
/// What the engine answers, of the values that stand before an `IN` of tuples.
pub(super) proof fn lemma_box_worth(
    w: World,
    at: Scope,
    boxed: Term,
    name: Text,
    args: Seq<Term>,
    vs: Seq<Value>,
)
    requires
        admits(w.module, w.env),
        args.len() == vs.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] args[i]).formal()) && stays_worth(
                w,
                args[i],
                at,
                vs[i],
            ),
        forall|x: means::Term| #[trigger]
            crate::made::says_term(boxed.formal(), x) ==> asks(x, name, args),
    ensures
        stays_worth(w, boxed, at, answer(w.env, name, vs)),
{
    assert forall|here: Scope| #[trigger] crate::told::filled::elsewhere(here, at) implies worth(
        w,
        boxed,
        here,
        answer(w.env, name, vs),
    ) by {
        assert forall|x: means::Term| #[trigger]
            crate::made::says_term(boxed.formal(), x) implies gives(
            w,
            x,
            here,
            answer(w.env, name, vs),
        ) by {
            assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] args[i]).formal())
                && worth(w, args[i], here, vs[i]) by {
                assert(stays_worth(w, args[i], at, vs[i]));
            }
            lemma_asks_worth(w, x, name, args, here, vs);
        }
    }
}

/// What an `IN` of tuples says, wherever it stands: what the engine answers of
/// the values before it, `NOT` or not.
pub(super) proof fn lemma_said_tuples(q: Asked, of: Expr, stands: Stands)
    requires
        of.says is InTuples,
    ensures
        said_of(q, of, stands) == in_tuples(q, of),
{
    reveal_with_fuel(meaning::value, 1);
    reveal(meaning::one_test);
    let (operands, negated) = match of.says {
        Says::InTuples(operands, negated) => (operands, negated),
        _ => arbitrary(),
    };
    let n = operands@.len() as nat;
    meaning::lemma_values_to(q, of, n);
    let each = meaning::values_to(q, of, n);
    assert(each =~= Seq::new(operands@.len(), |i: int| meaning::value(q, operands@[i])));
    let t = in_tuples(q, of);
    meaning::lemma_truth_of_value(t);
    assert(meaning::holds(q, of) == t);
    assert(not(not(t)) == t);
}

/// What the engine answers of the values before an `IN` of tuples, as a truth
/// value, with the `NOT` of the `IN`.
pub(super) open spec fn in_tuples(q: Asked, of: Expr) -> Truth {
    match of.says {
        Says::InTuples(operands, negated) => meaning::negate_if(
            negated,
            meaning::as_truth(
                meaning::boxed(
                    q,
                    "IN"@,
                    Seq::new(operands@.len(), |i: int| meaning::value(q, operands@[i])),
                ),
            ),
        ),
        _ => Truth::Unknown,
    }
}

/// `IN` of tuples says what the engine answers, wherever it stands.
pub(super) proof fn lemma_truth_tupled(
    before: Lower<'_>,
    vals: Seq<Val>,
    written: Seq<Term>,
    boxed: Term,
    made: Predicate,
    r: Predicate,
    expr: Expr,
    operands: Seq<Expr>,
    negated: bool,
    under_not: bool,
    stands: Stands,
)
    requires
        expr.says matches Says::InTuples(ops, n) && ops@ == operands && n == negated,
        all_proved(operands),
        gives_each(before, vals, operands, stands),
        written == vals.map_values(|x: Val| x.term),
        forall|x: means::Term| #[trigger]
            crate::made::says_term(boxed.formal(), x) ==> asks(x, "IN"@, written),
        forall|p: means::Predicate| #[trigger]
            crate::made::says(made.formal(), p) ==> (p matches means::Predicate::Truth(x)
                && crate::made::says_term(boxed.formal(), x)),
        forall|w: World, at: Scope, t: Truth|
            #![trigger stays_truth(w, r, at, meaning::negate_if(negated, t))]
            stays_truth(w, made, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
    ensures
        truth_of(before, r, expr, Stands { under_not, ..stands }),
{
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        let n = operands.len();
        let vs = Seq::new(n, |i: int| meaning::value(q, operands[i]));
        assert(agrees_among(q, expr)) by {
            reveal_with_fuel(everywhere, 2);
        }
        reveal(agrees_among);
        assert forall|i: int| 0 <= i < n implies plainly((#[trigger] written[i]).formal())
            && stays_worth(w, written[i], at, vs[i]) by {
            assert(operand_of(expr, operands[i]));
            lemma_covered_operand(q, whole.choosing, expr, operands[i]);
            lemma_steady_operand(q, whole, expr, operands[i]);
            lemma_steady(q, whole, stands, operands[i]);
            assert(vals[i].term == written[i]);
            assert(!written_only(operands[i]));
            lemma_given_worth(before, vals[i], operands[i], stands, q, w, at);
        }
        lemma_box_worth(w, at, boxed, "IN"@, written, vs);
        let b = answer(w.env, "IN"@, vs);
        lemma_stays_truth_of(w, made, boxed, at, b);
        assert(meaning::boxed(q, "IN"@, vs) == b);
        lemma_said_tuples(q, expr, whole);
    }
}

// An `IN` of values ------------------------------------------------------------------------
/// The values of the values of an `IN` are those `in_each` lists.
proof fn lemma_in_each(q: Asked, of: Expr, values: Seq<Expr>)
    requires
        of.says matches Says::In(_, _, vs) && vs@ == values,
    ensures
        meaning::values_to(q, of, values.len() as nat) =~= in_each(q, values),
{
    let n = values.len() as nat;
    meaning::lemma_values_to(q, of, n);
    assert forall|i: int| 0 <= i < n implies meaning::values_to(q, of, n)[i] == #[trigger] in_each(
        q,
        values,
    )[i] by {
        assert(meaning::values_to(q, of, n)[i] == meaning::value_at(q, of, i));
    }
}

/// `==` and `!=` compare as each other does: the one is asked as the other.
proof fn lemma_compared_ne(
    q: Asked,
    a: Value,
    ta: Ty,
    a_text: Option<Text>,
    b: Value,
    tb: Ty,
    b_text: Option<Text>,
    left: Text,
)
    ensures
        meaning::compared(q, Compare::Ne, a, ta, a_text, b, tb, b_text, left) == meaning::compared(
            q,
            Compare::Eq,
            a,
            ta,
            a_text,
            b,
            tb,
            b_text,
            left,
        ),
{
    reveal(meaning::compared);
}

/// Which mapping the left side has is no matter to `==`.
proof fn lemma_compared_left(
    q: Asked,
    a: Value,
    ta: Ty,
    a_text: Option<Text>,
    b: Value,
    tb: Ty,
    b_text: Option<Text>,
    left: Text,
    other: Text,
)
    ensures
        meaning::compared(q, Compare::Eq, a, ta, a_text, b, tb, b_text, left) == meaning::compared(
            q,
            Compare::Eq,
            a,
            ta,
            a_text,
            b,
            tb,
            b_text,
            other,
        ),
{
    reveal(meaning::compared);
}

/// An `IN` of one value says what that value is compared with.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_plain_lone(q: Asked, x: Expr, v: Expr)
    ensures
        in_plain(q, x, seq![v]) == meaning::compared(
            q,
            Compare::Eq,
            meaning::value(q, x),
            meaning::type_of(q.cols, x),
            meaning::text_literal(x),
            meaning::value(q, v),
            meaning::type_of(q.cols, v),
            meaning::text_literal(v),
            meaning::mapping_id(q, x),
        ),
{
    hide(meaning::is_casing);
    let a = meaning::value(q, x);
    let b = meaning::value(q, v);
    let each = in_each(q, seq![v]);
    assert(each =~= seq![b]);
    let c = meaning::compared(
        q,
        Compare::Eq,
        a,
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        b,
        meaning::type_of(q.cols, v),
        meaning::text_literal(v),
        meaning::mapping_id(q, x),
    );
    if meaning::asks_outright(
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        meaning::type_of(q.cols, v),
        meaning::text_literal(v),
    ) {
        reveal(meaning::compared);
        assert(seq![a] + each =~= seq![a, b]);
    } else {
        assert(!exists|i: int|
            0 <= i < 1 && meaning::asks_outright(
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                meaning::type_of(q.cols, #[trigger] seq![v][i]),
                meaning::text_literal(seq![v][i]),
            )) by {
            assert(seq![v][0] == v);
        }
        let f = |i: int|
            meaning::compared(
                q,
                Compare::Eq,
                a,
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                each[i],
                meaning::type_of(q.cols, seq![v][i]),
                meaning::text_literal(seq![v][i]),
                meaning::mapping_id(q, x),
            );
        assert(Seq::new(1, f) =~= seq![c]) by {
            assert(seq![v][0] == v);
            assert(each[0] == b);
        }
        lemma_any_one(c);
    }
}

/// What an `IN` of one value or of several says, where `meaning` does not read
/// it as a comparison of a casing with a text: the values of its parts say. One
/// text of a casing said twice is open under a `NOT` (`lone_in`), and the lowering
/// asks the engine of it there (`Lower::part`).
#[verifier::spinoff_prover]
proof fn lemma_in_long(q: Asked, of: Expr)
    requires
        !meaning::lone_in(of),
        of.says matches Says::In(_, _, values) && values@.len() != 1,
    ensures
        meaning::holds(q, of) == in_truth(q, of),
        not(meaning::negation_truth(q, of)) == in_truth(q, of),
{
    hide(meaning::is_casing);
    reveal_with_fuel(meaning::value, 1);
    reveal(meaning::in_list);
    reveal(meaning::one_test);
    let (x, negated, values) = match of.says {
        Says::In(x, negated, values) => (*x, negated, values),
        _ => arbitrary(),
    };
    lemma_in_each(q, of, values@);
    let t = in_truth(q, of);
    meaning::lemma_truth_of_value(t);
    assert(meaning::values_to(q, of, values@.len() as nat) == in_each(q, values@));
    assert(meaning::value(q, of) == meaning::as_value(t));
    assert(not(not(t)) == t);
}

/// A lone value that is no casing beside a text is compared as `==` does.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_in_lone(q: Asked, of: Expr)
    requires
        of.says matches Says::In(x, _, values) && values@.len() == 1 && !casing_branch(
            q,
            *x,
            values@[0],
        ),
    ensures
        meaning::holds(q, of) == in_truth(q, of),
        not(meaning::negation_truth(q, of)) == in_truth(q, of),
{
    hide(meaning::is_casing);
    reveal_with_fuel(meaning::value, 1);
    reveal(meaning::comparison);
    reveal(meaning::one_test);
    let (x, negated, values) = match of.says {
        Says::In(x, negated, values) => (*x, negated, values),
        _ => arbitrary(),
    };
    let v = values@[0];
    lemma_plain_lone(q, x, v);
    let c = meaning::compared(
        q,
        Compare::Eq,
        meaning::value(q, x),
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        meaning::value(q, v),
        meaning::type_of(q.cols, v),
        meaning::text_literal(v),
        meaning::mapping_id(q, x),
    );
    lemma_compared_ne(
        q,
        meaning::value(q, x),
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        meaning::value(q, v),
        meaning::type_of(q.cols, v),
        meaning::text_literal(v),
        meaning::mapping_id(q, x),
    );
    lemma_compared_left(
        q,
        meaning::value(q, x),
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        meaning::value(q, v),
        meaning::type_of(q.cols, v),
        meaning::text_literal(v),
        meaning::mapping_id(q, x),
        meaning::order_id(q, x, v),
    );
    lemma_compared_ne(
        q,
        meaning::value(q, x),
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        meaning::value(q, v),
        meaning::type_of(q.cols, v),
        meaning::text_literal(v),
        meaning::order_id(q, x, v),
    );
    let t = in_truth(q, of);
    meaning::lemma_truth_of_value(t);
    assert(values@ =~= seq![v]);
    assert(t == meaning::negate_if(negated, c));
    assert(meaning::value(q, of) == meaning::as_value(t));
    assert(not(not(t)) == t);
}

/// What an `IN` that says one text of a casing holds: the casing as the engine
/// computes it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_in_cased_holds(q: Asked, of: Expr)
    requires
        casing_text(of),
    ensures
        ({
            let (x, negated) = match of.says {
                Says::In(x, negated, _) => (*x, negated),
                _ => arbitrary(),
            };
            let s = match of.says {
                Says::In(_, _, values) => meaning::text_literal(values@[0])->0,
                _ => arbitrary(),
            };
            meaning::holds(q, of) == meaning::cased_equals(q, x, meaning::uncased(q, x), s, negated)
        }),
{
    hide(meaning::is_casing);
    hide(meaning::unchanged);
    hide(meaning::cased_equals);
    reveal_with_fuel(meaning::value, 1);
    reveal(meaning::comparison);
    let (x, negated, values) = match of.says {
        Says::In(x, negated, values) => (*x, negated, values),
        _ => arbitrary(),
    };
    let v = values@[0];
    lemma_text_value(q, v);
    assert(meaning::row_free(v));
    let s = meaning::text_literal(v)->0;
    let t = meaning::cased_equals(q, x, meaning::uncased(q, x), s, negated);
    meaning::lemma_truth_of_value(t);
    assert(meaning::value(q, of) == meaning::as_value(t));
}

/// What a `NOT` over an `IN` that says one text of a casing is: the other
/// comparison of the casing.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_in_cased_negation(q: Asked, of: Expr)
    requires
        casing_text(of),
    ensures
        ({
            let (x, negated) = match of.says {
                Says::In(x, negated, _) => (*x, negated),
                _ => arbitrary(),
            };
            let s = match of.says {
                Says::In(_, _, values) => meaning::text_literal(values@[0])->0,
                _ => arbitrary(),
            };
            meaning::negation_truth(q, of) == meaning::cased_equals(
                q,
                x,
                meaning::uncased(q, x),
                s,
                !negated,
            )
        }),
{
    hide(meaning::is_casing);
    hide(meaning::unchanged);
    let (x, negated, values) = match of.says {
        Says::In(x, negated, values) => (*x, negated, values),
        _ => arbitrary(),
    };
    let v = values@[0];
    lemma_text_value(q, v);
    assert(meaning::row_free(v));
    reveal(meaning::one_test);
    assert(meaning::one_test(q, of) == Some(
        meaning::test_of(
            q,
            x,
            meaning::uncased(q, x),
            meaning::value(q, v),
            if negated {
                1nat
            } else {
                0nat
            },
        ),
    ));
}

/// The part of an `OR` that shares its operand is computed as the `IN` says.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_in_computed(q: Asked, of: Expr)
    requires
        of.says matches Says::In(_, negated, values) && !negated && values@.len() == 1,
    ensures
        meaning::computed_equals(q, of) == in_truth(q, of),
{
    hide(meaning::is_casing);
    reveal(meaning::computed_equals);
    let (x, values) = match of.says {
        Says::In(x, _, values) => (*x, values),
        _ => arbitrary(),
    };
    lemma_plain_lone(q, x, values@[0]);
    assert(values@ =~= seq![values@[0]]);
    assert(in_truth(q, of) == meaning::negate_if(false, in_plain(q, x, values@)));
}

/// Where `meaning` reads an `IN` of one value as the comparison of a casing, the
/// lowering has given it to one (`Lower::in_casing`), or to the engine.
#[verifier::spinoff_prover]
proof fn lemma_branch_handled(q: Asked, of: Expr)
    requires
        agrees_among(q, of),
        of.says matches Says::In(x, _, values) && values@.len() == 1 && casing_branch(
            q,
            *x,
            values@[0],
        ),
    ensures
        in_handled(of, Stands { choosing: false, several: false, under_not: false }),
{
    reveal(agrees_among);
    let (x, values) = match of.says {
        Says::In(x, _, values) => (*x, values),
        _ => arbitrary(),
    };
    let v = values@[0];
    assert(x.has_name ==> !meaning::row_free(x));
    assert(v.has_name ==> !meaning::row_free(v));
    if meaning::is_casing(x) && meaning::row_free(v) && meaning::value(q, v) is Str {
        assert(!v.has_name);
        assert(in_left_casing(x, v));
        assert(!(v.says is Null)) by {
            reveal_with_fuel(meaning::value, 1);
        }
    } else {
        assert(meaning::is_casing(v) && meaning::row_free(x) && meaning::value(q, x) is Str);
        assert(!x.has_name);
        if in_left_casing(x, v) {
            assert(!v.has_name);
            assert(meaning::text_literal(v) is None);
        } else {
            assert(in_right_casing(x, v));
            assert(!(x.says is Null)) by {
                reveal_with_fuel(meaning::value, 1);
            }
        }
    }
}

/// What an `IN` holds, and what a `NOT` over it is, where the lowering computes
/// it.
proof fn lemma_holds_in(q: Asked, of: Expr)
    requires
        agrees_among(q, of),
        of.says is In,
        !meaning::lone_in(of),
        !in_handled(of, Stands { choosing: false, several: false, under_not: false }),
    ensures
        meaning::holds(q, of) == in_truth(q, of),
        not(meaning::negation_truth(q, of)) == in_truth(q, of),
{
    let (x, values) = match of.says {
        Says::In(x, _, values) => (*x, values),
        _ => arbitrary(),
    };
    if values@.len() != 1 {
        lemma_in_long(q, of);
    } else {
        if casing_branch(q, x, values@[0]) {
            lemma_branch_handled(q, of);
        }
        lemma_in_lone(q, of);
    }
}

/// Of an `IN` that is compared value by value, a `NOT` over it is the `not` of what it
/// holds, and it holds null where the value before it is null.
pub(super) proof fn lemma_in_not(q: Asked, of: Expr)
    requires
        computed_in(of),
    ensures
        meaning::negation_truth(q, of) == not(meaning::holds(q, of)),
        meaning::holds(q, of) == in_truth(q, of),
{
    let (x, values) = match of.says {
        Says::In(x, _, values) => (*x, values),
        _ => arbitrary(),
    };
    if values@.len() != 1 {
        lemma_in_long(q, of);
    } else {
        lemma_in_lone(q, of);
    }
}

/// A null is in no list: `null IN (1)` is null.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_in_null(q: Asked, choosing: bool, of: Expr)
    requires
        covered(q, choosing, of),
        computed_in(of),
        of.says matches Says::In(x, _, _) && meaning::value(q, *x) is Missing,
    ensures
        meaning::holds(q, of) == Truth::Unknown,
{
    hide(meaning::is_casing);
    hide(covered);
    lemma_covered_among(q, choosing, of);
    lemma_in_not(q, of);
    reveal(agrees_among);
    let (x, values) = match of.says {
        Says::In(x, _, values) => (*x, values@),
        _ => arbitrary(),
    };
    super::compared_proof::lemma_text_value(q, x);
    if !(exists|i: int|
        0 <= i < values.len() && meaning::asks_outright(
            meaning::type_of(q.cols, x),
            meaning::text_literal(x),
            meaning::type_of(q.cols, #[trigger] values[i]),
            meaning::text_literal(values[i]),
        )) {
        let each = Seq::new(
            values.len(),
            |i: int|
                meaning::compared(
                    q,
                    Compare::Eq,
                    meaning::value(q, x),
                    meaning::type_of(q.cols, x),
                    meaning::text_literal(x),
                    in_each(q, values)[i],
                    meaning::type_of(q.cols, values[i]),
                    meaning::text_literal(values[i]),
                    meaning::mapping_id(q, x),
                ),
        );
        assert forall|i: int| 0 <= i < each.len() implies #[trigger] each[i] == Truth::Unknown by {
            super::compared_proof::lemma_text_value(q, values[i]);
            reveal(meaning::compared);
        }
        assert(each[0] == Truth::Unknown);
        assert(in_plain(q, x, values) == meaning::among(each));
    }
}

/// What an `IN` says where the lowering computes it, wherever it stands.
proof fn lemma_said_in(q: Asked, of: Expr, whole: Stands)
    requires
        agrees_among(q, of),
        of.says is In,
        !meaning::lone_in(of),
        among_stands(of, whole),
        !in_handled(of, whole),
        whole.several ==> !cased_texts(of),
    ensures
        said_of(q, of, whole) == in_truth(q, of),
{
    if whole.under_not {
        assert(plain_in(of) || !whole.several);
        lemma_holds_in(q, of);
    } else if whole.several && !plain_in(of) {
        lemma_in_computed(q, of);
    } else {
        lemma_holds_in(q, of);
    }
}

/// A text the query writes is no casing.
proof fn lemma_text_no_casing(of: Expr)
    requires
        meaning::text_literal(of) is Some,
    ensures
        !meaning::is_casing(of),
{
}

/// The comparison of a casing on the right with a text on the left: what
/// `meaning` holds, and what a `NOT` over it is.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_in_cased_right_holds(q: Asked, of: Expr)
    requires
        of.says matches Says::In(x, _, values) && values@.len() == 1 && in_right_casing(
            *x,
            values@[0],
        ) && meaning::text_literal(*x) is Some,
    ensures
        ({
            let (x, v, negated) = match of.says {
                Says::In(x, negated, values) => (*x, values@[0], negated),
                _ => arbitrary(),
            };
            meaning::holds(q, of) == meaning::cased_equals(
                q,
                v,
                meaning::uncased(q, v),
                meaning::text_literal(x)->0,
                negated,
            )
        }),
{
    hide(meaning::is_casing);
    hide(meaning::unchanged);
    hide(meaning::cased_equals);
    reveal_with_fuel(meaning::value, 1);
    reveal(meaning::comparison);
    let (x, negated, values) = match of.says {
        Says::In(x, negated, values) => (*x, negated, values),
        _ => arbitrary(),
    };
    let v = values@[0];
    lemma_text_value(q, x);
    assert(meaning::row_free(x));
    lemma_text_no_casing(x);
    let s = meaning::text_literal(x)->0;
    let t = meaning::cased_equals(q, v, meaning::uncased(q, v), s, negated);
    meaning::lemma_truth_of_value(t);
    assert(meaning::value(q, of) == meaning::as_value(t));
}

/// What a `NOT` over such an `IN` is.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_in_cased_right_negation(q: Asked, of: Expr)
    requires
        of.says matches Says::In(x, _, values) && values@.len() == 1 && in_right_casing(
            *x,
            values@[0],
        ) && meaning::text_literal(*x) is Some,
    ensures
        ({
            let (x, v, negated) = match of.says {
                Says::In(x, negated, values) => (*x, values@[0], negated),
                _ => arbitrary(),
            };
            meaning::negation_truth(q, of) == meaning::cased_equals(
                q,
                v,
                meaning::uncased(q, v),
                meaning::text_literal(x)->0,
                !negated,
            )
        }),
{
    hide(meaning::is_casing);
    hide(meaning::unchanged);
    hide(meaning::cased_equals);
    let (x, negated, values) = match of.says {
        Says::In(x, negated, values) => (*x, negated, values),
        _ => arbitrary(),
    };
    let v = values@[0];
    lemma_text_value(q, x);
    lemma_text_no_casing(x);
    assert(meaning::row_free(x));
    assert(meaning::one_test(q, of) is None) by {
        reveal(meaning::one_test);
    }
    let s = meaning::text_literal(x)->0;
    let op = if negated {
        Compare::Eq
    } else {
        Compare::Ne
    };
    let told = meaning::comparison(
        q,
        op,
        x,
        v,
        meaning::value(q, x),
        meaning::value(q, v),
        meaning::uncased(q, x),
        meaning::uncased(q, v),
    );
    assert(told == meaning::cased_equals(q, v, meaning::uncased(q, v), s, !negated)) by {
        reveal(meaning::comparison);
    }
    assert(!meaning::twice_in(of));
    assert(!meaning::lone_in(of));
    assert(values@.len() == 1);
    assert(values@[0] == v);
    assert(op == if negated {
        Compare::Eq
    } else {
        Compare::Ne
    });
    reveal_with_fuel(meaning::negation_truth, 1);
    assert(meaning::negation_truth(q, of) == told);
}

/// What an `IN` says of a casing and a text, where the lowering has the
/// comparison of the casing in the case that `meaning` does: wherever it stands.
proof fn lemma_said_cased_in(q: Asked, of: Expr, whole: Stands)
    requires
        in_casing_read(of),
        !whole.several,
        ({
            let (x, v) = match of.says {
                Says::In(x, _, values) => (*x, values@[0]),
                _ => arbitrary(),
            };
            meaning::text_literal(in_beside(x, v)) is Some
        }),
    ensures
        ({
            let (x, v, negated) = match of.says {
                Says::In(x, negated, values) => (*x, values@[0], negated),
                _ => arbitrary(),
            };
            let casing = in_casing_side(x, v);
            said_of(q, of, whole) == cased_said(
                q,
                casing,
                meaning::uncased(q, casing),
                meaning::text_literal(in_beside(x, v))->0,
                negated,
                whole.under_not,
            )
        }),
{
    let (x, v) = match of.says {
        Says::In(x, _, values) => (*x, values@[0]),
        _ => arbitrary(),
    };
    if in_left_casing(x, v) {
        assert(casing_text(of));
        lemma_in_cased_holds(q, of);
        lemma_in_cased_negation(q, of);
    } else {
        assert(in_right_casing(x, v));
        lemma_in_cased_right_holds(q, of);
        lemma_in_cased_right_negation(q, of);
    }
}

/// What the value of an `IN` and the values in it are, as the lowering's
/// `equal` has them: the engine says how they compare, or each is compared.
proof fn lemma_equal_plain(q: Asked, l: Val, vals: Seq<Val>, x: Expr, values: Seq<Expr>)
    requires
        shaped(q.cols, l, x),
        vals.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> shaped(q.cols, #[trigger] vals[i], values[i]),
    ensures
        outright(l, vals) == exists|i: int|
            0 <= i < values.len() && meaning::asks_outright(
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                meaning::type_of(q.cols, #[trigger] values[i]),
                meaning::text_literal(values[i]),
            ),
        equal_truth(q, l, vals, meaning::value(q, x), in_each(q, values)) == in_plain(q, x, values),
{
    let v = meaning::value(q, x);
    let each = in_each(q, values);
    assert forall|i: int| 0 <= i < values.len() implies meaning::asks_outright(
        l.ty,
        text_of(l),
        (#[trigger] vals[i]).ty,
        text_of(vals[i]),
    ) == meaning::asks_outright(
        meaning::type_of(q.cols, x),
        meaning::text_literal(x),
        meaning::type_of(q.cols, values[i]),
        meaning::text_literal(values[i]),
    ) by {
        assert(shaped(q.cols, vals[i], values[i]));
    }
    if outright(l, vals) {
        assert(exists|i: int|
            0 <= i < values.len() && meaning::asks_outright(
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                meaning::type_of(q.cols, #[trigger] values[i]),
                meaning::text_literal(values[i]),
            )) by {
            let i = choose|i: int|
                0 <= i < vals.len() && meaning::asks_outright(
                    l.ty,
                    text_of(l),
                    (#[trigger] vals[i]).ty,
                    text_of(vals[i]),
                );
            assert(meaning::asks_outright(
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                meaning::type_of(q.cols, values[i]),
                meaning::text_literal(values[i]),
            ));
        }
    }
    if exists|i: int|
        0 <= i < values.len() && meaning::asks_outright(
            meaning::type_of(q.cols, x),
            meaning::text_literal(x),
            meaning::type_of(q.cols, #[trigger] values[i]),
            meaning::text_literal(values[i]),
        ) {
        let i = choose|i: int|
            0 <= i < values.len() && meaning::asks_outright(
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                meaning::type_of(q.cols, #[trigger] values[i]),
                meaning::text_literal(values[i]),
            );
        assert(meaning::asks_outright(l.ty, text_of(l), vals[i].ty, text_of(vals[i])));
    }
    if !outright(l, vals) {
        let f = each_compared(q, l, vals, v, each);
        let g = |i: int|
            meaning::compared(
                q,
                Compare::Eq,
                v,
                meaning::type_of(q.cols, x),
                meaning::text_literal(x),
                each[i],
                meaning::type_of(q.cols, values[i]),
                meaning::text_literal(values[i]),
                meaning::mapping_id(q, x),
            );
        assert forall|i: int| #![trigger vals[i]] 0 <= i < values.len() implies f(i) == g(i) by {
            assert(shaped(q.cols, vals[i], values[i]));
            lemma_compared_left(
                q,
                v,
                l.ty,
                text_of(l),
                each[i],
                vals[i].ty,
                text_of(vals[i]),
                "esql:mapping"@,
                meaning::mapping_id(q, x),
            );
        }
        assert(Seq::new(values.len(), f) =~= Seq::new(values.len(), g));
    }
}

/// What a value that is given is held to be, at a question.
#[verifier::spinoff_prover]
proof fn lemma_held_of(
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
        held(w, at, r, meaning::value(q, of)),
        l.aggs is None && typed(cols_of(l.env), of) ==> shaped(cols_of(l.env), r, of),
{
    hide(covered);
    hide(fits);
    hide(steady);
    hide(shaped);
    hide(meaning::value);
    hide(stays_worth);
}

/// What stands in an `IN` is held and shaped as what it was lowered from.
#[verifier::spinoff_prover]
proof fn lemma_held_operand(
    before: Lower<'_>,
    mid: Lower<'_>,
    r: Val,
    expr: Expr,
    part: Expr,
    stands: Stands,
    whole: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        operand_of(expr, part),
        agrees_among(q, expr),
        whole == (Stands { under_not: whole.under_not, ..stands }),
        keeps(before, mid),
        gives_expr(mid, r, part, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        !written_only(expr),
    ensures
        held(w, at, r, meaning::value(q, part)),
        shaped(q.cols, r, part),
{
    hide(everywhere);
    hide(typed);
    hide(steady);
    hide(steady_under);
    hide(shaped);
    hide(held);
    hide(gives_expr);
    hide(meaning::value);
    hide(stays_worth);
    lemma_covered_operand(q, whole.choosing, expr, part);
    lemma_steady_operand(q, whole, expr, part);
    lemma_steady(q, whole, stands, part);
    assert(!written_only(part)) by {
        reveal(agrees_among);
    }
    lemma_same_state(before, mid, r, part, stands);
    lemma_held_of(before, r, part, stands, q, w, at);
}

/// The values of an `IN` are held and shaped as what they were lowered from.
#[verifier::spinoff_prover]
proof fn lemma_held_listed(
    before: Lower<'_>,
    mid: Lower<'_>,
    vals: Seq<Val>,
    expr: Expr,
    x: Expr,
    values: Seq<Expr>,
    stands: Stands,
    whole: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        expr.says matches Says::In(xx, _, vv) && *xx == x && vv@ == values,
        whole == (Stands { under_not: whole.under_not, ..stands }),
        agrees_among(q, expr),
        keeps(before, mid),
        gives_each(mid, vals, values, stands),
        fits(before, q, w, at),
        covered(q, whole.choosing, expr),
        steady_under(q, whole, expr),
        !written_only(expr),
    ensures
        vals.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> held(w, at, #[trigger] vals[i], in_each(q, values)[i])
                && shaped(q.cols, vals[i], values[i]),
{
    hide(covered);
    hide(steady_under);
    hide(fits);
    hide(keeps);
    hide(gives_expr);
    hide(shaped);
    hide(held);
    hide(meaning::value);
    let vs = in_each(q, values);
    assert forall|i: int| 0 <= i < values.len() implies held(w, at, #[trigger] vals[i], vs[i])
        && shaped(q.cols, vals[i], values[i]) by {
        assert(operand_of(expr, values[i]));
        lemma_held_operand(before, mid, vals[i], expr, values[i], stands, whole, q, w, at);
    }
}

/// `IN` of values says what the comparison of the engine does, where the
/// lowering does not take a casing and a text apart.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truth_listed_plain(
    before: Lower<'_>,
    mid: Lower<'_>,
    l: Val,
    vals: Seq<Val>,
    rq: Predicate,
    r: Predicate,
    expr: Expr,
    x: Expr,
    values: Seq<Expr>,
    negated: bool,
    under_not: bool,
    stands: Stands,
)
    requires
        expr.says matches Says::In(xx, n, vv) && *xx == x && vv@ == values && n == negated,
        proved(x),
        computed_in(expr),
        all_proved(values),
        keeps(before, mid),
        gives_expr(before, l, x, stands),
        gives_each(mid, vals, values, stands),
        among_stands(expr, Stands { under_not, ..stands }),
        !in_handled(expr, stands),
        forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, rq, at, equal_truth(q, l, vals, v, vs))]
            asked(q, w) && held(w, at, l, v) && held_each(w, at, vals, vs) && equal_premise(
                q,
                l,
                vals,
                v,
                vs,
            ) ==> stays_truth(w, rq, at, equal_truth(q, l, vals, v, vs)),
        forall|w: World, at: Scope, t: Truth|
            #![trigger stays_truth(w, r, at, meaning::negate_if(negated, t))]
            stays_truth(w, rq, at, t) ==> stays_truth(w, r, at, meaning::negate_if(negated, t)),
    ensures
        truth_of(before, r, expr, Stands { under_not, ..stands }),
{
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        let v = meaning::value(q, x);
        let vs = in_each(q, values);
        assert(agrees_among(q, expr)) by {
            reveal_with_fuel(everywhere, 2);
        }
        reveal(agrees_among);
        assert(operand_of(expr, x));
        lemma_covered_operand(q, whole.choosing, expr, x);
        lemma_steady_operand(q, whole, expr, x);
        lemma_steady(q, whole, stands, x);
        assert(!written_only(x));
        lemma_held_of(before, l, x, stands, q, w, at);
        assert(typed(q.cols, x));
        assert(shaped(q.cols, l, x));
        lemma_held_listed(before, mid, vals, expr, x, values, stands, whole, q, w, at);
        lemma_equal_plain(q, l, vals, x, values);
        assert(held_each(w, at, vals, vs));
        assert forall|i: int| 0 <= i < vals.len() implies agrees_pair(
            l.ty,
            text_of(l),
            v,
            (#[trigger] vals[i]).ty,
            text_of(vals[i]),
            vs[i],
        ) by {
            assert(shaped(q.cols, vals[i], values[i]));
        }
        assert(equal_premise(q, l, vals, v, vs));
        assert(asked(q, w));
        assert(stays_truth(w, rq, at, equal_truth(q, l, vals, v, vs)));
        assert(equal_truth(q, l, vals, v, vs) == in_plain(q, x, values));
        assert(in_truth(q, expr) == meaning::negate_if(negated, in_plain(q, x, values)));
        assert(!meaning::lone_in(expr));
        lemma_said_in(q, expr, whole);
    }
}

/// `IN` of a casing and a text says what the casing does, the engine comparing
/// as `==` of it does.
/// What is covered of an `IN` says what it takes of the engine.
#[verifier::spinoff_prover]
proof fn lemma_covered_among(q: Asked, choosing: bool, of: Expr)
    requires
        covered(q, choosing, of),
    ensures
        agrees_among(q, of),
{
    reveal_with_fuel(everywhere, 2);
}

/// What is covered of a casing is covered of what it reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_covered_read(q: Asked, choosing: bool, casing: Expr, read: Expr)
    requires
        covered(q, choosing, casing),
        reads_under(casing, read),
    ensures
        covered(q, choosing, read),
{
    hide(everywhere);
    hide(super::fits::agrees_chain);
    hide(super::fits::agrees_range);
    hide(super::fits::agrees_chain_types);
}

/// What an `IN` of a casing beside a text takes of the engine.
#[verifier::spinoff_prover]
proof fn lemma_among_cased(q: Asked, of: Expr, text: Text)
    requires
        agrees_among(q, of),
        in_casing_read(of),
        of.says matches Says::In(x, _, values) && meaning::text_literal(in_beside(*x, values@[0]))
            == Some(text),
    ensures
        of.says matches Says::In(x, _, values) && ({
            let casing = in_casing_side(*x, values@[0]);
            agrees_cased(q, casing, meaning::uncased(q, casing), text, casing_of(casing, true))
        }),
{
    reveal(agrees_among);
}

/// [`lemma_truth_in_text`] where the condition is asked.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_text_at(
    before: Lower<'_>,
    r: Predicate,
    expr: Expr,
    x: Expr,
    v: Expr,
    read: Expr,
    lower: bool,
    negated: bool,
    text: Text,
    under_not: bool,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        expr.says matches Says::In(xx, n, vv) && *xx == x && vv@ == seq![v] && n == negated,
        in_casing_read(expr),
        !stands.several,
        meaning::text_literal(in_beside(x, v)) == Some(text),
        meaning::is_casing(in_casing_side(x, v)),
        casing_of(in_casing_side(x, v), lower),
        reads_under(in_casing_side(x, v), read),
        !meaning::is_casing(read),
        forall|q2: Asked, w2: World, at2: Scope, c: Expr|
            #![trigger stays_truth(w2, r, at2, cased_said(q2, c, meaning::value(q2, read), text, negated, under_not))]
            fits(before, q2, w2, at2) && covered(q2, stands.choosing, read) && steady(
                q2,
                stands,
                read,
            ) && !written_only(read) && casing_of(c, lower) && agrees_cased(
                q2,
                c,
                meaning::value(q2, read),
                text,
                lower,
            ) ==> stays_truth(
                w2,
                r,
                at2,
                cased_said(q2, c, meaning::value(q2, read), text, negated, under_not),
            ),
        fits(before, q, w, at),
        covered(q, stands.choosing, expr),
        steady_under(q, Stands { under_not, ..stands }, expr),
    ensures
        stays_truth(w, r, at, said_of(q, expr, Stands { under_not, ..stands })),
{
    hide(covered);
    hide(steady_under);
    hide(fits);
    hide(agrees_cased);
    let whole = Stands { under_not, ..stands };
    let casing = in_casing_side(x, v);
    assert(operand_of(expr, casing));
    lemma_covered_among(q, whole.choosing, expr);
    lemma_among_cased(q, expr, text);
    lemma_covered_operand(q, whole.choosing, expr, casing);
    lemma_steady_operand(q, whole, expr, casing);
    lemma_covered_read(q, whole.choosing, casing, read);
    lemma_steady(q, whole, stands, read);
    let y = meaning::value(q, read);
    assert(meaning::uncased(q, casing) == y);
    assert(casing_of(casing, true) == lower) by {
        reveal_strlit("to_lower");
        reveal_strlit("to_upper");
        assert("to_lower"@[3] != "to_upper"@[3]);
    }
    lemma_said_cased_in(q, expr, whole);
    assert(said_of(q, expr, whole) == cased_said(q, casing, y, text, negated, under_not));
    assert(stays_truth(w, r, at, cased_said(q, casing, y, text, negated, under_not)));
}

/// `IN` of a casing and a text says what the casing does, the engine comparing
/// as `==` of it does.
pub(super) proof fn lemma_truth_in_text(
    before: Lower<'_>,
    r: Predicate,
    expr: Expr,
    x: Expr,
    v: Expr,
    read: Expr,
    lower: bool,
    negated: bool,
    text: Text,
    under_not: bool,
    stands: Stands,
)
    requires
        expr.says matches Says::In(xx, n, vv) && *xx == x && vv@ == seq![v] && n == negated,
        in_casing_read(expr),
        !stands.several,
        proved(read),
        meaning::text_literal(in_beside(x, v)) == Some(text),
        meaning::is_casing(in_casing_side(x, v)),
        casing_of(in_casing_side(x, v), lower),
        reads_under(in_casing_side(x, v), read),
        !meaning::is_casing(read),
        proved(read) ==> forall|q: Asked, w: World, at: Scope, casing: Expr|
            #![trigger stays_truth(w, r, at, cased_said(q, casing, meaning::value(q, read), text, negated, under_not))]
            fits(before, q, w, at) && covered(q, stands.choosing, read) && steady(q, stands, read)
                && !written_only(read) && casing_of(casing, lower) && agrees_cased(
                q,
                casing,
                meaning::value(q, read),
                text,
                lower,
            ) ==> stays_truth(
                w,
                r,
                at,
                cased_said(q, casing, meaning::value(q, read), text, negated, under_not),
            ),
    ensures
        truth_of(before, r, expr, Stands { under_not, ..stands }),
{
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        lemma_text_at(
            before,
            r,
            expr,
            x,
            v,
            read,
            lower,
            negated,
            text,
            under_not,
            stands,
            q,
            w,
            at,
        );
    }
}

/// `IN` of a casing and what is no text, which names no column: the engine is
/// asked the `IN` as the query writes it.
pub(super) proof fn lemma_truth_in_asked(
    before: Lower<'_>,
    of: Predicate,
    boxed: Term,
    expr: Expr,
    under_not: bool,
    stands: Stands,
)
    requires
        in_handled(expr, stands),
        !under_not,
        forall|p: means::Predicate| #[trigger]
            crate::made::says(of.formal(), p) ==> (p matches means::Predicate::Truth(x)
                && crate::made::says_term(boxed.formal(), x)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, boxed, at, meaning::opaque(q, expr))]
            fits(before, q, w, at) && takes_row(expr) ==> stays_worth(
                w,
                boxed,
                at,
                meaning::opaque(q, expr),
            ),
        ({
            let (x, v) = match expr.says {
                Says::In(x, _, values) => (*x, values@[0]),
                _ => arbitrary(),
            };
            meaning::text_literal(in_beside(x, v)) is None
        }),
    ensures
        truth_of(before, of, expr, Stands { under_not, ..stands }),
{
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, of, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, of, at, said_of(q, expr, whole)) by {
        assert(agrees_among(q, expr)) by {
            reveal_with_fuel(everywhere, 2);
        }
        reveal(agrees_among);
        let v = meaning::opaque(q, expr);
        assert(stays_worth(w, boxed, at, v));
        lemma_stays_truth_of(w, of, boxed, at, v);
        assert(said_of(q, expr, whole) == meaning::as_truth(v));
    }
}

/// The box of a text that takes the row has the engine's answer of the text and
/// the row.
pub(super) proof fn lemma_row_box(
    l: Lower<'_>,
    q: Asked,
    w: World,
    at: Scope,
    b: Boxed,
    made: Term,
    name: Text,
)
    requires
        fits(l, q, w, at),
        b.name@ == name,
        b.args@ == seq![Argument::Row],
        b.reads == Some(Depends::Args),
        b.same_answer == Some(Repeats::Always),
        b.on_failure == Some(OnFailure::Missing),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                b,
                call,
            )),
    ensures
        stays_worth(w, made, at, meaning::boxed(q, name, seq![Value::Map(visible(q.row))])),
{
    assert forall|here: Scope| #[trigger] crate::told::filled::elsewhere(here, at) implies worth(
        w,
        made,
        here,
        meaning::boxed(q, name, seq![Value::Map(visible(q.row))]),
    ) by {
        assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
            w,
            x,
            here,
            meaning::boxed(q, name, seq![Value::Map(visible(q.row))]),
        ) by {
            let call = x->Opaque_0;
            let args = seq![Value::Map(visible(q.row))];
            assert(argument_says(b.args@[0], call.args[0]));
            assert(argument_gives(w, call.args[0], here, args[0]));
            lemma_box_gives(w, call, here, args);
        }
    }
}

/// `IN` of a casing and what is no text, which names no column, right under a
/// `NOT`: the engine is asked `NOT (…)` of it, which is not the `not` of its
/// answer to the `IN`.
pub(super) proof fn lemma_truth_in_asked_not(
    before: Lower<'_>,
    inner: Predicate,
    r: Predicate,
    boxed: Term,
    b: Boxed,
    expr: Expr,
    stands: Stands,
)
    requires
        in_handled(expr, stands),
        b.name@ == not_asked_text(meaning::source_at(before.text@, expr.at)),
        b.args@ == seq![Argument::Row],
        b.reads == Some(Depends::Args),
        b.same_answer == Some(Repeats::Always),
        b.on_failure == Some(OnFailure::Missing),
        forall|x: means::Term| #[trigger]
            says_term(boxed.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                b,
                call,
            )),
        forall|p: means::Predicate| #[trigger]
            crate::made::says(inner.formal(), p) ==> (p matches means::Predicate::Truth(x)
                && says_term(boxed.formal(), x)),
        forall|p: means::Predicate| #[trigger]
            crate::made::says(r.formal(), p) ==> (p matches means::Predicate::Not(c)
                && crate::made::says(inner.formal(), *c)),
        ({
            let (x, v) = match expr.says {
                Says::In(x, _, values) => (*x, values@[0]),
                _ => arbitrary(),
            };
            meaning::text_literal(in_beside(x, v)) is None
        }),
    ensures
        truth_of(before, r, expr, Stands { under_not: true, ..stands }),
{
    let whole = Stands { under_not: true, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies stays_truth(w, r, at, said_of(q, expr, whole)) by {
        assert(agrees_among(q, expr)) by {
            reveal_with_fuel(everywhere, 2);
        }
        reveal(agrees_among);
        let v = not_ask(q, expr);
        lemma_row_box(
            before,
            q,
            w,
            at,
            b,
            boxed,
            not_asked_text(meaning::source_at(q.text, expr.at)),
        );
        assert(q.text == before.text@);
        assert(stays_worth(w, boxed, at, v));
        lemma_stays_truth_of(w, inner, boxed, at, v);
        lemma_stays_not(w, r, inner, at, meaning::as_truth(v));
        assert(said_of(q, expr, whole) == not(meaning::as_truth(v)));
    }
}

} // verus!
