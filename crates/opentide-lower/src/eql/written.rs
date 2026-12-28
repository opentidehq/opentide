//! Whether two expressions of a query are written alike, wherever each stands: what each says
//! and, part by part, what the parts in it say.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
use vstd::prelude::*;

verus! {

/// What an expression says beside its parts, as two are compared.
pub ghost enum Head {
    And,
    Or,
    Not,
    Compare(Sign),
    Among(bool, How),
    Null,
    Bool(bool),
    Text(Seq<char>),
    Number(Seq<char>),
    Field(Seq<char>, bool),
    Unnamed(Seq<char>),
    Signed(bool),
    Math(Seq<Calc>),
    Call(Seq<char>, bool),
    Lineage(Seq<char>, Option<Seq<char>>),
    Other(Seq<char>),
}

/// What an expression says beside its parts.
pub open spec fn head(e: Expr) -> Head {
    match e.says {
        Says::And(_) => Head::And,
        Says::Or(_) => Head::Or,
        Says::Not(_) => Head::Not,
        Says::Compare(_, sign, _) => Head::Compare(sign),
        Says::Among { negated, how, .. } => Head::Among(negated, how),
        Says::Null => Head::Null,
        Says::Bool(is) => Head::Bool(is),
        Says::Text(text) => Head::Text(text@),
        Says::Number(raw) => Head::Number(raw@),
        Says::Field { name, optional } => Head::Field(name@, optional),
        Says::Unnamed(text) => Head::Unnamed(text@),
        Says::Signed { minus, .. } => Head::Signed(minus),
        Says::Math(_, rest) => Head::Math(rest@.map_values(|x: (Calc, Expr)| x.0)),
        Says::Call { name, folded, .. } => Head::Call(name@, folded),
        Says::Lineage { relation, of } => Head::Lineage(
            relation@,
            match of {
                Some(events) => match events.category {
                    Some(category) => Some(category.name@),
                    None => None,
                },
                None => None,
            },
        ),
        Says::Other(text) => Head::Other(text@),
    }
}

/// The expressions directly in one, in the order of the query.
pub open spec fn parts_in(e: Expr) -> Seq<Expr> {
    match e.says {
        Says::And(of) => of@,
        Says::Or(of) => of@,
        Says::Call { args, .. } => args@,
        Says::Not(of) => seq![*of],
        Says::Signed { of, .. } => seq![*of],
        Says::Compare(left, _, right) => seq![*left, *right],
        Says::Among { of, values, .. } => seq![*of] + values@,
        Says::Math(first, rest) => seq![*first] + rest@.map_values(|x: (Calc, Expr)| x.1),
        Says::Lineage { of, .. } => match of {
            Some(events) => match events.condition {
                Some(condition) => seq![condition],
                None => Seq::empty(),
            },
            None => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// Whether two expressions are written alike, wherever each stands in the query.
pub open spec fn is_written_as(a: Expr, b: Expr) -> bool
    decreases a,
{
    &&& head(a) == head(b)
    &&& parts_in(a).len() == parts_in(b).len()
    &&& forall|i: int|
        0 <= i < parts_in(a).len() ==> decreases_to!(a => parts_in(a)[i]) && is_written_as(
            #[trigger] parts_in(a)[i],
            parts_in(b)[i],
        )
}

/// A part of an expression is smaller than it.
pub proof fn lemma_part_is_smaller(e: Expr, i: int)
    requires
        0 <= i < parts_in(e).len(),
    ensures
        decreases_to!(e => parts_in(e)[i]),
{
    match e.says {
        Says::Among { values, .. } => {
            if i > 0 {
                assert(parts_in(e)[i] == values@[i - 1]);
            }
        },
        Says::Math(_, rest) => {
            if i > 0 {
                assert(parts_in(e)[i] == rest@[i - 1].1);
                assert(decreases_to!(e => rest@[i - 1]));
            }
        },
        _ => {},
    }
}

/// An expression is written as itself.
pub proof fn lemma_written_as_itself(e: Expr)
    ensures
        is_written_as(e, e),
    decreases e,
{
    assert forall|i: int| 0 <= i < parts_in(e).len() implies decreases_to!(e => parts_in(e)[i])
        && is_written_as(#[trigger] parts_in(e)[i], parts_in(e)[i]) by {
        lemma_part_is_smaller(e, i);
        lemma_written_as_itself(parts_in(e)[i]);
    }
}

} // verus!
