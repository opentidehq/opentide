//! Columns that an expression does not name (#5243): what is asked of it is the
//! same of two askings that differ in such columns alone.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::value::{Record, Text, Value, column};
use vstd::prelude::*;

use super::meaning::values::{self, Rowed};
use crate::told::exact::May;
use crate::told::outcomes::Comes;
use super::meaning::{
    Asked, adds_whole, argument_type, calls, chain, chain_type, constant, found,
    guessed, is_test, kept_as, long_sum, outside, overflows, own_function, plain, read, shaped,
    test, tests, type_of, unsure, unsure_after, value, written_here,
};
use super::tree::{Argument, Call, Expr, Of, Primary, Says, Set, Sign, Stands};
use super::types::Type;

verus! {

/// Whether every column that `e` may read of the row, at any depth, is in `n`,
/// and it has no `*`.
pub(in crate::kql) open spec fn writes(e: Expr, n: vstd::set::Set<Text>) -> bool
    decreases e,
{
    match e.says {
        Says::Name(m) => n.contains(m.text@),
        Says::All(of) | Says::Any(of) => forall|i: int|
            0 <= i < of@.len() ==> writes(#[trigger] of@[i], n),
        Says::Not(c) => writes_args(c, n),
        Says::Compare(_, l, r) => writes(*l, n) && writes(*r, n),
        Says::Among(_, l, set) => writes(*l, n) && match set {
            Set::Listed(of) => forall|i: int| 0 <= i < of@.len() ==> writes(#[trigger] of@[i], n),
            Set::Table(t) => match (*t.source).is {
                Primary::Named(m) => n.contains(m.text@),
                _ => true,
            },
        },
        Says::Between(_, of, low, high) => writes(*of, n) && writes(*low, n) && writes(*high, n),
        Says::Chain(first, rest) => writes(*first, n) && forall|i: int|
            0 <= i < rest@.len() ==> writes((#[trigger] rest@[i]).1, n),
        Says::Minus(a) => writes(*a, n),
        Says::Plus(a) => writes(*a, n),
        Says::Member(a, _) => writes(*a, n),
        Says::Index(a, at) => writes(*a, n) && writes(*at, n),
        // The two functions that read a column no name says.
        Says::Call(c) => writes_args(c, n) && c.name@ != "column_ifexists"@ && c.name@
            != "columnifexists"@ && c.name@ != "ingestion_time"@,
        Says::Star => false,
        Says::Side(..)
        | Says::Scalar(_)
        | Says::Literal(_)
        | Says::Dynamic(_)
        | Says::Unread(_) => true,
    }
}

/// The same of the values a call is given.
pub(in crate::kql) open spec fn writes_args(c: Call, n: vstd::set::Set<Text>) -> bool
    decreases c,
{
    forall|i: int|
        0 <= i < c.args@.len() ==> match #[trigger] c.args@[i] {
            Argument::Of(a) => writes(a, n),
            Argument::Named(_, Some(a), _) => writes(a, n),
            _ => true,
        }
}

/// Whether two rows have the same under each name of `n`.
pub(in crate::kql) open spec fn rows_alike(
    x: Record,
    y: Record,
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
) -> bool {
    forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> column(Value::Map(x), kept_as(stored, name)) == column(
            Value::Map(y),
            kept_as(stored, name),
        )
}

/// Whether a row of the profile's own expression gives the same of both. Its
/// terms are asked at a place with the asking's row, so this is not free: it is
/// what the profile's expressions would have to show.
pub(in crate::kql) open spec fn told_alike(a: Asked, b: Asked) -> bool {
    forall|row: Rowed, args: Seq<Comes>| #[trigger]
        values::expressed(a, row, args) == values::expressed(b, row, args)
}

/// Whether `a` and `b` are the same but for the columns that are not in `n`.
pub(in crate::kql) open spec fn like_for(a: Asked, b: Asked, n: vstd::set::Set<Text>) -> bool {
    &&& a == Asked { row: a.row, columns: a.columns, group: a.group, around: a.around, ..b }
    &&& forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> found(a.columns, name) == found(b.columns, name)
    &&& rows_alike(a.row, b.row, a.stored, n)
    &&& match (a.group, b.group) {
        (Some(x), Some(y)) => x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> rows_alike(#[trigger] x[i], y[i], a.stored, n),
        (None, None) => true,
        _ => false,
    }
    &&& match (a.around, b.around) {
        (Some((x, i)), Some((y, j))) => i == j && x.len() == y.len() && forall|k: int|
            0 <= k < x.len() ==> rows_alike(#[trigger] x[k], y[k], a.stored, n),
        (None, None) => true,
        _ => false,
    }
    &&& told_alike(a, b)
}

proof fn lemma_outside(a: Asked, b: Asked, n: vstd::set::Set<Text>)
    requires
        like_for(a, b, n),
    ensures
        outside(a) == outside(b),
{
}

// ------------------------------------------------------------------ types and constants
pub(in crate::kql) proof fn lemma_constant(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        constant(a, e) == constant(b, e),
    decreases e,
{
    assume(false);
}

pub(in crate::kql) proof fn lemma_written_here(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        written_here(a, e) == written_here(b, e),
    decreases e,
{
    assume(false);
}

pub(in crate::kql) proof fn lemma_type(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        type_of(a, e) == type_of(b, e),
    decreases e, 1nat, 0nat,
{
    assume(false);
}

proof fn lemma_chain_type(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        chain_type(a, e, k) == chain_type(b, e, k),
    decreases e, 0nat, k + 1,
{
    assume(false);
}

proof fn lemma_argument_type(a: Asked, b: Asked, e: Expr, i: int, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        argument_type(a, e, i) == argument_type(b, e, i),
    decreases e, 0nat, 0nat,
{
    assume(false);
}

pub(in crate::kql) proof fn lemma_unsure(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        unsure(a, e) == unsure(b, e),
    decreases e, 1nat, 0nat,
{
    assume(false);
}

proof fn lemma_unsure_after(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        unsure_after(a, e, k) == unsure_after(b, e, k),
    decreases e, 0nat, k,
{
    assume(false);
}

} // verus!
