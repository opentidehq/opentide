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
    Asked, adds_whole, argument_type, argument_types, call_type, calls, chain, chain_type, constant, constant_argument, declared, found,
    guessed, is_test, kept_as, long_sum, outside, overflows, own_function, plain, read, shaped,
    test, tests, type_of, unsure, unsure_after, value, written_here,
};
use super::tree::{Argument, Call, Expr, Function, Of, Primary, Says, Set, Sign, Stands};
use crate::profile::RowsSay;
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
proof fn lemma_declared(a: Asked, b: Asked, f: Function, k: nat)
    requires
        a.given == b.given,
    ensures
        declared(a, f, k) == declared(b, f, k),
    decreases k,
{
    if 0 < k <= f.takes@.len() {
        lemma_declared(a, b, f, (k - 1) as nat);
    }
}

/// A value that a call is given names what the call does.
proof fn lemma_given(e: Expr, c: Call, i: int, x: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        e.says == Says::Call(c),
        0 <= i < c.args@.len(),
        c.args@[i] == Argument::Of(x) || (c.args@[i] matches Argument::Named(_, Some(y), _) && y
            == x),
    ensures
        writes(x, n),
{
    reveal_with_fuel(writes_args, 2);
    assert(writes_args(c, n));
    assert(match c.args@[i] {
        Argument::Of(a) => writes(a, n),
        Argument::Named(_, Some(a), _) => writes(a, n),
        _ => true,
    });
}

proof fn lemma_argument_types(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        argument_types(a, e) == argument_types(b, e),
    decreases e, 0nat, 1nat,
{
    if let Says::Call(c) = e.says {
        let x = argument_types(a, e);
        let y = argument_types(b, e);
        assert(x.len() == y.len());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
            lemma_argument_type(a, b, e, i, n);
        }
        assert(x =~= y);
    }
}

/// A function of KQL reads the columns for its type only as `column_ifexists`.
proof fn lemma_call_type(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
        e.says is Call,
    ensures
        call_type(a, e) == call_type(b, e),
    decreases e, 0nat, 2nat,
{
    lemma_outside(a, b, n);
    if let Says::Call(c) = e.says {
        if let Some(f) = own_function(c) {
            lemma_declared(a, b, f, f.takes@.len());
        } else {
            lemma_argument_types(a, b, e, n);
            if c.args@.len() > 0 {
                match c.args@[0] {
                    Argument::Of(x) => {
                        lemma_given(e, c, 0, x, n);
                        lemma_constant(a, b, x, n);
                    },
                    _ => {},
                }
            }
            assert(constant_argument(a, c, 0) == constant_argument(b, c, 0));
            let types = argument_types(a, e);
            let first = if c.args@.len() > 0 {
                constant_argument(a, c, 0)
            } else {
                None
            };
            lemma_builtin_type(
                a.rows,
                c.name@,
                types,
                first,
                calls::typed_by(c.args@),
                a.columns,
                b.columns,
            );
        }
    }
}

proof fn lemma_builtin_type(
    rows: RowsSay,
    name: Text,
    types: Seq<Type>,
    first: Option<Value>,
    typed: Option<Type>,
    x: Seq<(Text, Type)>,
    y: Seq<(Text, Type)>,
)
    requires
        name != "column_ifexists"@,
        name != "columnifexists"@,
    ensures
        calls::builtin_type(rows, name, types, first, typed, x) == calls::builtin_type(
            rows,
            name,
            types,
            first,
            typed,
            y,
        ),
{
}

pub(in crate::kql) proof fn lemma_constant(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        constant(a, e) == constant(b, e),
    decreases e,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Minus(x) => lemma_constant(a, b, *x, n),
        _ => {},
    }
}

pub(in crate::kql) proof fn lemma_written_here(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        written_here(a, e) == written_here(b, e),
    decreases e,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Minus(x) => lemma_written_here(a, b, *x, n),
        Says::Plus(x) => lemma_written_here(a, b, *x, n),
        Says::Member(x, _) => lemma_written_here(a, b, *x, n),
        Says::Index(x, _) => lemma_written_here(a, b, *x, n),
        _ => {},
    }
}

pub(in crate::kql) proof fn lemma_type(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        type_of(a, e) == type_of(b, e),
    decreases e, 1nat, 0nat,
{
    lemma_outside(a, b, n);
    match e.says {
        Says::Chain(_, rest) => lemma_chain_type(a, b, e, rest@.len(), n),
        Says::Minus(x) => {
            lemma_type(a, b, *x, n);
            lemma_constant(a, b, *x, n);
        },
        Says::Plus(x) => {
            lemma_type(a, b, *x, n);
            lemma_constant(a, b, *x, n);
        },
        Says::Call(c) => lemma_call_type(a, b, e, n),
        _ => {},
    }
}

proof fn lemma_chain_type(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        chain_type(a, e, k) == chain_type(b, e, k),
    decreases e, 0nat, k + 1,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < k <= rest@.len() {
            lemma_chain_type(a, b, e, (k - 1) as nat, n);
            lemma_type(a, b, rest@[k - 1].1, n);
        } else {
            lemma_type(a, b, *first, n);
        },
        _ => {},
    }
}

proof fn lemma_argument_type(a: Asked, b: Asked, e: Expr, i: int, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        argument_type(a, e, i) == argument_type(b, e, i),
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::Call(c) => if 0 <= i < c.args@.len() {
            match c.args@[i] {
                Argument::Of(x) => {
                    lemma_given(e, c, i, x, n);
                    lemma_type(a, b, x, n);
                },
                _ => {},
            }
        },
        _ => {},
    }
}

pub(in crate::kql) proof fn lemma_unsure(a: Asked, b: Asked, e: Expr, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        unsure(a, e) == unsure(b, e),
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::Minus(x) => lemma_unsure(a, b, *x, n),
        Says::Plus(x) => lemma_unsure(a, b, *x, n),
        Says::Chain(first, rest) => {
            lemma_unsure(a, b, *first, n);
            lemma_unsure_after(a, b, e, rest@.len(), n);
        },
        _ => {},
    }
}

proof fn lemma_unsure_after(a: Asked, b: Asked, e: Expr, k: nat, n: vstd::set::Set<Text>)
    requires
        writes(e, n),
        like_for(a, b, n),
    ensures
        unsure_after(a, e, k) == unsure_after(b, e, k),
    decreases e, 0nat, k,
{
    match e.says {
        Says::Chain(first, rest) => if 0 < k <= rest@.len() {
            lemma_unsure(a, b, rest@[k - 1].1, n);
            lemma_unsure_after(a, b, e, (k - 1) as nat, n);
        },
        _ => {},
    }
}

} // verus!
