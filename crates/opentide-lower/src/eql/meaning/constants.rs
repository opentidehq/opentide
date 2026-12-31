//! What an EQL query computes of what it writes, `length("ab") + 1`: where that is known
//! here, Elasticsearch works it out before it asks anything and compares what it comes to
//! as the literal it is.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::Asked;
#[cfg(verus_keep_ghost)]
use super::values::{
    calc_of, divides_by_a_literal, is_numeric, literal_in, place_in, run_made, text_in, too_long,
    type_in, worked, worked_each,
};
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Calc, Expr, Says, lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

/// What an expression that reads no field comes to.
pub open spec fn comes(q: Asked, of: Expr) -> Value {
    worked(q, of, Seq::empty())
}

/// What a run has come to after `n` of its operators.
pub open spec fn run_comes(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat) -> Value {
    run_made(q, comes(q, first), type_in(q, first), rest, worked_each(q, rest, Seq::empty()), n)
}

/// Whether what is computed is a value that Elasticsearch computes too: a whole number is an
/// `int` there, and one past it fails the query (`60 * 1000000000`, `f == 65536 * 65536`,
/// measured).
pub open spec fn kept(v: Value) -> bool {
    match v {
        Value::Int(n) => -0x8000_0000 <= n <= 0x7fff_ffff,
        Value::Real(_) | Value::Str(_) => true,
        _ => false,
    }
}

/// Whether an operator may stand before this: by 0 the query fails, and of what is not
/// written as a number it is Elasticsearch's to say whether it is 0.
pub open spec fn stands_after(op: Calc, next: Expr) -> bool {
    (op is Divide || op is Modulo) ==> divides_by_a_literal(next)
}

/// Whether every character of a text takes one UTF-16 unit, so that no place cuts through
/// one, and Java counts them (a text of Elasticsearch is a Java string).
pub open spec fn is_cut_plainly(t: Text) -> bool {
    &&& t.len() <= 0x7fff_ffff
    &&& forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]) as int <= 0xFFFF
}

/// Whether what a function gives of constants is known here. `string()` of a number that is
/// not whole is Java's to write. `concat~`, `string~` and `length~` fail the search
/// (measured).
pub open spec fn known_call(q: Asked, name: Text, folded: bool, args: Seq<Expr>) -> bool {
    let n = args.len();
    if calc_of(name) is Some {
        &&& n == 2 && is_numeric(comes(q, args[0])) && is_numeric(comes(q, args[1]))
        &&& stands_after(calc_of(name)->0, args[1])
    } else if name == "concat"@ || name == "string"@ {
        &&& !folded && (name == "string"@ ==> n == 1)
        &&& forall|i: int| 0 <= i < n ==> !(comes(q, #[trigger] args[i]) is Real)
    } else if name == "length"@ {
        n == 1 && !folded && comes(q, args[0]) is Str
    } else if name == "substring"@ {
        &&& (n == 2 || n == 3) && !folded
        &&& comes(q, args[0]) matches Value::Str(s) && is_cut_plainly(s)
        &&& place_in(args[1]) is Some && (n == 3 ==> place_in(args[2]) is Some)
    } else if name == "between"@ {
        &&& (n == 3 || n == 4) && !folded && comes(q, args[0]) is Str
        &&& text_in(args[1]) is Some && text_in(args[2]) is Some
        &&& n == 4 ==> literal_in(args[3]) == Some(Written::Bool(false))
    } else {
        false
    }
}

/// Whether what the query computes is known here: numbers, texts and truth values that it
/// writes, arithmetic of numbers whose every step is one that Elasticsearch computes, and
/// some functions of texts.
pub open spec fn known_constant(q: Asked, of: Expr) -> bool
    decreases of,
    via known_constant_ends
{
    match literal_in(of) {
        Some(w) => w is Int || w is Real || w is Text || w is Bool,
        None => {
            &&& forall|i: int|
                0 <= i < parts_of(of).len() ==> known_constant(q, #[trigger] parts_of(of)[i])
            &&& kept(comes(q, of))
            &&& match of.says {
                Says::Signed { of: x, .. } => is_numeric(comes(q, *x)),
                Says::Math(first, rest) => known_run(q, *first, rest@),
                Says::Call { name, folded, args } => known_call(q, name@, folded, args@),
                _ => false,
            }
        },
    }
}

#[via_fn]
proof fn known_constant_ends(q: Asked, of: Expr) {
    lemma_parts_smaller(of);
}

/// The same of the numbers of a run, from the left.
pub open spec fn known_run(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>) -> bool {
    &&& !too_long(rest) && is_numeric(comes(q, first))
    &&& forall|i: int| 0 <= i < rest.len() ==> #[trigger] known_step(q, first, rest, i)
}

/// The same of one of its operators.
pub open spec fn known_step(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, i: int) -> bool {
    &&& is_numeric(comes(q, rest[i].1)) && stands_after(rest[i].0, rest[i].1)
    &&& kept(run_comes(q, first, rest, (i + 1) as nat))
}

} // verus!
