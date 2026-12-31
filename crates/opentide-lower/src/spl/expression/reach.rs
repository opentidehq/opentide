//! What the module's numbers hold: Splunk computes in doubles, so whole numbers whose sum or
//! product is beyond 64 bits give a double, where the module gives nothing, as for a time
//! beyond the ones it has. Of a row with such a number nothing is said.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::addresses::writes_plainly;
#[cfg(verus_keep_ghost)]
use super::listed_said::{all_texts, values_of};
#[cfg(verus_keep_ghost)]
use super::looked_said::{at_value, goes_through, looks_alone};
#[cfg(verus_keep_ghost)]
use super::moved_said::times_held;
#[cfg(verus_keep_ghost)]
use super::numbers_said::numbers_reached;
#[cfg(verus_keep_ghost)]
use super::timed_said::time_held;
#[cfg(verus_keep_ghost)]
use super::zipped_said::pairs_of;
#[cfg(verus_keep_ghost)]
use super::{Meant, told_made};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::{all_values, beyond_ascii_case};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{items, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{chained, is_single, joined_by, span};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{as_number, values_of as values_in};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Join, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

verus! {

/// The number a value is, where it is one value.
pub(in crate::spl) open spec fn number_in(a: Meant) -> Option<Value> {
    if is_single(a) {
        as_number(a)
    } else {
        None
    }
}

/// The sum or the difference of two numbers as a module has it: a time and a number of
/// seconds give a time.
pub(in crate::spl) open spec fn sum_in(op: Operation, a: Meant, b: Meant) -> Value {
    match (number_in(a), number_in(b)) {
        (Some(x), Some(y)) => if one(a.v) is Time && !(one(b.v) is Time) {
            arithmetic(op, one(a.v), span(y))
        } else if one(b.v) is Time && !(one(a.v) is Time) && op is Add {
            arithmetic(op, span(x), one(b.v))
        } else {
            arithmetic(op, x, y)
        },
        _ => Value::Missing,
    }
}

/// Whether what a join computes is one that the module's numbers and times hold.
pub(in crate::spl) open spec fn reaches(join: Join, a: Meant, b: Meant) -> bool {
    match (number_in(a), number_in(b)) {
        (Some(x), Some(y)) => match join {
            Join::Plus => !(sum_in(Operation::Add, a, b) is Missing),
            Join::Minus => !(sum_in(Operation::Subtract, a, b) is Missing),
            Join::Times => !(arithmetic(Operation::Multiply, x, y) is Missing),
            _ => true,
        },
        _ => true,
    }
}

/// The same of `-a`.
pub(in crate::spl) open spec fn negates(a: Meant) -> bool {
    number_in(a) matches Some(x) ==> !(arithmetic(
        Operation::Multiply,
        x,
        Value::Int(-1),
    ) is Missing)
}

/// Two values with a join between them, and whether all that was computed for them is held.
pub(in crate::spl) open spec fn join_reached(join: Join, a: (Meant, bool), b: (Meant, bool)) -> (
    Meant,
    bool,
) {
    (joined_by(join, a.0, b.0), a.1 && b.1 && reaches(join, a.0, b.0))
}

/// The operands of a chain, each with whether what it computes is held.
pub(in crate::spl) open spec fn operands_reached(on: On, rest: Seq<(Join, Expr)>) -> Seq<
    (Join, (Meant, bool)),
> {
    rest.map_values(|side: (Join, Expr)| (side.0, (told_made(on, side.1), true)))
}

/// Whether what the joins of a chain compute is held.
#[verifier::opaque]
pub(in crate::spl) open spec fn chain_reached(
    on: On,
    first: Expr,
    rest: Seq<(Join, Expr)>,
) -> bool {
    chained(
        (told_made(on, first), true),
        operands_reached(on, rest),
        |join: Join, a: (Meant, bool), b: (Meant, bool)| join_reached(join, a, b),
    ).1
}

/// Whether a value is no whole number beyond 64 bits, and no text of as many characters as
/// that, which no module has and no event.
pub(in crate::spl) open spec fn in_64(a: Meant) -> bool {
    &&& one(a.v) matches Value::Int(n) ==> fits(n)
    &&& as_text(as_splunk_has(a.v)) matches Some(s) ==> fits(s.len() as int + 1)
}

/// Whether two values are two lists or none is one, or one is nothing. Of a list beside one
/// value nothing is claimed for `in`: the prover can't use what its meaning says of them, as it
/// picks the list inside of the words that look for a value.
pub(in crate::spl) open spec fn are_as_many(a: Meant, b: Meant) -> bool {
    a.v is Missing || b.v is Missing || (a.v is List) == (b.v is List)
}

/// Whether the text of a value reads as a number where the value is one, and is not empty but
/// for a text. So it is of each that Splunk or a module has: a number is written in digits, and
/// an address with points or colons.
pub(in crate::spl) open spec fn reads_back(a: Meant) -> bool {
    as_text(as_splunk_has(a.v)) matches Some(s) ==> {
        &&& (number(Value::Str(s)) is Some) == (number(as_splunk_has(a.v)) is Some)
        &&& s.len() == 0 ==> as_splunk_has(a.v) is Str
    }
}

/// Whether a pattern that asks for any letter case anywhere within asks it of ASCII's letters
/// alone in this value. A module knows no other letters there, and Splunk does.
pub(in crate::spl) open spec fn within_ascii_case(a: Meant, pattern: Text) -> bool {
    forall|i: int|
        0 <= i < items(a).len() ==> !beyond_ascii_case(pattern, text_in(#[trigger] items(a)[i]))
}

/// The same of a call whose second argument is written.
pub(in crate::spl) open spec fn case_held(a: Meant, second: Expr) -> bool {
    second.says matches Says::Text(p) ==> within_ascii_case(a, p@)
}

/// Whether what a call looks at within its first argument is what a module has as Splunk has
/// it: `mvsort` and `mvdedup` go by the texts of values, and a module's order and equality of
/// numbers are others. What `strftime` is given is the time that a module reads of it.
pub(in crate::spl) open spec fn call_held(name: Text, a: Meant) -> bool {
    &&& name == "mvsort"@ || name == "mvdedup"@ ==> all_texts(a)
    &&& name == "strftime"@ ==> time_held(a)
}

/// Whether what a call makes of several lists is one that a module has: `mvappend` no more
/// values than 64 bits count, and `mvzip` not one pair alone, which is still several to Splunk.
pub(in crate::spl) open spec fn lists_held(name: Text, args: Seq<Meant>) -> bool {
    &&& name == "mvappend"@ ==> all_values(args).len() <= i64::MAX
    &&& name == "mvzip"@ && args.len() >= 2 ==> pairs_of(args[0], args[1]) != 1
}

/// Whether every number that an expression computes at a row is one that the module holds.
pub(in crate::spl) open spec fn in_reach(on: On, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> in_reach(on, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> in_reach(on, #[trigger] parts@[i]),
        Says::Call(name, parts) => {
            &&& forall|list: Text| #[trigger]
                goes_through(name@, parts@, list) ==> looks_alone(on, name@, parts@, list)
                    && forall|i: int|
                    0 <= i < values_in(on, list).len() ==> in_reach(
                        at_value(on, list, #[trigger] values_in(on, list)[i]),
                        parts@[parts@.len() - 1],
                    )
            &&& forall|i: int|
                0 <= i < parts@.len() ==> in_reach(on, #[trigger] parts@[i]) && in_64(
                    told_made(on, parts@[i]),
                ) && (parts@.len() > 1 ==> case_held(told_made(on, parts@[0]), parts@[1])) && (name@
                    == "cidrmatch"@ && parts@.len() == 2 ==> writes_plainly(
                    told_made(on, parts@[1]),
                )) && (name@ == "in"@ || name@ == "replace"@ ==> reads_back(
                    told_made(on, parts@[i]),
                )) && (name@ == "in"@ && i > 0 ==> are_as_many(
                    told_made(on, parts@[0]),
                    told_made(on, parts@[i]),
                )) && call_held(name@, told_made(on, parts@[0]))
            &&& lists_held(name@, values_of(on, parts@))
            &&& times_held(on, name@, parts@)
            &&& numbers_reached(name@, parts@.map_values(|e: Expr| told_made(on, e)), parts@)
        },
        Says::Not(a) => in_reach(on, *a),
        Says::Plus(a) => in_reach(on, *a),
        Says::Minus(a) => in_reach(on, *a) && negates(told_made(on, *a)),
        Says::Xor(a, b) => in_reach(on, *a) && in_reach(on, *b),
        Says::Compare(_, _, a, b) => in_reach(on, *a) && in_reach(on, *b),
        Says::Like(a, b) => in_reach(on, *a) && in_reach(on, *b),
        Says::Among(a, items) => in_reach(on, *a) && forall|i: int|
            0 <= i < items@.len() ==> in_reach(on, #[trigger] items@[i]),
        Says::AmongMacro(a, _) => in_reach(on, *a),
        Says::Chain(first, rest) => {
            &&& in_reach(on, *first)
            &&& forall|i: int| 0 <= i < rest@.len() ==> in_reach(on, (#[trigger] rest@[i]).1)
            &&& chain_reached(on, *first, rest@)
        },
        Says::Name(_)
        | Says::Field(_)
        | Says::Number(_)
        | Says::Text(_)
        | Says::Macro(_)
        | Says::Unread(..) => true,
    }
}

/// [`in_reach`], kept apart so that a proof that puts parts together does not unfold it.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_reach(on: On, of: Expr) -> bool {
    in_reach(on, of)
}

/// Where it holds of an expression it holds of its parts.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reach_parts(on: On, of: Expr)
    requires
        told_reach(on, of),
    ensures
        match of.says {
            Says::Not(a) => told_reach(on, *a),
            Says::Plus(a) => told_reach(on, *a),
            Says::Minus(a) => told_reach(on, *a) && negates(told_made(on, *a)),
            Says::Xor(a, b) => told_reach(on, *a) && told_reach(on, *b),
            Says::Compare(_, _, a, b) => told_reach(on, *a) && told_reach(on, *b),
            Says::Among(a, _) | Says::AmongMacro(a, _) | Says::Like(a, _) => told_reach(on, *a),
            _ => true,
        },
{
    hide(negates);
    reveal(told_reach);
}

/// And a call's value holds no letter that its pattern reads in another way, and no address
/// that is written in another way than a module's.
pub(in crate::spl) proof fn lemma_reach_text(on: On, of: Expr)
    requires
        told_reach(on, of),
    ensures
        match of.says {
            Says::Call(name, args) => {
                &&& args@.len() > 1 ==> case_held(told_made(on, args@[0]), args@[1])
                &&& name@ == "cidrmatch"@ && args@.len() == 2 ==> writes_plainly(
                    told_made(on, args@[1]),
                )
            },
            _ => true,
        },
{
    reveal(told_reach);
    assert(in_reach(on, of));
    if let Says::Call(_, args) = of.says {
        if args@.len() > 1 {
            assert(in_reach(on, args@[1]));
        }
    }
}

/// The text of each value that `in` and `replace` are given reads as what the value is.
pub(in crate::spl) proof fn lemma_reach_back(on: On, of: Expr, i: int)
    requires
        told_reach(on, of),
    ensures
        of.says matches Says::Call(name, args) ==> (name@ == "in"@ || name@ == "replace"@) && 0 <= i
            < args@.len() ==> reads_back(told_made(on, args@[i])),
{
    reveal(told_reach);
    assert(in_reach(on, of));
    if let Says::Call(_, args) = of.says {
        if 0 <= i < args@.len() {
            assert(in_reach(on, args@[i]));
        }
    }
}

/// A value and one that `in` tests it against are two lists or none.
pub(in crate::spl) proof fn lemma_reach_many(on: On, of: Expr, i: int)
    requires
        told_reach(on, of),
    ensures
        of.says matches Says::Call(name, args) ==> name@ == "in"@ && 0 < i < args@.len()
            ==> are_as_many(told_made(on, args@[0]), told_made(on, args@[i])),
{
    reveal(told_reach);
    assert(in_reach(on, of));
    if let Says::Call(_, args) = of.says {
        if 0 < i < args@.len() {
            assert(in_reach(on, args@[i]));
        }
    }
}

/// And what a function of numbers computes is held.
pub(in crate::spl) proof fn lemma_reach_numbers(on: On, of: Expr)
    requires
        told_reach(on, of),
    ensures
        of.says matches Says::Call(name, args) ==> numbers_reached(
            name@,
            args@.map_values(|e: Expr| told_made(on, e)),
            args@,
        ),
{
    hide(numbers_reached);
    reveal(told_reach);
    assert(in_reach(on, of));
}

/// And its first argument is one that a module looks into as Splunk does; what `mvappend` puts
/// together is no more than 64 bits count.
pub(in crate::spl) proof fn lemma_reach_list(on: On, of: Expr)
    requires
        told_reach(on, of),
    ensures
        of.says matches Says::Call(name, args) ==> {
            &&& args@.len() > 0 ==> call_held(name@, told_made(on, args@[0]))
            &&& lists_held(name@, values_of(on, args@))
        },
{
    reveal(told_reach);
    assert(in_reach(on, of));
    if let Says::Call(_, args) = of.says {
        if args@.len() > 0 {
            assert(in_reach(on, args@[0]));
        }
    }
}

/// And what is asked of a row by a call that goes through a list: that its body is reached for
/// each value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reach_looked(on: On, of: Expr, list: Text)
    requires
        told_reach(on, of),
    ensures
        of.says matches Says::Call(name, args) ==> goes_through(name@, args@, list) ==> {
            &&& looks_alone(on, name@, args@, list)
            &&& forall|i: int|
                0 <= i < values_in(on, list).len() ==> told_reach(
                    at_value(on, list, #[trigger] values_in(on, list)[i]),
                    args@[args@.len() - 1],
                )
        },
{
    hide(goes_through);
    hide(looks_alone);
    hide(at_value);
    hide(values_in);
    hide(times_held);
    hide(call_held);
    hide(case_held);
    hide(in_64);
    reveal(told_reach);
    assert(in_reach(on, of));
}

/// And what is asked of a row by a call that gives a time.
pub(in crate::spl) proof fn lemma_reach_times(on: On, of: Expr)
    requires
        told_reach(on, of),
    ensures
        of.says matches Says::Call(name, args) ==> times_held(on, name@, args@),
{
    reveal(told_reach);
}

/// The same of the operands of `AND`, `OR`, `IN` and a chain, and of the arguments of a call.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_reach_part(on: On, of: Expr, i: int)
    requires
        told_reach(on, of),
    ensures
        match of.says {
            Says::All(parts) => 0 <= i < parts@.len() ==> told_reach(on, parts@[i]),
            Says::Any(parts) => 0 <= i < parts@.len() ==> told_reach(on, parts@[i]),
            Says::Among(_, items) => 0 <= i < items@.len() ==> told_reach(on, items@[i]),
            Says::Call(_, args) => 0 <= i < args@.len() ==> told_reach(on, args@[i]) && in_64(
                told_made(on, args@[i]),
            ),
            Says::Chain(first, rest) => told_reach(on, *first) && chain_reached(on, *first, rest@)
                && (0 <= i < rest@.len() ==> told_reach(on, rest@[i].1)),
            _ => true,
        },
{
    reveal(told_reach);
    assert(in_reach(on, of));
    match of.says {
        Says::All(parts) => {
            if 0 <= i < parts@.len() {
                assert(in_reach(on, parts@[i]));
            }
        },
        Says::Any(parts) => {
            if 0 <= i < parts@.len() {
                assert(in_reach(on, parts@[i]));
            }
        },
        Says::Among(_, items) => {
            if 0 <= i < items@.len() {
                assert(in_reach(on, items@[i]));
            }
        },
        Says::Call(_, args) => {
            if 0 <= i < args@.len() {
                assert(in_reach(on, args@[i]));
            }
        },
        Says::Chain(_, rest) => {
            if 0 <= i < rest@.len() {
                assert(in_reach(on, rest@[i].1));
            }
        },
        _ => {},
    }
}

} // verus!
