//! Rows that differ in nothing an expression reads (`alike`): an expression is within what is
//! proved on both or on neither.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::text::{digits_value, leading};
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::alike::{
    alike, lemma_alike_fields, lemma_alike_inside, lemma_alike_made, lemma_alike_modified,
    lemma_alike_moved,
};
use super::expression::listed_said::values_of;
use super::expression::looked_said::{at_value, goes_through, looks_alone};
use super::expression::moved_said::{moves_alike, times_held};
use super::expression::numbers_said::numbers_reached;
use super::expression::reach::{
    call_held, case_held, chain_reached, in_64, in_reach, lists_held, operands_reached,
};
use super::expression::told_made;
use super::meaning::calls::times::{instant, modified};
use super::meaning::terms::{self, Unit, ahead_at, moved, run, steady, to_second};
use super::meaning::values::{Made as Meant, values_of as values_in, written_text};
use super::meaning::{On, plain as as_splunk_has, zone_of};
use super::plain::{Expr, Says};
use super::times::{held, offset_held, read_amount, snap_held};

verus! {

/// Each expression is told the same of both.
pub(super) proof fn lemma_alike_all_told(a: On, b: On)
    requires
        alike(a, b),
    ensures
        forall|x: Expr| #[trigger] told_made(a, x) == told_made(b, x),
{
    assert forall|x: Expr| #[trigger] told_made(a, x) == told_made(b, x) by {
        reveal(told_made);
        lemma_alike_made(a, b, x);
    }
}

/// What the parts of a modifier are to stay within asks a row for nothing but the user's clocks.
#[verifier::spinoff_prover]
proof fn lemma_alike_held(a: On, b: On, s: Text, at: int)
    requires
        zone_of(a) == zone_of(b),
    ensures
        held(a, s, at) == held(b, s, at),
    decreases s.len(),
{
    hide(moved);
    hide(terms::snapped);
    hide(terms::unit);
    hide(read_amount);
    hide(offset_held);
    hide(snap_held);
    assert forall|by: Unit, many: int| #[trigger]
        moved(a, at, by, many) == moved(b, at, by, many) by {
        lemma_alike_moved(a, b, at, by, many);
    }
    lemma_alike_parts(a, b, at);
    if s.len() > 0 {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = run(body.skip(digits)) as int;
        let rest = body.skip(digits + length);
        if let Some(by) = terms::unit(body.skip(digits).take(length)) {
            if let Some(amount) = read_amount(by, many) {
                let signed = if s[0] == '-' {
                    -amount
                } else {
                    amount
                };
                let next = moved(a, at, by, signed);
                if next is Some && rest.len() < s.len() {
                    lemma_alike_held(a, b, rest, next->0);
                }
            }
        }
        let length = run(body) as int;
        let rest = body.skip(length);
        let next = terms::snapped(zone_of(a), at, body.take(length));
        if next is Some && rest.len() < s.len() {
            lemma_alike_held(a, b, rest, next->0);
        }
    }
}

proof fn lemma_alike_steady(a: On, b: On)
    requires
        zone_of(a) == zone_of(b),
    ensures
        forall|one: int, other: int| #[trigger] steady(a, one, other) == steady(b, one, other),
{
    assert forall|one: int, other: int| #[trigger]
        steady(a, one, other) == steady(b, one, other) by {
        assert forall|x: int| #[trigger] ahead_at(a, x) == ahead_at(b, x) by {}
        if steady(a, one, other) {
            assert forall|x: int|
                one <= x <= other || other <= x <= one implies #[trigger] ahead_at(b, x)
                == ahead_at(b, one) by {
                assert(ahead_at(a, x) == ahead_at(a, one));
            }
        }
        if steady(b, one, other) {
            assert forall|x: int|
                one <= x <= other || other <= x <= one implies #[trigger] ahead_at(a, x)
                == ahead_at(a, one) by {
                assert(ahead_at(b, x) == ahead_at(b, one));
            }
        }
    }
}

/// The same of one offset and of one snap.
#[verifier::spinoff_prover]
proof fn lemma_alike_parts(a: On, b: On, at: int)
    requires
        zone_of(a) == zone_of(b),
    ensures
        forall|by: Unit, many: int| #[trigger]
            offset_held(a, at, by, many) == offset_held(b, at, by, many),
        forall|name: Text| #[trigger] snap_held(a, at, name) == snap_held(b, at, name),
{
    hide(steady);
    hide(terms::snapped);
    hide(terms::unit);
    lemma_alike_steady(a, b);
    assert(ahead_at(a, at) == ahead_at(b, at));
}

/// A time that a module moves as Splunk does on one row it moves so on the other.
#[verifier::spinoff_prover]
proof fn lemma_alike_moves(a: On, b: On, x: Meant, by: Text)
    requires
        alike(a, b),
    ensures
        moves_alike(a, x, by) == moves_alike(b, x, by),
{
    hide(held);
    hide(modified);
    hide(instant);
    reveal(moves_alike);
    lemma_alike_fields(a, b);
    assert(zone_of(a) == zone_of(b));
    if let Some(Some(at)) = instant(x) {
        lemma_alike_held(a, b, by, to_second(at));
        lemma_alike_modified(a, b, by, to_second(at));
    }
}

/// What is asked of a row by a call that gives a time.
#[verifier::spinoff_prover]
proof fn lemma_alike_times(a: On, b: On, name: Text, args: Seq<Expr>)
    requires
        alike(a, b),
    ensures
        times_held(a, name, args) == times_held(b, name, args),
{
    lemma_alike_all_told(a, b);
    lemma_alike_fields(a, b);
    if args.len() > 1 {
        lemma_alike_moves(a, b, told_made(a, args[0]), written_text(args[1])->0);
    }
}

/// What is asked of a row by a call that goes through a list, where its body is within what is
/// proved on both of two such rows or on neither.
#[verifier::spinoff_prover]
proof fn lemma_alike_looked(a: On, b: On, name: Text, args: Seq<Expr>, list: Text)
    requires
        alike(a, b),
        goes_through(name, args, list),
        looks_alone(a, name, args, list),
        forall|i: int|
            0 <= i < values_in(a, list).len() ==> in_reach(
                at_value(a, list, #[trigger] values_in(a, list)[i]),
                args[args.len() - 1],
            ),
        forall|x: On, y: On|
            alike(x, y) ==> #[trigger] in_reach(x, args[args.len() - 1]) == #[trigger] in_reach(
                y,
                args[args.len() - 1],
            ),
    ensures
        looks_alone(b, name, args, list),
        forall|i: int|
            0 <= i < values_in(b, list).len() ==> in_reach(
                at_value(b, list, #[trigger] values_in(b, list)[i]),
                args[args.len() - 1],
            ),
{
    hide(in_reach);
    hide(goes_through);
    lemma_alike_fields(a, b);
    assert(super::meaning::field(a, list) == super::meaning::field(b, list));
    assert(values_in(a, list) == values_in(b, list));
    assert forall|i: int| 0 <= i < values_in(b, list).len() implies in_reach(
        at_value(b, list, #[trigger] values_in(b, list)[i]),
        args[args.len() - 1],
    ) by {
        let x = values_in(a, list)[i];
        lemma_alike_inside(a, b, list, as_splunk_has(x));
        assert(alike(at_value(a, list, x), at_value(b, list, x)));
        assert(in_reach(at_value(a, list, x), args[args.len() - 1]));
    }
}

/// A call within what is proved on a row is on one that is alike.
#[verifier::spinoff_prover]
proof fn lemma_alike_call(a: On, b: On, of: Expr)
    requires
        alike(a, b),
        in_reach(a, of),
        of.says is Call,
        of.says matches Says::Call(_, parts) ==> forall|i: int, x: On, y: On|
            0 <= i < parts@.len() && alike(x, y) ==> #[trigger] in_reach(x, parts@[i])
                == #[trigger] in_reach(y, parts@[i]),
    ensures
        in_reach(b, of),
{
    hide(goes_through);
    hide(looks_alone);
    hide(at_value);
    hide(values_in);
    hide(times_held);
    hide(call_held);
    hide(lists_held);
    hide(case_held);
    hide(numbers_reached);
    hide(in_64);
    lemma_alike_all_told(a, b);
    if let Says::Call(name, parts) = of.says {
        assert forall|list: Text| #[trigger] goes_through(name@, parts@, list) implies looks_alone(
            b,
            name@,
            parts@,
            list,
        ) && forall|i: int|
            0 <= i < values_in(b, list).len() ==> in_reach(
                at_value(b, list, #[trigger] values_in(b, list)[i]),
                parts@[parts@.len() - 1],
            ) by {
            assert(parts@.len() > 0) by {
                reveal(goes_through);
            }
            lemma_alike_looked(a, b, name@, parts@, list);
        }
        assert forall|i: int| 0 <= i < parts@.len() implies in_reach(b, #[trigger] parts@[i]) by {
            assert(in_reach(a, parts@[i]));
        }
        lemma_alike_times(a, b, name@, parts@);
        assert(values_of(a, parts@) =~= values_of(b, parts@));
        assert(parts@.map_values(|e: Expr| told_made(a, e)) =~= parts@.map_values(
            |e: Expr| told_made(b, e),
        ));
    }
}

/// An expression is within what is proved on both or on neither.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_alike_reach(a: On, b: On, of: Expr)
    requires
        alike(a, b),
    ensures
        in_reach(a, of) == in_reach(b, of),
    decreases of, 1nat,
{
    if let Says::Call(_, parts) = of.says {
        assert(alike(b, a)) by {
            reveal(alike);
        }
        assert forall|i: int, x: On, y: On| 0 <= i < parts@.len() && alike(x, y) implies (
        #[trigger] in_reach(x, parts@[i])) == #[trigger] in_reach(y, parts@[i]) by {
            lemma_alike_reach(x, y, parts@[i]);
        }
        if in_reach(a, of) {
            lemma_alike_call(a, b, of);
        }
        if in_reach(b, of) {
            lemma_alike_call(b, a, of);
        }
    } else {
        lemma_alike_reach_other(a, b, of);
    }
}

/// The same of what is no call.
#[verifier::spinoff_prover]
proof fn lemma_alike_reach_other(a: On, b: On, of: Expr)
    requires
        alike(a, b),
        !(of.says is Call),
    ensures
        in_reach(a, of) == in_reach(b, of),
    decreases of, 0nat,
{
    lemma_alike_all_told(a, b);
    match of.says {
        Says::All(parts) | Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies in_reach(a, #[trigger] parts@[i])
                == in_reach(b, parts@[i]) by {
                lemma_alike_reach(a, b, parts@[i]);
            }
        },
        Says::Not(x) | Says::Plus(x) | Says::Minus(x) | Says::AmongMacro(x, _) => {
            lemma_alike_reach(a, b, *x);
        },
        Says::Xor(x, y) | Says::Compare(_, _, x, y) | Says::Like(x, y) => {
            lemma_alike_reach(a, b, *x);
            lemma_alike_reach(a, b, *y);
        },
        Says::Among(x, items) => {
            lemma_alike_reach(a, b, *x);
            assert forall|i: int| 0 <= i < items@.len() implies in_reach(a, #[trigger] items@[i])
                == in_reach(b, items@[i]) by {
                lemma_alike_reach(a, b, items@[i]);
            }
        },
        Says::Chain(first, rest) => {
            lemma_alike_reach(a, b, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies in_reach(a, (#[trigger] rest@[i]).1)
                == in_reach(b, rest@[i].1) by {
                lemma_alike_reach(a, b, rest@[i].1);
            }
            assert(operands_reached(a, rest@) =~= operands_reached(b, rest@));
            reveal(chain_reached);
        },
        _ => {},
    }
}

} // verus!
