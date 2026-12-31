//! That a part means the same however deep it stands, as long as all of it is above the limit
//! of depth: the lowering reads the argument of an aggregate one part deeper than the pages'
//! `outcome` has it, and both stop at [`depth_limit`], past which a part is a box.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::arithmetic;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Argument, Call, Kind, Operator, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    atom, box_holds, box_holds_at, boxed_as_at, boxed_at, calculated, called, chain, chosen,
    counted, depth_limit, each_list, each_of, eaches_of, field_here, found_among, given,
    grouped_holds, grouped_side, held, holds, leaf, listed_parts, nested, reach, reach_under,
    tested, towers, typing, value_in,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{fields::column_value, functions::call_value};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, values_of};

verus! {

/// Whether a part that stands `depth` parts deep and every part in it are above the limit of
/// depth.
pub(super) open spec fn shallow(part: Part, depth: nat) -> bool
    decreases part, 0nat, 0nat,
{
    &&& depth < depth_limit()
    &&& part.is is In ==> depth + 1 < depth_limit()
    &&& forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> shallow(
            #[trigger] children(part)[i],
            depth + 1,
        )
}

/// Whether a part has one value, holds or does not and is as high at both depths.
pub(super) open spec fn alike_at(q: Asked, part: Part, d: nat, e: nat) -> bool {
    &&& forall|bound: Option<Value>| #[trigger]
        value_in(q, part, d, bound) == value_in(q, part, e, bound)
    &&& holds(q, part, d) == holds(q, part, e)
    &&& reach(part, d) == reach(part, e)
}

/// What is right under a part is alike at one depth more.
spec fn under_alike(q: Asked, part: Part, d: nat, e: nat) -> bool {
    forall|i: int|
        0 <= i < children(part).len() ==> alike_at(q, #[trigger] children(part)[i], d + 1, e + 1)
}

/// The most that the first parts under a part reach is the same.
proof fn lemma_under(q: Asked, part: Part, d: nat, e: nat, n: nat)
    requires
        under_alike(q, part, d, e),
    ensures
        reach_under(part, d, n) == reach_under(part, e, n),
    decreases n,
{
    if 0 < n <= children(part).len() {
        lemma_under(q, part, d, e, (n - 1) as nat);
        assert(alike_at(q, children(part)[n - 1], d + 1, e + 1));
    }
}

/// An array has the same value.
#[verifier::spinoff_prover]
proof fn lemma_listed(q: Asked, part: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        under_alike(q, part, d, e),
    ensures
        listed_parts(q, part, d, bound) == listed_parts(q, part, e, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    if let Kind::Array(parts) = part.is {
        assert forall|i: int| 0 <= i < parts@.len() implies value_in(
            q,
            #[trigger] parts@[i],
            d + 1,
            bound,
        ) == value_in(q, parts@[i], e + 1, bound) by {
            assert(alike_at(q, children(part)[i], d + 1, e + 1));
        }
        if parts@.len() <= 1000 {
            assert(listed_parts(q, part, d, bound)->List_0 =~= listed_parts(
                q,
                part,
                e,
                bound,
            )->List_0);
        }
    }
}

/// The operands of a chain, each with its operator.
spec fn operands(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Seq<(Operator, Value)> {
    match part.is {
        Kind::Math(_, rest) => Seq::new(
            rest@.len(),
            |i: int| (rest@[i].0, value_in(q, rest@[i].1, depth + 1, bound)),
        ),
        _ => Seq::empty(),
    }
}

/// Chains of the same operands and operators are one.
broadcast proof fn lemma_calculated_alike(
    first: Value,
    a: Seq<(Operator, Value)>,
    b: Seq<(Operator, Value)>,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> a[i] == b[i],
    ensures
        #[trigger] calculated(first, a) == #[trigger] calculated(first, b),
{
    assert(a =~= b);
}

/// A chain is the one of its operands.
#[verifier::spinoff_prover]
proof fn lemma_chain_of(q: Asked, part: Part, first: Part, depth: nat, bound: Option<Value>)
    requires
        part.is matches Kind::Math(one, rest) && *one == first && rest@.len() < 40,
        !towers(part, depth),
    ensures
        chain(q, part, depth, bound) == calculated(
            value_in(q, first, depth + 1, bound),
            operands(q, part, depth, bound),
        ),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    hide(towers);
    hide(calculated);
    broadcast use lemma_calculated_alike;

    let all = operands(q, part, depth, bound);
    assert(chain(q, part, depth, bound) == calculated(value_in(q, first, depth + 1, bound), all));
}

/// Calls of the same values are one.
broadcast proof fn lemma_given_alike(
    q: Asked,
    call: Call,
    a: Seq<Value>,
    b: Seq<Value>,
    unknown: Value,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> a[i] == b[i],
    ensures
        #[trigger] call_value(q, call, a, unknown) == #[trigger] call_value(q, call, b, unknown),
{
    assert(a =~= b);
}

/// What each argument of a call gives.
spec fn all_given(q: Asked, part: Part, call: Call, depth: nat, bound: Option<Value>) -> Seq<
    Value,
> {
    Seq::new(call.args@.len(), |i: int| given(q, part, call, i, depth, bound))
}

/// A call is the one of what its arguments give.
#[verifier::spinoff_prover]
proof fn lemma_called_of(q: Asked, part: Part, call: Call, depth: nat, bound: Option<Value>)
    requires
        part.is == Kind::Call(call),
        call.args@.len() <= 32,
    ensures
        called(q, part, depth, bound) == call_value(
            q,
            call,
            all_given(q, part, call, depth, bound),
            boxed_at(q, part, bound),
        ),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    broadcast use lemma_given_alike;

    let all = all_given(q, part, call, depth, bound);
    assert(called(q, part, depth, bound) == call_value(q, call, all, boxed_at(q, part, bound)));
}

/// A chain has the same value.
#[verifier::spinoff_prover]
proof fn lemma_chain(q: Asked, part: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        d < depth_limit() && e < depth_limit(),
        under_alike(q, part, d, e),
    ensures
        chain(q, part, d, bound) == chain(q, part, e, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    if let Kind::Math(first, rest) = part.is {
        lemma_under(q, part, d, e, of.len());
        assert(of[0] == *first);
        assert(alike_at(q, of[0], d + 1, e + 1));
        assert(towers(part, d) == towers(part, e));
        if rest@.len() < 40 && !towers(part, d) {
            lemma_chain_of(q, part, *first, d, bound);
            lemma_chain_of(q, part, *first, e, bound);
            assert(operands(q, part, d, bound) =~= operands(q, part, e, bound)) by {
                assert forall|i: int| 0 <= i < rest@.len() implies value_in(
                    q,
                    (#[trigger] rest@[i]).1,
                    d + 1,
                    bound,
                ) == value_in(q, rest@[i].1, e + 1, bound) by {
                    assert(of[i + 1] == rest@[i].1);
                    assert(alike_at(q, of[i + 1], d + 1, e + 1));
                }
            }
        }
    }
}

/// An `if` has the same value.
#[verifier::spinoff_prover]
proof fn lemma_chosen(q: Asked, part: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        under_alike(q, part, d, e),
    ensures
        chosen(q, part, d, bound) == chosen(q, part, e, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    if let Kind::If(parts) = part.is {
        if 2 <= parts@.len() <= 3 {
            assert(alike_at(q, of[0], d + 1, e + 1));
            assert(alike_at(q, of[1], d + 1, e + 1));
            assert(parts@.len() == 3 ==> alike_at(q, of[2], d + 1, e + 1));
            assert(holds(q, parts@[0], d + 1) == holds(q, parts@[0], e + 1));
            assert(value_in(q, parts@[1], d + 1, bound) == value_in(q, parts@[1], e + 1, bound));
            if parts@.len() == 3 {
                assert(value_in(q, parts@[2], d + 1, bound) == value_in(
                    q,
                    parts@[2],
                    e + 1,
                    bound,
                ));
            }
        }
    }
}

/// A call has the same value.
#[verifier::spinoff_prover]
proof fn lemma_called(q: Asked, part: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        under_alike(q, part, d, e),
    ensures
        called(q, part, d, bound) == called(q, part, e, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    if let Kind::Call(call) = part.is {
        if call.args@.len() <= 32 {
            lemma_called_of(q, part, call, d, bound);
            lemma_called_of(q, part, call, e, bound);
            assert(all_given(q, part, call, d, bound) =~= all_given(q, part, call, e, bound)) by {
                assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] given(
                    q,
                    part,
                    call,
                    i,
                    d,
                    bound,
                ) == given(q, part, call, i, e, bound) by {
                    if let Some(v) = call.args@[i].value {
                        lemma_value_there(call.args@, i);
                        let k = choose|k: int| 0 <= k < of.len() && of[k] == v;
                        assert(alike_at(q, of[k], d + 1, e + 1));
                        assert(value_in(q, v, d + 1, bound) == value_in(q, v, e + 1, bound));
                    }
                }
            }
        }
    }
}

/// The value of an argument is one of the values of the arguments.
proof fn lemma_value_there(args: Seq<Argument>, i: int)
    requires
        0 <= i < args.len(),
        args[i].value is Some,
    ensures
        values_of(args).contains(args[i].value->Some_0),
    decreases args.len(),
{
    let rest = args.drop_last();
    if i < rest.len() {
        lemma_value_there(rest, i);
        assert(rest[i] == args[i]);
        let k = choose|k: int|
            0 <= k < values_of(rest).len() && values_of(rest)[k] == args[i].value->Some_0;
        assert(values_of(args)[k] == values_of(rest)[k]);
    } else {
        let all = values_of(args);
        assert(args.last() == args[i]);
        assert(all[all.len() - 1] == args[i].value->Some_0);
    }
}

/// What is no test by its kind has the same value.
#[verifier::spinoff_prover]
proof fn lemma_leaf(q: Asked, part: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        d < depth_limit() && e < depth_limit(),
        under_alike(q, part, d, e),
    ensures
        leaf(q, part, d, bound) == leaf(q, part, e, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    hide(arithmetic);
    match part.is {
        Kind::Array(_) => lemma_listed(q, part, d, e, bound),
        Kind::Math(_, _) => lemma_chain(q, part, d, e, bound),
        Kind::If(_) => lemma_chosen(q, part, d, e, bound),
        Kind::Call(_) => lemma_called(q, part, d, e, bound),
        Kind::Minus(of) => {
            assert(children(part)[0] == *of);
            assert(alike_at(q, children(part)[0], d + 1, e + 1));
            assert(value_in(q, *of, d + 1, bound) == value_in(q, *of, e + 1, bound));
        },
        _ => {},
    }
}

/// A side of a test has the same value: also a column of a table, which is no part of `in`.
proof fn lemma_side(q: Asked, part: Part, side: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        under_alike(q, part, d, e),
        children(part).contains(side) || side.is is Column && d + 1 < depth_limit() && e + 1
            < depth_limit(),
    ensures
        value_in(q, side, d + 1, bound) == value_in(q, side, e + 1, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    if of.contains(side) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == side;
        assert(alike_at(q, of[i], d + 1, e + 1));
    }
}

/// One test holds or does not at both depths.
#[verifier::spinoff_prover]
proof fn lemma_atom(q: Asked, part: Part, d: nat, e: nat, bound: Option<Value>)
    requires
        d < depth_limit() && e < depth_limit(),
        under_alike(q, part, d, e),
        part.is is In ==> d + 1 < depth_limit() && e + 1 < depth_limit(),
    ensures
        atom(q, part, d, bound) == atom(q, part, e, bound),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    match part.is {
        Kind::Compare(a, _, b, _) => {
            assert(of[0] == *a && of[1] == *b);
            lemma_side(q, part, *a, d, e, bound);
            lemma_side(q, part, *b, d, e, bound);
        },
        Kind::In(a, _, b, _) => {
            if !(a.is is Column) {
                assert(of[0] == *a);
            }
            lemma_side(q, part, *a, d, e, bound);
        },
        _ => {
            lemma_leaf(q, part, d, e, bound);
        },
    }
}

/// A test with its `any` or `all` holds or does not at both depths.
proof fn lemma_tested(q: Asked, part: Part, d: nat, e: nat)
    requires
        forall|bound: Option<Value>| #[trigger] atom(q, part, d, bound) == atom(q, part, e, bound),
    ensures
        tested(q, part, d) == tested(q, part, e),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let found = eaches_of(part);
    if found.len() == 0 {
        assert(atom(q, part, d, None) == atom(q, part, e, None));
    } else if let Kind::Each(every, of) = found[0].is {
        if let Kind::Field(path) = of.is {
            let list = each_list(q, path);
            assert forall|i: int| 0 <= i < list.len() implies atom(
                q,
                part,
                d,
                Some(#[trigger] list[i]),
            ) == atom(q, part, e, Some(list[i])) by {}
        }
    }
}

/// A part holds or does not at both depths.
#[verifier::spinoff_prover]
proof fn lemma_holds(q: Asked, part: Part, d: nat, e: nat)
    requires
        d < depth_limit() && e < depth_limit(),
        under_alike(q, part, d, e),
        tested(q, part, d) == tested(q, part, e),
        leaf(q, part, d, None) == leaf(q, part, e, None),
    ensures
        holds(q, part, d) == holds(q, part, e),
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    assert forall|i: int| 0 <= i < of.len() implies holds(q, #[trigger] of[i], d + 1) == holds(
        q,
        of[i],
        e + 1,
    ) by {
        assert(alike_at(q, of[i], d + 1, e + 1));
    }
    match part.is {
        Kind::Not(inner) => {
            assert(of[0] == *inner);
        },
        Kind::Of(_, parts) => {
            assert(each_of(q, parts@, d + 1) =~= each_of(q, parts@, e + 1));
        },
        _ => {},
    }
}

/// A part means the same at both depths where all of it is above the limit.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_alike_at(q: Asked, part: Part, d: nat, e: nat)
    requires
        shallow(part, d),
        shallow(part, e),
    ensures
        alike_at(q, part, d, e),
    decreases part,
{
    hide(boxed_at);
    hide(boxed_as_at);
    hide(box_holds_at);
    hide(box_holds);
    hide(field_here);
    hide(column_value);
    hide(held);
    hide(counted);
    hide(each_list);
    hide(nested);
    hide(grouped_side);
    hide(grouped_holds);
    hide(found_among);
    hide(typing);
    hide(eaches_of);
    hide(call_value);
    let of = children(part);
    assert(under_alike(q, part, d, e)) by {
        assert forall|i: int| 0 <= i < of.len() implies alike_at(
            q,
            #[trigger] of[i],
            d + 1,
            e + 1,
        ) by {
            lemma_child_below(part, i);
            lemma_alike_at(q, of[i], d + 1, e + 1);
        }
    }
    assert forall|bound: Option<Value>| #[trigger]
        atom(q, part, d, bound) == atom(q, part, e, bound) by {
        lemma_atom(q, part, d, e, bound);
    }
    lemma_tested(q, part, d, e);
    lemma_leaf(q, part, d, e, None);
    lemma_holds(q, part, d, e);
    lemma_under(q, part, d, e, of.len());
    assert forall|bound: Option<Value>| #[trigger]
        value_in(q, part, d, bound) == value_in(q, part, e, bound) by {
        lemma_leaf(q, part, d, e, bound);
    }
}

/// What is above the limit where a part stands is where it stands less deep.
pub(super) proof fn lemma_shallower(part: Part, d: nat, e: nat)
    requires
        shallow(part, e),
        d <= e,
    ensures
        shallow(part, d),
    decreases part,
{
    assert forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) implies shallow(
        #[trigger] children(part)[i],
        d + 1,
    ) by {
        lemma_shallower(children(part)[i], d + 1, e + 1);
    }
}

} // verus!
