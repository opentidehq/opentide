//! What a box over a plan gives when it is asked about the whole table: what the engine replies
//! for its arguments and the rows of its input, as they stand.
//!
//! Only ghost code: a normal build has none of it.
use super::{argument_gives, gives, lemma_each};
use opentide_semantics::env::{Ask, Scope, Stop, Table, each};
use opentide_semantics::equation::box_is;
use opentide_semantics::meaning::{
    World, answered, arguments, reply, said_of_all, table, tables, term,
};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_arguments, nth_argument};
use opentide_semantics::value::Value;
use opentide_semantics::words::BoxRows;
use vstd::prelude::*;

verus! {

/// Arguments that each give a value are read as these.
proof fn lemma_argument_values(w: World, args: Seq<means::Argument>, at: Scope, values: Seq<Value>)
    requires
        args.len() == values.len(),
        forall|i: int, here: Scope|
            0 <= i < args.len() ==> #[trigger] argument_gives(w, args[i], here, values[i]),
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]) is Term,
    ensures
        arguments(w, args, at) == Ok::<Seq<Value>, Stop>(values),
{
    let f = nth_argument(w, args, at);
    lemma_arguments(w, args, at);
    lemma_each(args.len(), f);
    assert forall|i: int| 0 <= i < args.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        values[i],
    ) by {
        assert(argument_gives(w, args[i], at.part(i as nat), values[i]));
        reveal(gives);
        assert(super::alike(at.part(i as nat), at.part(i as nat)));
    }
    let of = each(args.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
        assert(f(i) == Ok::<Value, Stop>(of[i]));
    }
    assert(of =~= values);
}

/// A box with one input, which answers for the whole of it.
pub proof fn lemma_asked_tells(w: World, p: means::Plan, at: Scope, values: Seq<Value>)
    requires
        p matches means::Plan::Opaque { call, inputs, rows, .. } && inputs.len() == 1 && rows
            == BoxRows::Any && call.args.len() == values.len() && (forall|i: int, here: Scope|
            0 <= i < values.len() ==> #[trigger] argument_gives(w, call.args[i], here, values[i]))
            && (forall|i: int| 0 <= i < values.len() ==> (#[trigger] call.args[i]) is Term),
    ensures
        p matches means::Plan::Opaque { call, inputs, sets, .. } && match table(
            w,
            inputs[0],
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) == said_of_all(
                reply(w.env, Ask { call, args: values, inputs: seq![rows], site: at.part(9).site }),
                sets,
                seq![rows],
            ),
        },
{
    box_is(w, p, at);
    if let means::Plan::Opaque { call, inputs, rows: how, sets } = p {
        lemma_argument_values(w, call.args, at.part(9), values);
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        assert(tables(w, inputs, at) == each(1, f)) by {
            reveal(tables);
        }
        assert(f(0) == table(w, inputs[0], at.part(0)));
        reveal_with_fuel(each, 2);
        if let Ok(rows) = table(w, inputs[0], at.part(0)) {
            assert(each(1, f)->Ok_0 =~= seq![rows]);
            reveal(answered);
        }
    }
}

} // verus!
