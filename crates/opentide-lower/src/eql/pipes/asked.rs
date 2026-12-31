//! What a pipe that is asked of Elasticsearch gives: the box `meaning::pipes::asked_rows` says.
//!
//! Only ghost code: a normal build has none of it.
use crate::eql::meaning::pipes::asked_by;
use crate::form::{Argument, Boxed, Plan, Value as _};
use crate::made::nodes::{lemma_box_keys, lemma_box_node, lemma_box_says};
use crate::made::{Reads as _, argument_says, each, plainly, says_plan, says_term};
use crate::told::asked::lemma_asked_tells;
use crate::told::{argument_gives, lemma_plain_gives};
use crate::words::BoxRows;
use opentide_eql::reading::{Arg, Pipe};
use opentide_semantics::env::{Ask, Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, reply, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

/// Whether an argument is a text.
pub(in crate::eql) open(in crate::eql) spec fn writes_text(of: Argument, text: Text) -> bool {
    of matches Argument::Of(a) && plainly(a.formal()) && forall|x: means::Term| #[trigger]
        says_term(a.formal(), x) ==> x == means::Term::Const(Value::Str(text))
}

/// Whether a plan asks, by a name and with some texts, about the rows of a plan.
pub(in crate::eql) open(in crate::eql) spec fn asks_by(
    input: formal::Json,
    j: formal::Json,
    name: Text,
    texts: Seq<Text>,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Opaque { inputs, .. } && inputs.len() == 1
            && says_plan(input, inputs[0]) && forall|w: World, at: Scope| #[trigger]
            gives_by(w, inputs[0], p, at, name, texts))
}

/// What it gives in a world and a scope: its input's stop, or what the engine says of its rows.
pub(in crate::eql) open(in crate::eql) spec fn gives_by(
    w: World,
    input: means::Plan,
    p: means::Plan,
    at: Scope,
    name: Text,
    texts: Seq<Text>,
) -> bool {
    match table(w, input, at.part(0)) {
        Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
        Ok(rows) => asked_by(w.env, name, texts, rows, table(w, p, at)),
    }
}

/// The texts of a pipe's arguments.
pub(in crate::eql) open(in crate::eql) spec fn texts_of(pipe: Pipe) -> Seq<Text> {
    pipe.args@.map_values(|a: Arg| a.text@)
}

/// Whether a plan asks a pipe about the rows of a plan.
pub(in crate::eql) open(in crate::eql) spec fn asks_pipe(
    input: formal::Json,
    j: formal::Json,
    pipe: Pipe,
) -> bool {
    asks_by(input, j, pipe.name@, texts_of(pipe))
}

/// A box with a name and some texts asks by them.
pub(in crate::eql) proof fn lemma_asks_by(
    of: Boxed,
    input: Plan,
    j: formal::Json,
    name: Text,
    texts: Seq<Text>,
)
    requires
        of.name@ == name,
        of.args@.len() == texts.len(),
        forall|i: int| 0 <= i < of.args@.len() ==> writes_text(#[trigger] of.args@[i], texts[i]),
        crate::made::nodes::is_node(
            j,
            "box"@,
            of.says().insert(1, ("inputs"@, each(seq![input]))).push(
                ("rows"@, BoxRows::Any.formal()),
            ),
        ),
    ensures
        asks_by(input.formal(), j, name, texts),
{
    let over = seq![input];
    let values = texts.map_values(|text: Text| Value::Str(text));
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (
    p matches means::Plan::Opaque { inputs, .. } && inputs.len() == 1 && says_plan(
        input.formal(),
        inputs[0],
    ) && forall|w: World, at: Scope| #[trigger] gives_by(w, inputs[0], p, at, name, texts)) by {
        let node = of.says().insert(1, ("inputs"@, each(over))).push(
            ("rows"@, BoxRows::Any.formal()),
        );
        assert(node + Seq::<(Seq<char>, formal::Json)>::empty() =~= node);
        lemma_box_says(of, each(over), BoxRows::Any.formal(), None, j, p);
        BoxRows::Any.lemma_reads();
        lemma_box_keys(of);
        lemma_box_node(of.says(), each(over), BoxRows::Any.formal(), None, j);
        assert(each(over)->List_0[0] == over[0].formal());
        let call = p->Opaque_call;
        let inputs = p->Opaque_inputs;
        assert forall|w: World, at: Scope| #[trigger]
            gives_by(w, inputs[0], p, at, name, texts) by {
            assert forall|i: int| 0 <= i < values.len() implies (
            #[trigger] call.args[i]) is Term by {
                assert(argument_says(of.args@[i], call.args[i]));
            }
            assert forall|i: int, here: Scope|
                0 <= i < values.len() implies #[trigger] argument_gives(
                w,
                call.args[i],
                here,
                values[i],
            ) by {
                assert(argument_says(of.args@[i], call.args[i]));
                lemma_plain_gives(w, call.args[i]->Term_1, here, values[i]);
            }
            lemma_asked_tells(w, p, at, values);
            if let Ok(rows) = table(w, inputs[0], at.part(0)) {
                let ask = Ask { call, args: values, inputs: seq![rows], site: at.part(9).site };
                assert(ask.inputs[0].to_multiset() == rows.to_multiset());
                assert(reply(w.env, ask) == reply(w.env, ask));
            }
        }
    }
}

} // verus!
