//! What a pipe that is asked of Elasticsearch gives: the box `meaning::pipes::asked_rows` says.
//!
//! Only ghost code: a normal build has none of it.
use crate::eql::meaning::pipes::asked_rows;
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

/// Whether a plan asks a pipe about the rows of a plan.
pub(in crate::eql) open(in crate::eql) spec fn asks_pipe(
    input: formal::Json,
    j: formal::Json,
    pipe: Pipe,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Opaque { inputs, .. } && inputs.len() == 1
            && says_plan(input, inputs[0]) && forall|w: World, at: Scope| #[trigger]
            gives_asked(w, inputs[0], p, at, pipe))
}

/// What it gives in a world and a scope: its input's stop, or what the engine says of its rows.
pub(in crate::eql) open(in crate::eql) spec fn gives_asked(
    w: World,
    input: means::Plan,
    p: means::Plan,
    at: Scope,
    pipe: Pipe,
) -> bool {
    match table(w, input, at.part(0)) {
        Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
        Ok(rows) => asked_rows(w.env, pipe, rows, table(w, p, at)),
    }
}

/// A box with a pipe's name and the texts of its arguments asks that pipe.
pub(in crate::eql) proof fn lemma_asks_pipe(of: Boxed, input: Plan, j: formal::Json, pipe: Pipe)
    requires
        of.name@ == pipe.name@,
        of.args@.len() == pipe.args@.len(),
        forall|i: int|
            0 <= i < of.args@.len() ==> writes_text(#[trigger] of.args@[i], pipe.args@[i].text@),
        crate::made::nodes::is_node(
            j,
            "box"@,
            of.says().insert(1, ("inputs"@, each(seq![input]))).push(
                ("rows"@, BoxRows::Any.formal()),
            ),
        ),
    ensures
        asks_pipe(input.formal(), j, pipe),
{
    let over = seq![input];
    let texts = pipe.args@.map_values(|a: Arg| Value::Str(a.text@));
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (
    p matches means::Plan::Opaque { inputs, .. } && inputs.len() == 1 && says_plan(
        input.formal(),
        inputs[0],
    ) && forall|w: World, at: Scope| #[trigger] gives_asked(w, inputs[0], p, at, pipe)) by {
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
        assert forall|w: World, at: Scope| #[trigger] gives_asked(w, inputs[0], p, at, pipe) by {
            assert forall|i: int| 0 <= i < texts.len() implies (
            #[trigger] call.args[i]) is Term by {
                assert(argument_says(of.args@[i], call.args[i]));
            }
            assert forall|i: int, here: Scope|
                0 <= i < texts.len() implies #[trigger] argument_gives(
                w,
                call.args[i],
                here,
                texts[i],
            ) by {
                assert(argument_says(of.args@[i], call.args[i]));
                lemma_plain_gives(w, call.args[i]->Term_1, here, texts[i]);
            }
            lemma_asked_tells(w, p, at, texts);
            if let Ok(rows) = table(w, inputs[0], at.part(0)) {
                let ask = Ask { call, args: texts, inputs: seq![rows], site: at.part(9).site };
                assert(ask.inputs[0].to_multiset() == rows.to_multiset());
                assert(reply(w.env, ask) == reply(w.env, ask));
            }
        }
    }
}

} // verus!
