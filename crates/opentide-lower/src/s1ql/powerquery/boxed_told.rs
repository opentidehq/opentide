//! What a box gives in place of a value, and that it is what [`drafted`] says of an aggregate whose
//! value nobody can compute: of one group, one value, which nothing is said of.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt;
use opentide_semantics::env::{
    Ask, Fate, Reply, RunId, Scope, Site, Table as Tuples, each as each_fate,
};
use opentide_semantics::meaning::{World, term as value_of_term, visible};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_arguments, lemma_box, nth_argument};
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::{Depends, OnFailure, Repeats};
use vstd::prelude::*;

use super::super::meaning::{source_at, steady};
use super::flows::{Hunting, Knows, carries, flow_of, found_at, given_of, hunted, plain, replies};
use super::group_told::{aggs_named, aggs_say, all_set, becomes, drafted, read_off, says_agg};
use super::meaning::groups::{allowed, asks_of, unsaid};
use crate::form::{Aggregate, Argument, Boxed, Term, Value as _};
use crate::made::{argument_says, box_says, dressed, lemma_dressed_term, plainly, says_term};
use crate::told::plans::{Names, ground};
use crate::told::{alike, gives as term_gives, lemma_each, lemma_plain_gives, worth};

verus! {

/// Whether a value is what the engine answers when it is asked a text on a row.
pub open spec fn answers(w: World, text: Text, row: Record, v: Value) -> bool {
    exists|a: Ask|
        a.args == seq![Value::Str(text), Value::Map(visible(row))] && a.inputs == Seq::<
            Tuples,
        >::empty() && #[trigger] (w.env.boxes)(a) == Reply::Gives(v)
}

/// The value that the box of a text has on a row.
pub open spec fn boxed_value(w: World, of: Term, text: Text, row: Record) -> Value {
    choose|v: Value| #[trigger]
        becomes(w, Some(of), Seq::empty(), row, v) && answers(w, text, row, v)
}

/// Whether a term has one value on each row: what the engine answers of this text.
pub open spec fn has_one(names: Names, of: Term, text: Text) -> bool {
    forall|w: World, column: Text, row: Record|
        carries(w, names) ==> #[trigger] becomes(
            w,
            Some(of),
            column,
            row,
            boxed_value(w, of, text, row),
        ) && answers(w, text, row, boxed_value(w, of, text, row))
}

/// Whether an argument is a text, if the definition reads it.
pub open spec fn is_text(of: Argument, text: Text) -> bool {
    of matches Argument::Of(t) && plainly(t.formal()) && forall|x: means::Term| #[trigger]
        says_term(t.formal(), x) ==> x == means::Term::Const(Value::Str(text))
}

/// What a box says of a row: one answer, wherever in the module it is asked (`steady`).
spec fn said_of(w: World, name: Text, text: Text, row: Record) -> Value {
    let call = means::Opaque {
        name,
        args: Seq::empty(),
        reads: Depends::Outside,
        repeats: Repeats::Never,
        on_failure: None::<OnFailure>,
        holds: None,
    };
    let site = Site { run: RunId::Nth(0), way: Seq::empty() };
    let args = seq![Value::Str(text), Value::Map(visible(row))];
    match (w.env.boxes)(Ask { call, args, inputs: Seq::empty(), site }) {
        Reply::Gives(v) => v,
        Reply::Fails(_) => Value::Missing,
    }
}

/// The box of a text and a row gives that.
proof fn lemma_said_of(w: World, call: means::Opaque, text: Text, at: Scope)
    requires
        steady(w.env),
        replies(w.env),
        call.reads is Outside,
        call.on_failure is None,
        call.holds is None,
        call.args.len() == 2,
        call.args[0] == means::Argument::Term(None, means::Term::Const(Value::Str(text))),
        call.args[1] is Row,
    ensures
        term_gives(w, means::Term::Opaque(call), at, said_of(w, call.name, text, at.row)),
{
    reveal(term_gives);
    let x = means::Term::Opaque(call);
    let v = said_of(w, call.name, text, at.row);
    let args = seq![Value::Str(text), Value::Map(visible(at.row))];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (value_of_term(
        w,
        x,
        here,
    ) matches Ok(u) && u == v) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(args.len(), f);
        reveal(value_of_term);
        reveal(opentide_semantics::meaning::reply);
        lemma_arguments(w, call.args, here);
        assert(f(0) == Fate::<Value>::Ok(args[0])) by {
            let t = call.args[0]->Term_1;
            lemma_plain_gives(w, t, here.part(0), Value::Str(text));
            reveal(term_gives);
            assert(alike(here.part(0), here.part(0)));
        }
        assert(f(1) == Fate::<Value>::Ok(args[1]));
        if let Ok(of) = each_fate(args.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == args[i] by {
                assert(f(i) == Fate::<Value>::Ok(of[i]));
                assert(i == 0 || i == 1);
            }
            assert(of =~= args);
            let plain = means::Opaque {
                name: call.name,
                args: Seq::empty(),
                reads: Depends::Outside,
                repeats: Repeats::Never,
                on_failure: None::<OnFailure>,
                holds: None,
            };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

/// That is an answer of the engine's.
proof fn lemma_answers(w: World, name: Text, text: Text, row: Record)
    requires
        replies(w.env),
    ensures
        answers(w, text, row, said_of(w, name, text, row)),
{
    let call = means::Opaque {
        name,
        args: Seq::empty(),
        reads: Depends::Outside,
        repeats: Repeats::Never,
        on_failure: None::<OnFailure>,
        holds: None,
    };
    let site = Site { run: RunId::Nth(0), way: Seq::empty() };
    let args = seq![Value::Str(text), Value::Map(visible(row))];
    let a = Ask { call, args, inputs: Seq::empty(), site };
    assert(!((w.env.boxes)(a) is Fails));
    assert((w.env.boxes)(a) == Reply::Gives(said_of(w, name, text, row)));
}

/// So the box of an aggregate has one value on each row.
pub proof fn lemma_has_one(
    names: Names,
    r: Term,
    bare: Term,
    of: Boxed,
    arg: Argument,
    text: Text,
    speaks: Text,
)
    requires
        names.given == given_of(speaks),
        dressed(r.formal(), bare.formal()),
        forall|x: means::Term| #[trigger]
            says_term(bare.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
        of.args@ == seq![arg, Argument::Row],
        of.reads is None,
        of.on_failure is None,
        is_text(arg, text),
    ensures
        has_one(names, r, text),
{
    assert forall|w: World, column: Text, row: Record| carries(w, names) implies #[trigger] becomes(
        w,
        Some(r),
        column,
        row,
        boxed_value(w, r, text, row),
    ) && answers(w, text, row, boxed_value(w, r, text, row)) by {
        assert((names.given)(ground(w)));
        let v = said_of(w, of.name@, text, row);
        lemma_answers(w, of.name@, text, row);
        assert forall|here: Scope| plain(here) && here.row == row implies #[trigger] worth(
            w,
            r,
            here,
            v,
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies term_gives(
                w,
                x,
                here,
                v,
            ) by {
                lemma_dressed_term(r.formal(), bare.formal(), x);
                let call = x->Opaque_0;
                assert(box_says(of, call));
                assert(argument_says(of.args@[0], call.args[0]));
                assert(argument_says(of.args@[1], call.args[1]));
                lemma_said_of(w, call, text, here);
            }
        }
        assert(becomes(w, Some(r), Seq::empty(), row, v));
        assert(becomes(w, Some(r), Seq::empty(), row, boxed_value(w, r, text, row)));
    }
}

/// An aggregate that is not allowed is such a box, and no column of the node.
pub proof fn lemma_drafted_box(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    r: Term,
)
    requires
        has_one(names, r, source_at(of.query, agg.at)),
        !(agg.gives is Count || agg.gives is Sum),
        forall|w: World, rows: Tuples|
            !#[trigger] allowed(flow_of(hunted(ground(w), of), k, rows), agg),
    ensures
        drafted(names, of, terms, k, agg, n, Seq::empty(), Seq::empty(), Some(r)),
{
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(Seq::<Aggregate>::empty(), ms)]
        carries(w, names) && found_at(w, terms, found) && aggs_say(
            Seq::<Aggregate>::empty(),
            ms,
        ) implies aggs_named(ms).no_duplicates() && says_agg(
        w,
        hunted(ground(w), of),
        k,
        agg,
        found,
        Seq::empty(),
        ms,
        Some(r),
    ) by {
        assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
            read_off(w, Seq::empty(), ms, rows, members, row) implies exists|v: Value| #[trigger]
            becomes(w, Some(r), agg.column@, row, v) && !allowed(
                flow_of(hunted(ground(w), of), k, rows),
                agg,
            ) && unsaid(hunted(ground(w), of), agg, row, v) by {
            let text = source_at(of.query, agg.at);
            let v = boxed_value(w, r, text, row);
            assert(becomes(w, Some(r), agg.column@, row, v));
            assert(!allowed(flow_of(hunted(ground(w), of), k, rows), agg));
            let a = choose|a: Ask|
                a.args == seq![Value::Str(text), Value::Map(visible(row))] && a.inputs == Seq::<
                    Tuples,
                >::empty() && #[trigger] (w.env.boxes)(a) == Reply::Gives(v);
            assert(asks_of(hunted(ground(w), of), agg, row, a));
        }
    }
}

} // verus!
