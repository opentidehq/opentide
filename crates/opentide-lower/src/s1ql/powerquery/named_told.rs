//! What gives rows from somewhere else than the events' own commands, and what has a name of
//! its own: boxes, a `dataset`, a plan that is shared and what a subquery found.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Ask, Reply, Scope, Stop, Table as Tuples, each};
use opentide_semantics::equation::box_is;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{
    World, columns_of, present_rows, reply, said_of_all, table as gives_table,
};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::Word as _;
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::meaning::source_at;
use super::boxed_told::is_text;
use super::flows::{
    Hunting, Knows, carries, flow_of, flows, hunted, nth_name, plain, replies, ways_of,
};
use super::meaning::{Flow, Hunted, Row, asks, boxed, holds_table};
use super::whole::{box_after, from_box};
use crate::form::{Argument, Boxed, Value as _};
use crate::made::nodes::{is_node, lemma_placed_box_says, plans_say};
use crate::made::{arguments_say, dressed, says_plan};
use crate::told::lemma_each;
use crate::told::plans::{Ground, Names, ground};
use crate::words::BoxRows;

verus! {

// ---- Names
/// A name with `::` and a number is not that of the module's last plan.
pub proof fn lemma_not_main(what: Text, index: nat)
    ensures
        nth_name(what + "::"@, index) != "main"@,
{
    reveal_strlit("::");
    reveal_strlit("main");
    lemma_decimal(index);
    let name = nth_name(what + "::"@, index);
    assert(name[what.len() as int] == ':');
    assert(name.len() >= what.len() + 3);
    if name == "main"@ {
        assert("main"@[0] != ':');
        assert("main"@[1] != ':');
    }
}

// ---- Boxes
/// `any` is read as it is written.
proof fn lemma_any_rows()
    ensures
        opentide_semantics::form::word_of::<BoxRows>(BoxRows::Any.formal()) == Some(BoxRows::Any),
{
    reveal_strlit("each");
    reveal_strlit("some");
    reveal_strlit("any");
    assert forall|other: BoxRows| #[trigger] other.word() == BoxRows::Any.word() implies other
        == BoxRows::Any by {
        assert("each"@[0] != "any"@[0]);
        assert("some"@[0] != "any"@[0]);
    }
    assert(opentide_semantics::json::value_of(BoxRows::Any.formal()) == BoxRows::Any.word());
    opentide_semantics::alike::lemma_word(BoxRows::Any, BoxRows::Any.formal());
}

/// A text is worth itself.
proof fn lemma_constant_gives(w: World, x: means::Term, at: Scope)
    requires
        x is Const,
    ensures
        opentide_semantics::meaning::term(w, x, at) == Ok::<Value, Stop>(x->Const_0),
{
    reveal(opentide_semantics::meaning::term);
}

/// A box of one text has it as its argument.
#[verifier::spinoff_prover]
proof fn lemma_argued(w: World, args: Seq<means::Argument>, at: Scope, v: Value)
    requires
        args.len() == 1,
        args[0] matches means::Argument::Term(_, x) && x == means::Term::Const(v),
    ensures
        opentide_semantics::meaning::arguments(w, args, at) == Ok::<Seq<Value>, Stop>(seq![v]),
{
    reveal(opentide_semantics::meaning::arguments);
    if let means::Argument::Term(_, x) = args[0] {
        lemma_constant_gives(w, x, at.part(0));
    }
    assert forall|f: spec_fn(int) -> opentide_semantics::env::Fate<Value>|
        f(0) == Ok::<Value, Stop>(v) implies #[trigger] each(1, f) == Ok::<Seq<Value>, Stop>(
        seq![v],
    ) by {
        lemma_each(1, f);
        assert(each(1, f)->Ok_0 =~= seq![v]);
    }
}

/// Whether rows are what the engine answers of a text over these tables.
spec fn answered_rows(w: World, text: Text, found: Seq<Tuples>, rows: Tuples) -> bool {
    exists|a: Ask|
        {
            &&& a.args == seq![Value::Str(text)]
            &&& a.inputs == found
            &&& #[trigger] (w.env.boxes)(a) matches Reply::Gives(v)
            &&& rows.len() == present_rows(v).len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> (#[trigger] rows[i]).row == columns_of(present_rows(v)[i])
        }
}

/// A box of a text, of any rows, gives what the engine answers, wherever the tables under it give
/// one.
#[verifier::spinoff_prover]
proof fn lemma_box_gives(
    w: World,
    p: means::Plan,
    at: Scope,
    of: Boxed,
    arg: Argument,
    text: Text,
    found: Seq<Tuples>,
)
    requires
        p matches means::Plan::Opaque { call, inputs, rows, sets } && {
            &&& crate::made::box_says(of, call)
            &&& rows == BoxRows::Any
            &&& sets is None
            &&& opentide_semantics::meaning::tables(w, inputs, at) == Ok::<Seq<Tuples>, Stop>(found)
        },
        of.args@ == seq![arg],
        is_text(arg, text),
        of.on_failure is None,
        replies(w.env),
    ensures
        gives_table(w, p, at) matches Ok(rows) && answered_rows(w, text, found, rows),
{
    box_is(w, p, at);
    if let means::Plan::Opaque { call, inputs, rows, sets } = p {
        assert(arguments_say(of.args@, call.args));
        assert(crate::made::argument_says(of.args@[0], call.args[0]));
        lemma_argued(w, call.args, at.part(9), Value::Str(text));
        reveal(opentide_semantics::meaning::answered);
        reveal(opentide_semantics::meaning::said_of_all);
        reveal(opentide_semantics::meaning::reply);
        let a = Ask { call, args: seq![Value::Str(text)], inputs: found, site: at.part(9).site };
        assert(!((w.env.boxes)(a) is Fails));
        assert(gives_table(w, p, at) == said_of_all(reply(w.env, a), None, found));
    }
}

/// Those rows are what the meaning says of a box.
proof fn lemma_is_boxed(
    w: World,
    s: Hunted,
    at: ByteSpan,
    found: Seq<Tuples>,
    before: Seq<Flow>,
    rows: Tuples,
)
    requires
        s.env == w.env,
        answered_rows(w, source_at(s.query, at), found, rows),
        found.len() == before.len(),
        forall|i: int| 0 <= i < found.len() ==> holds_table(#[trigger] found[i], before[i]),
    ensures
        boxed(s, at, before, flow_of(s, super::flows::new_table(true), rows)),
{
    let f = flow_of(s, super::flows::new_table(true), rows);
    let text = source_at(s.query, at);
    let a = choose|a: Ask|
        {
            &&& a.args == seq![Value::Str(text)]
            &&& a.inputs == found
            &&& #[trigger] (w.env.boxes)(a) matches Reply::Gives(v)
            &&& rows.len() == present_rows(v).len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> (#[trigger] rows[i]).row == columns_of(present_rows(v)[i])
        };
    let v = (w.env.boxes)(a)->Gives_0;
    assert(asks(s, at, before, a));
    let said = present_rows(v).map_values(
        |r: Value| Row { cols: columns_of(r), rank: Seq::empty() },
    );
    assert(f.rows =~= said) by {
        assert forall|i: int| 0 <= i < f.rows.len() implies #[trigger] f.rows[i] == said[i] by {
            assert(f.rows[i].rank =~= Seq::empty());
            assert(f.rows[i].cols == rows[i].row);
        }
    }
    assert(ways_of(s, super::flows::new_table(true)) =~= Seq::empty());
    assert forall|i: int| 0 <= i < f.rows.len() implies (#[trigger] f.rows[i]).rank.len() == 0 by {
        assert(f.rows[i].rank =~= Seq::empty());
    }
}

/// The box of a source: what the engine answers over no table.
pub proof fn lemma_box_source(
    to: formal::Json,
    bare: formal::Json,
    of: Boxed,
    arg: Argument,
    place: ByteSpan,
    names: Names,
    hunt: Hunting,
)
    requires
        is_node(
            bare,
            "box"@,
            of.says().insert(1, ("inputs"@, formal::Json::List(Seq::empty()))).push(
                ("rows"@, BoxRows::Any.formal()),
            ),
        ),
        dressed(to, bare),
        of.args@ == seq![arg],
        is_text(arg, source_at(hunt.query, place)),
        of.on_failure is None,
        forall|g: Ground| #[trigger] (names.given)(g) ==> replies(g.env),
    ensures
        flows(to, names, hunt, super::flows::new_table(true), from_box(place)),
{
    reveal(flows);
    let known = super::flows::new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && from_box(place)(
        hunted(ground(w), hunt),
        flow_of(hunted(ground(w), hunt), known, rows),
    )) by {
        let inputs = formal::Json::List(Seq::empty());
        lemma_any_rows();
        lemma_placed_box_says(of, inputs, BoxRows::Any.formal(), None, bare, to, to, p);
        assert((names.given)(ground(w)));
        if let means::Plan::Opaque { call, inputs: under, rows, sets } = p {
            assert(under.len() == 0);
            assert(opentide_semantics::meaning::tables(w, under, at) == Ok::<Seq<Tuples>, Stop>(
                Seq::empty(),
            )) by {
                reveal(opentide_semantics::meaning::tables);
                assert forall|f: spec_fn(int) -> opentide_semantics::env::Fate<Tuples>| #[trigger]
                    each(0, f) == Ok::<Seq<Tuples>, Stop>(Seq::empty()) by {}
            }
            lemma_box_gives(w, p, at, of, arg, source_at(hunt.query, place), Seq::empty());
        }
        lemma_is_boxed(
            w,
            hunted(ground(w), hunt),
            place,
            Seq::empty(),
            Seq::empty(),
            gives_table(w, p, at)->Ok_0,
        );
    }
}

/// The box of a command: what the engine answers over the plan before it.
pub proof fn lemma_box_over(
    to: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    of: Boxed,
    arg: Argument,
    place: ByteSpan,
    names: Names,
    hunt: Hunting,
    k: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(from, names, hunt, k, may),
        is_node(
            bare,
            "box"@,
            of.says().insert(1, ("inputs"@, formal::Json::List(seq![from]))).push(
                ("rows"@, BoxRows::Any.formal()),
            ),
        ),
        dressed(to, bare),
        of.args@ == seq![arg],
        is_text(arg, source_at(hunt.query, place)),
        of.on_failure is None,
        forall|g: Ground| #[trigger] (names.given)(g) ==> replies(g.env),
    ensures
        flows(to, names, hunt, super::flows::new_table(true), box_after(place, may)),
{
    reveal(flows);
    let known = super::flows::new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && box_after(place, may)(
        hunted(ground(w), hunt),
        flow_of(hunted(ground(w), hunt), known, rows),
    )) by {
        let s = hunted(ground(w), hunt);
        let inputs = formal::Json::List(seq![from]);
        lemma_any_rows();
        lemma_placed_box_says(of, inputs, BoxRows::Any.formal(), None, bare, to, to, p);
        assert((names.given)(ground(w)));
        if let means::Plan::Opaque { call, inputs: under, rows, sets } = p {
            assert(under.len() == 1 && says_plan(from, under[0])) by {
                assert(seq![from][0] == from);
            }
            let q = under[0];
            let found = gives_table(w, q, at.part(0));
            assert(plain(at.part(0)));
            assert(found is Ok && may(s, flow_of(s, k, found->Ok_0)));
            assert(opentide_semantics::meaning::tables(w, under, at) == Ok::<Seq<Tuples>, Stop>(
                seq![found->Ok_0],
            )) by {
                reveal(opentide_semantics::meaning::tables);
                assert forall|f: spec_fn(int) -> opentide_semantics::env::Fate<Tuples>|
                    f(0) == found implies #[trigger] each(1, f) == Ok::<Seq<Tuples>, Stop>(
                    seq![found->Ok_0],
                ) by {
                    lemma_each(1, f);
                    assert(each(1, f)->Ok_0 =~= seq![found->Ok_0]);
                }
            }
            let (rows, before) = (found->Ok_0, flow_of(s, k, found->Ok_0));
            lemma_box_gives(w, p, at, of, arg, source_at(hunt.query, place), seq![rows]);
            assert(holds_table(rows, before));
            lemma_is_boxed(w, s, place, seq![rows], seq![before], gives_table(w, p, at)->Ok_0);
            assert(may(s, before));
        }
    }
}

} // verus!
