//! What gives rows from somewhere else than the events' own commands, and what has a name of
//! its own: boxes, a `dataset`, a plan that is shared and what a subquery found.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Stop, Table as Tuples, each};
use opentide_semantics::equation::box_is;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::Word as _;
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::flows::{
    Hunting, Knows, carries, flow_of, flows, hunted, nth_name, plain, replies, ways_of,
};
use super::meaning::{Flow, Hunted, boxed};
use super::whole::{box_after, from_box};
use crate::form::{Argument, Boxed, Value as _};
use crate::made::nodes::{is_node, lemma_placed_box_says, plans_say};
use crate::made::{arguments_say, dressed, plainly, says_plan, says_term};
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
/// Whether an argument of a box is a text, which every run can say.
pub open spec fn is_constant(of: Argument) -> bool {
    of matches Argument::Of(t) && plainly(t.formal()) && forall|x: means::Term| #[trigger]
        says_term(t.formal(), x) ==> x is Const
}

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
        opentide_semantics::meaning::term(w, x, at) is Ok,
{
    reveal(opentide_semantics::meaning::term);
}

/// A box of one text has its argument.
#[verifier::spinoff_prover]
proof fn lemma_argued(w: World, args: Seq<means::Argument>, at: Scope)
    requires
        args.len() == 1,
        args[0] matches means::Argument::Term(_, x) && x is Const,
    ensures
        opentide_semantics::meaning::arguments(w, args, at) is Ok,
{
    reveal(opentide_semantics::meaning::arguments);
    if let means::Argument::Term(_, x) = args[0] {
        lemma_constant_gives(w, x, at.part(0));
    }
    assert forall|f: spec_fn(int) -> opentide_semantics::env::Fate<Value>|
        f(0) is Ok implies (#[trigger] each(1, f)) is Ok by {
        lemma_each(1, f);
    }
}

/// A box of a text, of any rows, gives a table wherever the tables under it do.
#[verifier::spinoff_prover]
proof fn lemma_box_gives(
    w: World,
    p: means::Plan,
    at: Scope,
    of: Boxed,
    arg: Argument,
    found: Seq<Tuples>,
)
    requires
        p matches means::Plan::Opaque { call, inputs, rows, sets } && {
            &&& crate::made::box_says(of, call)
            &&& rows == BoxRows::Any
            &&& opentide_semantics::meaning::tables(w, inputs, at) == Ok::<Seq<Tuples>, Stop>(
                found,
            )
        },
        of.args@ == seq![arg],
        is_constant(arg),
        of.on_failure is None,
        replies(w.env),
    ensures
        gives_table(w, p, at) is Ok,
{
    box_is(w, p, at);
    if let means::Plan::Opaque { call, inputs, rows, sets } = p {
        assert(arguments_say(of.args@, call.args));
        assert(crate::made::argument_says(of.args@[0], call.args[0]));
        lemma_argued(w, call.args, at.part(9));
        reveal(opentide_semantics::meaning::answered);
        reveal(opentide_semantics::meaning::said_of_all);
        reveal(opentide_semantics::meaning::reply);
    }
}

/// Any rows are what a box gives.
proof fn lemma_is_boxed(s: Hunted, rows: Tuples)
    ensures
        boxed(flow_of(s, super::flows::new_table(true), rows)),
{
    let f = flow_of(s, super::flows::new_table(true), rows);
    assert(ways_of(s, super::flows::new_table(true)) =~= Seq::empty());
    assert forall|i: int| 0 <= i < f.rows.len() implies (#[trigger] f.rows[i]).rank.len() == 0 by {
        assert(f.rows[i].rank =~= Seq::empty());
    }
}

/// The box of a source: any rows.
pub proof fn lemma_box_source(
    to: formal::Json,
    bare: formal::Json,
    of: Boxed,
    arg: Argument,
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
        is_constant(arg),
        of.on_failure is None,
        forall|g: Ground| #[trigger] (names.given)(g) ==> replies(g.env),
    ensures
        flows(to, names, hunt, super::flows::new_table(true), from_box()),
{
    reveal(flows);
    let known = super::flows::new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && from_box()(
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
                assert forall|f: spec_fn(int) -> opentide_semantics::env::Fate<Tuples>|
                    #[trigger] each(0, f) == Ok::<Seq<Tuples>, Stop>(Seq::empty()) by {}
            }
            lemma_box_gives(w, p, at, of, arg, Seq::empty());
        }
        lemma_is_boxed(hunted(ground(w), hunt), gives_table(w, p, at)->Ok_0);
    }
}

/// The box of a command, over the plan before it: any rows.
pub proof fn lemma_box_over(
    to: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    of: Boxed,
    arg: Argument,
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
        is_constant(arg),
        of.on_failure is None,
        forall|g: Ground| #[trigger] (names.given)(g) ==> replies(g.env),
    ensures
        flows(to, names, hunt, super::flows::new_table(true), box_after(may)),
{
    reveal(flows);
    let known = super::flows::new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && box_after(may)(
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
            lemma_box_gives(w, p, at, of, arg, seq![found->Ok_0]);
        }
        lemma_is_boxed(s, gives_table(w, p, at)->Ok_0);
    }
}

} // verus!
