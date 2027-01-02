//! A stage that is a macro that nobody gave: a box over the rows before it, of any rows.
//!
//! The meaning says that any table may follow it (`boxed`), and of the box itself nothing is said:
//! what is proved is that the stages before and after it say what the meaning says. After it no
//! column is known, and no order. The rows that the box gives are the environment's, and a box may
//! fail the run: the proof asks of the run that each box of the module answers, with rows of fields
//! as Splunk has them ([`boxes_answer`]).
//!
//! Only ghost code but [`of_macro`].
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, columns_of, present_rows, reply, said_of_all, table as gives_table,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_arguments, nth_argument};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
use super::expression::macro_box;
#[cfg(verus_keep_ghost)]
use super::filed::{file_made, only_nothing};
#[cfg(verus_keep_ghost)]
use super::flows::goes_on;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, may_run, names, order_known,
};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command, nothing};
use super::plain::Called;
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::Stage;
#[cfg(verus_keep_ghost)]
use super::staged::{given, reached, stage_said};
use super::table::Table;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{box_node_says, lemma_box_says, plans_say};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, says_plan};
use crate::profile::{Lowers, Profile};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_each, worth};
use crate::words::BoxRows;

verus! {

// ---- What is said
/// The commands of a box of which this is said, beside the macros: their rows are any
/// (`commands.toml`).
pub(in crate::spl) open spec fn boxed_name(name: Seq<char>) -> bool {
    name == "transaction"@ || name == "timechart"@
}

/// Whether a stage is a box of which this is said.
pub(in crate::spl) open spec fn is_boxed(of: Stage) -> bool {
    of.does is Macro || of.does is Unread && boxed_name(of.name@)
}

/// The columns after a box: none is known.
pub(in crate::spl) open spec fn box_cols() -> Layout {
    Layout {
        known: Map::empty(),
        closed: false,
        clock: super::table::Clock::Column,
        arrival: false,
        elements: Map::empty(),
    }
}

/// Whether each box of a run that promises nothing of its answer answers, with rows of fields as
/// Splunk has them.
pub(in crate::spl) open spec fn boxes_answer(g: Ground, whole: Whole) -> bool {
    forall|a: Ask|
        a.call.holds is None ==> (#[trigger] (g.env.boxes)(a) matches Reply::Gives(v) && forall|
            i: int,
        |
            0 <= i < present_rows(v).len() ==> is_row(
                g,
                whole,
                box_cols(),
                columns_of(#[trigger] present_rows(v)[i]),
            ))
}

/// Whether each run that the proof is of is one.
pub(in crate::spl) open spec fn boxes_told(whole: Whole) -> bool {
    forall|g: Ground| #[trigger] (whole.runs)(g) ==> boxes_answer(g, whole)
}

/// Whether the rows of a run go by its zone and its text alone.
pub(in crate::spl) proof fn lemma_boxes_elsewhere(g: Ground, one: Whole, other: Whole)
    requires
        asks_of(g, one) == asks_of(g, other),
    ensures
        boxes_answer(g, one) == boxes_answer(g, other),
{
    assert forall|r: Record| #[trigger]
        is_row(g, one, box_cols(), r) == is_row(g, other, box_cols(), r) by {}
    if boxes_answer(g, one) {
        assert forall|a: Ask| a.call.holds is None implies (#[trigger] (g.env.boxes)(
            a,
        ) matches Reply::Gives(v) && forall|i: int|
            0 <= i < present_rows(v).len() ==> is_row(
                g,
                other,
                box_cols(),
                columns_of(#[trigger] present_rows(v)[i]),
            )) by {}
    }
    if boxes_answer(g, other) {
        assert forall|a: Ask| a.call.holds is None implies (#[trigger] (g.env.boxes)(
            a,
        ) matches Reply::Gives(v) && forall|i: int|
            0 <= i < present_rows(v).len() ==> is_row(
                g,
                one,
                box_cols(),
                columns_of(#[trigger] present_rows(v)[i]),
            )) by {}
    }
}

// ---- The plan
/// A box of any rows, over these plans, whose arguments stop no run.
pub(in crate::spl) open spec fn is_box_over(p: means::Plan, over: Seq<formal::Json>) -> bool {
    p matches means::Plan::Opaque { call, inputs, rows, sets } && {
        &&& rows == BoxRows::Any
        &&& sets is None
        &&& call.holds is None
        &&& inputs.len() == over.len()
        &&& forall|i: int| 0 <= i < over.len() ==> says_plan(over[i], #[trigger] inputs[i])
        &&& forall|i: int| 0 <= i < call.args.len() ==> never_stops(#[trigger] call.args[i])
    }
}

/// An argument that is a term which has one value wherever it is asked.
pub(in crate::spl) open spec fn never_stops(of: means::Argument) -> bool {
    of matches means::Argument::Term(_, x) && exists|v: Value| #[trigger] everywhere(x, v)
}

/// Whether a term has this value wherever it is asked.
pub(in crate::spl) open spec fn everywhere(x: means::Term, v: Value) -> bool {
    forall|w: World, at: Scope| #[trigger] gives(w, x, at, v)
}

/// Where its inputs give tables, a box of any rows gives the rows that the environment answers.
#[verifier::spinoff_prover]
proof fn lemma_box_gives(w: World, p: means::Plan, at: Scope, over: Seq<formal::Json>)
    requires
        is_box_over(p, over),
        over.len() <= 1,
        boxes_answer_here(w),
        over.len() == 1 ==> gives_table(w, p->Opaque_inputs[0], at.part(0)) is Ok,
    ensures
        gives_table(w, p, at) matches Ok(rows) && exists|a: Ask|
            a.call.holds is None && (#[trigger] (w.env.boxes)(a) matches Reply::Gives(v)
                && rows.len() == present_rows(v).len() && forall|i: int|
                0 <= i < rows.len() ==> (#[trigger] rows[i]).row == columns_of(present_rows(v)[i])),
{
    reveal(gives_table);
    reveal(opentide_semantics::meaning::tables);
    reveal(opentide_semantics::meaning::answered);
    reveal(said_of_all);
    reveal(reply);
    reveal(opentide_semantics::meaning::term);
    reveal_with_fuel(opentide_semantics::env::each, 2);
    if let means::Plan::Opaque { call, inputs, rows: how, sets } = p {
        let own = at.part(9);
        let found = opentide_semantics::meaning::tables(w, inputs, at);
        assert(found is Ok);
        let args = opentide_semantics::meaning::arguments(w, call.args, own);
        assert(args is Ok) by {
            let f = nth_argument(w, call.args, own);
            lemma_arguments(w, call.args, own);
            lemma_each(call.args.len(), f);
            assert forall|i: int| 0 <= i < call.args.len() implies (#[trigger] f(i)) is Ok by {
                assert(never_stops(call.args[i]));
                let x = call.args[i]->Term_1;
                let v = choose|v: Value| #[trigger] everywhere(x, v);
                assert(gives(w, x, own.part(i as nat), v));
                reveal(gives);
                assert(crate::told::alike(own.part(i as nat), own.part(i as nat)));
            }
        }
        let ask = Ask { call, args: args->Ok_0, inputs: found->Ok_0, site: own.site };
        assert((w.env.boxes)(ask) is Gives);
        let v = (w.env.boxes)(ask)->Gives_0;
        assert(reply(w.env, ask) == Reply::Gives(v));
        assert(how == BoxRows::Any);
        assert(gives_table(w, p, at) == opentide_semantics::meaning::answered(
            w,
            call,
            found->Ok_0,
            how,
            sets,
            own,
        ));
        let rows = gives_table(w, p, at)->Ok_0;
        assert(gives_table(w, p, at) == said_of_all(reply(w.env, ask), sets, found->Ok_0));
        assert(rows.len() == present_rows(v).len());
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).row == columns_of(
            present_rows(v)[i],
        ) by {}
    }
}

/// Whether each box that promises nothing of its answer answers here.
pub(in crate::spl) open spec fn boxes_answer_here(w: World) -> bool {
    forall|a: Ask| a.call.holds is None ==> #[trigger] (w.env.boxes)(a) is Gives
}

// ---- The stage
/// Whether the plan of a table is a box of any rows over those of these.
pub(in crate::spl) open spec fn boxes(to: Table, over: Seq<formal::Json>) -> bool {
    forall|p: means::Plan| #[trigger] says_plan(to.plan.formal(), p) ==> is_box_over(p, over)
}

/// The rows that a box gives are a table of those columns, whatever they are.
proof fn lemma_box_rows(
    g: Ground,
    whole: Whole,
    to: Table,
    rows: Seq<opentide_semantics::env::Tuple>,
    may: spec_fn(Ground, Flow) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    a: Ask,
)
    requires
        boxes_answer(g, whole),
        a.call.holds is None,
        (g.env.boxes)(a) matches Reply::Gives(v) && rows.len() == present_rows(v).len() && forall|
            i: int,
        |
            0 <= i < rows.len() ==> (#[trigger] rows[i]).row == columns_of(present_rows(v)[i]),
        to.order is Unknown,
        forall|f: Flow| f.cols == box_cols() ==> #[trigger] may(g, f),
    ensures
        flowing(g, whole, box_cols(), to.order, values, may, rows),
{
    let v = (g.env.boxes)(a)->Gives_0;
    assert forall|i: int| 0 <= i < rows.len() implies is_row(
        g,
        whole,
        box_cols(),
        (#[trigger] rows[i]).row,
    ) by {
        assert(rows[i].row == columns_of(present_rows(v)[i]));
    }
    let found = Seq::new(rows.len(), |i: int| i);
    assert(may_run(g, to.order, values, rows, found));
    assert(may(g, flow_in(box_cols(), rows, found)));
}

/// The table of a box that begins a search.
pub(in crate::spl) proof fn lemma_box_first(
    me: Lowering,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        me.elements() == Map::<Seq<char>, Seq<char>>::empty(),
        boxes_told(me.whole()),
        cols_of(to) == box_cols(),
        to.order is Unknown,
        boxes(to, Seq::empty()),
        forall|g: Ground, f: Flow| f.cols == box_cols() ==> #[trigger] may(g, f),
    ensures
        flows(me, to, may),
{
    reveal(flows);
    let whole = me.whole();
    let values = |g: Ground, r: Record| Seq::<Value>::empty();
    assert(order_known(names(me), to.order, values));
    let told = as_told(whole, box_cols(), to.order, values, may);
    assert(table_of(to.plan.formal(), names(me), told)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && told(ground(w), rows)) by {
            super::flows::lemma_given_runs(me, w);
            let g = ground(w);
            assert(boxes_answer(g, whole));
            assert(boxes_answer_here(w));
            lemma_box_gives(w, p, at, Seq::empty());
            let rows = gives_table(w, p, at)->Ok_0;
            let a = choose|a: Ask|
                a.call.holds is None && (#[trigger] (w.env.boxes)(a) matches Reply::Gives(v)
                    && rows.len() == present_rows(v).len() && forall|i: int|
                    0 <= i < rows.len() ==> (#[trigger] rows[i]).row == columns_of(
                        present_rows(v)[i],
                    ));
            lemma_box_rows(g, whole, to, rows, may, values, a);
        }
    }
}

/// The table of a box over the rows before it.
pub(in crate::spl) proof fn lemma_box_after(
    me: Lowering,
    from: Table,
    to: Table,
    before: spec_fn(Ground, Flow) -> bool,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, before),
        boxes_told(me.whole()),
        cols_of(to) == box_cols(),
        to.order is Unknown,
        boxes(to, seq![from.plan.formal()]),
        forall|g: Ground, b: Flow, f: Flow|
            #![trigger before(g, b), may(g, f)]
            before(g, b) && f.cols == box_cols() ==> may(g, f),
    ensures
        flows(me, to, may),
{
    reveal(flows);
    let (whole, cols) = (me.whole(), cols_of(from));
    let old_values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), from.order, values) && table_of(
            from.plan.formal(),
            names(me),
            as_told(whole, cols, from.order, values, before),
        );
    let old_told = as_told(whole, cols, from.order, old_values, before);
    let values = |g: Ground, r: Record| Seq::<Value>::empty();
    assert(order_known(names(me), to.order, values));
    let told = as_told(whole, box_cols(), to.order, values, may);
    assert(table_of(to.plan.formal(), names(me), told)) by {
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && told(ground(w), rows)) by {
            super::flows::lemma_given_runs(me, w);
            let g = ground(w);
            assert(boxes_answer(g, whole));
            assert(boxes_answer_here(w));
            assert(is_box_over(p, seq![from.plan.formal()]));
            let inner = p->Opaque_inputs[0];
            assert(says_plan(seq![from.plan.formal()][0], inner));
            crate::told::plans::lemma_table_of(
                w,
                from.plan.formal(),
                inner,
                at.part(0),
                names(me),
                old_told,
            );
            let under = gives_table(w, inner, at.part(0))->Ok_0;
            let b = super::flows::lemma_a_flow(
                g,
                whole,
                cols,
                from.order,
                old_values,
                before,
                under,
            );
            let flow = flow_in(cols, under, b);
            assert(before(g, flow));
            lemma_box_gives(w, p, at, seq![from.plan.formal()]);
            let rows = gives_table(w, p, at)->Ok_0;
            let a = choose|a: Ask|
                a.call.holds is None && (#[trigger] (w.env.boxes)(a) matches Reply::Gives(v)
                    && rows.len() == present_rows(v).len() && forall|i: int|
                    0 <= i < rows.len() ==> (#[trigger] rows[i]).row == columns_of(
                        present_rows(v)[i],
                    ));
            assert forall|f: Flow| f.cols == box_cols() implies #[trigger] may(g, f) by {
                assert(before(g, flow));
            }
            lemma_box_rows(g, whole, to, rows, may, values, a);
        }
        reveal(table_of);
    }
}

/// What the first stage promises where it is one.
pub(in crate::spl) open spec fn boxed_so(
    was: Lowering,
    me: Lowering,
    to: Table,
    of: Stage,
) -> bool {
    is_boxed(of) ==> {
        &&& goes_on(me, was)
        &&& cols_of(to) == box_cols() && to.order is Unknown
        &&& was.elements() == Map::<Seq<char>, Seq<char>>::empty() && boxes_told(was.whole())
            ==> flows(me, to, file_made(was.whole(), of))
    }
}

/// A box as a stage, and as the first.
pub(in crate::spl) proof fn lemma_macro_stage(
    was: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
)
    requires
        is_boxed(of),
        goes_on(was, was),
        cols_of(to) == box_cols(),
        to.order is Unknown,
        boxes(
            to,
            if first {
                Seq::empty()
            } else {
                seq![from.plan.formal()]
            },
        ),
    ensures
        stage_said(was, from, was, to, of, first),
        first ==> boxed_so(was, was, to, of),
{
    let whole = was.whole();
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) && !first && reached(whole, cols_of(from), of, may) implies flows(
        was,
        to,
        given(whole, of, first, may),
    ) by {
        assert(boxes_told(whole));
        assert(was.elements() == Map::<Seq<char>, Seq<char>>::empty()) by {
            reveal(flows);
        }
        let more = given(whole, of, first, may);
        assert forall|g: Ground, b: Flow, f: Flow|
            #![trigger may(g, b), more(g, f)]
            may(g, b) && f.cols == box_cols() implies more(g, f) by {
            lemma_boxed(asks_of(g, whole), of, first, b, f);
        }
        lemma_box_after(was, from, to, may, more);
    }
    if first && was.elements() == Map::<Seq<char>, Seq<char>>::empty() && boxes_told(whole) {
        let made = file_made(whole, of);
        assert forall|g: Ground, f: Flow| f.cols == box_cols() implies #[trigger] made(g, f) by {
            lemma_boxed(asks_of(g, whole), of, true, nothing(), f);
            assert(only_nothing()(g, nothing()));
        }
        lemma_box_first(was, to, made);
    }
}

/// Any table follows it.
proof fn lemma_boxed(
    s: super::meaning::stages::Searched,
    of: Stage,
    first: bool,
    before: Flow,
    after: Flow,
)
    requires
        is_boxed(of),
    ensures
        command(s, of, first, before, after),
{
    reveal(command);
    reveal_strlit("transaction");
    reveal_strlit("timechart");
    reveal_strlit("reverse");
    reveal_strlit("fieldformat");
    reveal_strlit("highlight");
    reveal_strlit("hilite");
    reveal_strlit("iconify");
    reveal_strlit("localop");
    reveal_strlit("noop");
    reveal_strlit("redistribute");
    reveal_strlit("require");
    reveal_strlit("rtorder");
    assert("transaction"@[0] != "fieldformat"@[0]);
    assert("timechart"@[0] != "iconify"@[0]);
    assert(super::meaning::stages::is_box(of));
}

} // verus!

/// The box of a macro that nobody gave.
#[verus_verify]
#[verus_spec(r =>
    ensures
        cols_of(r) == box_cols() && r.order is Unknown,
        boxes(r, if first { Seq::empty() } else { seq![table.plan.formal()] }),
)]
pub(super) fn of_macro(called: &Called, table: Table, first: bool) -> Table {
    let of = macro_box(called, Vec::new());
    proof! {
        assert forall|i: int| 0 <= i < of.args@.len() implies is_plain_text(
            #[trigger] of.args@[i],
        ) by {
            let given = called.given->0;
            assert(of.args@[i] == of.args@.last());
            let t = term_of(of.args@[i]);
            assert forall|w: World, at: Scope| #[trigger] worth(w, t, at, Value::Str(given@)) by {}
            assert(one_text(t, given@));
        }
    }
    over_table(of, table, first)
}

/// A box of any rows over the rows before it, or at the start.
#[verus_verify]
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of.args@.len() ==> is_plain_text(#[trigger] of.args@[i]),
    ensures
        cols_of(r) == box_cols() && r.order is Unknown,
        boxes(r, if first { Seq::empty() } else { seq![table.plan.formal()] }),
)]
fn over_table(of: Boxed, table: Table, first: bool) -> Table {
    proof_decl! { let ghost under = table.plan; }
    proof_decl! { let ghost said = of; }
    let inputs = if first { Vec::new() } else { vec![table.plan] };
    proof_decl! { let ghost over = inputs@; }
    let r = Table::unknown(Plan::boxed(of, inputs, BoxRows::Any));
    proof! {
        assert(cols_of(r).known =~= box_cols().known);
        let want = if first {
            Seq::empty()
        } else {
            seq![under.formal()]
        };
        assert forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) implies is_box_over(
            p,
            want,
        ) by {
            lemma_macro_plan(said, over, r.plan.formal(), p, want);
        }
    }
    r
}

verus! {

/// What the code writes of such a box is read as one.
proof fn lemma_macro_plan(
    of: crate::form::Boxed,
    over: Seq<Plan>,
    j: formal::Json,
    p: means::Plan,
    want: Seq<formal::Json>,
)
    requires
        says_plan(j, p),
        crate::made::nodes::is_node(
            j,
            "box"@,
            of.says().insert(1, ("inputs"@, each(over))).push(("rows"@, BoxRows::Any.formal())),
        ),
        over.len() == want.len(),
        forall|i: int| 0 <= i < over.len() ==> (#[trigger] over[i]).formal() == want[i],
        forall|i: int| 0 <= i < of.args@.len() ==> is_plain_text(#[trigger] of.args@[i]),
    ensures
        is_box_over(p, want),
{
    let node = of.says().insert(1, ("inputs"@, each(over))).push(("rows"@, BoxRows::Any.formal()));
    assert(node + Seq::<(Seq<char>, formal::Json)>::empty() =~= node);
    lemma_box_says(of, each(over), BoxRows::Any.formal(), None, j, p);
    BoxRows::Any.lemma_reads();
    crate::made::nodes::lemma_box_keys(of);
    crate::made::nodes::lemma_box_node(of.says(), each(over), BoxRows::Any.formal(), None, j);
    if let means::Plan::Opaque { call, inputs, .. } = p {
        assert forall|i: int| 0 <= i < want.len() implies says_plan(
            want[i],
            #[trigger] inputs[i],
        ) by {
            assert(each(over)->List_0[i] == over[i].formal());
        }
        assert forall|i: int| 0 <= i < call.args.len() implies never_stops(
            #[trigger] call.args[i],
        ) by {
            assert(crate::made::argument_says(of.args@[i], call.args[i]));
            assert(is_plain_text(of.args@[i]));
            let t = term_of(of.args@[i]);
            let s = choose|s: Seq<char>| #[trigger] one_text(term_of(of.args@[i]), s);
            let x = call.args[i]->Term_1;
            assert forall|w: World, at: Scope| #[trigger] gives(w, x, at, Value::Str(s)) by {
                assert(worth(w, t, at, Value::Str(s)));
            }
            assert(everywhere(x, Value::Str(s)));
        }
    }
}

/// The term of an argument that is one.
pub(in crate::spl) open spec fn term_of(of: crate::form::Argument) -> crate::form::Term {
    match of {
        crate::form::Argument::Of(t) => t,
        crate::form::Argument::Named(_, t) => t,
        _ => arbitrary(),
    }
}

/// An argument that is a term of one text.
pub(in crate::spl) open spec fn is_plain_text(of: crate::form::Argument) -> bool {
    &&& match of {
        crate::form::Argument::Of(t) => crate::made::plainly(t.formal()),
        crate::form::Argument::Named(_, _) => true,
        _ => false,
    }
    &&& exists|s: Seq<char>| #[trigger] one_text(term_of(of), s)
}

/// Whether a term is this text wherever it is asked.
pub(in crate::spl) open spec fn one_text(t: crate::form::Term, s: Seq<char>) -> bool {
    forall|w: World, at: Scope| #[trigger] worth(w, t, at, Value::Str(s))
}

} // verus!

/// The box of a command that is a box whatever it holds, over the rows before it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        cols_of(r) == box_cols() && r.order is Unknown,
        boxes(r, if first { Seq::empty() } else { seq![table.plan.formal()] }),
)]
pub(super) fn of_command(profile: &Profile, of: &Stage, table: Table, first: bool) -> Table {
    let name = of.name.as_str();
    let args = given_texts(of);
    proof_decl! { let ghost texts = args@; }
    let signature = match profile.row("command", name) {
        Some(row) => match &row.lowers {
            Lowers::Box(signature) => Some(signature),
            _ => None,
        },
        None => None,
    };
    let made = match signature {
        Some(signature) => signature.of(name, args),
        None => Boxed::new(name, Why::Unsupported, args),
    };
    proof! { assert(made.args@ == texts); }
    over_table(made, table, first)
}

/// What a command is given, each a text.
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|i: int| 0 <= i < r@.len() ==> is_plain_text(#[trigger] r@[i]),
)]
fn given_texts(of: &Stage) -> Vec<Argument> {
    let mut args: Vec<Argument> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.given@.len(),
            forall|k: int| 0 <= k < args@.len() ==> is_plain_text(#[trigger] args@[k]),
        decreases of.given@.len() - i,
    ))]
    while i < of.given.len() {
        let (name, written) = &of.given[i];
        let text = Term::text(written);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] worth(w, text, at, Value::Str(written@)) by {
                crate::told::lemma_text_worth(w, text, at, written@);
            }
            assert(one_text(text, written@));
        }
        proof_decl! { let ghost text_is = text; }
        let one = match name {
            Some(name) => Argument::Named(name.clone(), text),
            None => Argument::Of(text),
        };
        proof! {
            assert(term_of(one) == text_is);
            assert(is_plain_text(one));
        }
        args.push(one);
        i += 1;
    }
    args
}
