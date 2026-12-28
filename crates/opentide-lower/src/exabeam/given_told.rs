//! The lemmas inside `given`: how its filter and its box are read.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Ask, Env, Fate, Reply, Scope, Table, each, each_row};
use opentide_semantics::formed::admits;
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{
    World, added, columns_of, kept_of_answer, present_rows, some_row_has, table,
};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_arguments, lemma_const, lemma_field};
use opentide_semantics::value::{Record, Text, Value, in_order};
use vstd::prelude::*;

use super::given::{
    How, May, all_in_order, gives_so, is_orderly, is_read, never_stops, orderly, reads_plainly,
    rows_of, setting, steps, then,
};
use super::meaning::Named;
use super::results::{Row, Setting};
use crate::form::{Argument, Boxed, Predicate, Term, Value as _};
use crate::made::nodes::{is_node, lemma_ref_says};
use crate::made::{lemma_there, plainly, says, says_plan, says_term};
use crate::session::refers;
use crate::told::applied::{lemma_filter_in_order, lemma_over_in_order};
use crate::told::rows::{lemma_filter_within, within};
use crate::told::{kept, lemma_each, true_when};
use crate::words::BoxRows;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A written reference to a plan is read as one.
pub(super) proof fn lemma_reads_ref(r: Json, name: Text, p: means::Plan)
    requires
        refers(r, name),
        says_plan(r, p),
    ensures
        p == (means::Plan::Ref { plan: name }),
{
    letters!["node" "ref" "plan"];
    let all = seq![("node"@, Json::Str("ref"@))] + seq![("plan"@, Json::Str(name))];
    lemma_there(all, 0);
    lemma_there(all, 1);
    assert(opentide_semantics::canonical::get(r, "node"@) == opentide_semantics::canonical::member(
        all,
        "node"@,
    ));
    assert(opentide_semantics::canonical::get(r, "plan"@) == opentide_semantics::canonical::member(
        all,
        "plan"@,
    ));
    lemma_ref_says(r, p);
}

/// Where a filter reads its predicate, that is true of the rows that are found.
pub(super) proof fn lemma_filter_reads(
    meets: Predicate,
    how: How,
    finds: spec_fn(Setting, Record) -> bool,
    condition: means::Predicate,
    w: World,
    at: Scope,
)
    requires
        is_read(how, w, at),
        says(meets.formal(), condition),
        forall|w: World, here: Scope|
            is_read(how, w, here) ==> #[trigger] true_when(
                w,
                meets,
                here,
                finds(setting(how, w, here), here.row),
            ),
    ensures
        forall|here: Scope|
            within(here, at) ==> #[trigger] crate::told::tells(
                w,
                condition,
                here,
                finds(setting(how, w, at), here.row),
            ),
{
    assert forall|here: Scope| within(here, at) implies #[trigger] crate::told::tells(
        w,
        condition,
        here,
        finds(setting(how, w, at), here.row),
    ) by {
        assert(is_read(how, w, here));
        assert(setting(how, w, here) == setting(how, w, at));
        assert(true_when(w, meets, here, finds(setting(how, w, here), here.row)));
    }
}

/// A filter keeps, of the rows of its input, those that are found.
pub(super) proof fn lemma_filter_steps(
    how: How,
    by: Seq<Named>,
    finds: spec_fn(Setting, Record) -> bool,
    of: spec_fn(Row) -> bool,
    kept_by: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
    p: means::Plan,
    w: World,
    at: Scope,
)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope|
            within(here, at) ==> #[trigger] crate::told::tells(
                w,
                condition,
                here,
                finds(setting(how, w, at), here.row),
            ),
        forall|one: Row| #[trigger] of(one) == finds(setting(how, w, at), one.row),
        forall|before: Seq<Row>| #[trigger] kept_by(setting(how, w, at), before, before.filter(of)),
    ensures
        steps((p, w, at), (*p->Filter_input, w, at.part(0)), by, by, setting(how, w, at), kept_by),
{
    let s = setting(how, w, at);
    let holds = |row: Record| finds(s, row);
    let q = *p->Filter_input;
    lemma_filter_within(w, p, at, holds);
    if let Ok(before) = table(w, q, at.part(0)) {
        if all_in_order(before) {
            lemma_kept_rows(w.env, by, before, holds, of);
            assert(kept_by(s, rows_of(w.env, by, before), rows_of(w.env, by, before).filter(of)));
        }
    }
}

/// A plan that does a step to what may come gives what may come of the step.
pub(super) proof fn lemma_gives_then(
    of: (means::Plan, World, Scope),
    input: (means::Plan, World, Scope),
    how: How,
    by: Seq<Named>,
    may: May,
    step: spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool,
)
    requires
        gives_so(input.0, how, input.1, input.2, by, may),
        of.1.env == input.1.env,
        setting(how, input.1, input.2) == setting(how, of.1, of.2),
        steps(of, input, by, by, setting(how, of.1, of.2), step),
    ensures
        gives_so(of.0, how, of.1, of.2, by, then(may, step)),
{
    let before = rows_of(input.1.env, by, table(input.1, input.0, input.2)->Ok_0);
    assert(may(setting(how, of.1, of.2), before));
}

/// The rows that a filter keeps are in order as they were, and each is sorted as it was.
pub(super) proof fn lemma_kept_rows(
    e: Env,
    by: Seq<Named>,
    t: Table,
    holds: spec_fn(Record) -> bool,
    of: spec_fn(Row) -> bool,
)
    requires
        all_in_order(t),
        forall|one: Row| #[trigger] of(one) == holds(one.row),
    ensures
        all_in_order(kept(t, holds)),
        rows_of(e, by, kept(t, holds)) == rows_of(e, by, t).filter(of),
    decreases t.len(),
{
    reveal(Seq::filter);
    if t.len() == 0 {
        assert(rows_of(e, by, kept(t, holds)) =~= rows_of(e, by, t).filter(of));
    } else {
        let rest = t.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies in_order((#[trigger] rest[i]).row) by {
            assert(rest[i] == t[i]);
        }
        lemma_kept_rows(e, by, rest, holds, of);
        let last = t.last();
        assert(in_order(t[t.len() - 1].row));
        assert(rows_of(e, by, t).drop_last() =~= rows_of(e, by, rest));
        assert(of(rows_of(e, by, t).last()) == holds(last.row));
        if holds(last.row) {
            let before = kept(rest, holds);
            assert(kept(t, holds) == before.push(last));
            assert forall|i: int| 0 <= i < before.push(last).len() implies in_order(
                (#[trigger] before.push(last)[i]).row,
            ) by {
                if i < before.len() {
                    assert(before.push(last)[i] == before[i]);
                }
            }
            assert(rows_of(e, by, before.push(last)) =~= rows_of(e, by, before).push(
                rows_of(e, by, t).last(),
            ));
        } else {
            assert(kept(t, holds) == kept(rest, holds));
        }
    }
}

/// The inputs that a box is written with are under that name.
pub(super) proof fn lemma_inputs_said(of: Boxed, inputs: Json, rows: Json, node: Json)
    requires
        is_node(node, "box"@, of.says().insert(1, ("inputs"@, inputs)).push(("rows"@, rows))),
    ensures
        opentide_semantics::canonical::get(node, "inputs"@) == Some(inputs),
{
    letters!["node" "box" "args" "why" "reads" "same_answer" "on_failure" "inputs" "rows"];
    let members = of.says().insert(1, ("inputs"@, inputs)).push(("rows"@, rows));
    let all = seq![("node"@, Json::Str("box"@))] + members;
    assert(of.says().len() >= 3 && of.says().len() <= 6);
    assert forall|n: int| 2 < n < all.len() implies (#[trigger] all[n]).0 != "inputs"@ by {
        if n < all.len() - 1 {
            assert(all[n] == of.says()[n - 2]);
        }
    }
    lemma_there(all, 2);
    assert(opentide_semantics::canonical::get(node, "inputs"@)
        == opentide_semantics::canonical::member(all, "inputs"@));
}

/// One input has one table.
pub(super) proof fn lemma_one_input(w: World, of: Seq<means::Plan>, at: Scope, found: Table)
    requires
        of.len() == 1,
        table(w, of[0], at.part(0)) == Ok::<Table, opentide_semantics::env::Stop>(found),
    ensures
        opentide_semantics::meaning::tables(w, of, at) == Ok::<
            Seq<Table>,
            opentide_semantics::env::Stop,
        >(seq![found]),
{
    reveal(opentide_semantics::meaning::tables);
    let f = |i: int|
        if 0 <= i < of.len() {
            table(w, of[i], at.part(i as nat))
        } else {
            Ok(Seq::empty())
        };
    assert(f(0) == Ok::<Table, opentide_semantics::env::Stop>(found));
    lemma_each(1, f);
    assert(each(1, f) is Ok);
    assert(each(1, f)->Ok_0 =~= seq![found]);
}

/// The arguments of a box that stops no run are read.
pub(super) proof fn lemma_box_reads(w: World, of: Boxed, call: means::Opaque, at: Scope)
    requires
        never_stops(of),
        crate::made::box_says(of, call),
    ensures
        opentide_semantics::meaning::arguments(w, call.args, at) is Ok,
{
    lemma_arguments(w, call.args, at);
    let f = opentide_semantics::spelled::nth_argument(w, call.args, at);
    assert forall|i: int| 0 <= i < call.args.len() implies (#[trigger] f(i)) is Ok by {
        assert(reads_plainly(of.args@[i]));
        assert(crate::made::argument_says(of.args@[i], call.args[i]));
        if let means::Argument::Term(_, x) = call.args[i] {
            match x {
                means::Term::Field(name, side) => lemma_field(w, name, side, at.part(i as nat)),
                means::Term::Const(v) => lemma_const(w, v, at.part(i as nat)),
                _ => {},
            }
        }
    }
    lemma_each(call.args.len(), f);
}

/// A box of one text is asked with that text.
pub(super) proof fn lemma_box_asks(
    w: World,
    of: Boxed,
    call: means::Opaque,
    written: Term,
    form: Text,
    at: Scope,
)
    requires
        of.args@ == seq![Argument::Of(written)],
        plainly(written.formal()),
        forall|x: means::Term| #[trigger]
            says_term(written.formal(), x) ==> x == means::Term::Const(Value::Str(form)),
        crate::made::box_says(of, call),
    ensures
        opentide_semantics::meaning::arguments(w, call.args, at) == Ok::<
            Seq<Value>,
            opentide_semantics::env::Stop,
        >(seq![Value::Str(form)]),
{
    assert(crate::made::argument_says(of.args@[0], call.args[0]));
    let x = call.args[0]->Term_1;
    assert(says_term(written.formal(), x));
    lemma_arguments(w, call.args, at);
    let f = opentide_semantics::spelled::nth_argument(w, call.args, at);
    lemma_const(w, Value::Str(form), at.part(0));
    assert(f(0) == Ok::<Value, opentide_semantics::env::Stop>(Value::Str(form)));
    lemma_each(1, f);
    assert(each(1, f) is Ok);
    assert(each(1, f)->Ok_0 =~= seq![Value::Str(form)]);
}

/// A box over tables whose rows may be any answers with the rows that come of all of them.
pub(super) proof fn lemma_box_all(
    w: World,
    call: means::Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
    args: Seq<Value>,
)
    requires
        rows is Any,
        opentide_semantics::meaning::arguments(w, call.args, at) == Ok::<
            Seq<Value>,
            opentide_semantics::env::Stop,
        >(args),
    ensures
        opentide_semantics::meaning::answered(w, call, inputs, rows, names, at)
            == opentide_semantics::meaning::said_of_all(
            opentide_semantics::meaning::reply(w.env, Ask { call, args, inputs, site: at.site }),
            names,
            inputs,
        ),
{
    reveal(opentide_semantics::meaning::answered);
}

/// Rows of which each step gives rows in order, or stops its row alone, are in order.
pub(super) proof fn lemma_each_in_order(n: nat, f: spec_fn(int) -> Fate<Table>)
    requires
        forall|i: int| 0 <= i < n ==> ((#[trigger] f(i)) matches Ok(t) && all_in_order(t)),
    ensures
        each_row(n, f) matches Ok(t) && all_in_order(t),
    decreases n,
{
    if n > 0 {
        lemma_each_in_order((n - 1) as nat, f);
        let done = each_row((n - 1) as nat, f)->Ok_0;
        assert(f(n - 1) is Ok);
        let more = f(n - 1)->Ok_0;
        assert(each_row(n, f) == Ok::<Table, opentide_semantics::env::Stop>(done + more));
        assert forall|i: int| 0 <= i < (done + more).len() implies in_order(
            (#[trigger] (done + more)[i]).row,
        ) by {
            if i < done.len() {
                assert((done + more)[i] == done[i]);
            } else {
                assert((done + more)[i] == more[i - done.len()]);
            }
        }
    }
}

/// A box that stops no run has a table over one of rows in order, and its rows are in
/// order.
pub(super) proof fn lemma_box_answers(
    w: World,
    of: Boxed,
    call: means::Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
)
    requires
        never_stops(of),
        crate::made::box_says(of, call),
        orderly(w),
        inputs.len() == 1,
        all_in_order(inputs[0]),
    ensures
        opentide_semantics::meaning::answered(w, call, inputs, rows, names, at) matches Ok(t)
            && all_in_order(t),
{
    reveal(opentide_semantics::meaning::answered);
    reveal(opentide_semantics::meaning::reply);
    reveal(opentide_semantics::meaning::said_of_all);
    reveal(opentide_semantics::meaning::said_of_one);
    if rows is Any {
        lemma_box_reads(w, of, call, at);
        let args = opentide_semantics::meaning::arguments(w, call.args, at)->Ok_0;
        let ask = Ask { call, args, inputs, site: at.site };
        match (w.env.boxes)(ask) {
            Reply::Gives(v) => {
                assert(is_orderly(v));
                let out = opentide_semantics::meaning::said_of_all(
                    opentide_semantics::meaning::reply(w.env, ask),
                    names,
                    inputs,
                )->Ok_0;
                assert forall|n: int| 0 <= n < out.len() implies in_order(
                    (#[trigger] out[n]).row,
                ) by {
                    let r = present_rows(v)[n];
                    assert(out[n].row == kept_of_answer(r, names, inputs));
                    assert(in_order(added(r, None)));
                    if let Some(names) = names {
                        lemma_filter_in_order(
                            columns_of(r),
                            |c: (Text, Value)| names.contains(c.0) || some_row_has(inputs, c.0),
                        );
                    }
                }
            },
            Reply::Fails(_) => {},
        }
    } else {
        let f = |i: int|
            {
                let t = inputs[0][i];
                let here = at.on(i as nat, t.row);
                match opentide_semantics::meaning::arguments(w, call.args, here) {
                    Err(stop) => Err(stop),
                    Ok(args) => opentide_semantics::meaning::said_of_one(
                        opentide_semantics::meaning::reply(
                            w.env,
                            Ask { call, args, inputs, site: here.site },
                        ),
                        rows is Some,
                        names,
                        t,
                    ),
                }
            };
        assert forall|i: int| 0 <= i < inputs[0].len() implies ((#[trigger] f(i)) matches Ok(t)
            && all_in_order(t)) by {
            let t = inputs[0][i];
            let here = at.on(i as nat, t.row);
            lemma_box_reads(w, of, call, here);
            let args = opentide_semantics::meaning::arguments(w, call.args, here)->Ok_0;
            let ask = Ask { call, args, inputs, site: here.site };
            assert(in_order(inputs[0][i].row));
            match (w.env.boxes)(ask) {
                Reply::Gives(v) => {
                    assert(is_orderly(v));
                    lemma_over_in_order(t.row, added(v, names));
                },
                Reply::Fails(_) => {
                    lemma_over_in_order(t.row, added(Value::Missing, names));
                },
            }
        }
        lemma_each_in_order(inputs[0].len(), f);
        assert(opentide_semantics::meaning::answered(w, call, inputs, rows, names, at) == each_row(
            inputs[0].len(),
            f,
        ));
    }
}

} // verus!
