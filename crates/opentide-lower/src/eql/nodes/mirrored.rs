//! From the node of a sequence to the machine of the definition: what its plan is read as,
//! what its terms read of a row, and that this mirrors the query.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Sequence as Matched, Term as Written};
use opentide_semantics::env::{Scope, Stop, Table, each, taken, taken_if};
use opentide_semantics::equation::{ending as ending_of, sequence_is};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{By, Reads};
use opentide_semantics::meaning::{
    World, missing_key as lacking_of, often, ordering, reads as reads_of, says as says_of,
    step as step_of, steps as steps_of, table,
};
use opentide_semantics::module as means;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, StepOf, beside, fits, slots};
use opentide_semantics::spelled::lemma_field;
use opentide_semantics::value::{Key as Joined, Record, Text, Value};
use opentide_semantics::words::{Edge, Edges, ListKey, MissingKey, PickKind, Place, StepTies};
use vstd::prelude::*;

use super::super::Context;
use super::super::meaning::sequences::{span_of, times};
use super::super::meaning::steps::Log;
use super::super::mirrors::{
    has_read, is_not_said, is_ordered_as, is_read_by, is_read_by_until, mirrors, passes_as, stages,
};
use super::{
    Holds, Turned, held, is_sequence_said, is_step_said, lemma_span, name_of_step, open_named,
    order_said, tie_column, time_column, time_field, where_of,
};
use crate::form::{Term, Value as _};
use crate::made::nodes::says_step;
use crate::made::{Reads as _, each as each_of, says_plan, terms_say};
use crate::told::pending::{Readings, is_waiting, read_as, reads, wanted_of};
use crate::told::worth;

verus! {

// To the semantics.
/// Whether the input a draft names has these rows, wherever it stands.
pub open spec fn has_table(w: World, input: formal::Json, rows: Table) -> bool {
    forall|x: means::Plan, at: Scope|
        says_plan(input, x) ==> #[trigger] table(w, x, at) == Ok::<Table, Stop>(rows)
}

/// Whether each term of a key has the value said of its row, wherever it stands.
pub open spec fn are_worth(w: World, by: Seq<Term>, values: Seq<spec_fn(Record) -> Value>) -> bool {
    &&& values.len() == by.len()
    &&& forall|j: int, at: Scope|
        0 <= j < by.len() ==> #[trigger] worth(w, by[j], at, (values[j])(at.row))
}

// How the definition reads the plan.
/// Whether each step of the machine is the step of the plan it is read from, over its table.
pub open spec fn steps_read(
    w: World,
    found: Seq<StepOf>,
    of: Seq<means::Step>,
    tables: Seq<Table>,
) -> bool {
    &&& found.len() == of.len()
    &&& forall|n: int|
        0 <= n < of.len() ==> #[trigger] found[n] == (StepOf {
            name: of[n].name,
            table: tables[n],
            by: reads_of(w, of[n].by),
            condition: says_of(w, of[n].condition),
            within: None,
            edge: None,
            forbid: of[n].forbid,
            ties: taken_if(w.env, of[n].ties),
        })
}

/// The steps are read, each over the table of its events.
proof fn lemma_steps_read(w: World, of: Seq<means::Step>, at: Scope, tables: Seq<Table>)
    requires
        tables.len() == of.len(),
        forall|n: int|
            0 <= n < of.len() ==> (#[trigger] of[n]).within is None && of[n].edge is None,
        forall|n: int, below: Scope|
            0 <= n < of.len() ==> #[trigger] table(w, *of[n].input, below) == Ok::<Table, Stop>(
                tables[n],
            ),
    ensures
        steps_of(w, of, at) matches Ok(found) && steps_read(w, found, of, tables),
{
    reveal(opentide_semantics::meaning::steps);
    reveal(opentide_semantics::meaning::step);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::says);
    broadcast use {opentide_semantics::spent::each_is_there, lemma_each_stops};

    match steps_of(w, of, at) {
        Err(stop) => {
            // The closure of the definition stops for one step, which its table rules out.
            let (i, below) = choose|i: int, below: Scope|
                0 <= i < of.len() && #[trigger] table(w, *of[i].input, below) == Err::<Table, Stop>(
                    stop,
                );
            assert(table(w, *of[i].input, below) == Ok::<Table, Stop>(tables[i]));
        },
        Ok(found) => {
            assert forall|n: int| 0 <= n < of.len() implies #[trigger] found[n] == (StepOf {
                name: of[n].name,
                table: tables[n],
                by: reads_of(w, of[n].by),
                condition: says_of(w, of[n].condition),
                within: None,
                edge: None,
                forbid: of[n].forbid,
                ties: taken_if(w.env, of[n].ties),
            }) by {
                let below = at.part(n as nat);
                assert(step_of(w, of[n], below) == Ok::<StepOf, Stop>(found[n]));
                assert(table(w, *of[n].input, below) == Ok::<Table, Stop>(tables[n]));
            }
        },
    }
}

/// Where `each` stops, one of its numbers does.
broadcast proof fn lemma_each_stops<T>(n: nat, f: spec_fn(int) -> Result<T, Stop>)
    ensures
        #[trigger] each(n, f) matches Err(stop) ==> exists|i: int|
            0 <= i < n && #[trigger] f(i) == Err::<T, Stop>(stop),
    decreases n,
{
    if n > 0 {
        lemma_each_stops((n - 1) as nat, f);
        match each((n - 1) as nat, f) {
            Err(stop) => {
                let i = choose|i: int| 0 <= i < n - 1 && #[trigger] f(i) == Err::<T, Stop>(stop);
                assert(0 <= i < n && f(i) == Err::<T, Stop>(stop));
            },
            Ok(done) => {
                if let Err(stop) = f(n - 1) {
                    assert(f(n - 1) == Err::<T, Stop>(stop));
                }
            },
        }
    }
}

/// The order goes by the columns of `order_said`.
proof fn lemma_order_read(w: World, keys: Seq<means::OrderKey>, context: Context<'_>)
    requires
        keys == order_said(context, Place::Last),
    ensures
        ({
            let order = ordering(w, means::Choice::Set(keys));
            &&& order.len() == keys.len()
            &&& forall|j: int|
                0 <= j < order.len() ==> (#[trigger] order[j]).dir is Asc && order[j].missing
                    == if j == 0 {
                    Place::First
                } else {
                    Place::Last
                }
            &&& forall|at: Scope| #[trigger]
                (order[0].term)(at) == Ok::<Value, Stop>(held(at.row, time_column(context)))
            &&& tie_column(context) matches Some(tie) ==> forall|at: Scope| #[trigger]
                (order[1].term)(at) == Ok::<Value, Stop>(held(at.row, tie))
        }),
{
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    let order = ordering(w, means::Choice::Set(keys));
    assert forall|at: Scope| #[trigger]
        (order[0].term)(at) == Ok::<Value, Stop>(held(at.row, time_column(context))) by {
        lemma_field(w, time_column(context), None, at);
    }
    if let Some(tie) = tie_column(context) {
        assert forall|at: Scope| #[trigger]
            (order[1].term)(at) == Ok::<Value, Stop>(held(at.row, tie)) by {
            lemma_field(w, tie, None, at);
        }
    }
}

/// What the plan of the node is, as the machine's sequence over the tables of its steps:
/// its steps and its options.
proof fn lemma_plan_read(
    w: World,
    p: means::Plan,
    at: Scope,
    node: Turned,
    until_of: Option<(formal::Json, Seq<Term>)>,
    tables: Seq<Table>,
    until_table: Table,
) -> (res: (SequenceOf, Seq<means::Step>))
    requires
        is_sequence_said(p, node, until_of),
        node.within matches Some(within) ==> span_of(within) matches Some(span) && span
            <= i64::MAX,
        node.missing matches Some(c) ==> exists|k: MissingKey|
            (k is Same || k is Drop) && c.formal() == #[trigger] k.formal(),
        tables.len() == node.steps.len(),
        forall|n: int|
            0 <= n < node.steps.len() ==> {
                &&& (#[trigger] p->Sequence_steps[n]).within is None
                &&& p->Sequence_steps[n].edge is None
            },
        forall|n: int, below: Scope|
            0 <= n < node.steps.len() ==> #[trigger] table(w, *p->Sequence_steps[n].input, below)
                == Ok::<Table, Stop>(tables[n]),
        until_of matches Some((input, _)) ==> forall|x: means::Plan, below: Scope|
            says_plan(input, x) ==> #[trigger] table(w, x, below) == Ok::<Table, Stop>(until_table),
    ensures
        ({
            let (s, of) = res;
            &&& of == p->Sequence_steps
            &&& of.len() == node.steps.len()
            &&& table(w, p, at) == opentide_semantics::sequence::sequence(
                w.env,
                s,
                w.run.times(),
                at.part(9),
            )
            &&& steps_read(w, s.steps, of, tables)
            &&& s.times.len() == of.len()
            &&& forall|n: int|
                0 <= n < of.len() ==> #[trigger] s.times[n] == often(w.env, of[n].times)
            &&& s.order == ordering(w, means::Choice::Set(node.order))
            &&& s.in_order
            &&& !s.reuse
            &&& s.ties is Pick || s.ties is Apart
            &&& s.within == match node.within {
                Some(within) => Some(Value::Duration(span_of(within)->0)),
                None => None,
            }
            &&& s.edge == match node.within {
                Some(_) => Some(Edge::Stays),
                None => None,
            }
            &&& !s.settled
            &&& s.pick is Pending
            &&& node.missing is None ==> s.missing is Same
            &&& node.missing is Some ==> s.missing is Same || s.missing is Drop
            &&& forall|k: MissingKey|
                node.missing matches Some(c) && c.formal() == #[trigger] k.formal() ==> s.missing
                    == k
            &&& s.list == if node.missing is Some {
                ListKey::Each
            } else {
                ListKey::Whole
            }
            &&& until_of is None ==> s.until is None
            &&& until_of matches Some((_, by)) ==> (s.until matches Some((rows, terms, edges)) && (
            p->Sequence_until matches Some(u) && rows == until_table && edges is RightOpen
                && terms == reads_of(w, u.by) && terms_say(each_of(by), u.by)))
        }),
{
    let of = p->Sequence_steps;
    assert(of.len() == node.steps.len()) by {
        assert(each_of(node.steps)->List_0.len() == node.steps.len());
    }
    lemma_steps_read(w, of, at.part(0), tables);
    let found = steps_of(w, of, at.part(0))->Ok_0;
    let until = p->Sequence_until;
    let ending = match until {
        None => None,
        Some(u) => Some((until_table, reads_of(w, u.by), taken(w.env, u.edges))),
    };
    let order = ordering(w, p->Sequence_order);
    let lacking = lacking_of(w, p->Sequence_missing);
    let s = opentide_semantics::meaning::sequence_of(w.env, p, found, order, ending, lacking);
    sequence_is(w, p, at);
    assert(ending_of(w, until, at.part(1)) == Ok::<Option<(Table, Seq<Reads>, Edges)>, Stop>(ending))
        by {
        if let Some(u) = until {
            let (input, _) = until_of->0;
            assert(table(w, *u.input, at.part(1)) == Ok::<Table, Stop>(until_table));
        }
    }
    reveal(opentide_semantics::meaning::sequence_of);
    reveal(opentide_semantics::meaning::missing_key);
    if let Some(within) = node.within {
        lemma_span(within);
    }
    if let Some(c) = node.missing {
        let word = choose|k: MissingKey| (k is Same || k is Drop) && c.formal() == #[trigger] k.formal();
        word.lemma_reads();
        assert forall|k: MissingKey| c.formal() == #[trigger] k.formal() implies s.missing == k by {
            k.lemma_reads();
        }
    }
    (s, of)
}

/// The scope a step's `where` is asked in beside the rows found so far. Where it stands
/// says nothing.
pub open spec fn asked_scope(s: SequenceOf, row: Entry, found: Found) -> Scope {
    let x = Search {
        seq: s,
        slots: slots(s, s.steps.len()),
        wanted: wanted_of(s),
        tables: arbitrary(),
        until: arbitrary(),
        broken: arbitrary(),
        run: arbitrary(),
        at: arbitrary(),
    };
    beside(x, Scope::empty(arbitrary()).on(row.nth, row.tuple.row), found)
}

/// The node of a sequence is the machine's sequence over the tables of its steps, and it
/// mirrors the query where each table has the events its step reads.
pub proof fn lemma_sequence_mirrors(
    w: World,
    p: means::Plan,
    at: Scope,
    node: Turned,
    until_of: Option<(formal::Json, Seq<Term>)>,
    context: Context<'_>,
    log: Log,
    q: Matched,
    inputs: Seq<formal::Json>,
    bys: Seq<Seq<Term>>,
    tables: Seq<Table>,
    keys: Seq<Seq<spec_fn(Record) -> Value>>,
    until_table: Table,
    until_keys: Seq<spec_fn(Record) -> Value>,
) -> (res: (SequenceOf, Readings))
    requires
// The plan.

        is_sequence_said(p, node, until_of),
        node.order == order_said(context, Place::Last),
        node.within == q.within,
        node.missing matches Some(c) ==> exists|k: MissingKey|
            (k is Same || k is Drop) && c.formal() == #[trigger] k.formal(),
        // Its steps.
        node.steps.len() == stages(q).len(),
        inputs.len() == stages(q).len(),
        bys.len() == stages(q).len(),
        tables.len() == stages(q).len(),
        keys.len() == stages(q).len(),
        forall|n: int, x: means::Step|
            0 <= n < stages(q).len() && #[trigger] says_step(node.steps[n].formal(), x)
                ==> is_step_said(
                x,
                n,
                inputs[n],
                bys[n],
                stages(q)[n].runs,
                stages(q)[n].missing,
                where_of(
                    time_column(context),
                    tie_column(context),
                    open_named(node.language, "tiebreaker"@),
                    stages(q),
                    n,
                ),
            ),
        forall|n: int| 0 <= n < stages(q).len() ==> has_table(w, inputs[n], #[trigger] tables[n]),
        forall|n: int| 0 <= n < stages(q).len() ==> are_worth(w, #[trigger] bys[n], keys[n]),
        // `until`.
        until_of is Some <==> q.until is Some,
        until_of matches Some((input, by)) ==> has_table(w, input, until_table) && are_worth(
            w,
            by,
            until_keys,
        ),
        // The query and its log.
        exists|n: int| 0 <= n < stages(q).len() && !(#[trigger] stages(q)[n]).missing,
        !is_not_said(log, q),
        q.within matches Some(within) ==> span_of(within) matches Some(span) && span <= i64::MAX,
        log.timestamp == time_field(context),
        log.tiebreaker == match context.tiebreaker {
            Some(name) => Some(name@),
            None => None::<Text>,
        },
        // Where the module stands.
        at.of == Map::<Text, Record>::empty(),
    ensures
        ({
            let (s, r) = res;
            &&& table(w, p, at) == opentide_semantics::sequence::sequence(
                w.env,
                s,
                w.run.times(),
                at.part(9),
            )
            &&& is_waiting(s)
            &&& reads(s, r, at.of)
            // The steps.
            &&& s.steps.len() == stages(q).len()
            &&& s.times.len() == stages(q).len()
            &&& forall|n: int|
                0 <= n < stages(q).len() ==> {
                    &&& (#[trigger] s.steps[n]).name == name_of_step(n)
                    &&& s.steps[n].table == tables[n]
                    &&& s.steps[n].within is None
                    &&& s.steps[n].edge is None
                    &&& s.steps[n].forbid == stages(q)[n].missing
                    &&& s.steps[n].ties == if stages(q)[n].missing {
                        Some(StepTies::Apart)
                    } else {
                        None
                    }
                    &&& s.times[n] == times(stages(q)[n])
                }
                // The order.
            &&& s.order.len() == order_said(context, Place::Last).len()
            &&& r.order.len() == s.order.len()
            &&& forall|j: int|
                0 <= j < s.order.len() ==> (#[trigger] s.order[j]).dir is Asc && s.order[j].missing
                    == if j == 0 {
                    Place::First
                } else {
                    Place::Last
                }
            &&& forall|row: Record| #[trigger] (r.order[0])(row) == held(row, time_column(context))
            &&& tie_column(context) matches Some(tie) ==> forall|row: Record| #[trigger]
                (r.order[1])(row) == held(row, tie)
            // The options.
            &&& s.in_order
            &&& !s.reuse
            &&& s.ties is Pick || s.ties is Apart
            &&& s.within == match q.within {
                Some(within) => Some(Value::Duration(span_of(within)->0)),
                None => None,
            }
            &&& s.edge == match q.within {
                Some(_) => Some(Edge::Stays),
                None => None,
            }
            &&& !s.settled
            &&& s.pick is Pending
            &&& node.missing is None ==> s.missing is Same
            &&& forall|k: MissingKey|
                node.missing matches Some(c) && c.formal() == #[trigger] k.formal() ==> s.missing
                    == k
            &&& s.list == if node.missing is Some {
                ListKey::Each
            } else {
                ListKey::Whole
            }
            // `until`.
            &&& q.until is None ==> s.until is None
            &&& q.until is Some ==> (s.until matches Some((rows, _, edges)) && rows == until_table
                && edges is RightOpen)
            // What is read of a row.
            &&& r.keys == keys
            &&& q.until is Some ==> r.until == until_keys
            &&& forall|n: int, row: Entry, found: Found|
                0 <= n < stages(q).len() ==> #[trigger] (r.passes)(n, row, found) == match where_of(
                    time_column(context),
                    tie_column(context),
                    open_named(node.language, "tiebreaker"@),
                    stages(q),
                    n,
                ) {
                    Some(holds) => holds(w, asked_scope(s, row, found)),
                    None => true,
                }
                // And so `mirrors`, but for what the steps' tables hold.
            &&& is_ordered_as(log, s, r)
            &&& passes_as(log, q, s, r)
            &&& {
                &&& forall|n: int|
                    0 <= n < stages(q).len() ==> has_read(
                        log,
                        s,
                        (#[trigger] s.steps[n]).table,
                        r.keys[n],
                        |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key),
                    )
                &&& s.until matches Some((rows, _, _)) ==> has_read(
                    log,
                    s,
                    rows,
                    r.until,
                    |i: int, key: Seq<Joined>| is_read_by_until(log, q, q.until->0, i, key),
                )
            } ==> mirrors(log, q, s, r)
        }),
{
    admit();
    (arbitrary(), arbitrary())
}

} // verus!
