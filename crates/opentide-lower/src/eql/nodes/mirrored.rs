//! From the node of a sequence to the machine of the definition: what its plan is read as,
//! what its terms read of a row, and that this mirrors the query.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Sequence as Matched, Term as Written};
use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::keys::By;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, beside, fits, slots};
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
    Holds, Turned, held, is_sequence_said, is_step_said, name_of_step, open_named, order_said,
    tie_column, time_column, time_field, where_of,
};
use crate::form::{Term, Value as _};
use crate::made::nodes::says_step;
use crate::made::says_plan;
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
