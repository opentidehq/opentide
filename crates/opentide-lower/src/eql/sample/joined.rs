//! What the code of `Work::sample` knows at its end gives `finds_sample`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sample;
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::sequence::SequenceOf;
use opentide_semantics::sequence::rows_of;
use opentide_semantics::value::Key as Joined;
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::Word as _;
use opentide_semantics::words::{MissingKey, PickKind, Place, StepTies};
use vstd::prelude::*;

use super::claims::{is_claimed_sample, is_found_sample, is_regular_sample};
use super::found::{is_keyed_as, is_read, lemma_finds_sample, occurrences_of};
use super::key::lemma_key_row;
use super::read::lemma_sample_read;
use super::said::{lemma_sample_said, lemma_sampled};
use super::{all_alike, none_alike};
use crate::eql::Work;
use crate::eql::meaning::steps::{
    Log, field_of, has_key, is_of_step, is_required, key_value, keys_at,
};
use crate::eql::mirrors::are_occurrences;
use crate::eql::mirrors::picked;
use crate::eql::nodes::is_asked;
use crate::eql::nodes::mirrored::{are_worth, has_table};
use crate::eql::nodes::tables::are_all_taken_apart;
use crate::eql::nodes::tables::{lemma_has_keys, lemma_picked};
use crate::eql::nodes::{is_numbered, is_step_said, lemma_step_said, up_by};
use crate::eql::read::{Asks, drafts, events_of};
use crate::eql::steps::{
    By, are_fields, are_taken_apart, has_keys, have_brackets, is_named, needed_of, none_optional,
};
use crate::eql::whole::joined::{are_read, key_says, lemma_worth};
use crate::form::{Choice, Plan, Step, Value as _};
use crate::made::nodes::is_node;
use crate::made::nodes::says_order;
use crate::made::nodes::says_step;
use crate::made::{dressed, each as each_of, lemma_dressed_plan, says_plan};
use crate::told::unordered::{Drawn, draws, entries_of, is_key, lemma_loose_sequence};
use crate::told::windowed::values_of;
use crate::told::{kept, there};
use opentide_semantics::sequence::Search;

verus! {

/// What the code knows of step `n`: its keys, the plan of its events, and the step as it is
/// numbered.
pub(in crate::eql) open(in crate::eql) spec fn is_step_of_sample(
    work: Work,
    q: Sample,
    optional: bool,
    n: int,
    by: By,
    asks: Asks,
    input: Plan,
    step: Step,
) -> bool {
    &&& is_named(by.names@, keys_at(q.by@, q.terms@[n]))
    &&& by.needed@ == needed_of(q.by@, q.terms@, n)
    &&& are_read(work, by.terms@, keys_at(q.by@, q.terms@[n]))
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) ==> work.step_asks(
            q.terms@[n],
            by,
            optional,
            false,
        )(w, row)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && !crate::eql::meaning::samples::is_optimized(q)
            && are_taken_apart(work.log_of(w), keys_at(q.by@, q.terms@[n]), row) ==> (
        #[trigger] asks(w, row) && has_keys(work.log_of(w), keys_at(q.by@, q.terms@[n]), row))
            == is_of_step(work.log_of(w), q.by@, q.terms@, n, row)
    &&& drafts(input, work.names(), asks)
    &&& is_numbered(step.formal(), n, input.formal(), by.terms@, None)
}

/// A key that no step makes optional has a value where the plan takes the event.
proof fn lemma_there_key(work: Work, w: World, row: Record, q: Sample, n: int, by: By, j: int)
    requires
        0 <= n < q.terms@.len(),
        !q.terms@[n].missing,
        are_fields(q.by@, q.terms@),
        is_named(by.names@, keys_at(q.by@, q.terms@[n])),
        by.needed@ == needed_of(q.by@, q.terms@, n),
        0 <= j < keys_at(q.by@, q.terms@[n]).len(),
        !keys_at(q.by@, q.terms@[n])[j].field->0.optional,
        work.has_every(by)(w, row),
    ensures
        there(key_value(work.log_of(w), keys_at(q.by@, q.terms@[n])[j], row)),
{
    let keys = keys_at(q.by@, q.terms@[n]);
    assert(keys[j].field is Some);
    assert(by.names@[j] is Some);
    assert(is_required(q.by@, q.terms@, j)) by {
        assert(!q.terms@[n].missing && 0 <= j < keys_at(q.by@, q.terms@[n]).len());
    }
    assert(by.needed@[j]);
    assert(there(field_of(work.log_of(w), by.names@[j]->0@, row)));
}

/// An event is a row of a step, read under a key, exactly when the step finds it with that key.
proof fn lemma_row_read(
    work: Work,
    w: World,
    q: Sample,
    optional: bool,
    n: int,
    by: By,
    asks: Asks,
    input: Plan,
    step: Step,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    i: int,
    k: Seq<Joined>,
)
    requires
        admits(w.module, w.env),
        0 <= n < q.terms@.len(),
        0 <= i < work.log_of(w).events.len(),
        have_brackets(q.terms@),
        are_fields(q.by@, q.terms@),
        !q.terms@[n].missing,
        !optional ==> none_optional(q.by@, q.terms@),
        is_step_of_sample(work, q, optional, n, by, asks, input, step),
        !crate::eql::meaning::samples::is_optimized(q),
        are_taken_apart(work.log_of(w), keys_at(q.by@, q.terms@[n]), work.log_of(w).events[i].row),
        says == key_says(work.log_of(w), keys_at(q.by@, q.terms@[n])),
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        says.len() == 0 ==> (s.missing is Same || s.missing is Drop),
    ensures
        (asks(w, work.log_of(w).events[i].row) && crate::told::unordered::is_key(
            s.missing,
            s.list,
            crate::told::windowed::values_of(says, work.log_of(w).events[i].row),
            k,
        )) == (is_of_step(work.log_of(w), q.by@, q.terms@, n, work.log_of(w).events[i].row)
            && has_key(
            work.log_of(w),
            keys_at(q.by@, q.terms@[n]),
            work.log_of(w).events[i].row,
            k,
        )),
{
    let log = work.log_of(w);
    let row = log.events[i].row;
    let keys = keys_at(q.by@, q.terms@[n]);
    if asks(w, row) {
        assert(work.step_asks(q.terms@[n], by, optional, false)(w, row));
        assert forall|j: int|
            0 <= j < keys.len() && !(#[trigger] keys[j]).field->0.optional
                && optional implies there(key_value(log, keys[j], row)) by {
            assert(work.has_every(by)(w, row));
            lemma_there_key(work, w, row, q, n, by, j);
        }
        assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] keys[j]).field is Some by {
            assert(are_fields(q.by@, q.terms@));
        }
        assert forall|j: int, r: Record| 0 <= j < says.len() implies #[trigger] (says[j])(r)
            == key_value(log, keys[j], r) by {}
        lemma_key_row(log, keys, optional, s, says, row, k);
        if has_key(log, keys, row, k) {
            lemma_has_keys(log, keys, row, k);
        }
    } else {
        if is_of_step(log, q.by@, q.terms@, n, row) {
            assert(asks(w, row) && has_keys(log, keys, row));
        }
    }
}

/// The part of a draft that says what a key that may be missing does.
pub(in crate::eql) open(in crate::eql) spec fn missing_json(
    missing: Option<Choice<MissingKey>>,
) -> Option<formal::Json> {
    match missing {
        Some(c) => Some(c.formal()),
        None => None,
    }
}

/// The tables that the plans of the steps give.
pub(in crate::eql) open(in crate::eql) spec fn tables_of(
    log: Log,
    w: World,
    asks: Seq<Asks>,
) -> Seq<Table> {
    Seq::new(asks.len(), |n: int| kept(log.events, |row: Record| asks[n](w, row)))
}

/// What the keys of each step hold, as a function of the row.
pub(in crate::eql) open(in crate::eql) spec fn says_of(log: Log, q: Sample) -> Seq<
    Seq<spec_fn(Record) -> Value>,
> {
    Seq::new(q.terms@.len(), |n: int| key_says(log, keys_at(q.by@, q.terms@[n])))
}

/// Which events each step finds.
pub(in crate::eql) open(in crate::eql) spec fn holds_of(log: Log, w: World, asks: Seq<Asks>) -> Seq<
    spec_fn(int) -> bool,
> {
    Seq::new(asks.len(), |n: int| |i: int| asks[n](w, log.events[i].row))
}

/// The steps are read as they are numbered.
proof fn lemma_said_steps(
    work: Work,
    q: Sample,
    optional: bool,
    keys: Seq<By>,
    asks: Seq<Asks>,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
)
    requires
        keys.len() == q.terms@.len(),
        asks.len() == q.terms@.len(),
        inputs.len() == q.terms@.len(),
        steps.len() == q.terms@.len(),
        forall|n: int|
            0 <= n < q.terms@.len() ==> is_step_of_sample(
                work,
                q,
                optional,
                n,
                #[trigger] keys[n],
                asks[n],
                inputs[n],
                steps[n],
            ),
    ensures
        forall|n: int, x: means::Step|
            0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step_said(
                x,
                n,
                inputs[n].formal(),
                keys[n].terms@,
                None,
                false,
                None,
            ),
{
    assert forall|n: int, x: means::Step|
        0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) implies is_step_said(
        x,
        n,
        inputs[n].formal(),
        keys[n].terms@,
        None,
        false,
        None,
    ) by {
        assert(is_step_of_sample(work, q, optional, n, keys[n], asks[n], inputs[n], steps[n]));
        assert(is_asked(steps[n].formal(), steps[n].formal(), false, None));
        lemma_step_said(
            steps[n].formal(),
            steps[n].formal(),
            n,
            inputs[n].formal(),
            keys[n].terms@,
            None,
            false,
            None,
            x,
        );
    }
}

/// The plans of the events give the tables, and the terms of the keys read the keys.
proof fn lemma_inputs_read(
    work: Work,
    w: World,
    q: Sample,
    optional: bool,
    keys: Seq<By>,
    asks: Seq<Asks>,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
)
    requires
        admits(w.module, w.env),
        are_fields(q.by@, q.terms@),
        keys.len() == q.terms@.len(),
        asks.len() == q.terms@.len(),
        inputs.len() == q.terms@.len(),
        steps.len() == q.terms@.len(),
        forall|n: int|
            0 <= n < q.terms@.len() ==> is_step_of_sample(
                work,
                q,
                optional,
                n,
                #[trigger] keys[n],
                asks[n],
                inputs[n],
                steps[n],
            ),
    ensures
        forall|n: int|
            0 <= n < q.terms@.len() ==> has_table(
                w,
                inputs[n].formal(),
                #[trigger] tables_of(work.log_of(w), w, asks)[n],
            ) && are_worth(w, keys[n].terms@, says_of(work.log_of(w), q)[n]),
{
    let log = work.log_of(w);
    assert forall|n: int| 0 <= n < q.terms@.len() implies has_table(
        w,
        inputs[n].formal(),
        #[trigger] tables_of(log, w, asks)[n],
    ) && are_worth(w, keys[n].terms@, says_of(log, q)[n]) by {
        assert(is_step_of_sample(work, q, optional, n, keys[n], asks[n], inputs[n], steps[n]));
        assert forall|x: means::Plan, below: Scope|
            says_plan(inputs[n].formal(), x) implies #[trigger] table(w, x, below) == Ok::<
            Table,
            Stop,
        >(tables_of(log, w, asks)[n]) by {}
        assert forall|i: int| 0 <= i < keys_at(q.by@, q.terms@[n]).len() implies (
        #[trigger] keys_at(q.by@, q.terms@[n])[i]).field is Some by {
            assert(are_fields(q.by@, q.terms@));
        }
        lemma_worth(work, w, keys[n].terms@, keys_at(q.by@, q.terms@[n]));
    }
}

/// The table of each step is of the events that it finds.
proof fn lemma_tables_picked(log: Log, w: World, asks: Seq<Asks>)
    ensures
        forall|n: int|
            0 <= n < asks.len() ==> #[trigger] tables_of(log, w, asks)[n] == picked(
                log.events,
                holds_of(log, w, asks)[n],
            ),
{
    assert forall|n: int| 0 <= n < asks.len() implies #[trigger] tables_of(log, w, asks)[n]
        == picked(log.events, holds_of(log, w, asks)[n]) by {
        lemma_picked(log.events, |row: Record| asks[n](w, row), holds_of(log, w, asks)[n]);
    }
}

/// What one step finds in one event is read under the key that it has.
proof fn lemma_key_read(
    work: Work,
    w: World,
    q: Sample,
    optional: bool,
    n: int,
    by: By,
    asks: Seq<Asks>,
    input: Plan,
    step: Step,
    s: SequenceOf,
    i: int,
    k: Seq<Joined>,
)
    requires
        admits(w.module, w.env),
        is_regular_sample(work, q),
        !optional ==> none_optional(q.by@, q.terms@),
        !crate::eql::meaning::samples::is_optimized(q),
        0 <= n < q.terms@.len() == asks.len(),
        0 <= i < work.log_of(w).events.len(),
        are_all_taken_apart(work.log_of(w), keys_at(q.by@, q.terms@[n])),
        is_step_of_sample(work, q, optional, n, by, asks[n], input, step),
        says_of(work.log_of(w), q)[n].len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        says_of(work.log_of(w), q)[n].len() == 0 ==> (s.missing is Same || s.missing is Drop),
    ensures
        (holds_of(work.log_of(w), w, asks)[n](i) && is_key(
            s.missing,
            s.list,
            values_of(says_of(work.log_of(w), q)[n], work.log_of(w).events[i].row),
            k,
        )) == (is_of_step(work.log_of(w), q.by@, q.terms@, n, work.log_of(w).events[i].row)
            && has_key(
            work.log_of(w),
            keys_at(q.by@, q.terms@[n]),
            work.log_of(w).events[i].row,
            k,
        )),
{
    let log = work.log_of(w);
    assert(are_taken_apart(
        log,
        keys_at(q.by@, q.terms@[n]),
        crate::eql::meaning::sequences::row_of(log, i),
    ));
    lemma_row_read(work, w, q, optional, n, by, asks[n], input, step, s, says_of(log, q)[n], i, k);
}

/// What each step finds is read under the keys that it has.
#[verifier::spinoff_prover]
proof fn lemma_rows_read(
    work: Work,
    w: World,
    q: Sample,
    optional: bool,
    keys: Seq<By>,
    asks: Seq<Asks>,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
    s: SequenceOf,
    rd: crate::told::sequences::Reading,
)
    requires
        admits(w.module, w.env),
        is_regular_sample(work, q),
        !optional ==> none_optional(q.by@, q.terms@),
        !crate::eql::meaning::samples::is_optimized(q),
        forall|n: int|
            0 <= n < q.terms@.len() ==> are_all_taken_apart(
                work.log_of(w),
                keys_at(q.by@, #[trigger] q.terms@[n]),
            ),
        keys.len() == q.terms@.len(),
        asks.len() == q.terms@.len(),
        inputs.len() == q.terms@.len(),
        steps.len() == q.terms@.len(),
        forall|n: int|
            0 <= n < q.terms@.len() ==> is_step_of_sample(
                work,
                q,
                optional,
                n,
                #[trigger] keys[n],
                asks[n],
                inputs[n],
                steps[n],
            ),
        s.steps.len() == q.terms@.len(),
        rd.keys == says_of(work.log_of(w), q),
        forall|n: int|
            0 <= n < q.terms@.len() ==> (#[trigger] s.steps[n]).table == tables_of(
                work.log_of(w),
                w,
                asks,
            )[n],
        forall|n: int|
            0 <= n < q.terms@.len() && (#[trigger] says_of(work.log_of(w), q)[n]).len() > 0
                ==> s.list is Each && s.missing == if optional {
                MissingKey::Same
            } else {
                MissingKey::Drop
            },
        forall|n: int|
            0 <= n < q.terms@.len() && (#[trigger] says_of(work.log_of(w), q)[n]).len() == 0 ==> (
            s.missing is Same || s.missing is Drop),
    ensures
        is_read(work.log_of(w), q, s, rd, holds_of(work.log_of(w), w, asks)),
{
    let log = work.log_of(w);
    let terms = q.terms@;
    let holds = holds_of(log, w, asks);
    lemma_tables_picked(log, w, asks);
    assert forall|n: int| 0 <= n < holds.len() implies (#[trigger] s.steps[n]).table == picked(
        log.events,
        holds[n],
    ) by {
        assert(s.steps[n].table == tables_of(log, w, asks)[n]);
    }
    assert forall|n: int, i: int, k: Seq<Joined>|
        0 <= n < holds.len() && 0 <= i < log.events.len() implies ((holds[n](i) && is_key(
        s.missing,
        s.list,
        values_of(rd.keys[n], log.events[i].row),
        k,
    )) == (is_of_step(log, q.by@, terms, n, log.events[i].row) && #[trigger] has_key(
        log,
        keys_at(q.by@, terms[n]),
        log.events[i].row,
        k,
    ))) by {
        assert(is_step_of_sample(work, q, optional, n, keys[n], asks[n], inputs[n], steps[n]));
        assert(are_all_taken_apart(log, keys_at(q.by@, terms[n])));
        lemma_key_read(work, w, q, optional, n, keys[n], asks, inputs[n], steps[n], s, i, k);
    }
}

/// The plan that `sample` drafts gives the samples that Elasticsearch finds.
///
/// `keys`, `asks`, `inputs` and `steps` are of the steps; `first`, `second`, `third` and
/// `fourth` are the node as it is written and then given what it needs; `r` is the same with
/// its place.
pub(in crate::eql) proof fn lemma_sample_run(
    work: Work,
    q: Sample,
    optional: bool,
    same: bool,
    keys: Seq<By>,
    asks: Seq<Asks>,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
    missing: Option<Choice<MissingKey>>,
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    fourth: formal::Json,
    order_j: formal::Json,
    ties_j: formal::Json,
    pick_j: formal::Json,
    r: Plan,
    p: means::Plan,
    w: World,
    at: Scope,
)
    requires
// The query.

        is_regular_sample(work, q),
        !optional ==> none_optional(q.by@, q.terms@),
        same == all_alike(q),
        same || (!optional && none_alike(q)),
        // Its steps.
        keys.len() == q.terms@.len(),
        asks.len() == q.terms@.len(),
        inputs.len() == q.terms@.len(),
        steps.len() == q.terms@.len(),
        forall|n: int|
            0 <= n < q.terms@.len() ==> is_step_of_sample(
                work,
                q,
                optional,
                n,
                #[trigger] keys[n],
                asks[n],
                inputs[n],
                steps[n],
            ),
        // The node.
        missing is Some <==> exists|n: int|
            0 <= n < q.terms@.len() && (#[trigger] keys[n]).terms@.len() > 0,
        missing matches Some(c) ==> c.formal() == if optional {
            MissingKey::Same.formal()
        } else {
            MissingKey::Drop.formal()
        },
        ties_j == StepTies::Together.formal(),
        pick_j == PickKind::One.formal(),
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            says_order(order_j, o) ==> o == means::Choice::Set(seq![up_by("$time"@, Place::First)]),
        is_node(
            first,
            "sequence"@,
            seq![
                ("steps"@, each_of(steps)),
                ("order"@, order_j),
                ("ties"@, ties_j),
                ("pick"@, pick_j),
            ] + seq![("within"@, formal::Json::Null)] + match missing_json(missing) {
                Some(missing) => seq![("missing_key"@, missing)],
                None => Seq::empty(),
            },
        ),
        if missing is Some {
            crate::made::put_in(
                first,
                "list_key"@,
                opentide_semantics::words::ListKey::Each.formal(),
                second,
            )
        } else {
            second == first
        },
        crate::made::put_in(second, "in_order"@, formal::Json::Bool(false), third),
        if !same {
            crate::made::put_in(third, "reuse"@, formal::Json::Bool(true), fourth)
        } else {
            fourth == third
        },
        dressed(r.formal(), fourth),
        // The run.
        says_plan(r.formal(), p),
        admits(w.module, w.env),
        at.of == Map::<Text, Record>::empty(),
        is_claimed_sample(work.log_of(w), q),
    ensures
        is_found_sample(table(w, p, at), work.log_of(w), q),
{
    let log = work.log_of(w);
    let terms = q.terms@;
    let n_steps = terms.len();
    assert(n_steps >= 2);
    let col = "$time"@;
    let order = seq![up_by(col, Place::First)];
    let mj = missing_json(missing);
    lemma_sampled(first, second, third, fourth, each_of(steps), order_j, ties_j, pick_j, mj, !same);
    lemma_dressed_plan(r.formal(), fourth, p);
    lemma_sample_said(fourth, p, each_of(steps), order_j, order, !same, mj);
    lemma_said_steps(work, q, optional, keys, asks, inputs, steps);
    assert(are_fields(q.by@, terms));
    lemma_inputs_read(work, w, q, optional, keys, asks, inputs, steps);
    let inputs_j = Seq::new(n_steps, |n: int| inputs[n].formal());
    let bys = Seq::new(n_steps, |n: int| keys[n].terms@);
    let tables = tables_of(log, w, asks);
    let says_keys = says_of(log, q);
    assert forall|n: int|
        #![trigger inputs_j[n]]
        #![trigger tables[n]]
        #![trigger bys[n]]
        #![trigger says_keys[n]]
        0 <= n < n_steps implies has_table(w, inputs_j[n], tables[n]) && are_worth(
        w,
        bys[n],
        says_keys[n],
    ) by {}
    assert(mj matches Some(c) ==> exists|k: MissingKey|
        (k is Same || k is Drop) && c == #[trigger] k.formal()) by {
        if let Some(c) = missing {
            if optional {
                assert(c.formal() == MissingKey::Same.formal());
            } else {
                assert(c.formal() == MissingKey::Drop.formal());
            }
        }
    }
    let (s, rd) = lemma_sample_read(
        w,
        p,
        at,
        steps,
        order,
        !same,
        mj,
        inputs_j,
        bys,
        says_keys,
        tables,
        col,
    );
    let lists = if optional {
        MissingKey::Same
    } else {
        MissingKey::Drop
    };
    assert forall|n: int|
        0 <= n < n_steps && (#[trigger] says_keys[n]).len() > 0 implies s.list is Each && s.missing
        == lists by {
        assert(keys[n].terms@.len() > 0);
        let c = missing->Some_0;
        assert(c.formal() == lists.formal());
    }
    assert(rd.keys =~= says_keys);
    lemma_rows_read(work, w, q, optional, keys, asks, inputs, steps, s, rd);
    let holds = holds_of(log, w, asks);
    assert(is_keyed_as(q, s));
    let of = lemma_loose_sequence(w.env, s, rd, w.run.times(), at.part(9));
    lemma_finds_sample(log, q, s, rd, of, holds);
    let x = choose|x: Search|
        x.seq == s && table(w, p, at) == Ok::<Table, Stop>(
            rows_of(x, of.map_values(|d: Drawn| entries_of(s, rd, d)), s.steps.len()),
        );
    let found = of.map_values(|d: Drawn| entries_of(s, rd, d));
    let occ = occurrences_of(log, holds, of);
    assert(is_found_sample(table(w, p, at), log, q)) by {
        assert(table(w, p, at) == Ok::<Table, Stop>(rows_of(x, found, terms.len())));
        assert(are_occurrences(log, found, occ));
    }
}

} // verus!
