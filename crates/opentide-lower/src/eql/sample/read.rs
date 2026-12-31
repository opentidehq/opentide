//! From the node of a `sample` to the machine of the definition: what its plan is read as,
//! and that it is a sequence in any order, one occurrence for each key.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Stop, Table, taken, taken_if};
use opentide_semantics::equation::sequence_is;
use opentide_semantics::json as formal;
use opentide_semantics::keys::By;
use opentide_semantics::meaning::{
    World, missing_key as lacking_of, often, ordering, reads as reads_of, says as says_of,
    sequence_of, steps as steps_of, table,
};
use opentide_semantics::module as means;
use opentide_semantics::sequence::{SequenceOf, sequence};
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::{MissingKey, PickKind, Place, StepTies};
use vstd::prelude::*;

use super::said::is_sample_said;
use crate::eql::nodes::mirrored::{
    are_worth, has_table, lemma_read_key, lemma_steps_read, steps_read,
};
use crate::eql::nodes::{held, is_step_said, name_of_step, up_by};
use crate::form::{Step, Term, Value as _};
use crate::made::nodes::says_step;
use crate::made::{Reads as _, each as each_of, terms_say};
use crate::told::pending::read_as;
use crate::told::sequences::{Reading, is_bare, reads_steps};
use crate::told::unordered::is_loose;

verus! {

/// The key of the order is the column, going up.
proof fn lemma_by_time(w: World, col: Text)
    ensures
        ({
            let order = ordering(w, means::Choice::Set(seq![up_by(col, Place::First)]));
            &&& order.len() == 1
            &&& forall|at: Scope| #[trigger]
                (order[0].term)(at) == Ok::<Value, Stop>(held(at.row, col))
        }),
{
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    let order = ordering(w, means::Choice::Set(seq![up_by(col, Place::First)]));
    assert forall|at: Scope| #[trigger]
        (order[0].term)(at) == Ok::<Value, Stop>(held(at.row, col)) by {
        opentide_semantics::spelled::lemma_field(w, col, None, at);
    }
}

/// What the plan of a sample is read as: a sequence in any order, over the events that each
/// step finds.
pub(in crate::eql) proof fn lemma_sample_read(
    w: World,
    p: means::Plan,
    at: Scope,
    steps: Seq<Step>,
    order: Seq<means::OrderKey>,
    reuse: bool,
    missing: Option<formal::Json>,
    inputs: Seq<formal::Json>,
    bys: Seq<Seq<Term>>,
    keys: Seq<Seq<spec_fn(Record) -> Value>>,
    tables: Seq<Table>,
    col: Text,
) -> (res: (SequenceOf, Reading))
    requires
        is_sample_said(p, each_of(steps), order, reuse, missing),
        steps.len() > 0,
        order == seq![up_by(col, Place::First)],
        missing matches Some(c) ==> exists|k: MissingKey|
            (k is Same || k is Drop) && c == #[trigger] k.formal(),
        inputs.len() == steps.len(),
        bys.len() == steps.len(),
        keys.len() == steps.len(),
        tables.len() == steps.len(),
        forall|n: int, x: means::Step|
            0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step_said(
                x,
                n,
                inputs[n],
                bys[n],
                None,
                false,
                None,
            ),
        forall|n: int| 0 <= n < steps.len() ==> has_table(w, inputs[n], #[trigger] tables[n]),
        forall|n: int| 0 <= n < steps.len() ==> are_worth(w, #[trigger] bys[n], keys[n]),
    ensures
        ({
            let (s, r) = res;
            &&& table(w, p, at) == sequence(w.env, s, w.run.times(), at.part(9))
            &&& is_loose(s)
            &&& reads_steps(s, r)
            &&& s.steps.len() == steps.len()
            &&& forall|n: int|
                0 <= n < steps.len() ==> (#[trigger] s.steps[n]).table == tables[n]
                    && s.steps[n].name == name_of_step(n)
            &&& s.reuse == reuse
            &&& forall|n: int| 0 <= n < steps.len() ==> r.keys[n] == #[trigger] keys[n]
            &&& r.time == (|row: Record| held(row, col))
            &&& missing is Some ==> s.list is Each && (s.missing is Same || s.missing is Drop)
            &&& missing matches Some(c) ==> forall|k: MissingKey|
                c == #[trigger] k.formal() ==> s.missing == k
            &&& missing is None ==> s.missing is Same
        }),
{
    let of = p->Sequence_steps;
    assert(of.len() == steps.len());
    assert forall|n: int| 0 <= n < of.len() implies says_step(
        steps[n].formal(),
        #[trigger] of[n],
    ) by {
        assert(each_of(steps)->List_0[n] == steps[n].formal());
    }
    assert forall|n: int| 0 <= n < of.len() implies {
        &&& (#[trigger] of[n]).within is None
        &&& of[n].edge is None
        &&& of[n].times == means::Choice::Set(1nat)
        &&& !of[n].forbid
        &&& of[n].condition is None
        &&& of[n].ties is None
    } by {
        assert(is_step_said(of[n], n, inputs[n], bys[n], None, false, None));
    }
    assert forall|n: int, below: Scope| 0 <= n < of.len() implies #[trigger] table(
        w,
        *of[n].input,
        below,
    ) == Ok::<Table, Stop>(tables[n]) by {
        assert(is_step_said(of[n], n, inputs[n], bys[n], None, false, None));
        assert(crate::made::says_plan(inputs[n], *of[n].input));
    }
    lemma_steps_read(w, of, at.part(0), tables);
    let found = steps_of(w, of, at.part(0))->Ok_0;
    let ordered = ordering(w, p->Sequence_order);
    let lacking = lacking_of(w, p->Sequence_missing);
    let s = sequence_of(w.env, p, found, ordered, None, lacking);
    sequence_is(w, p, at);
    assert(p->Sequence_until is None);
    reveal(opentide_semantics::meaning::sequence_of);
    reveal(opentide_semantics::meaning::missing_key);
    lemma_by_time(w, col);
    assert(p->Sequence_order == means::Choice::Set(seq![up_by(col, Place::First)]));
    assert(ordered == ordering(w, means::Choice::Set(seq![up_by(col, Place::First)])));
    let r = Reading { keys, time: |row: Record| held(row, col) };
    assert(steps_read(w, found, of, tables));
    assert(s.steps == found);
    assert forall|n: int| 0 <= n < steps.len() implies {
        &&& (#[trigger] s.steps[n]).table == tables[n]
        &&& s.steps[n].name == name_of_step(n)
    } by {
        assert(is_step_said(of[n], n, inputs[n], bys[n], None, false, None));
    }
    assert forall|n: int| 0 <= n < s.steps.len() implies {
        &&& s.times[n] == 1
        &&& is_bare(#[trigger] s.steps[n])
    } by {
        assert(is_step_said(of[n], n, inputs[n], bys[n], None, false, None));
        assert(of[n].times == means::Choice::Set(1nat));
        assert(s.times[n] == often(w.env, of[n].times));
        assert(s.steps[n].condition == says_of(w, of[n].condition));
        reveal(opentide_semantics::meaning::says);
    }
    assert(s.times.len() == s.steps.len());
    assert forall|n: int| 0 <= n < steps.len() implies read_as(
        #[trigger] s.steps[n].by,
        keys[n],
    ) by {
        assert(is_step_said(of[n], n, inputs[n], bys[n], None, false, None));
        assert(terms_say(each_of(bys[n]), of[n].by));
        lemma_read_key(w, bys[n], of[n].by, keys[n]);
    }
    assert(s.in_order == false);
    assert(s.reuse == reuse);
    assert(s.within is None);
    assert(s.until is None);
    assert(!s.settled);
    assert(s.pick is One);
    assert(s.ties is Together);
    assert(s.order.len() == 1);
    if let Some(c) = missing {
        let word = choose|k: MissingKey| (k is Same || k is Drop) && c == #[trigger] k.formal();
        word.lemma_reads();
        assert forall|k: MissingKey| c == #[trigger] k.formal() implies s.missing == k by {
            k.lemma_reads();
        }
    }
    assert(is_loose(s));
    assert(reads_steps(s, r)) by {
        assert forall|n: int| 0 <= n < s.steps.len() implies (#[trigger] r.keys[n]).len()
            == s.steps[n].by.len() by {
            assert(read_as(s.steps[n].by, keys[n]));
        }
    }
    (s, r)
}

} // verus!
