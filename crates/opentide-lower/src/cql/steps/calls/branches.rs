//! `case { }` in its usual form: each branch is filters, then assignments, each to a field of
//! its own. The first may assign any value. Each one after it assigns a literal, or a field
//! that the branch has not set before it (`copies`).
//!
//! Such a statement is one filter, which keeps the events that some branch takes, and one
//! `map`, which gives each field that a branch assigns what the first branch that takes the
//! row assigns to it. The rows stay where they were, so an order they stand in holds.
//!
//! What is proved: the events behind the two nodes are those that `meaning`'s `case_means`
//! says. A statement of any other form goes to `case_step`, which is not proved yet.
//! `matches` proves the same form of `match`, whose branches have a guard before their
//! pipeline.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::esql::value::stored;
use crate::form::{Plan, Term};
use opentide_cql::reading::Expr;
use opentide_cql::reading::Stage as Written;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Step;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_with;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, own, value_at, with};

#[cfg(verus_keep_ghost)]
use super::super::super::compared::lemma_written;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{lemma_fields_set, lemma_sets_in, of_the_event, sets};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::name_in;

#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept, tells, true_when, worth};

use super::super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::asks::true_there;
use super::super::super::branch::BRANCHES;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{lemma_columns_apart, lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::nth;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::{lemma_filtered, lemma_genuine, lemma_sets_elements};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{
    columns_of, lemma_last, lemma_last_name, sets_in, with_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{is_behind, last_of, lemma_sets};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::puts::{lemma_puts, lemma_puts_flows, sets_as};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::{
    lemma_as_flows, lemma_as_worth, lemma_either, lemma_or_else, lemma_there_stays, or_else,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{Way, all_own, by_keys, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Shape, alike, event_of, fit, flows, sits};
use super::super::super::given::is_ticked;
#[cfg(verus_keep_ghost)]
use super::super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::captures::named_groups;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{column_of, field, holds, is_number};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::branches::{
    all_per_event, always, branched, chain_tried, guarding, per_event, piped, pipeline_reads,
    starts, through,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::{
    Means, means_at, one_after_another, reads_chain, step_means,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::filters::{filtered, genuine};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows;
use super::super::is_there;

mod chosen;
mod copies;
mod matches;
#[cfg(verus_keep_ghost)]
mod moves;

use copies::source_of;
#[cfg(verus_keep_ghost)]
use copies::{
    follows, lemma_fewer_settle, lemma_settles, lemma_source, lemma_weaker_met, met, settles,
    settling, source,
};

verus! {

/// One branch as it is read: what picks its events, what it then assigns, and the stages
/// that its pipeline means.
#[cfg(verus_keep_ghost)]
pub ghost struct Arm {
    /// What an event has to meet before the pipeline of the branch is asked of it: the guard
    /// of a branch of `match`, and nothing for one of `case`.
    pub guard: Test,
    /// Whether the pipeline keeps an event that is this row.
    pub test: Test,
    /// The fields it assigns, one after another, and what it assigns to each.
    pub to: Seq<(Text, flow::Says)>,
    /// The stages of its pipeline.
    pub stages: Seq<Stage>,
}

/// What is asked of the row that an event is.
pub open spec fn of_event(g: Ground, query: Text, cols: Layout, e: Event) -> Asked {
    asked(g, query, cols, row_of(e))
}

/// The guard of a branch of `case`: every event meets it.
spec fn everything() -> Test {
    |q: Asked| true
}

/// Whether a branch takes an event that is this row: it meets the guard, and the pipeline
/// keeps it.
pub open spec fn whole(arm: Arm) -> Test {
    |q: Asked| (arm.guard)(q) && (arm.test)(q)
}

/// The event with some assignments made, one after another, each value asked of one row.
pub open spec fn assigned_all(e: Event, to: Seq<(Text, flow::Says)>, q: Asked) -> Event
    decreases to.len(),
{
    if to.len() == 0 {
        e
    } else {
        rows::assigned(assigned_all(e, to.drop_last(), q), to.last().0, (to.last().1)(q))
    }
}

/// What a branch makes of an event that it takes.
pub open spec fn arm_after(arm: Arm, q: Asked, e: Event) -> Event {
    assigned_all(e, arm.to, q)
}

/// The same, as what is made of an event.
spec fn assigning(to: Seq<(Text, flow::Says)>) -> spec_fn(Asked, Event) -> Event {
    |q: Asked, e: Event| assigned_all(e, to, q)
}

/// Whether a value is the same of every row, and one string, as that of a literal is.
spec fn steady(says: flow::Says) -> bool {
    &&& forall|a: Asked, b: Asked| #[trigger] says(a) == #[trigger] says(b)
    &&& forall|q: Asked| settled(#[trigger] says(q)) && one_string(says(q))
}

/// Whether no field is assigned twice.
spec fn distinct(to: Seq<(Text, flow::Says)>) -> bool {
    forall|i: int, j: int|
        0 <= i < to.len() && 0 <= j < to.len() && i != j ==> (#[trigger] to[i]).0 != (
        #[trigger] to[j]).0
}

/// What is assigned to a field.
spec fn given_of(to: Seq<(Text, flow::Says)>, name: Text) -> Option<flow::Says>
    decreases to.len(),
{
    if to.len() == 0 {
        None
    } else if to.last().0 == name {
        Some(to.last().1)
    } else {
        given_of(to.drop_last(), name)
    }
}

proof fn lemma_given_of(to: Seq<(Text, flow::Says)>, name: Text)
    ensures
        given_of(to, name) is None ==> forall|i: int|
            0 <= i < to.len() ==> (#[trigger] to[i]).0 != name,
        given_of(to, name) is Some ==> exists|i: int|
            0 <= i < to.len() && (#[trigger] to[i]).0 == name && to[i].1 == given_of(to, name)->0,
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        lemma_given_of(less, name);
        assert(to[to.len() - 1] == to.last());
        if to.last().0 != name {
            assert(given_of(to, name) == given_of(less, name));
            if given_of(to, name) is None {
                assert forall|i: int| 0 <= i < to.len() implies (#[trigger] to[i]).0 != name by {
                    if i < less.len() {
                        assert(less[i] == to[i]);
                    }
                }
            } else {
                let i = choose|i: int|
                    0 <= i < less.len() && (#[trigger] less[i]).0 == name && less[i].1 == given_of(
                        less,
                        name,
                    )->0;
                assert(less[i] == to[i]);
            }
        }
    }
}

/// The value that the one assignment to a field has.
proof fn lemma_given_at(to: Seq<(Text, flow::Says)>, j: int)
    requires
        distinct(to),
        0 <= j < to.len(),
    ensures
        given_of(to, to[j].0) == Some(to[j].1),
{
    lemma_given_of(to, to[j].0);
    assert(given_of(to, to[j].0) is Some);
    let i = choose|i: int|
        0 <= i < to.len() && (#[trigger] to[i]).0 == to[j].0 && to[i].1 == given_of(to, to[j].0)->0;
    assert(i == j);
}

/// What a field holds behind the assignments of a branch.
proof fn lemma_assigned_all(e: Event, to: Seq<(Text, flow::Says)>, q: Asked, name: Text)
    requires
        distinct(to),
    ensures
        assigned_all(e, to, q)(name) == match given_of(to, name) {
            Some(says) => or_else(says(q), e(name)),
            None => e(name),
        },
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        assert(distinct(less)) by {
            assert forall|i: int, j: int|
                0 <= i < less.len() && 0 <= j < less.len() && i != j implies (#[trigger] less[i]).0
                != (#[trigger] less[j]).0 by {
                assert(less[i] == to[i] && less[j] == to[j]);
            }
        }
        lemma_assigned_all(e, less, q, name);
        assert(to[to.len() - 1] == to.last());
        if to.last().0 == name {
            lemma_given_of(less, name);
            if given_of(less, name) is Some {
                let i = choose|i: int|
                    0 <= i < less.len() && (#[trigger] less[i]).0 == name && less[i].1 == given_of(
                        less,
                        name,
                    )->0;
                assert(to[i] == less[i]);
            }
        }
    }
}

/// Whether some stages give, for an event alone, what is made of it where a test holds of
/// it, and nothing where the test does not.
spec fn gives_for(
    query: Text,
    cols: Layout,
    stages: Seq<Stage>,
    test: Test,
    made: spec_fn(Asked, Event) -> Event,
    good: spec_fn(Ground) -> bool,
) -> bool {
    forall|g: Ground, e: Event| #[trigger]
        genuine(g, query, cols, e) && good(g) ==> {
            let q = of_event(g, query, cols, e);
            let may = one_after_another(starts(g, seq![e]), stages);
            &&& test(q) ==> may(g, seq![made(q, e)])
            &&& !test(q) ==> may(g, Seq::<Event>::empty())
        }
}

/// Whether a test is what a stage that only filters says: the term is true where `says`
/// is, and the stage keeps the events that `says` holds of.
pub(super) open spec fn filter_read(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    step: Step,
    test: Predicate,
    says: Test,
) -> bool {
    &&& true_there(names, query, cols, test, says)
    &&& means_at(step_means(query, depth), cols, step, passing(query, cols, says), cols)
    &&& per_event(step)
}

/// The event as it was.
spec fn unchanged() -> spec_fn(Asked, Event) -> Event {
    |q: Asked, e: Event| e
}

/// Whether the stages of a branch are what the branch does to an event alone.
spec fn arm_reads(query: Text, cols: Layout, arm: Arm) -> bool {
    &&& arm.stages.len() > 0
    &&& gives_for(
        query,
        cols,
        arm.stages,
        arm.test,
        |q: Asked, e: Event| arm_after(arm, q, e),
        settling(query, cols, arm.to),
    )
}

/// The first branch from `k` on that takes the row, or how many branches there are.
pub open spec fn first_from(arms: Seq<Arm>, q: Asked, k: int) -> int
    decreases arms.len() - k,
{
    if k < 0 || k >= arms.len() || whole(arms[k])(q) {
        k
    } else {
        first_from(arms, q, k + 1)
    }
}

proof fn lemma_first(arms: Seq<Arm>, q: Asked, k: int)
    requires
        0 <= k <= arms.len(),
    ensures
        k <= first_from(arms, q, k) <= arms.len(),
        forall|j: int| k <= j < first_from(arms, q, k) ==> !whole(#[trigger] arms[j])(q),
        first_from(arms, q, k) < arms.len() ==> whole(arms[first_from(arms, q, k)])(q),
    decreases arms.len() - k,
{
    if k < arms.len() && !whole(arms[k])(q) {
        lemma_first(arms, q, k + 1);
    }
}

/// Whether some branch takes a row.
spec fn some_arm(arms: Seq<Arm>) -> Test {
    |q: Asked| first_from(arms, q, 0) < arms.len()
}

/// What a field holds behind the statement: what the first branch that takes the row
/// assigns to it, or else what it held. A row that no branch takes is not there.
spec fn field_says(arms: Seq<Arm>, name: Text) -> flow::Says {
    |q: Asked|
        {
            let k = first_from(arms, q, 0);
            if 0 <= k < arms.len() {
                arm_says(arms[k], name)(q)
            } else {
                Value::Missing
            }
        }
}

/// What a branch assigns, or what the field held where that is nothing.
spec fn given_or_field(given: flow::Says, name: Text) -> flow::Says {
    |q: Asked| or_else(given(q), field(q, name))
}

/// What a field holds behind one branch.
spec fn arm_says(arm: Arm, name: Text) -> flow::Says {
    |q: Asked|
        match given_of(arm.to, name) {
            Some(says) => or_else(says(q), field(q, name)),
            None => field(q, name),
        }
}

/// Whether the names that are set are each once, and are those of every assignment.
spec fn named(arms: Seq<Arm>, to: Seq<(Text, bool)>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < to.len() && 0 <= j < to.len() && i != j ==> (#[trigger] to[i]).0 != (
        #[trigger] to[j]).0
    &&& forall|k: int| 0 <= k < arms.len() ==> distinct((#[trigger] arms[k]).to)
    &&& forall|k: int, a: int|
        0 <= k < arms.len() && 0 <= a < arms[k].to.len() ==> among(to, (#[trigger] arms[k].to[a]).0)
}

/// Whether a field is one of those that are set.
spec fn among(to: Seq<(Text, bool)>, name: Text) -> bool {
    exists|i: int| 0 <= i < to.len() && (#[trigger] to[i]).0 == name
}

/// Whether a field is one of those names.
spec fn listed(names: Seq<String>, name: Text) -> bool {
    exists|i: int| 0 <= i < names.len() && (#[trigger] names[i])@ == name
}

/// The values that the columns are set to.
spec fn values_of(arms: Seq<Arm>, to: Seq<(Text, bool)>) -> flow::Each {
    |q: Asked| Seq::new(to.len(), |i: int| field_says(arms, to[i].0)(q))
}

/// The event with the columns set is what the branch that takes it makes of it.
proof fn lemma_set_is_after(
    g: Ground,
    query: Text,
    cols: Layout,
    arms: Seq<Arm>,
    to: Seq<(Text, bool)>,
    e: Event,
)
    requires
        genuine(g, query, cols, e),
        some_arm(arms)(of_event(g, query, cols, e)),
        named(arms, to),
    ensures
        ({
            let q = of_event(g, query, cols, e);
            alike(
                with_all(e, to, values_of(arms, to)(q)),
                arm_after(arms[first_from(arms, q, 0)], q, e),
            )
        }),
{
    let q = of_event(g, query, cols, e);
    lemma_first(arms, q, 0);
    let k = first_from(arms, q, 0);
    let arm = arms[k];
    let set = with_all(e, to, values_of(arms, to)(q));
    let after = arm_after(arm, q, e);
    assert forall|name: Text| name.len() > 0 implies #[trigger] set(name) == #[trigger] after(
        name,
    ) by {
        assert(e(name) == field(q, name));
        let columns = columns_of(to);
        lemma_last(columns, column_of(name));
        assert(distinct(arms[k].to));
        lemma_assigned_all(e, arm.to, q, name);
        let i = last_of(columns, column_of(name));
        if i >= 0 {
            assert(columns[i] == column_of(to[i].0));
            lemma_columns_apart(to[i].0, name);
            assert(to[i].0 == name);
            assert(set(name) == field_says(arms, name)(q));
            assert(set(name) == arm_says(arms[k], name)(q));
        } else {
            assert(set(name) == e(name));
            lemma_given_of(arm.to, name);
            if given_of(arm.to, name) is Some {
                let a = choose|a: int|
                    0 <= a < arm.to.len() && (#[trigger] arm.to[a]).0 == name && arm.to[a].1
                        == given_of(arm.to, name)->0;
                assert(among(to, arms[k].to[a].0));
                let j = choose|j: int| 0 <= j < to.len() && (#[trigger] to[j]).0 == name;
                assert(columns[j] == column_of(name));
                assert(columns.contains(column_of(name)));
            }
        }
    }
}

/// The events that a filter keeps, each replaced by the one that stands for it, and what
/// the statement gives for each event that there was.
proof fn lemma_weave(b0: Events, b1: Events, m1: Events, keep: spec_fn(Event) -> bool) -> (r: (
    Events,
    Seq<Events>,
))
    requires
        all_alike(b0.filter(keep), b1),
        m1.len() == b1.len(),
    ensures
        r.0.len() == b0.len(),
        r.1.len() == b0.len(),
        all_alike(b0, r.0),
        r.1.flatten() == m1,
        forall|i: int|
            0 <= i < b0.len() ==> if keep(#[trigger] b0[i]) {
                exists|j: int|
                    0 <= j < b1.len() && r.0[i] == #[trigger] b1[j] && r.1[i] == seq![m1[j]]
            } else {
                r.0[i] == b0[i] && r.1[i] == Seq::<Event>::empty()
            },
    decreases b0.len(),
{
    reveal(Seq::filter);
    if b0.len() == 0 {
        assert(b0.filter(keep) =~= Seq::<Event>::empty());
        assert(m1 =~= Seq::<Event>::empty());
        let outs = Seq::<Events>::empty();
        assert(outs.flatten() =~= m1);
        (Seq::<Event>::empty(), outs)
    } else {
        let rest = b0.drop_last();
        let last = b0.last();
        let few = rest.filter(keep);
        let (before, outs, more, inner) = if keep(last) {
            let n = b1.len() - 1;
            assert(b0.filter(keep) == few.push(last));
            assert(b1.len() == few.len() + 1);
            assert(all_alike(few, b1.drop_last())) by {
                assert forall|i: int| 0 <= i < few.len() implies alike(
                    #[trigger] few[i],
                    b1.drop_last()[i],
                ) by {
                    assert(alike(b0.filter(keep)[i], b1[i]));
                }
            }
            let (before, outs) = lemma_weave(rest, b1.drop_last(), m1.drop_last(), keep);
            assert(alike(b0.filter(keep)[n], b1[n]));
            (before.push(b1[n]), outs.push(seq![m1[n]]), seq![m1[n]], outs)
        } else {
            assert(b0.filter(keep) == few);
            let (before, outs) = lemma_weave(rest, b1, m1, keep);
            (before.push(last), outs.push(Seq::<Event>::empty()), Seq::<Event>::empty(), outs)
        };
        let had = outs.drop_last();
        assert(had =~= inner);
        assert(outs =~= had.push(more));
        had.lemma_flatten_push(more);
        assert(outs.flatten() =~= m1) by {
            if keep(last) {
                assert(had.flatten() == m1.drop_last());
                assert(m1.drop_last() + seq![m1.last()] =~= m1);
            } else {
                assert(had.flatten() == m1);
                assert(m1 + Seq::<Event>::empty() =~= m1);
            }
        }
        assert forall|i: int| 0 <= i < b0.len() implies alike(#[trigger] b0[i], before[i]) by {
            if i < rest.len() {
                assert(b0[i] == rest[i]);
            }
        }
        assert forall|i: int| 0 <= i < b0.len() implies if keep(#[trigger] b0[i]) {
            exists|j: int|
                0 <= j < b1.len() && before[i] == #[trigger] b1[j] && outs[i] == seq![m1[j]]
        } else {
            before[i] == b0[i] && outs[i] == Seq::<Event>::empty()
        } by {
            if i < rest.len() {
                assert(b0[i] == rest[i]);
                assert(outs[i] == had[i]);
                if keep(b0[i]) {
                    if keep(last) {
                        let j = choose|j: int|
                            0 <= j < b1.len() - 1 && before[i] == #[trigger] b1.drop_last()[j]
                                && had[i] == seq![m1.drop_last()[j]];
                        assert(before[i] == b1[j] && outs[i] == seq![m1[j]]);
                    } else {
                        let j = choose|j: int|
                            0 <= j < b1.len() && before[i] == #[trigger] b1[j] && had[i] == seq![
                                m1[j],
                            ];
                        assert(before[i] == b1[j] && outs[i] == seq![m1[j]]);
                    }
                }
            } else {
                if keep(last) {
                    let j = b1.len() - 1;
                    assert(before[i] == b1[j] && outs[i] == seq![m1[j]]);
                }
            }
        }
        (before, outs)
    }
}

/// The stages of the branches.
spec fn read_of(arms: Seq<Arm>) -> Seq<Stage> {
    Seq::new(arms.len(), |k: int| piped(arms[k].stages))
}

/// The guards of the branches, as guards of events.
spec fn guards_of(query: Text, cols: Layout, arms: Seq<Arm>) -> Seq<
    spec_fn(Ground, Event) -> bool,
> {
    Seq::new(arms.len(), |k: int| guarding(query, cols, arms[k].guard))
}

/// The statement that the branches are.
spec fn statement(query: Text, cols: Layout, arms: Seq<Arm>) -> Stage {
    branched(query, cols, guards_of(query, cols, arms), read_of(arms), true)
}

/// A test's copy says what the test says.
pub(super) proof fn lemma_same_test(
    names: Names,
    query: Text,
    cols: Layout,
    r: Predicate,
    of: Predicate,
    test: Test,
)
    requires
        true_there(names, query, cols, of, test),
        r.formal() == of.formal(),
    ensures
        true_there(names, query, cols, r, test),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] true_when(
        w,
        r,
        here,
        test(asked(ground(w), query, cols, here.row)),
    ) by {
        assert(true_when(w, of, here, test(asked(ground(w), query, cols, here.row))));
    }
}

/// Events that are kept by the branches' tests, each then made what its branch makes of
/// it, are what the statement gives.
proof fn lemma_taken(
    g: Ground,
    query: Text,
    cols: Layout,
    arms: Seq<Arm>,
    was: May,
    b0: Events,
    b1: Events,
    m1: Events,
    a: Events,
)
    requires
        closed(was),
        was(g, b0),
        forall|k: int| 0 <= k < arms.len() ==> arm_reads(query, cols, #[trigger] arms[k]),
        forall|k: int| 0 <= k < arms.len() ==> settles(g, query, cols, (#[trigger] arms[k]).to),
        forall|i: int| 0 <= i < b0.len() ==> genuine(g, query, cols, #[trigger] b0[i]),
        all_alike(b0.filter(|e: Event| some_arm(arms)(of_event(g, query, cols, e))), b1),
        m1.len() == b1.len(),
        forall|j: int|
            0 <= j < b1.len() ==> {
                let q = of_event(g, query, cols, #[trigger] b1[j]);
                &&& genuine(g, query, cols, b1[j])
                &&& some_arm(arms)(q)
                &&& alike(m1[j], arm_after(arms[first_from(arms, q, 0)], q, b1[j]))
            },
        all_alike(m1, a),
    ensures
        behind(was, statement(query, cols, arms))(g, a),
{
    let keep = |e: Event| some_arm(arms)(of_event(g, query, cols, e));
    let (before, outs) = lemma_weave(b0, b1, m1, keep);
    let guards = guards_of(query, cols, arms);
    let read = read_of(arms);
    assert(was(g, before));
    assert forall|i: int| 0 <= i < before.len() implies genuine(
        g,
        query,
        cols,
        #[trigger] before[i],
    ) && through(g, guards, read, true, before[i], outs[i]) by {
        let e = before[i];
        if keep(b0[i]) {
            let j = choose|j: int|
                0 <= j < b1.len() && before[i] == #[trigger] b1[j] && outs[i] == seq![m1[j]];
            assert(genuine(g, query, cols, b1[j]));
        } else {
            assert(genuine(g, query, cols, b0[i]));
        }
        let q = of_event(g, query, cols, e);
        lemma_first(arms, q, 0);
        let k = first_from(arms, q, 0);
        assert forall|j: int| 0 <= j < k implies crate::cql::stages::read::branches::passes_by(
            g,
            guards[j],
            #[trigger] read[j],
            true,
            e,
        ) by {
            assert(arm_reads(query, cols, arms[j]));
            assert(settles(g, query, cols, arms[j].to));
            assert(settling(query, cols, arms[j].to)(g));
            assert(!whole(arms[j])(q));
            assert(genuine(g, query, cols, e));
            assert((guards[j])(g, e) == (arms[j].guard)(q));
            if (arms[j].guard)(q) {
                let may = one_after_another(starts(g, seq![e]), arms[j].stages);
                assert(may(g, Seq::<Event>::empty()));
                assert(read[j](g, seq![e], Seq::<Event>::empty()));
            }
        }
        if keep(b0[i]) {
            let j = choose|j: int|
                0 <= j < b1.len() && before[i] == #[trigger] b1[j] && outs[i] == seq![m1[j]];
            assert(some_arm(arms)(q));
            let arm = arms[k];
            assert(arm_reads(query, cols, arm));
            assert(settles(g, query, cols, arm.to));
            assert(settling(query, cols, arm.to)(g));
            let after = arm_after(arm, q, e);
            let may = one_after_another(starts(g, seq![e]), arm.stages);
            assert(whole(arm)(q));
            assert(may(g, seq![after]));
            assert(closed(may)) by {
                lemma_behind_closed(
                    one_after_another(starts(g, seq![e]), arm.stages.drop_last()),
                    arm.stages.last(),
                );
            }
            assert(all_alike(seq![after], seq![m1[j]])) by {
                assert(alike(m1[j], after));
                assert forall|x: int| 0 <= x < 1 implies alike(
                    #[trigger] seq![after][x],
                    seq![m1[j]][x],
                ) by {}
            }
            assert(may(g, seq![m1[j]]));
            assert(read[k](g, seq![e], outs[i]));
            assert((guards[k])(g, e));
            assert(crate::cql::stages::read::branches::takes_branch(
                g,
                guards,
                read,
                true,
                e,
                k,
                outs[i],
            ));
        } else {
            assert(!some_arm(arms)(q));
            assert(k == arms.len());
        }
    }
    assert(statement(query, cols, arms)(g, before, m1)) by {
        assert(m1 == outs.flatten());
    }
    assert(was(g, before) && statement(query, cols, arms)(g, before, m1) && all_alike(m1, a));
}

// ---- The nodes
/// Each row of the table behind a filter is one that its condition holds of.
proof fn lemma_filtered_also(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    more: May,
    test: Predicate,
    said: Test,
)
    requires
        flows(input, names, s, may),
        flows(j, names, s, more),
        true_there(names, s.query, s.cols, test, said),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                input,
                *q,
            ) && says(test.formal(), condition)),
    ensures
        flows(
            j,
            names,
            Shape {
                also: |g: Ground, row: Record|
                    (s.also)(g, row) && said(asked(g, s.query, s.cols, row)),
                ..s
            },
            more,
        ),
{
    let also = |g: Ground, row: Record| (s.also)(g, row) && said(asked(g, s.query, s.cols, row));
    let t = Shape { also, ..s };
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), t, more, rows)) by {
        let g = ground(w);
        assert(table(w, p, at) matches Ok(rows) && sits(g, s, more, rows));
        if let means::Plan::Filter { input: q, condition } = p {
            assert(says_plan(input, *q));
            assert(table(w, *q, at.part(0)) matches Ok(inner) && sits(g, s, may, inner));
            let inner = table(w, *q, at.part(0))->Ok_0;
            let holds = |row: Record| said(asked(g, s.query, s.cols, row));
            let good = |row: Record| fit(g, s, row);
            assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
                w,
                condition,
                here,
                holds(here.row),
            ) by {
                assert(sound(g, s.query, s.cols, here.row));
                assert(true_when(w, test, here, said(asked(g, s.query, s.cols, here.row))));
            }
            lemma_filter_on(w, p, at, holds, good);
            let rows = table(w, p, at)->Ok_0;
            assert(rows == kept(inner, holds));
            assert forall|i: int| 0 <= i < rows.len() implies fit(
                g,
                t,
                (#[trigger] rows[i]).row,
            ) by {
                assert(fit(g, s, rows[i].row));
                inner.lemma_filter_pred(|one: opentide_semantics::env::Tuple| holds(one.row), i);
            }
            let order = choose|order: Seq<int>| #[trigger]
                crate::cql::flow::in_turn(g, s.by, rows, order);
            assert(crate::cql::flow::in_turn(g, t.by, rows, order));
            assert forall|order: Seq<int>| #[trigger]
                crate::cql::flow::in_turn(g, t.by, rows, order) implies more(
                g,
                crate::cql::flow::arranged(crate::cql::flow::events(g, t, rows), order),
            ) by {
                assert(crate::cql::flow::in_turn(g, s.by, rows, order));
                assert(crate::cql::flow::events(g, t, rows) =~= crate::cql::flow::events(
                    g,
                    s,
                    rows,
                ));
            }
        }
    }
}

/// What the `map` makes of an event: the columns set, from the row it is.
spec fn set_does(query: Text, cols: Layout, arms: Seq<Arm>, to: Seq<(Text, bool)>) -> spec_fn(
    Ground,
    Event,
    Event,
) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            let q = of_event(g, query, cols, x);
            &&& genuine(g, query, cols, x)
            &&& some_arm(arms)(q)
            &&& y == with_all(x, to, values_of(arms, to)(q))
        }
}

/// The `map` of the columns that the branches set, over the rows that some branch takes.
proof fn lemma_chosen(
    j: formal::Json,
    input: formal::Json,
    of: Seq<(String, Term)>,
    names: Names,
    query: Text,
    cols: Layout,
    keys: Seq<Way>,
    was_there: Set<Text>,
    there: Set<Text>,
    may: May,
    arms: Seq<Arm>,
    to: Seq<(Text, bool)>,
)
    requires
        flows(
            input,
            names,
            Shape {
                query,
                cols,
                by: by_keys(keys, false),
                also: |g: Ground, row: Record|
                    all_there(was_there, row) && some_arm(arms)(asked(g, query, cols, row)),
            },
            may,
        ),
        all_own(keys),
        crate::made::nodes::is_node(
            j,
            "map"@,
            seq![("input"@, input), ("set"@, crate::made::each_pair(of))],
        ),
        of.len() == to.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0@ == column_of(to[i].0),
        forall|i: int| 0 <= i < to.len() ==> can_set(cols, (#[trigger] to[i]).0),
        forall|i: int|
            0 <= i < to.len() ==> worth_there(
                names,
                query,
                cols,
                (#[trigger] of[i]).1,
                field_says(arms, to[i].0),
            ),
        forall|i: int|
            0 <= i < to.len() && (exists|x: means::Term| #[trigger] says_term(of[i].1.formal(), x))
                ==> holds_field(
                names,
                query,
                cols,
                field_says(arms, to[i].0),
                (#[trigger] to[i]).1,
            ),
        forall|n: Text| #[trigger]
            there.contains(n) ==> was_there.contains(n) && forall|i: int|
                0 <= i < to.len() ==> (#[trigger] to[i]).0 != n,
    ensures
        flows(
            j,
            names,
            Shape {
                query,
                cols: sets_in(cols, to),
                by: by_keys(keys, false),
                also: |g: Ground, row: Record| all_there(there, row),
            },
            behind(may, each_by(set_does(query, cols, arms, to))),
        ),
{
    let s = Shape {
        query,
        cols,
        by: by_keys(keys, false),
        also: |g: Ground, row: Record|
            all_there(was_there, row) && some_arm(arms)(asked(g, query, cols, row)),
    };
    let also = |g: Ground, row: Record| all_there(there, row);
    let by = columns(keys);
    let values = values_of(arms, to);
    let does = set_does(query, cols, arms, to);
    assert forall|p: means::Plan| #[trigger]
        says_plan(j, p) implies crate::cql::flow::maps::says_map(
        p,
        input,
        of,
        None,
        Seq::empty(),
    ) by {
        lemma_sets(j, input, of, p);
    }
    lemma_by_keys(keys, false);
    assert(crate::cql::flow::puts::puts(of, to, by));
    assert forall|i: int| 0 <= i < by.len() implies opentide_semantics::value::own(
        #[trigger] by[i],
    ) by {
        assert(by[i] == keys[i].0);
    }
    assert forall|k: int| 0 <= k < of.len() implies worth_there(
        names,
        query,
        cols,
        (#[trigger] of[k]).1,
        nth(values, k),
    ) by {
        assert(nth(values, k) =~= field_says(arms, to[k].0));
    }
    assert forall|k: int|
        0 <= k < to.len() && (exists|x: means::Term| #[trigger]
            says_term(of[k].1.formal(), x)) implies holds_field(
        names,
        query,
        cols,
        nth(values, k),
        (#[trigger] to[k]).1,
    ) by {
        assert(nth(values, k) =~= field_says(arms, to[k].0));
    }
    assert(sets_as(names, s, to, values, does)) by {
        assert forall|w: World, row: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row)]
            has_plans(w, names) && fit(ground(w), s, row) implies {
            let was = event_of(ground(w), s.query, s.cols, row);
            crate::cql::flow::changes(
                ground(w),
                does,
                was,
                with_all(was, to, values(asked(ground(w), s.query, s.cols, row))),
            )
        } by {
            let g = ground(w);
            assert(sound(g, query, cols, row));
            lemma_genuine(g, query, cols, row);
            let was = event_of(g, query, cols, row);
            let new = with_all(was, to, values(asked(g, query, cols, row)));
            assert(does(g, was, new) && alike(new, new));
        }
    }
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), also(ground(w), new)]
        has_plans(w, names) && fit(ground(w), s, row) && is_behind(
            row,
            new,
            of,
            values(asked(ground(w), s.query, s.cols, row)),
            None,
            Seq::empty(),
        ) implies also(ground(w), new) by {
        assert((s.also)(ground(w), row));
        assert forall|n: Text| #[trigger] there.contains(n) implies !(value_at(
            new,
            column_of(n),
        ) is Missing) by {
            lemma_puts(of, to, by, column_of(n));
            lemma_last_name(to, n);
            lemma_columns_apart(n, n);
            assert(was_there.contains(n));
        }
    }
    lemma_puts_flows(j, input, of, names, s, also, may, by, to, values, does);
}

} // verus!
verus! {

// ---- The stages of one branch
/// One more stage of a chain.
proof fn lemma_chain_more(
    means: Means,
    cols: Layout,
    steps: Seq<Step>,
    i: int,
    stages: Seq<Stage>,
    stage: Stage,
)
    requires
        0 <= i < steps.len(),
        reads_chain(means, cols, steps.take(i), stages, cols),
        means_at(means, cols, steps[i], stage, cols),
        stages.len() == i,
    ensures
        reads_chain(means, cols, steps.take(i + 1), stages.push(stage), cols),
{
    let (more, said) = (steps.take(i + 1), stages.push(stage));
    assert(more.drop_last() =~= steps.take(i));
    assert(said.drop_last() =~= stages);
    assert(means_at(means, cols, more.last(), said.last(), cols));
}

/// One event alone, kept or left out by a condition.
proof fn lemma_one_filtered(e: Event, holds: spec_fn(Event) -> bool)
    ensures
        seq![e].filter(holds) == if holds(e) {
            seq![e]
        } else {
            Seq::<Event>::empty()
        },
{
    reveal(Seq::filter);
    let one = seq![e];
    assert(one.drop_last() =~= Seq::<Event>::empty());
    assert(one.drop_last().filter(holds) =~= Seq::<Event>::empty()) by {
        reveal_with_fuel(Seq::filter, 2);
    }
    assert(Seq::<Event>::empty().push(e) =~= one);
}

/// A filter after filters.
proof fn lemma_and_filter(
    query: Text,
    cols: Layout,
    stages: Seq<Stage>,
    test: Test,
    says: Test,
    good: spec_fn(Ground) -> bool,
)
    requires
        gives_for(query, cols, stages, test, unchanged(), good),
    ensures
        gives_for(
            query,
            cols,
            stages.push(passing(query, cols, says)),
            |q: Asked| test(q) && says(q),
            unchanged(),
            good,
        ),
{
    let stage = passing(query, cols, says);
    let more = stages.push(stage);
    let both = |q: Asked| test(q) && says(q);
    assert(more.drop_last() =~= stages);
    assert forall|g: Ground, e: Event| #[trigger] genuine(g, query, cols, e) && good(g) implies {
        let q = of_event(g, query, cols, e);
        let may = one_after_another(starts(g, seq![e]), more);
        &&& both(q) ==> may(g, seq![unchanged()(q, e)])
        &&& !both(q) ==> may(g, Seq::<Event>::empty())
    } by {
        let q = of_event(g, query, cols, e);
        let was = one_after_another(starts(g, seq![e]), stages);
        let may = one_after_another(starts(g, seq![e]), more);
        assert(may == behind(was, stage));
        let holds_of = |x: Event| says(asked(g, query, cols, row_of(x)));
        let given = if test(q) {
            seq![e]
        } else {
            Seq::<Event>::empty()
        };
        assert(was(g, given)) by {
            assert(genuine(g, query, cols, e));
        }
        let made = given.filter(holds_of);
        if test(q) {
            lemma_one_filtered(e, holds_of);
        } else {
            reveal(Seq::filter);
            assert(made =~= Seq::<Event>::empty());
        }
        assert(stage(g, given, made)) by {
            assert forall|i: int| 0 <= i < given.len() implies genuine(
                g,
                query,
                cols,
                #[trigger] given[i],
            ) by {
                assert(given[i] == e);
            }
        }
        assert(all_alike(made, made)) by {
            assert forall|i: int| 0 <= i < made.len() implies alike(
                #[trigger] made[i],
                made[i],
            ) by {}
        }
        assert(was(g, given) && stage(g, given, made) && all_alike(made, made));
        assert(may(g, made));
    }
}

/// One assignment to an event that is that of a row: the row with the column set.
proof fn lemma_row_one(g: Ground, query: Text, had: Layout, x: Event, name: Text, v: Value) -> (r: (
    Layout,
    Event,
))
    requires
        genuine(g, query, had, x),
        can_set(had, name),
        !(v is Missing),
        settled(v),
        one_string(v),
    ensures
        genuine(g, query, r.0, r.1),
        forall|n: Text|
            n.len() > 0 ==> #[trigger] r.1(n) == if n == name {
                v
            } else {
                x(n)
            },
        r.0.lists == had.lists,
{
    let one = seq![(name, false)];
    let values = seq![v];
    let row = row_of(x);
    let new = with(row, column_of(name), v);
    assert(columns_of(one) =~= seq![column_of(name)]);
    assert(sets(row, new, one, values)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(one), c);
            if i >= 0 {
                values[i]
            } else {
                value_at(row, c)
            }
        } by {
            lemma_last(columns_of(one), c);
            lemma_with(row, column_of(name), v, c);
        }
    }
    assert forall|i: int| 0 <= i < one.len() implies can_set(had, (#[trigger] one[i]).0) && settled(
        values[i],
    ) && one_string(values[i]) && (one[i].1 ==> numeral(values[i]) || values[i] is Missing) by {}
    lemma_fields_set(g, query, had, row, new, one, values);
    let after = sets_in(had, one);
    lemma_sets_in(had, one);
    let made = event_of(g, query, after, new);
    lemma_genuine(g, query, after, new);
    assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == if n == name {
        v
    } else {
        x(n)
    } by {
        assert(made(n) == with_all(x, one, values)(n));
        lemma_last(columns_of(one), column_of(n));
        lemma_columns_apart(n, name);
        lemma_columns_apart(name, n);
    }
    (after, made)
}

/// The event that assignments made of values that a field may hold is that of a row: the row
/// with the columns set.
proof fn lemma_row_after(
    g: Ground,
    query: Text,
    cols: Layout,
    e: Event,
    to: Seq<(Text, flow::Says)>,
) -> (r: (Layout, Event))
    requires
        genuine(g, query, cols, e),
        forall|i: int| 0 <= i < to.len() ==> can_set(cols, (#[trigger] to[i]).0),
        settles(g, query, cols, to),
    ensures
        genuine(g, query, r.0, r.1),
        alike(r.1, assigned_all(e, to, of_event(g, query, cols, e))),
        r.0.lists == cols.lists,
        to.len() == 0 ==> r.0 == cols && r.1 == e,
    decreases to.len(),
{
    let q = of_event(g, query, cols, e);
    if to.len() == 0 {
        (cols, e)
    } else {
        let less = to.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies can_set(cols, (#[trigger] less[i]).0) by {
            assert(less[i] == to[i]);
        }
        assert(to =~= less.push(to.last()));
        lemma_fewer_settle(g, query, cols, less, to.last());
        let (had, x) = lemma_row_after(g, query, cols, e, less);
        assert(to[to.len() - 1] == to.last());
        let name = to.last().0;
        let v = (to.last().1)(q);
        if v is Missing {
            assert(assigned_all(e, to, q) == assigned_all(e, less, q));
            (had, x)
        } else {
            assert(can_set(had, name));
            assert(settled(to[to.len() - 1].1(q)) && one_string(to[to.len() - 1].1(q)));
            let (after, made) = lemma_row_one(g, query, had, x, name, v);
            assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == assigned_all(e, to, q)(
                n,
            ) by {
                assert(x(n) == assigned_all(e, less, q)(n));
            }
            (after, made)
        }
    }
}

/// An assignment after filters, or after filters and other assignments.
proof fn lemma_then_assign(
    query: Text,
    cols: Layout,
    stages: Seq<Stage>,
    test: Test,
    had: Seq<(Text, flow::Says)>,
    name: Text,
    value: flow::Says,
)
    requires
        gives_for(query, cols, stages, test, assigning(had), settling(query, cols, had)),
        had.len() > 0 ==> stages.len() > 0 && follows(value, had),
        distinct(had),
        forall|i: int| 0 <= i < had.len() ==> can_set(cols, (#[trigger] had[i]).0),
    ensures
        gives_for(
            query,
            cols,
            stages.push(each_by(assigns(name, value))),
            test,
            assigning(had.push((name, value))),
            settling(query, cols, had.push((name, value))),
        ),
{
    let stage = each_by(assigns(name, value));
    let more = stages.push(stage);
    let to = had.push((name, value));
    assert(more.drop_last() =~= stages);
    assert(to.drop_last() =~= had);
    assert forall|g: Ground, e: Event| #[trigger]
        genuine(g, query, cols, e) && settling(query, cols, to)(g) implies {
        let q = of_event(g, query, cols, e);
        let may = one_after_another(starts(g, seq![e]), more);
        &&& test(q) ==> may(g, seq![assigning(to)(q, e)])
        &&& !test(q) ==> may(g, Seq::<Event>::empty())
    } by {
        let q = of_event(g, query, cols, e);
        let was = one_after_another(starts(g, seq![e]), stages);
        let may = one_after_another(starts(g, seq![e]), more);
        assert(may == behind(was, stage));
        assert(settles(g, query, cols, to));
        lemma_fewer_settle(g, query, cols, had, (name, value));
        assert(settling(query, cols, had)(g));
        if test(q) {
            let (after, x) = lemma_row_after(g, query, cols, e, had);
            let given = seq![x];
            assert(was(g, seq![assigning(had)(q, e)]));
            assert(assigning(had)(q, e) == assigned_all(e, had, q));
            assert(was(g, given)) by {
                if had.len() == 0 {
                    assert(assigned_all(e, had, q) == x);
                } else {
                    lemma_behind_closed(
                        one_after_another(starts(g, seq![e]), stages.drop_last()),
                        stages.last(),
                    );
                    assert(all_alike(seq![assigned_all(e, had, q)], given)) by {
                        assert forall|i: int| 0 <= i < 1 implies alike(
                            #[trigger] seq![assigned_all(e, had, q)][i],
                            given[i],
                        ) by {}
                    }
                }
            }
            let asked_here = of_event(g, query, after, x);
            let y = rows::assigned(x, name, value(asked_here));
            let made = seq![y];
            assert(value(asked_here) == value(q)) by {
                if had.len() == 0 {
                    assert(after == cols && x == e);
                } else if !steady(value) {
                    // The field that is copied is one that none of them has set.
                    let m = choose|m: Text| #[trigger]
                        copies::copies(value, m) && copies::unset(had, m);
                    lemma_given_of(had, m);
                    lemma_assigned_all(e, had, q, m);
                    assert(x(m) == e(m));
                    assert(x(m) == field(asked_here, m));
                    assert(e(m) == field(q, m));
                    assert(value(asked_here) == field(asked_here, m));
                    assert(value(q) == field(q, m));
                }
            }
            assert(stage(g, given, made)) by {
                let does = assigns(name, value);
                assert forall|i: int| 0 <= i < given.len() implies does(
                    g,
                    given[i],
                    #[trigger] made[i],
                ) by {
                    assert(given[i] == x && made[i] == y);
                    assert(crate::cql::flow::is_row(g, asked_here, x));
                }
            }
            let target = seq![assigning(to)(q, e)];
            assert(all_alike(made, target)) by {
                assert forall|i: int| 0 <= i < made.len() implies alike(
                    #[trigger] made[i],
                    target[i],
                ) by {
                    assert(assigning(to)(q, e) == rows::assigned(
                        assigned_all(e, had, q),
                        name,
                        value(q),
                    ));
                }
            }
            assert(was(g, given) && stage(g, given, made) && all_alike(made, target));
            assert(may(g, target));
        } else {
            let none = Seq::<Event>::empty();
            assert(was(g, none));
            assert(stage(g, none, none));
            assert(all_alike(none, none));
            assert(was(g, none) && stage(g, none, none) && all_alike(none, none));
        }
    }
}

/// Whether an expression is a literal.
spec fn literal(expr: Expr) -> bool {
    expr.is is Text || expr.is is Number || expr.is is Signed || expr.is is Bool
}

/// A literal is one string, the same of every row.
proof fn lemma_literal(expr: Expr, depth: nat)
    requires
        literal(expr),
        depth < DEPTH,
    ensures
        steady(|q: Asked| meaning::value(q, expr, depth)),
{
    let says = |q: Asked| meaning::value(q, expr, depth);
    let v = match expr.is {
        Kind::Text(s) => Value::Str(s@),
        Kind::Number(s) => meaning::written_number(s@),
        Kind::Signed(s) => meaning::written_number(s@),
        Kind::Bool(b, _) => Value::Bool(b),
        _ => Value::Missing,
    };
    assert forall|q: Asked| #[trigger] says(q) == v by {}
    match expr.is {
        Kind::Number(s) => lemma_written(s@),
        Kind::Signed(s) => lemma_written(s@),
        _ => {},
    }
    assert(one_string(v));
    assert(settled(v));
    assert forall|a: Asked, b: Asked| #[trigger] says(a) == #[trigger] says(b) by {
        assert(says(a) == v);
        assert(says(b) == v);
    }
    assert forall|q: Asked| settled(#[trigger] says(q)) && one_string(says(q)) by {
        assert(says(q) == v);
    }
}

/// Whether all of some tests hold.
spec fn all_of(of: Seq<Test>) -> Test {
    |q: Asked| forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i])(q)
}

proof fn lemma_all_of_push(of: Seq<Test>, one: Test)
    ensures
        all_of(of.push(one)) =~= (|q: Asked| all_of(of)(q) && one(q)),
{
    assert forall|q: Asked| #[trigger] all_of(of.push(one))(q) == (all_of(of)(q) && one(q)) by {
        let more = of.push(one);
        if all_of(more)(q) {
            assert(more[of.len() as int](q));
            assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i])(q) by {
                assert(more[i](q));
            }
        }
    }
}

/// Whether what a `map` is to set is what an arm assigns.
spec fn set_ok(
    names: Names,
    query: Text,
    cols: Layout,
    one: (String, Term, bool),
    to: (Text, flow::Says),
) -> bool {
    &&& to.0 == one.0@
    &&& one.0@.len() > 0
    &&& can_set(cols, one.0@)
    &&& worth_there(names, query, cols, one.1, to.1)
    &&& holds_field(names, query, cols, to.1, one.2)
}

/// Whether a branch is read as `arm`, and the module's parts say what it does.
spec fn branch_ok(
    names: Names,
    query: Text,
    cols: Layout,
    test: Predicate,
    set: Seq<(String, Term, bool)>,
    arm: Arm,
) -> bool {
    &&& true_there(names, query, cols, test, whole(arm))
    &&& set.len() == arm.to.len()
    &&& distinct(arm.to)
    &&& forall|i: int|
        0 <= i < set.len() ==> set_ok(names, query, cols, #[trigger] set[i], arm.to[i])
    &&& arm_reads(query, cols, arm)
}

} // verus!
/// One branch, lowered: the test that picks its rows, and the fields it then sets, each with
/// whether that is a number.
#[verus_verify]
struct Picked {
    test: Predicate,
    set: Vec<(String, Term, bool)>,
    #[cfg(verus_keep_ghost_body)]
    arm: Ghost<Arm>,
}

verus! {

spec fn picked_ok(names: Names, query: Text, cols: Layout, one: Picked) -> bool {
    branch_ok(names, query, cols, one.test, one.set@, one.arm@)
}

/// The arms of the branches that are lowered.
spec fn arms_of(of: Seq<Picked>) -> Seq<Arm> {
    of.map_values(|one: Picked| one.arm@)
}

} // verus!
/// Whether an expression is a literal.
#[verus_verify]
#[verus_spec(r => ensures r == literal(*expr))]
fn is_literal(expr: &Expr) -> bool {
    matches!(
        expr.is,
        Kind::Text(_) | Kind::Number(_) | Kind::Signed(_) | Kind::Bool(..)
    )
}

/// Whether a function is one of those that only filter.
#[verus_verify]
fn only_filters(name: &str) -> bool {
    name == "in"
        || name == "cidr"
        || name == "wildcard"
        || name == "regex"
        || name == "test"
        || name == "text:contains"
        || name == "text:startsWith"
        || name == "text:endsWith"
        || name == "array:contains"
        || name == "array:regex"
        || name == "array:exists"
}

/// Whether a branch is filters and then assignments, by its stages alone.
#[verus_verify]
fn is_usual_branch(pipeline: &Pipeline) -> bool {
    let steps = pipeline.steps.as_slice();
    if steps.is_empty() {
        return false;
    }
    let mut assigned = false;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= steps@.len(),
        decreases steps@.len() - j,
    ))]
    while j < steps.len() {
        let usual = match &steps[j].is {
            Written::Filter(_) => !assigned,
            Written::Call(call) | Written::Not(call) | Written::Into(_, Called::Plain(call)) => {
                !assigned && only_filters(call.name.as_str())
            }
            Written::Assign(_) => {
                assigned = true;
                true
            }
            _ => false,
        };
        if !usual {
            return false;
        }
        j += 1;
    }
    true
}

impl Lowerer<'_> {
    /// [`Lowerer::usual_value`], for `branch.rs`, which is not verified.
    pub(in crate::cql) fn assigned_value(
        &mut self,
        assignment: &Assignment,
        cols: &Columns,
    ) -> Option<(String, Term, bool)> {
        self.usual_value(assignment, cols)
    }
}

/// Whether every branch is filters and then assignments, so that nothing is made
/// of a statement of another form.
#[verus_verify]
fn is_usual(branches: &[Pipeline]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= branches@.len(),
        decreases branches@.len() - i,
    ))]
    while i < branches.len() {
        if !is_usual_branch(&branches[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lowerer<'_> {
    /// `case { }`: the usual form as one filter and one `map`, any other as yet unproved.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (case_means(old(self).query@, old(flow).cols.layout(), branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn case_entry(
        &mut self,
        branches: &[Pipeline],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        if !self.case_usual(branches, flow, at) && !self.case_chain(branches, flow, at) {
            self.case_rest(branches, flow, at);
        }
    }

    /// The usual form of `case`. Whether the statement is one of it; where it is not,
    /// the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    case_means(old(self).query@, old(flow).cols.layout(), branches@, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_usual(&mut self, branches: &[Pipeline], flow: &mut Flow, at: ByteSpan) -> bool {
        if branches.is_empty()
            || branches.len() > BRANCHES
            || self.depth >= DEPTH / 4
            || !is_usual(branches)
        {
            return false;
        }
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost cols = flow.cols.layout();
        }
        self.depth += 1;
        let mut picked: Vec<Picked> = Vec::with_capacity(branches.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= branches@.len(),
                picked@.len() == i,
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth as nat == depth + 1,
                self.depth == old(self).depth + 1,
                old(self).depth < DEPTH / 4,
                flow.cols.layout() == cols,
                *flow == *old(flow),
                forall|k: int| 0 <= k < i ==> {
                    &&& picked_ok(plans, query, cols, #[trigger] picked@[k])
                    &&& picked@[k].arm@.guard == everything()
                    &&& reads_chain(step_means(query, depth + 1), cols, branches@[k].steps@, picked@[k].arm@.stages, cols)
                    &&& all_per_event(branches@[k])
                },
            decreases branches@.len() - i,
        ))]
        while i < branches.len() {
            match self.usual_branch(&branches[i], &flow.cols) {
                Some(one) => picked.push(one),
                None => {
                    self.depth -= 1;
                    return false;
                }
            }
            i += 1;
        }
        self.depth -= 1;
        proof_decl! { let ghost all = picked@; }
        self.taken(flow, picked, at);
        proof! {
            let arms = arms_of(all);
            let s = statement(query, cols, arms);
            let read = read_of(arms);
            assert(read.len() == branches@.len());
            assert(guards_of(query, cols, arms) =~= Seq::new(read.len(), |k: int| always())) by {
                assert forall|k: int| 0 <= k < arms.len() implies #[trigger] guards_of(query, cols, arms)[k] == always() by {
                    assert(picked_ok(plans, query, cols, all[k]));
                    assert(guarding(query, cols, everything()) =~= always());
                }
            }
            assert forall|k: int| 0 <= k < branches@.len() implies all_per_event(
                #[trigger] branches@[k],
            ) by {
                assert(picked_ok(plans, query, cols, all[k]));
            }
            assert forall|k: int| 0 <= k < branches@.len() implies pipeline_reads(
                query,
                depth,
                cols,
                branches@[k],
                #[trigger] read[k],
            ) by {
                assert(picked_ok(plans, query, cols, all[k]));
                assert(arms[k] == all[k].arm@);
                assert(chain_tried(arms[k].stages, cols));
                assert(read[k] == piped(arms[k].stages));
            }
            assert(depth < DEPTH);
            assert(s == branched(query, cols, Seq::new(read.len(), |k: int| always()), read, true));
            assert(case_means(query, cols, branches@, depth, s, flow.cols.layout()));
        }
        true
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A test at another place as well: an `all` of one, which says what the test says.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<Layout>, Ghost(says): Ghost<Test>
        requires
            true_there(self.plans(), self.query@, cols, test, says),
        ensures
            true_there(self.plans(), self.query@, cols, r, says),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn standing(&self, test: Predicate, at: ByteSpan) -> Predicate {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost one = test;
        }
        let of = vec![test];
        proof_decl! { let ghost each = of@; }
        let r = placed::all(&self.s, of, at);
        proof! {
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                implies #[trigger] true_when(w, r, here, says(asked(ground(w), query, cols, here.row))) by {
                let q = asked(ground(w), query, cols, here.row);
                let hold = seq![says(q)];
                assert(true_when(w, one, here, says(q)));
                assert(each.len() == 1 && each[0] == one);
                assert(each_when(w, each, here, hold));
                assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == says(q)) by {
                    assert(hold[0] == says(q));
                }
            }
        }
        r
    }

    /// The test of a filter function that adds no field and is lowered. `None` for any
    /// other call.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(test) ==> {
                &&& true_there(old(self).plans(), old(self).query@, cols.layout(), test, says_call(*call, false, old(self).depth as nat))
                &&& call_captures(old(self).query@, *call, old(self).depth as nat).len() == 0
                &&& family(call.name@, argument(args_of(*call), "index"@) is Some) is Other
            },
    )]
    fn usual_call(&mut self, call: &Call, cols: &Columns) -> Option<Predicate> {
        if !call.known || writes_list(call, cols) || beyond_the_pages(call) {
            return None;
        }
        if !matches!(family_of(call), Family::Other) {
            return None;
        }
        let cond = self.call_tested(call, cols)?;
        if !cond.extracts.is_empty() {
            return None;
        }
        Some(cond.test)
    }

    /// The value that an assignment gives, where it is one that is read as a value and
    /// not as a stage of its own: the name it is assigned to, the term, and whether that
    /// is a number.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some((name, value, number)) ==> {
                let says = |q: Asked| meaning::value(q, *assignment.value, old(self).depth as nat);
                &&& assign_stage(*assignment, old(self).depth as nat) == Some(each_by(assigns(name@, says)))
                &&& name_in(*assignment.field) == Some(name@)
                &&& name@.len() > 0
                &&& can_set(cols.layout(), name@)
                &&& worth_there(old(self).plans(), old(self).query@, cols.layout(), value, says)
                &&& holds_field(old(self).plans(), old(self).query@, cols.layout(), says, number)
                &&& (assignment.value.is matches Kind::Call(c) ==> family(c.name@, argument(args_of(c), "index"@) is Some) is Other)
                &&& (literal(*assignment.value) && old(self).depth < DEPTH ==> steady(says))
            },
    )]
    #[expect(clippy::collapsible_if, reason = "Verus has no `let` in a condition")]
    fn usual_value(
        &mut self,
        assignment: &Assignment,
        cols: &Columns,
    ) -> Option<(String, Term, bool)> {
        let written = text_written(&assignment.field)?;
        // No page says what a name in backticks inside a text is.
        if is_ticked(written.as_str()) {
            return None;
        }
        let name = bare(written.as_str());
        if name.is_empty() || cols.within(&name) {
            return None;
        }
        if let Kind::Call(call) = &assignment.value.is {
            if !matches!(family_of(call), Family::Other)
                || !(self.is_value_call(call, cols) || given(call, "as").is_some())
            {
                return None;
            }
        }
        let (value, number) = self.valued(&assignment.value, cols);
        proof! {
            if literal(*assignment.value) && old(self).depth < DEPTH {
                lemma_literal(*assignment.value, old(self).depth as nat);
            }
        }
        Some((name, value, number))
    }

    /// One stage of a branch that only filters, as the test that picks its events;
    /// `None` for any other.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(test) ==> exists|one: Test| #[trigger] filter_read(
                old(self).plans(), old(self).query@, cols.layout(), old(self).depth as nat, *step, test, one),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn usual_filter(
        &mut self,
        step: &opentide_cql::reading::Step,
        cols: &Columns,
    ) -> Option<Predicate> {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost layout = cols.layout();
            let ghost means = step_means(query, depth);
            let ghost mut found: Test = arbitrary();
        }
        let test = match &step.is {
            Written::Filter(filter) => {
                let cond = self.matching(filter, cols);
                if !cond.extracts.is_empty() {
                    return None;
                }
                proof_decl! { let ghost one: Test = |q: Asked| holds(q, *filter, depth); }
                proof! {
                    let of = named_groups(*filter, depth);
                    assert(of.len() == 0);
                    let stage = passing(query, layout, one);
                    assert(filtered(query, layout, *filter, depth) == stage);
                    assert(means_at(means, layout, *step, stage, layout));
                    assert(filter_read(plans, query, layout, depth, *step, cond.test, one));
                    found = one;
                }
                Some(cond.test)
            }
            Written::Call(call) => {
                let test = self.usual_call(call, cols)?;
                proof_decl! { let ghost one = says_call(*call, false, depth); }
                proof! {
                    let stage = passing(query, layout, one);
                    assert(test_means(query, layout, *call, false, depth, stage, layout));
                    assert(run_says(0, query, layout, *call, depth, stage, layout));
                    lemma_run_means(0, query, layout, *call, depth, stage, layout);
                    assert(bound_as(query, *call, None, *call));
                    assert(call_means(query, layout, *call, None, depth, stage, layout));
                    assert(means_at(means, layout, *step, stage, layout));
                    assert(filter_read(plans, query, layout, depth, *step, test, one));
                    found = one;
                }
                Some(test)
            }
            Written::Into(field, Called::Plain(call)) => {
                if !matches!(family_of(call), Family::Other) {
                    return None;
                }
                let mut bound = cloned_call(call);
                bind_field(&mut bound, cloned_arg(field), self.query);
                let test = self.usual_call(&bound, cols)?;
                proof_decl! { let ghost one = says_call(bound, false, depth); }
                proof! {
                    let stage = passing(query, layout, one);
                    assert(test_means(query, layout, bound, false, depth, stage, layout));
                    assert(run_says(0, query, layout, bound, depth, stage, layout));
                    lemma_run_means(0, query, layout, bound, depth, stage, layout);
                    assert(bound_as(query, *call, Some(*field), bound));
                    assert(call_means(query, layout, *call, Some(*field), depth, stage, layout));
                    assert(means_at(means, layout, *step, stage, layout));
                }
                // `field =~` is part of the step, so the step's place is not the call's.
                proof_with! { Ghost(layout), Ghost(one) }
                let test = self.standing(test, step.at);
                proof! {
                    assert(filter_read(plans, query, layout, depth, *step, test, one));
                    found = one;
                }
                Some(test)
            }
            Written::Not(call) => {
                // "No page says what `!` makes of" a `regex()` that keeps every event.
                if call.name.as_str() == "regex"
                    && !matches!(switched(call, "strict", true), Some(true))
                {
                    return None;
                }
                let inner = self.usual_call(call, cols)?;
                proof! { lemma_turned(*call, depth); }
                let test = self.not_at(inner, call.at, step.at);
                proof_decl! { let ghost one = says_call(*call, true, depth); }
                proof! {
                    assert forall|w: World, here: Scope|
                        has_plans(w, plans) && #[trigger] sound(ground(w), query, layout, here.row)
                        implies #[trigger] true_when(w, test, here, one(asked(ground(w), query, layout, here.row))) by {
                        let q = asked(ground(w), query, layout, here.row);
                        assert(true_when(w, inner, here, says_call(*call, false, depth)(q)));
                        assert(one(q) == !says_call(*call, false, depth)(q));
                    }
                    let stage = passing(query, layout, one);
                    assert(test_means(query, layout, *call, true, depth, stage, layout));
                    assert(bound_as(query, *call, None, *call));
                    assert(negated_means(query, layout, *call, None, depth, stage, layout));
                    assert(means_at(means, layout, *step, stage, layout));
                    assert(filter_read(plans, query, layout, depth, *step, test, one));
                    found = one;
                }
                Some(test)
            }
            _ => None,
        };
        proof! {
            assert(test matches Some(one) ==> filter_read(plans, query, layout, depth, *step, one, found));
        }
        test
    }

    /// One branch of the usual form; `None` for any other.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(one) ==> {
                &&& picked_ok(old(self).plans(), old(self).query@, cols.layout(), one)
                &&& one.arm@.guard == everything()
                &&& reads_chain(step_means(old(self).query@, old(self).depth as nat), cols.layout(), pipeline.steps@, one.arm@.stages, cols.layout())
                &&& all_per_event(*pipeline)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn usual_branch(&mut self, pipeline: &Pipeline, cols: &Columns) -> Option<Picked> {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost layout = cols.layout();
            let ghost means = step_means(query, depth);
            let ghost mut says: Seq<Test> = Seq::empty();
            let ghost mut stages: Seq<Stage> = Seq::empty();
            let ghost mut to: Seq<(Text, flow::Says)> = Seq::empty();
        }
        let steps = pipeline.steps.as_slice();
        if steps.is_empty() {
            return None;
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut set: Vec<(String, Term, bool)> = Vec::new();
        let mut i = 0;
        proof! {
            assert(steps@.take(0) =~= Seq::empty());
            assert(assigning(to) =~= unchanged());
            assert(gives_for(query, layout, stages, all_of(says), unchanged(), settling(query, layout, to))) by {
                assert forall|g: Ground, e: Event| #[trigger] genuine(g, query, layout, e) && settling(query, layout, to)(g) implies {
                    let q = of_event(g, query, layout, e);
                    let may = one_after_another(starts(g, seq![e]), stages);
                    &&& all_of(says)(q) ==> may(g, seq![unchanged()(q, e)])
                    &&& !all_of(says)(q) ==> may(g, Seq::<Event>::empty())
                } by {
                    assert(all_of(says)(of_event(g, query, layout, e)));
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= steps@.len(),
                steps@ == pipeline.steps@,
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                cols.layout() == layout,
                means == step_means(query, depth),
                stages.len() == i,
                reads_chain(means, layout, steps@.take(i as int), stages, layout),
                forall|k: int| 0 <= k < i ==> per_event(#[trigger] steps@[k]),
                tests@.len() == says.len(),
                forall|k: int| 0 <= k < says.len() ==> true_there(plans, query, layout, #[trigger] tests@[k], says[k]),
                depth < DEPTH,
                set@.len() == to.len(),
                set@.len() <= i,
                distinct(to),
                to.len() > 0 ==> stages.len() > 0,
                forall|k: int| 0 <= k < set@.len() ==> set_ok(plans, query, layout, #[trigger] set@[k], to[k]),
                gives_for(query, layout, stages, all_of(says), assigning(to), settling(query, layout, to)),
            decreases steps@.len() - i,
        ))]
        while i < steps.len() {
            let step = &steps[i];
            proof_decl! { let ghost (had, before, was_to) = (stages, says, to); }
            // A filter after an assignment may read what it set.
            if !set.is_empty() && !matches!(&step.is, Written::Assign(_)) {
                return None;
            }
            proof! {
                if !(step.is is Assign) {
                    assert(to =~= Seq::empty());
                    assert(assigning(to) =~= unchanged());
                }
            }
            // The test that the step adds, for a step that is a filter.
            let test = match &step.is {
                Written::Filter(_)
                | Written::Call(_)
                | Written::Into(_, Called::Plain(_))
                | Written::Not(_) => {
                    let test = self.usual_filter(step, cols)?;
                    proof_decl! {
                        let ghost one: Test = choose|one: Test| filter_read(plans, query, layout, depth, *step, test, one);
                    }
                    proof! {
                        let stage = passing(query, layout, one);
                        lemma_and_filter(query, layout, had, all_of(before), one, settling(query, layout, to));
                        says = before.push(one);
                        stages = had.push(stage);
                    }
                    Some(test)
                }
                Written::Assign(assignment) => {
                    let literally = is_literal(&assignment.value);
                    let copied = source_of(&assignment.value);
                    // An assignment after another reads the event that the other one changed: only a
                    // literal, or a copy of a field that was not set, is the same of both.
                    if !(set.is_empty() || literally || copied.is_some()) {
                        return None;
                    }
                    let (name, value, number) = self.usual_value(assignment, cols)?;
                    let mut at = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            at <= set@.len(),
                            forall|k: int| 0 <= k < at ==> (#[trigger] set@[k]).0@ != name@,
                        decreases set@.len() - at,
                    ))]
                    while at < set.len() && set[at].0.as_str() != name.as_str() {
                        at += 1;
                    }
                    if at != set.len() {
                        return None;
                    }
                    // A copy of a field that the branch has set reads what it set.
                    if let Some(from) = copied {
                        let mut of = 0;
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                of <= set@.len(),
                                forall|k: int| 0 <= k < of ==> (#[trigger] set@[k]).0@ != from@,
                            decreases set@.len() - of,
                        ))]
                        while of < set.len() && set[of].0.as_str() != from {
                            of += 1;
                        }
                        if of != set.len() {
                            return None;
                        }
                    }
                    proof_decl! { let ghost one: flow::Says = |q: Asked| meaning::value(q, *assignment.value, depth); }
                    proof! {
                        let stage = each_by(assigns(name@, one));
                        assert(assign_says(0, query, layout, *assignment, depth, stage, layout));
                        lemma_assign_means(0, query, layout, *assignment, depth, stage, layout);
                        assert(means_at(means, layout, *step, stage, layout));
                        assert forall|k: int| 0 <= k < was_to.len() implies can_set(layout, (#[trigger] was_to[k]).0) by {
                            assert(set_ok(plans, query, layout, set@[k], was_to[k]));
                        }
                        if source(*assignment.value) is Some {
                            lemma_source(*assignment.value, depth);
                        }
                        if literal(*assignment.value) {
                            assert(steady(one));
                        }
                        if was_to.len() > 0 {
                            if !literal(*assignment.value) {
                                let m = source(*assignment.value)->0;
                                assert(copies::copies(one, m));
                                assert(copies::unset(was_to, m)) by {
                                    assert forall|k: int| 0 <= k < was_to.len() implies (#[trigger] was_to[k]).0 != m by {
                                        assert(set_ok(plans, query, layout, set@[k], was_to[k]));
                                    }
                                }
                            }
                            assert(follows(one, was_to));
                        }
                        lemma_then_assign(query, layout, had, all_of(before), was_to, name@, one);
                        to = was_to.push((name@, one));
                        stages = had.push(stage);
                        assert(distinct(to)) by {
                            assert forall|a: int, b: int|
                                0 <= a < to.len() && 0 <= b < to.len() && a != b implies (#[trigger] to[a]).0 != (#[trigger] to[b]).0 by {
                                if a < was_to.len() {
                                    assert(to[a] == was_to[a]);
                                    assert(set_ok(plans, query, layout, set@[a], was_to[a]));
                                }
                                if b < was_to.len() {
                                    assert(to[b] == was_to[b]);
                                    assert(set_ok(plans, query, layout, set@[b], was_to[b]));
                                }
                            }
                        }
                    }
                    set.push((name, value, number));
                    proof! {
                        assert forall|k: int| 0 <= k < set@.len() implies set_ok(plans, query, layout, #[trigger] set@[k], to[k]) by {
                            if k < was_to.len() {
                                assert(to[k] == was_to[k]);
                            }
                        }
                    }
                    None
                }
                _ => return None,
            };
            proof! {
                assert(per_event(*step));
                lemma_chain_more(means, layout, steps@, i as int, had, stages.last());
                assert(had.push(stages.last()) =~= stages);
            }
            if let Some(test) = test {
                proof! { lemma_all_of_push(before, says.last()); }
                tests.push(test);
            }
            i += 1;
        }
        proof! { assert(steps@.take(steps@.len() as int) =~= steps@); }
        proof_decl! { let ghost each = tests@; }
        // The assignments are the last steps. No node is their own: the place of the last
        // stands on the test that picks their events, as every stage has a place in the
        // module. That of each one before stands on a conjunction of that test alone.
        let assigns = !set.is_empty();
        let place = if assigns {
            steps[steps.len() - 1].at
        } else {
            pipeline.at
        };
        let test = if tests.is_empty() {
            placed::literal(&self.s, true, place)
        } else if tests.len() == 1 && !assigns {
            tests.remove(0)
        } else {
            placed::all(&self.s, tests, place)
        };
        proof_decl! {
            let ghost arm = Arm { guard: everything(), test: all_of(says), to, stages };
        }
        proof! {
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, layout, here.row)
                implies #[trigger] true_when(w, test, here, all_of(says)(asked(ground(w), query, layout, here.row))) by {
                let q = asked(ground(w), query, layout, here.row);
                let hold = Seq::new(says.len(), |k: int| (says[k])(q));
                assert(each_when(w, each, here, hold)) by {
                    assert forall|k: int| 0 <= k < each.len() implies true_when(w, #[trigger] each[k], here, hold[k]) by {
                        assert(true_there(plans, query, layout, each[k], says[k]));
                    }
                }
                assert(all_of(says)(q) == forall|k: int| 0 <= k < hold.len() ==> hold[k]) by {
                    if all_of(says)(q) {
                        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                            assert((says[k])(q));
                        }
                    }
                    if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                        assert forall|k: int| 0 <= k < says.len() implies (#[trigger] says[k])(q) by {
                            assert(hold[k]);
                        }
                    }
                }
                if each.len() == 1 {
                    assert(true_when(w, each[0], here, hold[0]));
                    assert(all_of(says)(q) == hold[0]);
                }
            }
            assert(true_there(plans, query, layout, test, all_of(says)));
            assert(whole(arm) =~= all_of(says));
            assert(arm_reads(query, layout, arm)) by {
                assert(gives_for(query, layout, stages, arm.test, |q: Asked, e: Event| arm_after(arm, q, e), settling(query, layout, arm.to))) by {
                    assert forall|g: Ground, e: Event| #[trigger] genuine(g, query, layout, e) && settling(query, layout, arm.to)(g) implies {
                        let q = of_event(g, query, layout, e);
                        let may = one_after_another(starts(g, seq![e]), stages);
                        &&& (arm.test)(q) ==> may(g, seq![arm_after(arm, q, e)])
                        &&& !(arm.test)(q) ==> may(g, Seq::<Event>::empty())
                    } by {
                        let q = of_event(g, query, layout, e);
                        assert(arm_after(arm, q, e) == assigning(to)(q, e));
                    }
                }
            }
        }
        let mut test = test;
        let mut k = steps.len() - set.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= steps@.len(),
                true_there(plans, query, layout, test, all_of(says)),
            decreases steps@.len() - k,
        ))]
        while steps.len() - k > 1 {
            proof_decl! { let ghost before = test; }
            let one = vec![test];
            proof_decl! { let ghost given = one@; }
            test = placed::all(&self.s, one, steps[k].at);
            proof! {
                assert forall|w: World, here: Scope|
                    has_plans(w, plans) && #[trigger] sound(ground(w), query, layout, here.row)
                    implies #[trigger] true_when(w, test, here, all_of(says)(asked(ground(w), query, layout, here.row))) by {
                    let is = all_of(says)(asked(ground(w), query, layout, here.row));
                    let hold = seq![is];
                    assert(each_when(w, given, here, hold)) by {
                        assert(given.len() == 1 && given[0] == before);
                        assert(true_when(w, before, here, is));
                    }
                    assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == is) by {
                        assert(hold[0] == is);
                    }
                }
            }
            k += 1;
        }
        proof_with! { arm: Ghost(arm) }
        let picked = Picked { test, set };
        Some(picked)
    }
}

verus! {

// ---- The fields that the branches set
/// What is said to be a number or nothing is also what a field may hold.
proof fn lemma_holds_less(
    names: Names,
    query: Text,
    cols: Layout,
    value: flow::Says,
    number: bool,
    less: bool,
)
    requires
        holds_field(names, query, cols, value, number),
        less ==> number,
    ensures
        holds_field(names, query, cols, value, less),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = value(asked(ground(w), query, cols, row));
        settled(v) && one_string(v) && (less ==> numeral(v) || v is Missing)
    } by {
        assert(sound(ground(w), query, cols, row));
    }
}

/// What a field holds is what a field may hold.
pub(in crate::cql) proof fn lemma_field_holds(
    names: Names,
    query: Text,
    cols: Layout,
    name: Text,
    number: bool,
)
    requires
        name.len() > 0,
        forall|q: Asked| q.cols == cols && number ==> #[trigger] is_number(q, name),
    ensures
        holds_field(names, query, cols, |q: Asked| field(q, name), number),
{
    let value = |q: Asked| field(q, name);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = value(asked(ground(w), query, cols, row));
        settled(v) && one_string(v) && (number ==> numeral(v) || v is Missing)
    } by {
        lemma_field_settled(ground(w), query, cols, row, name);
        let q = asked(ground(w), query, cols, row);
        if number {
            assert(is_number(q, name));
        }
    }
}

/// The first branch that takes a row says what a field holds.
proof fn lemma_field_chosen(
    names: Names,
    query: Text,
    cols: Layout,
    r: Term,
    chosen: Term,
    cases: Seq<(Predicate, Term)>,
    arms: Seq<Arm>,
    name: Text,
    number: bool,
)
    requires
        cases.len() == arms.len(),
        forall|k: int|
            0 <= k < arms.len() ==> true_there(
                names,
                query,
                cols,
                (#[trigger] cases[k]).0,
                whole(arms[k]),
            ),
        forall|k: int|
            0 <= k < arms.len() ==> worth_there(
                names,
                query,
                cols,
                (#[trigger] cases[k]).1,
                arm_says(arms[k], name),
            ),
        forall|k: int|
            0 <= k < arms.len() && (exists|x: means::Term| #[trigger]
                says_term(cases[k].1.formal(), x)) ==> holds_field(
                names,
                query,
                cols,
                #[trigger] arm_says(arms[k], name),
                number,
            ),
        forall|x: means::Term| #[trigger]
            says_term(chosen.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && crate::made::cases_say(cases, ps) && other is None),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> says_term(chosen.formal(), x),
    ensures
        worth_there(names, query, cols, r, field_says(arms, name)),
        (exists|x: means::Term| #[trigger] says_term(r.formal(), x)) ==> holds_field(
            names,
            query,
            cols,
            field_says(arms, name),
            number,
        ),
{
    let value = field_says(arms, name);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(w, r, here, value(asked(ground(w), query, cols, here.row))) by {
        let q = asked(ground(w), query, cols, here.row);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            here,
            value(q),
        ) by {
            assert(says_term(chosen.formal(), x));
            let ps = x->Choose_0;
            let holds = Seq::new(arms.len(), |k: int| whole(arms[k])(q));
            lemma_first(arms, q, 0);
            let k = first_from(arms, q, 0);
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i].0,
                here,
                holds[i],
            ) by {
                assert(true_there(names, query, cols, cases[i].0, whole(arms[i])));
                assert(true_when(w, cases[i].0, here, whole(arms[i])(q)));
                assert(says(cases[i].0.formal(), ps[i].0));
            }
            if k < arms.len() {
                assert(worth_there(names, query, cols, cases[k].1, arm_says(arms[k], name)));
                assert(worth(w, cases[k].1, here, arm_says(arms[k], name)(q)));
                assert(says_term(cases[k].1.formal(), ps[k].1));
            }
            lemma_choose_gives(w, ps, None, here, k, holds, value(q));
        }
    }
    if exists|x: means::Term| #[trigger] says_term(r.formal(), x) {
        let x = choose|x: means::Term| #[trigger] says_term(r.formal(), x);
        assert(says_term(chosen.formal(), x));
        let ps = x->Choose_0;
        assert forall|w: World, row: Record|
            #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
            has_plans(w, names) && sound(ground(w), query, cols, row) implies {
            let v = value(asked(ground(w), query, cols, row));
            settled(v) && one_string(v) && (number ==> numeral(v) || v is Missing)
        } by {
            let q = asked(ground(w), query, cols, row);
            lemma_first(arms, q, 0);
            let k = first_from(arms, q, 0);
            if k < arms.len() {
                assert(says_term(cases[k].1.formal(), ps[k].1));
                assert(holds_field(names, query, cols, arm_says(arms[k], name), number));
            }
        }
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// Each field that some branch assigns, once.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<Layout>
        requires
            forall|k: int| 0 <= k < picked@.len() ==> picked_ok(self.plans(), self.query@, cols, #[trigger] picked@[k]),
        ensures
            forall|i: int, j: int|
                0 <= i < r@.len() && 0 <= j < r@.len() && i != j ==> (#[trigger] r@[i])@ != (#[trigger] r@[j])@,
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@.len() > 0 && can_set(cols, r@[i]@),
            forall|k: int, a: int|
                0 <= k < picked@.len() && 0 <= a < picked@[k].arm@.to.len() ==> listed(
                    r@,
                    (#[trigger] picked@[k].arm@.to[a]).0,
                ),
    )]
    fn assigned_names(&self, picked: &[Picked]) -> Vec<String> {
        let mut names: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= picked@.len(),
                forall|k: int| 0 <= k < picked@.len() ==> picked_ok(self.plans(), self.query@, cols, #[trigger] picked@[k]),
                forall|a: int, b: int|
                    0 <= a < names@.len() && 0 <= b < names@.len() && a != b ==> (#[trigger] names@[a])@ != (#[trigger] names@[b])@,
                forall|a: int| 0 <= a < names@.len() ==> (#[trigger] names@[a])@.len() > 0 && can_set(cols, names@[a]@),
                forall|k: int, a: int|
                    0 <= k < i && 0 <= a < picked@[k].arm@.to.len() ==> listed(names@, (#[trigger] picked@[k].arm@.to[a]).0),
            decreases picked@.len() - i,
        ))]
        while i < picked.len() {
            proof! { assert(picked_ok(self.plans(), self.query@, cols, picked@[i as int])); }
            let set = picked[i].set.as_slice();
            proof_decl! { let ghost to = picked@[i as int].arm@.to; }
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < picked@.len(),
                    j <= set@.len(),
                    set@ == picked@[i as int].set@,
                    to == picked@[i as int].arm@.to,
                    set@.len() == to.len(),
                    forall|k: int| 0 <= k < set@.len() ==> set_ok(self.plans(), self.query@, cols, #[trigger] set@[k], to[k]),
                    forall|a: int, b: int|
                        0 <= a < names@.len() && 0 <= b < names@.len() && a != b ==> (#[trigger] names@[a])@ != (#[trigger] names@[b])@,
                    forall|a: int| 0 <= a < names@.len() ==> (#[trigger] names@[a])@.len() > 0 && can_set(cols, names@[a]@),
                    forall|k: int, a: int|
                        0 <= k < i && 0 <= a < picked@[k].arm@.to.len() ==> listed(names@, (#[trigger] picked@[k].arm@.to[a]).0),
                    forall|a: int| 0 <= a < j ==> listed(names@, (#[trigger] to[a]).0),
                decreases set@.len() - j,
            ))]
            while j < set.len() {
                proof_decl! { let ghost had = names@; }
                let name = &set[j].0;
                proof! { assert(set_ok(self.plans(), self.query@, cols, set@[j as int], to[j as int])); }
                let mut found = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        found <= names@.len(),
                        names@ == had,
                        forall|a: int| 0 <= a < found ==> (#[trigger] names@[a])@ != name@,
                    decreases names@.len() - found,
                ))]
                while found < names.len() && names[found].as_str() != name.as_str() {
                    found += 1;
                }
                if found == names.len() {
                    names.push(name.clone());
                }
                proof! {
                    let at = found as int;
                    assert(names@[at]@ == name@);
                    assert forall|n: Text| listed(had, n) implies #[trigger] listed(names@, n) by {
                        let x = choose|x: int| 0 <= x < had.len() && (#[trigger] had[x])@ == n;
                        assert(names@[x] == had[x]);
                    }
                    assert(listed(names@, name@));
                    assert(to[j as int].0 == name@);
                }
                j += 1;
            }
            i += 1;
        }
        names
    }

    /// What one branch's arm of a field's value is, and whether the field is still a number
    /// with it: what the branch assigns, or what the field held where it does not.
    #[verus_spec(r =>
        with Ghost(layout): Ghost<Layout>
        requires
            picked_ok(self.plans(), self.query@, layout, *one),
            name@.len() > 0,
            worth_there(self.plans(), self.query@, layout, *held.0, |q: Asked| field(q, name@)),
            holds_field(self.plans(), self.query@, layout, |q: Asked| field(q, name@), held.1),
            forall|q: Asked| q.cols == layout && held.1 ==> #[trigger] is_number(q, name@),
        ensures
            worth_there(self.plans(), self.query@, layout, r.0, arm_says(one.arm@, name@)),
            r.1 ==> number,
            (exists|x: means::Term| #[trigger] says_term(r.0.formal(), x)) ==> holds_field(
                self.plans(),
                self.query@,
                layout,
                arm_says(one.arm@, name@),
                r.1,
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn arm_value(
        &self,
        one: &Picked,
        name: &str,
        held: (&Term, bool),
        number: bool,
        at: ByteSpan,
    ) -> (Term, bool) {
        let (old, was) = held;
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost arm = one.arm@;
            let ghost says = arm_says(arm, name@);
        }
        proof! { assert(picked_ok(plans, query, layout, *one)); }
        let set = one.set.as_slice();
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= set@.len(),
                forall|k: int| 0 <= k < j ==> (#[trigger] set@[k]).0@ != name@,
            decreases set@.len() - j,
        ))]
        while j < set.len() && set[j].0.as_str() != name {
            j += 1;
        }
        if j == set.len() {
            let r = old.again();
            proof! {
                lemma_given_of(arm.to, name@);
                if given_of(arm.to, name@) is Some {
                    let k = choose|k: int|
                        0 <= k < arm.to.len() && (#[trigger] arm.to[k]).0 == name@ && arm.to[k].1 == given_of(arm.to, name@)->0;
                    assert(set_ok(plans, query, layout, set@[k], arm.to[k]));
                }
                assert(says =~= (|q: Asked| field(q, name@)));
                lemma_as_worth(plans, query, layout, r, *old, says);
                lemma_holds_less(plans, query, layout, says, was, number && was);
            }
            return (r, number && was);
        }
        let value = &set[j].1;
        let is = set[j].2;
        proof_decl! { let ghost given = arm.to[j as int].1; }
        proof! {
            assert(set_ok(plans, query, layout, set@[j as int], arm.to[j as int]));
            lemma_given_at(arm.to, j as int);
            assert(says =~= given_or_field(given, name@));
        }
        if is_there(value) {
            proof_with! { Ghost(layout), Ghost(given), Ghost(name@) }
            self.constant_arm(value, is, number)
        } else {
            proof_with! { Ghost(layout), Ghost(given), Ghost(name@) }
            self.coalesce_arm(value, is, (old, was), number, at)
        }
    }

    /// An arm that assigns a constant that is there: the constant, and nothing to stand in
    /// for it.
    #[verus_spec(r =>
        with Ghost(layout): Ghost<Layout>, Ghost(given): Ghost<flow::Says>, Ghost(name): Ghost<Text>
        requires
            name.len() > 0,
            worth_there(self.plans(), self.query@, layout, *value, given),
            holds_field(self.plans(), self.query@, layout, given, is),
            forall|x: means::Term| #[trigger]
                says_term(value.formal(), x) ==> (x matches means::Term::Const(v) && !(v is Missing)),
        ensures
            worth_there(self.plans(), self.query@, layout, r.0, given_or_field(given, name)),
            r.1 ==> number,
            (exists|x: means::Term| #[trigger] says_term(r.0.formal(), x)) ==> holds_field(
                self.plans(),
                self.query@,
                layout,
                given_or_field(given, name),
                r.1,
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn constant_arm(&self, value: &Term, is: bool, number: bool) -> (Term, bool) {
        proof_decl! { let ghost (plans, query) = (self.plans(), self.query@); }
        let r = value.again();
        proof! {
            lemma_as_worth(plans, query, layout, r, *value, given);
            lemma_there_stays(plans, query, layout, r, given, name);
            if exists|x: means::Term| #[trigger] says_term(r.formal(), x) {
                lemma_or_else(plans, query, layout, r, given, name, is, true);
                lemma_holds_less(plans, query, layout, given_or_field(given, name), is, number && is);
            }
        }
        (r, number && is)
    }

    /// An arm that assigns a value that may be none: `coalesce` of it and the field.
    #[verus_spec(r =>
        with Ghost(layout): Ghost<Layout>, Ghost(given): Ghost<flow::Says>, Ghost(name): Ghost<Text>
        requires
            name.len() > 0,
            worth_there(self.plans(), self.query@, layout, *value, given),
            holds_field(self.plans(), self.query@, layout, given, is),
            worth_there(self.plans(), self.query@, layout, *held.0, |q: Asked| field(q, name)),
            holds_field(self.plans(), self.query@, layout, |q: Asked| field(q, name), held.1),
            forall|q: Asked| q.cols == layout && held.1 ==> #[trigger] is_number(q, name),
        ensures
            worth_there(self.plans(), self.query@, layout, r.0, given_or_field(given, name)),
            r.1 ==> number,
            holds_field(self.plans(), self.query@, layout, given_or_field(given, name), r.1),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn coalesce_arm(
        &self,
        value: &Term,
        is: bool,

        held: (&Term, bool),
        number: bool,
        at: ByteSpan,
    ) -> (Term, bool) {
        let (old, was) = held;
        proof_decl! { let ghost (plans, query) = (self.plans(), self.query@); }
        let (first, second) = (value.again(), old.again());
        proof! {
            lemma_as_worth(plans, query, layout, first, *value, given);
            lemma_as_worth(plans, query, layout, second, *old, |q: Asked| field(q, name));
        }
        proof_decl! { let ghost (one, other) = (first, second); }
        let r = Term::call("coalesce", vec![first, second]);
        proof! {
            let (first, second) = (one, other);
            lemma_either(plans, query, layout, r, first, second, given, name);
            lemma_holds_less(plans, query, layout, given, is, is && was);
            lemma_or_else(plans, query, layout, first, given, name, is && was, false);
        }
        proof_decl! { let ghost made = r; }
        let r = placed::term(&self.s, r, at);
        proof! {
            let either = given_or_field(given, name);
            assert(either =~= (|q: Asked| or_else(given(q), field(q, name))));
            lemma_as_worth(plans, query, layout, r, made, either);
            lemma_holds_less(plans, query, layout, either, is && was, number && is && was);
        }
        (r, number && is && was)
    }

    /// What a field that some branch assigns holds behind the statement, and whether that
    /// is a number: the value of the first branch that takes the row, or what the field
    /// held where that branch does not assign it.
    #[verus_spec(r =>
        with Ghost(arms): Ghost<Seq<Arm>>
        requires
            picked@.len() == arms.len(),
            forall|k: int| 0 <= k < picked@.len() ==> picked_ok(self.plans(), self.query@, cols.layout(), #[trigger] picked@[k]) && arms[k] == picked@[k].arm@,
            name@.len() > 0,
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r.0, field_says(arms, name@)),
            (exists|x: means::Term| #[trigger] says_term(r.0.formal(), x)) ==> holds_field(
                self.plans(),
                self.query@,
                cols.layout(),
                field_says(arms, name@),
                r.1,
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn chosen_field(
        &self,
        picked: &[Picked],
        name: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> (Term, bool) {
        proof_decl! {
            let ghost (plans, query, layout) = (self.plans(), self.query@, cols.layout());
        }
        let (old, was) = self.field(name, cols, at);
        proof! { lemma_field_holds(plans, query, layout, name@, was); }
        let mut cases: Vec<(Predicate, Term)> = Vec::with_capacity(picked.len());
        let mut number = true;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= picked@.len(),
                picked@.len() == arms.len(),
                plans == self.plans(),
                query == self.query@,
                layout == cols.layout(),
                name@.len() > 0,
                forall|k: int| 0 <= k < picked@.len() ==> picked_ok(plans, query, layout, #[trigger] picked@[k]) && arms[k] == picked@[k].arm@,
                worth_there(plans, query, layout, old, |q: Asked| field(q, name@)),
                holds_field(plans, query, layout, |q: Asked| field(q, name@), was),
                forall|q: Asked| q.cols == layout && was ==> #[trigger] is_number(q, name@),
                cases@.len() == i,
                forall|k: int| 0 <= k < i ==> true_there(plans, query, layout, (#[trigger] cases@[k]).0, whole(arms[k])),
                forall|k: int| 0 <= k < i ==> worth_there(plans, query, layout, (#[trigger] cases@[k]).1, arm_says(arms[k], name@)),
                forall|k: int|
                    0 <= k < i && (exists|x: means::Term| #[trigger] says_term(cases@[k].1.formal(), x))
                        ==> holds_field(plans, query, layout, #[trigger] arm_says(arms[k], name@), number),
            decreases picked@.len() - i,
        ))]
        while i < picked.len() {
            let one = &picked[i];
            proof_decl! { let ghost (before, had) = (cases@, number); }
            proof! { assert(picked_ok(plans, query, cols.layout(), picked@[i as int])); }
            let test = one.test.again();
            proof! { lemma_same_test(plans, query, layout, test, picked@[i as int].test, whole(arms[i as int])); }
            proof_with! { Ghost(layout) }
            let (value, is) = self.arm_value(one, name, (&old, was), number, at);
            number = is;
            cases.push((test, value));
            proof! {
                assert forall|k: int|
                    0 <= k < i && (exists|x: means::Term| #[trigger] says_term(cases@[k].1.formal(), x))
                    implies holds_field(plans, query, layout, #[trigger] arm_says(arms[k], name@), number) by {
                    assert(cases@[k] == before[k]);
                    lemma_holds_less(plans, query, layout, arm_says(arms[k], name@), had, number);
                }
            }
            i += 1;
        }
        proof_decl! { let ghost all = cases@; }
        let chosen = Term::choose(cases, None);
        proof_decl! { let ghost made = chosen; }
        let r = placed::term(&self.s, chosen, at);
        proof! { lemma_field_chosen(plans, query, layout, r, made, all, arms, name@, number); }
        (r, number)
    }

    /// The branches of the usual form: a filter that keeps the rows that some branch
    /// takes, and a `map` that sets the fields they assign.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            picked@.len() > 0,
            forall|k: int| 0 <= k < picked@.len() ==> picked_ok(self.plans(), self.query@, old(flow).cols.layout(), #[trigger] picked@[k]),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == behind(old(flow).may(), statement(self.query@, old(flow).cols.layout(), arms_of(picked@))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn taken(&self, flow: &mut Flow, picked: Vec<Picked>, at: ByteSpan) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost arms = arms_of(picked@);
            let ghost kept = flow.cols.kept();
        }
        proof! {
            assert forall|k: int| 0 <= k < arms.len() implies arm_reads(query, cols, #[trigger] arms[k]) by {
                assert(picked_ok(plans, query, cols, picked@[k]));
            }
        }
        proof_with! { Ghost(cols) }
        let names = self.assigned_names(&picked);

        let mut tests: Vec<Predicate> = Vec::with_capacity(picked.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= picked@.len(),
                tests@.len() == i,
                arms == arms_of(picked@),
                forall|k: int| 0 <= k < picked@.len() ==> picked_ok(plans, query, cols, #[trigger] picked@[k]),
                forall|k: int| 0 <= k < i ==> true_there(plans, query, cols, #[trigger] tests@[k], whole(arms[k])),
            decreases picked@.len() - i,
        ))]
        while i < picked.len() {
            proof! { assert(picked_ok(plans, query, cols, picked@[i as int])); }
            let test = picked[i].test.again();
            proof! { lemma_same_test(plans, query, cols, test, picked@[i as int].test, whole(arms[i as int])); }
            tests.push(test);
            i += 1;
        }
        proof_decl! { let ghost each = tests@; }
        let test = if tests.len() == 1 {
            tests.remove(0)
        } else {
            placed::any(&self.s, tests, at)
        };
        proof_decl! { let ghost some = some_arm(arms); }
        proof! {
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                implies #[trigger] true_when(w, test, here, some(asked(ground(w), query, cols, here.row))) by {
                let q = asked(ground(w), query, cols, here.row);
                let hold = Seq::new(arms.len(), |k: int| whole(arms[k])(q));
                lemma_first(arms, q, 0);
                assert(each_when(w, each, here, hold)) by {
                    assert forall|k: int| 0 <= k < each.len() implies true_when(w, #[trigger] each[k], here, hold[k]) by {
                        assert(true_there(plans, query, cols, each[k], whole(arms[k])));
                    }
                }
                assert(some(q) == exists|k: int| 0 <= k < hold.len() && hold[k]) by {
                    if some(q) {
                        assert(hold[first_from(arms, q, 0)]);
                    }
                    if exists|k: int| 0 <= k < hold.len() && hold[k] {
                        let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                        assert(whole(arms[k])(q));
                    }
                }
                if each.len() == 1 {
                    assert(true_when(w, each[0], here, hold[0]));
                    assert(some(q) == hold[0]);
                }
            }
            assert(true_there(plans, query, cols, test, some));
        }
        proof_decl! { let ghost meant = behind(was.said@, statement(query, cols, arms)); }

        if names.is_empty() {
            proof_with! { Ghost(some) }
            self.filter(flow, at, test);
            proof! {
                let had = behind(was.said@, passing(query, cols, some));
                assert forall|g: Ground, a: Events| #[trigger] had(g, a) && met(plans, g) implies meant(g, a) by {
                    assert forall|k: int| 0 <= k < arms.len() implies settles(g, query, cols, (#[trigger] arms[k]).to) by {
                        assert(picked_ok(plans, query, cols, picked@[k]));
                        lemma_settles(plans, query, cols, picked@[k].set@, arms[k].to, g);
                    }
                    let (b0, m0) = choose|b0: Events, m0: Events| #[trigger]
                        was.said@(g, b0) && #[trigger] passing(query, cols, some)(g, b0, m0) && all_alike(m0, a);
                    let keep = |e: Event| some_arm(arms)(of_event(g, query, cols, e));
                    assert(m0 == b0.filter(keep)) by {
                        assert((|e: Event| some(asked(g, query, cols, row_of(e)))) =~= keep);
                    }
                    assert(all_alike(m0, m0)) by {
                        assert forall|j: int| 0 <= j < m0.len() implies alike(#[trigger] m0[j], m0[j]) by {}
                    }
                    assert forall|j: int| 0 <= j < m0.len() implies {
                        let q = of_event(g, query, cols, #[trigger] m0[j]);
                        &&& genuine(g, query, cols, m0[j])
                        &&& some_arm(arms)(q)
                        &&& alike(m0[j], arm_after(arms[first_from(arms, q, 0)], q, m0[j]))
                    } by {
                        b0.lemma_filter_pred(keep, j);
                        b0.lemma_filter_contains_rev(keep, m0[j]);
                        let k = choose|k: int| 0 <= k < b0.len() && b0[k] == m0[j];
                        assert(genuine(g, query, cols, b0[k]));
                        let q = of_event(g, query, cols, m0[j]);
                        lemma_first(arms, q, 0);
                        let first = first_from(arms, q, 0);
                        assert(picked_ok(plans, query, cols, picked@[first]));
                        if arms[first].to.len() > 0 {
                            assert(listed(names@, picked@[first].arm@.to[0].0));
                        }
                        assert(arm_after(arms[first], q, m0[j]) == m0[j]);
                    }
                    lemma_taken(g, query, cols, arms, was.said@, b0, m0, m0, a);
                }
                assert(was.cols.kept() == flow.cols.kept());
                lemma_weaker_met(flow.plan.formal(), plans, flow.shape(query), had, meant);
                flow.said@ = meant;
                lemma_behind_closed(was.said@, statement(query, cols, arms));
            }
            return;
        }

        let mut set: Vec<(String, Term)> = Vec::with_capacity(names.len());
        let mut numbers: Vec<bool> = Vec::with_capacity(names.len());
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= names@.len(),
                set@.len() == j,
                numbers@.len() == j,
                picked@.len() == arms.len(),
                arms == arms_of(picked@),
                plans == self.plans(),
                query == self.query@,
                cols == flow.cols.layout(),
                *flow == was,
                forall|k: int| 0 <= k < picked@.len() ==> picked_ok(plans, query, cols, #[trigger] picked@[k]),
                forall|i: int| 0 <= i < names@.len() ==> (#[trigger] names@[i])@.len() > 0,
                forall|k: int| 0 <= k < j ==> (#[trigger] set@[k]).0@ == column_of(names@[k]@),
                forall|k: int| 0 <= k < j ==> worth_there(plans, query, cols, (#[trigger] set@[k]).1, field_says(arms, names@[k]@)),
                forall|k: int|
                    0 <= k < j && (exists|x: means::Term| #[trigger] says_term(set@[k].1.formal(), x))
                        ==> holds_field(plans, query, cols, #[trigger] field_says(arms, names@[k]@), numbers@[k]),
            decreases names@.len() - j,
        ))]
        while j < names.len() {
            proof! { assert(names@[j as int]@.len() > 0); }
            proof_with! { Ghost(arms) }
            let (value, number) = self.chosen_field(&picked, &names[j], &flow.cols, at);
            set.push((stored(&names[j]), value));
            numbers.push(number);
            j += 1;
        }

        proof_decl! { let ghost to = Seq::new(names@.len(), |i: int| (names@[i]@, numbers@[i])); }
        proof! {
            assert(named(arms, to)) by {
                assert forall|a: int, b: int|
                    0 <= a < to.len() && 0 <= b < to.len() && a != b implies (#[trigger] to[a]).0 != (#[trigger] to[b]).0 by {
                    assert(names@[a]@ != names@[b]@);
                }
                assert forall|k: int| 0 <= k < arms.len() implies distinct((#[trigger] arms[k]).to) by {
                    assert(picked_ok(plans, query, cols, picked@[k]));
                }
                assert forall|k: int, a: int|
                    0 <= k < arms.len() && 0 <= a < arms[k].to.len() implies among(
                    to,
                    (#[trigger] arms[k].to[a]).0,
                ) by {
                    assert(arms[k] == picked@[k].arm@);
                    assert(listed(names@, picked@[k].arm@.to[a].0));
                    let i = choose|i: int| 0 <= i < names@.len() && (#[trigger] names@[i])@ == arms[k].to[a].0;
                    assert(to[i].0 == arms[k].to[a].0);
                }
            }
            assert(to.take(0) =~= Seq::empty());
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                numbers@.len() == names@.len(),
                to == Seq::new(names@.len(), |i: int| (names@[i]@, numbers@[i])),
                flow.plan == was.plan,
                flow.said == was.said,
                flow.cols.layout() == sets_in(cols, to.take(next as int)),
                flow.cols.kept().1 == kept.1,
                forall|n: Text| #[trigger]
                    flow.cols.kept().0.contains(n) ==> kept.0.contains(n)
                        && (forall|i: int| 0 <= i < next ==> (#[trigger] to[i]).0 != n),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            proof! {
                let i = next as int;
                assert(to.take(i + 1).drop_last() =~= to.take(i));
                assert(to.take(i + 1).last() == (names@[i]@, numbers@[i]));
            }
            flow.cols.set(&names[next], numbers[next]);
            next += 1;
        }
        proof! { assert(to.take(names@.len() as int) =~= to); }

        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost (tested, before) = (test, input.formal()); }
        let filter = input.filter(test);
        proof_decl! { let ghost filtering = filter.formal(); }
        let filtered = self.plan_placed(filter, at);
        proof_decl! {
            let ghost under = filtered.formal();
            let ghost sets = set@;
        }
        let node = filtered.map(set);
        flow.plan = self.plan_placed(node, at);
        proof! {
            let s = was.shape(query);
            let had = behind(was.said@, passing(query, cols, some));
            lemma_by_keys(kept.1, false);
            lemma_filtered(filtering, before, plans, s, was.said@, tested, some);
            lemma_filtered_also(filtering, before, plans, s, was.said@, had, tested, some);
            let also = |g: Ground, row: Record| (s.also)(g, row) && some(asked(g, s.query, s.cols, row));
            let both = Shape { also, ..s };
            lemma_as_flows(under, filtering, plans, both, had);
            let chosen = Shape {
                query,
                cols,
                by: by_keys(kept.1, false),
                also: |g: Ground, row: Record|
                    all_there(kept.0, row) && some_arm(arms)(asked(g, query, cols, row)),
            };
            assert(chosen == both) by {
                assert(chosen.also =~= both.also);
            }
            let there = flow.cols.kept().0;
            assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0@ == column_of(to[k].0)
                && can_set(cols, to[k].0)
                && worth_there(plans, query, cols, sets[k].1, field_says(arms, to[k].0))
                && ((exists|x: means::Term| #[trigger] says_term(sets[k].1.formal(), x))
                    ==> holds_field(plans, query, cols, field_says(arms, to[k].0), to[k].1)) by {
                assert(to[k] == (names@[k]@, numbers@[k]));
            }
            lemma_chosen(node.formal(), under, sets, plans, query, cols, kept.1, kept.0, there, had, arms, to);
            let does = set_does(query, cols, arms, to);
            let made = behind(had, each_by(does));
            let after = flow.shape(query);
            lemma_as_flows(flow.plan.formal(), node.formal(), plans, after, made);
            assert forall|g: Ground, a: Events| #[trigger] made(g, a) && met(plans, g) implies meant(g, a) by {
                assert forall|k: int| 0 <= k < arms.len() implies settles(g, query, cols, (#[trigger] arms[k]).to) by {
                    assert(picked_ok(plans, query, cols, picked@[k]));
                    lemma_settles(plans, query, cols, picked@[k].set@, arms[k].to, g);
                }
                let (b1, m1) = choose|b1: Events, m1: Events| #[trigger]
                    had(g, b1) && #[trigger] each_by(does)(g, b1, m1) && all_alike(m1, a);
                let (b0, m0) = choose|b0: Events, m0: Events| #[trigger]
                    was.said@(g, b0) && #[trigger] passing(query, cols, some)(g, b0, m0) && all_alike(m0, b1);
                let keep = |e: Event| some_arm(arms)(of_event(g, query, cols, e));
                assert(m0 == b0.filter(keep)) by {
                    assert((|e: Event| some(asked(g, query, cols, row_of(e)))) =~= keep);
                }
                assert forall|k: int| 0 <= k < b1.len() implies {
                    let q = of_event(g, query, cols, #[trigger] b1[k]);
                    &&& genuine(g, query, cols, b1[k])
                    &&& some_arm(arms)(q)
                    &&& alike(m1[k], arm_after(arms[first_from(arms, q, 0)], q, b1[k]))
                } by {
                    assert(does(g, b1[k], m1[k]));
                    lemma_set_is_after(g, query, cols, arms, to, b1[k]);
                }
                lemma_taken(g, query, cols, arms, was.said@, b0, b1, m1, a);
            }
            lemma_weaker_met(flow.plan.formal(), plans, after, made, meant);
            flow.said@ = meant;
            lemma_behind_closed(was.said@, statement(query, cols, arms));
            lemma_sets_elements(cols, to);
        }
    }
}
