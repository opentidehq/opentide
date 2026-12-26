//! That the `sequence` of a correlation, over the plans of its rules, finds what the correlation
//! means: `sequence.rs`.
//!
//! Only ghost code.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple, behind, each};
use opentide_semantics::equation::sequence_is;
use opentide_semantics::function::extreme;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::sequence::{SequenceOf, StepOf};
use opentide_semantics::spelled::lemma_field;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, place};
use opentide_sigma::rule::Word as Named;
use vstd::prelude::*;

use super::super::correlated::{Hit, Rules, alike, in_order, near, under, within};
use super::says::{
    all_lined_up, are_plans, are_tables, by_column, gives_occurrences, is_near_each_other,
    one_stops, rows_of, seen, time_column, times_of,
};
use super::sequence_node::{field, is_looked_for, is_mark, is_step, source, target, texts_of};
use super::sequence_rows::{column_reading, is_lined, is_taken, lemma_found, readings, shows};
use super::{Whole, are_once, is_whole};
use crate::form::{Choice, Plan, Step, Term, Value as _};
use crate::made::nodes::{is_node, lemma_map_says, says_step};
use crate::made::{Reads as _, each_pair, lemma_under, pair, says_plan, says_term};
use crate::told::rows::{lemma_map_rows, reads_row, reads_rows, row_with};
use crate::told::sequences::{
    is_plain, lemma_over_in_order, lemma_plain_sequence, names_apart, reads_steps, values,
};
use crate::told::{alike as same_scope, gives};

verus! {

/// The names of the steps: numbers, each its own.
proof fn lemma_step_name(n: nat)
    ensures
        crate::told::sequences::is_plain_name(decimal(n)),
        opentide_semantics::text::digits_value(decimal(n)) == n,
{
    opentide_semantics::written::lemma_decimal(n);
    reveal_strlit("first");
    reveal_strlit("last");
    let name = decimal(n);
    assert('0' <= name[0] && name[0] <= '9');
    assert("first"@[0] == 'f');
    assert("last"@[0] == 'l');
    if name.contains('.') {
        let i = choose|i: int| 0 <= i < name.len() && name[i] == '.';
        assert('0' <= name[i]);
    }
}

/// Whether the plans of the steps have the tables `tabs`, read as `found`.
spec fn are_steps(w: World, of: Seq<means::Step>, at: Scope, found: Seq<StepOf>) -> bool {
    &&& found.len() == of.len()
    &&& forall|n: int|
        0 <= n < of.len() ==> {
            &&& table(w, *of[n].input, at.part(n as nat)) == Ok::<Table, Stop>(
                (#[trigger] found[n]).table,
            )
            &&& found[n].name == of[n].name
            &&& found[n].by == opentide_semantics::meaning::reads(w, of[n].by)
            &&& found[n].condition == opentide_semantics::meaning::says(w, of[n].condition)
            &&& of[n].within is None ==> found[n].within is None
            &&& found[n].forbid == of[n].forbid
        }
}

/// The steps of a sequence are read, or one of their plans stops.
proof fn lemma_steps(w: World, of: Seq<means::Step>, at: Scope)
    ensures
        match opentide_semantics::meaning::steps(w, of, at) {
            Err(stop) => exists|n: int, below: Scope|
                0 <= n < of.len() && #[trigger] table(w, *of[n].input, below) == Err::<Table, Stop>(
                    stop,
                ),
            Ok(found) => are_steps(w, of, at, found),
        },
{
    reveal(opentide_semantics::meaning::steps);
    reveal(opentide_semantics::meaning::step);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::says);
    broadcast use {opentide_semantics::spent::each_is_there, lemma_each_stops};

    match opentide_semantics::meaning::steps(w, of, at) {
        Err(stop) => {
            assert(exists|n: int, below: Scope|
                0 <= n < of.len() && #[trigger] table(w, *of[n].input, below) == Err::<Table, Stop>(
                    stop,
                ));
        },
        Ok(found) => {
            assert forall|n: int| 0 <= n < of.len() implies {
                &&& table(w, *of[n].input, at.part(n as nat)) == Ok::<Table, Stop>(
                    (#[trigger] found[n]).table,
                )
                &&& found[n].name == of[n].name
                &&& found[n].by == opentide_semantics::meaning::reads(w, of[n].by)
                &&& found[n].condition == opentide_semantics::meaning::says(w, of[n].condition)
                &&& of[n].within is None ==> found[n].within is None
                &&& found[n].forbid == of[n].forbid
            } by {
                assert(opentide_semantics::meaning::step(w, of[n], at.part(n as nat)) == Ok::<
                    StepOf,
                    Stop,
                >(found[n]));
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

/// The sequence that the node is, over the tables of its steps.
proof fn lemma_taken(
    w: World,
    q: means::Plan,
    at: Scope,
    found: Seq<StepOf>,
    steps: Seq<Step>,
    inputs: Seq<Plan>,
    names: Seq<Text>,
    time: Text,
    longest: int,
    ordered: bool,
) -> (s: SequenceOf)
    requires
        inputs.len() > 0,
        steps.len() == inputs.len(),
        forall|n: int, x: means::Step|
            0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step(
                x,
                n,
                inputs[n],
                names,
            ),
        is_looked_for(q, steps, time, longest, names.len() > 0, ordered),
        q matches means::Plan::Sequence { steps: of, .. } && are_steps(w, of, at.part(0), found)
            && opentide_semantics::meaning::steps(w, of, at.part(0)) == Ok::<Seq<StepOf>, Stop>(
            found,
        ),
    ensures
        is_taken(
            w.env,
            s,
            readings(inputs.len(), names, time),
            inputs.len(),
            names,
            time,
            longest,
            ordered,
        ),
        forall|n: int| 0 <= n < inputs.len() ==> (#[trigger] s.steps[n]).table == found[n].table,
        table(w, q, at) == opentide_semantics::sequence::sequence(
            w.env,
            s,
            w.run.times(),
            at.part(9),
        ),
{
    let n = inputs.len();
    let r = readings(n, names, time);
    sequence_is(w, q, at);
    if let means::Plan::Sequence { steps: of, order, until, missing, .. } = q {
        let ways = opentide_semantics::meaning::ordering(w, order);
        let lacking = opentide_semantics::meaning::missing_key(w, missing);
        let s = opentide_semantics::meaning::sequence_of(w.env, q, found, ways, None, lacking);
        assert(until is None);
        assert(opentide_semantics::equation::ending(w, until, at.part(1)) == Ok::<
            Option<(Table, Seq<opentide_semantics::keys::Reads>, opentide_semantics::words::Edges)>,
            Stop,
        >(None));
        reveal(opentide_semantics::meaning::sequence_of);
        reveal(opentide_semantics::meaning::ordering);
        reveal(opentide_semantics::meaning::by);
        reveal(opentide_semantics::meaning::missing_key);
        assert forall|i: int| 0 <= i < n implies is_step(#[trigger] of[i], i, inputs[i], names) by {
            assert(says_step(steps[i].formal(), of[i]));
        }
        assert forall|i: int| 0 <= i < n implies s.times[i] == 1 && crate::told::sequences::is_bare(
            #[trigger] s.steps[i],
        ) by {
            assert(is_step(of[i], i, inputs[i], names));
            assert(found[i].name == of[i].name);
            reveal(opentide_semantics::meaning::says);
        }
        assert(is_plain(s));
        lemma_taken_names(s, of, inputs, names, found);
        lemma_taken_reads(w, q, s, of, inputs, names, time, found);
        s
    } else {
        arbitrary()
    }
}

/// Its steps have their numbers as names.
proof fn lemma_taken_names(
    s: SequenceOf,
    of: Seq<means::Step>,
    inputs: Seq<Plan>,
    names: Seq<Text>,
    found: Seq<StepOf>,
)
    requires
        inputs.len() > 0,
        s.steps == found,
        found.len() == inputs.len(),
        of.len() == inputs.len(),
        forall|i: int| 0 <= i < of.len() ==> is_step(#[trigger] of[i], i, inputs[i], names),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] found[i]).name == of[i].name,
    ensures
        names_apart(s),
        s.steps[0].name == decimal(1),
{
    assert forall|i: int| 0 <= i < s.steps.len() implies crate::told::sequences::is_plain_name(
        (#[trigger] s.steps[i]).name,
    ) by {
        assert(is_step(of[i], i, inputs[i], names));
        lemma_step_name((i + 1) as nat);
    }
    assert forall|i: int, k: int| 0 <= i < k < s.steps.len() implies (#[trigger] s.steps[i]).name
        != (#[trigger] s.steps[k]).name by {
        assert(is_step(of[i], i, inputs[i], names));
        assert(is_step(of[k], k, inputs[k], names));
        lemma_step_name((i + 1) as nat);
        lemma_step_name((k + 1) as nat);
    }
    assert(is_step(of[0], 0, inputs[0], names));
}

/// And its terms read the columns of the keys and of the time.
proof fn lemma_taken_reads(
    w: World,
    q: means::Plan,
    s: SequenceOf,
    of: Seq<means::Step>,
    inputs: Seq<Plan>,
    names: Seq<Text>,
    time: Text,
    found: Seq<StepOf>,
)
    requires
        s.steps == found,
        found.len() == inputs.len(),
        of.len() == inputs.len(),
        forall|i: int| 0 <= i < of.len() ==> is_step(#[trigger] of[i], i, inputs[i], names),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] found[i]).by == opentide_semantics::meaning::reads(
                w,
                of[i].by,
            ),
        q matches means::Plan::Sequence { order: means::Choice::Set(keys), .. } && keys.len() == 1
            && keys[0].by == field(time) && s.order == opentide_semantics::meaning::by(w, keys),
    ensures
        reads_steps(s, readings(inputs.len(), names, time)),
{
    let r = readings(inputs.len(), names, time);
    assert forall|n: int| 0 <= n < s.steps.len() implies (#[trigger] r.keys[n]).len()
        == s.steps[n].by.len() by {
        assert(is_step(of[n], n, inputs[n], names));
        reveal(opentide_semantics::meaning::reads);
    }
    assert forall|n: int, j: int, here: Scope|
        0 <= n < s.steps.len() && 0 <= j < s.steps[n].by.len() implies #[trigger] (
    s.steps[n].by[j])(here) == Ok::<Value, Stop>((r.keys[n][j])(here.row)) by {
        assert(is_step(of[n], n, inputs[n], names));
        reveal(opentide_semantics::meaning::reads);
        lemma_field(w, by_column(names[j]), None, here);
    }
    assert forall|here: Scope| #[trigger]
        (s.order[0].term)(here) == Ok::<Value, Stop>((r.time)(here.row)) by {
        reveal(opentide_semantics::meaning::by);
        lemma_field(w, time, None, here);
    }
}

// ---- the node over the plans of the rules ----
/// The plans that the steps of a sequence read.
spec fn inputs_of(q: means::Plan) -> Seq<means::Plan> {
    match q {
        means::Plan::Sequence { steps, .. } => Seq::new(steps.len(), |n: int| *steps[n].input),
        _ => Seq::empty(),
    }
}

/// What is known of the draft of the `sequence`.
spec fn is_drafted(
    of: Whole<'_>,
    rules: Rules,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
    keys: Seq<&Named>,
    ordered: bool,
) -> bool {
    &&& is_whole(of, rules)
    &&& near(of.kind@)
    &&& inputs.len() == of.of.rules@.len()
    &&& steps.len() == inputs.len()
    &&& forall|n: int, x: means::Step|
        0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step(
            x,
            n,
            inputs[n],
            texts_of(keys),
        )
    &&& are_once(keys, of.of.group_by@)
    &&& ordered == (of.kind@ == "temporal_ordered"@)
}

/// Whether a table of the sequence is right.
spec fn is_right(
    of: Whole<'_>,
    rules: Rules,
    keys: Seq<&Named>,
    w: World,
    qs: Seq<means::Plan>,
    made: Result<Table, Stop>,
) -> bool {
    match made {
        Err(stop) => one_stops(w, qs, stop),
        Ok(out) => exists|tabs: Seq<Table>| #[trigger]
            are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                all_lined_up(w.env, rules, *of.of, hits, tabs) ==> exists|found: Seq<Seq<int>>|
                 #[trigger]
                    is_near_each_other(
                        w.env,
                        rules,
                        *of.of,
                        false,
                        tabs.flatten(),
                        hits.flatten(),
                        out,
                        found,
                    ) && shows(w.env, rules, *of.of, hits.flatten(), out, found) && forall|k: int|
                        0 <= k < out.len() ==> {
                            let one = #[trigger] found[k];
                            &&& extreme(times_of(w.env, hits.flatten(), one), false) is Time
                            &&& extreme(times_of(w.env, hits.flatten(), one), true) is Time
                        },
    }
}

/// Whether a plan has a table somewhere.
spec fn has_table(w: World, q: means::Plan, tab: Table) -> bool {
    exists|below: Scope| #[trigger] table(w, q, below) == Ok::<Table, Stop>(tab)
}

/// What `are_tables` says, from a table for each plan. This is trusted: the solver cannot show it.
/// The `exists` of `are_tables` stands right under its `forall`, so no term names the number that is
/// to be shown. With a named predicate there, as `has_table`, nothing would be trusted.
#[verifier::external_body]
proof fn lemma_are_tables(w: World, qs: Seq<means::Plan>, tabs: Seq<Table>)
    requires
        tabs.len() == qs.len(),
        forall|n: int| 0 <= n < qs.len() ==> has_table(w, #[trigger] qs[n], tabs[n]),
    ensures
        are_tables(w, qs, tabs),
{
}

/// The table of the sequence, wherever it stands.
proof fn lemma_node(
    of: Whole<'_>,
    rules: Rules,
    q: means::Plan,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
    keys: Seq<&Named>,
    ordered: bool,
    w: World,
    at: Scope,
)
    requires
        is_drafted(of, rules, inputs, steps, keys, ordered),
        is_looked_for(
            q,
            steps,
            time_column(rules, *of.of),
            of.within.0 as int,
            keys.len() > 0,
            ordered,
        ),
    ensures
        is_right(of, rules, keys, w, inputs_of(q), table(w, q, at)),
{
    let qs = inputs_of(q);
    let n = inputs.len();
    let names = texts_of(keys);
    let time = time_column(rules, *of.of);
    if let means::Plan::Sequence { steps: made, until, order, missing, .. } = q {
        sequence_is(w, q, at);
        lemma_steps(w, made, at.part(0));
        assert(opentide_semantics::equation::ending(w, until, at.part(1)) == Ok::<
            Option<(Table, Seq<opentide_semantics::keys::Reads>, opentide_semantics::words::Edges)>,
            Stop,
        >(None));
        match opentide_semantics::meaning::steps(w, made, at.part(0)) {
            Err(stop) => {
                let (i, below) = choose|i: int, below: Scope|
                    0 <= i < made.len() && #[trigger] table(w, *made[i].input, below) == Err::<
                        Table,
                        Stop,
                    >(stop);
                assert(table(w, qs[i], below) == Err::<Table, Stop>(stop));
            },
            Ok(found) => {
                let s = lemma_taken(
                    w,
                    q,
                    at,
                    found,
                    steps,
                    inputs,
                    names,
                    time,
                    of.within.0 as int,
                    ordered,
                );
                let r = readings(n, names, time);
                let kept = lemma_plain_sequence(w.env, s, r, w.run.times(), at.part(9));
                let out = table(w, q, at)->Ok_0;
                let tabs = Seq::new(n, |i: int| found[i].table);
                assert forall|n: int| 0 <= n < qs.len() implies has_table(
                    w,
                    #[trigger] qs[n],
                    tabs[n],
                ) by {
                    assert(qs[n] == *made[n].input);
                    assert(table(w, *made[n].input, at.part(0).part(n as nat)) == Ok::<Table, Stop>(
                        found[n].table,
                    ));
                }
                lemma_are_tables(w, qs, tabs);
                assert forall|hits: Seq<Seq<Hit>>| #[trigger]
                    all_lined_up(w.env, rules, *of.of, hits, tabs) implies exists|
                    places: Seq<Seq<int>>,
                | #[trigger]
                    is_near_each_other(
                        w.env,
                        rules,
                        *of.of,
                        false,
                        tabs.flatten(),
                        hits.flatten(),
                        out,
                        places,
                    ) && shows(w.env, rules, *of.of, hits.flatten(), out, places) && forall|k: int|
                        0 <= k < out.len() ==> {
                            let one = #[trigger] places[k];
                            &&& extreme(times_of(w.env, hits.flatten(), one), false) is Time
                            &&& extreme(times_of(w.env, hits.flatten(), one), true) is Time
                        } by {
                    assert forall|i: int| 0 <= i < tabs.len() implies (#[trigger] s.steps[i]).table
                        == tabs[i] by {}
                    assert(is_lined(w.env, rules, *of.of, keys, s, r, tabs, hits)) by {
                        reveal(is_lined);
                    }
                    lemma_found(w.env, rules, *of.of, keys, s, r, tabs, hits, kept, out);
                }
            },
        }
    }
}

/// The `sequence` finds the occurrences of the correlation.
pub(super) proof fn lemma_correlation(
    of: Whole<'_>,
    rules: Rules,
    p: means::Plan,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
    keys: Seq<&Named>,
    ordered: bool,
)
    requires
        is_whole(of, rules),
        near(of.kind@),
        !of.inner,
        of.of.rules@.len() > 0,
        inputs.len() == of.of.rules@.len(),
        steps.len() == inputs.len(),
        forall|n: int, x: means::Step|
            0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step(
                x,
                n,
                inputs[n],
                texts_of(keys),
            ),
        are_once(keys, of.of.group_by@),
        ordered == (of.kind@ == "temporal_ordered"@),
        is_looked_for(
            p,
            steps,
            if of.nested {
                "sigma::time"@
            } else {
                "$time"@
            },
            of.within.0 as int,
            keys.len() > 0,
            ordered,
        ),
    ensures
        exists|qs: Seq<means::Plan>| #[trigger]
            are_plans(inputs, qs) && gives_occurrences(rules, *of.of, of.inner, qs, p),
{
    let qs = inputs_of(p);
    lemma_plans(p, inputs, steps, texts_of(keys));
    assert forall|w: World, at: Scope|
        match #[trigger] table(w, p, at) {
            Err(stop) => one_stops(w, qs, stop),
            Ok(out) => exists|tabs: Seq<Table>| #[trigger]
                are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                    all_lined_up(w.env, rules, *of.of, hits, tabs) ==> exists|found: Seq<Seq<int>>|
                     #[trigger]
                        is_near_each_other(
                            w.env,
                            rules,
                            *of.of,
                            false,
                            tabs.flatten(),
                            hits.flatten(),
                            out,
                            found,
                        ),
        } by {
        lemma_node(of, rules, p, inputs, steps, keys, ordered, w, at);
    }
}

/// The steps read the plans of the rules.
proof fn lemma_plans(q: means::Plan, inputs: Seq<Plan>, steps: Seq<Step>, names: Seq<Text>)
    requires
        q matches means::Plan::Sequence { steps: of, .. } && of.len() == steps.len() && forall|
            i: int,
        |
            0 <= i < of.len() ==> says_step(steps[i].formal(), #[trigger] of[i]),
        steps.len() == inputs.len(),
        forall|n: int, x: means::Step|
            0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step(
                x,
                n,
                inputs[n],
                names,
            ),
    ensures
        are_plans(inputs, inputs_of(q)),
{
    let qs = inputs_of(q);
    if let means::Plan::Sequence { steps: of, .. } = q {
        assert forall|n: int| 0 <= n < qs.len() implies says_plan(
            (#[trigger] inputs[n]).formal(),
            qs[n],
        ) by {
            assert(says_step(steps[n].formal(), of[n]));
            assert(is_step(of[n], n, inputs[n], names));
        }
    }
}

// ---- a correlation that another one names ----
/// The columns that are set are those of the marks, each once.
proof fn lemma_targets(keys: Seq<&Named>, of: Seq<Named>, i: int, k: int)
    requires
        are_once(keys, of),
        0 <= i < k < keys.len() + 2,
    ensures
        target(texts_of(keys), i) != target(texts_of(keys), k),
{
    let names = texts_of(keys);
    reveal_strlit("sigma::by::");
    reveal_strlit("sigma::first");
    reveal_strlit("sigma::last");
    let by = "sigma::by::"@;
    assert(by[7] == 'b' && "sigma::first"@[7] == 'f' && "sigma::last"@[7] == 'l');
    if k < keys.len() {
        assert(keys[i].text@ != keys[k].text@);
        if by_column(names[i]) == by_column(names[k]) {
            assert(by_column(names[i]).skip(by.len() as int) =~= names[i]);
            assert(by_column(names[k]).skip(by.len() as int) =~= names[k]);
        }
    } else if i < keys.len() {
        assert(by_column(names[i])[7] == by[7]);
    }
}

/// A value that a list of columns gives to a name that stands once in it.
proof fn lemma_value_of(set: Record, i: int)
    requires
        0 <= i < set.len(),
        forall|a: int, b: int|
            0 <= a < b < set.len() ==> (#[trigger] set[a]).0 != (#[trigger] set[b]).0,
    ensures
        holds(set, set[i].0),
        set[place(set, set[i].0)].1 == set[i].1,
    decreases set.len(),
{
    if i < set.len() - 1 {
        let less = set.drop_last();
        assert(set[i].0 != set[set.len() - 1].0);
        assert forall|a: int, b: int| 0 <= a < b < less.len() implies (#[trigger] less[a]).0 != (
        #[trigger] less[b]).0 by {
            assert(less[a] == set[a] && less[b] == set[b]);
        }
        lemma_value_of(less, i);
        assert(less[i] == set[i]);
        opentide_semantics::demand::lemma_place(less, set[i].0);
    }
}

/// What a row of the map over the sequence reads in the columns it sets.
proof fn lemma_marked_row(
    row: Record,
    keys: Seq<&Named>,
    of: Seq<Named>,
    says: Seq<spec_fn(Record) -> Value>,
    i: int,
)
    requires
        are_once(keys, of),
        says == Seq::new(keys.len() + 2, |j: int| column_reading(source(texts_of(keys), j))),
        0 <= i < keys.len() + 2,
    ensures
        seen(
            row_with(Seq::new(keys.len() + 2, |j: int| target(texts_of(keys), j)), says, row),
            target(texts_of(keys), i),
        ) == seen(row, source(texts_of(keys), i)),
{
    let n = keys.len() + 2;
    let names = Seq::new(n, |j: int| target(texts_of(keys), j));
    let values = crate::told::rows::values_of(says, row);
    let set = Seq::new(names.len(), |k: int| (names[k], values[k]));
    let made = row_with(names, says, row);
    let name = target(texts_of(keys), i);
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        lemma_targets(keys, of, a, b);
    }
    lemma_value_of(set, i);
    assert(set[i].0 == name);
    opentide_semantics::kept_columns::lemma_over(row, set, name);
    assert(values[i] == seen(row, source(texts_of(keys), i)));
    reveal(column);
    opentide_semantics::value::lemma_one_is_settled(
        column(Value::Map(row), source(texts_of(keys), i)),
    );
}

/// The map over the sequence: what it is read as.
proof fn lemma_map_of(
    p: means::Plan,
    j: formal::Json,
    below: Plan,
    set: Seq<(String, Term)>,
    keys: Seq<&Named>,
) -> (made: (means::Plan, Seq<(Text, means::Term)>))
    requires
        says_plan(j, p),
        is_node(j, "map"@, seq![("input"@, below.formal()), ("set"@, each_pair(set))]),
        set.len() == keys.len() + 2,
        forall|i: int| 0 <= i < set.len() ==> is_mark(#[trigger] set[i], i, texts_of(keys)),
    ensures
        p matches means::Plan::Map { input, set: sets, keep, drop } && *input == made.0 && sets
            == made.1 && keep is None && drop.names.len() == 0 && drop.like.len() == 0,
        says_plan(below.formal(), made.0),
        made.1.len() == keys.len() + 2,
        forall|i: int|
            0 <= i < made.1.len() ==> (#[trigger] made.1[i]).0 == target(texts_of(keys), i)
                && made.1[i].1 == field(source(texts_of(keys), i)),
{
    reveal_strlit("node");
    reveal_strlit("map");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    assert("keep"@[0] == 'k' && "drop"@[0] == 'd' && "node"@[0] == 'n');
    let all = seq![("node"@, formal::Json::Str("map"@))] + seq![
        ("input"@, below.formal()),
        ("set"@, each_pair(set)),
    ];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "input"@, 1);
    lemma_under(all, "set"@, 2);
    lemma_under(all, "keep"@, -1);
    lemma_under(all, "keep_like"@, -1);
    lemma_under(all, "drop"@, -1);
    lemma_under(all, "drop_like"@, -1);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "set"@) == member(all, "set"@));
    assert(get(j, "keep"@) == member(all, "keep"@));
    assert(get(j, "keep_like"@) == member(all, "keep_like"@));
    assert(get(j, "drop"@) == member(all, "drop"@));
    assert(get(j, "drop_like"@) == member(all, "drop_like"@));
    lemma_map_says(j, p);
    if let means::Plan::Map { input, set: sets, keep, drop } = p {
        let written = each_pair(set)->List_0;
        assert forall|i: int| 0 <= i < sets.len() implies (#[trigger] sets[i]).0 == target(
            texts_of(keys),
            i,
        ) && sets[i].1 == field(source(texts_of(keys), i)) by {
            assert(written[i] == pair(set[i]));
            assert(is_mark(set[i], i, texts_of(keys)));
            assert(says_term(set[i].1.formal(), sets[i].1));
        }
        (*input, sets)
    } else {
        arbitrary()
    }
}

/// The rows of the map over the sequence have the columns that mark them.
proof fn lemma_marks_rows(
    of: Whole<'_>,
    rules: Rules,
    keys: Seq<&Named>,
    e: Env,
    tabs: Seq<Table>,
    hits: Seq<Hit>,
    out: Table,
    marked: Table,
    found: Seq<Seq<int>>,
)
    requires
        are_once(keys, of.of.group_by@),
        is_near_each_other(e, rules, *of.of, false, tabs.flatten(), hits, out, found),
        shows(e, rules, *of.of, hits, out, found),
        forall|k: int|
            0 <= k < out.len() ==> {
                let one = #[trigger] found[k];
                &&& extreme(times_of(e, hits, one), false) is Time
                &&& extreme(times_of(e, hits, one), true) is Time
            },
        marked == out.map_values(
            |t: Tuple|
                Tuple {
                    row: row_with(
                        Seq::new(keys.len() + 2, |j: int| target(texts_of(keys), j)),
                        Seq::new(
                            keys.len() + 2,
                            |j: int| column_reading(source(texts_of(keys), j)),
                        ),
                        t.row,
                    ),
                    ..t
                },
        ),
    ensures
        is_near_each_other(e, rules, *of.of, true, tabs.flatten(), hits, marked, found),
{
    let n = keys.len() + 2;
    let names = Seq::new(n, |j: int| target(texts_of(keys), j));
    let says = Seq::new(n, |j: int| column_reading(source(texts_of(keys), j)));
    let group = of.of.group_by@;
    assert forall|k: int| 0 <= k < marked.len() implies {
        let one = #[trigger] found[k];
        &&& marked[k].behind == behind(rows_of(tabs.flatten(), one))
        &&& opentide_semantics::value::in_order(marked[k].row)
        &&& forall|g: int|
            0 <= g < group.len() ==> seen(marked[k].row, by_column((#[trigger] group[g]).text@))
                == alike(e, under(rules, *of.of, group[g], hits[one[0]]))
        &&& seen(marked[k].row, "sigma::first"@) == extreme(times_of(e, hits, one), false)
        &&& seen(marked[k].row, "sigma::last"@) == extreme(times_of(e, hits, one), true)
    } by {
        let one = found[k];
        let row = out[k].row;
        assert(marked[k].row == row_with(names, says, row));
        assert(opentide_semantics::value::in_order(row));
        lemma_over_in_order(
            row,
            Seq::new(names.len(), |i: int| (names[i], crate::told::rows::values_of(says, row)[i])),
        );
        assert forall|g: int| 0 <= g < group.len() implies seen(
            marked[k].row,
            by_column((#[trigger] group[g]).text@),
        ) == alike(e, under(rules, *of.of, group[g], hits[one[0]])) by {
            let j = choose|j: int|
                0 <= j < keys.len() && (#[trigger] keys[j]).text@ == (#[trigger] group[g]).text@;
            lemma_marked_row(row, keys, group, says, j);
            assert(target(texts_of(keys), j) == by_column(group[g].text@));
            assert(source(texts_of(keys), j) == "1."@ + by_column(group[g].text@));
        }
        lemma_marked_row(row, keys, group, says, keys.len() as int);
        lemma_marked_row(row, keys, group, says, keys.len() as int + 1);
    }
}

/// And so does the map over it, for a correlation that another one names.
pub(super) proof fn lemma_mapped(
    of: Whole<'_>,
    rules: Rules,
    p: means::Plan,
    j: formal::Json,
    below: Plan,
    inputs: Seq<Plan>,
    steps: Seq<Step>,
    keys: Seq<&Named>,
    set: Seq<(String, Term)>,
    ordered: bool,
)
    requires
        is_whole(of, rules),
        near(of.kind@),
        of.inner,
        of.of.rules@.len() > 0,
        inputs.len() == of.of.rules@.len(),
        steps.len() == inputs.len(),
        forall|n: int, x: means::Step|
            0 <= n < steps.len() && #[trigger] says_step(steps[n].formal(), x) ==> is_step(
                x,
                n,
                inputs[n],
                texts_of(keys),
            ),
        are_once(keys, of.of.group_by@),
        ordered == (of.kind@ == "temporal_ordered"@),
        forall|q: means::Plan| #[trigger]
            says_plan(below.formal(), q) ==> is_looked_for(
                q,
                steps,
                if of.nested {
                    "sigma::time"@
                } else {
                    "$time"@
                },
                of.within.0 as int,
                keys.len() > 0,
                ordered,
            ),
        says_plan(j, p),
        is_node(j, "map"@, seq![("input"@, below.formal()), ("set"@, each_pair(set))]),
        set.len() == keys.len() + 2,
        forall|i: int| 0 <= i < set.len() ==> is_mark(#[trigger] set[i], i, texts_of(keys)),
    ensures
        exists|qs: Seq<means::Plan>| #[trigger]
            are_plans(inputs, qs) && gives_occurrences(rules, *of.of, of.inner, qs, p),
{
    let (q, sets) = lemma_map_of(p, j, below, set, keys);
    let qs = inputs_of(q);
    lemma_plans(q, inputs, steps, texts_of(keys));
    assert forall|w: World, at: Scope|
        match #[trigger] table(w, p, at) {
            Err(stop) => one_stops(w, qs, stop),
            Ok(marked) => exists|tabs: Seq<Table>| #[trigger]
                are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                    all_lined_up(w.env, rules, *of.of, hits, tabs) ==> exists|found: Seq<Seq<int>>|
                     #[trigger]
                        is_near_each_other(
                            w.env,
                            rules,
                            *of.of,
                            true,
                            tabs.flatten(),
                            hits.flatten(),
                            marked,
                            found,
                        ),
        } by {
        lemma_node(of, rules, q, inputs, steps, keys, ordered, w, at.part(0));
        lemma_mapped_at(of, rules, p, q, sets, keys, qs, w, at);
    }
}

/// The table of the map, wherever it stands.
proof fn lemma_mapped_at(
    of: Whole<'_>,
    rules: Rules,
    p: means::Plan,
    q: means::Plan,
    sets: Seq<(Text, means::Term)>,
    keys: Seq<&Named>,
    qs: Seq<means::Plan>,
    w: World,
    at: Scope,
)
    requires
        are_once(keys, of.of.group_by@),
        p matches means::Plan::Map { input, set, keep, drop } && *input == q && set == sets
            && keep is None && drop.names.len() == 0 && drop.like.len() == 0,
        sets.len() == keys.len() + 2,
        forall|i: int|
            0 <= i < sets.len() ==> (#[trigger] sets[i]).0 == target(texts_of(keys), i) && sets[i].1
                == field(source(texts_of(keys), i)),
        is_right(of, rules, keys, w, qs, table(w, q, at.part(0))),
    ensures
        match table(w, p, at) {
            Err(stop) => one_stops(w, qs, stop),
            Ok(marked) => exists|tabs: Seq<Table>| #[trigger]
                are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                    all_lined_up(w.env, rules, *of.of, hits, tabs) ==> exists|found: Seq<Seq<int>>|
                     #[trigger]
                        is_near_each_other(
                            w.env,
                            rules,
                            *of.of,
                            true,
                            tabs.flatten(),
                            hits.flatten(),
                            marked,
                            found,
                        ),
        },
{
    let n = keys.len() + 2;
    let names = Seq::new(n, |j: int| target(texts_of(keys), j));
    let says = Seq::new(n, |j: int| column_reading(source(texts_of(keys), j)));
    let terms = sets.map_values(|s: (Text, means::Term)| s.1);
    assert(reads_rows(w, terms, says)) by {
        assert forall|i: int| 0 <= i < terms.len() implies reads_row(
            w,
            #[trigger] terms[i],
            says[i],
        ) by {
            let name = source(texts_of(keys), i);
            assert(sets[i].1 == field(name));
            assert forall|here: Scope| #[trigger] gives(w, terms[i], here, (says[i])(here.row)) by {
                reveal(gives);
                assert forall|there: Scope| #[trigger] same_scope(there, here) implies (
                opentide_semantics::meaning::term(w, terms[i], there) matches Ok(u) && u == (
                says[i])(here.row)) by {
                    lemma_field(w, name, None, there);
                }
            }
        }
    }
    lemma_map_rows(w, p, at, says);
    assert(sets.map_values(|s: (Text, means::Term)| s.0) =~= names);
    if let Ok(out) = table(w, q, at.part(0)) {
        let marked = table(w, p, at)->Ok_0;
        let tabs = choose|tabs: Seq<Table>| #[trigger]
            are_tables(w, qs, tabs) && forall|hits: Seq<Seq<Hit>>| #[trigger]
                all_lined_up(w.env, rules, *of.of, hits, tabs) ==> exists|found: Seq<Seq<int>>|
                 #[trigger]
                    is_near_each_other(
                        w.env,
                        rules,
                        *of.of,
                        false,
                        tabs.flatten(),
                        hits.flatten(),
                        out,
                        found,
                    ) && shows(w.env, rules, *of.of, hits.flatten(), out, found) && forall|k: int|
                        0 <= k < out.len() ==> {
                            let one = #[trigger] found[k];
                            &&& extreme(times_of(w.env, hits.flatten(), one), false) is Time
                            &&& extreme(times_of(w.env, hits.flatten(), one), true) is Time
                        };
        assert forall|hits: Seq<Seq<Hit>>| #[trigger]
            all_lined_up(w.env, rules, *of.of, hits, tabs) implies exists|found: Seq<Seq<int>>|
         #[trigger]
            is_near_each_other(
                w.env,
                rules,
                *of.of,
                true,
                tabs.flatten(),
                hits.flatten(),
                marked,
                found,
            ) by {
            let found = choose|found: Seq<Seq<int>>| #[trigger]
                is_near_each_other(
                    w.env,
                    rules,
                    *of.of,
                    false,
                    tabs.flatten(),
                    hits.flatten(),
                    out,
                    found,
                ) && shows(w.env, rules, *of.of, hits.flatten(), out, found) && forall|k: int|
                    0 <= k < out.len() ==> {
                        let one = #[trigger] found[k];
                        &&& extreme(times_of(w.env, hits.flatten(), one), false) is Time
                        &&& extreme(times_of(w.env, hits.flatten(), one), true) is Time
                    };
            lemma_marks_rows(of, rules, keys, w.env, tabs, hits.flatten(), out, marked, found);
        }
    }
}

} // verus!
