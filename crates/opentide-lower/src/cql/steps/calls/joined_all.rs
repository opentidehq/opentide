//! `join()` and `!join()` in every form that is lowered: any number of keys, `include`,
//! `mode`, `max` and `limit`.
//!
//! "Joins two LogScale searches": `field`; `key`, which "Defaults to the value of the field
//! parameter"; `include`; `max`, 1 unless given; `limit`, 100000 unless given; and `mode`,
//! `inner` unless given (functions-join). A negated join is "the inverse of the result", and
//! adds no column, so what it writes for `include` is disregarded, as the page's own example
//! writes one. The arguments are read in [`joined_args`](super::joined_args), the nodes are
//! built in [`joined_nodes`](super::joined_nodes), and what the module then gives is proved
//! in [`flow::joins_pairs`](super::super::super::flow::joins_pairs). The events that the
//! subquery reads, with `start` and `end`, are those of [`windows`](super::windows). A call
//! with `repo`, `view` or `live`, and a subquery that is not in braces, is left to the
//! vendor.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::super::elements::push_decimal;
use super::super::super::steps::written::{each_once, given, names_written};
use super::super::super::{Columns, DEPTH, Flow, Lowerer};
use super::super::Field;
use super::super::fields::all_free;
use super::joined_args::{mode_written, number_written, order_apart, stays_read};
use super::tables::{each_name_once, in_braces};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::From;
use crate::form::{Limit, Plan, Term};
use crate::placed;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{
    closed, first_layout, lemma_behind_closed, lemma_unchanged,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{can_set, lemma_columns_apart, set_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields::fields_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fields_set::each_of;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins::key_says;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_all::{
    Joining, included_says, joinable, keyed, mark, pair_plan, sets_right,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_made::read_stays;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_pairs::{
    added, lemma_joined, lemma_not_joined, outlives, reads_sub,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{lemma_last_name, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::puts::{heeds, sets_as};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::unchanged;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{
    all_own, by_keys, columns as way_columns, lemma_by_keys, plain_column,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, Stage, all_alike, behind, event_of, holds_field, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::keeps_unmet;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, args_of, argument, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::{is_box, negates_join};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::chain::{one_after_another, reads_chain, step_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{names_given, of_parameters, once_each};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    join_means, join_not_means, joined, names_or_none, piped, source_of,
};
#[cfg(verus_keep_ghost)]
use super::super::super::steps::calls::lemma_behind_then;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::joined_args::{apart_from_join, lemma_says_joined, taken_parameters};
#[cfg(verus_keep_ghost)]
use super::tables::{has_name, lemma_read_inside, lemma_told_more};
#[cfg(verus_keep_ghost)]
use super::unmatched::{hit, lemma_still_present, lemma_without_mark, unmarked};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, has_all};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};

verus! {

/// "`limit`: 100000" (functions-join).
const LIMIT: u32 = 100_000;

/// The most that it may be told to read: "Minimum 1", "Maximum 200000".
const MOST_LIMIT: u32 = 200_000;

/// Whether each of these sets a field of these names, which may be set, to what the event
/// holds there.
spec fn keep_themselves(
    names: Names,
    query: Text,
    cols: Layout,
    fields: Seq<Field>,
    held: Seq<Text>,
) -> bool {
    forall|k: int|
        0 <= k < fields.len() ==> {
            &&& (#[trigger] fields[k]).name@ == held[k]
            &&& can_set(cols, held[k])
            &&& !fields[k].number
            &&& worth_there(names, query, cols, fields[k].value, |q: Asked| field(q, held[k]))
        }
}

/// One more of them is one more that does.
proof fn lemma_one_more_keeps(
    names: Names,
    query: Text,
    cols: Layout,
    fields: Seq<Field>,
    held: Seq<Text>,
    one: Field,
)
    requires
        fields.len() == held.len(),
        keep_themselves(names, query, cols, fields, held),
        can_set(cols, one.name@),
        !one.number,
        worth_there(names, query, cols, one.value, |q: Asked| field(q, one.name@)),
    ensures
        keep_themselves(names, query, cols, fields.push(one), held.push(one.name@)),
{
    let (more, known) = (fields.push(one), held.push(one.name@));
    assert forall|k: int| 0 <= k < more.len() implies {
        &&& (#[trigger] more[k]).name@ == known[k]
        &&& can_set(cols, known[k])
        &&& !more[k].number
        &&& worth_there(names, query, cols, more[k].value, |q: Asked| field(q, known[k]))
    } by {
        if k < fields.len() {
            assert(more[k] == fields[k]);
            assert(known[k] == held[k]);
        } else {
            assert(more[k] == one);
            assert(known[k] == one.name@);
        }
    }
}

/// Stages one after another are what may be behind them composed, so that what a
/// subquery's rows may be is what its stages give of the events it reads.
pub(super) proof fn lemma_reads_sub(source: May, said: Seq<Stage>)
    ensures
        reads_sub(source, piped(said), one_after_another(source, said)),
{
    let may = one_after_another(source, said);
    assert forall|g: Ground, read: Events| #[trigger] may(g, read) implies exists|
        from: Events,
        result: Events,
    |
        #![trigger piped(said)(g, from, result)]
        source(g, from) && piped(said)(g, from, result) && all_alike(result, read) by {
        if said.len() == 0 {
            assert(all_alike(read, read));
            assert(piped(said)(g, read, read));
        } else {
            lemma_composed_behind(source, said);
            let (from, result) = choose|from: Events, result: Events|
                #![trigger super::super::super::stages::read::calls::composed(said)(g, from, result)]
                source(g, from) && super::super::super::stages::read::calls::composed(said)(
                    g,
                    from,
                    result,
                ) && all_alike(result, read);
            assert(piped(said)(g, from, result));
        }
    }
}

/// Stages one after another are what may be behind them composed.
proof fn lemma_composed_behind(may: May, said: Seq<Stage>)
    requires
        said.len() > 0,
    ensures
        one_after_another(may, said) == behind(
            may,
            super::super::super::stages::read::calls::composed(said),
        ),
    decreases said.len(),
{
    reveal_with_fuel(one_after_another, 2);
    if said.len() == 1 {
        assert(said.drop_last() =~= Seq::<Stage>::empty());
    } else {
        lemma_composed_behind(may, said.drop_last());
        lemma_behind_then(
            may,
            super::super::super::stages::read::calls::composed(said.drop_last()),
            said.last(),
        );
    }
}

/// Setting fields keeps the columns that the query wrote, and adds theirs.
proof fn lemma_sets_in_made(cols: Layout, to: Seq<(Text, bool)>)
    ensures
        sets_in(cols, to).lists == cols.lists,
        sets_in(cols, to).changed == cols.changed,
        forall|c: Text| #[trigger] cols.made.contains(c) ==> sets_in(cols, to).made.contains(c),
        forall|k: int|
            0 <= k < to.len() ==> sets_in(cols, to).made.contains(column_of((#[trigger] to[k]).0)),
    decreases to.len(),
{
    if to.len() > 0 {
        let less = to.drop_last();
        lemma_sets_in_made(cols, less);
        assert forall|k: int| 0 <= k < to.len() implies sets_in(cols, to).made.contains(
            column_of((#[trigger] to[k]).0),
        ) by {
            if k < less.len() {
                assert(less[k] == to[k]);
            }
        }
    }
}

/// A stage that sets fields to what they hold leaves each event as it is.
#[verifier::spinoff_prover]
proof fn lemma_sets_itself(
    names: Names,
    s: Shape,
    to: Seq<(Text, bool)>,
    values: spec_fn(int) -> spec_fn(Asked) -> Value,
)
    requires
        forall|k: int| 0 <= k < to.len() ==> #[trigger] values(k) == |q: Asked| field(q, to[k].0),
        forall|k: int| 0 <= k < to.len() ==> (#[trigger] to[k]).0.len() > 0,
    ensures
        sets_as(names, s, to, each_of(values, to.len()), unchanged()),
{
    let each = each_of(values, to.len());
    assert forall|w: opentide_semantics::meaning::World, row: Record|
        #![trigger crate::told::plans::has_plans(w, names), super::super::super::flow::fit(crate::told::plans::ground(w), s, row)]
        crate::told::plans::has_plans(w, names) && super::super::super::flow::fit(
            crate::told::plans::ground(w),
            s,
            row,
        ) implies {
        let g = crate::told::plans::ground(w);
        let was = event_of(g, s.query, s.cols, row);
        super::super::super::flow::changes(
            g,
            unchanged(),
            was,
            with_all(was, to, each(super::super::super::flow::asked(g, s.query, s.cols, row))),
        )
    } by {
        let g = crate::told::plans::ground(w);
        let was = event_of(g, s.query, s.cols, row);
        let q = super::super::super::flow::asked(g, s.query, s.cols, row);
        let now = with_all(was, to, each(q));
        assert forall|name: Text| name.len() > 0 implies #[trigger] was(name) == now(name) by {
            lemma_last_name(to, name);
            let i = super::super::super::flow::maps::last_of(
                super::super::super::flow::layouts::columns_of(to),
                column_of(name),
            );
            if i >= 0 {
                assert(to[i].0 == name);
                assert(values(i) == |q: Asked| field(q, to[i].0));
                assert(each(q)[i] == field(q, name));
            }
        }
        assert(unchanged()(g, was, was));
    }
}

/// The order of the rows reads no column that a join writes, and what else is known of a
/// row outlives them.
#[verifier::spinoff_prover]
proof fn lemma_outlives(
    s: Shape,
    after: Shape,
    a: Joining,
    ways: Seq<super::super::super::flow::ways::Way>,
    present: Set<Text>,
    left: Set<Text>,
)
    requires
        after.query == s.query,
        after.cols == sets_in(s.cols, added(a.inc)),
        s.by == by_keys(ways, false),
        after.by == s.by,
        all_own(ways),
        apart_from_join(way_columns(ways)),
        forall|g: Ground, x: Record| #[trigger]
            (s.also)(g, x) ==> super::super::super::all_there(present, x),
        forall|g: Ground, y: Record|
            #![trigger (after.also)(g, y)]
            super::super::super::all_there(left, y) ==> (after.also)(g, y),
        forall|n: Text| #[trigger] left.contains(n) ==> present.contains(n) && !a.inc.contains(n),
    ensures
        outlives(s, after, a),
{
    lemma_by_keys(ways, false);
    let keys = way_columns(ways);
    assert forall|i: int| 0 <= i < keys.len() implies own(#[trigger] keys[i]) by {
        assert(plain_column(ways[i].0));
    }
    assert(heeds(s.by, keys));
    assert forall|g: Ground, x: Record, y: Record|
        #![trigger (s.also)(g, x), (after.also)(g, y)]
        (s.also)(g, x) && (forall|c: Text|
            !own(c) && !a.inc.map_values(|name: Text| column_of(name)).contains(c)
                ==> #[trigger] value_at(y, c) == value_at(x, c)) implies (after.also)(g, y) by {
        assert(super::super::super::all_there(present, x));
        assert forall|name: Text| #[trigger] left.contains(name) implies !(value_at(
            y,
            column_of(name),
        ) is Missing) by {
            let c = column_of(name);
            lemma_columns_apart(name, name);
            let of = a.inc.map_values(|name: Text| column_of(name));
            if of.contains(c) {
                let k = choose|k: int| 0 <= k < of.len() && of[k] == c;
                lemma_columns_apart(a.inc[k], name);
                assert(a.inc[k] == name);
            }
            assert(value_at(y, c) == value_at(x, c));
        }
        assert(super::super::super::all_there(left, y));
    }
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// `join()` or `!join()` as a stage: the join, or a box where it is not one that is
    /// lowered. Whether the call is a `join()` at all.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> negates_join(call.name@) && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (match negated {
                        None => join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                        Some(_) => join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                    } || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn join_call(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) -> bool {
        if call.name.as_str() != "join" {
            return false;
        }
        proof_decl! { let ghost was = flow.may(); }
        if !self.joined_step(call, flow, at, negated) {
            self.boxed_call(call, flow, at);
            proof! {
                let s = choose|s: Stage| is_box(s) && flow.may() == #[trigger] behind(was, s);
                assert(is_box(s) && flow.may() == behind(was, s));
            }
        }
        true
    }

    /// The join of a call that is lowered. Where it is not, the flow and the plans are as
    /// they were.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "join"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    match negated {
                        None => join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                        Some(_) => join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()),
                    } && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn joined_step(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        negated: Option<ByteSpan>,
    ) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had, start) = (flow.may(), self.plans(), *flow);
            let ghost args = args_of(*call);
        }
        let parameters = [
            "query", "field", "key", "include", "mode", "max", "limit", "start", "end",
        ];
        if call.stray
            || self.depth >= DEPTH / 4
            || !each_once(call, &parameters)
            || !order_apart(&flow.cols)
        {
            return false;
        }
        proof! { assert(parameters@.map_values(|one: &str| one@) =~= taken_parameters()); }
        if given(call, "field").is_none() {
            return false;
        }
        let Some(fields) = names_written(call, "field") else {
            return false;
        };
        let keys = if given(call, "key").is_some() {
            names_written(call, "key")
        } else {
            names_written(call, "field")
        };
        let Some(keys) = keys else {
            return false;
        };
        if fields.is_empty() || fields.len() != keys.len() || keys.len() >= u32::MAX as usize {
            return false;
        }
        if !all_named(&fields) || !all_named(&keys) {
            return false;
        }
        let written = if given(call, "include").is_some() {
            names_written(call, "include")
        } else {
            Some(Vec::new())
        };
        let Some(written) = written else {
            return false;
        };
        proof_decl! { let ghost include = texts_of(written@); }
        proof! {
            if argument(args, "include"@) is None {
                assert(include =~= Seq::empty());
            }
            assert(names_or_none(args, "include"@) == Some(include));
        }
        // A negated join keeps the events that find nothing, so the columns of `include`
        // have no row to come from.
        let added_names = if negated.is_some() {
            Vec::new()
        } else {
            proof_decl! { let ghost all = written@; }
            let once = each_name_once(written);
            proof! { lemma_same_names(once@, all); }
            if !once.is_empty() && !all_free(&flow.cols, &once) {
                return false;
            }
            once
        };
        let Some(max) = number_written(call, "max", 1, u32::MAX) else {
            return false;
        };
        let Some(limit) = number_written(call, "limit", LIMIT, MOST_LIMIT) else {
            return false;
        };
        let Some(left) = mode_written(call) else {
            return false;
        };
        if negated.is_some() && left {
            return false;
        }
        let Some(query_arg) = given(call, "query") else {
            return false;
        };
        let Some(pipeline) = in_braces(query_arg) else {
            return false;
        };
        let Some(mut sub) = self.source_flow(call, pipeline.at) else {
            return false;
        };
        proof_decl! { let ghost source = sub.may(); }
        self.depth += 1;
        self.pipeline(pipeline, &mut sub);
        self.depth -= 1;
        proof_decl! {
            let ghost said = choose|said: Seq<Stage>| {
                &&& #[trigger] reads_chain(step_means(query, (depth + 1) as nat), first_layout(), pipeline.steps@, said, sub.cols.layout())
                &&& sub.may() == one_after_another(source, said)
            };
            let ghost under = piped(said);
            let ghost now = self.plans();
        }
        proof! {
            lemma_read_inside(query, first_layout(), *pipeline, depth, said, sub.cols.layout());
            lemma_told_more(*flow, query, had, now);
            lemma_reads_sub(source, said);
            assert(texts_of(fields@).len() == fields@.len());
        }
        proof_decl! { let ghost (most, rows) = (max.1, limit.1); }
        match negated {
            None => {
                proof_with! { Ghost(source), Ghost(under), Ghost(include) }
                self.join_paired(
                    flow,
                    sub,
                    (&fields, &keys, &added_names),
                    max,
                    limit,
                    left,
                    at,
                );
            }
            Some(written_not) => {
                proof_with! { Ghost(source), Ghost(under), Ghost(include), Ghost(most) }
                self.join_unmet(
                    flow,
                    sub,
                    (&fields, &keys),
                    limit,
                    (call.at, written_not),
                    at,
                );
            }
        }
        proof! {
            let (names_, by) = (texts_of(fields@), texts_of(keys@));
            let stage = joined(source, under, names_, by, include, most as nat, rows as nat, left, negated is Some);
            assert(names_given(args, "field"@) == Some(names_));
            if argument(args, "key"@) is None {
                assert(by =~= names_);
            }
            lemma_says_joined(query, *call, depth, negated is Some, *pipeline, *query_arg, under,
                names_, by, include, most as nat, rows as nat, left);
            reveal_with_fuel(join_means, 2);
            reveal_with_fuel(join_not_means, 2);
            assert(flow.may() == behind(was, stage));
        }
        true
    }

    /// The columns of the fields of `include` that are read from the event until a stage
    /// sets them, set to what they hold: an event that a left join finds nothing for
    /// keeps them.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            forall|i: int| 0 <= i < inc@.len() ==> can_set(old(flow).cols.layout(), (#[trigger] inc@[i])@),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == old(flow).may(),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            forall|i: int| 0 <= i < inc@.len() ==> can_set(final(flow).cols.layout(), (#[trigger] inc@[i])@)
                && read_stays(final(flow).cols.layout(), inc@[i]@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn columns_kept(&self, flow: &mut Flow, inc: &[String], at: ByteSpan) {
        proof_decl! { let ghost (before, was, query, plans) = (flow.cols.layout(), flow.may(), self.query@, self.plans()); }
        let mut fields: Vec<Field> = Vec::new();
        let mut next = 0;
        proof_decl! { let ghost mut held = Seq::<Text>::empty(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= inc@.len(),
                flow.cols.layout() == before,
                query == self.query@,
                plans == self.plans(),
                held.len() == fields@.len(),
                forall|i: int| 0 <= i < inc@.len() ==> can_set(before, (#[trigger] inc@[i])@),
                keep_themselves(plans, query, before, fields@, held),
                forall|i: int| 0 <= i < next ==> read_stays(before, (#[trigger] inc@[i])@)
                    || held.contains(inc@[i]@),
            decreases inc@.len() - next,
        ))]
        while next < inc.len() {
            let name = inc[next].as_str();
            if !stays_read(&flow.cols, name) {
                let value = self.read(name, &flow.cols, at).0;
                proof! {
                    lemma_plans_vendors(*self);
                }
                proof_decl! { let ghost (some, values) = (held, fields@); }
                fields.push(Field {
                    name: name.to_owned(),
                    value,
                    number: false,
                });
                proof! {
                    held = some.push(name@);
                    assert(held[some.len() as int] == name@);
                    lemma_worth_there(plans, query, before, value, |q: Asked| field(q, name@));
                    lemma_one_more_keeps(plans, query, before, values, some, fields@[values.len() as int]);
                    assert forall|i: int| 0 <= i < next + 1 implies read_stays(before, (#[trigger] inc@[i])@)
                        || held.contains(inc@[i]@) by {
                        if i < next && some.contains(inc@[i]@) {
                            let k = some.index_of(inc@[i]@);
                            assert(held[k] == inc@[i]@);
                        }
                    }
                }
            }
            next += 1;
        }
        if fields.is_empty() {
            proof! {
                assert forall|i: int| 0 <= i < inc@.len() implies read_stays(before, (#[trigger] inc@[i])@) by {
                    assert(!held.contains(inc@[i]@));
                }
            }
            return;
        }
        proof_decl! {
            let ghost says = |k: int| |q: Asked| field(q, held[k]);
            let ghost to = fields_of(fields@);
        }
        proof! {
            assert(to.len() == fields@.len());
            assert forall|k: int| 0 <= k < to.len() implies (#[trigger] to[k]).0 == held[k] && to[k].0.len() > 0 by {
                assert(can_set(before, fields@[k].name@));
            }
            assert forall|k: int| 0 <= k < fields@.len() implies {
                &&& can_set(before, (#[trigger] fields@[k]).name@)
                &&& worth_there(plans, query, before, fields@[k].value, says(k))
                &&& holds_field(plans, query, before, says(k), fields@[k].number)
            } by {
                assert(can_set(before, fields@[k].name@));
                assert(says(k) == |q: Asked| field(q, fields@[k].name@));
                super::branches::lemma_field_holds(plans, query, before, held[k], false);
            }
            let s = flow.shape(query);
            assert forall|k: int| 0 <= k < to.len() implies #[trigger] says(k) == |q: Asked| field(q, to[k].0) by {
                assert(to[k].0 == held[k]);
            }
            lemma_sets_itself(plans, s, to, says);
            assert(each_of(says, fields@.len()) == each_of(says, to.len()));
        }
        proof_with! { Ghost(says), Ghost(unchanged()) }
        self.put_each(flow, at, fields);
        proof! {
            lemma_unchanged(was, unchanged());
            lemma_sets_in_made(before, to);
            let after = flow.cols.layout();
            assert forall|i: int| 0 <= i < inc@.len() implies can_set(after, (#[trigger] inc@[i])@)
                && read_stays(after, inc@[i]@) by {
                assert(can_set(before, inc@[i]@));
                if held.contains(inc@[i]@) {
                    let k = held.index_of(inc@[i]@);
                    assert(to[k].0 == inc@[i]@);
                }
            }
        }
    }

    /// What is set on the subquery's rows: the texts of the keys, the fields of
    /// `include`, and for a negated join the mark.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "there are fewer keys than `u32::MAX`"
    )]
    #[verus_spec(r =>
        with Ghost(t): Ghost<Shape>, Ghost(a): Ghost<Joining>
        requires
            t.query == self.query@,
            t.cols == cols.layout(),
            a.by == texts_of(keys@),
            a.inc == texts_of(inc@),
            a.hit == hit,
            keys@.len() < u32::MAX,
        ensures
            sets_right(self.plans(), t, a, r@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn set_on_right(
        &self,
        cols: &Columns,
        keys: &[String],
        inc: &[String],
        hit: bool,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        proof_decl! { let ghost plans = self.plans(); }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len() < u32::MAX,
                set@.len() == i,
                plans == self.plans(),
                t.query == self.query@,
                t.cols == cols.layout(),
                a.by == texts_of(keys@),
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == keyed(k)
                    && worth_there(plans, t.query, t.cols, set@[k].1, key_says(a.by[k])),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let column = key_column(i as u32);
            let value = self.key_text(keys[i].as_str(), cols, at);
            proof! { assert(a.by[i as int] == keys@[i as int]@); }
            set.push((column, value));
            i += 1;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= inc@.len(),
                set@.len() == keys@.len() + n,
                plans == self.plans(),
                t.query == self.query@,
                t.cols == cols.layout(),
                a.by == texts_of(keys@),
                a.inc == texts_of(inc@),
                forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] set@[k]).0@ == keyed(k)
                    && worth_there(plans, t.query, t.cols, set@[k].1, key_says(a.by[k])),
                forall|k: int| 0 <= k < n ==> (#[trigger] set@[keys@.len() + k]).0@ == column_of(a.inc[k])
                    && worth_there(plans, t.query, t.cols, set@[keys@.len() + k].1, included_says(a.inc[k])),
            decreases inc@.len() - n,
        ))]
        while n < inc.len() {
            let column = stored(inc[n].as_str());
            let value = self.or_empty_of(inc[n].as_str(), cols, at);
            proof! { assert(a.inc[n as int] == inc@[n as int]@); }
            proof_decl! { let ghost some = set@; }
            set.push((column, value));
            proof! {
                assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] set@[k] == some[k] by {}
                assert forall|k: int| 0 <= k < n + 1 implies (#[trigger] set@[keys@.len() + k]).0@ == column_of(a.inc[k])
                    && worth_there(plans, t.query, t.cols, set@[keys@.len() + k].1, included_says(a.inc[k])) by {
                    if k < n {
                        assert(set@[keys@.len() + k] == some[keys@.len() + k]);
                    }
                }
            }
            n += 1;
        }
        if hit {
            let value = self.mark_value(cols, at);
            proof! { reveal_strlit("$hit"); }
            proof_decl! { let ghost some = set@; }
            set.push(("$hit".to_owned(), value));
            proof! {
                assert forall|k: int| 0 <= k < some.len() implies #[trigger] set@[k] == some[k] by {}
                assert forall|k: int| 0 <= k < a.inc.len() implies (#[trigger] set@[a.by.len() + k]).0@ == column_of(a.inc[k])
                    && worth_there(plans, t.query, t.cols, set@[a.by.len() + k].1, included_says(a.inc[k])) by {
                    assert(set@[a.by.len() + k] == some[keys@.len() + k]);
                }
            }
        }
        proof! {
            assert(sets_right(plans, t, a, set@)) by {
                assert forall|k: int| 0 <= k < a.inc.len() implies (#[trigger] set@[a.by.len() + k]).0@ == column_of(a.inc[k])
                    && worth_there(plans, t.query, t.cols, set@[a.by.len() + k].1, included_says(a.inc[k])) by {
                    assert(set@[a.by.len() + k] == set@[keys@.len() + k]);
                }
            }
        }
        set
    }

    /// The keys of the query's rows beside the columns of the subquery's, and those
    /// columns once more, for one row of each of their values.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "there are fewer keys than `u32::MAX`"
    )]
    #[verus_spec(r =>
        requires
            fields@.len() < u32::MAX,
        ensures
            r.0@.len() == fields@.len(),
            r.1@.len() == fields@.len(),
            forall|i: int| 0 <= i < fields@.len() ==> worth_there(self.plans(), self.query@, cols.layout(),
                (#[trigger] r.0@[i]).0, key_says(fields@[i]@)),
            forall|i: int, x: means::Term| 0 <= i < fields@.len() && #[trigger] says_term(r.0@[i].1.formal(), x)
                ==> x == means::Term::Field(keyed(i), None),
            forall|i: int, x: means::Term| 0 <= i < fields@.len() && #[trigger] says_term(r.1@[i].formal(), x)
                ==> x == means::Term::Field(keyed(i), None),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn keys_paired(
        &self,
        cols: &Columns,
        fields: &[String],
        at: ByteSpan,
    ) -> (Vec<(Term, Term)>, Vec<Term>) {
        let mut on: Vec<(Term, Term)> = Vec::new();
        let mut per: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len() < u32::MAX,
                on@.len() == i,
                per@.len() == i,
                forall|k: int| 0 <= k < i ==> worth_there(self.plans(), self.query@, cols.layout(),
                    (#[trigger] on@[k]).0, key_says(fields@[k]@)),
                forall|k: int, x: means::Term| 0 <= k < i && #[trigger] says_term(on@[k].1.formal(), x)
                    ==> x == means::Term::Field(keyed(k), None),
                forall|k: int, x: means::Term| 0 <= k < i && #[trigger] says_term(per@[k].formal(), x)
                    ==> x == means::Term::Field(keyed(k), None),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            let column = key_column(i as u32);
            let main = self.key_text(fields[i].as_str(), cols, at);
            let other = self.column_of_row(column.as_str(), at);
            let each = self.column_of_row(column.as_str(), at);
            on.push((main, other));
            per.push(each);
            i += 1;
        }
        (on, per)
    }

    /// The columns of `include` are the query's from here on, none known to hold a number.
    #[verus_spec(
        ensures
            final(flow).plan == old(flow).plan,
            final(flow).said == old(flow).said,
            final(flow).cols.layout() == sets_in(old(flow).cols.layout(), added(texts_of(inc@))),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            forall|n: Text| #[trigger] final(flow).cols.kept().0.contains(n)
                ==> old(flow).cols.kept().0.contains(n) && !texts_of(inc@).contains(n),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn columns_added(&self, flow: &mut Flow, inc: &[String]) {
        proof_decl! {
            let ghost (before, order, present) = (flow.cols.layout(), flow.cols.kept().1, flow.cols.kept().0);
            let ghost names = texts_of(inc@);
        }
        let mut next = 0;
        proof! { assert(added(names).take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= inc@.len(),
                names == texts_of(inc@),
                flow.plan == old(flow).plan,
                flow.said == old(flow).said,
                flow.cols.layout() == sets_in(before, added(names).take(next as int)),
                flow.cols.kept().1 == order,
                forall|n: Text| #[trigger] flow.cols.kept().0.contains(n)
                    ==> present.contains(n) && !names.take(next as int).contains(n),
            decreases inc@.len() - next,
        ))]
        while next < inc.len() {
            proof_decl! { let ghost had = flow.cols.kept().0; }
            flow.cols.set(inc[next].as_str(), false);
            proof! {
                let to = added(names).take(next + 1);
                assert(to.drop_last() =~= added(names).take(next as int));
                assert(to.last() == (inc@[next as int]@, false));
                assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n)
                    implies present.contains(n) && !names.take(next + 1).contains(n) by {
                    assert(had.contains(n) && n != inc@[next as int]@);
                    if names.take(next + 1).contains(n) {
                        let k = names.take(next + 1).index_of(n);
                        assert(names.take(next as int)[k] == n);
                    }
                }
            }
            next += 1;
        }
        proof! {
            assert(added(names).take(next as int) =~= added(names));
            assert(names.take(next as int) =~= names);
        }
    }

    /// The nodes of a `join()` that is not negated, over the flow of the query and that of
    /// its subquery.
    #[expect(clippy::too_many_arguments, reason = "the parts of one call")]
    #[verus_spec(
        with Ghost(source): Ghost<May>, Ghost(under): Ghost<Stage>, Ghost(include): Ghost<Seq<Text>>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            apart_from_join(way_columns(old(flow).cols.kept().1)),
            sub.told(self.query@, self.plans()),
            reads_sub(source, under, sub.may()),
            of.0@.len() == of.1@.len(),
            0 < of.0@.len() < u32::MAX,
            forall|i: int| 0 <= i < of.0@.len() ==> (#[trigger] of.0@[i])@.len() > 0 && of.1@[i]@.len() > 0,
            forall|i: int| 0 <= i < of.2@.len() ==> can_set(old(flow).cols.layout(), (#[trigger] of.2@[i])@),
            texts_of(of.2@).no_duplicates(),
            forall|n: Text| #[trigger] include.contains(n) <==> texts_of(of.2@).contains(n),
            max.1 >= 1,
            limit.1 >= 1,
            max.0.formal() == max.1.formal() || max.0.formal() == crate::made::nodes::by_whom(max.1.formal(), From::Default),
            limit.0.formal() == limit.1.formal() || limit.0.formal() == crate::made::nodes::by_whom(limit.1.formal(), From::Default),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == behind(old(flow).may(), joined(source, under, texts_of(of.0@), texts_of(of.1@),
                include, max.1 as nat, limit.1 as nat, left, false)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn join_paired(
        &self,
        flow: &mut Flow,
        sub: Flow,
        of: (&[String], &[String], &[String]),
        max: (Limit<u32>, u32),
        limit: (Limit<u32>, u32),
        left: bool,
        at: ByteSpan,
    ) {
        proof_decl! { let ghost (query, was, plans) = (self.query@, flow.may(), self.plans()); }
        let (fields, keys, inc) = of;
        // An event without a match keeps the fields that it has of `include`.
        if left && !inc.is_empty() {
            self.columns_kept(flow, inc, at);
        }
        proof_decl! {
            let ghost start = *flow;
            let ghost (main_plan, sub_plan, sub_shape, sub_may) = (flow.plan.formal(), sub.plan.formal(), sub.shape(query), sub.may());
            let ghost a = Joining { by: texts_of(keys@), inc: texts_of(inc@), max: max.1 as nat, limit: limit.1 as nat, hit: false };
            let ghost names = texts_of(fields@);
        }
        proof! {
            assert(a.by.len() == keys@.len() && a.inc.len() == inc@.len() && names.len() == fields@.len());
            assert forall|i: int| 0 <= i < a.inc.len() implies (#[trigger] a.inc[i]).len() > 0
                && can_set(start.cols.layout(), a.inc[i]) && (left ==> read_stays(start.cols.layout(), a.inc[i])) by {
                assert(a.inc[i] == inc@[i]@);
                assert(can_set(start.cols.layout(), inc@[i]@));
            }
            assert forall|i: int| 0 <= i < a.by.len() implies (#[trigger] a.by[i]).len() > 0 by {
                assert(fields@[i]@.len() > 0);
                assert(a.by[i] == keys@[i]@);
            }
            assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]).len() > 0 by {
                assert(names[i] == fields@[i]@);
            }
            assert(joinable(a));
        }

        proof_with! { Ghost(sub_shape), Ghost(a) }
        let set = self.set_on_right(&sub.cols, keys, inc, false, at);
        let (on, per) = self.keys_paired(&flow.cols, fields, at);
        proof_decl! { let ghost (set_said, on_said) = (set@, on@); }
        self.closes(&sub.cols);
        proof_with! { Ghost(a) }
        let right = self.right_side(sub.plan, set, per, limit.0, max.0, at);
        proof_decl! { let ghost j_right = right.formal(); }

        let main = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = self.pairs_of_sides(main, right, on, left, !inc.is_empty(), at);
        // A row that no row was found for keeps what the columns held.
        if left {
            self.may_keep(inc, &flow.cols);
        }
        proof_decl! { let ghost j = flow.plan.formal(); }
        self.columns_added(flow, inc);
        proof! {
            let after = flow.shape(query);
            let s = start.shape(query);
            let ways = start.cols.kept().1;
            lemma_outlives(s, after, a, ways, start.cols.kept().0, flow.cols.kept().0);
            let mains = Seq::new(on_said.len(), |i: int| on_said[i].0);
            assert forall|i: int| 0 <= i < names.len() implies worth_there(plans, s.query, s.cols, #[trigger] mains[i], key_says(names[i])) by {
                assert(mains[i] == on_said[i].0);
                assert(names[i] == fields@[i]@);
            }
            assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies pair_plan(p, main_plan, sub_plan, a, set_said, mains, left) by {
                let pairs = p->Join_on;
                assert forall|i: int| 0 <= i < pairs.len() implies says_term(mains[i].formal(), (#[trigger] pairs[i]).0)
                    && pairs[i].1 == means::Term::Field(keyed(i), None) by {
                    assert(mains[i] == on_said[i].0);
                    assert(says_term(on_said[i].1.formal(), pairs[i].1));
                }
            }
            lemma_joined(j, main_plan, sub_plan, plans, s, after, start.may(), sub_shape, sub_may,
                under, source, names, include, a, set_said, mains, left);
            let stage = joined(source, under, names, a.by, include, a.max, a.limit, left, false);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            lemma_sets_in_made(start.cols.layout(), added(a.inc));
            lemma_sets_in_elements(start.cols.layout(), added(a.inc));
        }
    }

    /// The nodes of a `!join()`: a left join with one marked row of each key, and the
    /// filter that keeps the rows without one.
    #[verus_spec(
        with Ghost(source): Ghost<May>, Ghost(under): Ghost<Stage>, Ghost(include): Ghost<Seq<Text>>, Ghost(most): Ghost<u32>
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            apart_from_join(way_columns(old(flow).cols.kept().1)),
            sub.told(self.query@, self.plans()),
            reads_sub(source, under, sub.may()),
            of.0@.len() == of.1@.len(),
            0 < of.0@.len() < u32::MAX,
            forall|i: int| 0 <= i < of.0@.len() ==> (#[trigger] of.0@[i])@.len() > 0 && of.1@[i]@.len() > 0,
            limit.1 >= 1,
            limit.0.formal() == limit.1.formal() || limit.0.formal() == crate::made::nodes::by_whom(limit.1.formal(), From::Default),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == old(flow).cols.layout(),
            forall|left: bool| final(flow).may() == #[trigger] behind(old(flow).may(), joined(source, under,
                texts_of(of.0@), texts_of(of.1@), include, most as nat, limit.1 as nat, left, true)) || left,
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn join_unmet(
        &self,
        flow: &mut Flow,
        sub: Flow,
        of: (&[String], &[String]),
        limit: (Limit<u32>, u32),
        written: (ByteSpan, ByteSpan),
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, was, plans, start) = (self.query@, flow.may(), self.plans(), *flow);
            let ghost (main_plan, sub_plan, sub_shape, sub_may) = (flow.plan.formal(), sub.plan.formal(), sub.shape(query), sub.may());
        }
        let (fields, keys) = of;
        let none: Vec<String> = Vec::new();
        proof_decl! {
            let ghost a = Joining { by: texts_of(keys@), inc: texts_of(none@), max: 1, limit: limit.1 as nat, hit: true };
            let ghost names = texts_of(fields@);
        }
        proof! {
            assert(a.inc =~= Seq::empty());
            assert(a.by.len() == keys@.len() && names.len() == fields@.len());
            assert forall|i: int| 0 <= i < a.by.len() implies (#[trigger] a.by[i]).len() > 0 by {
                assert(fields@[i]@.len() > 0);
                assert(a.by[i] == keys@[i]@);
            }
            assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]).len() > 0 by {
                assert(names[i] == fields@[i]@);
            }
            assert(joinable(a));
        }

        proof_with! { Ghost(sub_shape), Ghost(a) }
        let set = self.set_on_right(&sub.cols, keys, &none, true, at);
        let (on, per) = self.keys_paired(&flow.cols, fields, at);
        proof_decl! { let ghost (set_said, on_said) = (set@, on@); }
        self.closes(&sub.cols);
        let one = Limit::stated(1);
        proof_with! { Ghost(a) }
        let right = self.right_side(sub.plan, set, per, limit.0, one, at);

        // The proof needs that no event comes with the mark. In truth none does: an event that
        // a stage before kept found no row, so it has no mark.
        let main = std::mem::replace(&mut flow.plan, Plan::named(""));
        let main = self.without_mark(main, at);
        proof_decl! { let ghost input = main.formal(); }
        let pairs = self.pairs_of_sides(main, right, on, true, false, at);
        proof_decl! { let ghost j_pairs = pairs.formal(); }
        let not = self.no_hit(written.0, written.1);
        proof_decl! { let ghost unmet = not; }
        let kept = pairs.filter(not);
        proof_decl! { let ghost b_kept = kept.formal(); }
        flow.plan = placed::plan(&self.s, kept, at);
        proof! {
            let j = flow.plan.formal();
            let shape = start.shape(query);
            let s = unmarked(shape);
            let (present, ways) = (start.cols.kept().0, start.cols.kept().1);
            let marks = way_columns(ways);
            lemma_by_keys(ways, false);
            assert forall|i: int| 0 <= i < marks.len() implies own(#[trigger] marks[i]) by {
                assert(plain_column(ways[i].0));
            }
            assert(!marks.contains(hit()));
            assert forall|g: Ground, x: Record, y: Record|
                #![trigger (shape.also)(g, x), (shape.also)(g, y)]
                (shape.also)(g, x) && (forall|c: Text|
                    c != hit() ==> value_at(y, c) == #[trigger] value_at(x, c)) implies (shape.also)(g, y) by {
                lemma_still_present(present, x, y);
            }
            lemma_without_mark(input, main_plan, plans, shape, was, marks);
            assert(added(a.inc) =~= Seq::empty());
            assert(sets_in(s.cols, added(a.inc)) == s.cols);
            lemma_outlives(s, shape, a, ways, present, present);
            let mains = Seq::new(on_said.len(), |i: int| on_said[i].0);
            assert forall|i: int| 0 <= i < names.len() implies worth_there(plans, s.query, s.cols, #[trigger] mains[i], key_says(names[i])) by {
                assert(mains[i] == on_said[i].0);
                assert(names[i] == fields@[i]@);
            }
            assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies
                (p matches means::Plan::Filter { input: q, condition } && says(unmet.formal(), condition)
                    && pair_plan(*q, input, sub_plan, a, set_said, mains, true)) by {
                assert(says_plan(b_kept, p));
                let q = *p->Filter_input;
                assert(says_plan(j_pairs, q));
                let pairs = q->Join_on;
                assert forall|i: int| 0 <= i < pairs.len() implies says_term(mains[i].formal(), (#[trigger] pairs[i]).0)
                    && pairs[i].1 == means::Term::Field(keyed(i), None) by {
                    assert(mains[i] == on_said[i].0);
                    assert(says_term(on_said[i].1.formal(), pairs[i].1));
                }
            }
            lemma_not_joined(j, input, sub_plan, plans, s, shape, was, sub_shape, sub_may,
                under, source, names, include, a, set_said, mains, unmet);
            let stage = joined(source, under, names, a.by, include, 1, a.limit, false, true);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            assert forall|left: bool| !left implies flow.may() == #[trigger] behind(was, joined(source, under,
                names, a.by, include, most as nat, a.limit, left, true)) by {
                lemma_negated_alike(source, under, names, a.by, include, 1, most as nat, a.limit);
            }
        }
    }
}

verus! {

/// A negated join asks neither how many rows of a key are taken nor for a column.
proof fn lemma_negated_alike(
    source: May,
    under: Stage,
    fields: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    one: nat,
    other: nat,
    limit: nat,
)
    ensures
        joined(source, under, fields, names, include, one, limit, false, true) == joined(
            source,
            under,
            fields,
            names,
            include,
            other,
            limit,
            false,
            true,
        ),
{
    let a = joined(source, under, fields, names, include, one, limit, false, true);
    let b = joined(source, under, fields, names, include, other, limit, false, true);
    assert forall|g: Ground, before: Events, after: Events| #[trigger]
        a(g, before, after) == b(g, before, after) by {}
    assert(a =~= b);
}

/// Setting fields looks into no list function.
proof fn lemma_sets_in_elements(cols: Layout, to: Seq<(Text, bool)>)
    ensures
        sets_in(cols, to).elements == cols.elements,
{
    super::super::super::flow::fields_set::lemma_sets_in_keeps(cols, to);
}

/// The names once each are those that are written.
proof fn lemma_same_names(once: Seq<String>, written: Seq<String>)
    requires
        forall|name: Text| #[trigger] has_name(once, name) == has_name(written, name),
        forall|a: int, b: int|
            0 <= a < b < once.len() ==> (#[trigger] once[a])@ != (#[trigger] once[b])@,
    ensures
        texts_of(once).no_duplicates(),
        forall|n: Text| #[trigger] texts_of(written).contains(n) <==> texts_of(once).contains(n),
{
    let texts = texts_of(once);
    let include = texts_of(written);
    assert forall|i: int, j: int|
        0 <= i < texts.len() && 0 <= j < texts.len() && i != j implies texts[i] != texts[j] by {
        if i < j {
            assert(once[i]@ != once[j]@);
        } else {
            assert(once[j]@ != once[i]@);
        }
    }
    assert forall|n: Text| #[trigger] include.contains(n) <==> texts.contains(n) by {
        assert(has_name(once, n) == has_name(written, n));
        if include.contains(n) {
            let k = include.index_of(n);
            assert(written[k]@ == n);
        }
        if has_name(written, n) {
            let k = choose|k: int| 0 <= k < written.len() && (#[trigger] written[k])@ == n;
            assert(include[k] == n);
        }
        if texts.contains(n) {
            let k = texts.index_of(n);
            assert(once[k]@ == n);
        }
        if has_name(once, n) {
            let k = choose|k: int| 0 <= k < once.len() && (#[trigger] once[k])@ == n;
            assert(texts[k] == n);
        }
    }
}

} // verus!
/// Whether no name is empty.
#[verus_spec(r =>
    ensures
        r ==> forall|i: int| 0 <= i < names@.len() ==> (#[trigger] names@[i])@.len() > 0,
)]
pub(super) fn all_named(names: &[String]) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= names@.len(),
            forall|i: int| 0 <= i < next ==> (#[trigger] names@[i])@.len() > 0,
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        if names[next].as_str().unicode_len() == 0 {
            return false;
        }
        next += 1;
    }
    true
}

/// The column of the text of the key number `i`.
#[verus_spec(r =>
    ensures
        r@ == keyed(i as int),
)]
fn key_column(i: u32) -> String {
    let mut column = "$k".to_owned();
    proof! { reveal_strlit("$k"); }
    push_decimal(&mut column, i);
    proof! { assert(column@ =~= keyed(i as int)); }
    column
}
