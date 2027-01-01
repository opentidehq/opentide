//! A box as a step: one node that nothing computes, on top of the plan there is.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over, own, value_at};
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
use crate::words::BoxRows;

#[cfg(verus_keep_ghost)]
use super::super::flow::boxes::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::boxes_said::{lemma_named_written, lemma_unnamed_written};
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::{can_set, lemma_columns_apart};
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::{columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, Shape, a_row, answers_rows, fit};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::boxes::left_open;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::calls::writable;
use super::super::{Columns, Event, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::{all_there, shape_of};
#[cfg(verus_keep_ghost)]
use super::chain::between;

verus! {

/// The columns left behind a box that may write any column, the rows no longer those of
/// the search.
pub open spec fn after_any(cols: Layout) -> Layout {
    Layout {
        changed: true,
        event: if cols.event is Row {
            super::super::meaning::Event::Lost
        } else {
            cols.event
        },
        ..unknown_of(cols)
    }
}

/// A name that can be written is one that a field can be set under.
pub proof fn lemma_writable_set(cols: Layout, name: Text)
    requires
        writable(cols, name),
    ensures
        can_set(cols, name),
{
}

/// Some names as the meaning writes them.
pub open spec fn names_in(of: Seq<String>) -> Seq<Text> {
    of.map_values(|n: String| n@)
}

/// The fields that a box which names these may write; any where it names none.
pub open spec fn fields_in(sets: Option<Vec<String>>) -> Option<Set<Text>> {
    match sets {
        Some(names) => Some(names_in(names@).to_set()),
        None => None,
    }
}

/// A row that a box answers for is one of the flow behind it.
proof fn lemma_row_answered(
    g: Ground,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    s: Shape,
    t: Shape,
    fields: Option<Seq<Text>>,
    row: Record,
    v: Value,
)
    requires
        forall|name: Text| #[trigger]
            cols.lists.contains(column_of(name)) ==> name.len() > 0 && name.last() == ']',
        fit(g, s, row),
        answers_rows(v),
        s.query == query,
        s.cols == cols,
        t.query == query,
        forall|r: Record| #[trigger] (s.also)(g, r) == all_there(present, r),
        fields matches Some(of) ==> {
            &&& forall|i: int| 0 <= i < of.len() ==> can_set(cols, #[trigger] of[i])
            &&& t.cols == sets_in(cols, unnumbered(of))
            &&& forall|r: Record| #[trigger]
                (t.also)(g, r) == all_there(present.difference(of.to_set()), r)
        },
        fields is None ==> t.cols == unknown_of(cols) && forall|r: Record| #[trigger]
            (t.also)(g, r),
    ensures
        answered_as(
            g,
            s,
            t,
            match fields {
                Some(of) => Some(of.to_set()),
                None => None,
            },
            v,
            row,
            over(
                row,
                opentide_semantics::meaning::added(
                    v,
                    match fields {
                        Some(of) => Some(stored_as(of)),
                        None => None,
                    },
                ),
            ),
        ),
{
    assert((s.also)(g, row));
    match fields {
        Some(of) => {
            let new = over(row, opentide_semantics::meaning::added(v, Some(stored_as(of))));
            lemma_answered_row(g, query, cols, row, v, of);
            lemma_named_written(g, query, cols, t.cols, row, v, of);
            assert forall|name: Text| #[trigger]
                present.difference(of.to_set()).contains(name) implies !(value_at(
                new,
                column_of(name),
            ) is Missing) by {
                assert(present.contains(name));
                assert(!stored_as(of).contains(column_of(name))) by {
                    if stored_as(of).contains(column_of(name)) {
                        let i = choose|i: int|
                            0 <= i < of.len() && stored_as(of)[i] == column_of(name);
                        lemma_columns_apart(of[i], name);
                        assert(of.contains(name));
                    }
                }
            }
        },
        None => {
            lemma_answered_any(g, query, cols, row, v);
            lemma_unnamed_written(g, query, cols, t.cols, row, v);
        },
    }
}

} // verus!
#[verus_verify]
impl<'q> Lowerer<'q> {
    /// The text of a stage.
    #[verus_verify(external_body)]
    fn stage_text(&self, at: ByteSpan) -> &'q str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    /// A stage of which only the text is known: what LogScale answers for it is behind it.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            old(flow).cols.layout().elements == Map::<Seq<char>, Seq<char>>::empty(),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), left_open(name@, BoxRows::Any, None)),
            final(flow).cols.layout() == after_any(old(flow).cols.layout()),
            final(flow).cols.kept() == (Set::<Seq<char>>::empty(), Seq::<flow::ways::Way>::empty(), false),
            final(flow).aggregated == old(flow).aggregated,
    )]
    pub(in crate::cql) fn opaque(&self, flow: &mut Flow, at: ByteSpan, name: &str, why: Why) {
        let text = self.stage_text(at);
        let of = Boxed::new(name, why, vec![Argument::Of(Term::text(text))]);
        proof! { lemma_a_text(self.plans(), of.args@, text@); }
        self.boxed_step(flow, at, of, BoxRows::Any);
    }

    /// A stage that is a box which answers all at once.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            rows == BoxRows::Any,
            never_stop(self.plans(), of.args@),
            old(flow).cols.layout().elements == Map::<Seq<char>, Seq<char>>::empty(),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), left_open(of.name@, BoxRows::Any, None)),
            final(flow).cols.layout() == after_any(old(flow).cols.layout()),
            final(flow).cols.kept() == (Set::<Seq<char>>::empty(), Seq::<flow::ways::Way>::empty(), false),
            final(flow).aggregated == old(flow).aggregated,
    )]
    pub(in crate::cql) fn boxed_step(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        of: Boxed,
        rows: BoxRows,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost boxed = of;
        }
        self.all_read(&flow.cols);
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input; }
        let inputs = vec![input];
        proof! { assert(inputs@ =~= seq![under]); }
        let node = Plan::boxed(of, inputs, rows);
        flow.plan = self.plan_placed(node, at);
        flow.cols.unknown();
        flow.cols.unsorted();
        flow.cols.changed = true;
        if matches!(flow.cols.event, Event::Row) {
            flow.cols.event = Event::Lost;
        }
        proof! {
            let (query, names) = (self.query@, self.plans());
            assert(flow.cols.layout() == after_any(was.cols.layout()));
            let (s, t) = (was.shape(query), flow.shape(query));
            lemma_written_box(node.formal(), node.formal(), boxed, under, rows, None);
            lemma_no_keys();
            assert forall|g: Ground, row: Record| a_row(row) implies #[trigger] fit(g, t, row) by {
                lemma_fields_alone(g, query, t.cols, row);
                assert(all_there(Set::empty(), row));
            }
            assert forall|name: Text| #[trigger]
                t.cols.lists.contains(column_of(name)) implies name.len() > 0 && name.last()
                == ']' by {
                super::super::lemma_no_field_of_a_list(flow.cols, name);
            }
            lemma_box_any(node.formal(), under.formal(), names, boxed, s, t, was.said@);
            let made = flow::behind(was.said@, left_open(boxed.name@, BoxRows::Any, None));
            flow.said@ = made;
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, made);
        }
    }

    /// A stage that is a box of a call: what it leaves open is what `shape` says of
    /// the function, or anything where it would write a part of an array.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            old(flow).cols.layout().elements == Map::<Seq<char>, Seq<char>>::empty(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(flow).told(final(self).query@, final(self).plans()),
            exists|name: Text, rows: BoxRows, fields: Option<Set<Text>>|
                final(flow).may() == flow::behind(old(flow).may(), #[trigger] left_open(name, rows, fields)),
            final(flow).cols.layout().elements == Map::<Seq<char>, Seq<char>>::empty(),
            between(*old(flow), *final(flow)),
    )]
    pub(in crate::cql) fn box_call(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let of = self.signed(call, &flow.cols);
        proof_decl! { let ghost named = of.name@; }
        let (rows, sets) = self.shaped(call);
        let aggregates = aggregate_call(call);
        let can = match &sets {
            Some(names) => all_settable(&flow.cols, names),
            None => true,
        };
        if matches!(rows, BoxRows::Any) || !can {
            self.boxed_step(flow, at, of, BoxRows::Any);
            proof! { assert(flow.may() == flow::behind(old(flow).may(), left_open(named, BoxRows::Any, None))); }
        } else {
            proof_decl! { let ghost fields = fields_in(sets); }
            self.row_box(flow, at, of, rows, sets);
            proof! { assert(flow.may() == flow::behind(old(flow).may(), left_open(named, rows, fields))); }
        }
        if aggregates {
            flow.aggregated = true;
        }
    }

    /// A stage that is a box which answers row by row.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            !(rows is Any),
            never_stop(self.plans(), of.args@),
            old(flow).cols.layout().elements == Map::<Seq<char>, Seq<char>>::empty(),
            sets matches Some(names) ==> forall|i: int|
                0 <= i < names@.len() ==> can_set(old(flow).cols.layout(), (#[trigger] names@[i])@),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), left_open(of.name@, rows, fields_in(sets))),
            final(flow).cols.layout().elements == Map::<Seq<char>, Seq<char>>::empty(),
            final(flow).aggregated == old(flow).aggregated,
            between(*old(flow), *final(flow)),
    )]
    fn row_box(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        of: Boxed,
        rows: BoxRows,
        sets: Option<Vec<String>>,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost boxed = of;
            let ghost named = sets;
            let ghost fields: Option<Seq<Text>> = match named {
                Some(names) => Some(names_in(names@)),
                None => None,
            };
        }
        let sets_to = match sets {
            None => {
                flow.cols.unknown();
                None
            }
            Some(names) => Some(self.written_by(flow, names)),
        };
        proof_decl! { let ghost written = sets_to; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input; }
        let inputs = vec![input];
        proof! { assert(inputs@ =~= seq![under]); }
        let mut node = Plan::boxed(of, inputs, rows);
        proof_decl! { let ghost bare = node; }
        if let Some(columns) = sets_to {
            node = node.sets(columns);
        }
        flow.plan = self.plan_placed(node, at);
        proof! {
            let (query, names) = (self.query@, self.plans());
            let (s, t) = (was.shape(query), flow.shape(query));
            if let Some(of) = fields {
                lemma_set_all(was.cols.layout(), of);
            }
            let said = texts(
                match written {
                    Some(c) => Some(c@),
                    None => None,
                },
            );
            let open = match fields {
                Some(of) => Some(of.to_set()),
                None => None,
            };
            let under_sets = match fields {
                Some(of) => Some(stored_as(of)),
                None => None,
            };
            assert(open == fields_in(named));
            assert(said =~= under_sets) by {
                if let Some(c) = written {
                    assert(names_in(c@) =~= stored_as(fields->0));
                }
            }
            let written = match written {
                Some(c) => Some(c@),
                None => None,
            };
            lemma_written_box(node.formal(), bare.formal(), boxed, under, rows, written);
            lemma_by_keys(was.cols.kept().1, false);
            let keys = columns(was.cols.kept().1);
            assert forall|i: int| 0 <= i < keys.len() implies own(#[trigger] keys[i]) by {
                assert(own(was.cols.kept().1[i].0));
            }
            assert forall|name: Text| #[trigger]
                was.cols.layout().lists.contains(column_of(name)) implies name.len() > 0
                && name.last() == ']' by {
                super::super::lemma_no_field_of_a_list(was.cols, name);
            }
            assert forall|g: Ground, row: Record, v: Value|
                fit(g, s, row) && answers_rows(v) implies #[trigger] answered_as(
                g,
                s,
                t,
                open,
                v,
                row,
                over(row, opentide_semantics::meaning::added(v, under_sets)),
            ) by {
                lemma_row_answered(g, query, was.cols.layout(), was.cols.kept().0, s, t, fields, row, v);
            }
            lemma_box_rows(
                node.formal(),
                under.formal(),
                names,
                boxed,
                rows,
                under_sets,
                open,
                s,
                t,
                was.said@,
                keys,
            );
            let made = flow::behind(was.said@, left_open(boxed.name@, rows, open));
            flow.said@ = made;
            lemma_as_flows(flow.plan.formal(), node.formal(), names, t, made);
        }
    }

    /// The columns of fields that a box writes, each noted as written.
    #[verus_spec(r =>
        requires
            forall|i: int|
                0 <= i < names@.len() ==> can_set(old(flow).cols.layout(), (#[trigger] names@[i])@),
        ensures
            r@.len() == names@.len(),
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == column_of(names@[i]@),
            final(flow).plan == old(flow).plan,
            final(flow).said == old(flow).said,
            final(flow).aggregated == old(flow).aggregated,
            final(flow).cols.layout() == sets_in(old(flow).cols.layout(), unnumbered(names_in(names@))),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.kept().2 == old(flow).cols.kept().2,
            final(flow).cols.kept().0 == old(flow).cols.kept().0.difference(names_in(names@).to_set()),
    )]
    fn written_by(&self, flow: &mut Flow, names: Vec<String>) -> Vec<String> {
        proof_decl! {
            let ghost was = *flow;
            let ghost all = names@;
            let ghost fields = names_in(all);
        }
        let mut columns: Vec<String> = Vec::with_capacity(names.len());
        proof! {
            assert(fields.take(0) =~= Seq::empty());
            assert(unnumbered(fields.take(0)) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == all,
                fields == names_in(all),
                flow.plan == was.plan,
                flow.said == was.said,
                flow.aggregated == was.aggregated,
                columns@.len() == it.index@,
                forall|i: int| 0 <= i < columns@.len() ==> (#[trigger] columns@[i])@ == column_of(all[i]@),
                flow.cols.layout() == sets_in(was.cols.layout(), unnumbered(fields.take(it.index@ as int))),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
                forall|n: Text| #[trigger]
                    flow.cols.kept().0.contains(n) <==> was.cols.kept().0.contains(n)
                        && !fields.take(it.index@ as int).contains(n),
        ))]
        for name in names {
            proof! {
                let i = it.index@ as int;
                assert(fields.take(i + 1) =~= fields.take(i).push(all[i]@));
                assert(unnumbered(fields.take(i + 1)).drop_last() =~= unnumbered(fields.take(i)));
                assert(unnumbered(fields.take(i + 1)).last() == (all[i]@, false));
                assert forall|n: Text| #[trigger] fields.take(i + 1).contains(n) <==> fields.take(
                    i,
                ).contains(n) || n == all[i]@ by {
                    let (less, more) = (fields.take(i), fields.take(i + 1));
                    if less.contains(n) {
                        let k = choose|k: int| 0 <= k < less.len() && less[k] == n;
                        assert(more[k] == n);
                    }
                    assert(more[i] == all[i]@);
                }
            }
            flow.cols.set(&name, false);
            columns.push(stored(&name));
        }
        proof! {
            assert(fields.take(all.len() as int) =~= fields);
            assert(flow.cols.kept().0 =~= was.cols.kept().0.difference(fields.to_set()));
        }
        columns
    }

    /// What is known of a call that is not lowered. Another proof is to say that
    /// none of its arguments stops.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            never_stop(old(self).plans(), r.args@),
    )]
    fn signed(&mut self, call: &Call, cols: &Columns) -> Boxed {
        self.signature_box(call, Why::Unsupported, cols)
    }

    /// What is known of the rows of a function's box, and the fields it may write.
    #[verus_verify(external_body)]
    fn shaped(&self, call: &Call) -> (BoxRows, Option<Vec<String>>) {
        self.shape(call)
    }
}

/// Whether a function aggregates.
#[verus_verify(external_body)]
fn aggregate_call(call: &Call) -> bool {
    call.function().is_some_and(|f| f.aggregate)
}

/// Whether a field can be written: it is no part of an array that is one column.
#[verus_spec(r =>
    ensures
        r == writable(cols.layout(), name@),
        r ==> can_set(cols.layout(), name@),
)]
pub(super) fn settable(cols: &Columns, name: &str) -> bool {
    let r = cols.free(name);
    proof! {
        if r {
            lemma_writable_set(cols.layout(), name@);
        }
    }
    r
}

#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> forall|i: int| 0 <= i < names@.len() ==> can_set(cols.layout(), (#[trigger] names@[i])@),
)]
fn all_settable(cols: &Columns, names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> can_set(cols.layout(), (#[trigger] names@[k])@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if !settable(cols, names[i].as_str()) {
            return false;
        }
        i += 1;
    }
    true
}
