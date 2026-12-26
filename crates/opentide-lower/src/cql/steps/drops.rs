//! What a stage takes away: fields of the query's, and columns of the module's own.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

use crate::esql::value::stored;
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;

#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::flow::drops::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::super::flow::maps::{lemma_drops, says_map};
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::{columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, each_by};
#[cfg(verus_keep_ghost)]
use super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
use super::super::{Flow, Lowerer};

#[verus_verify]
impl Lowerer<'_> {
    /// Takes some fields of the query's out of the rows, and some columns of the
    /// module's own, which no field and no order reads.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            forall|i: int| 0 <= i < fields@.len()
                ==> droppable(old(flow).cols.layout(), #[trigger] fields@[i]@),
            forall|i: int| 0 <= i < mine@.len() ==> own((#[trigger] mine@[i])@)
                && !of_the_event(mine@[i]@) && !columns(old(flow).cols.kept().1).contains(mine@[i]@),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), each_by(drops(texts_of(fields@)))),
            final(flow).cols.layout() == drop_all(old(flow).cols.layout(), texts_of(fields@)),
            final(flow).cols.kept().0
                == old(flow).cols.kept().0.difference(texts_of(fields@).to_set()),
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.kept().2 == old(flow).cols.kept().2,
    )]
    pub(in crate::cql) fn forget(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        fields: Vec<String>,
        mut mine: Vec<String>,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost more = mine@;
            let ghost to = texts_of(fields@);
        }
        let mut dropped: Vec<String> = Vec::with_capacity(fields.len());
        let mut next = 0;
        proof! {
            assert(to.take(0) =~= Seq::empty());
            assert(to.take(0).to_set() =~= Set::empty());
            assert(was.cols.kept().0.difference(Set::empty()) =~= was.cols.kept().0);
            assert(texts_of(dropped@) =~= dropped_columns(to.take(0)));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= fields@.len(),
                to == texts_of(fields@),
                mine@ == more,
                flow.plan == was.plan,
                flow.said == was.said,
                texts_of(dropped@) == dropped_columns(to.take(next as int)),
                flow.cols.layout() == drop_all(was.cols.layout(), to.take(next as int)),
                flow.cols.kept().0 == was.cols.kept().0.difference(to.take(next as int).to_set()),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
            decreases fields@.len() - next,
        ))]
        while next < fields.len() {
            proof! {
                let i = next as int;
                let (less, all) = (to.take(i), to.take(i + 1));
                assert(all.drop_last() =~= less);
                assert(all =~= less.push(fields@[i]@));
                assert forall|n: Text| #[trigger] all.to_set().contains(n)
                    == (less.to_set().contains(n) || n == fields@[i]@) by {
                    lemma_pushed(less, fields@[i]@, n);
                }
                assert(was.cols.kept().0.difference(all.to_set())
                    =~= was.cols.kept().0.difference(less.to_set()).remove(fields@[i]@));
                assert(dropped_columns(all) =~= dropped_columns(less).push(column_of(fields@[i]@)));
            }
            flow.cols.drop(&fields[next]);
            let column = stored(&fields[next]);
            proof_decl! { let ghost before = dropped@; }
            dropped.push(column);
            proof! { assert(texts_of(dropped@) =~= texts_of(before).push(column@)); }
            next += 1;
        }
        proof! { assert(to.take(next as int) =~= to); }
        proof_decl! { let ghost theirs = dropped@; }
        dropped.append(&mut mine);
        proof! {
            assert(texts_of(dropped@) =~= texts_of(theirs) + texts_of(more));
        }
        if dropped.is_empty() {
            proof! {
                lemma_drops_nothing(was.plan.formal(), self.plans(), was.shape(self.query@), was.said@, to);
                let made = flow::behind(was.said@, each_by(drops(to)));
                flow.said@ = made;
                assert(to =~= Seq::empty());
                assert(to.to_set() =~= Set::empty());
                assert(was.cols.kept().0.difference(Set::empty()) =~= was.cols.kept().0);
                assert(flow.shape(self.query@) == was.shape(self.query@));
            }
            return;
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost all = dropped@; }
        let node = input.without(dropped);
        flow.plan = self.placed(node, at);
        proof! {
            let made = flow::behind(was.said@, each_by(drops(to)));
            flow.said@ = made;
            let (plans, s) = (self.plans(), was.shape(self.query@));
            let gone = texts_of(all);
            assert forall|p: opentide_semantics::module::Plan| #[trigger]
                says_plan(node.formal(), p) implies says_map(p, input.formal(), Seq::empty(), None, gone) by {
                lemma_drops(node.formal(), input.formal(), all, p);
                assert(all.map_values(|n: String| n@) =~= gone);
            }
            assert forall|c: Text| #[trigger] gone.contains(c)
                == (dropped_columns(to).contains(c) || texts_of(more).contains(c)) by {
                lemma_joined(dropped_columns(to), texts_of(more), c);
            }
            let keys = columns(was.cols.kept().1);
            lemma_by_keys(was.cols.kept().1, false);
            assert forall|i: int| 0 <= i < keys.len() implies own(#[trigger] keys[i]) by {
                assert(keys[i] == was.cols.kept().1[i].0);
            }
            assert forall|i: int| 0 <= i < to.len() implies droppable(s.cols, #[trigger] to[i]) by {
                assert(to[i] == fields@[i]@);
            }
            let ours = texts_of(more);
            assert forall|i: int| 0 <= i < ours.len() implies own(#[trigger] ours[i])
                && !of_the_event(ours[i]) && !keys.contains(ours[i]) by {
                assert(ours[i] == more[i]@);
            }
            let also = flow.shape(self.query@).also;
            assert forall|g: crate::told::plans::Ground, row: Record, new: Record|
                #![trigger (s.also)(g, row), also(g, new)]
                (s.also)(g, row) && (forall|c: Text| #[trigger] value_at(new, c) == if gone.contains(c) {
                    Value::Missing
                } else {
                    value_at(row, c)
                }) implies also(g, new) by {
                lemma_still_there(was.cols.kept().0, to, texts_of(more), gone, row, new);
            }
            lemma_forget_flows(node.formal(), input.formal(), gone, plans, s, also, was.said@, keys, to, ours);
            lemma_as_flows(flow.plan.formal(), node.formal(), plans, flow.shape(self.query@), made);
        }
    }
}

verus! {

/// What one sequence behind another has.
proof fn lemma_joined<A>(a: Seq<A>, b: Seq<A>, x: A)
    ensures
        (a + b).contains(x) == (a.contains(x) || b.contains(x)),
{
    let all = a + b;
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert(all[i] == x);
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert(all[a.len() + i] == x);
    }
    if all.contains(x) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
        if i < a.len() {
            assert(a[i] == x);
        } else {
            assert(b[i - a.len()] == x);
        }
    }
}

/// The fields that every row had, but for those that went, are there still.
proof fn lemma_still_there(
    present: Set<Text>,
    fields: Seq<Text>,
    mine: Seq<Text>,
    gone: Seq<Text>,
    row: Record,
    new: Record,
)
    requires
        super::super::all_there(present, row),
        forall|c: Text| #[trigger]
            gone.contains(c) == (dropped_columns(fields).contains(c) || mine.contains(c)),
        forall|i: int| 0 <= i < mine.len() ==> own(#[trigger] mine[i]),
        forall|c: Text| #[trigger]
            value_at(new, c) == if gone.contains(c) {
                Value::Missing
            } else {
                value_at(row, c)
            },
    ensures
        super::super::all_there(present.difference(fields.to_set()), new),
{
    let left = present.difference(fields.to_set());
    assert forall|name: Text| #[trigger] left.contains(name) implies !(value_at(
        new,
        column_of(name),
    ) is Missing) by {
        let c = column_of(name);
        lemma_columns_apart(name, name);
        assert(present.contains(name) && !fields.contains(name));
        assert(!gone.contains(c)) by {
            if dropped_columns(fields).contains(c) {
                let i = choose|i: int|
                    0 <= i < dropped_columns(fields).len() && dropped_columns(fields)[i] == c;
                lemma_columns_apart(fields[i], name);
            }
            if mine.contains(c) {
                let i = choose|i: int| 0 <= i < mine.len() && mine[i] == c;
                assert(own(mine[i]));
            }
        }
    }
}

} // verus!
