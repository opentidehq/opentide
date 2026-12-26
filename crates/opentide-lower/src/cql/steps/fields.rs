//! Setting several fields of each row, each from what the row held before.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::can_set;
#[cfg(verus_keep_ghost)]
use super::super::flow::fields::{fields_of, may_put, nth, put_says};
#[cfg(verus_keep_ghost)]
use super::super::flow::fields_set::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, each_by, holds_field, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
use super::super::{Columns, Flow, Lowerer};
use super::Field;
#[cfg(verus_keep_ghost)]
use super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::drops::lemma_columns_of_list;

verus! {

/// What each of several fields is given.
#[cfg(verus_keep_ghost)]
pub(in crate::cql) type EachSays = spec_fn(int) -> flow::Says;

/// What a stage makes of one event, which it says in full.
#[cfg(verus_keep_ghost)]
pub(in crate::cql) type Makes = spec_fn(Ground, Event) -> Event;

} // verus!
/// Whether each of some names can be set as a field, and there is one.
#[verus_spec(r =>
    ensures
        r ==> names@.len() > 0 && forall|i: int|
            0 <= i < names@.len() ==> can_set(cols.layout(), (#[trigger] names@[i])@),
)]
pub(in crate::cql) fn all_free(cols: &Columns, names: &[String]) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= names@.len(),
            forall|i: int| 0 <= i < next ==> can_set(cols.layout(), (#[trigger] names@[i])@),
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        let name = &names[next];
        proof! { lemma_columns_of_list(*cols, name@); }
        if name.is_empty() || cols.lists.contains(name) || cols.within(name) {
            return false;
        }
        next += 1;
    }
    !names.is_empty()
}

/// Whether each name is one that a stage here writes, none twice: no `@` name,
/// which is the event's own.
#[verus_spec()]
#[expect(
    clippy::chars_next_cmp,
    reason = "Verus knows chars().next() and not starts_with()"
)]
pub(in crate::cql) fn own_names_all(names: &[String]) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant next <= names@.len(),
        decreases names@.len() - next,
    ))]
    while next < names.len() {
        let name = names[next].as_str();
        if name.chars().next() == Some('@') {
            return false;
        }
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant before <= next < names@.len(),
            decreases next - before,
        ))]
        while before < next {
            if names[before].as_str() == name {
                return false;
            }
            before += 1;
        }
        next += 1;
    }
    true
}

#[verus_verify]
impl Lowerer<'_> {
    /// Sets several fields, each from what the row held before: `says` is what each
    /// one gets, and `to` the event that the stage makes of an event.
    #[verus_spec(
        with
            Ghost(says): Ghost<EachSays>,
            Ghost(to): Ghost<Makes>,
        requires
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            forall|k: int| 0 <= k < fields@.len() ==> {
                &&& can_set(old(flow).cols.layout(), (#[trigger] fields@[k]).name@)
                &&& worth_there(self.plans(), self.query@, old(flow).cols.layout(), fields@[k].value, says(k))
                &&& holds_field(self.plans(), self.query@, old(flow).cols.layout(), says(k), fields@[k].number)
            },
            writes(self.plans(), old(flow).shape(self.query@), fields_of(fields@), says, to),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(old(flow).may(), each_by(made_by(to))),
            final(flow).cols.layout() == sets_in(old(flow).cols.layout(), fields_of(fields@)),
    )]
    pub(in crate::cql) fn put_each(&self, flow: &mut Flow, at: ByteSpan, fields: Vec<Field>) {
        proof_decl! {
            let ghost was = *flow;
            let ghost all = fields@;
            let ghost values = each_of(says, all.len());
        }
        let own = Vec::new();
        proof! {
            let (query, names) = (self.query@, self.plans());
            let s = was.shape(query);
            assert(own@ =~= Seq::empty());
            assert(fields_of(all).len() == all.len());
            assert forall|k: int| 0 <= k < all.len() implies #[trigger] nth(values, k) =~= says(k) by {
                assert forall|q: super::super::meaning::Asked| #[trigger] nth(values, k)(q) == says(k)(q) by {}
            }
            lemma_sets_as(names, s, fields_of(all), says, to);
            assert(may_put(s, was.cols.kept(), all, own@)) by {
                assert forall|i: int| 0 <= i < all.len() implies can_set(s.cols, (#[trigger] all[i]).name@) by {}
            }
            assert(put_says(names, s, all, own@, values, made_by(to))) by {
                assert forall|q: super::super::meaning::Asked| (#[trigger] values(q)).len() == all.len() + own@.len() by {}
                assert forall|k: int| 0 <= k < all.len() implies worth_there(names, s.query, s.cols, (#[trigger] all[k]).value, nth(values, k)) by {
                    assert(nth(values, k) =~= says(k));
                }
                assert forall|k: int| 0 <= k < all.len() implies holds_field(names, s.query, s.cols, nth(values, k), (#[trigger] all[k]).number) by {
                    assert(nth(values, k) =~= says(k));
                }
            }
        }
        proof_with! { Ghost(values), Ghost(made_by(to)) }
        self.put(flow, at, fields, own);
        proof! {
            lemma_sets_in_keeps(was.cols.layout(), fields_of(all));
            lemma_behind_closed(was.may(), each_by(made_by(to)));
        }
    }
}
