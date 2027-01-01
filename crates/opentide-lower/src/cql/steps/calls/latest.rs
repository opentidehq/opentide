//! The aggregate of `selectLast()` of one field: the value of the latest event that has it,
//! by the time the event came with. Where an earlier stage set `@timestamp`, or the rows are
//! no longer the events, the step is not proved here ([`events_by_time`]).
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Order};
use crate::words::{Dir, Place};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_latest_said::{
    by_the_time, lemma_in_latest, lemma_says_latest, reads_the_time,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::says_latest;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, column_of, field, last_open};
use super::super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::super::{lemma_columns_of, lemma_no_list_is};

/// Whether the rows are still the events and no stage has set their `@timestamp`, so that the
/// order of the events is that of the times they came with.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> !cols.layout().made.contains(column_of("@timestamp"@))
            && !cols.layout().lists.contains(column_of("@timestamp"@)),
)]
pub(super) fn events_by_time(cols: &Columns) -> bool {
    proof! {
        lemma_columns_of(cols.made.of(), "@timestamp"@);
        reveal_strlit("@timestamp");
        reveal_with_fuel(last_open, 18);
        assert(last_open("@timestamp"@) == -1);
        assert(column_of("@timestamp"@) == "@timestamp"@);
        lemma_no_list_is(cols.lists.of(), "@timestamp"@);
    }
    !cols.changed && !cols.made.contains("@timestamp")
}

#[verus_verify]
impl Lowerer<'_> {
    /// The aggregate of `selectLast()` of one field, under the field's own name.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            of@.len() > 0,
            !s.cols.made.contains(column_of("@timestamp"@)),
            !s.cols.lists.contains(column_of("@timestamp"@)),
        ensures
            flow::folds::says_of(self.plans(), s, r.formal(), column_of(of@), says_latest(of@)),
            says_in(self.plans(), s, r.formal(), column_of(of@), says_latest(of@)),
    )]
    pub(super) fn latest_aggregate(&self, of: &str, cols: &Columns, at: ByteSpan) -> Aggregate {
        let column = stored(of);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
            let ghost says = |q: Asked| field(q, of@);
        }
        let (read, _) = self.field(of, cols, at);
        proof! {
            assert(flow::worth_there(names, query, cols_g, read, says));
        }
        proof_decl! { let ghost read_g = read; }
        let time = self.column_of_row("$time", at);
        proof_decl! { let ghost time_g = time; }
        let order = Order(vec![(time, Choice::of(Dir::Asc), Choice::of(Place::Last))]);
        proof_decl! { let ghost order_g = order; }
        let written = Choice::of(order);
        proof_decl! { let ghost written_g = written; }
        let aggregate = Aggregate::new(&column, Agg::Last(read, written));
        proof_decl! { let ghost made = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(at), self.s.via());
        proof! {
            assert(column@ == column_of(of@));
            assert(made == crate::made::nodes::aggregate_json(
                column@,
                Agg::Last(read_g, written_g),
            ));
            assert(by_the_time(order_g, time_g));
            assert(reads_the_time(time_g));
            lemma_says_latest(
                names,
                s,
                aggregate.formal(),
                column@,
                of@,
                read_g,
                time_g,
                order_g,
                written_g,
            );
            lemma_in_latest(
                names,
                s,
                aggregate.formal(),
                column@,
                of@,
                read_g,
                time_g,
                order_g,
                written_g,
            );
        }
        aggregate
    }
}
