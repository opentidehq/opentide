//! What the nodes of an EQL sequence are written to say, and how the definition reads
//! them: the contracts of `sequence.rs` and `steps.rs` are in these words.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Context;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Order, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_order, lemma_order_key, says_order};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says_term};

verus! {

// The columns a request names.
/// The field of the time: the request's, or `@timestamp`.
pub open spec fn time_field(context: Context<'_>) -> Text {
    match context.timestamp {
        Some(name) => name@,
        None => "@timestamp"@,
    }
}

/// The column of the time.
pub open spec fn time_column(context: Context<'_>) -> Text {
    column_of(time_field(context))
}

/// The column of the field that breaks ties, where the request names one.
pub open spec fn tie_column(context: Context<'_>) -> Option<Text> {
    match context.tiebreaker {
        Some(name) => Some(doubled(name@)),
        None => None,
    }
}

// The order.
/// A key of an order that goes up by a column.
pub open spec fn up_by(column: Text, missing: Place) -> means::OrderKey {
    means::OrderKey {
        by: means::Term::Field(column, None),
        dir: means::Choice::Set(Dir::Asc),
        missing: means::Choice::Set(missing),
    }
}

/// The time going up, and after it the column that breaks ties, the events without that
/// column where `untied` says.
pub open spec fn order_said(context: Context<'_>, untied: Place) -> Seq<means::OrderKey> {
    match tie_column(context) {
        Some(column) => seq![up_by(time_column(context), Place::First), up_by(column, untied)],
        None => seq![up_by(time_column(context), Place::First)],
    }
}

/// What is read of the order that is written is that.
pub proof fn lemma_order_said(of: Order, context: Context<'_>, untied: Place, o: means::Choice<Seq<means::OrderKey>>)
    requires
        says_order(of.formal(), o),
        of.0@.len() == order_said(context, untied).len(),
        forall|i: int| 0 <= i < of.0@.len() ==> is_key(#[trigger] of.0@[i], order_said(context, untied)[i]),
    ensures
        o == means::Choice::Set(order_said(context, untied)),
{
    lemma_order(of, o);
    let keys = o->Set_0;
    let said = order_said(context, untied);
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] == said[i] by {
        let k = of.0@[i];
        assert(is_key(k, said[i]));
        lemma_order_key(k, keys[i]);
        let dir = said[i].dir->Set_0;
        let missing = said[i].missing->Set_0;
        dir.lemma_reads();
        missing.lemma_reads();
        assert(says_term(k.0.formal(), keys[i].by));
    }
    assert(keys =~= said);
}

/// Whether a key of a draft is written as this key of an order.
pub open spec fn is_key(k: (Term, Choice<Dir>, Choice<Place>), says: means::OrderKey) -> bool {
    &&& forall|x: means::Term| #[trigger] says_term(k.0.formal(), x) ==> x == says.by
    &&& says.dir matches means::Choice::Set(dir) && k.1.formal() == dir.formal()
    &&& says.missing matches means::Choice::Set(missing) && k.2.formal() == missing.formal()
}

} // verus!
