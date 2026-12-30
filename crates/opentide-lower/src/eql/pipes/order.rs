//! The order that a `keep` of a pipe sorts by: the time and the field that breaks ties, from
//! the earliest, or the same turned for the latest.
use crate::eql::Context;
use crate::eql::nodes::{is_key, tie_column, time_column};
use crate::form::{Order, Value as _};
use crate::made::Reads as _;
use crate::made::nodes::{lemma_order, lemma_order_key, says_order};
use crate::made::says_term;
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

verus! {

/// A key of an order that goes one way by a column: the earliest first and what has no value
/// before the rest, or the reverse.
pub(in crate::eql) open(in crate::eql) spec fn by_toward(
    column: Text,
    latest: bool,
) -> means::OrderKey {
    means::OrderKey {
        by: means::Term::Field(column, None),
        dir: means::Choice::Set(
            if latest {
                Dir::Desc
            } else {
                Dir::Asc
            },
        ),
        missing: means::Choice::Set(
            if latest {
                Place::Last
            } else {
                Place::First
            },
        ),
    }
}

/// The time, and after it the column that breaks ties, both going one way.
pub(in crate::eql) open(in crate::eql) spec fn order_toward(
    context: Context<'_>,
    latest: bool,
) -> Seq<means::OrderKey> {
    match tie_column(context) {
        Some(column) => seq![by_toward(time_column(context), latest), by_toward(column, latest)],
        None => seq![by_toward(time_column(context), latest)],
    }
}

/// What is read of the order that is written is that.
pub(in crate::eql) proof fn lemma_order_toward(
    of: Order,
    context: Context<'_>,
    latest: bool,
    o: means::Choice<Seq<means::OrderKey>>,
)
    requires
        says_order(of.formal(), o),
        of.0@.len() == order_toward(context, latest).len(),
        forall|i: int|
            0 <= i < of.0@.len() ==> is_key(#[trigger] of.0@[i], order_toward(context, latest)[i]),
    ensures
        o == means::Choice::Set(order_toward(context, latest)),
{
    lemma_order(of, o);
    let keys = o->Set_0;
    let said = order_toward(context, latest);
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

} // verus!
