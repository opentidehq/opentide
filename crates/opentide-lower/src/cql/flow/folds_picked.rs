//! What `selectFromMax()` and `selectFromMin()` may say, of all the columns of their row at
//! once: the values of one event, the last with the greatest number, or the least, of those
//! in the order the aggregates read them. "returns selected fields from that event"
//! (functions-selectfrommax), so a tie may not take one column from one event and the next
//! from another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{extreme_event, gives_one, picks, select_from};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked, Events, number_of, there};
#[cfg(verus_keep_ghost)]
use super::folds_latest::height;

verus! {

/// The place of the event that is taken among those read: the last of those with the
/// greatest number, or the least; -1 where none has a number.
pub open spec fn taken_at(read: Events, by: Text, greatest: bool) -> int
    decreases read.len(),
{
    if read.len() == 0 {
        -1
    } else {
        let p = taken_at(read.drop_last(), by, greatest);
        let here = number_of(read.last()(by));
        if !there(here) {
            p
        } else if p < 0 || height(here, greatest) >= height(number_of(read[p](by)), greatest) {
            read.len() - 1
        } else {
            p
        }
    }
}

/// What the number of a value is has a place among the numbers.
proof fn lemma_number_keyed(v: Value)
    requires
        there(number_of(v)),
    ensures
        key(number_of(v)) is Number,
{
    reveal_with_fuel(opentide_semantics::value::one, 2);
    match opentide_semantics::value::one(v) {
        Value::Str(s) => {
            assert(opentide_semantics::text::read_number(s) matches Some(n) && (n is Int
                || n is Real));
        },
        _ => {},
    }
}

/// The event taken has a number, and no event has one further.
pub proof fn lemma_taken_at(read: Events, by: Text, greatest: bool)
    ensures
        ({
            let p = taken_at(read, by, greatest);
            &&& -1 <= p < read.len()
            &&& p < 0 <==> forall|j: int|
                0 <= j < read.len() ==> !there(number_of((#[trigger] read[j])(by)))
            &&& p >= 0 ==> there(number_of(read[p](by))) && forall|j: int|
                0 <= j < read.len() && there(number_of((#[trigger] read[j])(by))) ==> height(
                    number_of(read[j](by)),
                    greatest,
                ) <= height(number_of(read[p](by)), greatest)
        }),
    decreases read.len(),
{
    if read.len() > 0 {
        let less = read.drop_last();
        lemma_taken_at(less, by, greatest);
        assert forall|j: int| 0 <= j < less.len() implies #[trigger] less[j] == read[j] by {}
        let p = taken_at(less, by, greatest);
        assert(read.last() == read[read.len() - 1]);
        if p >= 0 {
            assert(less[p] == read[p]);
        }
        let q = taken_at(read, by, greatest);
        if q < 0 {
            assert forall|j: int| 0 <= j < read.len() implies !there(
                number_of((#[trigger] read[j])(by)),
            ) by {
                if j < less.len() {
                    assert(less[j] == read[j]);
                }
            }
        } else {
            assert forall|j: int|
                0 <= j < read.len() && there(number_of((#[trigger] read[j])(by))) implies height(
                number_of(read[j](by)),
                greatest,
            ) <= height(number_of(read[q](by)), greatest) by {
                if j < less.len() {
                    assert(less[j] == read[j]);
                }
            }
        }
    }
}

/// A row of the values of the event taken is a row of `selectFromMax()`, or of
/// `selectFromMin()`, over the events read.
pub proof fn lemma_taken_selected(
    q: Asked,
    read: Events,
    by: Text,
    include: Seq<Text>,
    greatest: bool,
    after: Events,
)
    requires
        include.len() > 0,
        read.len() > 0,
        after.len() == 1,
        ({
            let p = taken_at(read, by, greatest);
            forall|n: Text| #[trigger]
                after[0](n) == if p >= 0 && include.contains(n) {
                    read[p](n)
                } else {
                    Value::Missing
                }
        }),
    ensures
        select_from(q, read, by, include, greatest, after),
{
    let p = taken_at(read, by, greatest);
    lemma_taken_at(read, by, greatest);
    assert forall|k: int| 0 <= k < read.len() implies (picks(
        #[trigger] read[k],
        by,
        include,
        false,
    ) <==> there(number_of(read[k](by)))) by {}
    if p < 0 {
        assert forall|k: int| 0 <= k < read.len() implies !picks(
            #[trigger] read[k],
            by,
            include,
            false,
        ) by {
            assert(!there(number_of(read[k](by))));
        }
        assert forall|n: Text| !there(#[trigger] after[0](n)) by {}
        assert(gives_one(q, read, by, Value::Missing, after));
    } else {
        assert(picks(read[p], by, include, false));
        lemma_number_keyed(read[p](by));
        assert forall|j: int|
            0 <= j < read.len() && picks(#[trigger] read[j], by, include, false) implies keys(
            key(number_of(read[j](by))),
            key(number_of(read[p](by))),
        ) != if greatest {
            Order::After
        } else {
            Order::Before
        } by {
            lemma_number_keyed(read[j](by));
            reveal_with_fuel(keys, 2);
            assert(height(number_of(read[j](by)), greatest) <= height(
                number_of(read[p](by)),
                greatest,
            ));
        }
        assert(extreme_event(read, by, include, false, greatest, p));
    }
    assert(super::super::stages::aggregates::selected(
        q,
        read,
        by,
        include,
        false,
        greatest,
        after,
    ));
}

} // verus!
