//! What `selectFromMax()` and `selectFromMin()` may say, of all the columns of their row at
//! once: the values of one event, the last with the greatest number, or the least, of those
//! in the order the aggregates read them. "returns selected fields from that event"
//! (functions-selectfrommax), so a tie may not take one column from one event and the next
//! from another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Site, Table, is_order, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{all_rows, as_ordered, passing, times_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, keys};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{extreme_event, gives_one, picks, select_from};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked, Events, number_of, there};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked as AskedRow, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_latest::{
    by_rows, height, last_in_order, lemma_greatest, taken_row,
};
#[cfg(verus_keep_ghost)]
use super::sort_page::lemma_numbers;
#[cfg(verus_keep_ghost)]
use super::ways::number_key;
#[cfg(verus_keep_ghost)]
use super::{Shape, arranged, asked, events, fit, worth, worth_there};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Choice, Order as OrderWritten, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_aggregate_says, lemma_order, lemma_order_key, lemma_set,
    says_aggregate, says_order,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, put_in, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::{every, group_at, group_own, lemma_read_order, read_order};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};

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
    assert forall|k: int| 0 <= k < read.len() implies (picks(#[trigger] read[k], by, include, false)
        <==> there(number_of(read[k](by)))) by {}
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

// ---- The row that the aggregates take is the event taken of those read
/// The rows of an order that pass, in that order.
pub open spec fn those_that(order: Seq<int>, pass: spec_fn(int) -> bool) -> Seq<int>
    decreases order.len(),
{
    if order.len() == 0 {
        order
    } else if pass(order.last()) {
        those_that(order.drop_last(), pass).push(order.last())
    } else {
        those_that(order.drop_last(), pass)
    }
}

/// The row that a sort of the passing rows of an order ends with is the row of the event taken
/// of the events of all rows of the order.
pub proof fn lemma_taken_rows(
    order: Seq<int>,
    read: Events,
    by: Text,
    greatest: bool,
    by_order: Seq<opentide_semantics::keys::By>,
    table: Table,
    number: spec_fn(Record) -> Value,
    pass: spec_fn(int) -> bool,
)
    requires
        read.len() == order.len(),
        forall|k: int|
            0 <= k < order.len() ==> (#[trigger] pass(order[k]) <==> there(number_of(read[k](by)))),
        forall|i: int, j: int|
            #![trigger order[i], order[j]]
            0 <= i < order.len() && 0 <= j < order.len() && pass(order[i]) && pass(order[j]) ==> (
            by_rows(by_order, table, number)(order[i], order[j]) is After <==> height(
                number_of(read[i](by)),
                greatest,
            ) > height(number_of(read[j](by)), greatest)),
    ensures
        ({
            let p = taken_at(read, by, greatest);
            let some = those_that(order, pass);
            &&& p < 0 <==> some.len() == 0
            &&& p >= 0 ==> taken_row(by_order, table, some, number) == order[p]
        }),
    decreases order.len(),
{
    reveal_with_fuel(those_that, 2);
    reveal_with_fuel(taken_at, 2);
    if order.len() > 0 {
        let (less, shorter) = (order.drop_last(), read.drop_last());
        let n = order.len() - 1;
        assert forall|k: int| 0 <= k < less.len() implies #[trigger] less[k] == order[k]
            && shorter[k] == read[k] by {}
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] pass(less[k]) <==> there(
            number_of(shorter[k](by)),
        )) by {
            assert(less[k] == order[k]);
        }
        lemma_taken_rows(less, shorter, by, greatest, by_order, table, number, pass);
        lemma_taken_at(shorter, by, greatest);
        assert(pass(order[n]) <==> there(number_of(read[n](by))));
        assert(read.last() == read[n]);
        if pass(order.last()) {
            let before = those_that(less, pass);
            let all = before.push(order.last());
            let rowwise = by_rows(by_order, table, number);
            assert(all.drop_last() =~= before);
            reveal_with_fuel(opentide_semantics::function::sorted, 2);
            reveal_with_fuel(opentide_semantics::function::placed, 2);
            let s = opentide_semantics::function::sorted(before, rowwise);
            lemma_sorted_len(before, rowwise);
            let p = taken_at(shorter, by, greatest);
            if p >= 0 {
                assert(s.last() == order[p]);
                assert(shorter[p] == read[p]);
                assert(less[p] == order[p]);
                assert(pass(order[p]));
                assert(rowwise(order[p], order[n]) is After <==> height(
                    number_of(read[p](by)),
                    greatest,
                ) > height(number_of(read[n](by)), greatest));
            }
        }
    }
}

proof fn lemma_sorted_len<T>(s: Seq<T>, by: spec_fn(T, T) -> Order)
    ensures
        opentide_semantics::function::sorted(s, by).len() == s.len(),
    decreases s.len(),
{
    reveal_with_fuel(opentide_semantics::function::sorted, 2);
    if s.len() > 0 {
        lemma_sorted_len(s.drop_last(), by);
        lemma_placed_len(opentide_semantics::function::sorted(s.drop_last(), by), s.last(), by);
    }
}

proof fn lemma_placed_len<T>(s: Seq<T>, x: T, by: spec_fn(T, T) -> Order)
    ensures
        opentide_semantics::function::placed(s, x, by).len() == s.len() + 1,
    decreases s.len(),
{
    reveal_with_fuel(opentide_semantics::function::placed, 2);
    if s.len() > 0 && by(s.last(), x) is After {
        lemma_placed_len(s.drop_last(), x, by);
    }
}

} // verus!

verus! {

// ---- The aggregate as the module reads it
/// What a column of the row may say of the events read: the value that the event taken has
/// in its field.
pub open spec fn says_taken(by: Text, greatest: bool, f: Text) -> Said {
    |e: Env, read: Events, v: Value|
        {
            let p = taken_at(read, by, greatest);
            settled(v) && one_string(v) && v == if p < 0 {
                Value::Missing
            } else {
                read[p](f)
            }
        }
}

/// The order of one key that the aggregate takes its rows by: ascending for the greatest.
pub open spec fn by_the_number(order: OrderWritten, key: Term, greatest: bool) -> bool {
    &&& order.0@.len() == 1
    &&& order.0@[0].0 == key
    &&& order.0@[0].1.formal() == if greatest {
        Dir::Asc.formal()
    } else {
        Dir::Desc.formal()
    }
    &&& order.0@[0].2.formal() == Place::First.formal()
}

/// An aggregate of `last` that skips no missing value and reads the rows of a predicate.
pub open spec fn picked_json(
    base: formal::Json,
    column: Text,
    of: Term,
    written: Choice<OrderWritten>,
    meets: Predicate,
) -> bool {
    exists|mid: formal::Json|
        #![trigger put_in(mid, "where"@, meets.formal(), base)]
        put_in(
            aggregate_json(column, Agg::Last(of, written)),
            "skip_missing"@,
            formal::Json::Bool(false),
            mid,
        ) && put_in(mid, "where"@, meets.formal(), base)
}

/// What the aggregate is read as: its name, its word, the term it reads, the order and the
/// predicate.
#[verifier::spinoff_prover]
proof fn lemma_picked_aggregate(
    j: formal::Json,
    base: formal::Json,
    column: Text,
    of: Term,
    written: Choice<OrderWritten>,
    meets: Predicate,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(j, base),
        picked_json(base, column, of, written, meets),
    ensures
        a.name == column,
        a.agg is Last,
        !a.each,
        a.estimate is None,
        a.skip_missing == means::Choice::Set(false),
        a.of matches Some(x) && says_term(of.formal(), x),
        a.order matches Some(o) && says_order(written.formal(), o),
        a.condition matches Some(c) && says(meets.formal(), c),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("last");
    reveal_strlit("estimate");
    reveal_strlit("empty");
    reveal_strlit("skip_missing");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let agg = Agg::Last(of, written);
    let first = aggregate_json(column, agg);
    let head = seq![("name"@, formal::Json::Str(column)), ("agg"@, formal::Json::Str("last"@))];
    let all = head.push(("of"@, of.formal())).push(("order"@, written.formal()));
    assert(agg.says().1 =~= seq![("order"@, written.formal())]);
    assert(agg.reads() == Some(of));
    assert(first->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    let mid = choose|mid: formal::Json|
        #![trigger put_in(mid, "where"@, meets.formal(), base)]
        put_in(first, "skip_missing"@, formal::Json::Bool(false), mid) && put_in(
            mid,
            "where"@,
            meets.formal(),
            base,
        );
    let get = |k: Text| opentide_semantics::canonical::get(j, k);
    assert forall|k: Text|
        k != "at"@ && k != "via"@ && k != "written"@ implies #[trigger] opentide_semantics::canonical::get(
        j,
        k,
    ) == if k == "where"@ {
        Some(meets.formal())
    } else if k == "skip_missing"@ {
        Some(formal::Json::Bool(false))
    } else {
        opentide_semantics::canonical::get(first, k)
    } by {
        assert(opentide_semantics::canonical::get(j, k) == opentide_semantics::canonical::get(
            base,
            k,
        ));
    }
    lemma_aggregate_says(j, a);
    assert(opentide_semantics::canonical::get(j, "where"@) == Some(meets.formal()));
    assert(opentide_semantics::canonical::get(j, "skip_missing"@) == Some(
        formal::Json::Bool(false),
    ));
    assert(opentide_semantics::canonical::get(j, "elements"@) is None);
    assert(opentide_semantics::canonical::get(j, "estimate"@) is None);
    assert(opentide_semantics::canonical::get(j, "max"@) is None);
    assert(opentide_semantics::canonical::get(j, "empty"@) is None);
    assert(opentide_semantics::canonical::get(j, "order"@) == Some(written.formal()));
    assert(opentide_semantics::canonical::get(j, "agg"@) == Some(formal::Json::Str("last"@)));
    assert(opentide_semantics::canonical::get(j, "name"@) == Some(formal::Json::Str(column)));
    reveal(opentide_semantics::form::agg);
}


/// Every row number that passes stands once among those that pass, and no other.
proof fn lemma_as_ordered_those(order: Seq<int>, n: nat, pass: spec_fn(int) -> bool)
    requires
        forall|k: int| 0 <= k < order.len() ==> 0 <= #[trigger] order[k] < n,
    ensures
        as_ordered(order, those_that(every(n), pass)) == those_that(
            as_ordered(order, every(n)),
            pass,
        ),
    decreases order.len(),
{
    reveal_with_fuel(as_ordered, 2);
    reveal_with_fuel(those_that, 2);
    let some = those_that(every(n), pass);
    if order.len() > 0 {
        let (less, last) = (order.drop_last(), order.last());
        assert forall|k: int| 0 <= k < less.len() implies 0 <= #[trigger] less[k] < n by {
            assert(less[k] == order[k]);
        }
        lemma_as_ordered_those(less, n, pass);
        assert(0 <= order[order.len() - 1] < n);
        lemma_times_every(n, last);
        lemma_times_those(n, pass, last);
        let front = as_ordered(less, every(n));
        assert(as_ordered(order, every(n)) =~= front.push(last));
        assert(front.push(last).drop_last() =~= front);
        if pass(last) {
            assert(as_ordered(order, some) =~= as_ordered(less, some).push(last));
        } else {
            assert(as_ordered(order, some) =~= as_ordered(less, some));
        }
    }
}

proof fn lemma_times_every(n: nat, x: int)
    ensures
        times_in(every(n), x) == if 0 <= x < n {
            1nat
        } else {
            0nat
        },
    decreases n,
{
    reveal_with_fuel(times_in, 2);
    if n > 0 {
        lemma_times_every((n - 1) as nat, x);
        assert(every(n).drop_last() =~= every((n - 1) as nat));
        assert(every(n).last() == n - 1);
    }
}

proof fn lemma_times_those(n: nat, pass: spec_fn(int) -> bool, x: int)
    ensures
        times_in(those_that(every(n), pass), x) == if 0 <= x < n && pass(x) {
            1nat
        } else {
            0nat
        },
    decreases n,
{
    reveal_with_fuel(times_in, 2);
    reveal_with_fuel(those_that, 2);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_times_those(less, pass, x);
        assert(every(n).drop_last() =~= every(less));
        assert(every(n).last() == n - 1);
        let front = those_that(every(less), pass);
        if pass(n - 1) {
            assert(front.push(n - 1).drop_last() =~= front);
        }
    }
}

/// What stands among those that pass, passes and is a row number.
proof fn lemma_those_are(n: nat, pass: spec_fn(int) -> bool)
    ensures
        forall|k: int|
            #![trigger those_that(every(n), pass)[k]]
            0 <= k < those_that(every(n), pass).len() ==> 0 <= those_that(every(n), pass)[k] < n
                && pass(those_that(every(n), pass)[k]),
    decreases n,
{
    reveal_with_fuel(those_that, 2);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_those_are(less, pass);
        assert(every(n).drop_last() =~= every(less));
        assert(every(n).last() == n - 1);
        let front = those_that(every(less), pass);
        let all = those_that(every(n), pass);
        assert forall|k: int| #![trigger all[k]] 0 <= k < all.len() implies 0 <= all[k] < n
            && pass(all[k]) by {
            if k < front.len() {
                assert(all[k] == front[k]);
            }
        }
    }
}

/// A predicate that is true of the rows that pass, and of no other, keeps them.
proof fn lemma_kept(
    says: opentide_semantics::keys::Says,
    table: Table,
    n: nat,
    at: Scope,
    pass: spec_fn(int) -> bool,
)
    requires
        n <= table.len(),
        forall|here: Scope, i: int|
            #![trigger says(here), table[i]]
            0 <= i < table.len() && here.row == table[i].row ==> says(here) == Ok::<
                opentide_semantics::truth::Truth,
                opentide_semantics::env::Stop,
            >(
                if pass(i) {
                    opentide_semantics::truth::Truth::True
                } else {
                    opentide_semantics::truth::Truth::False
                },
            ),
    ensures
        passing(says, table, every(n), at) == Ok::<Seq<int>, opentide_semantics::env::Stop>(
            those_that(every(n), pass),
        ),
{
    let rows = every(n);
    let each = |k: int|
        match says(at.on(rows[k] as nat, table[rows[k]].row)) {
            Ok(opentide_semantics::truth::Truth::True) => Ok(seq![rows[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < n implies #[trigger] each(k) == Ok::<
        Seq<int>,
        opentide_semantics::env::Stop,
    >(
        if pass(k) {
            seq![k]
        } else {
            Seq::empty()
        },
    ) by {
        let here = at.on(rows[k] as nat, table[rows[k]].row);
        assert(rows[k] == k);
        assert(here.row == table[k].row);
        assert(says(here) is Ok);
    }
    lemma_each_kept(n, each, pass);
    assert(passing(says, table, rows, at) =~= opentide_semantics::env::each_row(n, each));
}

proof fn lemma_each_kept(
    n: nat,
    each: spec_fn(int) -> opentide_semantics::env::Fate<Seq<int>>,
    pass: spec_fn(int) -> bool,
)
    requires
        forall|k: int|
            0 <= k < n ==> #[trigger] each(k) == Ok::<Seq<int>, opentide_semantics::env::Stop>(
                if pass(k) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        opentide_semantics::env::each_row(n, each) == Ok::<
            Seq<int>,
            opentide_semantics::env::Stop,
        >(those_that(every(n), pass)),
    decreases n,
{
    reveal_with_fuel(opentide_semantics::env::each_row, 2);
    reveal_with_fuel(those_that, 2);
    if n == 0 {
        assert(those_that(every(n), pass) =~= Seq::empty());
    } else {
        let less = (n - 1) as nat;
        lemma_each_kept(less, each, pass);
        assert(every(n).drop_last() =~= every(less));
        assert(every(n).last() == n - 1);
        assert(each(n - 1) is Ok);
        let done = those_that(every(less), pass);
        assert(done + seq![n - 1] =~= done.push(n - 1));
        assert(done + Seq::<int>::empty() =~= done);
    }
}
} // verus!
