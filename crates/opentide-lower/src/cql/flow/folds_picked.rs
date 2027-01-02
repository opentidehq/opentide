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
use opentide_semantics::keys::{as_ordered, passing, places, times_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, keys};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked as AskedRow, Layout, column_of, field, list_of};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{extreme_event, gives_one, picks, select_from};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::plain_in;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::plain;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked, Events, number_of, there};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_extreme::lemma_number_key_shape;
#[cfg(verus_keep_ghost)]
use super::folds_latest::{
    by_rows, height, last_in_order, lemma_greatest, lemma_picked_rows, taken_row,
};
#[cfg(verus_keep_ghost)]
use super::folds_latest_said::lemma_says_there;
#[cfg(verus_keep_ghost)]
use super::sort_page::lemma_numbers;
#[cfg(verus_keep_ghost)]
use super::sort_reads::reads_as;
#[cfg(verus_keep_ghost)]
use super::ways::number_key;
#[cfg(verus_keep_ghost)]
use super::{Shape, arranged, asked, event_of, events, fit, worth, worth_there};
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
            settled(v) && one_string(v) && (plain_in(read, by) ==> v == if p < 0 {
                Value::Missing
            } else {
                read[p](f)
            })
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
        k != "at"@ && k != "via"@ && k
            != "written"@ implies #[trigger] opentide_semantics::canonical::get(j, k) == if k
        == "where"@ {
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
        assert forall|k: int| #![trigger all[k]] 0 <= k < all.len() implies 0 <= all[k] < n && pass(
            all[k],
        ) by {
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
        opentide_semantics::env::each_row(n, each) == Ok::<Seq<int>, opentide_semantics::env::Stop>(
            those_that(every(n), pass),
        ),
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

/// What a term of the aggregate and its predicate say, of the terms that the module makes:
/// the column `f`, the number of the column `by` that it is sorted by, and that there is one.
pub open spec fn made_for(
    names: Names,
    s: Shape,
    of: Term,
    key_term: Term,
    meets: Predicate,
    by: Text,
    f: Text,
) -> bool {
    &&& f.len() > 0
    &&& by.len() > 0
    &&& worth_there(names, s.query, s.cols, of, |q: AskedRow| field(q, f))
    &&& reads_as(
        names,
        s.query,
        s.cols,
        key_term,
        |q: AskedRow| field(q, by),
        |e: Env, v: Value| number_key(v),
    )
    &&& forall|p: means::Predicate| #[trigger]
        says(meets.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
            key_term.formal(),
            x,
        ) && empty == means::Choice::Set(false))
}

/// What a row has in a column.
pub open spec fn field_at(g: Ground, s: Shape, f: Text) -> spec_fn(Record) -> Value {
    |row: Record| field(asked(g, s.query, s.cols, row), f)
}

/// The number that a row is sorted by.
pub open spec fn number_at(g: Ground, s: Shape, by: Text) -> spec_fn(Record) -> Value {
    |row: Record| number_key(field(asked(g, s.query, s.cols, row), by))
}

/// Whether a row of the table has such a number.
pub open spec fn numbered(table: Table, g: Ground, s: Shape, by: Text) -> spec_fn(int) -> bool {
    |i: int| !(number_at(g, s, by)(table[i].row) is Missing)
}

/// The predicate of the aggregate is true of a row that has a number to be sorted by.
#[verifier::spinoff_prover]
proof fn lemma_picked_kept(
    names: Names,
    s: Shape,
    key_term: Term,
    meets: Predicate,
    by: Text,
    w: World,
    c: means::Predicate,
    here: Scope,
)
    requires
        has_plans(w, names),
        says(meets.formal(), c),
        forall|p: means::Predicate| #[trigger]
            says(meets.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                key_term.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        reads_as(
            names,
            s.query,
            s.cols,
            key_term,
            |q: AskedRow| field(q, by),
            |e: Env, v: Value| number_key(v),
        ),
        crate::cql::flow::sound(ground(w), s.query, s.cols, here.row),
    ensures
        opentide_semantics::meaning::says(w, Some(c)) matches Some(kept) && kept(here) == Ok::<
            opentide_semantics::truth::Truth,
            opentide_semantics::env::Stop,
        >(
            if number_at(ground(w), s, by)(here.row) is Missing {
                opentide_semantics::truth::Truth::False
            } else {
                opentide_semantics::truth::Truth::True
            },
        ),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    hide(has_plans);
    let number = number_at(ground(w), s, by);
    let x = c->Present_0;
    assert(says_term(key_term.formal(), x));
    assert(worth(w, key_term, here, number(here.row)));
    assert(crate::told::gives(w, x, here, number(here.row)));
    assert(opentide_semantics::meaning::term(w, x, here) == Ok::<
        Value,
        opentide_semantics::env::Stop,
    >(number(here.row))) by {
        reveal(crate::told::gives);
        assert(crate::told::alike(here, here));
    }
    lemma_number_key_shape(field(asked(ground(w), s.query, s.cols, here.row), by));
    reveal_with_fuel(opentide_semantics::meaning::says, 3);
    reveal_with_fuel(opentide_semantics::meaning::pred, 3);
}

/// The aggregate as it is read is `last` of its field in the order of the number, of the rows
/// that have one.
#[verifier::spinoff_prover]
proof fn lemma_picked_made(
    names: Names,
    s: Shape,
    j: formal::Json,
    base: formal::Json,
    column: Text,
    f: Text,
    by: Text,
    of: Term,
    key_term: Term,
    keys_written: OrderWritten,
    written: Choice<OrderWritten>,
    meets: Predicate,
    greatest: bool,
    w: World,
    a: means::Aggregate,
    table: Table,
    at: Scope,
)
    requires
        dressed(j, base),
        picked_json(base, column, of, written, meets),
        written.formal() == keys_written.formal(),
        by_the_number(keys_written, key_term, greatest),
        made_for(names, s, of, key_term, meets, by, f),
        has_plans(w, names),
        says_aggregate(j, a),
        forall|i: int| 0 <= i < table.len() ==> fit(ground(w), s, (#[trigger] table[i]).row),
    ensures
        a.name == column,
        a.estimate is None,
        ({
            let g0 = ground(w);
            let made = opentide_semantics::meaning::agg(w, a);
            &&& made.agg == a
            &&& last_in_order(w.env, made, table, field_at(g0, s, f), number_at(g0, s, by))
            &&& !opentide_semantics::env::taken(w.env, made.agg.skip_missing)
            &&& made.order matches Some(o) && o.len() == 1 && (o[0].dir is Asc <==> greatest)
                && o[0].missing is First
            &&& opentide_semantics::aggregate::rows_in(
                made,
                table,
                every(table.len()),
                opentide_semantics::aggregate::own_scope(a, group_own(at)),
            ) == Ok::<Seq<int>, opentide_semantics::env::Stop>(
                those_that(every(table.len()), numbered(table, g0, s, by)),
            )
        }),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    hide(has_plans);
    let g0 = ground(w);
    let n = table.len();
    lemma_picked_aggregate(j, base, column, of, written, meets, a);
    reveal_with_fuel(opentide_semantics::meaning::agg, 3);
    reveal_with_fuel(opentide_semantics::meaning::ordering, 3);
    reveal_with_fuel(opentide_semantics::meaning::by, 3);
    let made = opentide_semantics::meaning::agg(w, a);
    assert(made.agg == a);
    let order_said = a.order->Some_0;
    lemma_order(keys_written, order_said);
    let said = order_said->Set_0;
    lemma_order_key(keys_written.0@[0], said[0]);
    if greatest {
        lemma_set::<Dir>(Dir::Asc, said[0].dir);
    } else {
        lemma_set::<Dir>(Dir::Desc, said[0].dir);
    }
    lemma_set::<Place>(Place::First, said[0].missing);
    let by_order = made.order->Some_0;
    assert(made.order == Some(opentide_semantics::meaning::by(w, said)));
    assert(said.len() == 1);
    assert(by_order.len() == 1);
    assert(by_order[0].dir is Asc <==> greatest);
    assert(by_order[0].missing is First);

    let value = field_at(g0, s, f);
    let number = number_at(g0, s, by);
    let pass = numbered(table, g0, s, by);
    assert forall|i: int| 0 <= i < n implies crate::cql::flow::sound(
        g0,
        s.query,
        s.cols,
        (#[trigger] table[i]).row,
    ) by {
        assert(fit(g0, s, table[i].row));
        reveal(crate::cql::flow::sound);
    }
    let x = a.of->Some_0;
    assert forall|here: Scope, i: int|
        #![trigger (made.of->Some_0)(here), table[i]]
        0 <= i < n && here.row == table[i].row implies (made.of->Some_0)(here) == Ok::<
        Value,
        opentide_semantics::env::Stop,
    >(value(table[i].row)) by {
        assert(crate::cql::flow::sound(g0, s.query, s.cols, table[i].row));
        assert(crate::cql::flow::sound(g0, s.query, s.cols, here.row));
        lemma_says_there(names, s, of, |q: AskedRow| field(q, f), w, here);
        assert(crate::told::gives(w, x, here, value(here.row)));
        reveal(crate::told::gives);
        assert(crate::told::alike(here, here));
    }
    let y = said[0].by;
    assert forall|here: Scope|
        #![trigger crate::cql::flow::sound(g0, s.query, s.cols, here.row)]
        crate::cql::flow::sound(
            g0,
            s.query,
            s.cols,
            here.row,
        ) implies opentide_semantics::meaning::term(w, y, here) == Ok::<
        Value,
        opentide_semantics::env::Stop,
    >(number(here.row)) by {
        assert(worth(w, key_term, here, number(here.row)));
        assert(crate::told::gives(w, y, here, number(here.row)));
        reveal(crate::told::gives);
        assert(crate::told::alike(here, here));
    }
    assert forall|here: Scope, i: int|
        #![trigger (by_order[0].term)(here), table[i]]
        0 <= i < n && here.row == table[i].row implies (by_order[0].term)(here) == Ok::<
        Value,
        opentide_semantics::env::Stop,
    >(number(table[i].row)) by {
        assert(crate::cql::flow::sound(g0, s.query, s.cols, here.row));
    }
    assert(last_in_order(w.env, made, table, value, number)) by {
        assert(made.agg.agg is Last && !made.agg.each);
        assert(made.agg.estimate is None);
        assert(made.of is Some);
        assert(made.order matches Some(o) && o.len() == 1);
        assert forall|here: Scope, i: int|
            #![trigger (made.of->Some_0)(here), table[i]]
            0 <= i < table.len() && here.row == table[i].row implies (made.of->Some_0)(here)
            == Ok::<Value, opentide_semantics::env::Stop>(value(table[i].row)) by {}
        assert forall|here: Scope, i: int|
            #![trigger ((made.order->Some_0)[0].term)(here), table[i]]
            0 <= i < table.len() && here.row == table[i].row implies ((made.order->Some_0)[0].term)(
            here,
        ) == Ok::<Value, opentide_semantics::env::Stop>(number(table[i].row)) by {
            assert((by_order[0].term)(here) == Ok::<Value, opentide_semantics::env::Stop>(
                number(table[i].row),
            ));
        }
    }

    // The predicate keeps the rows that have a number.
    reveal_with_fuel(opentide_semantics::meaning::says, 3);
    let c = a.condition->Some_0;
    let kept = made.condition->Some_0;
    let own = opentide_semantics::aggregate::own_scope(a, group_own(at));
    assert(made.condition == opentide_semantics::meaning::says(w, Some(c)));
    assert forall|here: Scope, i: int|
        #![trigger kept(here), table[i]]
        0 <= i < n && here.row == table[i].row implies kept(here) == Ok::<
        opentide_semantics::truth::Truth,
        opentide_semantics::env::Stop,
    >(
        if pass(i) {
            opentide_semantics::truth::Truth::True
        } else {
            opentide_semantics::truth::Truth::False
        },
    ) by {
        assert(crate::cql::flow::sound(g0, s.query, s.cols, here.row));
        lemma_picked_kept(names, s, key_term, meets, by, w, c, here);
    }
    lemma_kept(kept, table, n, own.part(1), pass);
    let passed = those_that(every(n), pass);
    assert(opentide_semantics::aggregate::rows_in(made, table, every(n), own) == Ok::<
        Seq<int>,
        opentide_semantics::env::Stop,
    >(passed));
}

/// The aggregate gives the value that the last of the rows has that pass, sorted by their
/// numbers from the order the engine picks.
#[verifier::spinoff_prover]
proof fn lemma_picked_value(
    names: Names,
    s: Shape,
    j: formal::Json,
    base: formal::Json,
    column: Text,
    f: Text,
    by: Text,
    of: Term,
    key_term: Term,
    keys_written: OrderWritten,
    written: Choice<OrderWritten>,
    meets: Predicate,
    greatest: bool,
    w: World,
    a: means::Aggregate,
    table: Table,
    at: Scope,
)
    requires
        dressed(j, base),
        picked_json(base, column, of, written, meets),
        written.formal() == keys_written.formal(),
        by_the_number(keys_written, key_term, greatest),
        made_for(names, s, of, key_term, meets, by, f),
        has_plans(w, names),
        says_aggregate(j, a),
        forall|i: int| 0 <= i < table.len() ==> fit(ground(w), s, (#[trigger] table[i]).row),
    ensures
        a.name == column,
        a.estimate is None,
        ({
            let g0 = ground(w);
            let n = table.len();
            let made = opentide_semantics::meaning::agg(w, a);
            let own = opentide_semantics::aggregate::own_scope(a, group_own(at));
            let turn = group_at(at).site;
            let number = number_at(g0, s, by);
            let passed = those_that(every(n), numbered(table, g0, s, by));
            let pick = taken_row(
                made.order->Some_0,
                table,
                as_ordered(picked(w.env, turn, n), passed),
                number,
            );
            &&& made.agg == a
            &&& made.order matches Some(o) && o.len() == 1 && (o[0].dir is Asc <==> greatest)
                && o[0].missing is First
            &&& exact_of(w.env, made, table, turn, own) matches Ok((v, _)) && if passed.len() == 0 {
                v is Missing
            } else {
                &&& 0 <= pick < n
                &&& v == field_at(g0, s, f)(table[pick].row)
                &&& settled(v) && one_string(v)
            }
        }),
{
    hide(crate::cql::meaning::field);
    hide(has_plans);
    let g0 = ground(w);
    let n = table.len();
    lemma_picked_made(
        names,
        s,
        j,
        base,
        column,
        f,
        by,
        of,
        key_term,
        keys_written,
        written,
        meets,
        greatest,
        w,
        a,
        table,
        at,
    );
    let made = opentide_semantics::meaning::agg(w, a);
    let by_order = made.order->Some_0;
    let own = opentide_semantics::aggregate::own_scope(a, group_own(at));
    let value = field_at(g0, s, f);
    let number = number_at(g0, s, by);
    let pass = numbered(table, g0, s, by);
    let passed = those_that(every(n), pass);
    assert forall|i: int| 0 <= i < n implies crate::cql::flow::sound(
        g0,
        s.query,
        s.cols,
        (#[trigger] table[i]).row,
    ) by {
        assert(fit(g0, s, table[i].row));
        reveal(crate::cql::flow::sound);
    }
    lemma_those_are(n, pass);
    assert forall|k: int| 0 <= k < passed.len() implies 0 <= #[trigger] passed[k] < table.len() by {
        assert(passed[k] == those_that(every(n), pass)[k]);
    }
    assert forall|k: int| 0 <= k < passed.len() implies key(
        number(table[#[trigger] passed[k]].row),
    ) is Number by {
        assert(passed[k] == those_that(every(n), pass)[k]);
        assert(pass(passed[k]));
        lemma_number_key_shape(field(asked(g0, s.query, s.cols, table[passed[k]].row), by));
    }
    let turn = group_at(at).site;
    lemma_greatest(w.env, made, table, every(n), passed, value, number, greatest, turn, own);
    let v = exact_of(w.env, made, table, turn, own)->Ok_0.0;

    if passed.len() > 0 {
        let pick = taken_row(by_order, table, as_ordered(picked(w.env, turn, n), passed), number);
        assert(passed.contains(pick));
        let k = choose|k: int| 0 <= k < passed.len() && passed[k] == pick;
        assert(passed[k] == those_that(every(n), pass)[k]);
        assert(crate::cql::flow::sound(g0, s.query, s.cols, table[pick].row));
        lemma_field_settled(g0, s.query, s.cols, table[pick].row, f);
    }
}

/// What the aggregate gives of all rows of a table, before any estimate.
pub open spec fn exact_of(
    e: Env,
    a: AggregateOf,
    table: Table,
    turn: Site,
    at: Scope,
) -> opentide_semantics::env::Fate<(Value, nat)> {
    opentide_semantics::aggregate::exact(e, a, table, every(table.len()), turn, at)
}

/// What the events read in an order of the rows have in the two columns.
#[verifier::spinoff_prover]
proof fn lemma_events_read(
    g: Ground,
    s: Shape,
    table: Table,
    rows_read: Seq<int>,
    f: Text,
    by: Text,
)
    requires
        f.len() > 0,
        by.len() > 0,
        forall|i: int| 0 <= i < table.len() ==> fit(g, s, (#[trigger] table[i]).row),
        forall|k: int| 0 <= k < rows_read.len() ==> 0 <= #[trigger] rows_read[k] < table.len(),
    ensures
        ({
            let read = arranged(events(g, s, table), rows_read);
            &&& read.len() == rows_read.len()
            &&& forall|k: int|
                0 <= k < rows_read.len() ==> (#[trigger] read[k])(f) == field_at(g, s, f)(
                    table[rows_read[k]].row,
                ) && read[k](by) == field_at(g, s, by)(table[rows_read[k]].row)
        }),
{
    hide(crate::cql::meaning::field);
    let read = arranged(events(g, s, table), rows_read);
    assert forall|k: int| 0 <= k < rows_read.len() implies (#[trigger] read[k])(f) == field_at(
        g,
        s,
        f,
    )(table[rows_read[k]].row) && read[k](by) == field_at(g, s, by)(table[rows_read[k]].row) by {
        let i = rows_read[k];
        assert(0 <= i < table.len());
        let row = table[i].row;
        assert(fit(g, s, table[i].row));
        assert(crate::cql::flow::sound(g, s.query, s.cols, row)) by {
            reveal(crate::cql::flow::sound);
        }
        assert(read[k] == super::event_of(g, s.query, s.cols, row));
    }
}

/// Where the events read hold plain values, the sort of the rows that pass ends with the row
/// of the event taken.
#[verifier::spinoff_prover]
proof fn lemma_picked_read(
    rows_read: Seq<int>,
    read: Events,
    by: Text,
    greatest: bool,
    by_order: Seq<opentide_semantics::keys::By>,
    table: Table,
    number: spec_fn(Record) -> Value,
    pass: spec_fn(int) -> bool,
)
    requires
        read.len() == rows_read.len(),
        plain_in(read, by),
        by_order.len() == 1,
        by_order[0].dir is Asc <==> greatest,
        by_order[0].missing is First,
        forall|k: int|
            0 <= k < rows_read.len() ==> number(table[#[trigger] rows_read[k]].row) == number_key(
                read[k](by),
            ),
        forall|k: int|
            0 <= k < rows_read.len() ==> (#[trigger] pass(rows_read[k]) <==> !(number(
                table[rows_read[k]].row,
            ) is Missing)),
    ensures
        ({
            let p = taken_at(read, by, greatest);
            let some = those_that(rows_read, pass);
            &&& p < 0 <==> some.len() == 0
            &&& p >= 0 ==> taken_row(by_order, table, some, number) == rows_read[p]
        }),
{
    assert forall|k: int| 0 <= k < rows_read.len() implies (#[trigger] pass(rows_read[k])
        <==> there(number_of(read[k](by)))) by {
        assert(plain(read[k](by)));
        lemma_numbers(read[k](by));
    }
    assert forall|i: int, k: int|
        #![trigger rows_read[i], rows_read[k]]
        0 <= i < rows_read.len() && 0 <= k < rows_read.len() && pass(rows_read[i]) && pass(
            rows_read[k],
        ) implies (by_rows(by_order, table, number)(rows_read[i], rows_read[k]) is After
        <==> height(number_of(read[i](by)), greatest) > height(
        number_of(read[k](by)),
        greatest,
    )) by {
        let (x, y) = (read[i](by), read[k](by));
        assert(plain(x) && plain(y));
        lemma_numbers(x);
        lemma_numbers(y);
        lemma_number_key_shape(x);
        lemma_number_key_shape(y);
        assert(key(number_key(x)) is Number && key(number_key(y)) is Number);
        reveal_with_fuel(places, 2);
        reveal_with_fuel(keys, 2);
    }
    lemma_taken_rows(rows_read, read, by, greatest, by_order, table, number, pass);
}

/// What the rows that pass, sorted, end with is what the event taken of those read has.
#[verifier::spinoff_prover]
proof fn lemma_picked_says(
    e: Env,
    rows_read: Seq<int>,
    read: Events,
    by: Text,
    f: Text,
    greatest: bool,
    by_order: Seq<opentide_semantics::keys::By>,
    table: Table,
    number: spec_fn(Record) -> Value,
    pass: spec_fn(int) -> bool,
    value: spec_fn(Record) -> Value,
    v: Value,
)
    requires
        read.len() == rows_read.len(),
        by_order.len() == 1,
        by_order[0].dir is Asc <==> greatest,
        by_order[0].missing is First,
        settled(v),
        one_string(v),
        forall|k: int|
            0 <= k < rows_read.len() ==> number(table[#[trigger] rows_read[k]].row) == number_key(
                read[k](by),
            ),
        forall|k: int|
            0 <= k < rows_read.len() ==> (#[trigger] pass(rows_read[k]) <==> !(number(
                table[rows_read[k]].row,
            ) is Missing)),
        forall|k: int|
            0 <= k < rows_read.len() ==> (#[trigger] read[k])(f) == value(table[rows_read[k]].row),
        ({
            let some = those_that(rows_read, pass);
            if some.len() == 0 {
                v is Missing
            } else {
                v == value(table[taken_row(by_order, table, some, number)].row)
            }
        }),
    ensures
        says_taken(by, greatest, f)(e, read, v),
{
    if plain_in(read, by) {
        lemma_picked_read(rows_read, read, by, greatest, by_order, table, number, pass);
        lemma_taken_at(read, by, greatest);
        let p = taken_at(read, by, greatest);
        if p >= 0 {
            assert(read[p](f) == value(table[rows_read[p]].row));
        }
    }
}

/// A value that the last of the passing rows has, sorted from the order the engine picks, is
/// what the event taken has, of the events in the order the aggregates read them.
#[verifier::spinoff_prover]
proof fn lemma_picked_view(
    e: Env,
    g0: Ground,
    s: Shape,
    table: Table,
    at: Scope,
    by: Text,
    f: Text,
    greatest: bool,
    by_order: Seq<opentide_semantics::keys::By>,
    v: Value,
)
    requires
        f.len() > 0,
        by.len() > 0,
        forall|i: int| 0 <= i < table.len() ==> fit(g0, s, (#[trigger] table[i]).row),
        by_order.len() == 1,
        by_order[0].dir is Asc <==> greatest,
        by_order[0].missing is First,
        settled(v),
        one_string(v),
        ({
            let n = table.len();
            let passed = those_that(every(n), numbered(table, g0, s, by));
            let pick = taken_row(
                by_order,
                table,
                as_ordered(picked(e, group_at(at).site, n), passed),
                number_at(g0, s, by),
            );
            if passed.len() == 0 {
                v is Missing
            } else {
                v == field_at(g0, s, f)(table[pick].row)
            }
        }),
    ensures
        says_taken(by, greatest, f)(e, arranged(events(g0, s, table), read_order(e, table, at)), v),
{
    hide(crate::cql::meaning::field);
    hide(crate::cql::flow::sound);
    hide(taken_at);
    hide(fit);
    hide(those_that);
    hide(taken_row);
    hide(opentide_semantics::keys::as_ordered);
    hide(picked);
    hide(number_key);
    let n = table.len();
    let value = field_at(g0, s, f);
    let number = number_at(g0, s, by);
    let pass = numbered(table, g0, s, by);
    let turn = group_at(at).site;
    let passed = those_that(every(n), pass);
    // The events read, in the order of the rows.
    let order = picked(e, turn, n);
    assert(is_order(order, n)) by {
        reveal(picked);
        assert(is_order(Seq::new(n, |i: int| i), n));
    }
    let rows_read = read_order(e, table, at);
    assert(rows_read == as_ordered(order, every(n))) by {
        reveal(opentide_semantics::keys::in_picked_order);
    }
    lemma_read_order(e, table, at);
    crate::told::lemma_is_order(order, n);
    lemma_as_ordered_those(order, n, pass);
    let read = arranged(events(g0, s, table), rows_read);
    lemma_events_read(g0, s, table, rows_read, f, by);
    assert forall|k: int| 0 <= k < rows_read.len() implies number(
        table[#[trigger] rows_read[k]].row,
    ) == number_key(read[k](by)) && (#[trigger] pass(rows_read[k]) <==> !(number(
        table[rows_read[k]].row,
    ) is Missing)) by {
        assert(read[k](by) == field_at(g0, s, by)(table[rows_read[k]].row));
    }
    assert forall|k: int| 0 <= k < rows_read.len() implies (#[trigger] read[k])(f) == value(
        table[rows_read[k]].row,
    ) by {}
    assert(those_that(rows_read, pass).len() == 0 <==> passed.len() == 0) by {
        lemma_those_are(n, pass);
        assert forall|k: int| 0 <= k < passed.len() implies 0 <= #[trigger] passed[k] < n by {
            assert(passed[k] == those_that(every(n), pass)[k]);
        }
        lemma_picked_rows(order, passed, n);
        let some = as_ordered(order, passed);
        if some.len() > 0 {
            assert(some.contains(some[0]));
        }
        if passed.len() > 0 {
            assert(passed.contains(passed[0]));
            assert(some.contains(passed[0]));
        }
        assert(rows_read == as_ordered(order, every(n)));
        assert(those_that(rows_read, pass) == some);
    }
    lemma_picked_says(e, rows_read, read, by, f, greatest, by_order, table, number, pass, value, v);
}

/// One reading of the aggregate over all rows of a table gives a value that the event taken
/// has, of those events in the order the aggregates read them.
#[verifier::spinoff_prover]
proof fn lemma_picked_run(
    names: Names,
    s: Shape,
    j: formal::Json,
    base: formal::Json,
    column: Text,
    f: Text,
    by: Text,
    of: Term,
    key_term: Term,
    keys_written: OrderWritten,
    written: Choice<OrderWritten>,
    meets: Predicate,
    greatest: bool,
    w: World,
    a: means::Aggregate,
    table: Table,
    at: Scope,
)
    requires
        dressed(j, base),
        picked_json(base, column, of, written, meets),
        written.formal() == keys_written.formal(),
        by_the_number(keys_written, key_term, greatest),
        made_for(names, s, of, key_term, meets, by, f),
        has_plans(w, names),
        says_aggregate(j, a),
        forall|i: int| 0 <= i < table.len() ==> fit(ground(w), s, (#[trigger] table[i]).row),
    ensures
        a.name == column,
        opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            every(table.len()),
            group_at(at).site,
            group_own(at),
        ) matches Ok(v) && says_taken(by, greatest, f)(
            w.env,
            arranged(events(ground(w), s, table), read_order(w.env, table, at)),
            v,
        ),
{
    hide(has_plans);
    hide(crate::cql::meaning::field);
    hide(crate::cql::flow::sound);
    hide(opentide_semantics::aggregate::exact);
    hide(those_that);
    hide(taken_at);
    hide(made_for);
    hide(picked_json);
    hide(by_the_number);
    hide(fit);
    let g0 = ground(w);
    let n = table.len();
    lemma_picked_made(
        names,
        s,
        j,
        base,
        column,
        f,
        by,
        of,
        key_term,
        keys_written,
        written,
        meets,
        greatest,
        w,
        a,
        table,
        at,
    );
    let made = opentide_semantics::meaning::agg(w, a);
    let by_order = made.order->Some_0;
    let own = opentide_semantics::aggregate::own_scope(a, group_own(at));
    let value = field_at(g0, s, f);
    let number = number_at(g0, s, by);
    let pass = numbered(table, g0, s, by);
    let passed = those_that(every(n), pass);
    lemma_picked_value(
        names,
        s,
        j,
        base,
        column,
        f,
        by,
        of,
        key_term,
        keys_written,
        written,
        meets,
        greatest,
        w,
        a,
        table,
        at,
    );
    let turn = group_at(at).site;
    let v = opentide_semantics::aggregate::exact(w.env, made, table, every(n), turn, own)->Ok_0.0;
    assert(f.len() > 0 && by.len() > 0) by {
        reveal(made_for);
    }
    lemma_picked_view(w.env, g0, s, table, at, by, f, greatest, by_order, v);
    assert(opentide_semantics::aggregate::aggregate(
        w.env,
        made,
        table,
        every(n),
        turn,
        group_own(at),
    ) == Ok::<Value, opentide_semantics::env::Stop>(v));
}

/// The aggregate says the value of its field that the event taken has, of all rows.
pub proof fn lemma_says_taken(
    names: Names,
    s: Shape,
    j: formal::Json,
    base: formal::Json,
    column: Text,
    f: Text,
    by: Text,
    of: Term,
    key_term: Term,
    keys_written: OrderWritten,
    written: Choice<OrderWritten>,
    meets: Predicate,
    greatest: bool,
)
    requires
        dressed(j, base),
        picked_json(base, column, of, written, meets),
        written.formal() == keys_written.formal(),
        by_the_number(keys_written, key_term, greatest),
        made_for(names, s, of, key_term, meets, by, f),
    ensures
        says_of(names, s, j, column, says_taken(by, greatest, f)),
{
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_taken(by, greatest, f), w, a, rows, at) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) {
            lemma_picked_run(
                names,
                s,
                j,
                base,
                column,
                f,
                by,
                of,
                key_term,
                keys_written,
                written,
                meets,
                greatest,
                w,
                a,
                rows,
                at,
            );
        }
    }
}

/// `@timestamp` of the events, as a stage reads it, is whole milliseconds or nothing, so a
/// value that [`plain_in`] takes: `selectFromMax(@timestamp, ..)` is said of it.
pub proof fn lemma_timestamp_plain(g: Ground, query: Text, cols: Layout, row: Record)
    requires
        !cols.elements.contains_key("@timestamp"@),
        !cols.made.contains(column_of("@timestamp"@)),
    ensures
        plain(event_of(g, query, cols, row)("@timestamp"@)),
{
    reveal_strlit("@timestamp");
    assert("@timestamp"@.len() == 10 && "@timestamp"@.last() == 'p');
    let q = asked(g, query, cols, row);
    assert(list_of(q, "@timestamp"@) is None);
}

} // verus!
