//! What the proofs of the aggregates over the table need (`rows::levels`, `table_wide`, `over` and
//! `windowed`):
//!
//! - how much of an expression is still on the stack that reads it;
//! - what an aggregate of the draft gives ([`aggregates`]), and what one `window` node of some of
//!   them makes of a table ([`batched`], [`lemma_window_makes`]);
//! - how such nodes, one after another, are the tables of `meaning::rows::widened`
//!   ([`done`], [`lemma_one_more`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Whole, Window};
use opentide_s1ql::reading::{Against, Part, Says};
use opentide_semantics::aggregate::{
    AggregateOf, Item, Sort, aggregate, aggregated, items_of, mean, own_scope, sort_of, sum, summed,
    total,
};
use opentide_semantics::env::{
    Crumb, Env, Fate, Scope, Site, Stop, Table as Tuples, Tuple, each, each_row, is_order, picked,
    shuffled,
};
use opentide_semantics::function::{extreme, present, sorted};
use opentide_semantics::canonical::get;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{By, Group, Groups, KeyedBy, Placed, as_keys, grouped_by, ordered};
use opentide_semantics::meaning::{World, table as gives_table, term};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{FrameOf, framed, parts, window, windowed};
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, over, place, value_at,
};
use opentide_semantics::words::{Dir, ListKey, MissingKey, Place};
use vstd::prelude::*;

use super::super::meaning;
use super::super::parts_of;
use super::flows::{
    Hunting, Knows, Ordering, beside, carries, flow_of, found_at, hunted, is_ours, is_plain,
    lemma_itself, lemma_then, made_at, makes, neat, orders, plain, puts_beside, rank_of, row_of,
    starts, ways_of, windows_read,
};
use super::meaning::rows::{
    is_window, made_in, mentions, one_step, over_values, reads_window, set_in, some_mentions,
    stepped, widened, window_held, window_in, window_value, window_whole,
};
use super::meaning::{Flow, Hunted, on, seen};
use crate::form::{Agg, Aggregate, Frame, Order, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, aggregate_says, aggregates_say, is_node, lemma_agg_plain, lemma_aggregate_says,
    lemma_frame, lemma_order, lemma_order_key, lemma_window_says, order_key, says_aggregate,
};
use crate::made::{
    dressed, lemma_absent, lemma_dressed_plan, lemma_there, put_in, says_plan, says_term,
};
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::rows::{
    all_good, by_places, directions, is_sorted, lemma_ordered_places, lemma_sorted_reads, numbers,
    read_places, within,
};
use crate::told::{gives, lemma_each, lemma_one_group, worth};

verus! {

// ---- How much of an expression is still to be read
/// How many parts an expression is made of, itself among them.
pub open spec fn weight(of: Part) -> nat
    decreases of, 1nat,
{
    1 + match of.says {
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(
            _,
            _,
            parts,
        ) => weights(parts@, parts@.len()),
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => weight(*of),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => weight(*a)
            + weight(*b),
        Says::Choose(when, a, b) => weight(*when) + weight(*a) + weight(*b),
        Says::Compare(of, _, Against::Part(with)) => weight(*of) + weight(*with),
        Says::Compare(of, _, Against::List(_)) => weight(*of),
        _ => 0nat,
    }
}

/// The same of the first `n` of some.
pub open spec fn weights(of: Seq<Part>, n: nat) -> nat
    decreases of, 0nat, n,
{
    if n == 0 || n > of.len() {
        0
    } else {
        weights(of, (n - 1) as nat) + weight(of[n - 1])
    }
}

/// The same of what a stack holds.
pub open spec fn load(open: Seq<&Part>) -> nat
    decreases open.len(),
{
    if open.len() == 0 {
        0
    } else {
        load(open.drop_last()) + weight(*open.last())
    }
}

pub proof fn lemma_load_add(a: Seq<&Part>, b: Seq<&Part>)
    ensures
        load(a + b) == load(a) + load(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_load_add(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

proof fn lemma_load_weights(open: Seq<&Part>, of: Seq<Part>, n: nat)
    requires
        n <= open.len(),
        of.len() == open.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == *open[i],
    ensures
        load(open.take(n as int)) == weights(of, n),
    decreases n,
{
    if n > 0 {
        lemma_load_weights(open, of, (n - 1) as nat);
        assert(open.take(n as int).drop_last() =~= open.take(n - 1));
        assert(of[n - 1] == *open[n - 1]);
    } else {
        assert(open.take(0) =~= Seq::<&Part>::empty());
    }
}

/// The parts right inside a part are less to read than the part.
pub proof fn lemma_load_parts(of: Part, inner: Seq<&Part>)
    requires
        inner.map_values(|part: &Part| *part) == parts_of(of),
    ensures
        load(inner) + 1 == weight(of),
{
    let list = parts_of(of);
    assert(list.len() == inner.len());
    lemma_load_weights(inner, list, inner.len());
    assert(inner.take(inner.len() as int) =~= inner);
    reveal_with_fuel(weights, 4);
}

/// An expression that reads a column is that column, or one of its parts reads it.
pub proof fn lemma_mentions_parts(of: Part, name: Text)
    requires
        mentions(of, name),
    ensures
        (of.says matches Says::Column(column, _) && column@ == name) || exists|i: int|
            0 <= i < parts_of(of).len() && mentions(#[trigger] parts_of(of)[i], name),
{
    let list = parts_of(of);
    match of.says {
        Says::Column(..) => {},
        Says::All(parts) => {
            assert(list == parts@);
            assert(some_mentions(parts@, name));
        },
        Says::Any(parts) => {
            assert(list == parts@);
            assert(some_mentions(parts@, name));
        },
        Says::Each(_, parts) => {
            assert(list == parts@);
            assert(some_mentions(parts@, name));
        },
        Says::Call(_, _, parts) => {
            assert(list == parts@);
            assert(some_mentions(parts@, name));
        },
        Says::Not(a) => {
            assert(list[0] == *a);
        },
        Says::Minus(a) => {
            assert(list[0] == *a);
        },
        Says::Path(a, _) => {
            assert(list[0] == *a);
        },
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
            assert(list[0] == *a && list[1] == *b);
        },
        Says::Choose(when, a, b) => {
            assert(list[0] == *when && list[1] == *a && list[2] == *b);
        },
        Says::Compare(a, _, Against::Part(with)) => {
            assert(list[0] == *a && list[1] == *with);
        },
        Says::Compare(a, _, Against::List(_)) => {
            assert(list[0] == *a);
        },
        _ => {},
    }
}

// ---- The windows that wait for their level
/// How many of the first `n` are of a level above this one, or of this one and at `i` or after.
pub open spec fn waiting(levels: Seq<usize>, level: int, i: int, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > levels.len() {
        0
    } else {
        waiting(levels, level, i, (n - 1) as nat) + if levels[n - 1] > level || levels[n - 1]
            == level && n - 1 >= i {
            1nat
        } else {
            0
        }
    }
}

pub proof fn lemma_waiting_step(levels: Seq<usize>, level: int, i: int, n: nat)
    requires
        0 <= i < levels.len(),
        n <= levels.len(),
    ensures
        waiting(levels, level, i, n) == waiting(levels, level, i + 1, n) + if i < n && levels[i]
            == level {
            1nat
        } else {
            0
        },
    decreases n,
{
    if n > 0 {
        lemma_waiting_step(levels, level, i, (n - 1) as nat);
    }
}

pub proof fn lemma_waiting_end(levels: Seq<usize>, level: int, n: nat)
    requires
        n <= levels.len(),
    ensures
        waiting(levels, level, levels.len() as int, n) == waiting(levels, level + 1, 0, n),
    decreases n,
{
    if n > 0 {
        lemma_waiting_end(levels, level, (n - 1) as nat);
    }
}

/// Some wait exactly while a level at this one or above is left.
pub proof fn lemma_waiting_some(levels: Seq<usize>, level: int, n: nat)
    requires
        n <= levels.len(),
    ensures
        waiting(levels, level, 0, n) > 0 ==> exists|k: int|
            0 <= k < n && #[trigger] levels[k] >= level,
        waiting(levels, level, 0, n) == 0 ==> forall|k: int|
            0 <= k < n ==> #[trigger] levels[k] < level,
    decreases n,
{
    if n > 0 {
        lemma_waiting_some(levels, level, (n - 1) as nat);
        if levels[n - 1] >= level {
            assert(levels[n - 1] >= level);
        }
    }
}

pub proof fn lemma_waiting_all(levels: Seq<usize>, n: nat)
    requires
        n <= levels.len(),
    ensures
        waiting(levels, 0, 0, n) == n,
    decreases n,
{
    if n > 0 {
        lemma_waiting_all(levels, (n - 1) as nat);
    }
}

// ---- What an aggregate of the draft gives
/// Whether a term is worth what an expression that is computed with is (`flows::gives_value`).
pub open spec fn reads_value(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    read: Term,
    part: Part,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            read,
            here,
            meaning::value(on(hunted(ground(w), of), here.row, found), part),
        )
}

/// The word of the aggregate that a function of the table is.
pub open spec fn word_of(gives: Whole) -> Seq<char> {
    match gives {
        Whole::Count => "count"@,
        Whole::Sum => "sum"@,
        Whole::Mean => "avg"@,
        Whole::Min => "min"@,
        Whole::Max => "max"@,
    }
}

/// What is under the names of the draft's aggregate for a window, which reads this term.
pub open spec fn agg_is(j: formal::Json, window: Window, read: Option<Term>) -> bool {
    &&& get(j, "name"@) == Some(formal::Json::Str(window.column@))
    &&& get(j, "agg"@) == Some(formal::Json::Str(word_of(window.gives)))
    &&& get(j, "of"@) == match read {
        Some(read) => Some(read.formal()),
        None => None::<formal::Json>,
    }
    &&& get(j, "empty"@) == if window.gives is Sum {
        Some(formal::Json::Int(0))
    } else {
        None::<formal::Json>
    }
    &&& get(j, "where"@) is None
    &&& get(j, "elements"@) is None
    &&& get(j, "order"@) is None
    &&& get(j, "max"@) is None
    &&& get(j, "estimate"@) is None
}

/// Whether the draft has for a window an aggregate that reads what the window does.
pub open spec fn aggregates(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    j: formal::Json,
    window: Window,
) -> bool {
    exists|read: Option<Term>| #[trigger]
        agg_is(j, window, read) && (window.gives is Count ==> read is None) && (!(
        window.gives is Count) ==> (read matches Some(read) && (window.of matches Some(part)
            && reads_value(names, of, terms, read, part))))
}

/// A place in the query says nothing of an aggregate.
pub proof fn lemma_agg_dressed(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    j: formal::Json,
    bare: formal::Json,
    window: Window,
)
    requires
        aggregates(names, of, terms, bare, window),
        dressed(j, bare),
    ensures
        aggregates(names, of, terms, j, window),
{
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("empty");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    let read = choose|read: Option<Term>| #[trigger]
        agg_is(bare, window, read) && (!(window.gives is Count) ==> (read matches Some(read) && (
        window.of matches Some(part) && reads_value(names, of, terms, read, part))));
    assert(agg_is(j, window, read));
}

// ---- The aggregate that the definition reads
/// Whether an aggregate of a module is the one of a window.
pub open spec fn is_agg(
    w: World,
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    m: means::Aggregate,
) -> bool {
    &&& m.name == window.column@
    &&& m.condition is None
    &&& m.order is None
    &&& !m.each
    &&& m.estimate is None
    &&& if window.gives is Count {
        m.agg is Count && m.of is None
    } else {
        &&& window.of matches Some(part) && (m.of matches Some(x) && forall|here: Scope|
            plain(here) ==> #[trigger] gives(
                w,
                x,
                here,
                meaning::value(on(s, here.row, found), part),
            ))
        &&& match window.gives {
            Whole::Count => false,
            Whole::Sum => m.agg is Sum && m.empty == Some(Value::Int(0)),
            Whole::Mean => m.agg is Avg && m.empty == Some(Value::Missing),
            Whole::Min => m.agg is Min && m.empty == Some(Value::Missing),
            Whole::Max => m.agg is Max && m.empty == Some(Value::Missing),
        }
    }
}

/// What the names of a window's aggregate are read as.
#[verifier::spinoff_prover]
proof fn lemma_agg_word(j: formal::Json, window: Window, read: Option<Term>, m: means::Aggregate)
    requires
        agg_is(j, window, read),
        aggregate_says(j, m),
    ensures
        m.name == window.column@,
        m.condition is None,
        m.order is None,
        !m.each,
        m.estimate is None,
        read matches Some(read) ==> (m.of matches Some(x) && says_term(read.formal(), x)),
        read is None ==> m.of is None,
        match window.gives {
            Whole::Count => m.agg is Count,
            Whole::Sum => m.agg is Sum && m.empty == Some(Value::Int(0)),
            Whole::Mean => m.agg is Avg && m.empty == Some(Value::Missing),
            Whole::Min => m.agg is Min,
            Whole::Max => m.agg is Max,
        },
{
    lemma_agg_plain(j, m.agg, word_of(window.gives));
    reveal_strlit("missing");
}

/// The draft's aggregate is read as that of its window.
#[verifier::spinoff_prover]
pub proof fn lemma_is_agg(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    found: Seq<Value>,
    j: formal::Json,
    window: Window,
    m: means::Aggregate,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        aggregates(names, of, terms, j, window),
        says_aggregate(j, m),
    ensures
        is_agg(w, hunted(ground(w), of), window, found, m),
{
    let s = hunted(ground(w), of);
    let read = choose|read: Option<Term>| #[trigger]
        agg_is(j, window, read) && (window.gives is Count ==> read is None) && (!(
        window.gives is Count) ==> (read matches Some(read) && (window.of matches Some(part)
            && reads_value(names, of, terms, read, part))));
    lemma_aggregate_says(j, m);
    lemma_agg_word(j, window, read, m);
    if !(window.gives is Count) {
        let term = read->Some_0;
        let part = window.of->Some_0;
        let x = m.of->Some_0;
        assert forall|here: Scope| plain(here) implies #[trigger] gives(
            w,
            x,
            here,
            meaning::value(on(s, here.row, found), part),
        ) by {
            assert(found_at(w, terms, found));
            assert(worth(w, term, here, meaning::value(on(s, here.row, found), part)));
        }
    }
}

// ---- Numbers in another order
/// Two fractions added.
pub open spec fn plus(a: (int, int), b: (int, int)) -> (int, int) {
    (a.0 * b.1 + b.0 * a.1, a.1 * b.1)
}

proof fn lemma_plus_turns(a: (int, int), x: (int, int), y: (int, int))
    ensures
        plus(plus(a, x), y) == plus(plus(a, y), x),
{
    let (p, q) = a;
    let (m, e) = x;
    let (n, f) = y;
    broadcast use vstd::arithmetic::mul::group_mul_properties;

    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(f, p * e, m * q);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(e, p * f, n * q);
    assert((p * e) * f == (p * f) * e) by {
        vstd::arithmetic::mul::lemma_mul_is_associative(p, e, f);
        vstd::arithmetic::mul::lemma_mul_is_associative(p, f, e);
    }
    assert((m * q) * f == m * (q * f)) by {
        vstd::arithmetic::mul::lemma_mul_is_associative(m, q, f);
    }
    assert(n * (q * e) == (n * q) * e) by {
        vstd::arithmetic::mul::lemma_mul_is_associative(n, q, e);
    }
    assert((q * e) * f == (q * f) * e) by {
        vstd::arithmetic::mul::lemma_mul_is_associative(q, e, f);
        vstd::arithmetic::mul::lemma_mul_is_associative(q, f, e);
    }
}

proof fn lemma_sum_without(items: Seq<Value>, i: int)
    requires
        0 <= i < items.len(),
    ensures
        sum(items) == plus(sum(items.remove(i)), opentide_semantics::number::fraction(items[i])),
    decreases items.len(),
{
    let less = items.drop_last();
    if i == items.len() - 1 {
        assert(items.remove(i) =~= less);
    } else {
        lemma_sum_without(less, i);
        let rest = items.remove(i);
        assert(rest.drop_last() =~= less.remove(i));
        assert(rest.last() == items.last());
        lemma_plus_turns(
            sum(less.remove(i)),
            opentide_semantics::number::fraction(items[i]),
            opentide_semantics::number::fraction(items.last()),
        );
    }
}

/// A sum is that of the same numbers in any order.
proof fn lemma_sum_permuted(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        sum(a) == sum(b),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;

    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    if a.len() > 0 {
        let last = a.last();
        assert(a.contains(last));
        assert(a.to_multiset().count(last) > 0);
        assert(b.contains(last));
        let i = choose|i: int| 0 <= i < b.len() && b[i] == last;
        assert(a.drop_last() =~= a.remove(a.len() - 1));
        assert(a.drop_last().to_multiset() =~= b.remove(i).to_multiset());
        lemma_sum_permuted(a.drop_last(), b.remove(i));
        lemma_sum_without(b, i);
    }
}

/// What a sum and a mean are, of the same values in any order.
proof fn lemma_numbers_permuted(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.len() == b.len(),
        total(a) == total(b),
        mean(a) == mean(b),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    lemma_sum_permuted(a, b);
    assert forall|i: int| 0 <= i < a.len() implies b.contains(#[trigger] a[i]) by {
        assert(a.contains(a[i]));
        assert(a.to_multiset().count(a[i]) > 0);
    }
    assert forall|i: int| 0 <= i < b.len() implies a.contains(#[trigger] b[i]) by {
        assert(b.contains(b[i]));
        assert(b.to_multiset().count(b[i]) > 0);
    }
    lemma_sorts_alike(a, b);
    lemma_sorts_alike(b, a);
}

/// What holds of all of some values holds of all of those that they hold.
proof fn lemma_sorts_alike(a: Seq<Value>, b: Seq<Value>)
    requires
        forall|i: int| 0 <= i < b.len() ==> a.contains(#[trigger] b[i]),
    ensures
        (forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Int) ==> (forall|i: int|
            0 <= i < b.len() ==> (#[trigger] b[i]) is Int),
        (forall|i: int|
            0 <= i < a.len() ==> !opentide_semantics::number::clocked(#[trigger] a[i])) ==> (
        forall|i: int|
            0 <= i < b.len() ==> !opentide_semantics::number::clocked(#[trigger] b[i])),
        (forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Duration) ==> (forall|i: int|
            0 <= i < b.len() ==> (#[trigger] b[i]) is Duration),
        (forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]) is Time) ==> (forall|i: int|
            0 <= i < b.len() ==> (#[trigger] b[i]) is Time),
{
    assert forall|i: int| 0 <= i < b.len() && (forall|j: int|
        0 <= j < a.len() ==> (#[trigger] a[j]) is Int) implies (#[trigger] b[i]) is Int by {
        assert(a.contains(b[i]));
    }
    assert forall|i: int| 0 <= i < b.len() && (forall|j: int|
        0 <= j < a.len() ==> !opentide_semantics::number::clocked(
            #[trigger] a[j],
        )) implies !opentide_semantics::number::clocked(#[trigger] b[i]) by {
        assert(a.contains(b[i]));
    }
    assert forall|i: int| 0 <= i < b.len() && (forall|j: int|
        0 <= j < a.len() ==> (#[trigger] a[j]) is Duration)
            implies (#[trigger] b[i]) is Duration by {
        assert(a.contains(b[i]));
    }
    assert forall|i: int| 0 <= i < b.len() && (forall|j: int|
        0 <= j < a.len() ==> (#[trigger] a[j]) is Time) implies (#[trigger] b[i]) is Time by {
        assert(a.contains(b[i]));
    }
}

// ---- One aggregate over some rows
/// What an aggregate that reads one value of each row reads of some rows.
pub open spec fn items(values: spec_fn(Record) -> Value, rows: Tuples, of: Seq<int>) -> Seq<Item> {
    Seq::new(
        of.len(),
        |k: int| Item { value: one(values(rows[of[k]].row)), row: of[k], place: Seq::empty() },
    )
}

proof fn lemma_items(
    a: AggregateOf,
    values: spec_fn(Record) -> Value,
    rows: Tuples,
    of: Seq<int>,
    at: Scope,
)
    requires
        plain(at),
        a.of matches Some(read) && forall|s: Scope|
            plain(s) ==> #[trigger] read(s) == Ok::<Value, Stop>(values(s.row)),
        a.order is None,
        !a.agg.each,
    ensures
        items_of(a, rows, of, at) == Ok::<Seq<Item>, Stop>(items(values, rows, of)),
{
    let made = items(values, rows, of);
    let f = |k: int| Ok::<Seq<Item>, Stop>(seq![made[k]]);
    let read = a.of->Some_0;
    crate::told::windowed::lemma_each_row_ones(of.len(), f, |k: int| made[k]);
    assert(Seq::new(of.len(), |k: int| made[k]) =~= made);
    assert forall|k: int| 0 <= k < of.len() implies #[trigger] plain(
        at.on(of[k] as nat, rows[of[k]].row).part(0),
    ) by {}
    assert forall|k: int| 0 <= k < of.len() implies read(
        #[trigger] at.on(of[k] as nat, rows[of[k]].row).part(0),
    ) == Ok::<Value, Stop>(values(rows[of[k]].row)) by {
        assert(plain(at.on(of[k] as nat, rows[of[k]].row).part(0)));
    }
    broadcast use opentide_semantics::reading::each_row_same;

    reveal_with_fuel(each_row, 2);
    assert forall|x: Item| #[trigger] (Seq::<Item>::empty() + seq![x]) == seq![x] by {
        assert(Seq::<Item>::empty() + seq![x] =~= seq![x]);
    }
}

/// Whether `v` is what a window may give a row whose frame is the rows of `near`: what it does
/// over them, and, of a window over the whole table, what it does over the table in some order.
pub open spec fn given_over(
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    from: Flow,
    near: Seq<int>,
    v: Value,
) -> bool {
    if window.so_far {
        window_value(s, window, found, from, near) matches Some(x) ==> v == x
    } else {
        exists|turn: Seq<int>| #[trigger]
            is_order(turn, from.rows.len()) && (window_value(s, window, found, from, turn)
                matches Some(x) ==> v == x)
    }
}

/// The rows of a frame that holds each row of a table once, in another order, still do.
proof fn lemma_orders_composed(order: Seq<int>, of: Seq<int>, n: nat)
    requires
        is_order(order, n),
        is_order(of, n),
    ensures
        is_order(order.map_values(|i: int| of[i]), n),
{
    assert(of.len() == n);
    let c = order.map_values(|i: int| of[i]);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] c[i] < n by {
        assert(0 <= order[i] < n);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] c[i] != #[trigger] c[j] by {
        assert(order[i] != order[j]);
        assert(0 <= order[i] < n && 0 <= order[j] < n);
        if order[i] < order[j] {
            assert(of[order[i]] != of[order[j]]);
        } else {
            assert(of[order[j]] != of[order[i]]);
        }
    }
}

/// The order that the engine picks is one.
proof fn lemma_picked_is_order(e: Env, site: Site, n: nat)
    ensures
        is_order(picked(e, site, n), n),
{
}

/// What is read of the rows of a frame in another order is what is read of them, as often.
proof fn lemma_read_alike(e: Env, site: Site, of: Seq<int>, value: spec_fn(int) -> Value)
    ensures
        ({
            let read_in = picked(e, site, of.len()).map_values(|i: int| of[i]);
            Seq::new(read_in.len(), |j: int| value(read_in[j])).to_multiset() == Seq::new(
                of.len(),
                |j: int| value(of[j]),
            ).to_multiset()
        }),
{
    let read_in = picked(e, site, of.len()).map_values(|i: int| of[i]);
    let seen = Seq::new(of.len(), |j: int| value(of[j]));
    lemma_picked_is_order(e, site, of.len());
    assert(Seq::new(read_in.len(), |j: int| value(read_in[j])) =~= shuffled(e, site, seen)) by {
        let order = picked(e, site, of.len());
        assert forall|j: int| 0 <= j < of.len() implies #[trigger] shuffled(e, site, seen)[j]
            == value(read_in[j]) by {
            assert(0 <= order[j] < of.len());
        }
    }
    crate::told::pending::order::lemma_shuffled_multiset(e, site, seen);
}

/// The values of a column of a window, over some rows.
pub open spec fn values_of(
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    from: Flow,
    rows: Seq<int>,
) -> Seq<Value> {
    Seq::new(
        rows.len(),
        |j: int| one(meaning::value(on(s, from.rows[rows[j]].cols, found), window.of->Some_0)),
    )
}

/// An aggregate over some rows gives what its window does over them in the order in which the
/// engine has it read them.
#[verifier::spinoff_prover]
proof fn lemma_agg_read_in(
    w: World,
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    m: means::Aggregate,
    rows: Tuples,
    from: Flow,
    of: Seq<int>,
    turn: Site,
    at: Scope,
) -> (read_in: Seq<int>)
    requires
        is_agg(w, s, window, found, m),
        plain(at),
        from.rows.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] from.rows[i]).cols == rows[i].row,
        forall|k: int| 0 <= k < of.len() ==> 0 <= #[trigger] of[k] < rows.len(),
    ensures
        read_in == picked(w.env, own_scope(m, at).site, of.len()).map_values(|i: int| of[i]),
        aggregate(w.env, opentide_semantics::meaning::agg(w, m), rows, of, turn, at) matches Ok(v)
            && (window_value(s, window, found, from, read_in) matches Some(x) ==> v == x),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    let by = opentide_semantics::meaning::agg(w, m);
    assert(by.agg == m && by.condition is None && by.order is None);
    let own = own_scope(m, at);
    assert(plain(own));
    let order = picked(w.env, own.site, of.len());
    assert(order.len() == of.len() && forall|j: int|
        0 <= j < of.len() ==> 0 <= #[trigger] order[j] < of.len());
    let read_in = order.map_values(|i: int| of[i]);
    if !(window.gives is Count) {
        let part = window.of->Some_0;
        let x = m.of->Some_0;
        let values = |row: Record| meaning::value(on(s, row, found), part);
        let read = by.of->Some_0;
        assert forall|scope: Scope| plain(scope) implies #[trigger] read(scope) == Ok::<
            Value,
            Stop,
        >(values(scope.row)) by {
            assert(gives(w, x, scope, values(scope.row)));
            reveal(gives);
            assert(crate::told::alike(scope, scope));
        }
        lemma_items(by, values, rows, of, own);
        let made = items(values, rows, of);
        let mixed = shuffled(w.env, own.site, made);
        let every = mixed.map_values(|i: Item| i.value);
        assert(values_of(s, window, found, from, read_in) =~= every) by {
            assert forall|j: int| 0 <= j < read_in.len() implies #[trigger] every[j] == one(
                meaning::value(on(s, from.rows[read_in[j]].cols, found), part),
            ) by {
                assert(mixed[j] == made[order[j]]);
                assert(from.rows[of[order[j]]].cols == rows[of[order[j]]].row);
            }
        }
    }
    read_in
}

/// But for the least and the greatest, the same values in another order give the same.
proof fn lemma_over_permuted(gives: Whole, a: Seq<Value>, b: Seq<Value>)
    requires
        !(gives is Min || gives is Max),
        a.to_multiset() == b.to_multiset(),
    ensures
        over_values(gives, a) matches Some(x) ==> over_values(gives, b) matches Some(y) && y == x,
{
    if over_values(gives, a) is Some {
        assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]) is Str) by {
            assert(b.contains(b[i]));
            vstd::seq_lib::to_multiset_contains(a, b[i]);
            vstd::seq_lib::to_multiset_contains(b, b[i]);
            let j = choose|j: int| 0 <= j < a.len() && a[j] == b[i];
            assert(a[j] == b[i]);
        }
        assert(a.len() == b.len()) by {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;

            assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
        }
        let there = |v: Value| !(v is Missing);
        opentide_semantics::algebra::seqs::lemma_filter_permuted(a, b, there);
        assert(present(a).to_multiset() == present(b).to_multiset());
        let number = |v: Value|
            match opentide_semantics::number::operand(v) {
                Some(v) => v,
                None => Value::Missing,
            };
        crate::told::pending::order::lemma_map_multiset(present(a), present(b), number);
        opentide_semantics::algebra::seqs::lemma_filter_permuted(
            present(a).map_values(number),
            present(b).map_values(number),
            there,
        );
        assert(summed(present(a)).to_multiset() == summed(present(b)).to_multiset()) by {
            assert(summed(present(a)) =~= present(present(a).map_values(number)));
            assert(summed(present(b)) =~= present(present(b).map_values(number)));
        }
        lemma_numbers_permuted(summed(present(a)), summed(present(b)));
    }
}

/// An aggregate over some rows gives what its window may. The least and the greatest take one of
/// two values that stand alike and are not one (`1` and `1.0`) by the order that the engine has
/// it read them in: each row of a node has its own.
pub proof fn lemma_agg_value(
    w: World,
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    m: means::Aggregate,
    rows: Tuples,
    from: Flow,
    of: Seq<int>,
    turn: Site,
    at: Scope,
)
    requires
        is_agg(w, s, window, found, m),
        window.gives is Min || window.gives is Max ==> !window.so_far,
        !window.so_far ==> is_order(of, rows.len()),
        plain(at),
        from.rows.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] from.rows[i]).cols == rows[i].row,
        forall|k: int| 0 <= k < of.len() ==> 0 <= #[trigger] of[k] < rows.len(),
    ensures
        aggregate(w.env, opentide_semantics::meaning::agg(w, m), rows, of, turn, at) matches Ok(v)
            && given_over(s, window, found, from, of, v),
{
    hide(opentide_semantics::aggregate::aggregate);
    hide(opentide_semantics::env::is_order);
    hide(window_value);
    let read_in = lemma_agg_read_in(w, s, window, found, m, rows, from, of, turn, at);
    if !window.so_far {
        let order = picked(w.env, own_scope(m, at).site, of.len());
        lemma_picked_is_order(w.env, own_scope(m, at).site, of.len());
        assert(of.len() == rows.len()) by {
            reveal(opentide_semantics::env::is_order);
        }
        lemma_orders_composed(order, of, rows.len());
        assert(is_order(read_in, from.rows.len()));
    } else {
        lemma_window_alike(w.env, own_scope(m, at).site, s, window, found, from, of);
    }
}

/// A window that counts from the first row gives the same over the rows of its frame in whatever
/// order the engine has them read.
proof fn lemma_window_alike(
    e: Env,
    site: Site,
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    from: Flow,
    of: Seq<int>,
)
    requires
        !(window.gives is Min || window.gives is Max),
    ensures
        window_value(s, window, found, from, of) matches Some(y) ==> window_value(
            s,
            window,
            found,
            from,
            picked(e, site, of.len()).map_values(|i: int| of[i]),
        ) matches Some(x) && x == y,
{
    let read_in = picked(e, site, of.len()).map_values(|i: int| of[i]);
    lemma_picked_is_order(e, site, of.len());
    assert(read_in.len() == of.len()) by {
        reveal(opentide_semantics::env::is_order);
    }
    if !(window.gives is Count) && window.of is Some {
        let part = window.of->Some_0;
        let value = |i: int| one(meaning::value(on(s, from.rows[i].cols, found), part));
        lemma_read_alike(e, site, of, value);
        assert(values_of(s, window, found, from, of) =~= Seq::new(of.len(), |j: int| value(of[j])));
        assert(values_of(s, window, found, from, read_in) =~= Seq::new(
            read_in.len(),
            |j: int| value(read_in[j]),
        ));
        lemma_over_permuted(
            window.gives,
            values_of(s, window, found, from, of),
            values_of(s, window, found, from, read_in),
        );
    }
}

// ---- The columns that a node sets
/// A name stands where it is when no later column has it.
proof fn lemma_place_apart(cols: Record, a: int)
    requires
        0 <= a < cols.len(),
        forall|b: int| a < b < cols.len() ==> (#[trigger] cols[b]).0 != cols[a].0,
    ensures
        place(cols, cols[a].0) == a,
    decreases cols.len(),
{
    if a < cols.len() - 1 {
        let less = cols.drop_last();
        assert(cols[cols.len() - 1].0 != cols[a].0);
        assert forall|b: int| a < b < less.len() implies (#[trigger] less[b]).0 != less[a].0 by {
            assert(cols[b].0 != cols[a].0);
        }
        lemma_place_apart(less, a);
    }
}

proof fn lemma_place_none(cols: Record, name: Text)
    requires
        forall|a: int| 0 <= a < cols.len() ==> (#[trigger] cols[a]).0 != name,
    ensures
        place(cols, name) == -1,
    decreases cols.len(),
{
    if cols.len() > 0 {
        let less = cols.drop_last();
        assert(cols[cols.len() - 1].0 != name);
        assert forall|a: int| 0 <= a < less.len() implies (#[trigger] less[a]).0 != name by {
            assert(cols[a].0 != name);
        }
        lemma_place_none(less, name);
    }
}

/// A row with columns over it, each of a name of its own.
proof fn lemma_set_over(row: Record, cols: Record)
    requires
        forall|a: int, b: int|
            0 <= a < b < cols.len() ==> (#[trigger] cols[a]).0 != (#[trigger] cols[b]).0,
    ensures
        forall|a: int|
            0 <= a < cols.len() ==> value_at(over(row, cols), (#[trigger] cols[a]).0) == cols[a].1,
        forall|name: Text|
            (forall|a: int| 0 <= a < cols.len() ==> (#[trigger] cols[a]).0 != name)
                ==> #[trigger] value_at(over(row, cols), name) == value_at(row, name),
{
    assert forall|a: int| 0 <= a < cols.len() implies value_at(
        over(row, cols),
        (#[trigger] cols[a]).0,
    ) == cols[a].1 by {
        opentide_semantics::kept_columns::lemma_over(row, cols, cols[a].0);
        lemma_place_apart(cols, a);
    }
    assert forall|name: Text|
        (forall|a: int| 0 <= a < cols.len() ==> (#[trigger] cols[a]).0 != name)
            implies #[trigger] value_at(
        over(row, cols),
        name,
    ) == value_at(row, name) by {
        opentide_semantics::kept_columns::lemma_over(row, cols, name);
        lemma_place_none(cols, name);
    }
}

// ---- What one node makes of a table
/// Whether `to` has the rows of `from` in some places, each with these windows beside its columns.
pub open spec fn batch_made(
    s: Hunted,
    batch: Seq<Window>,
    found: Seq<Value>,
    from: Flow,
    to: Flow,
    which: Seq<int>,
) -> bool {
    &&& to == (Flow { rows: to.rows, ..from })
    &&& is_order(which, from.rows.len())
    &&& to.rows.len() == from.rows.len()
    &&& forall|i: int|
        0 <= i < to.rows.len() ==> (#[trigger] to.rows[i]).rank == from.rows[which[i]].rank
    &&& forall|i: int, name: Text|
        0 <= i < to.rows.len() && !is_ours(name) && !is_window(batch, name) ==> #[trigger] value_at(
            to.rows[i].cols,
            name,
        ) == value_at(from.rows[which[i]].cols, name)
    &&& forall|a: int|
        0 <= a < batch.len() ==> window_held(s, #[trigger] batch[a], found, from, to, which)
}

/// The same for some places.
pub open spec fn batch_step(
    s: Hunted,
    batch: Seq<Window>,
    found: Seq<Value>,
    from: Flow,
    to: Flow,
) -> bool {
    exists|which: Seq<int>| #[trigger] batch_made(s, batch, found, from, to, which)
}

/// The same, as what one plan makes of another.
pub open spec fn batched(of: Hunting, batch: Seq<Window>, k: Knows, l: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        {
            let s = hunted(ground(w), of);
            batch_step(s, batch, found, flow_of(s, k, rows), flow_of(s, l, out))
        }
}

/// Whether the draft's aggregates are those of some windows of one reach, each with a column of the
/// hunt's own. The least and the greatest are only of the whole table.
pub open spec fn batch_of(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    aggs: Seq<Aggregate>,
    batch: Seq<Window>,
    frame: Frame,
) -> bool {
    &&& aggs.len() == batch.len()
    &&& forall|a: int|
        0 <= a < batch.len() ==> aggregates(
            names,
            of,
            terms,
            (#[trigger] aggs[a]).formal(),
            batch[a],
        )
    &&& forall|a: int|
        0 <= a < batch.len() ==> {
            &&& (#[trigger] batch[a]).so_far == frame is Rows
            &&& batch[a].gives is Min || batch[a].gives is Max ==> !batch[a].so_far
            &&& starts(batch[a].column@, "$table"@)
        }
    &&& forall|a: int, b: int|
        0 <= a < b < batch.len() ==> (#[trigger] batch[a]).column@ != (
        #[trigger] batch[b]).column@
}

/// A column of an aggregate over the table is none of the lowering's own, and none that an order
/// is made of.
pub proof fn lemma_table_column(name: Text)
    requires
        starts(name, "$table"@),
    ensures
        !is_ours(name),
        !is_plain(name),
{
    reveal_strlit("$table");
    assert(name.take(6)[0] == '$');
    assert(name[0] == '$');
}

/// What a node makes of nothing new: the table itself.
pub proof fn lemma_nothing_batched(s: Hunted, found: Seq<Value>, f: Flow)
    ensures
        batch_step(s, Seq::empty(), found, f, f),
{
    let which = Seq::new(f.rows.len(), |i: int| i);
    assert(is_order(which, f.rows.len()));
    assert(batch_made(s, Seq::empty(), found, f, f, which));
}

/// What `over` makes of a table: the keys of a `group` become columns, and then the node.
pub open spec fn put_then_batched(of: Hunting, batch: Seq<Window>, k: Knows, l: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        {
            let s = hunted(ground(w), of);
            exists|some: Tuples| #[trigger]
                beside(s, k, l, rows, some) && batch_step(
                    s,
                    batch,
                    found,
                    flow_of(s, l, some),
                    flow_of(s, l, out),
                )
        }
}

/// Columns of the lowering's own set beside a table are a step that makes no window.
pub proof fn lemma_beside_step(
    s: Hunted,
    k: Knows,
    l: Knows,
    found: Seq<Value>,
    rows: Tuples,
    some: Tuples,
)
    requires
        beside(s, k, l, rows, some),
    ensures
        batch_step(s, Seq::empty(), found, flow_of(s, k, rows), flow_of(s, l, some)),
{
    let from = flow_of(s, k, rows);
    let to = flow_of(s, l, some);
    let which = Seq::new(rows.len(), |i: int| i);
    assert(is_order(which, from.rows.len()));
    assert forall|i: int, name: Text|
        0 <= i < to.rows.len() && !is_ours(name) && !is_window(Seq::<Window>::empty(), name)
            implies #[trigger] value_at(
        to.rows[i].cols,
        name,
    ) == value_at(from.rows[which[i]].cols, name) by {
        assert(value_at(some[i].row, name) == value_at(rows[i].row, name));
    }
    assert forall|i: int| 0 <= i < to.rows.len() implies (#[trigger] to.rows[i]).rank
        == from.rows[which[i]].rank by {}
    assert(batch_made(s, Seq::empty(), found, from, to, which));
}

/// A table is beside itself.
pub proof fn lemma_beside_itself(s: Hunted, k: Knows, rows: Tuples)
    ensures
        beside(s, k, k, rows, rows),
{
}

/// The frame of the windows of one reach: the whole table, or the rows up to each.
pub open spec fn reach_of(so_far: bool) -> FrameOf {
    FrameOf {
        rows: if so_far {
            (None, Some(0int))
        } else {
            (None, None)
        },
        span: None,
    }
}

/// The places that the frame of one row holds.
pub open spec fn near_of(so_far: bool, turn: Seq<int>, i: int) -> Seq<int> {
    if so_far {
        turn.take(i + 1)
    } else {
        turn
    }
}

/// What each window of a node gives for each of its rows.
#[verifier::spinoff_prover]
proof fn lemma_window_each(
    w: World,
    s: Hunted,
    found: Seq<Value>,
    list: Seq<means::Aggregate>,
    batch: Seq<Window>,
    so_far: bool,
    order: Seq<By>,
    made: Seq<AggregateOf>,
    rows: Tuples,
    from: Flow,
    placed: Seq<Placed>,
    turn: Seq<int>,
    at: Scope,
)
    requires
        plain(at),
        list.len() == batch.len(),
        made.len() == list.len(),
        forall|a: int|
            0 <= a < list.len() ==> #[trigger] made[a] == opentide_semantics::meaning::agg(
                w,
                list[a],
            ),
        forall|a: int| 0 <= a < batch.len() ==> is_agg(w, s, batch[a], found, #[trigger] list[a]),
        forall|a: int|
            0 <= a < batch.len() ==> {
                &&& (#[trigger] batch[a]).so_far == so_far
                &&& batch[a].gives is Min || batch[a].gives is Max ==> !batch[a].so_far
            },
        from.rows.len() == rows.len(),
        forall|k: int| 0 <= k < rows.len() ==> (#[trigger] from.rows[k]).cols == rows[k].row,
        placed.len() == rows.len(),
        turn == numbers(placed),
        is_order(turn, rows.len()),
    ensures
        forall|i: int, a: int|
            0 <= i < rows.len() && 0 <= a < list.len() ==> {
                &&& #[trigger] windowed(
                    w.env,
                    made[a],
                    reach_of(so_far),
                    order,
                    rows,
                    placed,
                    i,
                    at.part(1).site,
                    at.part(3).part(placed[i].row as nat),
                ) matches Ok(v) && given_over(
                    s,
                    batch[a],
                    found,
                    from,
                    near_of(so_far, turn, i),
                    v,
                )
            },
{
    let n = rows.len();
    let frame = reach_of(so_far);
    assert forall|i: int, a: int| 0 <= i < n && 0 <= a < list.len() implies {
        &&& #[trigger] windowed(
            w.env,
            made[a],
            frame,
            order,
            rows,
            placed,
            i,
            at.part(1).site,
            at.part(3).part(placed[i].row as nat),
        ) matches Ok(v) && given_over(s, batch[a], found, from, near_of(so_far, turn, i), v)
    } by {
        assert forall|k: int| 0 <= k < n implies (#[trigger] placed[k]).row == turn[k] && 0
            <= turn[k] < n by {}
        let one = at.part(3).part(placed[i].row as nat);
        assert(plain(one));
        assert(made[a] == opentide_semantics::meaning::agg(w, list[a]));
        assert(is_agg(w, s, batch[a], found, list[a]));
        lemma_one_windowed(
            w,
            s,
            batch[a],
            found,
            list[a],
            so_far,
            order,
            rows,
            from,
            placed,
            turn,
            i,
            at.part(1).site,
            one,
        );
    }
}

/// A `window` node over no rows.
#[verifier::spinoff_prover]
proof fn lemma_window_none(
    w: World,
    s: Hunted,
    found: Seq<Value>,
    rows: Tuples,
    known: Knows,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    made: Seq<AggregateOf>,
    batch: Seq<Window>,
    at: Scope,
)
    requires
        rows.len() == 0,
        by.terms.len() == 0,
    ensures
        window(w.env, rows, by, order, frame, None, None, made, at) matches Ok(out) && batch_step(
            s,
            batch,
            found,
            flow_of(s, known, rows),
            flow_of(s, known, out),
        ),
{
    lemma_one_group(by, rows, at.part(0), 0);
    reveal(window);
    let got = window(w.env, rows, by, order, frame, None, None, made, at);
    let from = flow_of(s, known, rows);
    let out = Seq::<Tuple>::empty();
    assert(got matches Ok(t) && t =~= out);
    let to = flow_of(s, known, got->Ok_0);
    let which = Seq::<int>::empty();
    assert(to.rows =~= from.rows);
    assert forall|a: int| 0 <= a < batch.len() implies window_held(
        s,
        #[trigger] batch[a],
        found,
        from,
        to,
        which,
    ) by {
        assert(is_order(which, 0));
        assert(window_in(s, batch[a], found, from, to, which, which));
    }
    assert(batch_made(s, batch, found, from, to, which));
}

/// A `window` node whose every window gives a value for every row.
#[verifier::spinoff_prover]
proof fn lemma_window_made(
    w: World,
    s: Hunted,
    found: Seq<Value>,
    known: Knows,
    by: KeyedBy,
    order: Seq<By>,
    made: Seq<AggregateOf>,
    batch: Seq<Window>,
    so_far: bool,
    rows: Tuples,
    placed: Seq<Placed>,
    at: Scope,
)
    requires
        neat(known),
        known.keys is By,
        rows.len() > 0,
        made.len() == batch.len(),
        forall|a: int| 0 <= a < batch.len() ==> (#[trigger] made[a]).agg.name == batch[a].column@,
        forall|a: int|
            0 <= a < batch.len() ==> {
                &&& (#[trigger] batch[a]).so_far == so_far
                &&& starts(batch[a].column@, "$table"@)
            },
        forall|a: int, b: int|
            0 <= a < b < batch.len() ==> (#[trigger] batch[a]).column@ != (
            #[trigger] batch[b]).column@,
        placed.len() == rows.len(),
        is_order(numbers(placed), rows.len()),
        in_turn_of(flow_of(s, known, rows), numbers(placed)),
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(
            Groups {
                groups: seq![
                    Group { values: Seq::empty(), rows: Seq::new(rows.len(), |i: int| i) },
                ],
                alone: Seq::empty(),
            },
        ),
        ordered(w.env, order, rows, Seq::new(rows.len(), |i: int| i), at.part(1)) == Ok::<
            Seq<Placed>,
            Stop,
        >(placed),
        parts(rows, placed, None, None, at.part(2)) == Ok::<Seq<Seq<Placed>>, Stop>(seq![placed]),
        forall|i: int, a: int|
            0 <= i < rows.len() && 0 <= a < batch.len() ==> {
                &&& #[trigger] windowed(
                    w.env,
                    made[a],
                    reach_of(so_far),
                    order,
                    rows,
                    placed,
                    i,
                    at.part(1).site,
                    at.part(3).part(placed[i].row as nat),
                ) matches Ok(v) && given_over(
                    s,
                    batch[a],
                    found,
                    flow_of(s, known, rows),
                    near_of(so_far, numbers(placed), i),
                    v,
                )
            },
    ensures
        window(w.env, rows, by, order, reach_of(so_far), None, None, made, at) matches Ok(out)
            && batch_step(
            s,
            batch,
            found,
            flow_of(s, known, rows),
            flow_of(s, known, out),
        ),
{
    hide(opentide_semantics::nodes::windowed);
    hide(window_value);
    hide(given_over);
    let n = rows.len();
    let m = batch.len();
    let frame = reach_of(so_far);
    let turn = numbers(placed);
    let from = flow_of(s, known, rows);
    let value = |i: int, a: int|
        windowed(
            w.env,
            made[a],
            frame,
            order,
            rows,
            placed,
            i,
            at.part(1).site,
            at.part(3).part(placed[i].row as nat),
        )->Ok_0;
    let cols = |i: int| Seq::new(made.len(), |a: int| (made[a].agg.name, value(i, a)));
    let row_made = |i: int|
        Tuple { row: over(rows[placed[i].row].row, cols(i)), ..rows[placed[i].row] };
    let out = Seq::new(n, row_made);
    lemma_window_output(w, by, order, frame, made, rows, placed, out, value, at);
    assert forall|i: int| 0 <= i < n implies #[trigger] out[i] == set_columns(
        rows,
        turn,
        batch,
        value,
        i,
    ) by {
        assert(turn[i] == placed[i].row);
        assert forall|a: int| 0 <= a < m implies (#[trigger] cols(i)[a]) == (
            batch[a].column@,
            value(i, a),
        ) by {
            assert(made[a].agg.name == batch[a].column@);
        }
        assert(cols(i) =~= Seq::new(batch.len(), |a: int| (batch[a].column@, value(i, a))));
    }
    assert forall|i: int, a: int| 0 <= i < n && 0 <= a < batch.len() implies given_over(
        s,
        #[trigger] batch[a],
        found,
        from,
        if so_far {
            turn.take(i + 1)
        } else {
            turn
        },
        #[trigger] value(i, a),
    ) by {
        assert(near_of(so_far, turn, i) == if so_far {
            turn.take(i + 1)
        } else {
            turn
        });
        assert(windowed(
            w.env,
            made[a],
            frame,
            order,
            rows,
            placed,
            i,
            at.part(1).site,
            at.part(3).part(placed[i].row as nat),
        ) is Ok);
    }
    lemma_batch_output(s, batch, found, known, rows, turn, so_far, value, out);
}

/// The rows of a `window` node with no key in the order of the table.
#[verifier::spinoff_prover]
proof fn lemma_window_order(
    w: World,
    s: Hunted,
    rows: Tuples,
    known: Knows,
    by: KeyedBy,
    keys: Seq<means::OrderKey>,
    at: Scope,
) -> (placed: Seq<Placed>)
    requires
        plain(at),
        rows.len() > 0,
        neat(known),
        known.keys matches Ordering::By(of) && of.len() == keys.len(),
        directions(w.env, keys) == ways_of(s, known),
        forall|here: Scope, k: int|
            0 <= k < keys.len() ==> #[trigger] gives(
                w,
                keys[k].by,
                here,
                rank_of(s, known, here.row)[k],
            ),
    ensures
        ordered(
            w.env,
            opentide_semantics::meaning::by(w, keys),
            rows,
            Seq::new(rows.len(), |i: int| i),
            at.part(1),
        ) == Ok::<Seq<Placed>, Stop>(placed),
        parts(rows, placed, None, None, at.part(2)) == Ok::<Seq<Seq<Placed>>, Stop>(seq![placed]),
        placed.len() == rows.len(),
        is_order(numbers(placed), rows.len()),
        in_turn_of(flow_of(s, known, rows), numbers(placed)),
{
    let n = rows.len();
    let order = opentide_semantics::meaning::by(w, keys);
    let all = Seq::new(n, |i: int| i);
    let here = at.part(1);
    let values = |row: Record| rank_of(s, known, row);
    let good = |row: Record| true;
    assert forall|one: Scope, k: int|
        within(one, here) && good(one.row) && 0 <= k < keys.len() implies #[trigger] gives(
        w,
        keys[k].by,
        one,
        values(one.row)[k],
    ) by {
        assert(gives(w, keys[k].by, one, rank_of(s, known, one.row)[k]));
    }
    assert(all_good(rows, good)) by {
        reveal(all_good);
    }
    assert forall|row: Record| #[trigger] values(row).len() == keys.len() by {}
    lemma_ordered_places(w, keys, rows, here, here, values, good);
    let read = read_places(w.env, rows, here, values);
    let placed = sorted(read, by_places(order));
    lemma_sorted_reads(w.env, rows, here, values, order);
    let turn = numbers(placed);
    assert(turn.len() == n);
    assert(is_order(turn, n));
    lemma_by_ways(w, keys);
    assert(is_sorted(rows, turn, directions(w.env, keys), values)) by {
        lemma_sorted_turn(w, keys, rows, placed, values);
    }
    assert(in_turn_of(flow_of(s, known, rows), turn)) by {
        lemma_in_turn(s, known, rows, turn);
    }
    assert(ordered(w.env, order, rows, all, here) == Ok::<Seq<Placed>, Stop>(placed));
    lemma_one_part(rows, placed, at.part(2));
    placed
}

/// A `window` with no key, over an order that a table has, and over aggregates of some windows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_window_rows(
    w: World,
    s: Hunted,
    found: Seq<Value>,
    rows: Tuples,
    known: Knows,
    by: KeyedBy,
    keys: Seq<means::OrderKey>,
    so_far: bool,
    list: Seq<means::Aggregate>,
    batch: Seq<Window>,
    at: Scope,
)
    requires
        plain(at),
        by.terms.len() == 0,
        neat(known),
        known.keys matches Ordering::By(of) && of.len() == keys.len(),
        directions(w.env, keys) == ways_of(s, known),
        forall|here: Scope, k: int|
            0 <= k < keys.len() ==> #[trigger] gives(
                w,
                keys[k].by,
                here,
                rank_of(s, known, here.row)[k],
            ),
        list.len() == batch.len(),
        forall|a: int| 0 <= a < batch.len() ==> is_agg(w, s, batch[a], found, #[trigger] list[a]),
        forall|a: int|
            0 <= a < batch.len() ==> {
                &&& (#[trigger] batch[a]).so_far == so_far
                &&& batch[a].gives is Min || batch[a].gives is Max ==> !batch[a].so_far
                &&& starts(batch[a].column@, "$table"@)
            },
        forall|a: int, b: int|
            0 <= a < b < batch.len() ==> (#[trigger] batch[a]).column@ != (
            #[trigger] batch[b]).column@,
    ensures
        window(
            w.env,
            rows,
            by,
            opentide_semantics::meaning::by(w, keys),
            FrameOf {
                rows: if so_far {
                    (None, Some(0int))
                } else {
                    (None, None)
                },
                span: None,
            },
            None,
            None,
            opentide_semantics::meaning::aggs(w, list),
            at,
        ) matches Ok(out) && batch_step(
            s,
            batch,
            found,
            flow_of(s, known, rows),
            flow_of(s, known, out),
        ),
{
    hide(opentide_semantics::nodes::windowed);
    hide(window_value);
    let n = rows.len();
    let order = opentide_semantics::meaning::by(w, keys);
    let frame = reach_of(so_far);
    let made = opentide_semantics::meaning::aggs(w, list);
    let m = list.len();
    assert(made.len() == m) by {
        reveal(opentide_semantics::meaning::aggs);
    }
    assert forall|a: int| 0 <= a < m implies #[trigger] made[a] == opentide_semantics::meaning::agg(
        w,
        list[a],
    ) by {
        reveal(opentide_semantics::meaning::aggs);
        reveal(opentide_semantics::meaning::agg);
    }
    lemma_one_group(by, rows, at.part(0), n);
    if n == 0 {
        lemma_window_none(w, s, found, rows, known, by, order, frame, made, batch, at);
        return;
    }
    let placed = lemma_window_order(w, s, rows, known, by, keys, at);
    let turn = numbers(placed);
    let from = flow_of(s, known, rows);
    assert forall|a: int| 0 <= a < m implies (#[trigger] made[a]).agg == list[a] by {
        assert(made[a] == opentide_semantics::meaning::agg(w, list[a]));
        reveal(opentide_semantics::meaning::agg);
    }
    lemma_window_each(w, s, found, list, batch, so_far, order, made, rows, from, placed, turn, at);
    lemma_window_made(w, s, found, known, by, order, made, batch, so_far, rows, placed, at);
}

/// The aggregate of a window for one row of the node.
#[verifier::spinoff_prover]
proof fn lemma_one_windowed(
    w: World,
    s: Hunted,
    window: Window,
    found: Seq<Value>,
    m: means::Aggregate,
    so_far: bool,
    order: Seq<By>,
    rows: Tuples,
    from: Flow,
    placed: Seq<Placed>,
    turn: Seq<int>,
    i: int,
    turns: Site,
    at: Scope,
)
    requires
        is_agg(w, s, window, found, m),
        window.so_far == so_far,
        window.gives is Min || window.gives is Max ==> !window.so_far,
        plain(at),
        from.rows.len() == rows.len(),
        forall|k: int| 0 <= k < rows.len() ==> (#[trigger] from.rows[k]).cols == rows[k].row,
        placed.len() == rows.len(),
        is_order(turn, rows.len()),
        forall|k: int|
            0 <= k < rows.len() ==> (#[trigger] placed[k]).row == turn[k] && 0 <= turn[k]
                < rows.len(),
        0 <= i < rows.len(),
    ensures
        ({
            let frame = FrameOf {
                rows: if so_far {
                    (None, Some(0int))
                } else {
                    (None, None)
                },
                span: None,
            };
            let near = if so_far {
                turn.take(i + 1)
            } else {
                turn
            };
            let made = opentide_semantics::meaning::agg(w, m);
            &&& windowed(w.env, made, frame, order, rows, placed, i, turns, at) matches Ok(v)
                && given_over(s, window, found, from, near, v)
        }),
{
    let frame = FrameOf {
        rows: if so_far {
            (None, Some(0int))
        } else {
            (None, None)
        },
        span: None,
    };
    let near = if so_far {
        turn.take(i + 1)
    } else {
        turn
    };
    let made = opentide_semantics::meaning::agg(w, m);
    assert(made.agg == m) by {
        reveal(opentide_semantics::meaning::agg);
    }
    assert(framed(frame, rows, placed, i, at.part(0)) == Ok::<Seq<int>, Stop>(near)) by {
        if so_far {
            assert(placed.subrange(0, i + 1).map_values(|p: Placed| p.row) =~= near);
        } else {
            assert(placed.subrange(0, rows.len() as int).map_values(|p: Placed| p.row) =~= near);
        }
    }
    assert forall|k: int| 0 <= k < near.len() implies 0 <= #[trigger] near[k] < rows.len() by {
        assert(near[k] == turn[k]);
        assert(placed[k].row == turn[k]);
    }
    assert(plain(at.part(1)));
    lemma_agg_value(w, s, window, found, m, rows, from, near, turns, at.part(1));
}

/// A row of a table with the values of some windows beside its columns.
pub open spec fn set_columns(
    rows: Tuples,
    turn: Seq<int>,
    batch: Seq<Window>,
    value: spec_fn(int, int) -> Value,
    i: int,
) -> Tuple {
    Tuple {
        row: over(
            rows[turn[i]].row,
            Seq::new(batch.len(), |a: int| (batch[a].column@, value(i, a))),
        ),
        ..rows[turn[i]]
    }
}

/// One row with the columns of some windows set: every other column and the keys of the order
/// read as before.
#[verifier::spinoff_prover]
proof fn lemma_batch_row(
    s: Hunted,
    batch: Seq<Window>,
    known: Knows,
    row: Record,
    set: Record,
    after: Record,
)
    requires
        neat(known),
        known.keys is By,
        after == over(row, set),
        set.len() == batch.len(),
        forall|a: int| 0 <= a < batch.len() ==> (#[trigger] set[a]).0 == batch[a].column@,
        forall|a: int|
            0 <= a < batch.len() ==> starts((#[trigger] batch[a]).column@, "$table"@),
        forall|a: int, b: int|
            0 <= a < b < batch.len() ==> (#[trigger] batch[a]).column@ != (
            #[trigger] batch[b]).column@,
    ensures
        row_of(s, known, after).rank == row_of(s, known, row).rank,
        forall|name: Text|
            !is_window(batch, name) ==> #[trigger] value_at(after, name) == value_at(row, name),
        forall|a: int|
            0 <= a < set.len() ==> value_at(after, (#[trigger] set[a]).0) == set[a].1,
{
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        assert(set[a].0 == batch[a].column@ && set[b].0 == batch[b].column@);
    }
    lemma_set_over(row, set);
    assert forall|name: Text| !is_window(batch, name) implies #[trigger] value_at(after, name)
        == value_at(row, name) by {
        assert forall|a: int| 0 <= a < set.len() implies (#[trigger] set[a]).0 != name by {
            assert(set[a].0 == batch[a].column@);
        }
    }
    assert forall|a: int| 0 <= a < set.len() implies value_at(after, (#[trigger] set[a]).0)
        == set[a].1 by {}
    assert(rank_of(s, known, after) =~= rank_of(s, known, row)) by {
        let order_keys = known.keys->By_0;
        assert forall|k: int| 0 <= k < order_keys.len() implies #[trigger] column(
            Value::Map(after),
            order_keys[k].0,
        ) == column(Value::Map(row), order_keys[k].0) by {
            let name = order_keys[k].0;
            assert(is_ours(name) || is_plain(name));
            assert forall|a: int| 0 <= a < set.len() implies (#[trigger] set[a]).0 != name by {
                assert(set[a].0 == batch[a].column@);
                lemma_table_column(batch[a].column@);
            }
            opentide_semantics::kept_columns::lemma_over(row, set, name);
            lemma_place_none(set, name);
            assert forall|at: int| 0 <= at <= name.len() implies same_under(
                after,
                row,
                #[trigger] name.take(at),
            ) by {
                let part = name.take(at);
                assert forall|a: int| 0 <= a < set.len() implies (#[trigger] set[a]).0
                    != part by {
                    assert(set[a].0 == batch[a].column@);
                    lemma_table_column(batch[a].column@);
                    if set[a].0 == part {
                        reveal_strlit("$table");
                        assert(name.take("$table"@.len() as int) =~= part.take(
                            "$table"@.len() as int,
                        ));
                        lemma_table_column(part);
                        assert(name[0] == part[0]);
                    }
                }
                opentide_semantics::kept_columns::lemma_over(row, set, part);
                lemma_place_none(set, part);
            }
            lemma_same_column(after, row, name);
        }
    }
}

/// Rows in an order of the table, each with what its windows give there, are what a node makes.
#[verifier::spinoff_prover]
proof fn lemma_batch_output(
    s: Hunted,
    batch: Seq<Window>,
    found: Seq<Value>,
    known: Knows,
    rows: Tuples,
    turn: Seq<int>,
    so_far: bool,
    value: spec_fn(int, int) -> Value,
    out: Tuples,
)
    requires
        neat(known),
        known.keys is By,
        is_order(turn, rows.len()),
        in_turn_of(flow_of(s, known, rows), turn),
        out.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] out[i] == set_columns(rows, turn, batch, value, i),
        forall|a: int|
            0 <= a < batch.len() ==> (#[trigger] batch[a]).so_far == so_far && starts(
                batch[a].column@,
                "$table"@,
            ),
        forall|a: int, b: int|
            0 <= a < b < batch.len() ==> (#[trigger] batch[a]).column@ != (
            #[trigger] batch[b]).column@,
        forall|i: int, a: int|
            0 <= i < rows.len() && 0 <= a < batch.len() ==> given_over(
                s,
                #[trigger] batch[a],
                found,
                flow_of(s, known, rows),
                if so_far {
                    turn.take(i + 1)
                } else {
                    turn
                },
                #[trigger] value(i, a),
            ),
    ensures
        batch_step(s, batch, found, flow_of(s, known, rows), flow_of(s, known, out)),
{
    let n = rows.len();
    let from = flow_of(s, known, rows);
    let to = flow_of(s, known, out);
    let cols = |i: int| Seq::new(batch.len(), |a: int| (batch[a].column@, value(i, a)));
    assert forall|i: int| 0 <= i < n implies {
        &&& (#[trigger] to.rows[i]).rank == from.rows[turn[i]].rank
        &&& forall|name: Text|
            !is_window(batch, name) ==> #[trigger] value_at(to.rows[i].cols, name) == value_at(
                from.rows[turn[i]].cols,
                name,
            )
        &&& forall|a: int|
            0 <= a < batch.len() ==> value_at(to.rows[i].cols, (#[trigger] batch[a]).column@)
                == value(i, a)
    } by {
        assert(out[i] == set_columns(rows, turn, batch, value, i));
        assert(0 <= turn[i] < n);
        lemma_batch_row(s, batch, known, rows[turn[i]].row, Seq::new(
            batch.len(),
            |a: int| (batch[a].column@, value(i, a)),
        ), out[i].row);
        assert(to.rows[i] == row_of(s, known, out[i].row));
        assert(from.rows[turn[i]] == row_of(s, known, rows[turn[i]].row));
        assert forall|a: int| 0 <= a < batch.len() implies value_at(
            to.rows[i].cols,
            (#[trigger] batch[a]).column@,
        ) == value(i, a) by {
            let set = Seq::new(batch.len(), |a: int| (batch[a].column@, value(i, a)));
            assert(set[a] == (batch[a].column@, value(i, a)));
        }
    }
    assert forall|i: int, name: Text|
        0 <= i < to.rows.len() && !is_ours(name) && !is_window(batch, name)
            implies #[trigger] value_at(
        to.rows[i].cols,
        name,
    ) == value_at(from.rows[turn[i]].cols, name) by {
        assert(to.rows[i].rank == from.rows[turn[i]].rank);
    }
    assert forall|a: int| 0 <= a < batch.len() implies window_held(
        s,
        #[trigger] batch[a],
        found,
        from,
        to,
        turn,
    ) by {
        let one_window = batch[a];
        if one_window.so_far {
            assert forall|i: int, p: int|
                #![trigger to.rows[i], turn[p]]
                0 <= i < to.rows.len() && 0 <= p < turn.len() && turn[p] == turn[i] implies {
                let near = if one_window.so_far {
                    turn.take(p + 1)
                } else {
                    turn
                };
                window_value(s, one_window, found, from, near) matches Some(x) ==> value_at(
                    to.rows[i].cols,
                    one_window.column@,
                ) == x
            } by {
                assert(p == i) by {
                    if p < i {
                        assert(turn[p] != turn[i]);
                    }
                    if i < p {
                        assert(turn[i] != turn[p]);
                    }
                }
                assert(to.rows[i].rank == from.rows[turn[i]].rank);
                assert(value_at(to.rows[i].cols, batch[a].column@) == value(i, a));
                assert(given_over(s, batch[a], found, from, turn.take(i + 1), value(i, a)));
            }
            assert(window_in(s, one_window, found, from, to, turn, turn));
        } else {
            assert forall|i: int| 0 <= i < to.rows.len() implies window_whole(
                s,
                one_window,
                found,
                from,
                (#[trigger] to.rows[i]).cols,
            ) by {
                let near = if so_far {
                    turn.take(i + 1)
                } else {
                    turn
                };
                assert(value_at(to.rows[i].cols, batch[a].column@) == value(i, a));
                assert(given_over(s, batch[a], found, from, near, value(i, a)));
            }
        }
    }
    assert(batch_made(s, batch, found, from, to, turn));
}

/// Whether two rows have the same under a name.
pub open spec fn same_under(a: Record, b: Record, name: Text) -> bool {
    value_at(a, name) == value_at(b, name) && holds(a, name) == holds(b, name)
}

proof fn lemma_place_within(r: Record, name: Text)
    ensures
        place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_place_within(r.drop_last(), name);
    }
}

/// A column reads the same in two rows that have the same under the name and under what it
/// starts with.
proof fn lemma_same_column(a: Record, b: Record, name: Text)
    requires
        forall|at: int| 0 <= at <= name.len() ==> same_under(a, b, #[trigger] name.take(at)),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    assert(same_under(a, b, name.take(name.len() as int)));
    assert(name.take(name.len() as int) =~= name);
    lemma_same_below(a, b, name, name.len());
    reveal(column);
}

proof fn lemma_same_below(a: Record, b: Record, name: Text, most: nat)
    requires
        forall|at: int| 0 <= at <= name.len() ==> same_under(a, b, #[trigger] name.take(at)),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        assert(same_under(a, b, name.take(at)));
        lemma_place_within(a, name.take(at));
        lemma_place_within(b, name.take(at));
        lemma_same_below(a, b, name, at as nat);
    }
}

/// Whether these are the rows of a table in its order.
pub open spec fn in_turn_of(f: Flow, turn: Seq<int>) -> bool {
    super::meaning::in_turn(f, turn)
}

proof fn lemma_in_turn(s: Hunted, known: Knows, rows: Tuples, turn: Seq<int>)
    requires
        is_order(turn, rows.len()),
        is_sorted(rows, turn, ways_of(s, known), |row: Record| rank_of(s, known, row)),
    ensures
        in_turn_of(flow_of(s, known, rows), turn),
{
    let f = flow_of(s, known, rows);
    assert forall|i: int, j: int| 0 <= i < j < turn.len() implies
        !(#[trigger] crate::told::rows::stands(
        f.ways,
        super::meaning::keys_of(f.rows[turn[i]].rank),
        super::meaning::keys_of(f.rows[turn[j]].rank),
        f.ways.len(),
    ) is After) by {
        assert(0 <= turn[i] < rows.len() && 0 <= turn[j] < rows.len());
        assert(super::meaning::keys_of(f.rows[turn[i]].rank) =~= as_keys(
            rank_of(s, known, rows[turn[i]].row),
        ));
        assert(super::meaning::keys_of(f.rows[turn[j]].rank) =~= as_keys(
            rank_of(s, known, rows[turn[j]].row),
        ));
    }
}

proof fn lemma_by_ways(w: World, keys: Seq<means::OrderKey>)
    ensures
        opentide_semantics::meaning::by(w, keys).len() == keys.len(),
{
    reveal(opentide_semantics::meaning::by);
}

proof fn lemma_sorted_turn(
    w: World,
    keys: Seq<means::OrderKey>,
    rows: Tuples,
    placed: Seq<Placed>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        placed.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] placed[i]).place == as_keys(
                values(rows[placed[i].row].row),
            ),
        forall|i: int, j: int|
            0 <= i < j < rows.len() ==> !(opentide_semantics::keys::places(
                opentide_semantics::meaning::by(w, keys),
                (#[trigger] placed[i]).place,
                (#[trigger] placed[j]).place,
                opentide_semantics::meaning::by(w, keys).len(),
            ) is After),
    ensures
        is_sorted(rows, numbers(placed), directions(w.env, keys), values),
{
    let found = numbers(placed);
    let order = opentide_semantics::meaning::by(w, keys);
    assert forall|i: int, j: int| 0 <= i < j < placed.len() implies !(by_places(order)(
        #[trigger] placed[i],
        #[trigger] placed[j],
    ) is After) by {}
    crate::told::rows::lemma_placed_sorted(w, keys, rows, values, placed, found);
}

/// With nothing before or after that parts them, the rows of a group are one part.
proof fn lemma_one_part(table: Tuples, rows: Seq<Placed>, at: Scope)
    ensures
        parts(table, rows, None, None, at) == Ok::<Seq<Seq<Placed>>, Stop>(seq![rows]),
    decreases rows.len(),
{
    if rows.len() == 0 {
        assert(rows =~= Seq::empty());
    } else {
        lemma_one_part(table, rows.drop_last(), at);
        assert(rows.drop_last().push(rows.last()) =~= rows);
        assert(seq![rows.drop_last()].drop_last().push(rows.drop_last().push(rows.last()))
            =~= seq![rows]);
    }
}

/// The rows of a window of one group whose aggregates all have values.
proof fn lemma_window_output(
    w: World,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    aggs: Seq<AggregateOf>,
    table: Tuples,
    placed: Seq<Placed>,
    out: Tuples,
    value: spec_fn(int, int) -> Value,
    at: Scope,
)
    requires
        table.len() > 0,
        placed.len() == table.len(),
        out.len() == table.len(),
        grouped_by(by, table, at.part(0), table.len()) == Ok::<Groups, Stop>(
            Groups {
                groups: seq![
                    Group { values: Seq::empty(), rows: Seq::new(table.len(), |i: int| i) },
                ],
                alone: Seq::empty(),
            },
        ),
        ordered(w.env, order, table, Seq::new(table.len(), |i: int| i), at.part(1)) == Ok::<
            Seq<Placed>,
            Stop,
        >(placed),
        parts(table, placed, None, None, at.part(2)) == Ok::<Seq<Seq<Placed>>, Stop>(seq![placed]),
        forall|i: int, a: int|
            0 <= i < table.len() && 0 <= a < aggs.len() ==> #[trigger] windowed(
                w.env,
                aggs[a],
                frame,
                order,
                table,
                placed,
                i,
                at.part(1).site,
                at.part(3).part(placed[i].row as nat),
            ) == Ok::<Value, Stop>(value(i, a)),
        forall|i: int|
            0 <= i < table.len() ==> #[trigger] out[i] == (Tuple {
                row: over(
                    table[placed[i].row].row,
                    Seq::new(aggs.len(), |a: int| (aggs[a].agg.name, value(i, a))),
                ),
                ..table[placed[i].row]
            }),
    ensures
        window(w.env, table, by, order, frame, None, None, aggs, at) == Ok::<Tuples, Stop>(out),
{
    let n = table.len();
    let m = aggs.len();
    reveal(window);
    broadcast use opentide_semantics::reading::each_row_same;

    let row_of = |i: int|
        match each(
            m,
            |a: int|
                windowed(
                    w.env,
                    aggs[a],
                    frame,
                    order,
                    table,
                    placed,
                    i,
                    at.part(1).site,
                    at.part(3).part(placed[i].row as nat),
                ),
        ) {
            Err(stop) => Err(stop),
            Ok(values) => {
                let t = table[placed[i].row];
                Ok(
                    seq![
                        Tuple {
                            row: over(
                                t.row,
                                Seq::new(m, |a: int| (aggs[a].agg.name, values[a])),
                            ),
                            ..t
                        },
                    ],
                )
            },
        };
    assert forall|i: int| 0 <= i < n implies #[trigger] row_of(i) == Ok::<Tuples, Stop>(
        seq![out[i]],
    ) by {
        let f = |a: int|
            windowed(
                w.env,
                aggs[a],
                frame,
                order,
                table,
                placed,
                i,
                at.part(1).site,
                at.part(3).part(placed[i].row as nat),
            );
        lemma_each(m, f);
        assert forall|a: int| 0 <= a < m implies (#[trigger] f(a)) == Ok::<Value, Stop>(
            value(i, a),
        ) by {}
        let values = each(m, f)->Ok_0;
        assert forall|a: int| 0 <= a < m implies #[trigger] values[a] == value(i, a) by {
            assert(f(a) == Ok::<Value, Stop>(values[a]));
        }
        assert(Seq::new(m, |a: int| (aggs[a].agg.name, values[a])) =~= Seq::new(
            m,
            |a: int| (aggs[a].agg.name, value(i, a)),
        ));
    }
    crate::told::windowed::lemma_each_row_ones(n, row_of, |i: int| out[i]);
    assert(Seq::new(n, |i: int| out[i]) =~= out);
    reveal_with_fuel(each_row, 2);
    assert(Seq::<Tuple>::empty() + out =~= out);
}

/// The node that `over` writes makes of a table what its windows say.
#[verifier::spinoff_prover]
pub proof fn lemma_window_makes(
    to: formal::Json,
    bare: formal::Json,
    mid: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    known: Knows,
    order: Order,
    frame: Frame,
    so_far: bool,
    aggs: Seq<Aggregate>,
    batch: Seq<Window>,
)
    requires
        dressed(to, bare),
        is_node(
            bare,
            "window"@,
            seq![
                ("input"@, mid),
                ("partition"@, crate::made::each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
                ("frame"@, frame.formal()),
                ("aggs"@, crate::made::each(aggs)),
            ],
        ),
        orders(order, names, of, known),
        neat(known),
        frame == if so_far {
            Frame::Rows(None, Some(0i64))
        } else {
            Frame::All
        },
        batch_of(names, of, terms, aggs, batch, frame),
    ensures
        makes(to, mid, names, terms, batched(of, batch, known, known)),
{
    reveal(makes);
    let does = batched(of, batch, known, known);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(w, terms, found)
            implies #[trigger] made_at(w, p, at, mid, found, does) by {
        reveal_strlit("node");
        reveal_strlit("window");
        reveal_strlit("input");
        reveal_strlit("partition");
        reveal_strlit("order");
        reveal_strlit("frame");
        reveal_strlit("aggs");
        reveal_strlit("reset");
        reveal_strlit("missing_key");
        reveal_strlit("list_key");
        let s = hunted(ground(w), of);
        lemma_dressed_plan(to, bare, p);
        let members = seq![
            ("input"@, mid),
            ("partition"@, crate::made::each(Seq::<Term>::empty())),
            ("order"@, order.formal()),
            ("frame"@, frame.formal()),
            ("aggs"@, crate::made::each(aggs)),
        ];
        lemma_node(bare, "window"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "partition"@ && members[2].0
            == "order"@ && members[3].0 == "frame"@ && members[4].0 == "aggs"@);
        assert(get(bare, "input"@) == Some(mid));
        assert(get(bare, "partition"@) == Some(
            crate::made::each(Seq::<Term>::empty()),
        ));
        assert(get(bare, "order"@) == Some(order.formal()));
        assert(get(bare, "frame"@) == Some(frame.formal()));
        assert(get(bare, "aggs"@) == Some(crate::made::each(aggs)));
        assert(get(bare, "reset"@) is None);
        assert(get(bare, "missing_key"@) is None);
        assert(get(bare, "list_key"@) is None);
        lemma_window_says(bare, p);
        if let means::Plan::Window {
            input,
            partition,
            order: ordering,
            frame: reach,
            before,
            after,
            aggs: list,
        } = p {
            let here = at.part(0);
            assert(plain(here));
            assert(says_plan(mid, *input));
            if let Ok(rows) = gives_table(w, *input, here) {
                opentide_semantics::equation::window_is(w, p, at);
                lemma_order(order, ordering);
                let keys = ordering->Set_0;
                assert(orders(order, names, of, known));
                assert(directions(w.env, keys) == ways_of(s, known));
                assert forall|one: Scope, k: int| 0 <= k < keys.len() implies #[trigger] gives(
                    w,
                    keys[k].by,
                    one,
                    rank_of(s, known, one.row)[k],
                ) by {
                    assert(crate::made::nodes::says_order_key(order_key(order.0@[k]), keys[k]));
                    lemma_order_key(order.0@[k], keys[k]);
                    assert(worth(w, order.0@[k].0, one, rank_of(s, known, one.row)[k]));
                }
                lemma_frame(frame, reach);
                let frame_by = opentide_semantics::meaning::frame(w, reach);
                assert(frame_by == (FrameOf {
                    rows: if so_far {
                        (None, Some(0int))
                    } else {
                        (None, None)
                    },
                    span: None,
                })) by {
                    reveal(opentide_semantics::meaning::frame);
                }
                let by = opentide_semantics::meaning::keyed(w, partition);
                assert(by.terms.len() == 0) by {
                    reveal(opentide_semantics::meaning::keyed);
                    reveal(opentide_semantics::meaning::reads);
                }
                assert(opentide_semantics::meaning::ordering(w, ordering)
                    == opentide_semantics::meaning::by(w, keys)) by {
                    reveal(opentide_semantics::meaning::ordering);
                }
                assert(opentide_semantics::meaning::says(w, before) is None
                    && opentide_semantics::meaning::says(w, after) is None) by {
                    reveal(opentide_semantics::meaning::says);
                }
                let said = crate::made::each(aggs);
                assert(said matches formal::Json::List(all) && all.len() == aggs.len()
                    && forall|a: int| 0 <= a < all.len() ==> #[trigger] all[a] == aggs[a].formal());
                assert(aggregates_say(said, list));
                assert(list.len() == aggs.len());
                assert forall|a: int| 0 <= a < list.len() implies says_aggregate(
                    aggs[a].formal(),
                    #[trigger] list[a],
                ) by {
                    assert(said->List_0[a] == aggs[a].formal());
                }
                assert forall|a: int| 0 <= a < batch.len() implies is_agg(
                    w,
                    s,
                    batch[a],
                    found,
                    #[trigger] list[a],
                ) by {
                    assert(aggregates(names, of, terms, aggs[a].formal(), batch[a]));
                    lemma_is_agg(
                        w,
                        names,
                        of,
                        terms,
                        found,
                        aggs[a].formal(),
                        batch[a],
                        list[a],
                    );
                }
                assert(plain(at.part(9)));
                lemma_window_rows(
                    w,
                    s,
                    found,
                    rows,
                    known,
                    by,
                    keys,
                    so_far,
                    list,
                    batch,
                    at.part(9),
                );
            }
            assert(says_plan(mid, *input) && gives_table(w, *input, here) == gives_table(
                w,
                *input,
                here,
            ));
        }
    }
}

// ---- The windows of one level and one reach
/// Whether `batch` is the windows of a level and a reach that are before `i`, and `ids` where.
pub open spec fn taken_of(
    windows: Seq<Window>,
    levels: Seq<usize>,
    level: usize,
    so_far: bool,
    i: int,
    batch: Seq<Window>,
    ids: Seq<int>,
) -> bool {
    &&& batch.len() == ids.len()
    &&& forall|a: int|
        0 <= a < ids.len() ==> 0 <= #[trigger] ids[a] < i && batch[a] == windows[ids[a]]
            && levels[ids[a]] == level && windows[ids[a]].so_far == so_far
    &&& forall|a: int, b: int| 0 <= a < b < ids.len() ==> #[trigger] ids[a] < #[trigger] ids[b]
    &&& forall|k: int|
        0 <= k < i && #[trigger] levels[k] == level && windows[k].so_far == so_far
            ==> exists|a: int|
            0 <= a < ids.len() && #[trigger] ids[a] == k
}

pub proof fn lemma_picked_more(
    windows: Seq<Window>,
    levels: Seq<usize>,
    level: usize,
    so_far: bool,
    i: int,
    batch: Seq<Window>,
    ids: Seq<int>,
)
    requires
        taken_of(windows, levels, level, so_far, i, batch, ids),
        0 <= i,
        levels[i] == level,
        windows[i].so_far == so_far,
    ensures
        taken_of(windows, levels, level, so_far, i + 1, batch.push(windows[i]), ids.push(i)),
{
    let (more, there) = (batch.push(windows[i]), ids.push(i));
    assert forall|a: int| 0 <= a < there.len() implies 0 <= #[trigger] there[a] < i + 1 && more[a]
        == windows[there[a]] && levels[there[a]] == level && windows[there[a]].so_far == so_far by {
        if a < ids.len() {
            assert(there[a] == ids[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < there.len() implies #[trigger] there[a]
        < #[trigger] there[b] by {
        assert(there[a] == ids[a]);
        if b < ids.len() {
            assert(there[b] == ids[b]);
        }
    }
    assert forall|k: int|
        0 <= k < i + 1 && #[trigger] levels[k] == level && windows[k].so_far == so_far
            implies exists|
        a: int,
    | 0 <= a < there.len() && #[trigger] there[a] == k by {
        if k < i {
            let a = choose|a: int| 0 <= a < ids.len() && #[trigger] ids[a] == k;
            assert(there[a] == k);
        } else {
            assert(there[ids.len() as int] == k);
        }
    }
}

pub proof fn lemma_picked_same(
    windows: Seq<Window>,
    levels: Seq<usize>,
    level: usize,
    so_far: bool,
    i: int,
    batch: Seq<Window>,
    ids: Seq<int>,
)
    requires
        taken_of(windows, levels, level, so_far, i, batch, ids),
        !(levels[i] == level && windows[i].so_far == so_far),
    ensures
        taken_of(windows, levels, level, so_far, i + 1, batch, ids),
{
}

/// The aggregates of the windows that were picked are a batch.
pub proof fn lemma_picked_batch(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    aggs: Seq<Aggregate>,
    windows: Seq<Window>,
    levels: Seq<usize>,
    level: usize,
    so_far: bool,
    frame: Frame,
    batch: Seq<Window>,
    ids: Seq<int>,
)
    requires
        taken_of(windows, levels, level, so_far, windows.len() as int, batch, ids),
        windows_read(windows),
        aggs.len() == batch.len(),
        forall|a: int|
            0 <= a < aggs.len() ==> aggregates(
                names,
                of,
                terms,
                (#[trigger] aggs[a]).formal(),
                batch[a],
            ),
        so_far == frame is Rows,
    ensures
        batch_of(names, of, terms, aggs, batch, frame),
{
    assert forall|a: int| 0 <= a < batch.len() implies {
        &&& (#[trigger] batch[a]).so_far == so_far
        &&& batch[a].gives is Min || batch[a].gives is Max ==> !batch[a].so_far
        &&& starts(batch[a].column@, "$table"@)
    } by {
        assert(0 <= ids[a] < windows.len());
        assert(batch[a] == windows[ids[a]]);
    }
    assert forall|a: int, b: int| 0 <= a < b < batch.len() implies (#[trigger] batch[a]).column@
        != (#[trigger] batch[b]).column@ by {
        assert(ids[a] < ids[b]);
        assert(0 <= ids[a] < windows.len() && 0 <= ids[b] < windows.len());
        assert(batch[a] == windows[ids[a]] && batch[b] == windows[ids[b]]);
    }
}

/// An aggregate of the draft, as `table_wide` makes it.
pub proof fn lemma_made_aggregate(j: formal::Json, bare: formal::Json, window: Window, gives: Agg)
    requires
        bare == aggregate_json(window.column@, gives),
        match window.gives {
            Whole::Count => gives is Rows,
            Whole::Sum => gives is Sum,
            Whole::Mean => gives is Avg,
            Whole::Min => gives is Min,
            Whole::Max => gives is Max,
        },
        if window.gives is Sum {
            put_in(bare, "empty"@, formal::Json::Int(0), j)
        } else {
            j == bare
        },
    ensures
        agg_is(j, window, gives.reads()),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("empty");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    let members = bare->Object_0;
    assert(gives.says().1 =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(gives.says().0 == word_of(window.gives));
    assert(members.len() == if gives.reads() is Some {
        3int
    } else {
        2
    });
    assert(members[0] == ("name"@, formal::Json::Str(window.column@)));
    assert(members[1] == ("agg"@, formal::Json::Str(word_of(window.gives))));
    lemma_there(members, 0);
    lemma_there(members, 1);
    if let Some(read) = gives.reads() {
        assert(members[2] == ("of"@, read.formal()));
        lemma_there(members, 2);
    }
    lemma_absent(members);
    assert forall|k: Seq<char>|
        k != "name"@ && k != "agg"@ && (k != "of"@ || gives.reads() is None) implies #[trigger] get(
        bare,
        k,
    ) is None by {
        assert forall|i: int| 0 <= i < members.len() implies (#[trigger] members[i]).0 != k by {}
    }
}

// ---- A node of a level
/// The keys made columns and then a node over them are what `over` makes.
pub proof fn lemma_put_and_batched(
    to: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    batch: Seq<Window>,
    k: Knows,
    l: Knows,
)
    requires
        makes(mid, from, names, terms, puts_beside(of, k, l)),
        makes(to, mid, names, terms, batched(of, batch, l, l)),
    ensures
        makes(to, from, names, terms, put_then_batched(of, batch, k, l)),
{
    let (first, then, both) = (
        puts_beside(of, k, l),
        batched(of, batch, l, l),
        put_then_batched(of, batch, k, l),
    );
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] then(
            w,
            found,
            some,
            out,
        ) implies both(w, found, rows, out) by {
        assert(beside(hunted(ground(w), of), k, l, rows, some));
    }
    lemma_then(to, mid, from, names, terms, first, then, both);
}

/// No aggregates change nothing.
pub proof fn lemma_unchanged(
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    batch: Seq<Window>,
    k: Knows,
)
    requires
        batch.len() == 0,
    ensures
        makes(from, from, names, terms, put_then_batched(of, batch, k, k)),
{
    let does = put_then_batched(of, batch, k, k);
    assert forall|w: World, found: Seq<Value>, rows: Tuples| #[trigger]
        does(w, found, rows, rows) by {
        let s = hunted(ground(w), of);
        assert(batch =~= Seq::<Window>::empty());
        lemma_beside_itself(s, k, rows);
        lemma_nothing_batched(s, found, flow_of(s, k, rows));
    }
    lemma_itself(from, names, terms, does);
}

/// Two steps more, the first of which makes no window.
pub proof fn lemma_two_steps(
    to: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    windows: Seq<Window>,
    steps: Seq<nat>,
    m: nat,
    k0: Knows,
    k: Knows,
    l: Knows,
    batch: Seq<Window>,
    ids: Seq<int>,
)
    requires
        makes(mid, from, names, terms, done(of, windows, steps, m, k0, k)),
        makes(to, mid, names, terms, put_then_batched(of, batch, k, l)),
        is_step(windows, steps, m + 1, batch, ids),
        forall|j: int| 0 <= j < windows.len() ==> #[trigger] steps[j] != m,
        steps.len() == windows.len(),
        forall|j: int| 0 <= j < windows.len() ==>
            starts((#[trigger] windows[j]).column@, "$table"@),
    ensures
        makes(to, from, names, terms, done(of, windows, steps, m + 2, k0, l)),
{
    let (first, then, both) = (
        done(of, windows, steps, m, k0, k),
        put_then_batched(of, batch, k, l),
        done(of, windows, steps, m + 2, k0, l),
    );
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] then(
            w,
            found,
            some,
            out,
        ) implies both(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        let put = choose|put: Tuples| #[trigger]
            beside(s, k, l, some, put) && batch_step(
                s,
                batch,
                found,
                flow_of(s, l, put),
                flow_of(s, l, out),
            );
        let none = Seq::<Window>::empty();
        lemma_beside_step(s, k, l, found, some, put);
        assert(is_step(windows, steps, m, none, Seq::empty())) by {
            assert forall|j: int| 0 <= j < windows.len() && #[trigger] steps[j] == m implies exists|
                a: int,
            | 0 <= a < Seq::<int>::empty().len() && #[trigger] Seq::<int>::empty()[a] == j by {
                assert(steps[j] != m);
            }
        }
        lemma_one_more(
            s,
            windows,
            found,
            steps,
            m,
            flow_of(s, k0, rows),
            flow_of(s, k, some),
            flow_of(s, l, put),
            none,
            Seq::empty(),
        );
        lemma_one_more(
            s,
            windows,
            found,
            steps,
            m + 1,
            flow_of(s, k0, rows),
            flow_of(s, l, put),
            flow_of(s, l, out),
            batch,
            ids,
        );
    }
    lemma_then(to, mid, from, names, terms, first, then, both);
}

/// The two nodes of a level are its four steps.
pub proof fn lemma_level(
    to: formal::Json,
    second: formal::Json,
    first: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    windows: Seq<Window>,
    levels: Seq<usize>,
    level: usize,
    steps: Seq<nat>,
    k0: Knows,
    k1: Knows,
    k2: Knows,
    k3: Knows,
    whole: Seq<Window>,
    whole_ids: Seq<int>,
    run: Seq<Window>,
    run_ids: Seq<int>,
)
    requires
        makes(first, from, names, terms, done(of, windows, steps, (4 * level) as nat, k0, k1)),
        makes(second, first, names, terms, put_then_batched(of, whole, k1, k2)),
        makes(to, second, names, terms, put_then_batched(of, run, k2, k3)),
        windows_read(windows),
        levels.len() == windows.len(),
        steps == Seq::new(
            windows.len(),
            |k: int|
                (4 * levels[k] + if windows[k].so_far {
                    3int
                } else {
                    1int
                }) as nat,
        ),
        taken_of(windows, levels, level, false, windows.len() as int, whole, whole_ids),
        taken_of(windows, levels, level, true, windows.len() as int, run, run_ids),
    ensures
        makes(to, from, names, terms, done(of, windows, steps, (4 * level + 4) as nat, k0, k3)),
{
    let m = (4 * level) as nat;
    assert forall|j: int| 0 <= j < windows.len() implies #[trigger] steps[j] != m && steps[j] != m
        + 2 by {}
    lemma_picked_step(windows, levels, level, false, steps, m + 1, whole, whole_ids);
    lemma_picked_step(windows, levels, level, true, steps, m + 3, run, run_ids);
    lemma_two_steps(
        second,
        first,
        from,
        names,
        terms,
        of,
        windows,
        steps,
        m,
        k0,
        k1,
        k2,
        whole,
        whole_ids,
    );
    lemma_two_steps(
        to,
        second,
        from,
        names,
        terms,
        of,
        windows,
        steps,
        m + 2,
        k0,
        k2,
        k3,
        run,
        run_ids,
    );
}

proof fn lemma_picked_step(
    windows: Seq<Window>,
    levels: Seq<usize>,
    level: usize,
    so_far: bool,
    steps: Seq<nat>,
    m: nat,
    batch: Seq<Window>,
    ids: Seq<int>,
)
    requires
        taken_of(windows, levels, level, so_far, windows.len() as int, batch, ids),
        levels.len() == windows.len(),
        steps == Seq::new(
            windows.len(),
            |k: int|
                (4 * levels[k] + if windows[k].so_far {
                    3int
                } else {
                    1int
                }) as nat,
        ),
        m == 4 * level + if so_far {
            3int
        } else {
            1int
        },
    ensures
        is_step(windows, steps, m, batch, ids),
{
    assert forall|a: int| 0 <= a < ids.len() implies 0 <= #[trigger] ids[a] < windows.len()
        && batch[a] == windows[ids[a]] && steps[ids[a]] == m by {}
    assert forall|k: int| 0 <= k < windows.len() && #[trigger] steps[k] == m implies exists|a: int|
        0 <= a < ids.len() && #[trigger] ids[a] == k by {
        assert(levels[k] == level && windows[k].so_far == so_far);
    }
}

// ---- One step after another
/// Whether the tables go from `from` to `to` in the first `m` steps of the windows.
pub open spec fn made_upto(
    s: Hunted,
    windows: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    m: nat,
    from: Flow,
    to: Flow,
) -> bool {
    exists|tables: Seq<Flow>| #[trigger]
        tables_upto(s, windows, found, steps, m, tables) && tables[0] == from && tables.last() == to
}

pub open spec fn tables_upto(
    s: Hunted,
    windows: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    m: nat,
    tables: Seq<Flow>,
) -> bool {
    &&& tables.len() == m + 1
    &&& forall|t: nat|
        t < m ==> #[trigger] stepped(
            s,
            windows,
            found,
            steps,
            t,
            tables[t as int],
            tables[t as int + 1],
        )
}

/// The same, as what one plan makes of another.
pub open spec fn done(
    of: Hunting,
    windows: Seq<Window>,
    steps: Seq<nat>,
    m: nat,
    k: Knows,
    l: Knows,
) -> spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        {
            let s = hunted(ground(w), of);
            made_upto(s, windows, found, steps, m, flow_of(s, k, rows), flow_of(s, l, out))
        }
}

/// No step has made nothing yet.
pub proof fn lemma_none_made(
    of: Hunting,
    windows: Seq<Window>,
    steps: Seq<nat>,
    k: Knows,
)
    ensures
        forall|w: World, found: Seq<Value>, rows: Tuples| #[trigger]
            done(of, windows, steps, 0, k, k)(w, found, rows, rows),
{
    assert forall|w: World, found: Seq<Value>, rows: Tuples| #[trigger]
        done(of, windows, steps, 0, k, k)(w, found, rows, rows) by {
        let s = hunted(ground(w), of);
        let f = flow_of(s, k, rows);
        assert(tables_upto(s, windows, found, steps, 0, seq![f]));
    }
}

/// Whether the windows at `ids` of a list are `batch`, and are those of the step `m`.
pub open spec fn is_step(
    windows: Seq<Window>,
    steps: Seq<nat>,
    m: nat,
    batch: Seq<Window>,
    ids: Seq<int>,
) -> bool {
    &&& ids.len() == batch.len()
    &&& forall|a: int|
        0 <= a < ids.len() ==> 0 <= #[trigger] ids[a] < windows.len() && batch[a] == windows[ids[a]]
            && steps[ids[a]] == m
    &&& forall|k: int|
        0 <= k < windows.len() && #[trigger] steps[k] == m ==> exists|a: int|
            0 <= a < ids.len() && #[trigger] ids[a] == k
}

/// One node more is one step more.
pub proof fn lemma_one_more(
    s: Hunted,
    windows: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    m: nat,
    from: Flow,
    mid: Flow,
    to: Flow,
    batch: Seq<Window>,
    ids: Seq<int>,
)
    requires
        made_upto(s, windows, found, steps, m, from, mid),
        batch_step(s, batch, found, mid, to),
        is_step(windows, steps, m, batch, ids),
        steps.len() == windows.len(),
        forall|k: int| 0 <= k < windows.len() ==>
            starts((#[trigger] windows[k]).column@, "$table"@),
    ensures
        made_upto(s, windows, found, steps, m + 1, from, to),
{
    let tables = choose|tables: Seq<Flow>| #[trigger]
        tables_upto(s, windows, found, steps, m, tables) && tables[0] == from && tables.last()
            == mid;
    let which = choose|which: Seq<int>| #[trigger] batch_made(s, batch, found, mid, to, which);
    assert(one_step(s, windows, found, steps, m, mid, to, which)) by {
        assert forall|i: int, name: Text|
            0 <= i < to.rows.len() && (seen(name) || is_window(windows, name)) && !set_in(
                windows,
                steps,
                m,
                name,
            ) implies #[trigger] value_at(to.rows[i].cols, name) == value_at(
            mid.rows[which[i]].cols,
            name,
        ) by {
            if is_window(windows, name) {
                let k = choose|k: int|
                    0 <= k < windows.len() && (#[trigger] windows[k]).column@ == name;
                lemma_table_column(windows[k].column@);
            }
            assert(!is_ours(name)) by {
                reveal_strlit("$time");
            }
            if is_window(batch, name) {
                let a = choose|a: int| 0 <= a < batch.len()
                    && (#[trigger] batch[a]).column@ == name;
                assert(0 <= ids[a] < windows.len());
                assert(windows[ids[a]].column@ == name && steps[ids[a]] == m);
            }
        }
        assert forall|k: int| 0 <= k < windows.len() && steps[k] == m implies window_held(
            s,
            #[trigger] windows[k],
            found,
            mid,
            to,
            which,
        ) by {
            let a = choose|a: int| 0 <= a < ids.len() && #[trigger] ids[a] == k;
            assert(batch[a] == windows[k]);
        }
    }
    let more = tables.push(to);
    assert(tables_upto(s, windows, found, steps, m + 1, more)) by {
        assert forall|t: nat| t < m + 1 implies #[trigger] stepped(
            s,
            windows,
            found,
            steps,
            t,
            more[t as int],
            more[t as int + 1],
        ) by {
            if t < m {
                assert(more[t as int] == tables[t as int] && more[t as int + 1] == tables[t as int
                    + 1]);
                assert(stepped(
                    s,
                    windows,
                    found,
                    steps,
                    t,
                    tables[t as int],
                    tables[t as int + 1],
                ));
            } else {
                assert(more[t as int] == mid && more[t as int + 1] == to);
            }
        }
    }
    assert(more[0] == from && more.last() == to);
}

/// Once every window has had its step, and after those that it reads, the tables are those of
/// `meaning::rows::widened`.
pub proof fn lemma_all_made(
    s: Hunted,
    windows: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    m: nat,
    from: Flow,
    to: Flow,
)
    requires
        made_upto(s, windows, found, steps, m, from, to),
        steps.len() == windows.len(),
        forall|k: int| 0 <= k < windows.len() ==> #[trigger] steps[k] < m,
        forall|k: int, j: int|
            0 <= k < windows.len() && 0 <= j < windows.len() && #[trigger] reads_window(
                windows,
                k,
                j,
            ) ==> steps[j] < steps[k],
    ensures
        widened(s, windows, found, from, to),
{
    let tables = choose|tables: Seq<Flow>| #[trigger]
        tables_upto(s, windows, found, steps, m, tables)
            && tables[0] == from && tables.last() == to;
    assert(made_in(s, windows, found, steps, tables)) by {
        assert forall|k: int| 0 <= k < windows.len() implies #[trigger] steps[k] + 1
            < tables.len() by {}
        assert forall|t: nat| t + 1 < tables.len() implies #[trigger] stepped(
            s,
            windows,
            found,
            steps,
            t,
            tables[t as int],
            tables[t as int + 1],
        ) by {}
    }
}

} // verus!
