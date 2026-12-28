//! Keys and orders of rows (specs/mir.md, "Keys, order and frames").
//!
//! A node's terms and predicates come here as functions of what they read
//! ([`Reads`], [`Says`]), so that the rules of a node stand apart from how a
//! term gets its value (`meaning.rs`). Rows are spoken of by their numbers in
//! the node's input.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::sorted;
#[cfg(verus_keep_ghost)]
use crate::number::{fraction, whole};
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// A term, by what it reads.
pub type Reads = spec_fn(Scope) -> Fate<Value>;

/// A predicate, by what it reads.
pub type Says = spec_fn(Scope) -> Fate<Truth>;

/// The names of columns and their terms.
pub type Sets = Seq<(Text, Reads)>;

/// The key options of a node, and its keys' terms.
pub ghost struct KeyedBy {
    /// The terms.
    pub terms: Seq<Reads>,
    /// What a missing key does.
    pub missing: MissingKey,
    /// What a key of several values does.
    pub list: ListKey,
}

/// A key's values, or that its row stands alone: "it matches no other row and
/// stays".
pub type RowKey = Option<Seq<Value>>;

/// The values as keys: two rows are together when these are equal.
pub open spec fn as_keys(values: Seq<Value>) -> Seq<Key> {
    values.map_values(|v: Value| key(v))
}

/// Each way to take one value of every column.
pub open spec fn product(columns: Seq<Seq<Value>>) -> Seq<Seq<Value>>
    decreases columns.len(),
{
    if columns.len() == 0 {
        seq![Seq::empty()]
    } else {
        let last = columns.last();
        product(columns.drop_last()).map_values(
            |front: Seq<Value>| last.map_values(|v: Value| front.push(v)),
        ).flatten()
    }
}

/// A value as a `group` or a `payload` shows it: "a whole number that fits an
/// `int` as that `int`, also inside a list or a map".
pub open spec fn with_ints(v: Value) -> Value
    decreases v,
{
    match v {
        Value::Real(_) => match whole(v) {
            Some(n) => Value::Int(n),
            None => v,
        },
        Value::List(items) => Value::List(
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        with_ints(items[i])
                    } else {
                        Value::Missing
                    },
            ),
        ),
        Value::Map(items) => Value::Map(
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        (items[i].0, with_ints(items[i].1))
                    } else {
                        (Seq::empty(), Value::Missing)
                    },
            ),
        ),
        _ => v,
    }
}

/// A value shown with its whole numbers as `int`s is the same key, and is no value or a
/// list of one exactly when the value was.
pub proof fn lemma_ints_are_the_same_key(v: Value)
    ensures
        key(with_ints(v)) == key(v),
        with_ints(v) is Missing <==> v is Missing,
        one(v) == v ==> one(with_ints(v)) == with_ints(v),
    decreases v,
{
    match v {
        Value::Real(r) => {
            reveal_with_fuel(one, 2);
            let (n, d) = fraction(v);
            if d > 0 && n % d == 0 {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
                assert(n / d * d == n) by (nonlinear_arith)
                    requires
                        n == d * (n / d) + n % d,
                        n % d == 0,
                ;
            }
        },
        Value::List(items) => {
            assert forall|i: int| 0 <= i < items.len() implies key(with_ints(#[trigger] items[i]))
                == key(items[i]) by {
                lemma_ints_are_the_same_key(items[i]);
            }
            let shown = with_ints(v)->List_0;
            assert(shown.len() == items.len());
            if items.len() == 1 {
                assert(shown[0] == with_ints(items[0]));
                lemma_one_is_settled(v);
            } else {
                assert(key(with_ints(v))->List_0 =~= key(v)->List_0);
            }
        },
        Value::Map(items) => {
            assert forall|i: int| 0 <= i < items.len() implies key(
                with_ints((#[trigger] items[i]).1),
            ) == key(items[i].1) by {
                lemma_ints_are_the_same_key(items[i].1);
            }
            assert(key(with_ints(v))->Map_0 =~= key(v)->Map_0);
        },
        _ => {},
    }
}

/// The keys once each: "the row is in the group of each different element".
pub open spec fn different_keys(all: Seq<Seq<Value>>) -> Seq<Seq<Value>>
    decreases all.len(),
{
    if all.len() == 0 {
        all
    } else {
        let before = different_keys(all.drop_last());
        if exists|i: int|
            0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(all.last()) {
            before
        } else {
            before.push(all.last())
        }
    }
}

/// Whether one of a key's values is `missing`.
pub open spec fn lacks(values: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < values.len() && (#[trigger] values[i]) is Missing
}

/// The values a key's one is taken from: "`list_key`".
pub open spec fn choices(v: Value, list: ListKey) -> Seq<Value> {
    match (one(v), list) {
        (Value::List(_), ListKey::Missing) => seq![Value::Missing],
        (Value::List(items), ListKey::Each | ListKey::Every) => if items.len() == 0 {
            seq![Value::Missing]
        } else {
            items.map_values(|x: Value| one(x))
        },
        (v, _) => seq![v],
    }
}

/// The keys of a row whose key terms have these values.
pub open spec fn keys_of(by: KeyedBy, values: Seq<Value>) -> Seq<RowKey> {
    let ways = product(values.map_values(|v: Value| choices(v, by.list)));
    // "`every`: as `each`, with repeats counted."
    let found = if by.list is Every {
        ways
    } else {
        different_keys(ways)
    };
    match by.missing {
        // "Missing is a value like any other, equal to itself."
        MissingKey::Same => found.map_values(|k: Seq<Value>| Some(k)),
        // "A row with a missing key is not in the result, nor read."
        MissingKey::Drop => found.filter(|k: Seq<Value>| !lacks(k)).map_values(
            |k: Seq<Value>| Some(k),
        ),
        MissingKey::Alone => found.map_values(
            |k: Seq<Value>|
                if lacks(k) {
                    None
                } else {
                    Some(k)
                },
        ),
    }
}

/// The values of some terms.
pub open spec fn read_all(terms: Seq<Reads>, at: Scope) -> Fate<Seq<Value>> {
    each(terms.len(), |i: int| (terms[i])(at.part(i as nat)))
}

/// The keys of a row.
pub open spec fn row_keys(by: KeyedBy, at: Scope) -> Fate<Seq<RowKey>> {
    match read_all(by.terms, at) {
        Ok(values) => Ok(keys_of(by, values)),
        Err(stop) => Err(stop),
    }
}

/// Rows with one key.
pub ghost struct Group {
    /// The key's values.
    pub values: Seq<Value>,
    /// The numbers of its rows.
    pub rows: Seq<int>,
}

/// The rows of a table by key.
pub ghost struct Groups {
    /// Those that are together.
    pub groups: Seq<Group>,
    /// Those that stand alone.
    pub alone: Seq<int>,
}

/// With one more row in the group of its key.
pub open spec fn joined_by(groups: Seq<Group>, values: Seq<Value>, row: int) -> Seq<Group>
    decreases groups.len(),
{
    if groups.len() == 0 {
        seq![Group { values, rows: seq![row] }]
    } else if as_keys(groups.last().values) == as_keys(values) {
        groups.drop_last().push(Group { rows: groups.last().rows.push(row), ..groups.last() })
    } else {
        joined_by(groups.drop_last(), values, row).push(groups.last())
    }
}

/// With a row in the group of each of its keys.
pub open spec fn with_row(g: Groups, keys: Seq<RowKey>, row: int) -> Groups
    decreases keys.len(),
{
    if keys.len() == 0 {
        g
    } else {
        let before = with_row(g, keys.drop_last(), row);
        match keys.last() {
            None => Groups { alone: before.alone.push(row), ..before },
            Some(values) => Groups { groups: joined_by(before.groups, values, row), ..before },
        }
    }
}

/// The first `n` rows by key.
pub open spec fn grouped_by(by: KeyedBy, rows: Table, at: Scope, n: nat) -> Fate<Groups>
    decreases n,
{
    if n == 0 {
        Ok(Groups { groups: Seq::empty(), alone: Seq::empty() })
    } else {
        let i = (n - 1) as nat;
        match grouped_by(by, rows, at, i) {
            Err(stop) => Err(stop),
            Ok(before) => match row_keys(by, at.on(i, rows[i as int].row)) {
                Err(Stop::Row) => Ok(before),
                Err(stop) => Err(stop),
                Ok(keys) => Ok(with_row(before, keys, i as int)),
            },
        }
    }
}

/// A part of an order.
pub ghost struct By {
    /// The term.
    pub term: Reads,
    /// Its direction.
    pub dir: Dir,
    /// Where a missing value stands.
    pub missing: Place,
}

/// What a row is ordered by.
pub open spec fn place_of(order: Seq<By>, at: Scope) -> Fate<Seq<Key>> {
    match read_all(order.map_values(|b: By| b.term), at) {
        Ok(values) => Ok(as_keys(values)),
        Err(stop) => Err(stop),
    }
}

/// Which of two rows comes first, by the parts of the order below `n`: "rows
/// equal on all of it are **tied**".
pub open spec fn places(order: Seq<By>, a: Seq<Key>, b: Seq<Key>, n: nat) -> Order
    decreases n,
{
    if n == 0 || n > order.len() {
        Order::Tied
    } else {
        let i = n - 1;
        let by = order[i];
        let here = match (a[i] is Missing, b[i] is Missing) {
            (true, true) => Order::Tied,
            (true, false) => if by.missing is First {
                Order::Before
            } else {
                Order::After
            },
            (false, true) => if by.missing is First {
                Order::After
            } else {
                Order::Before
            },
            (false, false) => if by.dir is Desc {
                turned(keys(a[i], b[i]))
            } else {
                keys(a[i], b[i])
            },
        };
        then(places(order, a, b, i as nat), here)
    }
}

/// A row, and what it is ordered by.
pub ghost struct Placed {
    /// Its number.
    pub row: int,
    /// Its place.
    pub place: Seq<Key>,
}

/// Some rows of a table in order. "A node that must tell them apart lets the
/// engine pick one order of them, the same throughout the node": one order of
/// all rows of the table, at the node's own site.
pub open spec fn ordered(e: Env, order: Seq<By>, table: Table, rows: Seq<int>, at: Scope) -> Fate<
    Seq<Placed>,
> {
    let picked = in_picked_order(e, table, rows, at);
    match each_row(
        picked.len(),
        |k: int|
            match place_of(order, at.on(picked[k] as nat, table[picked[k]].row)) {
                Ok(place) => Ok(seq![Placed { row: picked[k], place }]),
                Err(stop) => Err(stop),
            },
    ) {
        Ok(found) => Ok(
            sorted(found, |a: Placed, b: Placed| places(order, a.place, b.place, order.len())),
        ),
        Err(stop) => Err(stop),
    }
}

/// How often a row stands among some.
pub open spec fn times_in(rows: Seq<int>, row: int) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        times_in(rows.drop_last(), row) + if rows.last() == row {
            1nat
        } else {
            0
        }
    }
}

/// Some rows as an order has them, each as often as it stands among them: a
/// `list_key` of `every` counts a row "once per element, repeats included".
pub open spec fn as_ordered(order: Seq<int>, rows: Seq<int>) -> Seq<int>
    decreases order.len(),
{
    if order.len() == 0 {
        Seq::empty()
    } else {
        as_ordered(order.drop_last(), rows) + Seq::new(
            times_in(rows, order.last()),
            |k: int| order.last(),
        )
    }
}

/// Some rows of a table in the order the engine picks.
pub open spec fn in_picked_order(e: Env, table: Table, rows: Seq<int>, at: Scope) -> Seq<int> {
    as_ordered(picked(e, at.site, table.len()), rows)
}

/// The rows for which a predicate is true: "a filter keeps a row when its
/// predicate is `true`".
pub open spec fn passing(says: Says, table: Table, rows: Seq<int>, at: Scope) -> Fate<Seq<int>> {
    each_row(
        rows.len(),
        |k: int|
            match says(at.on(rows[k] as nat, table[rows[k]].row)) {
                Ok(Truth::True) => Ok(seq![rows[k]]),
                Ok(_) => Ok(Seq::empty()),
                Err(stop) => Err(stop),
            },
    )
}

/// The numbers of all rows of a table.
pub open spec fn all_rows(table: Table) -> Seq<int> {
    Seq::new(table.len(), |i: int| i)
}

/// The rows with these numbers.
pub open spec fn those(table: Table, rows: Seq<int>) -> Table {
    rows.map_values(|i: int| table[i])
}

/// How far `b` is from `a`, as a fraction, when both are times, durations or
/// numbers.
pub open spec fn distance(a: Value, b: Value) -> Option<(int, int)> {
    let ((n, d), (m, e)) = (fraction(one(a)), fraction(one(b)));
    match (one(a), one(b)) {
        (Value::Time(_), Value::Time(_)) => Some((m - n, 1)),
        (Value::Duration(_), Value::Duration(_)) => Some((m - n, 1)),
        (Value::Int(_) | Value::Real(_), Value::Int(_) | Value::Real(_)) => Some(
            (m * d - n * e, d * e),
        ),
        _ => None,
    }
}

/// Whether a limit is of the kind that the distance from this value has: "a
/// duration in the first two cases, a number in the last".
pub open spec fn measures(limit: Value, a: Value) -> bool {
    match one(a) {
        Value::Time(_) | Value::Duration(_) => one(limit) is Duration,
        Value::Int(_) | Value::Real(_) => one(limit) is Int || one(limit) is Real,
        _ => false,
    }
}

/// How far `b` is from `a`, for a limit to be held against: "one of the other
/// kind measures nothing".
pub open spec fn measured(a: Value, b: Value, limit: Value) -> Option<(int, int)> {
    if measures(limit, a) {
        distance(a, b)
    } else {
        None
    }
}

/// A distance without its sign.
pub open spec fn size(away: (int, int)) -> (int, int) {
    if away.0 < 0 {
        (-away.0, away.1)
    } else {
        away
    }
}

/// How a distance stands to a limit.
pub open spec fn against(away: (int, int), limit: Value) -> Order {
    let (n, d) = fraction(one(limit));
    numbers(away.0 * d, n * away.1)
}

/// Whether a distance is past a limit: "`edge` says what a distance equal to
/// the limit does".
pub open spec fn past(away: (int, int), limit: Value, edge: Option<Edge>) -> bool {
    match against(size(away), limit) {
        Order::Before => false,
        Order::Tied => edge == Some(Edge::Splits),
        Order::After => true,
    }
}

/// Whether the first end of a window belongs to it.
pub open spec fn first_in(edges: Edges) -> bool {
    edges is Closed || edges is RightOpen
}

/// Whether the last does.
pub open spec fn last_in(edges: Edges) -> bool {
    edges is Closed || edges is LeftOpen
}

/// The row with the columns the terms give, all read in one scope: "every term
/// reads the input row".
pub open spec fn set(row: Record, sets: Sets, at: Scope) -> Fate<Record> {
    match read_all(sets.map_values(|s: (Text, Reads)| s.1), at) {
        Ok(values) => Ok(over(row, Seq::new(sets.len(), |i: int| (sets[i].0, values[i])))),
        Err(stop) => Err(stop),
    }
}

} // verus!
