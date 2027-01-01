//! Values, records and their order (specs/mir.md, "Values" and "Traces, rows
//! and environments").
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

verus! {

/// A name, or any text: "a sequence of Unicode code points".
pub type Text = Seq<char>;

/// Names to values: a row, and a map. The names stand in ascending order,
/// each once, so two records with the same values are equal.
pub type Record = Seq<(Text, Value)>;

/// A value of the MIR.
pub ghost enum Value {
    /// "No value: an absent field, a null, a failed conversion."
    Missing,
    /// `true` or `false`.
    Bool(bool),
    /// "A 64-bit signed integer."
    Int(int),
    /// "An IEEE 754 double", as its 64 bits.
    Real(u64),
    /// "`\"\"` is a value."
    Str(Text),
    /// "Nanoseconds since the epoch, in UTC."
    Time(int),
    /// "Nanoseconds."
    Duration(int),
    /// "An IPv4 or IPv6 address": whether it is IPv6, and its number.
    Ip(bool, nat),
    /// "A sequence of values, also a field with several values."
    List(Seq<Value>),
    /// "Names to values: JSON objects and property bags."
    Map(Seq<(Text, Value)>),
}

/// "**A list of one value is that value** in every test, key,
/// aggregate and scalar function."
pub open spec fn one(v: Value) -> Value
    decreases v,
{
    match v {
        Value::List(items) => if items.len() == 1 {
            one(items[0])
        } else {
            v
        },
        _ => v,
    }
}

/// The elements of a value: "a value that is no list is one element".
pub open spec fn listed(v: Value) -> Seq<Value> {
    match v {
        Value::List(items) => items,
        _ => seq![v],
    }
}

/// How two values stand.
pub ghost enum Order {
    /// The first comes first.
    Before,
    /// Neither does.
    Tied,
    /// The second does.
    After,
}

/// Two whole numbers.
pub open spec fn numbers(a: int, b: int) -> Order {
    if a < b {
        Order::Before
    } else if a == b {
        Order::Tied
    } else {
        Order::After
    }
}

/// The first that decides.
pub open spec fn then(a: Order, b: Order) -> Order {
    if a is Tied {
        b
    } else {
        a
    }
}

/// Turned round.
pub open spec fn turned(a: Order) -> Order {
    match a {
        Order::Before => Order::After,
        Order::Tied => Order::Tied,
        Order::After => Order::Before,
    }
}

/// Texts "by code point".
pub open spec fn texts(a: Text, b: Text) -> Order
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        numbers(a.len() as int, b.len() as int)
    } else {
        then(numbers(a[0] as int, b[0] as int), texts(a.skip(1), b.skip(1)))
    }
}

/// 2 to the power of n.
pub open spec fn two_to(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * two_to((n - 1) as nat)
    }
}

/// A double's value, in units of 2^-1074, the least double above 0, of which
/// every double is a whole number: so a double and an `int` compare "exactly".
/// An infinity comes out beyond every other double.
pub open spec fn scaled(bits: u64) -> int {
    let sign = bits as nat / two_to(63);
    let power = bits as nat / two_to(52) % 2048;
    let digits = bits as nat % two_to(52);
    let size = if power == 0 {
        digits
    } else {
        (two_to(52) + digits) * two_to((power - 1) as nat)
    };
    if sign == 0 {
        size as int
    } else {
        -(size as int)
    }
}

/// What a value is as a key: equal exactly when two values are the same one.
/// Keys "compare exactly and by type", "numbers by value (`int` with `real`
/// exactly)".
pub ghost enum Key {
    /// No value.
    Missing,
    /// A boolean.
    Bool(bool),
    /// A number, in units of 2^-1074.
    Number(int),
    /// A duration.
    Duration(int),
    /// A time.
    Time(int),
    /// An address.
    Ip(bool, nat),
    /// A text.
    Str(Text),
    /// Several values.
    List(Seq<Key>),
    /// A map.
    Map(Seq<(Text, Key)>),
}

/// The key a value is.
pub open spec fn key(v: Value) -> Key
    decreases v,
{
    match v {
        Value::Missing => Key::Missing,
        Value::Bool(b) => Key::Bool(b),
        Value::Int(n) => Key::Number(n * two_to(1074)),
        Value::Real(r) => Key::Number(scaled(r)),
        Value::Str(s) => Key::Str(s),
        Value::Time(n) => Key::Time(n),
        Value::Duration(n) => Key::Duration(n),
        Value::Ip(six, n) => Key::Ip(six, n),
        Value::List(items) => if items.len() == 1 {
            key(items[0])
        } else {
            Key::List(
                Seq::new(
                    items.len(),
                    |i: int|
                        if 0 <= i < items.len() {
                            key(items[i])
                        } else {
                            Key::Missing
                        },
                ),
            )
        },
        Value::Map(items) => Key::Map(
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        (items[i].0, key(items[i].1))
                    } else {
                        (Seq::empty(), Key::Missing)
                    },
            ),
        ),
    }
}

/// The place of a key's type, for an order over values of several types.
pub open spec fn rank(k: Key) -> int {
    match k {
        Key::Missing => 0,
        Key::Bool(_) => 1,
        Key::Number(_) => 2,
        Key::Duration(_) => 3,
        Key::Time(_) => 4,
        Key::Ip(..) => 5,
        Key::Str(_) => 6,
        Key::List(_) => 7,
        Key::Map(_) => 8,
    }
}

/// The order of two keys: "`false` before `true`", numbers, times and
/// durations by size, texts by code point, lists and maps part by part;
/// "numbers before texts", and so for any two types, by [`rank`].
pub open spec fn keys(a: Key, b: Key) -> Order
    decreases a, 1nat, 0nat,
{
    match (a, b) {
        (Key::Bool(x), Key::Bool(y)) => numbers(
            if x {
                1
            } else {
                0
            },
            if y {
                1
            } else {
                0
            },
        ),
        (Key::Number(x), Key::Number(y)) => numbers(x, y),
        (Key::Duration(x), Key::Duration(y)) => numbers(x, y),
        (Key::Time(x), Key::Time(y)) => numbers(x, y),
        (Key::Ip(p, x), Key::Ip(q, y)) => if p == q {
            numbers(x as int, y as int)
        } else if q {
            Order::Before
        } else {
            Order::After
        },
        (Key::Str(x), Key::Str(y)) => texts(x, y),
        (Key::List(x), Key::List(y)) => key_lists(a, y, 0),
        (Key::Map(x), Key::Map(y)) => key_maps(a, y, 0),
        _ => numbers(rank(a), rank(b)),
    }
}

/// The items of `a`, a list, from the one at `i`, against those of `y`.
pub open spec fn key_lists(a: Key, y: Seq<Key>, i: nat) -> Order
    decreases a, 0nat, y.len() - i,
{
    match a {
        Key::List(x) => if i >= x.len() || i >= y.len() {
            numbers(x.len() as int, y.len() as int)
        } else {
            then(keys(x[i as int], y[i as int]), key_lists(a, y, i + 1))
        },
        _ => Order::Tied,
    }
}

/// The same for maps, a name before its value.
pub open spec fn key_maps(a: Key, y: Seq<(Text, Key)>, i: nat) -> Order
    decreases a, 0nat, y.len() - i,
{
    match a {
        Key::Map(x) => if i >= x.len() || i >= y.len() {
            numbers(x.len() as int, y.len() as int)
        } else {
            then(
                then(texts(x[i as int].0, y[i as int].0), keys(x[i as int].1, y[i as int].1)),
                key_maps(a, y, i + 1),
            )
        },
        _ => Order::Tied,
    }
}

/// Where a record has a name; -1 when it does not.
pub open spec fn place(r: Record, name: Text) -> int
    decreases r.len(),
{
    if r.len() == 0 {
        -1
    } else if r.last().0 == name {
        r.len() - 1
    } else {
        place(r.drop_last(), name)
    }
}

/// Whether a record has a name.
pub open spec fn holds(r: Record, name: Text) -> bool {
    place(r, name) >= 0
}

/// "A column that a row lacks reads as `missing`."
pub open spec fn value_at(r: Record, name: Text) -> Value {
    if holds(r, name) {
        r[place(r, name)].1
    } else {
        Value::Missing
    }
}

/// The record with one value more, or another.
pub open spec fn with(r: Record, name: Text, v: Value) -> Record
    decreases r.len(),
{
    if r.len() == 0 {
        seq![(name, v)]
    } else {
        match texts(r.last().0, name) {
            Order::Before => r.push((name, v)),
            Order::Tied => r.drop_last().push((name, v)),
            Order::After => with(r.drop_last(), name, v).push(r.last()),
        }
    }
}

/// The record with all of another's values; where both have one, the other's.
pub open spec fn over(r: Record, other: Record) -> Record
    decreases other.len(),
{
    if other.len() == 0 {
        r
    } else {
        with(over(r, other.drop_last()), other.last().0, other.last().1)
    }
}

/// The names each once, in ascending order.
pub open spec fn in_order(r: Record) -> bool {
    forall|i: int, j: int|
        0 <= i < j < r.len() ==> texts((#[trigger] r[i]).0, (#[trigger] r[j]).0) is Before
}

/// "Names. A name that starts with one `$` is the module's own"; "a field
/// whose own name starts with `$` is written with two".
pub open spec fn own(name: Text) -> bool {
    name.len() > 0 && name[0] == '$' && !(name.len() > 1 && name[1] == '$')
}

/// "The longest existing column that is a prefix of it, then key by key, and
/// into each map of a list, which gives the list of what they have there."
#[verifier::opaque_outside_module]
pub open spec fn column(v: Value, name: Text) -> Value
    decreases v, 2nat, 0nat,
{
    match v {
        Value::Map(r) => if holds(r, name) {
            value_at(r, name)
        } else {
            below(v, name, name.len())
        },
        Value::List(items) => gathered(columns(items, name)),
        _ => Value::Missing,
    }
}

/// What each of several values has under a name.
pub open spec fn columns(items: Seq<Value>, name: Text) -> Seq<Value>
    decreases items, 3nat, 0nat,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                column(items[i], name)
            } else {
                Value::Missing
            },
    )
}

/// The part of a dotted name behind the longest prefix, shorter than `most`,
/// that a map has.
pub open spec fn below(of: Value, name: Text, most: nat) -> Value
    decreases of, 1nat, most,
{
    match of {
        Value::Map(r) => if most <= 1 || most > name.len() {
            Value::Missing
        } else {
            let at = most - 1;
            let i = place(r, name.take(at));
            if name[at] == '.' && 0 <= i < r.len() {
                column(r[i].1, name.skip(at + 1))
            } else {
                below(of, name, at as nat)
            }
        },
        _ => Value::Missing,
    }
}

/// What several values have, as one list: `missing` when none has any.
pub open spec fn gathered(found: Seq<Value>) -> Value {
    let all = found.map_values(|v: Value| listed(v)).flatten().filter(|v: Value| !(v is Missing));
    if all.len() == 0 {
        Value::Missing
    } else {
        Value::List(all)
    }
}

/// "Every value in the row's columns, those inside maps and lists included."
pub open spec fn leaves(v: Value) -> Seq<Value>
    decreases v,
{
    match v {
        Value::Missing => Seq::empty(),
        Value::List(items) => leaves_of(items).flatten(),
        Value::Map(items) => leaves_under(items).flatten(),
        _ => seq![v],
    }
}

/// The same of each item of a list.
pub open spec fn leaves_of(items: Seq<Value>) -> Seq<Seq<Value>>
    decreases items,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                leaves(items[i])
            } else {
                Seq::empty()
            },
    )
}

/// And of each value of a map.
pub open spec fn leaves_under(items: Record) -> Seq<Seq<Value>>
    decreases items,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                leaves(items[i].1)
            } else {
                Seq::empty()
            },
    )
}

/// What a list of one is, is no list of one: [`one`] twice is [`one`].
pub proof fn lemma_one_is_settled(v: Value)
    ensures
        one(one(v)) == one(v),
        one(v) matches Value::List(items) ==> items.len() != 1,
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_is_settled(items[0]);
        }
    }
}

/// A list of one is the same key as its value.
pub proof fn lemma_one_is_the_same_key(v: Value)
    ensures
        key(one(v)) == key(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_is_the_same_key(items[0]);
        }
    }
}

} // verus!
