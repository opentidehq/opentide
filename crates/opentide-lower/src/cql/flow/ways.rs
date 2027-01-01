//! The order that rows stand in, as the columns of the module's own say it.
//!
//! A sort keeps what it goes by in columns that no field reads, and `Columns` says
//! which. [`by_keys`] is the order they put the rows in. No stage that writes or drops
//! a field touches it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::ascii_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Fraction, Kind, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_stands_order, stands};
#[cfg(verus_keep_ghost)]
use crate::told::second;

#[cfg(verus_keep_ghost)]
use super::super::transform::Compared;
#[cfg(verus_keep_ghost)]
use super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::{By, an_order};

verus! {

/// What rows are ordered by: the column, whether descending, how its values are
/// compared, and whether every row has one.
pub(in crate::cql) type Way = (Text, bool, Compared, bool);

/// At which end the rows without the field stand.
pub(in crate::cql) open spec fn missing_at(e: Env, way: Way) -> Place {
    if way.3 || second(e, "cql:sort_missing"@) {
        Place::Last
    } else {
        Place::First
    }
}

/// The direction of each part of one key, and where a value that is missing stands.
/// `back` is the order turned round, with the missing ones where they are.
pub(in crate::cql) open spec fn parts(e: Env, way: Way, back: bool) -> Seq<(Dir, Place)> {
    let dir = if way.1 == back {
        Dir::Asc
    } else {
        Dir::Desc
    };
    let missing = missing_at(e, way);
    match way.2 {
        Compared::Mixed => seq![
            (
                Dir::Asc,
                if second(e, "cql:sort_missing"@) {
                    Place::Last
                } else {
                    Place::First
                },
            ),
            (
                dir,
                if second(e, "cql:sort_text"@) {
                    Place::Last
                } else {
                    Place::First
                },
            ),
            (dir, missing),
        ],
        _ => seq![(dir, missing)],
    }
}

/// The text that a value is compared as.
pub open spec fn in_letters(e: Env, v: Value) -> Value {
    match cast(v, Kind::Str, None, Fraction::Cut) {
        Value::Str(s) => Value::Str(
            if second(e, "cql:sort_case"@) {
                s.map_values(|c: char| ascii_lower(c))
            } else {
                unicode_lower(s, false)
            },
        ),
        none => none,
    }
}

/// The number that a value is, as a key: a whole number that fits, which is kept
/// exactly, else the double. A bool is a text to LogScale, so it is no number.
pub open spec fn number_key(v: Value) -> Value {
    let whole = cast(v, Kind::Int, None, Fraction::Missing);
    if one(v) is Bool {
        Value::Missing
    } else if !(whole is Missing) {
        whole
    } else {
        cast(v, Kind::Real, None, Fraction::Cut)
    }
}

/// The number that a value is, as a double. A bool is a text to LogScale, so it is no
/// number.
pub open spec fn real_key(v: Value) -> Value {
    if one(v) is Bool {
        Value::Missing
    } else {
        cast(v, Kind::Real, None, Fraction::Cut)
    }
}

/// What decides between two values that no number tells apart: the letters of what
/// is no number. Numbers are told apart before it.
pub open spec fn tie(e: Env, v: Value) -> Value {
    if number_key(v) is Missing {
        in_letters(e, v)
    } else {
        Value::Int(1)
    }
}

/// The value of each part of one key, of what a row has to be ordered by. Of a
/// value compared both ways, the first part says whether it is there.
pub(in crate::cql) open spec fn values_of(e: Env, way: Way, v: Value) -> Seq<Value> {
    match way.2 {
        Compared::AsTheyAre => seq![v],
        Compared::Texts => seq![in_letters(e, v)],
        Compared::Mixed => seq![
            if v is Missing || v == Value::List(Seq::empty()) {
                Value::Missing
            } else {
                Value::Int(1)
            },
            number_key(v),
            tie(e, v),
        ],
    }
}

/// The parts of all keys, one key after another.
pub(in crate::cql) open spec fn all_parts(e: Env, ways: Seq<Way>, back: bool) -> Seq<(Dir, Place)>
    decreases ways.len(),
{
    if ways.len() == 0 {
        Seq::empty()
    } else {
        all_parts(e, ways.drop_last(), back) + parts(e, ways.last(), back)
    }
}

/// The values of all of them, of what each key has to be ordered by.
pub(in crate::cql) open spec fn all_of(e: Env, ways: Seq<Way>, seen: Seq<Value>) -> Seq<Value>
    decreases ways.len(),
{
    if ways.len() == 0 {
        Seq::empty()
    } else {
        all_of(e, ways.drop_last(), seen.drop_last()) + values_of(e, ways.last(), seen.last())
    }
}

/// What the columns of some keys give of a row.
pub(in crate::cql) open spec fn in_columns(ways: Seq<Way>, row: Record) -> Seq<Value> {
    ways.map_values(|way: Way| one(value_at(row, way.0)))
}

/// What a row has for all of them.
pub(in crate::cql) open spec fn all_values(e: Env, ways: Seq<Way>, row: Record) -> Seq<Value> {
    all_of(e, ways, in_columns(ways, row))
}

/// One way has a value for each of its parts.
pub(in crate::cql) proof fn lemma_one_as_many(e: Env, way: Way, back: bool, v: Value)
    ensures
        values_of(e, way, v).len() == parts(e, way, back).len(),
{
    hide(in_letters);
    hide(cast);
}

/// Each part has one value.
pub(in crate::cql) proof fn lemma_as_many(e: Env, ways: Seq<Way>, back: bool, seen: Seq<Value>)
    requires
        seen.len() == ways.len(),
    ensures
        all_of(e, ways, seen).len() == all_parts(e, ways, back).len(),
    decreases ways.len(),
{
    hide(values_of);
    hide(parts);
    if ways.len() > 0 {
        lemma_as_many(e, ways.drop_last(), back, seen.drop_last());
        lemma_one_as_many(e, ways.last(), back, seen.last());
    }
}

/// The order that some keys put the rows in. Without a key any order will do.
pub(in crate::cql) open spec fn by_keys(ways: Seq<Way>, back: bool) -> By {
    |g: Ground, a: Record, b: Record|
        {
            let by = all_parts(g.env, ways, back);
            !(stands(
                by,
                as_keys(all_values(g.env, ways, a)),
                as_keys(all_values(g.env, ways, b)),
                by.len(),
            ) is After)
        }
}

/// The columns that the keys read.
pub(in crate::cql) open spec fn columns(ways: Seq<Way>) -> Seq<Text> {
    ways.map_values(|way: Way| way.0)
}

/// A column of the module's own without a dot, which reads what stands in it.
pub(in crate::cql) open spec fn plain_column(c: Text) -> bool {
    own(c) && forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] != '.'
}

/// Whether the columns of an order are such.
pub(in crate::cql) open spec fn all_own(ways: Seq<Way>) -> bool {
    forall|i: int| 0 <= i < ways.len() ==> plain_column((#[trigger] ways[i]).0)
}

/// It is an order.
pub(in crate::cql) proof fn lemma_by_keys(ways: Seq<Way>, back: bool)
    ensures
        an_order(by_keys(ways, back)),
        heeds(by_keys(ways, back), columns(ways)),
{
    let by = by_keys(ways, back);
    assert forall|g: Ground, a: Record, b: Record| #[trigger] by(g, a, b) || by(g, b, a) by {
        let keys = |row: Record| as_keys(all_values(g.env, ways, row));
        lemma_stands_order(all_parts(g.env, ways, back), keys(a), keys(b), keys(b));
    }
    assert forall|g: Ground, a: Record, b: Record, c: Record| #[trigger]
        by(g, a, b) && #[trigger] by(g, b, c) implies by(g, a, c) by {
        let keys = |row: Record| as_keys(all_values(g.env, ways, row));
        lemma_stands_order(all_parts(g.env, ways, back), keys(a), keys(b), keys(c));
    }
    assert forall|g: Ground, a: Record, b: Record, x: Record, y: Record|
        #![trigger by(g, a, b), by(g, x, y)]
        (forall|c: Text| #[trigger]
            columns(ways).contains(c) ==> value_at(x, c) == value_at(a, c) && value_at(y, c)
                == value_at(b, c)) implies by(g, x, y) == by(g, a, b) by {
        lemma_same_values(g.env, ways, a, x);
        lemma_same_values(g.env, ways, b, y);
    }
}

/// Rows with the same in the columns of the keys have the same values.
proof fn lemma_same_values(e: Env, ways: Seq<Way>, a: Record, x: Record)
    requires
        forall|c: Text| #[trigger] columns(ways).contains(c) ==> value_at(x, c) == value_at(a, c),
    ensures
        all_values(e, ways, x) == all_values(e, ways, a),
{
    assert forall|i: int| 0 <= i < ways.len() implies #[trigger] in_columns(ways, x)[i]
        == in_columns(ways, a)[i] by {
        assert(columns(ways)[i] == ways[i].0);
        assert(columns(ways).contains(ways[i].0));
    }
    assert(in_columns(ways, x) =~= in_columns(ways, a));
}

} // verus!
