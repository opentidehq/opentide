//! What `kvParse()` leaves in one field, as a column of a `map` has to have it: the
//! first or the last value that the text's pairs give the field's key, and the event's
//! own value where it has one and `override` is not told.
//!
//! This is the meaning's side only. That the lowering's expression takes that value
//! from a text is not proved.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{assign_all, kv_name, kv_set};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, there};

verus! {

/// The value of the last pair of a key.
pub open spec fn last_of(pairs: Seq<(Text, Text)>, key: Text) -> Option<Text>
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        None
    } else if pairs.last().0 == key {
        Some(pairs.last().1)
    } else {
        last_of(pairs.drop_last(), key)
    }
}

/// The value of the first pair of a key.
pub open spec fn first_of(pairs: Seq<(Text, Text)>, key: Text) -> Option<Text>
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        None
    } else if pairs.first().0 == key {
        Some(pairs.first().1)
    } else {
        first_of(pairs.drop_first(), key)
    }
}

/// The value that the pairs give a key: "keepFirst Keep the first duplicate value,
/// keepLast Keep the last", and with `excludeEmpty` no empty one (functions-kvparse).
pub open spec fn picked(
    pairs: Seq<(Text, Text)>,
    key: Text,
    keep_first: bool,
    exclude_empty: bool,
) -> Option<Text> {
    let kept = pairs.filter(|p: (Text, Text)| !(exclude_empty && p.1.len() == 0));
    if keep_first {
        first_of(kept, key)
    } else {
        last_of(kept, key)
    }
}

/// The columns that pairs are assigned to.
spec fn columns(pairs: Seq<(Text, Text)>, prefix: Text) -> Seq<(Text, Value)> {
    pairs.map_values(|p: (Text, Text)| (kv_name(prefix, p.0), Value::Str(p.1)))
}

/// Two keys of one prefix have two names.
proof fn lemma_name_key(prefix: Text, a: Text, b: Text)
    requires
        kv_name(prefix, a) == kv_name(prefix, b),
    ensures
        a == b,
{
    if prefix.len() > 0 {
        let head = prefix + seq!['.'];
        assert(a =~= (head + a).skip(head.len() as int));
        assert(b =~= (head + b).skip(head.len() as int));
    }
}

proof fn lemma_columns(pairs: Seq<(Text, Text)>, prefix: Text)
    requires
        pairs.len() > 0,
    ensures
        columns(pairs, prefix).drop_last() == columns(pairs.drop_last(), prefix),
        columns(pairs, prefix).last() == (
            kv_name(prefix, pairs.last().0),
            Value::Str(pairs.last().1),
        ),
        columns(pairs, prefix).reverse().drop_last() == columns(
            pairs.drop_first(),
            prefix,
        ).reverse(),
        columns(pairs, prefix).reverse().last() == (
            kv_name(prefix, pairs.first().0),
            Value::Str(pairs.first().1),
        ),
{
    assert(columns(pairs, prefix).drop_last() =~= columns(pairs.drop_last(), prefix));
    assert(columns(pairs, prefix).reverse().drop_last() =~= columns(
        pairs.drop_first(),
        prefix,
    ).reverse());
}

/// Assigned in their order, the last pair of a key counts; in the other order, the
/// first.
proof fn lemma_assigned(e: Event, pairs: Seq<(Text, Text)>, prefix: Text, key: Text)
    ensures
        assign_all(e, columns(pairs, prefix))(kv_name(prefix, key)) == match last_of(pairs, key) {
            Some(v) => Value::Str(v),
            None => e(kv_name(prefix, key)),
        },
        assign_all(e, columns(pairs, prefix).reverse())(kv_name(prefix, key)) == match first_of(
            pairs,
            key,
        ) {
            Some(v) => Value::Str(v),
            None => e(kv_name(prefix, key)),
        },
    decreases pairs.len(),
{
    let name = kv_name(prefix, key);
    if pairs.len() == 0 {
        assert(columns(pairs, prefix) =~= Seq::empty());
        assert(columns(pairs, prefix).reverse() =~= Seq::empty());
    } else {
        lemma_columns(pairs, prefix);
        lemma_assigned(e, pairs.drop_last(), prefix, key);
        lemma_assigned(e, pairs.drop_first(), prefix, key);
        if kv_name(prefix, pairs.last().0) == name {
            lemma_name_key(prefix, pairs.last().0, key);
        }
        if kv_name(prefix, pairs.first().0) == name {
            lemma_name_key(prefix, pairs.first().0, key);
        }
    }
}

/// A name that is no key's under the prefix keeps its value.
proof fn lemma_untouched(e: Event, to: Seq<(Text, Value)>, name: Text)
    requires
        forall|k: int| 0 <= k < to.len() ==> (#[trigger] to[k]).0 != name,
    ensures
        assign_all(e, to)(name) == e(name),
    decreases to.len(),
{
    if to.len() > 0 {
        let rest = to.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).0 != name by {
            assert(rest[k] == to[k]);
        }
        lemma_untouched(e, rest, name);
    }
}

/// What `kv_set` has in the field of a key.
pub proof fn lemma_kv_field(
    x: Event,
    pairs: Seq<(Text, Text)>,
    prefix: Text,
    replace: bool,
    keep_first: bool,
    exclude_empty: bool,
    key: Text,
)
    ensures
        ({
            let name = kv_name(prefix, key);
            kv_set(x, pairs, prefix, replace, keep_first, exclude_empty)(name) == if there(x(name))
                && !replace {
                x(name)
            } else {
                match picked(pairs, key, keep_first, exclude_empty) {
                    Some(v) => Value::Str(v),
                    None => x(name),
                }
            }
        }),
{
    let kept = pairs.filter(|p: (Text, Text)| !(exclude_empty && p.1.len() == 0));
    lemma_assigned(x, kept, prefix, key);
    assert(kept.map_values(|p: (Text, Text)| (kv_name(prefix, p.0), Value::Str(p.1))) =~= columns(
        kept,
        prefix,
    ));
}

/// What `kv_set` has in any other field: the event's own value.
pub proof fn lemma_kv_other(
    x: Event,
    pairs: Seq<(Text, Text)>,
    prefix: Text,
    replace: bool,
    keep_first: bool,
    exclude_empty: bool,
    name: Text,
)
    requires
        forall|key: Text| name != #[trigger] kv_name(prefix, key),
    ensures
        kv_set(x, pairs, prefix, replace, keep_first, exclude_empty)(name) == x(name),
{
    let kept = pairs.filter(|p: (Text, Text)| !(exclude_empty && p.1.len() == 0));
    let to = kept.map_values(|p: (Text, Text)| (kv_name(prefix, p.0), Value::Str(p.1)));
    let order = if keep_first {
        to.reverse()
    } else {
        to
    };
    assert forall|k: int| 0 <= k < order.len() implies (#[trigger] order[k]).0 != name by {
        let m = if keep_first {
            to.len() - 1 - k
        } else {
            k
        };
        assert(order[k] == to[m]);
        assert(to[m].0 == kv_name(prefix, kept[m].0));
    }
    lemma_untouched(x, order, name);
}

} // verus!
