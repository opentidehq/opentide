//! The order that `sort`'s keys give two texts is Splunk's ([`lemma_natural_order`]): with what
//! [`mixed`](super::mixed) asks of a text written as predicates on it
//! ([`text_shapes`](super::text_shapes)), here are the kinds of texts, which of them go in a circle,
//! and the four keys.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{key_order, octets, sort_number, whole};
#[cfg(verus_keep_ghost)]
use super::patterned::ascii_digit;
#[cfg(verus_keep_ghost)]
use super::text_kinds_pairs::{lemma_down_texts, lemma_up, lemma_up_is};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Text, key, keys, texts, turned, two_to};
use vstd::prelude::*;

verus! {

/// Whether a text is one of the five spellings of the word for an infinite number.
pub(in crate::spl) open spec fn spelled(t: Text) -> bool {
    t == "inf"@ || t == "INF"@ || t == "Inf"@ || t == "Infinity"@ || t == "INFINITY"@
}

/// The kind of a text, as [`mixed::kind`](super::mixed) gives it.
pub(in crate::spl) open spec fn kind_of(t: Text) -> Option<Text> {
    if plain(t) && is_long(t) {
        Some("long"@)
    } else if all_digits(t) {
        Some(
            if plain(t) {
                "whole"@
            } else {
                "number"@
            },
        )
    } else if plain(t) {
        None
    } else if unread(t) {
        Some("unread"@)
    } else if spelled(t) {
        Some(t)
    } else if octets(t) is Some {
        Some(
            if t.len() > 1 && t[0] == '0' && ascii_digit(t[1]) {
                "padded address"@
            } else {
                "address"@
            },
        )
    } else if decimal_start(t) is Some {
        Some(
            if marked(t) {
                if alone(t) {
                    "signed"@
                } else {
                    if is_long(t) {
                        "signed long started"@
                    } else {
                        "signed started"@
                    }
                }
            } else if alone(t) && huge(t) {
                "huge"@
            } else if alone(t) {
                "number"@
            } else if is_long(t) {
                "long started"@
            } else {
                "started"@
            },
        )
    } else if texts(t, "0"@) is Before {
        Some("early"@)
    } else {
        None
    }
}

/// Whether some kinds have two that go in a circle, as [`mixed::mixes`](super::mixed) asks.
pub(in crate::spl) open spec fn circles(has: spec_fn(Text) -> bool) -> bool {
    let started = has("signed started"@) || has("signed long started"@);
    let others = has("number"@) || has("huge"@) || has("started"@) || has("long started"@) || has(
        "signed"@,
    ) || started;
    let beside_started = has("number"@) || has("huge"@) || has("signed"@) || started;
    let tied = has("huge"@) || has("signed"@);
    ||| has("unread"@)
    ||| has("address"@) && others
    ||| has("padded address"@) && (others || has("whole"@) || has("long"@))
    ||| has("started"@) && beside_started
    ||| has("long started"@) && beside_started
    ||| has("early"@) && (has("signed"@) || started)
    ||| has("signed started"@) && (has("number"@) || tied)
    ||| has("signed long started"@) && (has("number"@) || tied)
    ||| has("long"@) && (has("long started"@) || has("signed long started"@))
    ||| has("inf"@) && (has("INF"@) || has("Inf"@) || has("Infinity"@) || has("INFINITY"@) || tied)
    ||| has("INF"@) && (has("Inf"@) || has("Infinity"@) || has("INFINITY"@) || tied)
    ||| has("Inf"@) && (has("Infinity"@) || has("INFINITY"@) || tied)
    ||| has("Infinity"@) && (has("INFINITY"@) || tied)
    ||| has("INFINITY"@) && tied
}

/// A whole number as a key.
pub(in crate::spl) open spec fn whole_key(n: int) -> Key {
    Key::Number(n * two_to(1074))
}

/// The first key: where a text stands among the numbers.
pub(in crate::spl) open spec fn place_of_text(t: Text) -> int {
    if decimal_start(t) is Some {
        if negative(t) {
            1
        } else {
            3
        }
    } else if texts(t, "-:"@) is Before {
        0
    } else if texts(t, "0"@) is Before {
        2
    } else {
        5
    }
}

/// The second: the number that a text starts with; of an address the first one and a half.
pub(in crate::spl) open spec fn size_key(t: Text) -> Key {
    match (octets(t), sort_number(t)) {
        (Some(four), _) => Key::Number(((2 * four[0] + 1) * two_to(1073)) as int),
        (None, Some((x, _))) => key(x),
        (None, None) => Key::Missing,
    }
}

/// The third: the four numbers of an address.
pub(in crate::spl) open spec fn address_key(t: Text) -> Key {
    match octets(t) {
        Some(four) => Key::List(four.map_values(|n: nat| whole_key(n as int))),
        None => Key::Missing,
    }
}

/// Whether a column has a text that starts with a number and goes on behind it.
pub(in crate::spl) open spec fn goes_on(has: spec_fn(Text) -> bool) -> bool {
    has("started"@) || has("long started"@) || has("signed started"@) || has("signed long started"@)
}

/// The last: the text. Numbers of the same size tie, where no text of the column goes on behind one,
/// and a whole number as it is mostly written from 2^53 ties in every column.
pub(in crate::spl) open spec fn text_key(t: Text, more: bool) -> Key {
    Key::Str(
        if decimal_start(t) is Some && (plain(t) && is_long(t) || !more) {
            "1"@
        } else {
            t
        },
    )
}

/// The four keys of a text, as [`mixed::natural`](super::mixed) gives them where no kinds mix.
pub(in crate::spl) open spec fn natural_keys(t: Text, more: bool) -> Seq<Key> {
    seq![whole_key(place_of_text(t)), size_key(t), address_key(t), text_key(t, more)]
}

/// How two keys stand, a missing one last in both directions.
pub(in crate::spl) open spec fn one_way(a: Key, b: Key, down: bool) -> Order {
    match (a is Missing, b is Missing) {
        (true, true) => Order::Tied,
        (true, false) => Order::After,
        (false, true) => Order::Before,
        (false, false) => if down {
            turned(keys(a, b))
        } else {
            keys(a, b)
        },
    }
}

/// How two lists of keys stand by the first `n`.
pub(in crate::spl) open spec fn stand_by(a: Seq<Key>, b: Seq<Key>, n: nat, down: bool) -> Order
    decreases n,
{
    if n == 0 || n > a.len() || n > b.len() {
        Order::Tied
    } else {
        opentide_semantics::value::then(
            stand_by(a, b, (n - 1) as nat, down),
            one_way(a[n - 1], b[n - 1], down),
        )
    }
}

/// Two texts of a column without a circle stand by their four keys as Splunk's `sort` says.
pub(in crate::spl) proof fn lemma_natural_order(
    a: Text,
    b: Text,
    has: spec_fn(Text) -> bool,
    down: bool,
)
    requires
        in_double(a),
        in_double(b),
        kind_of(a) matches Some(k) ==> has(k),
        kind_of(b) matches Some(k) ==> has(k),
        !circles(has),
    ensures
        stand_by(natural_keys(a, goes_on(has)), natural_keys(b, goes_on(has)), 4, down)
            == key_order(Some(a), Some(b), down),
{
    lemma_up_is(a, b, has);
    lemma_up(a, b, goes_on(has));
    if down {
        lemma_down_texts(a, b, has);
    }
}

} // verus!
