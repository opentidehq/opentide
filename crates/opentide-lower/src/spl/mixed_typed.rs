//! What is claimed of the keys that [`mixed`](super::mixed) makes for `sort num(…)`, and the order
//! that the module's order by them is, of the numbers that the written meaning reads in the texts
//! (`sort_number`).
//!
//! Only ghost code: a normal build has none of it. The written meaning does not read `num()` yet
//! (`sort_keys`), so no theorem on a whole command uses this.
#[cfg(verus_keep_ghost)]
use super::expression::finds::one_found;
#[cfg(verus_keep_ghost)]
use super::mixed::INFINITE;
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{lemma_sorting_keyed, number_key, sorting_worth};
#[cfg(verus_keep_ghost)]
use super::mixed_kinds::{are_kinds, has_word};
#[cfg(verus_keep_ghost)]
use super::text_kinds::{circles, one_way, whole_key};
#[cfg(verus_keep_ghost)]
use super::text_shapes::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Text, Value, key, texts, then, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

verus! {

// ---- `num()`
/// Whether a text starts as the word for an infinite number.
pub(in crate::spl) open spec fn infinite(t: Text) -> bool {
    one_found(Value::Str(t), INFINITE@)
}

/// Whether `num()` counts a text among the numbers.
pub(in crate::spl) open spec fn counted_number(t: Text) -> bool {
    decimal_start(t) is Some || infinite(t)
}

/// The values of the three keys.
pub(in crate::spl) open spec fn num_worth(v: Value) -> Seq<Value> {
    match v {
        Value::Str(t) => seq![
            if counted_number(t) {
                Value::Int(
                    if infinite(t) {
                        1
                    } else {
                        0
                    },
                )
            } else {
                Value::Missing
            },
            sorting_worth(v),
            Value::Str(
                if counted_number(t) {
                    ""@
                } else {
                    t
                },
            ),
        ],
        _ => seq![Value::Missing, Value::Missing, Value::Missing],
    }
}

/// The keys of a field, all missing where it is.
pub(in crate::spl) open spec fn num_keys(a: Option<Text>) -> Seq<Key> {
    match a {
        Some(t) => seq![
            if counted_number(t) {
                whole_key(
                    if infinite(t) {
                        1
                    } else {
                        0
                    },
                )
            } else {
                Key::Missing
            },
            number_key(t),
            Key::Str(
                if counted_number(t) {
                    ""@
                } else {
                    t
                },
            ),
        ],
        None => seq![Key::Missing, Key::Missing, Key::Missing],
    }
}

/// So they have those keys.
pub(in crate::spl) proof fn lemma_num_keys(t: Text)
    requires
        in_double(t),
    ensures
        num_worth(Value::Str(t)).map_values(|v: Value| key(v)) =~= num_keys(Some(t)),
{
    lemma_sorting_keyed(t);
}

/// A text with no decimal number at its start has no number at all.
pub(in crate::spl) proof fn lemma_no_number(t: Text)
    requires
        in_double(t),
        decimal_start(t) is None,
    ensures
        number_key(t) == Key::Missing,
{
    let body = opentide_semantics::text::unsigned(rest(t));
    if super::meaning::stages::rows::is_hex(body) {
        assert(opentide_semantics::text::leading(body) > 0) by {
            assert(body[0] == '0');
            reveal_with_fuel(opentide_semantics::text::leading, 1);
        }
        assert(decimal_length(body) > 0);
        assert(false);
    }
    lemma_sorting_keyed(t);
}

/// Whether a field has a text that `num()` counts among the numbers.
pub(in crate::spl) open spec fn has_number(a: Option<Text>) -> bool {
    a matches Some(t) && counted_number(t)
}

/// How two rows stand in `sort num(…)`: the numbers first, in both directions, an infinite one
/// after the others, and by the number that a text starts with; then the other texts, as texts;
/// a row without the field last.
pub(in crate::spl) open spec fn num_order(a: Option<Text>, b: Option<Text>, down: bool) -> Order {
    if has_number(a) && has_number(b) {
        then(
            one_way(
                whole_key(
                    if infinite(a->0) {
                        1
                    } else {
                        0
                    },
                ),
                whole_key(
                    if infinite(b->0) {
                        1
                    } else {
                        0
                    },
                ),
                down,
            ),
            one_way(number_key(a->0), number_key(b->0), down),
        )
    } else if has_number(a) {
        Order::Before
    } else if has_number(b) {
        Order::After
    } else {
        match (a, b) {
            (Some(s), Some(t)) => if down {
                turned(texts(s, t))
            } else {
                texts(s, t)
            },
            (Some(_), None) => Order::Before,
            (None, Some(_)) => Order::After,
            (None, None) => Order::Tied,
        }
    }
}

/// The module's order by the three keys of two rows is that.
pub(in crate::spl) proof fn lemma_numeric_joined(
    order: Seq<By>,
    a: Option<Text>,
    b: Option<Text>,
    down: bool,
)
    requires
        order.len() == 3,
        forall|i: int|
            0 <= i < 3 ==> !((#[trigger] order[i]).missing is First) && (order[i].dir is Desc)
                == down,
        a matches Some(t) ==> in_double(t),
        b matches Some(t) ==> in_double(t),
    ensures
        places(order, num_keys(a), num_keys(b), 3) == num_order(a, b, down),
{
    let (x, y) = (num_keys(a), num_keys(b));
    assert(!(order[0].missing is First) && !(order[1].missing is First) && !(
    order[2].missing is First));
    if a matches Some(t) && decimal_start(t) is None {
        lemma_no_number(a->0);
    }
    if b matches Some(t) && decimal_start(t) is None {
        lemma_no_number(b->0);
    }
    lemma_empty_ties();
    let first = places(order, x, y, 1);
    let second = places(order, x, y, 2);
    assert(places(order, x, y, 0) == Order::Tied);
    assert(first == one_way(x[0], y[0], down));
    assert(second == then(first, one_way(x[1], y[1], down)));
    assert(places(order, x, y, 3) == then(second, one_way(x[2], y[2], down)));
}

/// The empty text is tied with itself.
proof fn lemma_empty_ties()
    ensures
        texts(""@, ""@) == Order::Tied,
{
    reveal_strlit("");
    assert(""@.len() == 0);
}

// ---- A witness
/// `5` is counted, so it stands before a row without the field, down too.
proof fn check_numeric()
    ensures
        num_order(Some("5"@), None, true) == Order::Before,
        num_order(Some("5"@), None, false) == Order::Before,
{
    reveal_strlit("5");
    let t = "5"@;
    assert(t =~= seq!['5']);
    assert(super::meaning::stages::rows::blanks(t) == 0);
    assert(rest(t) =~= t);
    assert(opentide_semantics::text::unsigned(t) == t);
    assert(opentide_semantics::text::leading(t) == 1) by {
        assert(t.skip(1) =~= Seq::<char>::empty());
        reveal_with_fuel(opentide_semantics::text::leading, 3);
    }
    assert(t.skip(1) =~= Seq::<char>::empty());
    assert(power_length(t.skip(1)) == 0);
    assert(decimal_start(t) is Some);
}

/// The kinds of a column of whole numbers and texts are what [`mixed`](super::mixed) asks of a
/// column before it says its keys: a list of words with no circle among them.
proof fn check_kinds()
    ensures
        ({
            let k = Value::List(seq![Value::Str("whole"@)]);
            &&& are_kinds(k)
            &&& !(k is Missing)
            &&& !circles(|word: Text| has_word(k, word))
            &&& has_word(k, "whole"@)
        }),
{
    let k = Value::List(seq![Value::Str("whole"@)]);
    let items = opentide_semantics::value::listed(k);
    assert(items =~= seq![Value::Str("whole"@)]);
    assert(items[0] == Value::Str("whole"@));
    // Every word that a circle asks for is another one.
    reveal_strlit("whole");
    reveal_strlit("unread");
    reveal_strlit("address");
    reveal_strlit("padded address");
    reveal_strlit("started");
    reveal_strlit("long started");
    reveal_strlit("early");
    reveal_strlit("signed");
    reveal_strlit("signed started");
    reveal_strlit("signed long started");
    reveal_strlit("long");
    reveal_strlit("inf");
    reveal_strlit("INF");
    reveal_strlit("Inf");
    reveal_strlit("Infinity");
    reveal_strlit("INFINITY");
    reveal_strlit("number");
    reveal_strlit("huge");
    assert forall|word: Text| #[trigger] has_word(k, word) implies word == "whole"@ by {
        let i = choose|i: int| 0 <= i < items.len() && #[trigger] items[i] == Value::Str(word);
        assert(items[i] == Value::Str("whole"@));
    }
    assert("whole"@.len() == 5 && "whole"@[0] == 'w');
}

} // verus!
