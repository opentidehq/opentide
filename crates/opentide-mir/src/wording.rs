//! Functions that read texts (specs/mir.md, "Functions"), of arguments none of
//! which is `missing`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text as formal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number as numbers;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, ascii_upper, joined, split as formal_split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_space, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means};
use opentide_semantics::words::{Case, PastLength, TextSide, TextUnit};

use crate::arithmetic::int;
use crate::as_text::as_text;
use crate::matching::lower;
use crate::read::characters;
use crate::sized::whole;
use crate::texts::{
    Trimmed, between, first_of, join, length, split, swapped, trimmed_end, trimmed_start,
};
#[cfg(verus_keep_ghost)]
use crate::texts::{cut_of, texts_of};
use crate::unicode;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
use crate::write::some;

verus! {

/// The text a function reads of a value.
pub open spec fn read_of(v: Value) -> Text {
    formal::group_text(formal_text(value_of(v)))
}

} // verus!

/// The characters of a value's text, none when it has none.
#[verus_spec(r =>
    ensures
        r@ == read_of(*of),
)]
pub(crate) fn text_in(of: &Value) -> Vec<char> {
    match as_text(of) {
        Some(text) => characters(text.as_str()),
        None => Vec::new(),
    }
}

/// Some characters as a string.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
pub(crate) fn string(of: &Vec<char>) -> String {
    let mut out = String::new();
    proof! { assert(out@ + of@.subrange(0, of@.len() as int) =~= of@); }
    some(&mut out, of, 0, of.len());
    out
}

/// Some characters as a value.
#[verus_spec(r =>
    ensures
        value_of(r) == Means::Str(of@),
)]
pub(crate) fn text(of: &Vec<char>) -> Value {
    Value::Str(string(of))
}

/// How many units a text takes.
#[verus_spec(r =>
    ensures
        value_of(r) == numbers::int_value(formal::length(read_of(*of), unit) as int),
)]
pub fn text_length(of: &Value, unit: TextUnit) -> Value {
    int(i64::try_from(length(text_in(of).as_slice(), unit)).ok())
}

/// A part of a text, "from 0", cut "at the ends"; all that follows when no
/// count is given.
#[verus_spec(r =>
    ensures
        value_of(r) == match numbers::whole(value_of(*start)) {
            None => Means::Missing,
            Some(start) => match count {
                None => Means::Str(formal::between(read_of(*of), unit, start, formal::length(read_of(*of), unit) as int)),
                Some(count) => match numbers::whole(value_of(*count)) {
                    None => Means::Missing,
                    Some(count) => Means::Str(formal::between(read_of(*of), unit, start, start + count)),
                },
            },
        },
)]
pub fn substring(of: &Value, unit: TextUnit, start: &Value, count: Option<&Value>) -> Value {
    let Some(start) = whole(start) else {
        return Value::Missing;
    };
    let of = text_in(of);
    let start = i128::from(start);
    let stop = match count {
        None => up_to(length(of.as_slice(), unit)),
        Some(count) => match whole(count) {
            Some(count) => start + i128::from(count),
            None => return Value::Missing,
        },
    };
    text(&between(of.as_slice(), unit, start, stop))
}

/// A text's length as a place in it.
#[verus_spec(r =>
    requires
        n <= 0x7_ffff_ffff_ffff_ffff,
    ensures
        r == n,
)]
#[expect(clippy::cast_possible_wrap, reason = "it is far below 2^127")]
fn up_to(n: u128) -> i128 {
    n as i128
}

/// Without some characters at its ends, or without white space.
#[verus_spec(r =>
    ensures
        ({
            let (s, of) = (read_of(*v), |c: char| match chars {
                Some(chars) => chars@.contains(c),
                None => unicode_space(c),
            });
            value_of(r) == Means::Str(match side {
                TextSide::Both => formal::trimmed_end(formal::trimmed_start(s, of), of),
                TextSide::Start => formal::trimmed_start(s, of),
                TextSide::End => formal::trimmed_end(s, of),
            })
        }),
)]
pub fn trim(v: &Value, chars: Option<&str>, side: TextSide) -> Value {
    let s = text_in(v);
    let named = match chars {
        Some(chars) => characters(chars),
        None => Vec::new(),
    };
    let of = match chars {
        Some(_) => Trimmed::Chars(named.as_slice()),
        None => Trimmed::Space,
    };
    proof! {
        assert(cut_of(of) =~= |c: char| match chars {
            Some(chars) => chars@.contains(c),
            None => unicode_space(c),
        });
    }
    text(&match side {
        TextSide::Both => {
            let rest = trimmed_start(s.as_slice(), of);
            trimmed_end(rest.as_slice(), of)
        }
        TextSide::Start => trimmed_start(s.as_slice(), of),
        TextSide::End => trimmed_end(s.as_slice(), of),
    })
}

/// Some values' texts with a separator between them; `missing` when one has no
/// text.
#[verus_spec(r =>
    ensures
        value_of(r) == match formal::all_texts(values_of(*of)) {
            Some(parts) => Means::Str(joined(parts, by@)),
            None => Means::Missing,
        },
)]
pub fn join_texts(of: &Vec<Value>, by: &str) -> Value {
    let mut parts: Vec<Vec<char>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = values_of(*of); }
    proof! { assert(texts_of(parts@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == values_of(*of),
            all.len() == of@.len(),
            formal::all_texts(all.take(i as int)) == Some(texts_of(parts@)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            let next = all.take(i + 1);
            assert(next.drop_last() =~= all.take(i as int));
            assert(next.last() == value_of(of@[i as int]));
        }
        let Some(one) = as_text(&of[i]) else {
            proof! {
                lemma_no_text(all, i as int, all.len() as int);
                assert(all.take(all.len() as int) =~= all);
            }
            return Value::Missing;
        };
        proof_decl! { let ghost was = texts_of(parts@); }
        parts.push(characters(one.as_str()));
        proof! { assert(texts_of(parts@) =~= was.push(one@)); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    text(&join(&parts, characters(by).as_slice()))
}

verus! {

/// One value without a text leaves none.
proof fn lemma_no_text(of: Seq<Means>, i: int, upto: int)
    requires
        0 <= i < upto <= of.len(),
        formal_text(of[i]) is None,
    ensures
        formal::all_texts(of.take(upto)) is None,
    decreases upto,
{
    let some = of.take(upto);
    assert(some.drop_last() =~= of.take(upto - 1));
    assert(some.last() == of[upto - 1]);
    if i < upto - 1 {
        lemma_no_text(of, i, upto - 1);
    }
}

} // verus!

/// The parts of a text between a separator.
#[verus_spec(r =>
    ensures
        value_of(r) == Means::List(
            formal_split(read_of(*of), read_of(*by)).map_values(|s: Text| Means::Str(s)),
        ),
)]
pub fn split_text(of: &Value, by: &Value) -> Value {
    let parts = split(text_in(of).as_slice(), text_in(by).as_slice());
    let mut out: Vec<Value> = Vec::with_capacity(parts.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == Means::Str(parts@[k]@),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        out.push(text(&parts[i]));
        i += 1;
    }
    proof! {
        assert(values_of(out) =~= texts_of(parts@).map_values(|s: Text| Means::Str(s)));
    }
    Value::List(out)
}

/// The text with a value for each occurrence of another, or for the first.
#[verus_spec(r =>
    ensures
        value_of(r) == Means::Str(
            formal::swapped(read_of(*of), read_of(*what), read_of(*new), case, first),
        ),
)]
pub fn replace_text(of: &Value, what: &Value, new: &Value, case: Case, first: bool) -> Value {
    let (of, what, new) = (text_in(of), text_in(what), text_in(new));
    text(&swapped(
        of.as_slice(),
        what.as_slice(),
        new.as_slice(),
        case,
        first,
    ))
}

/// Where a text first occurs in another, "from 0".
#[verus_spec(r =>
    ensures
        value_of(r) == match opentide_semantics::text::find(of@, read_of(*what), 0) {
            Some(at) => numbers::int_value(at as int),
            None => Means::Missing,
        },
)]
pub fn position_in_text(of: &str, what: &Value) -> Value {
    let of = characters(of);
    match first_of(of.as_slice(), text_in(what).as_slice(), 0) {
        Some(at) => int(i64::try_from(at).ok()),
        None => Value::Missing,
    }
}

/// "Turns the characters round."
#[verus_spec(r =>
    ensures
        value_of(r) == Means::Str(read_of(*of).reverse()),
)]
pub fn reverse(of: &Value) -> Value {
    let of = text_in(of);
    let mut out: Vec<char> = Vec::with_capacity(of.len());
    let mut i = of.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == of@.len() - i,
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == of@[of@.len() - 1 - k],
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        out.push(of[i]);
    }
    proof! { assert(out@ =~= of@.reverse()); }
    text(&out)
}

/// Some letters from a to z as those from A to Z, or the other way round.
#[verus_spec(r =>
    ensures
        r@ == if upper {
            of@.map_values(|c: char| ascii_upper(c))
        } else {
            of@.map_values(|c: char| ascii_lower(c))
        },
)]
pub(crate) fn cased(of: &[char], upper: bool) -> Vec<char> {
    let mut out: Vec<char> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == if upper {
                ascii_upper(of@[k])
            } else {
                ascii_lower(of@[k])
            },
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(if upper { capital(of[i]) } else { lower(of[i]) });
        i += 1;
    }
    proof! {
        assert(out@ =~= if upper {
            of@.map_values(|c: char| ascii_upper(c))
        } else {
            of@.map_values(|c: char| ascii_lower(c))
        });
    }
    out
}

/// A letter from a to z as the one from A to Z.
#[verus_spec(r =>
    ensures
        r == ascii_upper(c),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the number of a letter from A to Z is below 256"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_lowercase` has no specification"
)]
fn capital(c: char) -> char {
    if matches!(c, 'a'..='z') {
        (c as u32 - 32) as u8 as char
    } else {
        c
    }
}

/// A text in lower or upper case.
#[verus_spec(r =>
    ensures
        value_of(r) == Means::Str(
            match (case, upper) {
                (Case::Exact, _) => read_of(*of),
                (Case::Ascii, true) => read_of(*of).map_values(|c: char| ascii_upper(c)),
                (Case::Ascii, false) => read_of(*of).map_values(|c: char| ascii_lower(c)),
                (_, true) => unicode_upper(read_of(*of), case is Full),
                (_, false) => unicode_lower(read_of(*of), case is Full),
            },
        ),
)]
pub fn change_case(of: &Value, case: Case, upper: bool) -> Value {
    let of = text_in(of);
    match case {
        Case::Exact => text(&of),
        Case::Ascii => text(&cased(of.as_slice(), upper)),
        Case::Simple => text(&unicode::cased(of.as_slice(), false, upper)),
        Case::Full => text(&unicode::cased(of.as_slice(), true, upper)),
    }
}

/// The first units of a text; for a longer one `missing`, when that is asked.
#[verus_spec(r =>
    ensures
        value_of(r) == if formal::length(read_of(*of), unit) > max && past is Missing {
            Means::Missing
        } else {
            Means::Str(formal::between(read_of(*of), unit, 0, max as int))
        },
)]
pub fn truncate(of: &Value, max: u64, unit: TextUnit, past: PastLength) -> Value {
    let of = text_in(of);
    if length(of.as_slice(), unit) > u128::from(max) && matches!(past, PastLength::Missing) {
        return Value::Missing;
    }
    text(&between(of.as_slice(), unit, 0, i128::from(max)))
}
