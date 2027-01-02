//! What a call of `array:sort()` asks: which array, into which, and in what order.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::words::Dir;

use super::super::super::elements::flat;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::sort_args;
use super::super::written::{each_once, given, text_written};

verus! {

/// The array that is sorted, the one written to, the direction and whether the elements
/// are read as numbers.
pub(in crate::cql) struct Sorting {
    pub(in crate::cql) name: String,
    pub(in crate::cql) out: String,
    pub(in crate::cql) order: Dir,
    pub(in crate::cql) number: bool,
}

} // verus!

/// What a call of `array:sort()` asks, where it is written in the form that the page has.
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> sort_args(*call) == Some(
            (asked.name@, asked.number, asked.order is Desc, asked.out@),
        ),
)]
pub(in crate::cql) fn sort_asked(call: &Call) -> Option<Sorting> {
    let parameters = ["array", "asArray", "order", "type"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let array = given(call, "array")?;
    let name = flat(text_written(array)?.as_str())?;
    let out = match given(call, "asArray") {
        Some(other) => flat(text_written(other)?.as_str())?,
        None => name.clone(),
    };
    let order = match given(call, "order") {
        None => Dir::Asc,
        Some(arg) => {
            let word = text_written(arg)?.as_str();
            if word == "asc" || word == "ascending" {
                Dir::Asc
            } else if word == "desc" || word == "descending" {
                Dir::Desc
            } else {
                return None;
            }
        }
    };
    let number = match given(call, "type") {
        None => false,
        Some(arg) => {
            let word = text_written(arg)?.as_str();
            if word == "number" {
                true
            } else if word == "string" {
                false
            } else {
                return None;
            }
        }
    };
    proof! {
        reveal_strlit("asc");
        reveal_strlit("ascending");
        reveal_strlit("desc");
        reveal_strlit("descending");
        reveal_strlit("number");
        reveal_strlit("string");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["array"@, "asArray"@, "order"@, "type"@]);
    }
    Some(Sorting {
        name,
        out,
        order,
        number,
    })
}
