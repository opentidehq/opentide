//! What `sort()`, `table()`, `head()` and `tail()` read of their arguments, from
//! LogScale's pages.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument};
#[cfg(verus_keep_ghost)]
use super::super::rows::{self, ReadAs, directed_by};
#[cfg(verus_keep_ghost)]
use super::columns::{items_given, names_given, of_parameters, once_each, spelled, switch};

verus! {

/// The number that decimal digits write; none where something else stands among them.
pub open spec fn counted(t: Text) -> Option<nat>
    decreases t.len(),
{
    if t.len() == 0 {
        Some(0)
    } else if '0' <= t.last() <= '9' {
        match counted(t.drop_last()) {
            Some(high) => Some((high * 10 + (t.last() as nat - '0' as nat)) as nat),
            None => None,
        }
    } else {
        None
    }
}

/// `limit`: "Default Value 200", "max" for the most, "Maximum value 200000"
/// (functions-sort, -table, -head, -tail).
pub open spec fn limit_given(args: Seq<(Text, Arg)>) -> Option<nat> {
    match argument(args, "limit"@) {
        None => Some(rows::row_limit()),
        Some(arg) => match spelled(arg) {
            Some(t) => if t == "max"@ {
                Some(200000)
            } else {
                match counted(t) {
                    Some(n) => if t.len() > 0 && n <= 200000 {
                        Some(n)
                    } else {
                        None
                    },
                    None => None,
                }
            },
            None => None,
        },
    }
}

/// The direction a word of `order` asks for, `true` for ascending: "asc" and "desc"
/// (functions-sort), and the old spellings the catalogue lists. Case says nothing.
pub open spec fn order_word(t: Text) -> Option<bool> {
    let word = fold(Case::Ascii, t);
    if word == "asc"@ || word == "asce"@ || word == "ascending"@ {
        Some(true)
    } else if word == "desc"@ || word == "des"@ || word == "descending"@ {
        Some(false)
    } else {
        None
    }
}

/// `type`: "number", "string" or "hex" (functions-sort).
pub open spec fn type_word(t: Text) -> Option<ReadAs> {
    let word = fold(Case::Ascii, t);
    if word == "number"@ {
        Some(ReadAs::Number)
    } else if word == "string"@ {
        Some(ReadAs::Text)
    } else if word == "hex"@ {
        Some(ReadAs::Hex)
    } else {
        None
    }
}

/// Whether a parameter is given for this many fields: not at all, once for all of
/// them, or once for each.
pub open spec fn for_fields(items: Seq<Arg>, n: nat) -> bool {
    items.len() <= 1 || items.len() == n
}

/// What is given to the field with this number.
pub open spec fn of_field(items: Seq<Arg>, k: int) -> Option<Arg> {
    if items.len() == 0 {
        None
    } else if items.len() == 1 {
        Some(items[0])
    } else {
        Some(items[k])
    }
}

/// What `reverse` says, where it is given.
pub open spec fn reverse_given(args: Seq<(Text, Arg)>) -> Option<Option<bool>> {
    if argument(args, "reverse"@) is None {
        Some(None)
    } else {
        match switch(args, "reverse"@, false) {
            Some(on) => Some(Some(on)),
            None => None,
        }
    }
}

/// The fields a parameter names, `left_out` where it names none. A name is not empty.
pub open spec fn fields_given(args: Seq<(Text, Arg)>, parameter: Text, left_out: Text) -> Option<
    Seq<Text>,
> {
    match names_given(args, parameter) {
        Some(names) => {
            let fields = if names.len() == 0 {
                seq![left_out]
            } else {
                names
            };
            if forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0 {
                Some(fields)
            } else {
                None
            }
        },
        None => None,
    }
}

/// Whether the field with this number is to be sorted as `by` says.
pub open spec fn key_asked(args: Seq<(Text, Arg)>, field: Text, k: int, by: rows::By) -> bool {
    let order = of_field(items_given(args, "order"@), k);
    let read = of_field(items_given(args, "type"@), k);
    &&& by.field == field
    &&& reverse_given(args) is Some
    &&& match order {
        Some(arg) => spelled(arg) is Some && order_word(spelled(arg)->0) is Some && directed_by(
            order_word(spelled(arg)->0),
            reverse_given(args)->0,
            by.ascending,
        ),
        None => directed_by(None, reverse_given(args)->0, by.ascending),
    }
    &&& match read {
        Some(arg) => spelled(arg) is Some && type_word(spelled(arg)->0) == Some(by.read),
        None => by.read == ReadAs::Number,
    }
}

/// Whether `by` are the fields that a call sorts by, those of `parameter`, each with
/// its direction and the way its values are read.
pub open spec fn keys_asked(
    args: Seq<(Text, Arg)>,
    parameter: Text,
    left_out: Text,
    by: Seq<rows::By>,
) -> bool {
    &&& fields_given(args, parameter, left_out) is Some
    &&& by.len() == fields_given(args, parameter, left_out)->0.len()
    &&& for_fields(items_given(args, "order"@), by.len())
    &&& for_fields(items_given(args, "type"@), by.len())
    &&& forall|k: int|
        0 <= k < by.len() ==> key_asked(
            args,
            fields_given(args, parameter, left_out)->0[k],
            k,
            #[trigger] by[k],
        )
}

/// Whether a call gives no argument but of these parameters, each once.
pub open spec fn no_others(call: Call, parameters: Seq<Text>) -> bool {
    !call.stray && of_parameters(args_of(call), parameters) && once_each(args_of(call))
}

} // verus!
