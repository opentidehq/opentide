//! What `sort()`, `table()`, `head()` and `tail()` read of their arguments, from
//! LogScale's pages.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Stage, arranged};
#[cfg(verus_keep_ghost)]
use super::super::{Event, Events, there};
#[cfg(verus_keep_ghost)]
use super::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of};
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

/// Whether none of some names is empty.
pub open spec fn all_named(names: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0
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
            if all_named(fields) {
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

// ---- What the stages give
/// A value that a field of LogScale's may hold, which a sort compares: none, a bool,
/// a number or a text.
pub open spec fn plain(v: Value) -> bool {
    v is Missing || v is Bool || v is Real || v is Str || (v matches Value::Int(n) && fits(n))
}

/// Whether an event has in the fields of a sort what it compares, and its time where
/// the last of them is the time. Narrower than [`compared_by`], which [`sort_means`]
/// asks: the proofs of the first rows by one key state this.
pub open spec fn sortable(by: Seq<rows::By>, e: Event) -> bool {
    &&& forall|k: int| 0 <= k < by.len() ==> plain(e((#[trigger] by[k]).field))
    &&& by.len() > 0 && by.last().field == "@timestamp"@ ==> there(e("@timestamp"@))
}

/// Whether every one of some events is one that a sort compares.
pub open spec fn all_sortable(by: Seq<rows::By>, events: Events) -> bool {
    forall|i: int| 0 <= i < events.len() ==> sortable(by, #[trigger] events[i])
}

/// What `stage` gives, in any order where no later stage finds the rows in it.
pub open spec fn in_any_order(lost: bool, stage: Stage) -> Stage {
    |g: Ground, before: Events, after: Events|
        if lost {
            exists|made: Events, order: Seq<int>|
                {
                    &&& #[trigger] stage(g, before, made)
                    &&& #[trigger] is_order(order, made.len())
                    &&& after == arranged(made, order)
                }
        } else {
            stage(g, before, after)
        }
}

/// `sort()` of events that have what it compares. Of others it says nothing here.
pub open spec fn sorted(by: Seq<rows::By>, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        all_sortable(by, before) ==> rows::sort(rows_asked(g), before, by, limit, after)
}

/// `table()` of events that have what its `sortby` compares.
pub open spec fn tabled(fields: Seq<Text>, by: Seq<rows::By>, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        all_sortable(by, before) ==> rows::table(rows_asked(g), before, fields, by, limit, after)
}

/// Whether a call of `sort()` asks for the first `limit` rows by these keys: `field`
/// is "_count" unless it is given (functions-sort).
pub open spec fn sort_asked(call: Call, by: Seq<rows::By>, limit: nat) -> bool {
    &&& no_others(call, seq!["field"@, "order"@, "type"@, "reverse"@, "limit"@])
    &&& keys_asked(args_of(call), "field"@, "_count"@, by)
    &&& limit_given(args_of(call)) == Some(limit)
}

/// Whether a call of `table()` asks for these columns of the first `limit` rows by
/// these keys: `fields` is required, and `sortby` is "@timestamp" unless it is given
/// (functions-table).
pub open spec fn table_asked(call: Call, fields: Seq<Text>, by: Seq<rows::By>, limit: nat) -> bool {
    &&& no_others(call, seq!["fields"@, "sortby"@, "order"@, "type"@, "reverse"@, "limit"@])
    &&& names_given(args_of(call), "fields"@) == Some(fields)
    &&& fields.len() > 0
    &&& all_named(fields)
    &&& keys_asked(args_of(call), "sortby"@, "@timestamp"@, by)
    &&& limit_given(args_of(call)) == Some(limit)
}

// ---- head() and tail()
/// The field that `head()` and `tail()` go by, after stages that left these columns
/// (what the proofs of one column of time state; [`sort_means`] asks [`ended`]):
/// "@timestamp ..., if not available, the @ingesttimestamp field" (functions-tail).
/// None where the two may both be there and no one column has the time of a row, or
/// where neither is.
pub open spec fn gone_by(cols: Layout) -> Option<Text> {
    let ingested = cols.made.contains(column_of("@ingesttimestamp"@)) || !cols.changed;
    if !cols.no_time || cols.made.contains(column_of("@timestamp"@)) {
        if cols.no_time && ingested {
            None
        } else {
            Some("@timestamp"@)
        }
    } else if ingested {
        Some("@ingesttimestamp"@)
    } else {
        None
    }
}

/// An event whose time is in the field gone by, as a value that a sort compares.
pub open spec fn dated(field: Text, e: Event) -> bool {
    &&& plain(e(field))
    &&& if field == "@timestamp"@ {
        there(e("@timestamp"@)) || !there(e("@ingesttimestamp"@))
    } else {
        !there(e("@timestamp"@))
    }
}

/// Whether every one of some events is so dated.
pub open spec fn all_dated(field: Text, events: Events) -> bool {
    forall|i: int| 0 <= i < events.len() ==> dated(field, #[trigger] events[i])
}

/// `head()` of events whose time is in the field gone by.
pub open spec fn headed(field: Text, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        all_dated(field, before) ==> rows::head(rows_asked(g), before, limit, after)
}

/// `tail()` of events whose time is in the field gone by.
pub open spec fn tailed(field: Text, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        all_dated(field, before) ==> rows::tail(rows_asked(g), before, limit, after)
}

/// Whether a call of `head()` or `tail()` asks for this many events.
pub open spec fn ends_asked(call: Call, limit: nat) -> bool {
    &&& no_others(call, seq!["limit"@])
    &&& limit_given(args_of(call)) == Some(limit)
}

// ---- What the four mean
/// Whether an event has in the fields of a sort what it compares: values that a
/// field may hold. Unlike [`sortable`], it asks nothing of the time: a row without
/// `@timestamp` stands where a row without the field stands ([`rows::group`]).
pub open spec fn compared_by(by: Seq<rows::By>, e: Event) -> bool {
    forall|k: int| 0 <= k < by.len() ==> plain(e((#[trigger] by[k]).field))
}

/// Whether every one of some events is so.
pub open spec fn all_compared(by: Seq<rows::By>, events: Events) -> bool {
    forall|i: int| 0 <= i < events.len() ==> compared_by(by, #[trigger] events[i])
}

/// `sort()`: the first `limit` events by its keys, each key in its turn ("Events can
/// be sorted by multiple fields"), whatever fields the events have.
pub open spec fn sorted_by(by: Seq<rows::By>, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        all_compared(by, before) ==> rows::sort(rows_asked(g), before, by, limit, after)
}

/// `table()`: the same, with the columns it names.
pub open spec fn tabled_by(fields: Seq<Text>, by: Seq<rows::By>, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        all_compared(by, before) ==> rows::table(rows_asked(g), before, fields, by, limit, after)
}

/// `head()` (`newest` false) and `tail()` (`newest` true): by "@timestamp ... If not
/// available, the @ingesttimestamp field is used instead" (functions-tail), event by
/// event, whatever the columns before them. Where an event has neither, "the search
/// will report the error", and nothing is said ([`rows::all_timed`]).
pub open spec fn ended(newest: bool, limit: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        if newest {
            rows::tail(rows_asked(g), before, limit, after)
        } else {
            rows::head(rows_asked(g), before, limit, after)
        }
}

/// The least `limit` a function takes: "Minimum 1" for `tail()`, "Minimum 0" for
/// `head()` (their parameter tables). The pages of `sort()` and `table()` give none,
/// so what they do with 0 is left open: 1 here, and 0 is a box.
pub open spec fn least_limit(name: Text) -> nat {
    if name == "head"@ {
        0
    } else {
        1
    }
}

/// `sort()`, `table()`, `head()` and `tail()`. What they give stands in their order,
/// or in any order where `lost`: the meaning of one stage cannot see whether a later
/// one reads the order, so it allows both (see the pull request of S-B, #5245).
pub open spec fn sort_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    let name = call.name@;
    if name == "sort"@ {
        exists|by: Seq<rows::By>, limit: nat, lost: bool|
            {
                &&& sort_asked(call, by, limit)
                &&& limit >= least_limit(name)
                &&& stage == #[trigger] in_any_order(lost, sorted_by(by, limit))
            }
    } else if name == "table"@ {
        exists|fields: Seq<Text>, by: Seq<rows::By>, limit: nat, lost: bool|
            {
                &&& table_asked(call, fields, by, limit)
                &&& limit >= least_limit(name)
                &&& stage == #[trigger] in_any_order(lost, tabled_by(fields, by, limit))
            }
    } else if name == "head"@ {
        exists|limit: nat, lost: bool|
            {
                &&& ends_asked(call, limit)
                &&& limit >= least_limit(name)
                &&& stage == #[trigger] in_any_order(lost, ended(false, limit))
            }
    } else if name == "tail"@ {
        exists|limit: nat, lost: bool|
            {
                &&& ends_asked(call, limit)
                &&& limit >= least_limit(name)
                &&& stage == #[trigger] in_any_order(lost, ended(true, limit))
            }
    } else {
        false
    }
}

} // verus!
