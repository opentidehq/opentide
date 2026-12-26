//! The arguments of the stages that write several fields of each event.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Does, Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, items_of, texts};
#[cfg(verus_keep_ghost)]
use super::super::{Event, rows, text_of, there};
#[cfg(verus_keep_ghost)]
use super::boxes::but_for;
#[cfg(verus_keep_ghost)]
use super::columns::{
    in_the_run, name_in, names_given, of_parameters, rows_asked, spelled, switch,
};

verus! {

// ---- lowercase()
/// The fields whose values `lowercase()` puts in lower case: "Lower-cases the contents
/// ... of a string field" (functions-lowercase). `field`, which may stand without its
/// name, is required; `include` is `values` unless it says field names, which is left
/// to a box, as `locale` is.
pub open spec fn lowercase_names(call: Call) -> Option<Seq<Text>> {
    let args = args_of(call);
    let values = match argument(args, "include"@) {
        Some(arg) => spelled(arg) == Some("values"@),
        None => true,
    };
    match names_given(args, "field"@) {
        Some(named) => if !call.stray && of_parameters(args, seq!["field"@, "include"@]) && values
            && named.len() > 0 {
            Some(named)
        } else {
            None
        },
        None => None,
    }
}

/// `lower()` of each of those fields, in place.
pub open spec fn lowercased(named: Seq<Text>) -> spec_fn(Ground, Event) -> Event {
    |g: Ground, x: Event|
        rows::lowercase(
            rows_asked(g),
            x,
            named,
            |v: Value| texts::cased_of(in_the_run(g), false, v),
        )
}

/// What `lowercase()` means.
pub open spec fn lowercase_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    lowercase_names(call) matches Some(named) && stage == each_by(
        super::super::super::flow::fills::made_by(lowercased(named)),
    ) && after == sets_in(before, unnumbered(named))
}

// ---- bitfield:extractFlags()
/// The number whose bits a module reads in a value: digits, after a `-` or nothing, that
/// fit 64 bits with a sign. The page takes more, "If the value in the input field is
/// larger, the lowest 64 bits will be used": of those the lowering says nothing.
pub open spec fn held_number(v: Value) -> Option<int> {
    let t = text_of(v);
    match rows::whole(t) {
        Some(n) => if t[0] != '+' && i64::MIN <= n <= i64::MAX {
            Some(n)
        } else {
            None
        },
        None => None,
    }
}

/// A flag as it is written, `[bit, name]`.
pub open spec fn flag_written(item: Arg) -> Option<(nat, Text)> {
    let pair = items_of(item);
    if pair.len() == 2 && spelled(pair[0]) is Some && name_in(pair[1]) is Some {
        match rows::whole(spelled(pair[0])->0) {
            Some(bit) => if 0 <= bit <= 63 && name_in(pair[1])->0.len() > 0 {
                Some((bit as nat, name_in(pair[1])->0))
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// Whether no two flags have one name.
pub open spec fn named_apart(flags: Seq<(nat, Text)>) -> bool {
    forall|i: int, j: int|
        #![trigger flags[i], flags[j]]
        0 <= i < flags.len() && 0 <= j < flags.len() && flags[i].1 == flags[j].1 ==> i == j
}

/// The flags of a parameter, `[[0, A], [1, B]]`, as they are written; none where one is
/// no flag, or two have one name, of which the page says nothing.
pub open spec fn flags_of(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Seq<(nat, Text)>> {
    match argument(args, parameter) {
        Some(arg) => {
            let items = items_of(arg);
            let flags = Seq::new(items.len(), |i: int| flag_written(items[i])->0);
            if items.len() > 0 && (forall|i: int|
                0 <= i < items.len() ==> flag_written(#[trigger] items[i]) is Some) && named_apart(
                flags,
            ) {
                Some(flags)
            } else {
                None
            }
        },
        None => None,
    }
}

/// The field, the flags and `onlyTrue` of `bitfield:extractFlags()`: `field` and
/// `output` are required, `onlyTrue` is false unless told.
pub open spec fn extract_flags_args(call: Call) -> Option<(Text, Seq<(nat, Text)>, bool)> {
    let args = args_of(call);
    let field = match argument(args, "field"@) {
        Some(arg) => name_in(arg),
        None => None,
    };
    match (field, flags_of(args, "output"@), switch(args, "onlyTrue"@, false)) {
        (Some(field), Some(flags), Some(only_true)) => if !call.stray && of_parameters(
            args,
            seq!["field"@, "onlyTrue"@, "output"@],
        ) && field.len() > 0 {
            Some((field, flags, only_true))
        } else {
            None
        },
        _ => None,
    }
}

/// The names of some flags.
pub open spec fn flag_names(flags: Seq<(nat, Text)>) -> Seq<Text> {
    flags.map_values(|flag: (nat, Text)| flag.1)
}

/// What `extractFlags()` makes of an event: what the page says, and for a value whose
/// bits no module reads, any values in the fields of the flags.
pub open spec fn flags_done(field: Text, flags: Seq<(nat, Text)>, only_true: bool) -> Does {
    |g: Ground, x: Event, y: Event|
        if there(x(field)) && held_number(x(field)) is None {
            but_for(x, y, Some(flag_names(flags).to_set()))
        } else {
            rows::extract_flags(rows_asked(g), x, field, flags, only_true, y)
        }
}

/// What `bitfield:extractFlags()` means.
pub open spec fn extract_flags_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    extract_flags_args(call) matches Some((field, flags, only_true)) && stage == each_by(
        flags_done(field, flags, only_true),
    ) && after == sets_in(before, unnumbered(flag_names(flags)))
}

} // verus!
