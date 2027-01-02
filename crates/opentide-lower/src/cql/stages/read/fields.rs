//! The arguments of the stages that write several fields of each event.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{between, length, trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::second;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Does, Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, items_of, texts};
#[cfg(verus_keep_ghost)]
use super::super::{Event, Events, rows, text_of, there};
#[cfg(verus_keep_ghost)]
use super::boxes::but_for;
#[cfg(verus_keep_ghost)]
use super::columns::{
    in_the_run, name_in, names_given, of_parameters, once_each, rows_asked, spelled, switch,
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
/// bits no module reads, any values in the fields of the flags. Its page does not say
/// what an event without the field gives (that of `extractFlagsAsArray()` says "nothing
/// happens" of its own array): any values in the fields of the flags there too.
pub open spec fn flags_done(field: Text, flags: Seq<(nat, Text)>, only_true: bool) -> Does {
    |g: Ground, x: Event, y: Event|
        if !there(x(field)) || held_number(x(field)) is None {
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

// ---- parseFixedWidth()
/// Where the column with this number begins: after the widths of those before it.
pub open spec fn start_of(widths: Seq<int>, i: int) -> int
    decreases i,
{
    if i <= 0 {
        0
    } else {
        start_of(widths, i - 1) + widths[i - 1]
    }
}

/// How long a text is where `parseFixedWidth()` counts its characters: in characters,
/// or in UTF-16 units, the profile's `fixed_width_unit`.
pub open spec fn width_unit(g: Ground) -> TextUnit {
    if second(g.env, "cql:fixed_width_unit"@) {
        TextUnit::Utf16
    } else {
        TextUnit::Char
    }
}

/// So many characters of a text from a place on, without space around them where they
/// are trimmed.
pub open spec fn cut(s: Text, unit: TextUnit, start: int, width: int, trim: bool) -> Text {
    let part = between(s, unit, start, start + width);
    if trim {
        let space = |c: char| unicode_space(c);
        trimmed_end(trimmed_start(part, space), space)
    } else {
        part
    }
}

/// How many columns a text reaches, counted from this one on: "sourcetask will not get
/// set as the input is too short" (functions-parsefixedwidth).
pub open spec fn reached(s: Text, unit: TextUnit, widths: Seq<int>, from: int) -> int
    decreases widths.len() - from,
{
    if 0 <= from < widths.len() && length(s, unit) > start_of(widths, from) {
        reached(s, unit, widths, from + 1)
    } else {
        from
    }
}

/// The columns that the value of a field reaches. The length is one of 64 bits, as
/// LogScale's and a module's numbers are: no field holds a longer text, and what the
/// function would make of one no page says.
pub open spec fn parts_of(g: Ground, v: Value, widths: Seq<int>, trim: bool) -> Seq<Text> {
    let (s, unit) = (text_of(v), width_unit(g));
    if there(v) && fits(length(s, unit) as int) {
        Seq::new(
            reached(s, unit, widths, 0) as nat,
            |i: int| cut(s, unit, start_of(widths, i), widths[i], trim),
        )
    } else {
        Seq::empty()
    }
}

/// The widths written, each a number above 0.
pub open spec fn widths_of(args: Seq<(Text, Arg)>) -> Option<Seq<int>> {
    match argument(args, "widths"@) {
        Some(arg) => {
            let items = items_of(arg);
            if forall|i: int|
                0 <= i < items.len() ==> (spelled(#[trigger] items[i]) matches Some(t) && (
                rows::whole(t) matches Some(n) && 0 < n)) {
                Some(Seq::new(items.len(), |i: int| rows::whole(spelled(items[i])->0)->0))
            } else {
                None
            }
        },
        None => None,
    }
}

/// The field, the columns, the widths and `trim` of `parseFixedWidth()`: `columns` and
/// `widths` are required, as many of each and no column twice; `field`, which may stand
/// without its name, is `@rawstring` unless told, and `trim` true.
pub open spec fn fixed_width_args(call: Call) -> Option<(Text, Seq<Text>, Seq<int>, bool)> {
    let args = args_of(call);
    let field = match argument(args, "field"@) {
        Some(arg) => name_in(arg),
        None => Some("@rawstring"@),
    };
    match (field, names_given(args, "columns"@), widths_of(args), switch(args, "trim"@, true)) {
        (Some(field), Some(columns), Some(widths), Some(trim)) => if !call.stray && of_parameters(
            args,
            seq!["columns"@, "field"@, "trim"@, "widths"@],
        ) && field.len() > 0 && columns.len() == widths.len() && columns.no_duplicates() {
            Some((field, columns, widths, trim))
        } else {
            None
        },
        _ => None,
    }
}

/// What `parseFixedWidth()` makes of an event.
pub open spec fn fixed_done(field: Text, columns: Seq<Text>, widths: Seq<int>, trim: bool) -> Does {
    |g: Ground, x: Event, y: Event|
        y == rows::parse_fixed_width(rows_asked(g), x, columns, parts_of(g, x(field), widths, trim))
}

/// What `parseFixedWidth()` means.
pub open spec fn fixed_width_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    fixed_width_args(call) matches Some((field, columns, widths, trim)) && stage == each_by(
        fixed_done(field, columns, widths, trim),
    ) && after == sets_in(before, unnumbered(columns))
}

// ---- beta:repeating()
/// A stage whose events are those it reads.
pub open spec fn unchanged() -> Stage {
    |g: Ground, before: Events, after: Events| rows::beta_repeating(rows_asked(g), before, after)
}

/// What `beta:repeating()` means: the events stay. Its `as` is a box.
pub open spec fn repeating_means(call: Call, stage: Stage) -> bool {
    &&& !call.stray
    &&& of_parameters(args_of(call), seq!["interval"@])
    &&& once_each(args_of(call))
    &&& stage == unchanged()
}

} // verus!
