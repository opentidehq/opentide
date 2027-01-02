//! The aggregate functions, read from a call: the rows each may give and the columns
//! those have, and what a call of one means as a stage.
//!
//! The functions are those of LogScale's pages (functions-<name>), with the parameters
//! of the catalogue (`data/catalogs/cql/functions.toml`) and the defaults the pages
//! state. A call that a page does not say enough of, or that writes a parameter this
//! reading has no meaning for, has no reading: only a box may stand for it. So has a
//! pipeline written where a function goes (`{ … }`): its meaning is that of the stages
//! in it, which this file does not read.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::numbers::duration_millis;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::times::zone_of;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    DEPTH, Event as Where, Layout, args_of, argument, items_of, room,
};
#[cfg(verus_keep_ghost)]
use super::super::aggregates::{self, Function};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Events, in_any_order, rows};
#[cfg(verus_keep_ghost)]
use super::columns::{name_in, names_given, of_parameters, once_each, rows_asked, spelled, switch};
#[cfg(verus_keep_ghost)]
use super::orders::{
    all_dated, all_named, all_sortable, counted, gone_by, keys_asked, limit_given, plain,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// The rows an aggregate function may give for the events of a group.
pub type Aggregator = spec_fn(Asked, Events, Events) -> bool;

/// What a call of an aggregate function is read as.
pub ghost struct Reading {
    /// Which rows the call may give for the events of a group.
    pub gives: Aggregator,
    /// The fields its rows may have, and whether each holds a number. An array is here
    /// by its name, for the fields of its elements. A field of the events that a
    /// function gives again (`head()`, `sort()`) is not here.
    pub columns: Seq<(Text, bool)>,
}

// ---- Arguments
/// The name of a result: what `as` says, else the page's.
pub open spec fn result_named(args: Seq<(Text, Arg)>, left_out: Text) -> Option<Text> {
    let named = match argument(args, "as"@) {
        None => Some(left_out),
        Some(arg) => name_in(arg),
    };
    match named {
        Some(name) => if name.len() > 0 {
            Some(name)
        } else {
            None
        },
        None => None,
    }
}

/// The name of a call's result.
pub open spec fn result_name(call: Call, left_out: Text) -> Option<Text> {
    result_named(args_of(call), left_out)
}

/// The field that a required parameter names; none where it is not given, is no name
/// or is empty.
pub open spec fn field_in(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Text> {
    match argument(args, parameter) {
        Some(arg) => match name_in(arg) {
            Some(name) => if name.len() > 0 {
                Some(name)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The fields that a required parameter names, at least one, none of them empty.
pub open spec fn fields_in(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Seq<Text>> {
    match (argument(args, parameter), names_given(args, parameter)) {
        (Some(_), Some(names)) => if names.len() > 0 && all_named(names) {
            Some(names)
        } else {
            None
        },
        _ => None,
    }
}

/// A whole number that a parameter gives, `left_out` where it is not given: decimal
/// digits from `least` to `most`, or the word `max` where the page allows it.
pub open spec fn number_in(
    args: Seq<(Text, Arg)>,
    parameter: Text,
    left_out: nat,
    least: nat,
    most: Option<nat>,
    max_word: Option<nat>,
) -> Option<nat> {
    match argument(args, parameter) {
        None => Some(left_out),
        Some(arg) => match spelled(arg) {
            Some(t) => if t == "max"@ && max_word is Some {
                max_word
            } else {
                match counted(t) {
                    Some(n) => if t.len() > 0 && least <= n && (most matches Some(m) ==> n <= m) {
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

/// Whether no argument fits no parameter, every one is of these and none is given twice.
pub open spec fn only(args: Seq<(Text, Arg)>, stray: bool, parameters: Seq<Text>) -> bool {
    !stray && of_parameters(args, parameters) && once_each(args)
}

/// An array's name as `array:union()` and `array:intersection()` take it: "the prefix of
/// the array" (functions-array-union), which the page of `array:intersection()` writes
/// as `"mailto[]"`. Either form names the array.
pub open spec fn array_given(args: Seq<(Text, Arg)>) -> Option<Text> {
    match field_in(args, "array"@) {
        Some(s) => {
            let name = if s.len() >= 2 && s[s.len() - 2] == '[' && s.last() == ']' {
                s.take(s.len() - 2)
            } else {
                s
            };
            if name.len() > 0 {
                Some(name)
            } else {
                None
            }
        },
        None => None,
    }
}

// ---- One function
/// The functions of one field and one result.
pub ghost enum OneField {
    /// `sum()`, the total of the field's numbers.
    Sum,
    /// `avg()`, the average of the field's numbers.
    Avg,
    /// `min()`, the smallest number of the field.
    Min,
    /// `max()`, the largest number of the field.
    Max,
    /// `range()`, the difference between the largest and the smallest number of the field.
    Range,
    /// `stdDev()`, the standard deviation of the field's numbers.
    StdDev,
}

/// The function of a name, with the name of its result unless `as` says another.
pub open spec fn one_field_of(name: Text) -> Option<(OneField, Text)> {
    if name == "sum"@ {
        Some((OneField::Sum, aggregates::sum_as()))
    } else if name == "avg"@ {
        Some((OneField::Avg, aggregates::avg_as()))
    } else if name == "min"@ {
        Some((OneField::Min, aggregates::min_as()))
    } else if name == "max"@ {
        Some((OneField::Max, aggregates::max_as()))
    } else if name == "range"@ {
        Some((OneField::Range, aggregates::range_as()))
    } else if name == "stdDev"@ {
        Some((OneField::StdDev, aggregates::std_dev_as()))
    } else {
        None
    }
}

/// Whether every event holds, in a field, what a field of LogScale's holds: none, a bool, a
/// number or a text, and a whole number that a 64-bit integer holds. A field with a time, an
/// address or a longer whole number is not one that these pages say anything of, as the
/// page of `sort()` says nothing of one (`orders::sortable`).
pub open spec fn plain_in(before: Events, field: Text) -> bool {
    forall|i: int| 0 <= i < before.len() ==> plain((#[trigger] before[i])(field))
}

/// What a function of one field gives, of events whose field is `plain_in`.
pub open spec fn one_field_gives(
    kind: OneField,
    q: Asked,
    before: Events,
    field: Text,
    name: Text,
    after: Events,
) -> bool {
    plain_in(before, field) ==> match kind {
        OneField::Sum => aggregates::sum(q, before, field, name, after),
        OneField::Avg => aggregates::avg(q, before, field, name, after),
        OneField::Min => aggregates::min(q, before, field, name, after),
        OneField::Max => aggregates::max(q, before, field, name, after),
        OneField::Range => aggregates::range(q, before, field, name, after),
        OneField::StdDev => aggregates::std_dev(q, before, field, name, after),
    }
}

/// `sum()`, `avg()`, `min()`, `max()`, `range()` and `stdDev()`: "field" is required and
/// may stand without its name, "as" names the result (functions-sum and the others).
pub open spec fn one_field(function: Text, args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    match one_field_of(function) {
        Some((kind, left_out)) => one_field_read(kind, left_out, args, stray),
        None => None,
    }
}

/// The same, of one of them.
pub open spec fn one_field_read(
    kind: OneField,
    left_out: Text,
    args: Seq<(Text, Arg)>,
    stray: bool,
) -> Option<Reading> {
    match (field_in(args, "field"@), result_named(args, left_out)) {
        (Some(field), Some(name)) => if only(args, stray, seq!["field"@, "as"@]) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        one_field_gives(kind, q, before, field, name, after),
                    columns: seq![(name, true)],
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `count()`: "field", "distinct" and "as" (functions-count). Only a field has
/// distinct values. A field that is empty is none: `count("")` has no reading.
pub open spec fn count_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    let field = match argument(args, "field"@) {
        None => Some(None),
        Some(arg) => match name_in(arg) {
            Some(name) => if name.len() > 0 {
                Some(Some(name))
            } else {
                None
            },
            None => None,
        },
    };
    let distinct = switch(args, "distinct"@, false);
    match (result_named(args, aggregates::count_as()), field, distinct) {
        (Some(name), Some(field), Some(distinct)) => if !stray && of_parameters(
            args,
            seq!["field"@, "distinct"@, "as"@],
        ) && once_each(args) && (field is None ==> !distinct) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::count(q, before, field, distinct, name, after),
                    columns: seq![(name, true)],
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `count()` of a call.
pub open spec fn count_reading(call: Call) -> Option<Reading> {
    count_read(args_of(call), call.stray)
}

/// A percentile as written and as a fraction: a whole number up to a hundred. One with
/// a fraction is not read here.
pub open spec fn percentile_item(arg: Arg) -> Option<(Text, (int, int))> {
    match spelled(arg) {
        Some(t) => match counted(t) {
            Some(n) => if t.len() > 0 && n <= 100 {
                Some((t, (n as int, 1int)))
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The percentiles asked for, each as written and as a fraction; "[50, 75, 99]" where
/// none is asked for (functions-percentile).
pub open spec fn percentiles_in(args: Seq<(Text, Arg)>) -> Option<Seq<(Text, (int, int))>> {
    match argument(args, "percentiles"@) {
        None => Some(aggregates::percentiles_default()),
        Some(arg) => {
            let items = items_of(arg);
            if items.len() > 0 && forall|i: int|
                0 <= i < items.len() ==> (#[trigger] percentile_item(items[i])) is Some {
                Some(Seq::new(items.len(), |i: int| percentile_item(items[i])->0))
            } else {
                None
            }
        },
    }
}

/// `percentile()`: "field", "percentiles", "as", "a prefix of output fields", and
/// "accuracy", 0.01 by default (functions-percentile). An accuracy that the call gives
/// is not read here.
pub open spec fn percentile_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    let prefix = match argument(args, "as"@) {
        None => Some(Seq::<char>::empty()),
        Some(arg) => match name_in(arg) {
            Some(p) => if p.len() > 0 {
                Some(p)
            } else {
                None
            },
            None => None,
        },
    };
    match (field_in(args, "field"@), percentiles_in(args), prefix) {
        (Some(field), Some(wanted), Some(prefix)) => if only(
            args,
            stray,
            seq!["field"@, "percentiles"@, "as"@],
        ) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::percentile(
                            q,
                            before,
                            field,
                            wanted,
                            aggregates::accuracy_default(),
                            prefix,
                            after,
                        ),
                    columns: Seq::new(
                        wanted.len(),
                        |i: int| (aggregates::percentile_name(prefix, wanted[i].0), true),
                    ),
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// The columns of some fields, none of them a number.
pub open spec fn texts(fields: Seq<Text>) -> Seq<(Text, bool)> {
    fields.map_values(|f: Text| (f, false))
}

/// `collect()`: "fields" is required, "limit" 2000 and at least 1, "multival" true,
/// "separator" "\n"; it "does not use an as parameter" (functions-collect).
pub open spec fn collect_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    let separator = match argument(args, "separator"@) {
        None => Some(aggregates::separator_default()),
        Some(arg) => spelled(arg),
    };
    match (
        fields_in(args, "fields"@),
        number_in(args, "limit"@, aggregates::collect_limit_default(), 1, None, None),
        switch(args, "multival"@, true),
        separator,
    ) {
        (Some(fields), Some(limit), Some(multival), Some(separator)) => if only(
            args,
            stray,
            seq!["fields"@, "limit"@, "multival"@, "separator"@],
        ) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::collect(q, before, fields, limit, separator, multival, after),
                    columns: texts(fields),
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `selectLast()`: "fields" is required (functions-selectlast).
pub open spec fn select_last_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    match fields_in(args, "fields"@) {
        Some(fields) => if only(args, stray, seq!["fields"@]) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::select_last(q, before, fields, after),
                    columns: texts(fields),
                },
            )
        } else {
            None
        },
        None => None,
    }
}

/// `selectFromMax()` and `selectFromMin()`: "field" and "include" are required
/// (functions-selectfrommax, -selectfrommin). As of `max()`, it is said of a field that
/// holds plain values ([`plain_in`]). `@timestamp` is one: a stage reads it as whole
/// milliseconds (`flow::folds_picked::lemma_timestamp_plain`), so what the page shows,
/// `selectFromMax(@timestamp, ..)`, is said: the most recent event. Of another field in
/// which an event was sent with a time, an address or a longer number, nothing is said.
pub open spec fn select_from_read(args: Seq<(Text, Arg)>, stray: bool, greatest: bool) -> Option<
    Reading,
> {
    match (field_in(args, "field"@), fields_in(args, "include"@)) {
        (Some(field), Some(include)) => if only(args, stray, seq!["field"@, "include"@]) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        plain_in(before, field) ==> aggregates::select_from(
                            q,
                            before,
                            field,
                            include,
                            greatest,
                            after,
                        ),
                    columns: texts(include),
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `array:union()` and `array:intersection()`: "array" is required, "as" names the
/// array they give (functions-array-union, -array-intersection).
pub open spec fn array_read(args: Seq<(Text, Arg)>, stray: bool, union: bool) -> Option<Reading> {
    let left_out = if union {
        aggregates::union_as()
    } else {
        aggregates::intersection_as()
    };
    match (array_given(args), result_named(args, left_out)) {
        (Some(array), Some(name)) => if only(args, stray, seq!["array"@, "as"@]) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        if union {
                            aggregates::array_union(q, before, array, name, after)
                        } else {
                            aggregates::array_intersection(q, before, array, name, after)
                        },
                    columns: seq![(name, false)],
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

// ---- Functions in a group: head(), tail(), sort() and table()
/// `head()` and `tail()` in a group: as stages, by the field that the time is in
/// (`orders::gone_by`), "limit" 200 (functions-head, -tail). Their rows are the events.
pub open spec fn ends_read(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    stray: bool,
    newest: bool,
) -> Option<Reading> {
    match (gone_by(cols), limit_given(args)) {
        (Some(field), Some(limit)) => if only(args, stray, seq!["limit"@]) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        all_dated(field, before) ==> if newest {
                            rows::tail(q, before, limit, after)
                        } else {
                            rows::head(q, before, limit, after)
                        },
                    columns: Seq::empty(),
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `sort()` in a group: "field" is "_count" unless it is given (functions-sort). Its rows
/// are the events.
pub open spec fn sort_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    match limit_given(args) {
        Some(limit) => if only(args, stray, seq!["field"@, "order"@, "type"@, "reverse"@, "limit"@])
            && exists|by: Seq<rows::By>| #[trigger] keys_asked(args, "field"@, "_count"@, by) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        exists|by: Seq<rows::By>| #[trigger]
                            keys_asked(args, "field"@, "_count"@, by) && (all_sortable(by, before)
                                ==> rows::sort(q, before, by, limit, after)),
                    columns: Seq::empty(),
                },
            )
        } else {
            None
        },
        None => None,
    }
}

/// `table()` in a group: "fields" is required, "sortby" is "@timestamp" unless it is
/// given (functions-table).
pub open spec fn table_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    match (fields_in(args, "fields"@), limit_given(args)) {
        (Some(fields), Some(limit)) => if only(
            args,
            stray,
            seq!["fields"@, "sortby"@, "order"@, "type"@, "reverse"@, "limit"@],
        ) && exists|by: Seq<rows::By>| #[trigger] keys_asked(args, "sortby"@, "@timestamp"@, by) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        exists|by: Seq<rows::By>| #[trigger]
                            keys_asked(args, "sortby"@, "@timestamp"@, by) && (all_sortable(
                                by,
                                before,
                            ) ==> rows::table(q, before, fields, by, limit, after)),
                    columns: texts(fields),
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

// ---- Time zones and spans of bucket() and timeChart()
/// A decimal digit's value; none for another character.
pub open spec fn digit_at(c: char) -> Option<int> {
    if '0' <= c <= '9' {
        Some(c as int - '0' as int)
    } else {
        None
    }
}

/// A zone as an offset east of UTC in milliseconds, where it is UTC or a fixed offset
/// (`+hh:mm`, as `zone_of` writes one); none for a region, whose offset changes.
pub open spec fn zone_millis(zone: Text) -> Option<int> {
    if zone == "UTC"@ {
        Some(0)
    } else if zone.len() == 6 && (zone[0] == '+' || zone[0] == '-') && zone[3] == ':' {
        match (digit_at(zone[1]), digit_at(zone[2]), digit_at(zone[4]), digit_at(zone[5])) {
            (Some(a), Some(b), Some(c), Some(d)) => {
                let size = (10 * a + b) * 3600000 + (10 * c + d) * 60000;
                Some(
                    if zone[0] == '-' {
                        -size
                    } else {
                        size
                    },
                )
            },
            _ => None,
        }
    } else {
        None
    }
}

/// "timezone": none where it is not given, which is the query's; a zone of the page of
/// time zones as its offset where it has one fixed, and as the query's where it is a
/// region (`aggregates::origin_allowed` then asks less). A text that names no zone has
/// no reading.
pub open spec fn timezone_in(args: Seq<(Text, Arg)>) -> Option<Option<int>> {
    match argument(args, "timezone"@) {
        None => Some(None),
        Some(arg) => match spelled(arg) {
            Some(s) => match zone_of(s) {
                Some(z) => Some(zone_millis(z)),
                None => None,
            },
            None => None,
        },
    }
}

/// "span", a relative time, "auto" unless it is given; "buckets", from 1 to 1500, makes
/// the engine pick it too (functions-bucket, -timechart). A width that the engine picks
/// is none. The two together are not read here.
pub open spec fn span_in(args: Seq<(Text, Arg)>) -> Option<Option<int>> {
    let buckets = argument(args, "buckets"@);
    match argument(args, "span"@) {
        None => match buckets {
            None => Some(None),
            Some(_) => match number_in(args, "buckets"@, 1, 1, Some(1500), None) {
                Some(_) => Some(None),
                None => None,
            },
        },
        Some(arg) => if buckets is Some {
            None
        } else {
            match spelled(arg) {
                Some(s) => if s == "auto"@ {
                    Some(None)
                } else {
                    match duration_millis(s) {
                        Some(n) => if n > 0 {
                            Some(Some(n))
                        } else {
                            None
                        },
                        None => None,
                    }
                },
                None => None,
            }
        },
    }
}

// ---- The functions, by name, and lists of them
/// The functions of a list, each with the events of the group asked of `q`.
pub open spec fn functions_of(q: Asked, of: Seq<Reading>) -> Seq<Function> {
    Seq::new(of.len(), |i: int| as_function(q, of[i]))
}

/// A reading as a function of events.
pub open spec fn as_function(q: Asked, reading: Reading) -> Function {
    |events: Events, rows: Events| (reading.gives)(q, events, rows)
}

/// The columns of the functions of a list, one after another.
pub open spec fn columns_of(of: Seq<Reading>) -> Seq<(Text, bool)> {
    Seq::new(of.len(), |i: int| of[i].columns).flatten()
}

/// A list of functions as `stats()` reads it (functions-stats).
pub open spec fn stats_of(of: Seq<Reading>) -> Reading {
    Reading {
        gives: |q: Asked, before: Events, after: Events|
            aggregates::stats(q, before, functions_of(q, of), after),
        columns: columns_of(of),
    }
}

/// A call of an aggregate function by its name and arguments, read `depth` deep: the
/// functions it is given are read one deeper, as far as [`DEPTH`] (a limit of ours).
/// The names without a reading here (`sankey()`, `percentage()`, `appendAggregation()`
/// in a group, and any other) have none.
pub open spec fn called_reading(
    cols: Layout,
    name: Text,
    args: Seq<(Text, Arg)>,
    stray: bool,
    depth: nat,
) -> Option<Reading>
    decreases room(depth), 4nat,
{
    if name == "count"@ {
        count_read(args, stray)
    } else if one_field_of(name) is Some {
        one_field(name, args, stray)
    } else if name == "percentile"@ {
        percentile_read(args, stray)
    } else if name == "collect"@ {
        collect_read(args, stray)
    } else if name == "selectLast"@ {
        select_last_read(args, stray)
    } else if name == "selectFromMax"@ || name == "selectFromMin"@ {
        select_from_read(args, stray, name == "selectFromMax"@)
    } else if name == "array:union"@ || name == "array:intersection"@ {
        array_read(args, stray, name == "array:union"@)
    } else if name == "head"@ || name == "tail"@ {
        ends_read(cols, args, stray, name == "tail"@)
    } else if name == "sort"@ {
        sort_read(args, stray)
    } else if name == "table"@ {
        table_read(args, stray)
    } else if name == "stats"@ {
        if only(args, stray, seq!["function"@]) {
            function_read(cols, args, depth)
        } else {
            None
        }
    } else if name == "groupBy"@ {
        group_by_read(cols, args, stray, depth)
    } else if name == "top"@ {
        top_read(args, stray)
    } else if name == "bucket"@ || name == "timeChart"@ {
        bucket_read(cols, args, stray, depth, name == "timeChart"@)
    } else {
        None
    }
}

/// What `function` is given: a function or a list of them, combined "using the rules
/// described for stats()"; "count(as=_count)" where it is not given (functions-groupby,
/// -stats, -bucket, -timechart). Parentheses around it say nothing of their own, as around
/// one function ([`item_reading`]): `function=([count(), sum(a)])` is the list.
pub open spec fn function_read(cols: Layout, args: Seq<(Text, Arg)>, depth: nat) -> Option<Reading>
    decreases room(depth), 2nat,
{
    match argument(args, "function"@) {
        None => count_read(Seq::empty(), false),
        Some(arg) => {
            let (bare, inner) = unparened(arg, depth);
            if inner >= depth {
                list_reading(cols, items_of(bare), inner)
            } else {
                None
            }
        },
    }
}

/// What stands inside the parentheses around an argument, and the depth it is read at.
pub open spec fn unparened(arg: Arg, depth: nat) -> (Arg, nat)
    decreases room(depth),
{
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Paren(inner) => if depth < DEPTH {
                unparened(*inner, depth + 1)
            } else {
                (arg, depth)
            },
            _ => (arg, depth),
        },
        _ => (arg, depth),
    }
}

/// A list of functions, `[f(), g()]`: each read, and combined as `stats()` combines them.
pub open spec fn list_reading(cols: Layout, items: Seq<Arg>, depth: nat) -> Option<Reading>
    decreases room(depth), 1nat,
{
    let read = Seq::new(items.len(), |i: int| item_reading(cols, items[i], depth));
    if forall|i: int| 0 <= i < read.len() ==> (#[trigger] read[i]) is Some {
        Some(stats_of(Seq::new(read.len(), |i: int| read[i]->0)))
    } else {
        None
    }
}

/// One function of a list: `f()`, `(f())`, or `name := f()`, which "is rewritten to
/// specify the as= argument" (syntax-fields). A negated call, a pipeline and anything
/// else has no reading.
pub open spec fn item_reading(cols: Layout, arg: Arg, depth: nat) -> Option<Reading>
    decreases room(depth), 0nat,
{
    if depth >= DEPTH {
        None
    } else {
        match arg.is {
            Given::Expr(x) => match x.is {
                Kind::Call(c) => if c.negated {
                    None
                } else {
                    called_reading(cols, c.name@, args_of(c), c.stray, depth + 1)
                },
                Kind::Paren(inner) => item_reading(cols, *inner, depth + 1),
                _ => None,
            },
            Given::Assign(a) => match a.value.is {
                Kind::Call(c) => if c.negated {
                    None
                } else {
                    called_reading(
                        cols,
                        c.name@,
                        args_of(c).push(("as"@, *a.field)),
                        c.stray,
                        depth + 1,
                    )
                },
                _ => None,
            },
            _ => None,
        }
    }
}

/// `groupBy()`: "field" is required and may stand without its name; "function"
/// `count(as=_count)`; "limit" 20,000, at most 1,000,000, which `max` is
/// (functions-groupby). An empty list of fields is all events in one group.
pub open spec fn group_by_read(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    stray: bool,
    depth: nat,
) -> Option<Reading>
    decreases room(depth), 3nat,
{
    let fields = match (argument(args, "field"@), names_given(args, "field"@)) {
        (Some(_), Some(names)) => if all_named(names) {
            Some(names)
        } else {
            None
        },
        _ => None,
    };
    match (
        fields,
        function_read(cols, args, depth),
        number_in(
            args,
            "limit"@,
            aggregates::group_limit_default(),
            1,
            Some(1000000),
            Some(1000000),
        ),
    ) {
        (Some(fields), Some(inner), Some(limit)) => if only(
            args,
            stray,
            seq!["field"@, "function"@, "limit"@],
        ) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::group_by(
                            q,
                            before,
                            fields,
                            as_function(q, inner),
                            limit,
                            after,
                        ),
                    columns: texts(fields) + inner.columns,
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// What `top()` weighs a group by, and the name of the result unless `as` says
/// another: a count, "_count"; `sum`, "_sum"; `max`, which the page names only in
/// "sort(_max)", so `as` is then asked for. One of `sum` and `max` at most.
pub open spec fn weighed_by(args: Seq<(Text, Arg)>) -> Option<
    (Option<(Text, bool)>, Option<Text>),
> {
    match (argument(args, "sum"@), argument(args, "max"@)) {
        (None, None) => Some((None, Some(aggregates::count_as()))),
        (Some(_), None) => match field_in(args, "sum"@) {
            Some(f) => Some((Some((f, true)), Some(aggregates::sum_as()))),
            None => None,
        },
        (None, Some(_)) => match field_in(args, "max"@) {
            Some(f) => Some((Some((f, false)), None)),
            None => None,
        },
        _ => None,
    }
}

/// The weight of a group of `top()`.
pub open spec fn weight(by: Option<(Text, bool)>) -> spec_fn(Events) -> Value {
    match by {
        None => aggregates::weigh_count(),
        Some((f, true)) => aggregates::weigh_sum(f),
        Some((f, false)) => aggregates::weigh_max(f),
    }
}

/// `top()` as the meaning says it, where its sums are exact: a sum that may be rounded
/// ([`aggregates::summed`]) leaves the order of the groups open, and so any rows.
pub open spec fn top_gives(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    limit: nat,
    by: Option<(Text, bool)>,
    name: Text,
    rest: Option<Text>,
    after: Events,
) -> bool {
    (by matches Some((f, true)) ==> aggregates::exact_sums(
        aggregates::numbers_of(aggregates::present_in(before, fields), f),
    )) ==> aggregates::top(q, before, fields, limit, weight(by), name, rest, after)
}

/// `top()`: "field" is required; "limit" 10, at least 1; "rest" adds a row "labeled"
/// with its text, none for "false"; "percent" is not read here; "error" only sets when
/// a warning is shown, from 0 to 100 (functions-top).
pub open spec fn top_read(args: Seq<(Text, Arg)>, stray: bool) -> Option<Reading> {
    let rest = match argument(args, "rest"@) {
        None => Some(None),
        Some(arg) => match spelled(arg) {
            Some(t) => if t == "false"@ {
                Some(None)
            } else {
                Some(Some(t))
            },
            None => None,
        },
    };
    let error = number_in(args, "error"@, 5, 0, Some(100), None);
    match (
        fields_in(args, "field"@),
        weighed_by(args),
        number_in(args, "limit"@, aggregates::top_limit_default(), 1, None, None),
        rest,
        switch(args, "percent"@, false),
    ) {
        (Some(fields), Some((by, named)), Some(limit), Some(rest), Some(false)) => match named {
            Some(left_out) => match result_named(args, left_out) {
                Some(name) => if only(
                    args,
                    stray,
                    seq!["field"@, "as"@, "error"@, "limit"@, "max"@, "percent"@, "rest"@, "sum"@],
                ) && error is Some {
                    Some(
                        Reading {
                            gives: |q: Asked, before: Events, after: Events|
                                top_gives(q, before, fields, limit, by, name, rest, after),
                            columns: texts(fields).push((name, true)),
                        },
                    )
                } else {
                    None
                },
                None => None,
            },
            None => match argument(args, "as"@) {
                Some(_) => match result_named(args, Seq::empty()) {
                    Some(name) => if only(
                        args,
                        stray,
                        seq![
                            "field"@,
                            "as"@,
                            "error"@,
                            "limit"@,
                            "max"@,
                            "percent"@,
                            "rest"@,
                            "sum"@,
                        ],
                    ) && error is Some {
                        Some(
                            Reading {
                                gives: |q: Asked, before: Events, after: Events|
                                    top_gives(q, before, fields, limit, by, name, rest, after),
                                columns: texts(fields).push((name, true)),
                            },
                        )
                    } else {
                        None
                    },
                    None => None,
                },
                None => None,
            },
        },
        _ => None,
    }
}

/// `bucket()` and `timeChart()`: "span" (which may stand without its name in
/// `bucket()`), "buckets", "function" `count(as=_count)`, "limit" 10 and at most 500,
/// "timezone"; `bucket()` groups by "field" too, `timeChart()` by "series", one field,
/// which may stand without its name (functions-bucket, -timechart). "minSpan" and
/// "unit" are not read here. The rows have `_bucket`, "the corresponding bucket's start
/// time in milliseconds".
pub open spec fn bucket_read(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    stray: bool,
    depth: nat,
    chart: bool,
) -> Option<Reading>
    decreases room(depth), 3nat,
{
    let fields = if chart {
        match argument(args, "series"@) {
            None => Some(Seq::<Text>::empty()),
            Some(_) => match field_in(args, "series"@) {
                Some(f) => Some(seq![f]),
                None => None,
            },
        }
    } else {
        match names_given(args, "field"@) {
            Some(names) => if all_named(names) {
                Some(names)
            } else {
                None
            },
            None => None,
        }
    };
    let grouping = if chart {
        "series"@
    } else {
        "field"@
    };
    match (
        fields,
        span_in(args),
        timezone_in(args),
        function_read(cols, args, depth),
        number_in(args, "limit"@, aggregates::series_limit_default(), 0, Some(500), None),
    ) {
        (Some(fields), Some(span), Some(zone), Some(inner), Some(limit)) => if only(
            args,
            stray,
            seq!["span"@, "buckets"@, grouping, "function"@, "limit"@, "timezone"@],
        ) {
            Some(
                Reading {
                    gives: |q: Asked, before: Events, after: Events|
                        aggregates::bucket(
                            q,
                            before,
                            span,
                            zone,
                            fields,
                            as_function(q, inner),
                            limit,
                            after,
                        ),
                    columns: seq![("_bucket"@, true)] + texts(fields) + inner.columns,
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

// ---- As stages
/// A function that stands as a stage of its own: the events of the search are one
/// group. It may read them in any order.
pub open spec fn alone(reading: Reading) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|read: Events| #[trigger]
            in_any_order(before, read) && (reading.gives)(rows_asked(g), read, after)
}

/// `appendAggregation()`: "preserves the original events and adds the aggregation
/// output after them" (functions-appendaggregation). The function may read them in any
/// order.
pub open spec fn appended(reading: Reading) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|read: Events, rows: Events|
            #![trigger in_any_order(before, read), (reading.gives)(rows_asked(g), read, rows)]
            in_any_order(before, read) && (reading.gives)(rows_asked(g), read, rows) && after
                == before + rows
}

/// `appendAggregation()`'s one parameter, "function", which is required.
pub open spec fn append_read(
    cols: Layout,
    args: Seq<(Text, Arg)>,
    stray: bool,
    depth: nat,
) -> Option<Reading> {
    if only(args, stray, seq!["function"@]) && argument(args, "function"@) is Some {
        function_read(cols, args, depth)
    } else {
        None
    }
}

/// The columns of the rows a grouping gives, before any is set: the events of the
/// search are gone.
pub open spec fn gathered() -> Layout {
    Layout {
        made: Set::empty(),
        numbers: Set::empty(),
        lists: Set::empty(),
        changed: true,
        no_time: true,
        event: Where::Lost,
        elements: Map::empty(),
        around: Seq::empty(),
    }
}

/// What a call or a list means that holds what is not read here yet: a pipeline in
/// braces where a function goes (`groupBy(u, function={ … })`), `sankey()` and
/// `percentage()`. It is not defined, so a proof can say nothing of them but under
/// `pending_holds`: the lowering of each is held by the pages' examples in
/// `tests/cases/cql.json` until then. A call the pages give no meaning to is a box, which
/// `a_cql_aggregate_that_has_no_reading_is_a_box` holds.
pub uninterp spec fn unread_means(query: Text, before: Layout, at: ByteSpan, stage: Stage) -> bool;

/// `count()`, `sum()` and the other aggregate functions, `stats()`, `groupBy()`,
/// `top()`, `bucket()`, `timeChart()`, `array:union()`, `array:intersection()` and
/// `appendAggregation()` as a stage. What has no reading here is [`unread_means`]. What
/// the columns behind it are is the module's to say. The rows of `top()` stand in the order
/// of their numbers, or in any where no later stage finds them in it, as those of `sort()`
/// (`orders::in_any_order`).
pub open spec fn aggregate_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    if call.name@ == "appendAggregation"@ {
        match append_read(before, args_of(call), call.stray, depth) {
            Some(reading) => stage == appended(reading),
            None => unread_means(query, before, call.at, stage),
        }
    } else {
        match called_reading(before, call.name@, args_of(call), call.stray, depth) {
            Some(reading) => if call.name@ == "top"@ {
                exists|lost: bool|
                    stage == #[trigger] super::orders::in_any_order(lost, alone(reading))
            } else {
                stage == alone(reading)
            },
            None => unread_means(query, before, call.at, stage),
        }
    }
}

/// `[f(), g()]` as a stage: "a shorthand syntax" of `stats()` (functions-stats).
pub open spec fn stats_means(
    query: Text,
    before: Layout,
    functions: Seq<Arg>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    match list_reading(before, functions, depth) {
        Some(reading) => stage == alone(reading),
        None => functions.len() > 0 && unread_means(query, before, functions[0].at, stage),
    }
}

} // verus!
