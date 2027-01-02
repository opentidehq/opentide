//! Calls: which way a call goes, by the profile's row for its function, and
//! the functions that are made here.
//!
//! Verus: proved in #5246
//!
//! Not what `arrays.min` and `arrays.length` of a repeated field give: [`coded_min`] and
//! [`coded_length`] say little or nothing.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth as Tells;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value as Has, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Argument as Written;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::NEST;
use super::aggs::AGGREGATES;
use super::arrays;
use super::arrays::list_of;
#[cfg(verus_keep_ghost)]
use super::boxes::{
    asked, box_value, carry, lemma_box_value, lemma_boxed_worth, lemma_grows_on,
    lemma_same_readable, lemma_simple_has_no_each, readable, readable_one, simple,
};
#[cfg(verus_keep_ghost)]
use super::captures::{each_holds, mir_groups, text_or_none};
use super::captures::{found, groups_in, is_said, swapped};
#[cfg(verus_keep_ghost)]
use super::coded::{as_flagged, speaks_of, terms_of};
use super::coded::{cut_at, first_written, in_a_row, text_or_default};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_one_grew, reads};
#[cfg(verus_keep_ghost)]
use super::compare::{of_each, single};
#[cfg(verus_keep_ghost)]
use super::dates::{
    dated, format_text, is_dated, is_second, is_written, lemma_default_setting, lemma_week_said,
    names_steady, reads_zone, takes_week, zone_at, zone_text,
};
use super::dates::{format_of, holds_still, timed};
use super::expr::is_literal;
use super::expr::regex_literal;
#[cfg(verus_keep_ghost)]
use super::expr::{
    covered as value_covered, gives_truth, gives_value, lemma_placed_worth, lemma_same_ready,
    lemma_still, ready, taken_reading, value_measure,
};
#[cfg(verus_keep_ghost)]
use super::expr::{covered as expr_covered, ready as expr_ready};
#[cfg(verus_keep_ghost)]
use super::fields::lists_last;
use super::fields::{self, Source};
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, has as has_column, input_of, lemma_fits_elsewhere, lemma_fits_fewer,
    lemma_same_input, proved_in, row_says, rows_hold, steps_at,
};
#[cfg(verus_keep_ghost)]
use super::gathering::{
    call_of, gathers_fields, group_call, group_fits, group_ready, lemma_group_column,
    lemma_group_meant, lemma_has_zero, lemma_same_group, path_at, read_as,
};
#[cfg(verus_keep_ghost)]
use super::kinds::{case_taken, goes_by, is_read, text_in, with_case, without_letters};
use super::kinds::{pattern_cased, put_case};
use super::letters::each_letter;
use super::listed::Whole;
#[cfg(verus_keep_ghost)]
use super::listed::{
    lemma_reads_alike, lemma_same_list, list_ready, lists_of, picks, read_arg, reads_list, told_arg,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Defined, defined};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{column_value, elements, item};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::is_filter as meaning_filter;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    argument, as_string, call_value, capture, coalesce, coded, coded_of, concat, folded, found_in,
    group, has_metric_argument, join, letter_case, literal_at, math_log, math_round,
    metric_argument, names_groups, replace, replaces, settings_written, split_text, takes,
    tests_text, text_or, time_part, trim, unix_seconds, vendor_told, vendor_told_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::is_boolean;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    boxed_as, boxed_as_at, calculated, called, counted, depth_limit, each_list, eaches_of,
    field_here, given, held, holds, leaf, literal_found, nested, source_at, takes_whole, tested,
    told, towers, value_in as meant,
};
use super::numbers::{logarithm, nearest, nearest_to};
#[cfg(verus_keep_ghost)]
use super::numbers::{rounds, rounds_to};
use super::parts::takes_list;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, preorder, takes_list_of, values_of};
#[cfg(verus_keep_ghost)]
use super::patterns::found_alike;
use super::patterns::{groups, patterns_of};
#[cfg(verus_keep_ghost)]
use super::readings::{chosen, has_group, unflagged};
use super::readings::{found_by, found_by_either, swapped_by};
#[cfg(verus_keep_ghost)]
use super::spelled::ends_repeated;
use super::stamps::seconds_of;
#[cfg(verus_keep_ghost)]
use super::stamps::{is_stamp, stamped};
use super::times::zone_of;
use super::trims::trimmed;
#[cfg(verus_keep_ghost)]
use super::words::of_word;
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_one_again};
#[cfg(verus_keep_ghost)]
use crate::fill::{Hole, expression_gives, has, number};
#[cfg(verus_keep_ghost)]
use crate::form::Boxed;
use crate::form::{
    Argument, Choice, Constant, Duration, Json, Predicate, Term, Unknown, Value, Why,
};
#[cfg(verus_keep_ghost)]
use crate::made::{box_says, dressed, lemma_dressed, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::profile::EntrySays;
use crate::profile::{Given, Lowers, Row, Signature, Template, asks};
use crate::texts::behind_flag;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{lemma_only_tells, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::single::{
    DEEP, all_alike, lemma_row_listed, lemma_row_truth_listed, reads_alike, reads_lists_at,
    some_reads_lists,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{
    elsewhere, lemma_row_plainly, lemma_row_truth, lemma_row_worth, row_truth, row_value,
    stays_worth, tidy, tidy_test,
};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_text_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_settled_gives, lemma_truth_tells, second, tells, true_when, worth};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::arithmetic;

/// The most arguments of a call that is lowered. One with more is a box as a
/// whole, with its text: never a call of the first of them.
#[verus_verify]
pub(super) const ARGUMENTS: usize = 32;

/// The arguments of a call that have a value, with the names of the named ones.
#[verus_spec(r =>
    ensures
        r@.len() == values_of(call.args@).len(),
        r@.len() == names_of(call.args@).len(),
        forall|i: int| 0 <= i < r@.len() ==> *(#[trigger] r@[i]).1 == values_of(call.args@)[i],
        forall|i: int|
            0 <= i < r@.len() ==> name_view((#[trigger] r@[i]).0) == names_of(call.args@)[i],
)]
pub(super) fn arguments(call: &Call) -> Vec<(Option<&str>, &Part)> {
    let mut out: Vec<(Option<&str>, &Part)> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= call.args@.len(),
            out@.len() == values_of(call.args@.take(k as int)).len(),
            out@.len() == names_of(call.args@.take(k as int)).len(),
            forall|i: int|
                0 <= i < out@.len() ==> *(#[trigger] out@[i]).1 == values_of(
                    call.args@.take(k as int),
                )[i],
            forall|i: int|
                0 <= i < out@.len() ==> name_view((#[trigger] out@[i]).0) == names_of(
                    call.args@.take(k as int),
                )[i],
        decreases call.args@.len() - k,
    ))]
    while k < call.args.len() {
        let a = &call.args[k];
        proof! {
            assert(call.args@.take(k as int + 1).drop_last() =~= call.args@.take(k as int));
            assert(call.args@.take(k as int + 1).last() == call.args@[k as int]);
        }
        if let Some(value) = &a.value {
            #[cfg_attr(
                not(verus_keep_ghost),
                expect(clippy::manual_map, reason = "Verus takes no closure here")
            )]
            let name = match &a.name {
                Some(n) => Some(n.as_str()),
                None => None,
            };
            out.push((name, value));
        }
        k += 1;
    }
    proof! { assert(call.args@.take(call.args@.len() as int) =~= call.args@); }
    out
}

/// Whether a call names an argument, which only a metric's does.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < call.args@.len() && (#[trigger] call.args@[i]).name is Some,
)]
pub(super) fn names_arguments(call: &Call) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= call.args@.len(),
            forall|i: int| 0 <= i < k ==> (#[trigger] call.args@[i]).name is None,
        decreases call.args@.len() - k,
    ))]
    while k < call.args.len() {
        if call.args[k].name.is_some() {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether a call has an argument that only a metrics function takes: a name
/// (`period:1d`), a word (`agg:max`) or the wildcard `*`.
#[verus_spec(r =>
    ensures
        r == has_metric_argument(*call),
)]
pub(super) fn metric_arguments(call: &Call) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= call.args@.len(),
            forall|i: int| 0 <= i < k ==> !metric_argument(*call, i),
        decreases call.args@.len() - k,
    ))]
    while k < call.args.len() {
        let a = &call.args[k];
        let found = a.name.is_some()
            || match &a.value {
                None => true,
                Some(of) => matches!(of.is, Kind::Word(_)),
            };
        if found {
            proof! { assert(metric_argument(*call, k as int)); }
            return true;
        }
        k += 1;
    }
    proof! { assert(!exists|i: int| metric_argument(*call, i)); }
    false
}

/// The text of a string literal, where the pages say what each escape of it is.
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> part.is matches Kind::Text(readings) && readings@.len() == 1
            && text@ == readings@[0]@,
        r is None ==> !(part.is matches Kind::Text(readings) && readings@.len() == 1),
)]
pub(super) fn string_of(part: &Part) -> Option<String> {
    match &part.is {
        Kind::Text(readings) => {
            if readings.len() == 1 {
                Some(readings[0].clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The names of the functions of texts, letter by letter.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! name_letters {
    () => {
        verus_proof_expr! {{
            reveal_strlit("strings.split");
            reveal_strlit("strings.trim");
            reveal_strlit("strings.ltrim");
            reveal_strlit("strings.rtrim");
            reveal_strlit("cast.as_string");
            reveal_strlit("strings.concat");
            reveal_strlit("strings.coalesce");
            reveal_strlit("re.capture");
            reveal_strlit("re.capture_all");
            reveal_strlit("re.replace");
            reveal_strlit("math.round");
            reveal_strlit("math.log");
            reveal_strlit("timestamp.as_unix_seconds");
            reveal_strlit("timestamp.get_date");
            reveal_strlit("timestamp.get_hour");
            reveal_strlit("timestamp.get_minute");
            reveal_strlit("timestamp.get_day_of_week");
            reveal_strlit("timestamp.get_week");
            reveal_strlit("timestamp.get_timestamp");
        }}
    };
}

/// The names of the open values, letter by letter.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! open_letters {
    () => {
        verus_proof_expr! {{
            reveal_strlit("yaral");
            reveal_strlit("trimmed_space");
            reveal_strlit("yaral:trimmed_space");
            reveal_strlit("round_half");
            reveal_strlit("yaral:round_half");
        }}
    };
}

verus! {

/// What the view of a name is.
pub(super) open spec fn name_view(name: Option<&str>) -> Option<Seq<char>> {
    match name {
        Some(n) => Some(n@),
        None => None,
    }
}

/// The names of the arguments that have a value, in their order.
pub(super) open spec fn names_of(args: Seq<Written>) -> Seq<Option<Seq<char>>>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        match args.last().value {
            Some(_) => names_of(args.drop_last()).push(
                match args.last().name {
                    Some(n) => Some(n@),
                    None => None,
                },
            ),
            None => names_of(args.drop_last()),
        }
    }
}

} // verus!

verus! {

/// Whether a call has an argument or a `nocase` that its function does not take: a
/// named argument, a word or `*` is a metrics function's, and no page has another
/// function take one; no page says that `nocase` may follow a function but `re.regex`.
pub(super) open spec fn refused(call: Call) -> bool {
    has_metric_argument(call) || (call.nocase && call.name@ != "re.regex"@)
}

/// The calls that are a box as a whole: one with too many arguments, one of a function
/// that the profile does not have or does not translate, and one that is not written as
/// its function takes it.
pub(super) open spec fn is_boxed(call: Call) -> bool {
    call.args@.len() > 32 || match defined(call.name@) {
        None | Some(Defined::Nothing) => true,
        Some(Defined::Value(row)) => refused(call) || call.nocase || !takes(row, call.args@.len()),
        Some(Defined::Test(row)) => refused(call) || !takes(row, call.args@.len()),
        _ => false,
    }
}

/// Whether a part is a string literal that has a text, or a regular expression.
spec fn is_text(part: Part) -> bool {
    part.is is Regex || (part.is matches Kind::Text(readings) && (readings@.len() == 1
        || readings@.len() == 2))
}

/// The text of a string literal with one reading, or of a regular expression.
pub(super) open spec fn one_text(part: Part) -> Option<Seq<char>> {
    match part.is {
        Kind::Regex(pattern) => Some(pattern@),
        Kind::Text(readings) if readings@.len() == 1 => Some(readings@[0]@),
        _ => None,
    }
}

/// The text of a string literal with one reading.
pub(super) open spec fn string_text(part: Part) -> Option<Seq<char>> {
    match part.is {
        Kind::Text(readings) if readings@.len() == 1 => Some(readings@[0]@),
        _ => None,
    }
}

/// Whether a function takes a regular expression and gives a text or a list.
pub(super) open spec fn is_regex(name: Seq<char>) -> bool {
    name == "re.capture"@ || name == "re.capture_all"@ || name == "re.replace"@
}

/// Whether a function is one of the trims.
pub(super) open spec fn is_trim(name: Seq<char>) -> bool {
    name == "strings.trim"@ || name == "strings.ltrim"@ || name == "strings.rtrim"@
}

/// Whether a call takes a regular expression that is read and has one group at most, and
/// for `re.replace` a text to put there whose escapes have a meaning.
pub(super) open spec fn of_regex(part: Part, call: Call, depth: nat) -> bool {
    let (name, many) = (call.name@, call.args@.len());
    &&& is_regex(name)
    &&& depth + 1 < depth_limit()
    &&& many == (if name == "re.replace"@ {
        3
    } else {
        2 as nat
    })
    &&& one_text(children(part)[1]) matches Some(pattern) && (mir_groups(
        pattern,
        name != "re.capture"@,
    ) matches Some(groups) && if name == "re.replace"@ {
        one_text(children(part)[2]) matches Some(new) && names_groups(new, groups as nat)
    } else {
        groups <= 1 && pattern.len() > 0
    })
}

/// Whether a function takes a regular expression whose string has an escape that no page
/// has, so that it is one of two.
pub(super) open spec fn two_read(name: Seq<char>, part: Part) -> bool {
    &&& is_regex(name)
    &&& children(part).len() > 1
    &&& children(part)[1].is matches Kind::Text(readings) && readings@.len() == 2
}

/// Whether a function takes this reading of its regular expression.
pub(super) open spec fn takes_reading(part: Part, name: Seq<char>, reading: Seq<char>) -> bool {
    mir_groups(reading, name != "re.capture"@) matches Some(groups) && if name == "re.replace"@ {
        string_text(children(part)[2]) matches Some(new) && names_groups(new, groups as nat)
    } else {
        groups <= 1 && reading.len() > 0
    }
}

/// Whether a call is a function of a regular expression with two readings, each of which it
/// takes: both start with `(?i)`, or neither, for `re.replace`.
pub(super) open spec fn of_two(part: Part, call: Call, depth: nat) -> bool {
    let (name, many) = (call.name@, call.args@.len());
    &&& !refused(call)
    &&& two_read(name, part)
    &&& depth + 1 < depth_limit()
    &&& many == (if name == "re.replace"@ {
        3
    } else {
        2 as nat
    })
    &&& children(part)[1].is matches Kind::Text(readings) && takes_reading(
        part,
        name,
        readings@[0]@,
    ) && takes_reading(part, name, readings@[1]@) && (name == "re.replace"@
        ==> "(?i)"@.is_prefix_of(readings@[0]@) == "(?i)"@.is_prefix_of(readings@[1]@))
}

/// The reading that the environment takes.
pub(super) open spec fn reading_of(part: Part, e: opentide_semantics::env::Env) -> Seq<char> {
    match children(part)[1].is {
        Kind::Text(readings) => readings@[if second(e, "yaral:string_escape"@) {
            1int
        } else {
            0int
        }]@,
        _ => Seq::empty(),
    }
}

/// Whether a call is one of the functions of texts that [`super::coded`],
/// [`super::trims`], [`super::letters`] and [`super::captures`] make, written as they take
/// them.
pub(super) open spec fn of_texts(part: Part, call: Call, depth: nat) -> bool {
    let (name, many) = (call.name@, call.args@.len());
    &&& !refused(call)
    &&& ((name == "strings.concat"@ || name == "strings.coalesce"@) && many > 0) || (name
        == "cast.as_string"@ && 1 <= many <= 2) || (is_trim(name) && many == 2 && depth + 1
        < depth_limit() && (children(part)[1].is matches Kind::Text(readings) && readings@.len()
        == 1)) || (name == "strings.split"@ && (many == 1 || (many == 2 && depth + 1 < depth_limit()
        && (children(part)[1].is matches Kind::Text(readings) && readings@.len() == 1))))
        || of_regex(part, call, depth) || ((name == "math.round"@ || name == "math.log"@) && many
        == 1) || (name == "math.round"@ && many == 2 && depth + 1 < depth_limit() && (children(
        part,
    )[1].is matches Kind::Int(places) && 0 <= places <= 15)) || of_date(part, call, depth)
        || of_stamp(part, call, depth)
}

/// Whether a call is one of the functions of arrays that [`super::arrays`] makes, written as
/// they take them: `arrays.length` of a path that goes through no repeated field but its
/// last, wherever it starts. For later: `arrays.length` of another path, and `arrays.min`.
pub(super) open spec fn of_arrays(part: Part, call: Call) -> bool {
    let many = call.args@.len();
    &&& takes_list_of(call.name@)
    &&& !refused(call)
    &&& (call.name@ == "arrays.join_string"@ && 1 <= many <= 2) || (call.name@ == "arrays.length"@
        && many == 1 && (children(part)[0].is matches Kind::Field(path) ==> one_list(path)))
}

/// Whether a path goes through no repeated field but its last in any query.
pub(super) open spec fn one_list(path: Path) -> bool {
    forall|l: Lowering| lists_last(#[trigger] steps_at(l, path))
}

/// Whether a call is `timestamp.as_unix_seconds` with a zone that has a name in the module.
/// For later: with another one.
pub(super) open spec fn of_stamp(part: Part, call: Call, depth: nat) -> bool {
    let many = call.args@.len();
    &&& call.name@ == "timestamp.as_unix_seconds"@
    &&& 1 <= many <= 2
    &&& many > 1 ==> depth + 1 < depth_limit() && (string_text(children(part)[1]) matches Some(zone)
        && (zone_text(zone) matches Some(by) && by.len() > 0))
}

/// The text that a query writes at an argument, or `default` where it has none there.
pub(super) open spec fn written_at(part: Part, at: int, default: Seq<char>) -> Seq<char> {
    if children(part).len() > at {
        string_text(children(part)[at])->0
    } else {
        default
    }
}

/// The zone of a function of a time as the module names it.
pub(super) open spec fn zone_of_call(part: Part, name: Seq<char>) -> Seq<char> {
    if children(part).len() > zone_at(name) {
        zone_text(string_text(children(part)[zone_at(name)])->0)->0
    } else {
        "GMT"@
    }
}

/// Whether a call is one of the functions of a time that [`super::dates`] makes, with a
/// format whose elements are known there and a zone that has a name in the module, whose
/// clocks never change where it asks for `WEEK`. For later: another of these calls.
pub(super) open spec fn of_date(part: Part, call: Call, depth: nat) -> bool {
    let (name, many) = (call.name@, call.args@.len());
    let last = zone_at(name);
    &&& is_dated(name)
    &&& 1 <= many <= last + 1
    &&& many > 1 ==> depth + 1 < depth_limit()
    &&& name == "timestamp.get_timestamp"@ && many > 1 ==> (string_text(
        children(part)[1],
    ) matches Some(said) && is_written(said))
    &&& many > last ==> (string_text(children(part)[last]) matches Some(zone) && (zone_text(
        zone,
    ) matches Some(by) && by.len() > 0))
    &&& name == "timestamp.get_timestamp"@ && many > 1 && string_text(children(part)[1]) == Some(
        "WEEK"@,
    ) ==> names_steady(zone_of_call(part, name))
}

/// Whether a call is `re.regex` with a regular expression that the query writes.
pub(super) open spec fn matches_literal(part: Part, call: Call, depth: nat) -> bool {
    &&& depth + 1 < depth_limit()
    &&& call.name@ == "re.regex"@
    &&& call.args@.len() == 2
    &&& one_text(children(part)[1]) is Some
}

/// Whether [`Lowering::call_value`] and [`Lowering::call_truth_of`] are proved of a
/// call: one that is a box, one whose row in the profile is an expression or a test
/// of values, and a function of texts that is made in code, where each argument is proved.
/// For later: `re.regex` with `nocase` and a pattern of the event, and those that the profile leaves to code and to the vendor.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 1nat,
{
    part.is matches Kind::Call(call) && (is_boxed(call) || (asks_vendor(call, depth)
        && !takes_list_of(call.name@)) || (match defined(call.name@) {
        Some(Defined::Value(_)) | Some(Defined::Test(_)) => true,
        Some(Defined::Here) => of_texts(part, call, depth) || of_two(part, call, depth)
            || of_arrays(part, call),
        _ => false,
    } && (call.nocase ==> matches_literal(part, call, depth)) && (takes_list_of(call.name@)
        ==> depth + 1 < depth_limit()) && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> value_covered(
            #[trigger] children(part)[i],
            depth + 1,
        )))
}

/// The term of an argument of a box that is one.
pub(super) open spec fn term_in(of: Argument) -> Term {
    match of {
        Argument::Of(term) => term,
        _ => arbitrary(),
    }
}

/// The name of a written argument, where it has one.
pub(super) open spec fn name_of(of: Written) -> Option<Seq<char>> {
    match of.name {
        Some(name) => Some(name@),
        None => None,
    }
}

/// Whether the lowering of an argument is proved to keep what is there: `*`, a filter, a
/// word, or a part that is covered.
pub(super) open spec fn argument_covered(of: Written, below: nat) -> bool
    decreases of,
{
    of.value matches Some(part) ==> meaning_filter(of) || part.is is Word || expr_covered(
        part,
        below,
    )
}

/// The same of each argument of a call.
pub(super) open spec fn arguments_covered(call: Call, below: nat) -> bool
    decreases call, 0nat,
{
    forall|i: int| 0 <= i < call.args@.len() ==> argument_covered(#[trigger] call.args@[i], below)
}

/// What an argument is: `*`, a word's own text, or the value of its part. This is the
/// meaning's `given` for a function that takes no whole list, as those that are boxes.
pub(super) open spec fn argument_value(q: Asked, of: Written, below: nat) -> Has {
    match of.value {
        None => Has::Str(seq!['*']),
        Some(part) => match part.is {
            Kind::Word(word) => Has::Str(word@),
            _ => meant(q, part, below, None),
        },
    }
}

/// [`argument_value`] of each argument of a call.
pub(super) open spec fn argument_values(q: Asked, call: Call, below: nat) -> Seq<Has> {
    Seq::new(call.args@.len(), |i: int| argument_value(q, call.args@[i], below))
}

/// What the vendor is told of one argument of a call (`vendor_told`).
pub(super) open spec fn argument_told(q: Asked, call: Call, i: int, below: nat) -> Has {
    let of = call.args@[i];
    let said = vendor_told_of(q, of, argument_value(q, of, below));
    match of.name {
        Some(name) => Has::List(seq![Has::Str(name@), said]),
        None => Has::List(seq![said]),
    }
}

/// What is needed of a filter to say what it is told: its box is asked of all that the
/// meaning tells it, and none of that is missing, as `list` leaves out what is.
pub(super) open spec fn filter_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    &&& simple(part)
    &&& readable(l, ctx, q, part, true)
    &&& forall|i: int| 0 <= i < told(q, part).len() ==> !((#[trigger] told(q, part)[i]) is Missing)
}

/// Whether a part is a call that the vendor is asked, with each of its arguments.
pub(super) open spec fn vendor_call(part: Part) -> bool {
    part.is matches Kind::Call(call) && defined(call.name@) == Some(Defined::Vendor) && !is_boxed(
        call,
    ) && !takes_list_of(call.name@) && !is_aggregate(call) && !call.nocase
}

/// An argument is as ready in a lowering that has grown.
pub(super) proof fn lemma_same_argument(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    of: Written,
    below: nat,
)
    requires
        grows(was, is),
    ensures
        argument_ready(is, ctx, q, of, below) == argument_ready(was, ctx, q, of, below),
    decreases of,
{
    if let Some(part) = of.value {
        lemma_same_filter(was, is, ctx, q, part);
        lemma_same_ready(was, is, ctx, q, part, below);
    }
}

/// A filter is as ready in a lowering that has grown.
proof fn lemma_same_filter(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, part: Part)
    requires
        grows(was, is),
    ensures
        filter_ready(is, ctx, q, part) == filter_ready(was, ctx, q, part),
{
    assert forall|k: int| 0 <= k < preorder(part).len() implies readable_one(
        is,
        ctx,
        q,
        #[trigger] preorder(part)[k],
    ) == readable_one(was, ctx, q, preorder(part)[k]) by {
        lemma_same_readable(was, is, ctx, q, preorder(part)[k]);
    }
}

/// What is needed of one argument to say what it is told: a filter is ready
/// ([`filter_ready`]), and another part is ready and has a value.
pub(super) open spec fn argument_ready(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    of: Written,
    below: nat,
) -> bool
    decreases of,
{
    &&& argument_covered(of, below)
    &&& of.value matches Some(part) ==> if meaning_filter(of) {
        filter_ready(l, ctx, q, part)
    } else {
        part.is is Word || expr_ready(l, ctx, q, part, below) && !(argument_value(
            q,
            of,
            below,
        ) is Missing)
    }
}

/// Whether a function's row tests a text in the letter case that a search's own setting may
/// change.
pub(super) open spec fn goes_by_case(name: Seq<char>) -> bool {
    tests_text(name) || name == "re.regex"@
}

/// What a call needs beside what its arguments need: a box is asked of all that the
/// meaning tells it, and a test of a text stands in a rule, as a search's own setting may
/// have it ignore case, and so does a regular expression. `cast.as_string` is asked of a value that
/// its page speaks of, and a function of a regular expression of a text.
pub(super) open spec fn call_ready(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
) -> bool {
    part.is matches Kind::Call(call) ==> {
        &&& is_boxed(call) ==> readable(l, ctx, q, part, false)
        &&& forall|i: int|
            0 <= i < children(part).len() && !is_boxed(call) ==> #[trigger] list_ready(
                l,
                ctx,
                q,
                part,
                i,
            )
        &&& (defined(call.name@) matches Some(Defined::Test(_))) && goes_by_case(call.name@)
            ==> !q.search
        &&& arrays::is_made(call.name@) && defined(call.name@) == Some(Defined::Here)
            ==> arrays::takes_these(call.name@, values_at(q, part, depth + 1))
        &&& call.name@ == "cast.as_string"@ && defined(call.name@) == Some(Defined::Here)
            ==> speaks_of(values_at(q, part, depth + 1))
        &&& two_read(call.name@, part) && defined(call.name@) == Some(Defined::Here) ==> argument(
            values_at(q, part, depth + 1),
            0,
        ) is Str
        &&& call.name@ == "strings.split"@ && defined(call.name@) == Some(Defined::Here) && text_or(
            values_at(q, part, depth + 1),
            1,
            seq![','],
        ).len() == 0 ==> argument(values_at(q, part, depth + 1), 0) is Str
        &&& is_regex(call.name@) && defined(call.name@) == Some(Defined::Here) ==> !q.search
            && reads_texts(call.name@, values_at(q, part, depth + 1))
        &&& call.name@ == "math.round"@ && defined(call.name@) == Some(Defined::Here) ==> {
            let of = argument(values_at(q, part, depth + 1), 0);
            if children(part).len() > 1 {
                children(part)[1].is matches Kind::Int(places) && rounds_to(of, places as int)
            } else {
                rounds(of)
            }
        }
        &&& call.name@ == "timestamp.as_unix_seconds"@ && defined(call.name@) == Some(Defined::Here)
            ==> {
            let values = values_at(q, part, depth + 1);
            &&& is_stamp(values, zone_of_call(part, call.name@))
            &&& readable(l, ctx, q, part, false)
            &&& children(part).len() > 1 ==> (string_text(children(part)[1]) matches Some(zone) && (
            zone_text(zone) matches Some(by) ==> reads_zone(zone, by)))
        }
        &&& call.name@ == "math.log"@ && defined(call.name@) == Some(Defined::Here) ==> readable(
            l,
            ctx,
            q,
            part,
            false,
        )
        &&& is_dated(call.name@) && defined(call.name@) == Some(Defined::Here) ==> {
            let values = values_at(q, part, depth + 1);
            let last = zone_at(call.name@);
            &&& is_second(values)
            &&& takes_week(
                call.name@,
                written_at(part, 1, "%F %T"@),
                values,
                zone_of_call(part, call.name@),
            )
            &&& !(children(part)[0].is is Int) ==> readable(l, ctx, q, part, false)
            &&& children(part)[0].is is Int ==> argument(values, 0) is Int
            &&& children(part).len() > last ==> (string_text(children(part)[last]) matches Some(
                zone,
            ) && (zone_text(zone) matches Some(by) ==> reads_zone(zone, by)))
        }
        &&& call.nocase && call.name@ == "re.regex"@ ==> single(values_at(q, part, depth + 1)[0])
            && (one_text(children(part)[1]) matches Some(pattern) ==> found_alike(pattern))
    }
}

/// Whether a function of a regular expression is asked of what its page speaks of.
pub(super) open spec fn reads_texts(name: Seq<char>, values: Seq<Has>) -> bool {
    if name == "re.replace"@ {
        argument(values, 0) is Str
    } else {
        text_or_none(values[0]) && (name == "re.capture_all"@ ==> each_holds(
            text_or(values, 1, Seq::empty()),
            values[0],
        ))
    }
}

/// The values of the arguments of a call that has no word, name or `*`.
pub(super) open spec fn values_at(q: Asked, part: Part, below: nat) -> Seq<Has> {
    Seq::new(
        children(part).len(),
        |i: int| told_arg(q, children(part)[i], of_lists(part) && !is_sought(part, i), below),
    )
}

/// Whether an argument is the one value that `arrays.contains` looks for.
pub(super) open spec fn is_sought(part: Part, i: int) -> bool {
    part.is matches Kind::Call(call) && call.name@ == "arrays.contains"@ && i > 0
}

/// What the terms of these arguments are worth.
spec fn read_at(q: Asked, part: Part, below: nat) -> Seq<Has> {
    Seq::new(children(part).len(), |i: int| read_arg(q, children(part)[i], of_lists(part), below))
}

/// Whether a part is a call of a function of arrays.
pub(super) open spec fn of_lists(part: Part) -> bool {
    part.is matches Kind::Call(call) && takes_list_of(call.name@)
}

/// What a call needs is the same of a lowering that has grown.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_same_call_ready(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
)
    requires
        grows(was, is),
    ensures
        call_ready(is, ctx, q, part, depth) == call_ready(was, ctx, q, part, depth),
{
    hide(readable);
    hide(is_boxed);
    hide(list_ready);
    hide(meant);
    hide(values_at);
    hide(is_dated);
    hide(is_regex);
    assert forall|i: int|
        #![trigger list_ready(is, ctx, q, part, i)]
        #![trigger list_ready(was, ctx, q, part, i)]
        list_ready(is, ctx, q, part, i) == list_ready(was, ctx, q, part, i) by {
        lemma_same_list(was, is, ctx, q, part, i);
    }
    lemma_same_readable_part(was, is, ctx, part);
    assert(readable(is, ctx, q, part, false) == readable(was, ctx, q, part, false));
}

/// The first argument of `re.regex` is no list.
proof fn lemma_regex_of(q: Asked, part: Part, below: nat)
    requires
        part.is matches Kind::Call(call) && call.name@ == "re.regex"@,
        children(part).len() > 0,
    ensures
        !of_lists(part),
        values_at(q, part, below)[0] == meant(q, children(part)[0], below, None),
{
    reveal_strlit("re.regex");
    reveal_strlit("arrays.");
    if of_lists(part) {
        assert("arrays."@[0] == 'a' && "re.regex"@[0] == 'r');
    }
}

/// Each argument of a call without a word, a name or `*` has a value: they are the parts
/// right under it.
proof fn lemma_all_values(args: Seq<Written>)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).value is Some,
    ensures
        values_of(args).len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> #[trigger] values_of(args)[i] == args[i].value->0,
    decreases args.len(),
{
    if args.len() > 0 {
        let before = args.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies (
        #[trigger] before[i]).value is Some by {
            assert(before[i] == args[i]);
        }
        lemma_all_values(before);
        assert(args.last() == args[args.len() - 1]);
        assert(args.last().value is Some);
    }
}

/// The same of a call that is not refused.
proof fn lemma_arguments(call: Call)
    requires
        !has_metric_argument(call),
    ensures
        values_of(call.args@).len() == call.args@.len(),
        forall|i: int|
            0 <= i < call.args@.len() ==> #[trigger] values_of(call.args@)[i]
                == call.args@[i].value->0,
{
    assert forall|i: int| 0 <= i < call.args@.len() implies (
    #[trigger] call.args@[i]).value is Some by {
        assert(!metric_argument(call, i));
    }
    lemma_all_values(call.args@);
}

/// The meaning of a call is what its function gives of its arguments.
#[verifier::spinoff_prover]
proof fn lemma_called(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
    ensures
        meant(q, part, depth, None) == called(q, part, depth, None),
{
    hide(call_value);
    hide(field_here);
    hide(each_list);
    hide(nested);
    hide(column_value);
    hide(counted);
    hide(held);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(calculated);
    assert(meant(q, part, depth, None) == leaf(q, part, depth, None));
}

/// A call gives the same of the same arguments.
broadcast proof fn lemma_given_alike(q: Asked, call: Call, a: Seq<Has>, b: Seq<Has>, unknown: Has)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> a[i] == b[i],
    ensures
        #[trigger] call_value(q, call, a, unknown) == #[trigger] call_value(q, call, b, unknown),
{
    assert(a =~= b);
}

/// What a call that is refused gives, whatever its arguments are.
#[verifier::spinoff_prover]
proof fn lemma_refused_value(q: Asked, call: Call, args: Seq<Has>, unknown: Has)
    requires
        is_boxed(call),
        call.args@.len() <= 32,
        args.len() == call.args@.len(),
    ensures
        call_value(q, call, args, unknown) == unknown,
{
    hide(coded);
    hide(found_in);
    hide(letter_case);
    hide(text_or);
    hide(argument);
    hide(vendor_told);
    hide(folded);
    hide(tests_text);
    hide(has_metric_argument);
    hide(takes);
    hide(row_value);
    hide(row_truth);
}

/// What a call gives whose row is an expression or a test of its values.
#[verifier::spinoff_prover]
proof fn lemma_row_given(q: Asked, call: Call, args: Seq<Has>, unknown: Has)
    requires
        !is_boxed(call),
        args.len() == call.args@.len(),
        !call.nocase,
        (defined(call.name@) matches Some(Defined::Test(_))) && goes_by_case(call.name@)
            ==> !q.search,
    ensures
        defined(call.name@) matches Some(Defined::Value(row)) ==> call_value(q, call, args, unknown)
            == row_value(q.env, q.own, q.now, row, args),
        defined(call.name@) matches Some(Defined::Test(row)) ==> call_value(q, call, args, unknown)
            == Has::Bool(row_truth(q.env, q.own, q.now, row, args) == Tells::True),
{
    hide(coded);
    hide(found_in);
    hide(letter_case);
    hide(text_or);
    hide(argument);
    hide(vendor_told);
    hide(folded);
    hide(tests_text);
    hide(has_metric_argument);
    hide(takes);
    hide(row_value);
    hide(row_truth);
}

/// What each argument of a call gives.
spec fn all_given(q: Asked, part: Part, call: Call, depth: nat) -> Seq<Has> {
    Seq::new(call.args@.len(), |i: int| given(q, part, call, i, depth, None))
}

/// The meaning of a call that is not too long is its function's.
#[verifier::spinoff_prover]
proof fn lemma_asked_of(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        call.args@.len() <= 32,
    ensures
        meant(q, part, depth, None) == call_value(
            q,
            call,
            all_given(q, part, call, depth),
            boxed_as(q, "yaral"@, part),
        ),
{
    hide(call_value);
    hide(field_here);
    hide(arithmetic);
    hide(towers);
    broadcast use lemma_given_alike;

    lemma_called(q, part, call, depth);
    let args = all_given(q, part, call, depth);
    assert(called(q, part, depth, None) == call_value(q, call, args, boxed_as(q, "yaral"@, part)));
}

/// The meaning of a call that is a box.
#[verifier::spinoff_prover]
proof fn lemma_box_meant(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        is_boxed(call),
    ensures
        meant(q, part, depth, None) == boxed_as(q, "yaral"@, part),
{
    hide(call_value);
    hide(is_boxed);
    hide(field_here);
    hide(arithmetic);
    hide(towers);
    if call.args@.len() <= 32 {
        lemma_asked_of(q, part, call, depth);
        let args = all_given(q, part, call, depth);
        lemma_refused_value(q, call, args, boxed_as(q, "yaral"@, part));
    } else {
        lemma_called(q, part, call, depth);
    }
}

/// The value of an argument that is no word and no `*`.
#[verifier::spinoff_prover]
proof fn lemma_given(q: Asked, part: Part, call: Call, i: int, depth: nat)
    requires
        part.is == Kind::Call(call),
        !has_metric_argument(call),
        0 <= i < call.args@.len(),
    ensures
        given(q, part, call, i, depth, None) == values_at(q, part, depth + 1)[i],
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    assert(!metric_argument(call, i));
    lemma_arguments(call);
}

/// The term of a call that only the vendor answers is worth what the meaning gives for it.
#[verifier::spinoff_prover]
proof fn lemma_vendor_value(
    was: Lowering,
    is: Lowering,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        call.args@.len() <= 32,
        vendor_call(part),
        asks_vendor(call, depth),
        answered_by_vendor(was, is, r, call, ctx, depth),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        assert(!group_call(part)) by {
            reveal_strlit("group");
        }
        assert forall|i: int| 0 <= i < call.args@.len() implies argument_ready(
            was,
            ctx,
            q,
            #[trigger] call.args@[i],
            depth + 1,
        ) by {
            assert(!of_each(part));
            assert(!of_word(part));
            assert(call_of(part) == call);
            assert(ready(was, ctx, q, part, depth));
            assert(call_of(part).args@[i] == call.args@[i]);
        }
        lemma_vendor_meant(q, part, call, depth);
    }
}

/// The meaning of such a call is the vendor's answer for what it is told.
#[verifier::spinoff_prover]
proof fn lemma_vendor_meant(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        call.args@.len() <= 32,
        vendor_call(part),
    ensures
        meant(q, part, depth, None) == (q.said)(
            call.name@,
            vendor_told(q, call, argument_values(q, call, depth + 1)),
        ),
{
    lemma_asked_of(q, part, call, depth);
    let args = all_given(q, part, call, depth);
    assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] args[i] == argument_values(
        q,
        call,
        depth + 1,
    )[i] by {
        assert(!takes_whole(call, i));
    }
    assert(args =~= argument_values(q, call, depth + 1));
    assert(call_value(q, call, args, boxed_as(q, "yaral"@, part)) == (q.said)(
        call.name@,
        vendor_told(q, call, args),
    ));
}

/// The meaning of a call whose row is an expression or a test of its values.
#[verifier::spinoff_prover]
proof fn lemma_row_meant(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        !is_boxed(call),
        !call.nocase,
        (defined(call.name@) matches Some(Defined::Test(_))) && goes_by_case(call.name@)
            ==> !q.search,
    ensures
        defined(call.name@) matches Some(Defined::Value(row)) ==> meant(q, part, depth, None)
            == row_value(q.env, q.own, q.now, row, values_at(q, part, depth + 1)),
        defined(call.name@) matches Some(Defined::Test(row)) ==> meant(q, part, depth, None)
            == Has::Bool(
            row_truth(q.env, q.own, q.now, row, values_at(q, part, depth + 1)) == Tells::True,
        ),
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(row_value);
    hide(row_truth);
    hide(takes);
    if defined(call.name@) is Some && (defined(call.name@)->0 is Value || defined(
        call.name@,
    )->0 is Test) {
        lemma_asked_of(q, part, call, depth);
        lemma_arguments(call);
        let args = all_given(q, part, call, depth);
        assert forall|i: int| 0 <= i < args.len() implies args[i] == values_at(
            q,
            part,
            depth + 1,
        )[i] by {
            lemma_given(q, part, call, i, depth);
        }
        assert(args =~= values_at(q, part, depth + 1));
        lemma_row_given(q, call, args, boxed_as(q, "yaral"@, part));
    }
}

/// The meaning of `re.regex` with `nocase` and a pattern that the query writes.
#[verifier::spinoff_prover]
proof fn lemma_regex_meant(q: Asked, part: Part, call: Call, pattern: Seq<char>, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        depth + 1 < depth_limit(),
        !q.totals.dom().contains(part.at),
        !q.totals.dom().contains(children(part)[1].at),
        !is_boxed(call),
        call.nocase,
        call.args@.len() == 2,
        children(part).len() == 2,
        !takes_list_of(call.name@),
        call.name@ == "re.regex"@,
        one_text(children(part)[1]) == Some(pattern),
        defined(call.name@) matches Some(Defined::Test(_)),
    ensures
        meant(q, part, depth, None) == Has::Bool(
            literal_found(pattern, values_at(q, part, depth + 1)[0], letter_case(q, true)),
        ),
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    lemma_asked_of(q, part, call, depth);
    lemma_arguments(call);
    let args = all_given(q, part, call, depth);
    assert forall|i: int| 0 <= i < args.len() implies args[i] == values_at(
        q,
        part,
        depth + 1,
    )[i] by {
        lemma_given(q, part, call, i, depth);
    }
    assert(args =~= values_at(q, part, depth + 1));
    lemma_text_meant(q, children(part)[1], depth + 1);
    lemma_one_again(args[0]);
    assert(one(args[1]) == Has::Str(pattern));
    assert(text_or(args, 1, Seq::empty()) == pattern);
    lemma_regex_value(q, call, args, boxed_as(q, "yaral"@, part), pattern);
}

/// What `re.regex` with `nocase` gives of the values of its arguments.
#[verifier::spinoff_prover]
proof fn lemma_regex_value(q: Asked, call: Call, args: Seq<Has>, unknown: Has, pattern: Seq<char>)
    requires
        !is_boxed(call),
        call.nocase,
        args.len() == 2,
        call.args@.len() == 2,
        call.name@ == "re.regex"@,
        text_or(args, 1, Seq::empty()) == pattern,
        one(one(args[0])) == one(args[0]),
        defined(call.name@) matches Some(Defined::Test(_)),
    ensures
        call_value(q, call, args, unknown) == Has::Bool(
            literal_found(pattern, args[0], letter_case(q, true)),
        ),
{
    hide(coded);
    hide(letter_case);
    hide(vendor_told);
    hide(folded);
    hide(tests_text);
    hide(takes);
    hide(row_value);
    hide(row_truth);
}

/// What a function of texts gives, of the values of its arguments.
spec fn texts_give(q: Asked, name: Seq<char>, args: Seq<Has>, unknown: Has) -> Has {
    if name == "re.capture"@ || name == "re.capture_all"@ {
        capture(
            argument(args, 0),
            text_or(args, 1, Seq::empty()),
            name == "re.capture_all"@,
            unknown,
        )
    } else if name == "math.round"@ {
        math_round(q, args, unknown)
    } else if name == "math.log"@ {
        math_log(args, unknown)
    } else if name == "timestamp.as_unix_seconds"@ {
        unix_seconds(args, unknown)
    } else if is_dated(name) {
        time_part(name, args, unknown)
    } else if name == "re.replace"@ {
        replace(
            argument(args, 0),
            text_or(args, 1, Seq::empty()),
            text_or(args, 2, Seq::empty()),
            unknown,
        )
    } else if name == "strings.concat"@ {
        concat(args)
    } else if name == "strings.coalesce"@ {
        coalesce(args)
    } else if name == "strings.split"@ {
        split_text(args)
    } else if name == "strings.trim"@ {
        trim(q, args, true, true)
    } else if name == "strings.ltrim"@ {
        trim(q, args, true, false)
    } else if name == "strings.rtrim"@ {
        trim(q, args, false, true)
    } else {
        as_string(args)
    }
}

/// Whether the texts are those that a function of texts has as its settings: the delimiter
/// of `strings.split`, the characters of a trim, a regular expression and what is put there.
spec fn set_to(part: Part, name: Seq<char>, by: Seq<char>, new: Seq<char>) -> bool {
    let many = children(part).len();
    &&& name == "strings.split"@ && many == 1 ==> by == seq![',']
    &&& (name == "strings.split"@ && many == 2) || is_trim(name) ==> many == 2 && (children(
        part,
    )[1].is matches Kind::Text(readings) && readings@.len() == 1 && readings@[0]@ == by)
    &&& is_regex(name) ==> many >= 2 && one_text(children(part)[1]) == Some(by)
    &&& name == "re.replace"@ ==> many == 3 && one_text(children(part)[2]) == Some(new)
    &&& name == "math.round"@ ==> if many > 1 {
        by.len() <= 15 && new.len() > 0 && children(part)[1].is == Kind::Int(by.len() as i64)
    } else {
        new.len() == 0
    }
    &&& name == "timestamp.as_unix_seconds"@ ==> if many > 1 {
        string_text(children(part)[1]) matches Some(zone) && zone_text(zone) == Some(by)
    } else {
        by == "GMT"@
    }
    &&& is_dated(name) ==> {
        &&& name == "timestamp.get_timestamp"@ ==> new == format_text(
            if many > 1 {
                string_text(children(part)[1])->0
            } else {
                "%F %T"@
            },
        )
        &&& if many > zone_at(name) {
            string_text(children(part)[zone_at(name)]) matches Some(zone) && zone_text(zone)
                == Some(by)
        } else {
            by == "GMT"@
        }
    }
}

/// Whether a function of texts with a setting is asked of these values.
spec fn takes_these(name: Seq<char>, values: Seq<Has>, by: Seq<char>, new: Seq<char>) -> bool {
    &&& name == "cast.as_string"@ ==> speaks_of(values)
    &&& name == "strings.split"@ ==> text_or(values, 1, seq![',']) == by && (by.len() == 0
        ==> argument(values, 0) is Str)
    &&& is_trim(name) || is_regex(name) ==> text_or(values, 1, Seq::empty()) == by
    &&& is_regex(name) ==> reads_texts(name, values)
    &&& name == "math.log"@ ==> values.len() == 1
    &&& name == "math.round"@ ==> if new.len() > 0 {
        values.len() == 2 && argument(values, 1) == Has::Int(by.len() as int) && rounds_to(
            argument(values, 0),
            by.len() as int,
        )
    } else {
        values.len() == 1 && rounds(argument(values, 0))
    }
    &&& name == "re.replace"@ ==> text_or(values, 2, Seq::empty()) == new
    &&& is_dated(name) ==> dated(name, values, by, new)
    &&& name == "timestamp.as_unix_seconds"@ ==> stamped(values, by)
}

/// Whether a function leaves to the vendor what it gives of some values: one of a time of what is
/// no whole number, `math.log` of what has no logarithm, `timestamp.as_unix_seconds` of a text that
/// is no time.
spec fn leaves_some(name: Seq<char>) -> bool {
    is_dated(name) || name == "math.log"@ || name == "timestamp.as_unix_seconds"@
}

/// Whether what such a function gives of those values is worth the vendor's answer. There is none
/// of the others, nor of a time that the query writes as a number.
spec fn other_worth(
    w: World,
    name: Seq<char>,
    other: Option<Term>,
    at: Scope,
    values: Seq<Has>,
    unknown: Has,
) -> bool {
    match other {
        Some(own) => worth(w, own, at, unknown),
        None => leaves_some(name) ==> is_dated(name) && argument(values, 0) is Int,
    }
}

/// Whether a text is one that the term of a function takes as its setting.
spec fn takes_setting(name: Seq<char>, by: Seq<char>, new: Seq<char>) -> bool {
    &&& name == "re.capture"@ || name == "re.capture_all"@ ==> (mir_groups(
        by,
        name == "re.capture_all"@,
    ) matches Some(groups) && groups <= 1 && by.len() > 0)
    &&& name == "re.replace"@ ==> replaces(by, new)
    &&& is_dated(name) || name == "timestamp.as_unix_seconds"@ ==> by.len() > 0
    &&& name == "math.round"@ ==> by.len() <= 15
}

/// Whether a function of texts is made in code by a term of its own.
spec fn is_made(name: Seq<char>) -> bool {
    name == "strings.concat"@ || name == "strings.coalesce"@ || name == "strings.split"@ || name
        == "cast.as_string"@ || is_trim(name) || is_regex(name) || name == "math.round"@ || name
        == "math.log"@ || is_dated(name) || name == "timestamp.as_unix_seconds"@
}

/// The open value that a function's term may have.
spec fn open_of(name: Seq<char>) -> Seq<char> {
    if name == "math.round"@ {
        "yaral:round_half"@
    } else {
        "yaral:trimmed_space"@
    }
}

/// The names of the functions that are made in code differ.
proof fn lemma_text_names(call: Call, name: Seq<char>)
    requires
        call.name@ == name,
        is_made(name),
    ensures
        name != "re.regex"@,
        !takes_list_of(name),
        (literal_at(call, 1) || !(name == "strings.split"@ || name == "math.round"@ || is_trim(name)
            || is_regex(name) || is_dated(name) || name == "timestamp.as_unix_seconds"@)) && (
        literal_at(call, 2) || !(name == "re.replace"@ || name == "timestamp.get_timestamp"@))
            ==> settings_written(call),
        forall|q: Asked, args: Seq<Has>, unknown: Has| #[trigger]
            coded_of(q, call, args, unknown) == texts_give(q, name, args, unknown),
{
    lemma_settings_of(call, name);
    lemma_coded_of(call, name);
}

/// Which arguments of the functions that are made in code are settings.
#[verifier::spinoff_prover]
proof fn lemma_settings_of(call: Call, name: Seq<char>)
    requires
        call.name@ == name,
        is_made(name),
    ensures
        name != "re.regex"@,
        !takes_list_of(name),
        (literal_at(call, 1) || !(name == "strings.split"@ || name == "math.round"@ || is_trim(name)
            || is_regex(name) || is_dated(name) || name == "timestamp.as_unix_seconds"@)) && (
        literal_at(call, 2) || !(name == "re.replace"@ || name == "timestamp.get_timestamp"@))
            ==> settings_written(call),
{
    hide(literal_at);
    reveal_strlit("strings.concat");
    reveal_strlit("strings.coalesce");
    reveal_strlit("strings.split");
    reveal_strlit("cast.as_string");
    reveal_strlit("re.regex");
    reveal_strlit("re.capture");
    reveal_strlit("re.capture_all");
    reveal_strlit("re.replace");
    reveal_strlit("group");
    reveal_strlit("arrays.");
    reveal_strlit("arrays.length");
    reveal_strlit("arrays.min");
    reveal_strlit("arrays.join_string");
    reveal_strlit("strings.trim");
    reveal_strlit("strings.ltrim");
    reveal_strlit("strings.rtrim");
    reveal_strlit("math.round");
    reveal_strlit("math.log");
    reveal_strlit("timestamp.as_unix_seconds");
    reveal_strlit("timestamp.get_timestamp");
    reveal_strlit("timestamp.get_");
    reveal_strlit("timestamp.get_date");
    reveal_strlit("timestamp.get_hour");
    reveal_strlit("timestamp.get_minute");
    reveal_strlit("timestamp.get_day_of_week");
    reveal_strlit("timestamp.get_week");
    if is_dated(name) {
        assert(name.subrange(0, 14) =~= "timestamp.get_"@);
    }
    assert(name[0] == 's' || name[0] == 'c' || name[0] == 'r' || name[0] == 'm' || name[0] == 't');
    assert("re.regex"@.len() == 8);
    assert("timestamp.get_"@[0] == 't' && "arrays."@[0] == 'a');
    assert(name[0] == 'r' || name[0] == 'm' || name[0] == 't' || name[8] == 'c' || name[8] == 's'
        || name[5] == 'a' || name[8] == 't' || name[9] == 't');
    assert("timestamp.as_unix_seconds"@[10] == 'a' && "timestamp.get_"@[10] == 'g');
}

/// What the functions that are made in code give.
#[verifier::spinoff_prover]
proof fn lemma_coded_of(call: Call, name: Seq<char>)
    requires
        call.name@ == name,
        is_made(name),
    ensures
        forall|q: Asked, args: Seq<Has>, unknown: Has| #[trigger]
            coded_of(q, call, args, unknown) == texts_give(q, name, args, unknown),
{
    hide(capture);
    hide(replace);
    hide(concat);
    hide(coalesce);
    hide(split_text);
    hide(as_string);
    hide(trim);
    hide(math_round);
    hide(math_log);
    hide(time_part);
    hide(unix_seconds);
    hide(text_or);
    hide(argument);
    reveal_strlit("strings.concat");
    reveal_strlit("strings.coalesce");
    reveal_strlit("strings.split");
    reveal_strlit("cast.as_string");
    reveal_strlit("re.regex");
    reveal_strlit("re.capture");
    reveal_strlit("re.capture_all");
    reveal_strlit("re.replace");
    reveal_strlit("group");
    reveal_strlit("arrays.");
    reveal_strlit("arrays.length");
    reveal_strlit("arrays.min");
    reveal_strlit("arrays.join_string");
    reveal_strlit("strings.trim");
    reveal_strlit("strings.ltrim");
    reveal_strlit("strings.rtrim");
    reveal_strlit("math.round");
    reveal_strlit("math.log");
    reveal_strlit("timestamp.as_unix_seconds");
    reveal_strlit("timestamp.get_timestamp");
    reveal_strlit("timestamp.get_");
    reveal_strlit("timestamp.get_date");
    reveal_strlit("timestamp.get_hour");
    reveal_strlit("timestamp.get_minute");
    reveal_strlit("timestamp.get_day_of_week");
    reveal_strlit("timestamp.get_week");
    if is_dated(name) {
        assert(name.subrange(0, 14) =~= "timestamp.get_"@);
    }
    assert(name[0] == 's' || name[0] == 'c' || name[0] == 'r' || name[0] == 'm' || name[0] == 't');
    assert("re.regex"@.len() == 8);
    assert("timestamp.get_"@[0] == 't' && "arrays."@[0] == 'a');
    assert(name[0] == 'r' || name[0] == 'm' || name[0] == 't' || name[8] == 'c' || name[8] == 's'
        || name[5] == 'a' || name[8] == 't' || name[9] == 't');
    assert("timestamp.as_unix_seconds"@[10] == 'a' && "timestamp.get_"@[10] == 'g');
}

/// The meaning of a function of texts.
#[verifier::spinoff_prover]
proof fn lemma_texts_meant(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        !is_boxed(call),
        of_texts(part, call, depth) || of_two(part, call, depth),
        defined(call.name@) == Some(Defined::Here),
    ensures
        meant(q, part, depth, None) == texts_give(
            q,
            call.name@,
            values_at(q, part, depth + 1),
            boxed_as(q, "yaral"@, part),
        ),
{
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(coded_of);
    hide(texts_give);
    hide(found_in);
    hide(row_value);
    hide(row_truth);
    lemma_text_names(call, call.name@);
    lemma_asked_of(q, part, call, depth);
    lemma_arguments(call);
    let args = all_given(q, part, call, depth);
    assert forall|i: int| 0 <= i < args.len() implies args[i] == values_at(
        q,
        part,
        depth + 1,
    )[i] by {
        lemma_given(q, part, call, i, depth);
    }
    assert(args =~= values_at(q, part, depth + 1));
    if (call.name@ == "strings.split"@ || call.name@ == "math.round"@ || is_trim(call.name@)
        || is_regex(call.name@) || is_dated(call.name@) || call.name@
        == "timestamp.as_unix_seconds"@) && call.args@.len() >= 2 {
        assert(!metric_argument(call, 1));
        assert(children(part)[1] == values_of(call.args@)[1]);
        assert(literal_at(call, 1));
    }
    if call.name@ == "re.replace"@ || (call.name@ == "timestamp.get_timestamp"@ && call.args@.len()
        == 3) {
        assert(!metric_argument(call, 2));
        assert(children(part)[2] == values_of(call.args@)[2]);
        assert(literal_at(call, 2));
    }
    assert(settings_written(call));
}

/// What the functions of arrays that are made in code give.
#[verifier::spinoff_prover]
proof fn lemma_arrays_of(q: Asked, call: Call, args: Seq<Has>, unknown: Has)
    requires
        arrays::is_made(call.name@),
        takes_list_of(call.name@),
    ensures
        coded(q, call, args, unknown) == arrays::lists_give(call.name@, args),
        call.name@ != "re.regex"@,
        !is_dated(call.name@),
{
    hide(literal_at);
    hide(join);
    hide(elements);
    hide(item);
    name_letters!();
    reveal_strlit("re.regex");
    reveal_strlit("group");
    reveal_strlit("arrays.");
    reveal_strlit("arrays.length");
    reveal_strlit("arrays.min");
    reveal_strlit("arrays.join_string");
    reveal_strlit("timestamp.get_");
    let name = call.name@;
    assert(name[0] == 'a');
    assert("timestamp.get_"@[0] == 't');
}

/// The meaning of a function of arrays that is made in code.
#[verifier::spinoff_prover]
proof fn lemma_arrays_meant(q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
        !is_boxed(call),
        of_arrays(part, call),
        defined(call.name@) == Some(Defined::Here),
    ensures
        meant(q, part, depth, None) == arrays::lists_give(
            call.name@,
            values_at(q, part, depth + 1),
        ),
{
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    hide(coded);
    hide(found_in);
    hide(row_value);
    hide(row_truth);
    lemma_asked_of(q, part, call, depth);
    lemma_arguments(call);
    let args = all_given(q, part, call, depth);
    assert forall|i: int| 0 <= i < args.len() implies args[i] == values_at(
        q,
        part,
        depth + 1,
    )[i] by {
        lemma_given(q, part, call, i, depth);
    }
    assert(args =~= values_at(q, part, depth + 1));
    lemma_arrays_of(q, call, args, boxed_as(q, "yaral"@, part));
}

/// The value of a string literal that is asked for.
#[verifier::spinoff_prover]
proof fn lemma_text_meant(q: Asked, part: Part, depth: nat)
    requires
        is_text(part),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
    ensures
        meant(q, part, depth, None) is Str,
        one_text(part) matches Some(text) ==> meant(q, part, depth, None) == Has::Str(text),
        part.is matches Kind::Text(readings) ==> readings@.len() == 2 ==> meant(
            q,
            part,
            depth,
            None,
        ) == Has::Str(
            readings@[if second(q.env, "yaral:string_escape"@) {
                1int
            } else {
                0int
            }]@,
        ),
{
    hide(each_list);
    hide(nested);
    hide(column_value);
    hide(counted);
    hide(held);
    hide(calculated);
    hide(called);
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    assert(meant(q, part, depth, None) == leaf(q, part, depth, None));
}

/// The value of a whole number that the query writes.
#[verifier::spinoff_prover]
proof fn lemma_number_meant(q: Asked, part: Part, depth: nat)
    requires
        part.is is Int,
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
    ensures
        part.is matches Kind::Int(n) ==> meant(q, part, depth, None) == Has::Int(n as int),
{
    hide(each_list);
    hide(nested);
    hide(column_value);
    hide(counted);
    hide(held);
    hide(calculated);
    hide(called);
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    assert(meant(q, part, depth, None) == leaf(q, part, depth, None));
}

/// A function of texts is asked of values that its term takes.
#[verifier::spinoff_prover]
proof fn lemma_text_takes(
    was: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    call: Call,
    by: Seq<char>,
    new: Seq<char>,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        children(part).len() == call.args@.len(),
        of_texts(part, call, depth),
        !is_dated(call.name@) && call.name@ != "timestamp.as_unix_seconds"@,
        defined(call.name@) == Some(Defined::Here),
        call_ready(was, ctx, q, part, depth),
        set_to(part, call.name@, by, new),
        forall|i: int|
            0 <= i < children(part).len() && is_text(children(part)[i]) && depth + 1 < depth_limit()
                ==> (#[trigger] values_at(q, part, depth + 1)[i]) is Str && (one_text(
                children(part)[i],
            ) matches Some(text) ==> values_at(q, part, depth + 1)[i] == Has::Str(text)),
        call.name@ == "math.round"@ && children(part).len() == 2 ==> (children(
            part,
        )[1].is matches Kind::Int(n) ==> values_at(q, part, depth + 1)[1] == Has::Int(n as int)),
    ensures
        takes_these(call.name@, values_at(q, part, depth + 1), by, new),
{
    hide(meant);
    hide(speaks_of);
    hide(rounds_to);
    name_letters!();
    let args = values_at(q, part, depth + 1);
    if args.len() >= 2 {
        lemma_one_again(args[1]);
        assert(is_text(children(part)[1]) && depth + 1 < depth_limit() ==> args[1] is Str);
    }
    if args.len() == 3 {
        lemma_one_again(args[2]);
        assert(is_text(children(part)[2]) && depth + 1 < depth_limit() ==> args[2] is Str);
    }
}

/// And so is one of a time.
#[verifier::spinoff_prover]
proof fn lemma_dated_takes(
    was: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    call: Call,
    by: Seq<char>,
    new: Seq<char>,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        children(part).len() == call.args@.len(),
        of_texts(part, call, depth),
        is_dated(call.name@),
        defined(call.name@) == Some(Defined::Here),
        call_ready(was, ctx, q, part, depth),
        set_to(part, call.name@, by, new),
        forall|i: int|
            0 <= i < children(part).len() && is_text(children(part)[i]) && depth + 1 < depth_limit()
                ==> (#[trigger] values_at(q, part, depth + 1)[i]) is Str && (one_text(
                children(part)[i],
            ) matches Some(text) ==> values_at(q, part, depth + 1)[i] == Has::Str(text)),
    ensures
        takes_these(call.name@, values_at(q, part, depth + 1), by, new),
        !(children(part)[0].is is Int) || argument(values_at(q, part, depth + 1), 0) is Int,
{
    hide(meant);
    hide(reads_zone);
    hide(is_written);
    hide(format_text);
    name_letters!();
    lemma_default_setting();
    lemma_week_said(written_at(part, 1, "%F %T"@));
    let args = values_at(q, part, depth + 1);
    if args.len() >= 2 {
        lemma_one_again(args[1]);
        assert(is_text(children(part)[1]) && depth + 1 < depth_limit() ==> args[1] is Str);
    }
    if args.len() == 3 {
        lemma_one_again(args[2]);
        assert(is_text(children(part)[2]) && depth + 1 < depth_limit() ==> args[2] is Str);
    }
}

/// And so is the one of a written time.
#[verifier::spinoff_prover]
proof fn lemma_stamp_takes(
    was: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    call: Call,
    by: Seq<char>,
    new: Seq<char>,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        children(part).len() == call.args@.len(),
        of_texts(part, call, depth),
        call.name@ == "timestamp.as_unix_seconds"@,
        defined(call.name@) == Some(Defined::Here),
        call_ready(was, ctx, q, part, depth),
        set_to(part, call.name@, by, new),
        forall|i: int|
            0 <= i < children(part).len() && is_text(children(part)[i]) && depth + 1 < depth_limit()
                ==> (#[trigger] values_at(q, part, depth + 1)[i]) is Str && (one_text(
                children(part)[i],
            ) matches Some(text) ==> values_at(q, part, depth + 1)[i] == Has::Str(text)),
    ensures
        takes_these(call.name@, values_at(q, part, depth + 1), by, new),
{
    hide(meant);
    hide(reads_zone);
    hide(is_stamp);
    name_letters!();
    lemma_default_setting();
    let args = values_at(q, part, depth + 1);
    if args.len() >= 2 {
        lemma_one_again(args[1]);
        assert(is_text(children(part)[1]) && depth + 1 < depth_limit() ==> args[1] is Str);
    }
    if args.len() == 3 {
        lemma_one_again(args[2]);
        assert(is_text(children(part)[2]) && depth + 1 < depth_limit() ==> args[2] is Str);
    }
}

/// A function of any of these kinds is asked of values that its term takes.
#[verifier::spinoff_prover]
proof fn lemma_call_takes(
    was: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    call: Call,
    by: Seq<char>,
    new: Seq<char>,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        children(part).len() == call.args@.len(),
        of_texts(part, call, depth),
        defined(call.name@) == Some(Defined::Here),
        ready(was, ctx, q, part, depth),
        call_ready(was, ctx, q, part, depth),
        set_to(part, call.name@, by, new),
        forall|i: int|
            0 <= i < children(part).len() && is_text(children(part)[i]) && depth + 1 < depth_limit()
                ==> (#[trigger] values_at(q, part, depth + 1)[i]) is Str && (one_text(
                children(part)[i],
            ) matches Some(text) ==> values_at(q, part, depth + 1)[i] == Has::Str(text)),
    ensures
        takes_these(call.name@, values_at(q, part, depth + 1), by, new),
        is_dated(call.name@) ==> !(children(part)[0].is is Int) || argument(
            values_at(q, part, depth + 1),
            0,
        ) is Int,
        leaves_some(call.name@) && !(is_dated(call.name@) && children(part)[0].is is Int)
            ==> readable(was, ctx, q, part, false),
{
    hide(meant);
    hide(speaks_of);
    hide(takes_these);
    hide(set_to);
    hide(is_dated);
    hide(call_ready);
    hide(readable);
    assert(leaves_some(call.name@) && !(is_dated(call.name@) && children(part)[0].is is Int)
        ==> readable(was, ctx, q, part, false)) by {
        reveal(call_ready);
    }
    if is_dated(call.name@) {
        lemma_dated_takes(was, ctx, q, part, call, by, new, depth);
    } else if call.name@ == "timestamp.as_unix_seconds"@ {
        lemma_stamp_takes(was, ctx, q, part, call, by, new, depth);
    } else {
        if call.name@ == "math.round"@ && children(part).len() == 2 && children(part)[1].is is Int {
            lemma_child_below(part, 1);
            assert(ready(was, ctx, q, children(part)[1], depth + 1));
            lemma_number_meant(q, children(part)[1], depth + 1);
        }
        lemma_text_takes(was, ctx, q, part, call, by, new, depth);
    }
}

/// A term that is worth what a function of texts gives of any values is worth what the
/// meaning says of the call.
#[verifier::spinoff_prover]
proof fn lemma_texts_call(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    literal: Seq<bool>,
    by: Seq<char>,
    new: Seq<char>,
    bare: Term,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
    other: Option<Term>,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        grows(was, is),
        carries(was, is, given, part, ctx, depth + 1),
        !is_boxed(call),
        of_texts(part, call, depth),
        other is Some == (leaves_some(call.name@) && !(is_dated(call.name@) && children(
            part,
        )[0].is is Int)),
        other matches Some(own) ==> forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
            fits(is, ctx, q, w, s) && readable(was, ctx, q, part, false) ==> worth(
                w,
                own,
                s,
                box_value(q, "yaral"@, part, false),
            ),
        defined(call.name@) == Some(Defined::Here),
        literal.len() == children(part).len(),
        forall|i: int|
            0 <= i < literal.len() && #[trigger] literal[i] ==> is_text(children(part)[i]) && depth
                + 1 < depth_limit(),
        plainly(bare.formal()),
        plainly(r.formal()),
        dressed(r.formal(), bare.formal()),
        set_to(part, call.name@, by, new),
        is.profile.says().language == "yaral"@ && !(is.search && is_regex(call.name@)) ==> forall|
            q: Asked,
            w: World,
            at: Scope,
            values: Seq<Has>,
            unknown: Has,
        |
            #![trigger all_worth(w, terms_of(given), at, values), texts_give(q, call.name@, values, unknown)]
            q.env == w.env && other_worth(w, call.name@, other, at, values, unknown) && all_worth(
                w,
                terms_of(given),
                at,
                values,
            ) && as_flagged(literal, values) && takes_these(call.name@, values, by, new) ==> worth(
                w,
                bare,
                at,
                texts_give(q, call.name@, values, unknown),
            ),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    lemma_text_names(call, call.name@);
    lemma_arguments(call);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        let args = values_at(q, part, depth + 1);
        lemma_texts_meant(q, part, call, depth);
        lemma_carried(was, is, given, part, ctx, depth, q, w, s);
        assert(elsewhere(s, s));
        assert forall|i: int| 0 <= i < args.len() implies worth(
            w,
            #[trigger] terms_of(given)[i],
            s,
            args[i],
        ) by {
            assert(terms_of(given)[i] == given[i].term);
            assert(stays_worth(w, given[i].term, s, args[i]));
        }
        assert(all_worth(w, terms_of(given), s, args));
        assert forall|i: int|
            0 <= i < args.len() && is_text(children(part)[i]) && depth + 1 < depth_limit() implies (
        #[trigger] args[i]) is Str && (one_text(children(part)[i]) matches Some(text) ==> args[i]
            == Has::Str(text)) by {
            lemma_child_below(part, i);
            assert(ready(was, ctx, q, children(part)[i], depth + 1));
            lemma_text_meant(q, children(part)[i], depth + 1);
        }
        assert(as_flagged(literal, args));
        assert(call_ready(was, ctx, q, part, depth));
        lemma_call_takes(was, ctx, q, part, call, by, new, depth);
        assert(other matches Some(own) ==> worth(w, own, s, boxed_as(q, "yaral"@, part))) by {
            if other is Some {
                lemma_box_value(q, "yaral"@, part, false);
                assert(worth(w, other->0, s, box_value(q, "yaral"@, part, false)));
            }
        }
        assert(other_worth(w, call.name@, other, s, args, boxed_as(q, "yaral"@, part)));
        lemma_placed_worth(w, r, bare, s, meant(q, part, depth, None));
    }
}

/// Whether a function of a regular expression with two readings is asked of a text, with the
/// reading that the environment takes.
spec fn two_takes(
    part: Part,
    name: Seq<char>,
    e: opentide_semantics::env::Env,
    values: Seq<Has>,
) -> bool {
    &&& values.len() == children(part).len()
    &&& argument(values, 0) is Str
    &&& values[1] == Has::Str(reading_of(part, e))
    &&& name == "re.replace"@ ==> values[2] == Has::Str(string_text(children(part)[2])->0)
    &&& reads_texts(name, values)
}

/// Whether the function takes both readings, with these numbers of groups and what is put
/// for a match.
spec fn two_set(
    name: Seq<char>,
    readings: Seq<String>,
    groups: (usize, usize),
    new: Seq<char>,
) -> bool {
    if name == "re.replace"@ {
        &&& replaces(readings[0]@, new)
        &&& replaces(readings[1]@, new)
        &&& "(?i)"@.is_prefix_of(readings[0]@) == "(?i)"@.is_prefix_of(readings[1]@)
    } else {
        &&& has_group(readings[0]@, groups.0 as nat, name != "re.capture"@)
        &&& has_group(readings[1]@, groups.1 as nat, name != "re.capture"@)
    }
}

/// Whether these are the readings of a call's regular expression, and that is what is put
/// for a match.
spec fn two_of(part: Part, name: Seq<char>, readings: Seq<String>, new: Seq<char>) -> bool {
    &&& children(part).len() > 1
    &&& children(part)[1].is matches Kind::Text(of) && of@ == readings && readings.len() == 2
    &&& name == "re.replace"@ ==> children(part).len() == 3 && string_text(children(part)[2])
        == Some(new)
}

/// The text of the one of two readings that the environment takes.
spec fn taken_of(readings: Seq<String>, w: World) -> Seq<char> {
    readings[if second(w.env, "yaral:string_escape"@) {
        1int
    } else {
        0int
    }]@
}

/// Whether a term is worth what such a function gives, of any call with these readings.
spec fn two_worth(
    r: Term,
    given: Seq<Given>,
    name: Seq<char>,
    readings: Seq<String>,
    new: Seq<char>,
) -> bool {
    forall|q: Asked, w: World, at: Scope, part: Part, values: Seq<Has>, unknown: Has|
        #![trigger all_worth(w, terms_of(given), at, values), two_takes(part, name, w.env, values), texts_give(q, name, values, unknown)]
        all_worth(w, terms_of(given), at, values) && two_takes(part, name, w.env, values) && two_of(
            part,
            name,
            readings,
            new,
        ) ==> worth(w, r, at, texts_give(q, name, values, unknown))
}

/// A term that is worth what the reading that is taken gives of the first argument is.
#[verifier::spinoff_prover]
proof fn lemma_two_worth(
    r: Term,
    given: Seq<Given>,
    name: Seq<char>,
    readings: Seq<String>,
    groups: (usize, usize),
    new: Seq<char>,
    every: bool,
)
    requires
        given.len() > 0,
        every == (name != "re.capture"@),
        is_regex(name),
        readings.len() == 2,
        two_set(name, readings, groups, new),
        name == "re.replace"@ ==> forall|w: World, at: Scope, v: Has, unknown: Has|
            #![trigger worth(w, given[0].term, at, v), replace(v, taken_of(readings, w), new, unknown)]
            worth(w, given[0].term, at, v) && one(v) is Str && replaces(taken_of(readings, w), new)
                ==> worth(w, r, at, replace(v, taken_of(readings, w), new, unknown)),
        name != "re.replace"@ ==> forall|w: World, at: Scope, v: Has, unknown: Has|
            #![trigger worth(w, given[0].term, at, v), capture(v, taken_of(readings, w), every, unknown)]
            worth(w, given[0].term, at, v) && one(v) is Str && (every ==> each_holds(
                taken_of(readings, w),
                v,
            )) ==> worth(w, r, at, capture(v, taken_of(readings, w), every, unknown)),
    ensures
        two_worth(r, given, name, readings, new),
{
    hide(texts_give);
    hide(two_takes);
    hide(replace);
    hide(replaces);
    hide(capture);
    hide(each_holds);
    assert forall|q: Asked, w: World, at: Scope, part: Part, values: Seq<Has>, unknown: Has|
        #![trigger all_worth(w, terms_of(given), at, values), two_takes(part, name, w.env, values), texts_give(q, name, values, unknown)]
        all_worth(w, terms_of(given), at, values) && two_takes(part, name, w.env, values) && two_of(
            part,
            name,
            readings,
            new,
        ) implies worth(w, r, at, texts_give(q, name, values, unknown)) by {
        assert(terms_of(given)[0] == given[0].term);
        lemma_two_given(q, part, name, w.env, values, unknown);
        assert(reading_of(part, w.env) == taken_of(readings, w));
        assert(worth(w, given[0].term, at, values[0]));
    }
}

/// What such a function gives, by the reading and the first value as it is.
#[verifier::spinoff_prover]
proof fn lemma_two_given(
    q: Asked,
    part: Part,
    name: Seq<char>,
    e: opentide_semantics::env::Env,
    values: Seq<Has>,
    unknown: Has,
)
    requires
        two_read(name, part),
        name == "re.replace"@ ==> children(part).len() == 3,
        two_takes(part, name, e, values),
    ensures
        one(values[0]) is Str,
        name == "re.replace"@ ==> texts_give(q, name, values, unknown) == replace(
            values[0],
            reading_of(part, e),
            string_text(children(part)[2])->0,
            unknown,
        ),
        name != "re.replace"@ ==> texts_give(q, name, values, unknown) == capture(
            values[0],
            reading_of(part, e),
            name != "re.capture"@,
            unknown,
        ),
        name == "re.capture_all"@ ==> each_holds(reading_of(part, e), values[0]),
{
    name_letters!();
    lemma_one_again(values[0]);
    assert(text_or(values, 1, Seq::empty()) == reading_of(part, e));
    if name == "re.replace"@ {
        assert(text_or(values, 2, Seq::empty()) == string_text(children(part)[2])->0);
    }
}

/// A term that is worth what a function of a regular expression with two readings gives by
/// the one that is taken is worth what the meaning says of the call.
#[verifier::spinoff_prover]
proof fn lemma_two_call(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    bare: Term,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        grows(was, is),
        carries(was, is, given, part, ctx, depth + 1),
        !is_boxed(call),
        of_two(part, call, depth),
        defined(call.name@) == Some(Defined::Here),
        plainly(bare.formal()),
        plainly(r.formal()),
        dressed(r.formal(), bare.formal()),
        is.profile.says().language == "yaral"@ && !(is.search) ==> forall|
            q: Asked,
            w: World,
            at: Scope,
            values: Seq<Has>,
            unknown: Has,
        |
            #![trigger all_worth(w, terms_of(given), at, values), texts_give(q, call.name@, values, unknown)]
            all_worth(w, terms_of(given), at, values) && two_takes(part, call.name@, w.env, values)
                ==> worth(w, bare, at, texts_give(q, call.name@, values, unknown)),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(texts_give);
    hide(reads_texts);
    lemma_text_names(call, call.name@);
    lemma_arguments(call);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        let args = values_at(q, part, depth + 1);
        lemma_texts_meant(q, part, call, depth);
        lemma_carried(was, is, given, part, ctx, depth, q, w, s);
        assert(elsewhere(s, s));
        assert forall|i: int| 0 <= i < args.len() implies worth(
            w,
            #[trigger] terms_of(given)[i],
            s,
            args[i],
        ) by {
            assert(terms_of(given)[i] == given[i].term);
            assert(stays_worth(w, given[i].term, s, args[i]));
        }
        assert(all_worth(w, terms_of(given), s, args));
        assert(call_ready(was, ctx, q, part, depth));
        lemma_child_below(part, 1);
        assert(ready(was, ctx, q, children(part)[1], depth + 1));
        lemma_text_meant(q, children(part)[1], depth + 1);
        if call.name@ == "re.replace"@ {
            lemma_child_below(part, 2);
            assert(ready(was, ctx, q, children(part)[2], depth + 1));
            lemma_text_meant(q, children(part)[2], depth + 1);
        }
        assert(two_takes(part, call.name@, w.env, args));
        lemma_placed_worth(w, r, bare, s, meant(q, part, depth, None));
    }
}

/// Terms are worth the arguments of a call after its box is made too, and the box is worth
/// what the vendor answers.
#[verifier::spinoff_prover]
proof fn lemma_boxed_after(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    given: Seq<Given>,
    other: Term,
    part: Part,
    ctx: Ctx,
    depth: nat,
)
    requires
        simple(part),
        grows(was, mid),
        grows(mid, is),
        carries(was, mid, given, part, ctx, depth + 1),
        forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
            fits(is, ctx, q, w, s) && readable(mid, ctx, q, part, false) ==> worth(
                w,
                other,
                s,
                box_value(q, "yaral"@, part, false),
            ),
    ensures
        grows(was, is),
        carries(was, is, given, part, ctx, depth + 1),
        forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
            fits(is, ctx, q, w, s) && readable(was, ctx, q, part, false) ==> worth(
                w,
                other,
                s,
                box_value(q, "yaral"@, part, false),
            ),
{
    hide(meant);
    let below = depth + 1;
    lemma_grows_on(was, mid, is);
    assert forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger fits(is, ctx, q, w, s), worth(w, given[i].term, s, read_at(q, part, below)[i])]
        fits(is, ctx, q, w, s) && 0 <= i < given.len() && ready(
            was,
            ctx,
            q,
            children(part)[i],
            below,
        ) && list_ready(was, ctx, q, part, i) implies worth(
        w,
        given[i].term,
        s,
        read_at(q, part, below)[i],
    ) by {
        lemma_fits_fewer(mid, is, ctx, q, w, s);
    }
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
        fits(is, ctx, q, w, s) && readable(was, ctx, q, part, false) implies worth(
        w,
        other,
        s,
        box_value(q, "yaral"@, part, false),
    ) by {
        assert(readable(mid, ctx, q, part, false)) by {
            assert forall|k: int| 1 <= k < preorder(part).len() implies readable_one(
                mid,
                ctx,
                q,
                #[trigger] preorder(part)[k],
            ) by {
                lemma_same_readable(was, mid, ctx, q, preorder(part)[k]);
            }
        }
    }
}

/// A call as a test holds where its value is true.
#[verifier::spinoff_prover]
proof fn lemma_call_holds(q: Asked, part: Part, depth: nat)
    requires
        part.is is Call,
        simple(part),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
    ensures
        holds(q, part, depth) == (one(meant(q, part, depth, None)) == Has::Bool(true)),
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    reveal_with_fuel(holds, 3);
    reveal_with_fuel(tested, 3);
    lemma_simple_has_no_each(part);
    assert(eaches_of(part) =~= Seq::<Part>::empty());
    assert(meant(q, part, depth, None) == leaf(q, part, depth, None));
}

/// What a box of a whole call is worth where the meaning has a box of it.
proof fn lemma_boxed_call(
    was: Lowering,
    is: Lowering,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        plainly(r.formal()),
        grows(was, is),
        simple(part),
        rows_hold(*was.profile),
        rows_hold(*was.profile) && is.session.large().len() == 0 ==> is_boxed(call),
        forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
            fits(is, ctx, q, w, s) && simple(part) && readable(was, ctx, q, part, false) ==> worth(
                w,
                r,
                s,
                box_value(q, "yaral"@, part, false),
            ),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        lemma_box_value(q, "yaral"@, part, false);
        lemma_box_meant(q, part, call, depth);
        assert(worth(w, r, s, box_value(q, "yaral"@, part, false)));
    }
}

/// Whether terms are worth the arguments of a call, wherever a lowering fits.
spec fn carries(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    part: Part,
    ctx: Ctx,
    below: nat,
) -> bool {
    &&& given.len() == children(part).len()
    &&& forall|i: int| 0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal())
    &&& forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger fits(is, ctx, q, w, s), worth(w, given[i].term, s, read_at(q, part, below)[i])]
        fits(is, ctx, q, w, s) && 0 <= i < given.len() && ready(
            was,
            ctx,
            q,
            children(part)[i],
            below,
        ) && list_ready(was, ctx, q, part, i) ==> worth(
            w,
            given[i].term,
            s,
            read_at(q, part, below)[i],
        )
}

/// Terms of a lowering that has grown before carry what they did.
proof fn lemma_carries_on(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    given: Seq<Given>,
    part: Part,
    ctx: Ctx,
    below: nat,
)
    requires
        grows(was, mid),
        carries(mid, is, given, part, ctx, below),
    ensures
        carries(was, is, given, part, ctx, below),
{
    hide(meant);
    assert forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger fits(is, ctx, q, w, s), worth(w, given[i].term, s, read_at(q, part, below)[i])]
        fits(is, ctx, q, w, s) && 0 <= i < given.len() && ready(
            was,
            ctx,
            q,
            children(part)[i],
            below,
        ) && list_ready(was, ctx, q, part, i) implies worth(
        w,
        given[i].term,
        s,
        read_at(q, part, below)[i],
    ) by {
        lemma_same_ready(was, mid, ctx, q, children(part)[i], below);
        lemma_same_list(was, mid, ctx, q, part, i);
    }
}

/// The column of a list is the argument of `arrays.length`.
proof fn lemma_column_carried(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        takes_list_of(call.name@),
        children(part).len() == 1,
        given.len() == 1,
        plainly(given[0].term.formal()),
        forall|q: Asked, w: World, s: Scope, below: nat|
            #![trigger fits(is, ctx, q, w, s), read_arg(q, children(part)[0], true, below)]
            fits(is, ctx, q, w, s) && reads_list(was, ctx, q, children(part)[0]) ==> worth(
                w,
                given[0].term,
                s,
                read_arg(q, children(part)[0], true, below),
            ),
    ensures
        carries(was, is, given, part, ctx, depth + 1),
{
    hide(meant);
    let below = depth + 1;
    assert forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger fits(is, ctx, q, w, s), worth(w, given[i].term, s, read_at(q, part, below)[i])]
        fits(is, ctx, q, w, s) && 0 <= i < given.len() && ready(
            was,
            ctx,
            q,
            children(part)[i],
            below,
        ) && list_ready(was, ctx, q, part, i) implies worth(
        w,
        given[i].term,
        s,
        read_at(q, part, below)[i],
    ) by {
        assert(read_at(q, part, below)[0] == read_arg(q, children(part)[0], true, below));
    }
}

/// They are worth them inside the elements that a row adds, too.
proof fn lemma_carried(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    part: Part,
    ctx: Ctx,
    depth: nat,
    q: Asked,
    w: World,
    s: Scope,
)
    requires
        part.is is Call,
        !group_call(part),
        depth < depth_limit(),
        carries(was, is, given, part, ctx, depth + 1),
        fits(is, ctx, q, w, s),
        ready(was, ctx, q, part, depth),
        part.is matches Kind::Call(call) && !is_boxed(call),
        !vendor_call(part),
    ensures
        !of_lists(part) ==> read_at(q, part, depth + 1) == values_at(q, part, depth + 1),
        read_at(q, part, depth + 1).len() == given.len(),
        forall|i: int|
            0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                s,
                read_at(q, part, depth + 1)[i],
            ),
{
    hide(meant);
    if !of_lists(part) {
        assert(read_at(q, part, depth + 1) =~= values_at(q, part, depth + 1));
    }
    assert forall|i: int| 0 <= i < given.len() implies plainly((#[trigger] given[i]).term.formal())
        && stays_worth(w, given[i].term, s, read_at(q, part, depth + 1)[i]) by {
        let of = children(part)[i];
        lemma_child_below(part, i);
        assert(ready(was, ctx, q, of, depth + 1));
        assert(call_ready(was, ctx, q, part, depth));
        assert(list_ready(was, ctx, q, part, i));
        assert forall|here: Scope| #[trigger] elsewhere(here, s) implies worth(
            w,
            given[i].term,
            here,
            read_at(q, part, depth + 1)[i],
        ) by {
            lemma_fits_elsewhere(is, ctx, q, w, s, here);
            assert(worth(w, given[i].term, here, read_at(q, part, depth + 1)[i]));
        }
    }
}

/// What the terms of the arguments of a function of arrays are worth reads as what the
/// meaning gives it.
proof fn lemma_lists_alike(l: Lowering, ctx: Ctx, q: Asked, part: Part, call: Call, depth: nat)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        !is_boxed(call),
        takes_list_of(call.name@),
        ready(l, ctx, q, part, depth),
        children(part).len() == call.args@.len(),
    ensures
        all_alike(
            lists_of(call.name@),
            picks(call.name@),
            read_at(q, part, depth + 1),
            values_at(q, part, depth + 1),
        ),
{
    hide(meant);
    assert(!group_call(part)) by {
        reveal_strlit("group");
        reveal_strlit("arrays.");
    }
    assert(call_ready(l, ctx, q, part, depth));
    lemma_reads_alike(
        l,
        ctx,
        q,
        part,
        call.name@,
        depth + 1,
        read_at(q, part, depth + 1),
        values_at(q, part, depth + 1),
    );
}

/// A term of the arguments of a function of arrays is worth what the meaning says of the
/// call.
#[verifier::spinoff_prover]
proof fn lemma_arrays_call(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    whole: bool,
    bare: Term,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        grows(was, is),
        carries(was, is, given, part, ctx, depth + 1),
        !is_boxed(call),
        of_arrays(part, call),
        defined(call.name@) == Some(Defined::Here),
        whole ==> (children(part)[0].is matches Kind::Field(path) && ends_repeated(
            steps_at(was, path),
        )),
        plainly(bare.formal()),
        plainly(r.formal()),
        dressed(r.formal(), bare.formal()),
        forall|w: World, at: Scope, args: Seq<Has>| #[trigger]
            all_worth(w, terms_of(given), at, args) && arrays::takes_these(call.name@, args) && (
            whole ==> !(args[0] is Missing)) ==> worth(
                w,
                bare,
                at,
                arrays::lists_give(call.name@, args),
            ),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(arrays::takes_these);
    hide(arrays::lists_give);
    lemma_arguments(call);
    reveal_strlit("arrays.length");
    reveal_strlit("arrays.join_string");
    reveal_strlit("arrays.concat");
    reveal_strlit("arrays.index_to_");
    assert(!picks(call.name@)) by {
        if picks(call.name@) {
            assert("arrays.index_to_"@[7] == 'i');
            assert(call.name@[7] == 'i');
        }
    }
    assert(call.name@ != "arrays.concat"@) by {
        assert("arrays.concat"@[7] == 'c');
    }
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        let said = values_at(q, part, depth + 1);
        let read = read_at(q, part, depth + 1);
        assert(call_ready(was, ctx, q, part, depth));
        lemma_arrays_meant(q, part, call, depth);
        lemma_carried(was, is, given, part, ctx, depth, q, w, s);
        lemma_lists_alike(was, ctx, q, part, call, depth);
        arrays::lemma_gives_alike(call.name@, read, said);
        assert(elsewhere(s, s));
        assert forall|i: int| 0 <= i < read.len() implies worth(
            w,
            #[trigger] terms_of(given)[i],
            s,
            read[i],
        ) by {
            assert(terms_of(given)[i] == given[i].term);
            assert(stays_worth(w, given[i].term, s, read[i]));
        }
        assert(all_worth(w, terms_of(given), s, read));
        if whole {
            assert(list_ready(was, ctx, q, part, 0));
            assert(said[0] is List);
            assert(reads_alike(false, read[0], said[0]));
        }
        lemma_placed_worth(w, r, bare, s, meant(q, part, depth, None));
    }
}

/// A row that is an expression, filled with the arguments of a call, is worth what the
/// meaning says of the call.
#[verifier::spinoff_prover]
proof fn lemma_filled_call(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    row: formal::Json,
    bare: Term,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        grows(was, is),
        carries(was, is, given, part, ctx, depth + 1),
        rows_hold(*was.profile),
        defined(call.name@) == Some(Defined::Value(row)),
        !is_boxed(call),
        !call.nocase,
        expression_gives(row, None, given, bare.formal()),
        plainly(bare.formal()) ==> plainly(r.formal()),
        dressed(r.formal(), bare.formal()),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(takes);
    assert(tidy(row) && get(row, "row"@) is None && (takes_list_of(call.name@) ==> reads_lists_at(
        row,
        lists_of(call.name@),
        picks(call.name@),
        DEEP as nat,
    ))) by {
        reveal(rows_hold);
    }
    lemma_row_plainly(row, given, bare);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        let args = values_at(q, part, depth + 1);
        lemma_row_meant(q, part, call, depth);
        lemma_carried(was, is, given, part, ctx, depth, q, w, s);
        if of_lists(part) {
            let read = read_at(q, part, depth + 1);
            lemma_arguments(call);
            lemma_lists_alike(was, ctx, q, part, call, depth);
            lemma_row_listed(
                w,
                row,
                given,
                s,
                lists_of(call.name@),
                picks(call.name@),
                DEEP as nat,
                read,
                args,
                bare,
            );
        } else {
            lemma_row_worth(w, row, given, s, args, bare);
        }
        assert(elsewhere(s, s));
        lemma_placed_worth(w, r, bare, s, meant(q, part, depth, None));
    }
}

/// The same of a row that is a test.
spec fn tests(was: Lowering, is: Lowering, r: Predicate, part: Part, ctx: Ctx, depth: nat) -> bool {
    &&& grows(was, is)
    &&& forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) ==> meant(
            q,
            part,
            depth,
            None,
        ) is Bool && true_when(w, r, s, meant(q, part, depth, None) == Has::Bool(true))
}

/// A row that is a test, filled with the arguments of a call.
#[verifier::spinoff_prover]
proof fn lemma_filled_test(
    was: Lowering,
    is: Lowering,
    given: Seq<Given>,
    row: formal::Json,
    bare: Predicate,
    r: Predicate,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        grows(was, is),
        carries(was, is, given, part, ctx, depth + 1),
        rows_hold(*was.profile),
        defined(call.name@) == Some(Defined::Test(row)),
        !is_boxed(call),
        !call.nocase,
        !(was.search && goes_by_case(call.name@)) ==> expression_gives(
            row,
            None,
            given,
            bare.formal(),
        ),
        dressed(r.formal(), bare.formal()),
    ensures
        tests(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(takes);
    assert(tidy_test(row) && (takes_list_of(call.name@) ==> some_reads_lists(
        row,
        lists_of(call.name@),
        picks(call.name@),
        DEEP as nat,
    ))) by {
        reveal(rows_hold);
    }
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies meant(
        q,
        part,
        depth,
        None,
    ) is Bool && true_when(w, r, s, meant(q, part, depth, None) == Has::Bool(true)) by {
        let args = values_at(q, part, depth + 1);
        lemma_row_meant(q, part, call, depth);
        lemma_carried(was, is, given, part, ctx, depth, q, w, s);
        if of_lists(part) {
            let read = read_at(q, part, depth + 1);
            lemma_arguments(call);
            lemma_lists_alike(was, ctx, q, part, call, depth);
            lemma_row_truth_listed(
                w,
                row,
                given,
                s,
                lists_of(call.name@),
                picks(call.name@),
                DEEP as nat,
                read,
                args,
                bare,
            );
        } else {
            lemma_row_truth(w, row, given, s, args, bare);
        }
        let truth = row_truth(q.env, q.own, q.now, row, args);
        assert(elsewhere(s, s));
        assert(may_be(w, bare, s, only(truth)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            truth is True,
        ) by {
            lemma_dressed(r.formal(), bare.formal(), p);
            lemma_only_tells(w, p, s, truth);
        }
    }
}

} // verus!

/// Whether a row's expression is of this many arguments (`takes`): a call of another
/// number is a box.
#[verus_spec(r =>
    ensures
        r == takes(row.formal(), args as nat),
)]
fn takes_all(row: &Template, args: usize) -> bool {
    let asks = asks(row);
    let r = asks.least <= args && (args == 0 || asks.rest || asks.least == args);
    proof! {
        let t = row.formal();
        if asks.least > 0 {
            let far = choose|hole: Hole| #[trigger] has(t, hole) && number(hole) == asks.least;
            assert(has(t, far) && number(far) == asks.least);
        }
        if asks.rest {
            let all = choose|hole: Hole| #[trigger] has(t, hole) && hole is Rest;
            assert(has(t, all) && all is Rest);
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// A call as a value. Proved where [`covered`] holds.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && simple(*expr) ==> gives_value(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
            group_call(*expr) ==> gives_value(*old(self), *final(self), r, *expr, ctx, depth as nat),
        decreases *expr, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::collapsible_if,
            clippy::too_many_lines,
            reason = "Verus does not read let chains, and most of it is the proof"
        )
    )]
    pub(super) fn call_value(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Term {
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && proved_in(was);
        }
        proof! { lemma_still(was); }
        let profile = self.profile;
        let name = call.name.as_str();
        let at = expr.at;
        let row = profile.row("function", name);
        proof! {
            reveal(rows_hold);
            assert(all ==> defined(name@) == row_says(*was.profile, name@));
        }
        let why = if row.is_none() && call.args.len() <= ARGUMENTS {
            Why::Unresolved
        } else {
            Why::Unsupported
        };
        if call.args.len() <= ARGUMENTS {
            if let Some(row) = row {
                match &row.lowers {
                    Lowers::Code(_) => {
                        if name == "group" {
                            let made = self.gathered_call(call, ctx, at);
                            proof_decl! { let ghost (between, found) = (*self, made); }
                            let r = match made {
                                Some(r) => r,
                                None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
                            };
                            proof! {
                                lemma_grows_on(was, between, *self);
                                if group_call(*expr) {
                                    assert forall|q: Asked, w: World, s: Scope|
                                        #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                                        fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                                            implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                                        lemma_group_meant(q, *expr, depth as nat);
                                        lemma_fits_fewer(between, *self, ctx, q, w, s);
                                        assert(worth(w, found->0, s, group(q, *call)));
                                    }
                                }
                            }
                            return r;
                        }
                        proof! {
                            if all && (of_texts(*expr, *call, depth as nat) || of_two(*expr, *call, depth as nat)) {
                                lemma_text_names(*call, name@);
                            }
                        }
                        let made = if takes_list(name) {
                            self.array_code(expr, call, ctx, depth)
                        } else if reads_two(call) {
                            self.two_code(expr, call, ctx, depth)
                        } else {
                            self.text_code(expr, call, ctx, depth)
                        };
                        return match made {
                            Some(r) => r,
                            None => self.call_elsewhere(expr, call, row, ctx, depth),
                        };
                    }
                    Lowers::Box(_) => {
                        let r = self.call_elsewhere(expr, call, row, ctx, depth);
                        proof! {
                            if all {
                                assert(defined(call.name@) == Some(Defined::Vendor));
                                lemma_vendor_value(was, *self, r, *expr, *call, ctx, depth as nat);
                            }
                        }
                        return r;
                    }
                    Lowers::Test(_) => {
                        if let Some(test) = self.test_row(expr, call, ctx, depth) {
                            proof_decl! { let ghost asked = test; }
                            // A test that is unknown is `false` as a value, and not missing.
                            let settled = Predicate::settle(test);
                            let made = Term::bool(settled);
                            proof_decl! { let ghost first = made; }
                            let r = made.at(self.session.place(at), self.session.via());
                            proof! {
                                if all {
                                    lemma_tested_value(was, *self, asked, first, r, *expr, ctx, depth as nat);
                                }
                            }
                            return r;
                        }
                    }
                    Lowers::Term(template) => {
                        if !metric_arguments(call)
                            && !call.nocase
                            && takes_all(template, call.args.len())
                        {
                            let given = self.givens(expr, call, ctx, depth);
                            if let Some(filled) = row.fill(&given) {
                                let made = Term::from_json(filled);
                                proof_decl! { let ghost first = made; }
                                let r = made.at(self.session.place(at), self.session.via());
                                proof! {
                                    if all {
                                        lemma_filled_call(
                                            was,
                                            *self,
                                            given@,
                                            template.formal(),
                                            first,
                                            r,
                                            *expr,
                                            *call,
                                            ctx,
                                            depth as nat,
                                        );
                                    }
                                }
                                return r;
                            }
                            // The one reason left: it has more parts than a module has
                            // room for.
                            self.session.too_large(at);
                        }
                    }
                    Lowers::Nothing(_) => {}
                }
            }
        }
        proof_decl! { let ghost before = *self; }
        let r = self.boxed_term(expr, "yaral", why, ctx);
        proof! {
            if all {
                lemma_grows_on(was, before, *self);
                lemma_same_readable_part(was, before, ctx, *expr);
                lemma_boxed_call(was, *self, r, *expr, *call, ctx, depth as nat);
            }
        }
        r
    }

    /// A call as a test. Proved where [`covered`] holds.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && simple(*expr) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 6nat, 0nat,
    )]
    pub(super) fn call_truth_of(
        &mut self,
        expr: &Part,
        call: &Call,
        ctx: Ctx,
        depth: u32,
    ) -> Predicate {
        let at = expr.at;
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && proved_in(was);
        }
        if let Some(test) = self.test_row(expr, call, ctx, depth) {
            proof! {
                if all {
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                        fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                            implies true_when(w, test, s, holds(q, *expr, depth as nat)) by {
                        lemma_call_holds(q, *expr, depth as nat);
                        let v = meant(q, *expr, depth as nat, None);
                        assert(v is Bool);
                    }
                }
            }
            return test;
        }
        proof_decl! { let ghost before = *self; }
        let value = self.call_value(expr, call, ctx, depth);
        proof_decl! { let ghost asked = value; }
        let made = Predicate::truth(value);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if all {
                lemma_grows_on(was, before, *self);
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    lemma_call_holds(q, *expr, depth as nat);
                    lemma_same_ready(was, before, ctx, q, *expr, depth as nat);
                    let v = meant(q, *expr, depth as nat, None);
                    assert(worth(w, asked, s, v));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                        w,
                        p,
                        s,
                        one(v) == Has::Bool(true),
                    ) by {
                        lemma_dressed(r.formal(), first.formal(), p);
                        lemma_truth_tells(w, p->Truth_0, s, v);
                    }
                }
            }
        }
        r
    }

    /// The test a row writes for a call, where it writes one.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && simple(*expr) && proved_in(*old(self)) ==> match r {
                Some(test) => tests(*old(self), *final(self), test, *expr, ctx, depth as nat),
                None => grows(*old(self), *final(self)) && (defined(call.name@) matches Some(
                    Defined::Test(_),
                ) ==> final(self).session.large().len() == 0 ==> is_boxed(*call)),
            },
        decreases *expr, 4nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
    )]
    fn test_row(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Option<Predicate> {
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && proved_in(was);
        }
        proof! { lemma_still(was); }
        let profile = self.profile;
        let name = call.name.as_str();
        let regex = name == "re.regex";
        let row = profile.row("function", name);
        proof! {
            reveal(rows_hold);
            assert(all ==> defined(name@) == row_says(*was.profile, name@));
        }
        let row = row?;
        let Lowers::Test(template) = &row.lowers else {
            return None;
        };
        if metric_arguments(call)
            || call.args.len() > ARGUMENTS
            || (call.nocase && !regex)
            || !takes_all(template, call.args.len())
        {
            proof! {
                if all {
                    assert(regex == (name@ == "re.regex"@));
                    assert(defined(name@) == Some(Defined::Test(template.formal())));
                    assert(is_boxed(*call));
                }
            }
            return None;
        }
        if regex && (call.nocase || self.search) {
            if let Some(r) = self.regex_call(expr, call, ctx, depth) {
                return Some(r);
            }
        }
        let at = expr.at;
        let given = self.givens(expr, call, ctx, depth);
        let Some(filled) = row.fill(&given) else {
            self.session.too_large(at);
            return None;
        };
        let filled = self.cased_test(filled, call);
        let made = Predicate::from_json(filled);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if all {
                lemma_filled_test(
                    was,
                    *self,
                    given@,
                    template.formal(),
                    first,
                    r,
                    *expr,
                    *call,
                    ctx,
                    depth as nat,
                );
            }
        }
        Some(r)
    }

    /// A function of texts that is made in code, where the call is written as it takes
    /// them ([`super::coded`]).
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && simple(*expr) && !is_boxed(*call) && !takes_list_of(call.name@) && !two_read(call.name@, *expr) && proved_in(*old(self)) && defined(
                call.name@,
            ) == Some(Defined::Here) ==> r is Some && gives_value(
                *old(self),
                *final(self),
                r->0,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 4nat,
    )]
    fn text_code(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Option<Term> {
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && !is_boxed(*call) && !takes_list_of(call.name@) && !two_read(call.name@, *expr) && proved_in(was)
                && defined(call.name@) == Some(Defined::Here);
        }
        if metric_arguments(call) || call.nocase {
            return None;
        }
        let name = call.name.as_str();
        let args = arguments(call);
        proof! {
            lemma_arguments(*call);
            if all {
                lemma_text_names(*call, name@);
            }
        }
        let (by, new) = setting(name, &args)?;
        let literal = literals(&args, depth);
        let at = expr.at;
        let given = self.givens(expr, call, ctx, depth);
        if given.len() != literal.len() {
            return None;
        }
        proof! {
            if all {
                assert(given@.len() > 0 && plainly(given@[0].term.formal()));
            }
        }
        proof_decl! { let ghost mid = *self; }
        // "An integer representing the number of seconds past Unix epoch": no page says what
        // another value gives, which is the box of the call. Nor does one say what `math.log` gives
        // of zero and below, and `timestamp.as_unix_seconds` of a text that is not a time.
        let other = if (of_time(name) && !matches!(args[0].1.is, Kind::Int(_)))
            || name == "math.log"
            || name == "timestamp.as_unix_seconds"
        {
            Some(self.boxed_term(expr, "yaral", Why::Unsupported, ctx))
        } else {
            None
        };
        proof! {
            if all && other is Some {
                lemma_boxed_after(was, mid, *self, given@, other->0, *expr, ctx, depth as nat);
            }
        }
        let why = self.profile.unknown(if name == "math.round" {
            "round_half"
        } else {
            "trimmed_space"
        });
        let digits = self.profile.unknown("round_digits");
        proof! {
            open_letters!();
            reveal_strlit("round_digits");
            reveal_strlit("yaral:round_digits");
            reveal_strlit("math.round");
            reveal_strlit("math.log");
            reveal_strlit("timestamp.as_unix_seconds");
            if self.profile.says().language == "yaral"@ {
                assert(why.name() =~= open_of(name@));
                assert(digits.name() =~= "yaral:round_digits"@);
            }
        }
        // A search's own setting may have it ignore letter case; a rule's call has none.
        let open = if behind_flag(&by).is_none() {
            self.open_case(&by)
        } else {
            None
        };
        let made = made_term(
            name,
            &given,
            &literal,
            (&by, &new),
            (&why, &digits, self.session.place(at)),
            open,
            other,
        );
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if all {
                lemma_texts_call(was, *self, given@, literal@, by@, new@, first, r, *expr, *call, ctx, depth as nat, other);
            }
        }
        Some(r)
    }

    /// The letter case of a pattern that a search may ignore by its own setting.
    #[verus_spec(r =>
        ensures
            !self.search ==> r is None,
    )]
    fn open_case(&self, pattern: &str) -> Option<Choice<Case>> {
        if pattern_cased(pattern) {
            self.case_of(false, None)
        } else {
            None
        }
    }

    /// `re.replace` by one of two readings of its expression, which the query writes at `from`.
    #[verus_spec(r =>
        requires
            readings@.len() == 2,
        ensures
            plainly(r.formal()),
            !self.search && self.profile.says().language == "yaral"@ && "(?i)"@.is_prefix_of(readings@[0]@)
                == "(?i)"@.is_prefix_of(readings@[1]@) ==> forall|w: World, at: Scope, v: Has, unknown: Has|
                #![trigger worth(w, *of, at, v), replace(v, taken_of(readings@, w), new@, unknown)]
                worth(w, *of, at, v) && one(v) is Str && replaces(taken_of(readings@, w), new@)
                    ==> worth(w, r, at, replace(v, taken_of(readings@, w), new@, unknown)),
    )]
    fn two_swapped(
        &self,
        of: &Term,
        readings: &[String],
        new: &str,
        (place, from): (ByteSpan, ByteSpan),
    ) -> Term {
        let (short, long) = (readings[0].as_str(), readings[1].as_str());
        let flagged = behind_flag(short).is_some();
        let open = if flagged { None } else { self.open_case(short) };
        let texts = vec![unflagged_text(short), unflagged_text(long)];
        let what = self.text_of(&texts, from);
        proof_decl! { let ghost sought = what; }
        let r = swapped_by(of, what, flagged, new, open, place);
        proof! {
            if !self.search && self.profile.says().language == "yaral"@ && "(?i)"@.is_prefix_of(readings@[0]@)
                == "(?i)"@.is_prefix_of(readings@[1]@) {
                assert forall|w: World, at: Scope, v: Has, unknown: Has|
                    #![trigger worth(w, *of, at, v), replace(v, taken_of(readings@, w), new@, unknown)]
                    worth(w, *of, at, v) && one(v) is Str && replaces(taken_of(readings@, w), new@)
                        implies worth(w, r, at, replace(v, taken_of(readings@, w), new@, unknown)) by {
                    assert(worth(w, sought, at, taken_reading(texts@, w)));
                    assert(taken_reading(texts@, w) == Has::Str(unflagged(taken_of(readings@, w)).0));
                }
            }
        }
        r
    }

    /// `re.capture`, or `re.capture_all` (`every`), by one of two readings of its expression.
    #[verus_spec(r =>
        requires
            readings@.len() == 2,
        ensures
            plainly(r.formal()),
            !self.search && self.profile.says().language == "yaral"@ && has_group(readings@[0]@, groups.0 as nat, every)
                && has_group(readings@[1]@, groups.1 as nat, every) ==> forall|w: World, at: Scope, v: Has, unknown: Has|
                #![trigger worth(w, *of, at, v), capture(v, taken_of(readings@, w), every, unknown)]
                worth(w, *of, at, v) && one(v) is Str && (every ==> each_holds(taken_of(readings@, w), v))
                    ==> worth(w, r, at, capture(v, taken_of(readings@, w), every, unknown)),
    )]
    fn two_found(
        &self,
        of: &Term,
        readings: &[String],
        groups: (usize, usize),
        every: bool,
        place: ByteSpan,
    ) -> Term {
        let (short, long) = (readings[0].as_str(), readings[1].as_str());
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(
                clippy::bool_to_int_with_if,
                reason = "Verus has no contract of `from` a bool"
            )
        )]
        let many = (
            if groups.0 == 1 { 1 } else { 0 },
            if groups.1 == 1 { 1 } else { 0 },
        );
        let opens = (self.open_case(short), self.open_case(long));
        let why = self.profile.unknown("string_escape");
        let r = found_by_either(of, (short, long), many, every, opens, place, &why);
        proof! {
            reveal_strlit("string_escape");
            reveal_strlit("yaral");
            reveal_strlit("yaral:string_escape");
            if self.profile.says().language == "yaral"@ {
                assert(why.name() =~= "yaral:string_escape"@);
                assert forall|w: World| #[trigger] taken_of(readings@, w) == chosen(second(w.env, why.name()), short@, long@) by {}
            }
        }
        r
    }

    /// The term of a function of a regular expression with two readings. `new` is what
    /// `re.replace` puts for a match, `groups` how many each reading has, and `places` where the
    /// query writes the call and the expression.
    #[verus_spec(r =>
        requires
            given@.len() > 0,
            readings@.len() == 2,
        ensures
            plainly(r.formal()),
            is_regex(name@) && !self.search && self.profile.says().language == "yaral"@ && two_set(name@, readings@, groups, new@)
                ==> two_worth(r, given@, name@, readings@, new@),
    )]
    fn two_term(
        &self,
        name: &str,
        given: &[Given],
        readings: &[String],
        new: &str,
        groups: (usize, usize),
        places: (ByteSpan, ByteSpan),
    ) -> Term {
        proof! {
            reveal_strlit("re.capture");
            reveal_strlit("re.replace");
        }
        let of = &given[0].term;
        let replaces = name == "re.replace";
        let every = name != "re.capture";
        let r = if replaces {
            self.two_swapped(of, readings, new, places)
        } else {
            self.two_found(of, readings, groups, every, places.0)
        };
        proof! {
            if is_regex(name@) && !self.search && self.profile.says().language == "yaral"@ && two_set(name@, readings@, groups, new@) {
                lemma_two_worth(r, given@, name@, readings@, groups, new@, every);
            }
        }
        r
    }

    /// A function of a regular expression with two readings, each as the function takes it
    /// ([`super::readings`]). Nothing where it does not.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && simple(*expr) && of_two(*expr, *call, depth as nat) && !is_boxed(*call) && !takes_list_of(call.name@) && proved_in(*old(self)) && defined(
                call.name@,
            ) == Some(Defined::Here) ==> r is Some && gives_value(
                *old(self),
                *final(self),
                r->0,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 4nat,
    )]
    fn two_code(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Option<Term> {
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && of_two(*expr, *call, depth as nat) && !is_boxed(*call) && !takes_list_of(call.name@)
                && proved_in(was) && defined(call.name@) == Some(Defined::Here);
        }
        if metric_arguments(call) || call.nocase {
            return None;
        }
        let name = call.name.as_str();
        let args = arguments(call);
        proof! { lemma_arguments(*call); }
        let ((groups, new), readings) = two_settings(name, &args)?;
        if call.args.len() != args.len() {
            return None;
        }
        let given = self.givens(expr, call, ctx, depth);
        if given.len() != args.len() {
            return None;
        }
        let place = self.session.place(expr.at);
        // Where the argument is written, its parentheses too.
        let from = match call.args[1].value_at {
            Some(at) => at,
            None => args[1].1.at,
        };
        let made = self.two_term(name, &given, readings, &new, groups, (place, from));
        proof_decl! { let ghost first = made; }
        let r = made.at(place, self.session.via());
        proof! {
            if all {
                lemma_two_call(was, *self, given@, first, r, *expr, *call, ctx, depth as nat);
            }
        }
        Some(r)
    }

    /// A function of arrays that is made in code ([`super::arrays`]). Nothing where it is
    /// not one of these, or `arrays.length` of a path through several repeated fields.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && of_arrays(*expr, *call) && !is_boxed(*call) && proved_in(*old(self)) && defined(
                call.name@,
            ) == Some(Defined::Here) ==> r is Some && gives_value(
                *old(self),
                *final(self),
                r->0,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 4nat,
    )]
    fn array_code(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Option<Term> {
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && of_arrays(*expr, *call) && !is_boxed(*call)
                && proved_in(was) && defined(call.name@) == Some(Defined::Here);
        }
        if metric_arguments(call) || call.nocase {
            return None;
        }
        let name = call.name.as_str();
        let counts = name == "arrays.length";
        let args = arguments(call);
        proof! {
            lemma_arguments(*call);
            reveal_strlit("arrays.length");
            reveal_strlit("arrays.join_string");
            assert("arrays.length"@.len() != "arrays.join_string"@.len());
        }
        let fine = if counts {
            args.len() == 1
        } else {
            name == "arrays.join_string" && (args.len() == 1 || args.len() == 2)
        };
        if !fine {
            return None;
        }
        let place = self.session.place(expr.at);
        proof! { lemma_child_below(*expr, 0); }
        let whole = if counts {
            self.whole_column(args[0].1, expr.at, ctx)
        } else {
            Whole::None
        };
        proof_decl! { let ghost (mid, found) = (*self, whole); }
        // The page: the elements of all the levels of the path.
        let (given, there) = match whole {
            Whole::Several => {
                proof! {
                    if all {
                        assert(*args@[0].1 == children(*expr)[0]);
                        assert(false);
                    }
                }
                return None;
            }
            Whole::Column(term) => (vec![Given { term, test: None }], true),
            Whole::None => (self.givens(expr, call, ctx, depth), false),
        };
        if given.len() != args.len() {
            return None;
        }
        proof! {
            if all {
                lemma_grows_on(was, mid, *self);
                assert(*args@[0].1 == children(*expr)[0]);
                if there {
                    lemma_column_carried(was, *self, given@, *expr, *call, ctx, depth as nat);
                } else {
                    lemma_carries_on(was, mid, *self, given@, *expr, ctx, depth as nat + 1);
                }
            }
        }
        let made = if counts {
            arrays::length(&given, there, place)
        } else {
            arrays::join_all(&given, place)
        };
        proof_decl! { let ghost first = made; }
        let r = made.at(place, self.session.via());
        proof! {
            if all {
                lemma_arrays_call(was, *self, given@, there, first, r, *expr, *call, ctx, depth as nat);
            }
        }
        Some(r)
    }

    /// The test of a filled row with the letter case that it goes by: of a rule's,
    /// which has no `nocase`, the row's own.
    #[verus_spec(r =>
        ensures
            !call.nocase && !(self.search && goes_by_case(call.name@)) ==> r == filled,
    )]
    fn cased_test(&self, filled: Json, call: &Call) -> Json {
        if !reads_case(call.name.as_str()) {
            return filled;
        }
        let with = second_text(call);
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(clippy::manual_map, reason = "Verus takes no closure here")
        )]
        let with = match &with {
            Some(text) => Some(text.as_str()),
            None => None,
        };
        match self.case_of(call.nocase, with) {
            Some(case) => put_case_of(filled, case),
            None => filled,
        }
    }

    /// The arguments as terms, each with the value that the meaning gives it. A function
    /// of arrays has whole lists ([`super::listed`]): both of `arrays.concat`, of the others the
    /// first.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof speaks of the whole part")
    )]
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && !is_boxed(*call) && !vendor_call(*expr) && proved_in(
                *old(self),
            ) ==> grows(
                *old(self),
                *final(self),
            ) && carries(*old(self), *final(self), r@, *expr, ctx, depth as nat + 1),
        decreases *expr, 3nat,
    )]
    fn givens(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Vec<Given> {
        let name = call.name.as_str();
        let lists = takes_list(name);
        let every = name == "arrays.concat";
        let args = arguments(call);
        let mut out: Vec<Given> = Vec::new();
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost of = children(*expr);
            let ghost all = covered(*expr, depth as nat) && !is_boxed(*call) && !vendor_call(*expr)
                && proved_in(was);
        }
        proof! { lemma_still(was); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                lists == takes_list_of(call.name@),
                every == (call.name@ == "arrays.concat"@),
                below == depth as nat + 1,
                expr.is matches Kind::Call(of) && of == *call,
                of == children(*expr),
                args@.len() == of.len(),
                forall|k: int| 0 <= k < args@.len() ==> *(#[trigger] args@[k]).1 == of[k],
                i <= args@.len(),
                out@.len() == i,
                all ==> covered(*expr, depth as nat) && !is_boxed(*call) && !vendor_call(*expr)
                    && proved_in(was) && grows(
                    was,
                    *self,
                ),
                all ==> forall|k: int|
                    0 <= k < out@.len() ==> plainly((#[trigger] out@[k]).term.formal()),
                all ==> forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), worth(w, out@[k].term, s, read_arg(q, of[k], lists, below))]
                    fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && ready(
                        was,
                        ctx,
                        q,
                        of[k],
                        below,
                    ) && list_ready(was, ctx, q, *expr, k) ==> worth(w, out@[k].term, s, read_arg(q, of[k], lists, below)),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof! {
                lemma_child_below(*expr, i as int);
                if all {
                    assert(value_covered(of[i as int], below));
                }
            }
            proof_decl! { let ghost (before, had) = (*self, out@); }
            let whole = lists && (i == 0 || every);
            let term = if whole {
                self.listed(args[i].1, ctx, depth)
            } else {
                self.value(args[i].1, ctx, depth + 1)
            };
            proof_decl! { let ghost one = term; }
            out.push(Given { term, test: None });
            proof! {
                if all {
                    lemma_grows_on(was, before, *self);
                    assert forall|q: Asked, w: World, s: Scope, k: int|
                        #![trigger fits(*self, ctx, q, w, s), worth(w, out@[k].term, s, read_arg(q, of[k], lists, below))]
                        fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && ready(
                            was,
                            ctx,
                            q,
                            of[k],
                            below,
                        ) && list_ready(was, ctx, q, *expr, k) implies worth(w, out@[k].term, s, read_arg(q, of[k], lists, below)) by {
                        if k == i {
                            lemma_same_ready(was, before, ctx, q, of[k], below);
                            lemma_same_list(was, before, ctx, q, *expr, k);
                            assert(worth(w, one, s, read_arg(q, of[k], lists, below)));
                        } else {
                            assert(out@[k] == had[k]);
                            lemma_fits_fewer(before, *self, ctx, q, w, s);
                            assert(worth(w, had[k].term, s, read_arg(q, of[k], lists, below)));
                        }
                    }
                }
            }
            i += 1;
        }
        out
    }
}

/// The settings of a function of texts, `""` where it has none; none where the function is
/// not one that is made here, or is not written as it takes its arguments.
#[verus_spec(r =>
    ensures
        r is Some ==> (name@ == "math.log"@ ==> args@.len() == 1),
        r is Some ==> args@.len() > 0 && is_made(name@) && (name@ == "cast.as_string"@ ==> args@.len() <= 2),
        r matches Some((by, new)) ==> takes_setting(name@, by@, new@),
        forall|part: Part, call: Call, depth: nat|
            #![trigger of_texts(part, call, depth)]
            of_texts(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len() && children(
                part,
            ).len() == args@.len() && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(
                part,
            )[i]) ==> (r matches Some((by, new)) && set_to(part, name@, by@, new@)),
)]
fn setting(name: &str, args: &[(Option<&str>, &Part)]) -> Option<(String, String)> {
    let trims = name == "strings.trim" || name == "strings.ltrim" || name == "strings.rtrim";
    let split = name == "strings.split";
    let captures = name == "re.capture" || name == "re.capture_all";
    proof! { name_letters!(); }
    if split {
        let by = delimiter(args)?;
        Some((by, String::new()))
    } else if trims {
        if args.len() == 2 {
            let by = string_of(args[1].1)?;
            Some((by, String::new()))
        } else {
            None
        }
    } else if captures {
        if args.len() != 2 {
            return None;
        }
        let pattern = text_of_one(args[1].1)?;
        let groups = groups_in(&pattern, name == "re.capture_all")?;
        if groups > 1 || pattern.is_empty() {
            None
        } else {
            Some((pattern, String::new()))
        }
    } else if name == "re.replace" {
        if args.len() != 3 {
            return None;
        }
        let pattern = text_of_one(args[1].1)?;
        let new = text_of_one(args[2].1)?;
        let groups = groups_in(&pattern, true)?;
        if is_said(&new, groups) {
            Some((pattern, new))
        } else {
            None
        }
    } else if of_time(name) {
        date_setting(name, args)
    } else if name == "timestamp.as_unix_seconds" {
        Some((stamp_zone(args)?, String::new()))
    } else if name == "math.round" && args.len() == 2 {
        // As many zeros as places, and a point for that there are any.
        let by = places_of(args[1].1)?;
        proof! {
            reveal_strlit(".");
            assert forall|part: Part, call: Call, depth: nat|
                #![trigger of_texts(part, call, depth)]
                of_texts(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len()
                    && children(part).len() == args@.len() && (forall|i: int| 0 <= i < args@.len()
                    ==> *(#[trigger] args@[i]).1 == children(part)[i]) implies set_to(part, name@, by@, "."@) by {
                assert(*args@[1].1 == children(part)[1]);
            }
        }
        Some((by, ".".to_owned()))
    } else if ((name == "math.round" || name == "math.log") && args.len() == 1)
        || (name == "cast.as_string" && args.len() <= 2)
        || name == "strings.concat"
        || name == "strings.coalesce"
    {
        if args.is_empty() {
            None
        } else {
            Some((String::new(), String::new()))
        }
    } else {
        None
    }
}

/// The decimal places that `math.round` is asked for, as many zeros: a whole number that the
/// query writes, of no more than a double can have.
#[verus_spec(r =>
    ensures
        r matches Some(by) ==> by@.len() <= 15 && part.is == Kind::Int(by@.len() as i64),
        (part.is matches Kind::Int(places) && 0 <= places <= 15) ==> r is Some,
)]
fn places_of(part: &Part) -> Option<String> {
    let Kind::Int(places) = part.is else {
        return None;
    };
    if !(0..=15).contains(&places) {
        return None;
    }
    let mut by = String::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= places <= 15,
            by@.len() == n,
        decreases places - n,
    ))]
    while n < places {
        by.push('0');
        n += 1;
    }
    Some(by)
}

/// The zone of `timestamp.as_unix_seconds`.
#[verus_spec(r =>
    ensures
        r matches Some(by) ==> args@.len() > 0 && by@.len() > 0,
        forall|part: Part, call: Call, depth: nat|
            #![trigger of_stamp(part, call, depth)]
            of_stamp(part, call, depth) && call.args@.len() == args@.len() && children(part).len() == args@.len()
                && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(part)[i])
                ==> (r matches Some(by) && set_to(part, "timestamp.as_unix_seconds"@, by@, Seq::empty())),
)]
fn stamp_zone(args: &[(Option<&str>, &Part)]) -> Option<String> {
    proof! {
        name_letters!();
        reveal_strlit("GMT");
        assert forall|part: Part, call: Call, depth: nat|
            #![trigger of_stamp(part, call, depth)]
            of_stamp(part, call, depth) && call.args@.len() == args@.len() && children(part).len() == args@.len()
                && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(part)[i])
                && args@.len() > 1 implies *args@[1].1 == children(part)[1] by {
            assert(*args@[1].1 == children(part)[1]);
        }
    }
    if args.is_empty() || args.len() > 2 {
        return None;
    }
    let by = if args.len() == 2 {
        zone_of(&string_of(args[1].1)?)?
    } else {
        "GMT".to_owned()
    };
    if by.is_empty() { None } else { Some(by) }
}

/// Whether a function of a time is made in code by a term of its own.
#[verus_spec(r =>
    ensures
        r == is_dated(name@),
)]
fn of_time(name: &str) -> bool {
    name == "timestamp.get_date"
        || name == "timestamp.get_hour"
        || name == "timestamp.get_minute"
        || name == "timestamp.get_day_of_week"
        || name == "timestamp.get_week"
        || name == "timestamp.get_timestamp"
}

/// The zone and the format of a function of a time.
#[verus_spec(r =>
    requires
        is_dated(name@),
    ensures
        r matches Some((by, new)) ==> args@.len() > 0 && by@.len() > 0,
        forall|part: Part, call: Call, depth: nat|
            #![trigger of_date(part, call, depth)]
            of_date(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len() && children(
                part,
            ).len() == args@.len() && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(
                part,
            )[i]) ==> (r matches Some((by, new)) && set_to(part, name@, by@, new@)),
)]
fn date_setting(name: &str, args: &[(Option<&str>, &Part)]) -> Option<(String, String)> {
    proof! {
        name_letters!();
        reveal_strlit("GMT");
        reveal_strlit("WEEK");
    }
    let stamps = name == "timestamp.get_timestamp";
    let last = if stamps { 2 } else { 1 };
    if args.is_empty() || args.len() > last + 1 {
        return None;
    }
    proof! {
        assert forall|part: Part, call: Call, depth: nat|
            #![trigger of_date(part, call, depth)]
            of_date(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len() && children(
                part,
            ).len() == args@.len() && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(
                part,
            )[i]) implies (args@.len() > 1 ==> string_text(*args@[1].1) is Some && (stamps ==> is_written(string_text(*args@[1].1)->0)))
                && (args@.len() > last ==> string_text(*args@[last as int].1) is Some && zone_text(string_text(*args@[last as int].1)->0) is Some) by {
            if args@.len() > 1 {
                assert(*args@[1].1 == children(part)[1]);
            }
            if args@.len() > 2 {
                assert(*args@[2].1 == children(part)[2]);
            }
        }
    }
    let new = if !stamps {
        String::new()
    } else if args.len() > 1 {
        format_of(&string_of(args[1].1)?)?
    } else {
        "%F %T".to_owned()
    };
    let by = if args.len() > last {
        zone_of(&string_of(args[last].1)?)?
    } else {
        "GMT".to_owned()
    };
    proof! {
        assert forall|part: Part, call: Call, depth: nat|
            #![trigger of_date(part, call, depth)]
            of_date(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len() && children(
                part,
            ).len() == args@.len() && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(
                part,
            )[i]) implies by@.len() > 0 && set_to(part, name@, by@, new@) && (new@ == "WEEK"@ ==> names_steady(by@)) by {
            if args@.len() > 1 {
                assert(*args@[1].1 == children(part)[1]);
            }
            if args@.len() > 2 {
                assert(*args@[2].1 == children(part)[2]);
            }
            lemma_week_said(written_at(part, 1, "%F %T"@));
            assert(!stamps ==> new@.len() == 0);
            assert(stamps ==> new@ == format_text(written_at(part, 1, "%F %T"@)));
            assert(by@ == zone_of_call(part, name@));
            assert(new@ == "WEEK"@ ==> names_steady(by@));
        }
    }
    if by.is_empty() || (new.as_str() == "WEEK" && !holds_still(&by)) {
        None
    } else {
        Some((by, new))
    }
}

/// The text of a string literal with one reading, or of a regular expression.
#[verus_spec(r =>
    ensures
        match r {
            Some(text) => one_text(*part) == Some(text@),
            None => one_text(*part) is None,
        },
)]
fn text_of_one(part: &Part) -> Option<String> {
    match regex_literal(part) {
        Some(pattern) => Some(pattern.clone()),
        None => string_of(part),
    }
}

/// The term of a function of texts or of a time. `whys` are the open values that it may
/// have, and where the call is. `open` is the letter case that a search leaves open.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        literal@.len() == given@.len(),
        is_made(name@),
        name@ == "cast.as_string"@ ==> given@.len() <= 2,
        takes_setting(name@, setting.0@, setting.1@),
    ensures
        plainly(given@[0].term.formal()) ==> plainly(r.formal()),
        plainly(given@[0].term.formal()) && whys.0.name() == open_of(name@) && whys.1.name() == "yaral:round_digits"@ && (open is None
            || !is_regex(name@)) ==> forall|
            q: Asked,
            w: World,
            at: Scope,
            values: Seq<Has>,
            unknown: Has,
        |
            #![trigger all_worth(w, terms_of(given@), at, values), texts_give(q, name@, values, unknown)]
            q.env == w.env && other_worth(w, name@, other, at, values, unknown) && all_worth(w, terms_of(given@), at, values) && as_flagged(literal@, values)
                && takes_these(name@, values, setting.0@, setting.1@) ==> worth(
                w,
                r,
                at,
                texts_give(q, name@, values, unknown),
            ),
)]
fn made_term(
    name: &str,
    given: &[Given],
    literal: &[bool],
    setting: (&str, &str),
    whys: (&Unknown, &Unknown, ByteSpan),
    open: Option<Choice<Case>>,
    other: Option<Term>,
) -> Term {
    if of_time(name) {
        let (by, new) = setting;
        let r = timed(given, name, by, new, other);
        proof! {
            name_letters!();
            assert forall|
                q: Asked,
                w: World,
                at: Scope,
                values: Seq<Has>,
                unknown: Has,
            |
                #![trigger all_worth(w, terms_of(given@), at, values), texts_give(q, name@, values, unknown)]
                other_worth(w, name@, other, at, values, unknown) && all_worth(w, terms_of(given@), at, values)
                    && takes_these(name@, values, by@, new@) implies worth(
                w,
                r,
                at,
                texts_give(q, name@, values, unknown),
            ) by {
                assert(texts_give(q, name@, values, unknown) == time_part(name@, values, unknown));
            }
        }
        r
    } else if name == "timestamp.as_unix_seconds" {
        let r = seconds_of(given, setting.0, other);
        proof! {
            name_letters!();
            assert forall|
                q: Asked,
                w: World,
                at: Scope,
                values: Seq<Has>,
                unknown: Has,
            |
                #![trigger all_worth(w, terms_of(given@), at, values), texts_give(q, name@, values, unknown)]
                other_worth(w, name@, other, at, values, unknown) && all_worth(w, terms_of(given@), at, values)
                    && takes_these(name@, values, setting.0@, setting.1@) implies worth(w, r, at, texts_give(q, name@, values, unknown)) by {
                assert(texts_give(q, name@, values, unknown) == unix_seconds(values, unknown));
            }
        }
        r
    } else if name == "math.log" {
        let r = logarithm(given, other);
        proof! {
            name_letters!();
            assert forall|
                q: Asked,
                w: World,
                at: Scope,
                values: Seq<Has>,
                unknown: Has,
            |
                #![trigger all_worth(w, terms_of(given@), at, values), texts_give(q, name@, values, unknown)]
                other_worth(w, name@, other, at, values, unknown) && all_worth(w, terms_of(given@), at, values)
                    implies worth(w, r, at, texts_give(q, name@, values, unknown)) by {
                assert(texts_give(q, name@, values, unknown) == math_log(values, unknown));
            }
        }
        r
    } else {
        text_term(name, given, literal, setting, whys, open)
    }
}

/// The term of a function of texts. `open` is the letter case that a search leaves open.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        literal@.len() == given@.len(),
        is_made(name@),
        !leaves_some(name@),
        name@ == "cast.as_string"@ ==> given@.len() <= 2,
        takes_setting(name@, setting.0@, setting.1@),
    ensures
        plainly(given@[0].term.formal()) ==> plainly(r.formal()),
        plainly(given@[0].term.formal()) && whys.0.name() == open_of(name@) && whys.1.name() == "yaral:round_digits"@ && (open is None
            || !is_regex(name@)) ==> forall|
            q: Asked,
            w: World,
            at: Scope,
            values: Seq<Has>,
            unknown: Has,
        |
            #![trigger all_worth(w, terms_of(given@), at, values), texts_give(q, name@, values, unknown)]
            q.env == w.env && all_worth(w, terms_of(given@), at, values) && as_flagged(literal@, values)
                && takes_these(name@, values, setting.0@, setting.1@) ==> worth(
                w,
                r,
                at,
                texts_give(q, name@, values, unknown),
            ),
)]
fn text_term(
    name: &str,
    given: &[Given],
    literal: &[bool],
    setting: (&str, &str),
    whys: (&Unknown, &Unknown, ByteSpan),
    open: Option<Choice<Case>>,
) -> Term {
    let (by, new) = setting;
    let why = whys.0;
    proof! { name_letters!(); }
    if name == "strings.concat" {
        in_a_row(given, literal)
    } else if name == "strings.coalesce" {
        first_written(given, literal)
    } else if name == "strings.split" {
        // By `""`: each character.
        if by.is_empty() {
            each_letter(given, whys.2)
        } else {
            cut_at(given, literal, by)
        }
    } else if name == "strings.trim" {
        trimmed(given, literal, by, true, true, why)
    } else if name == "strings.ltrim" {
        trimmed(given, literal, by, true, false, why)
    } else if name == "strings.rtrim" {
        trimmed(given, literal, by, false, true, why)
    } else if name == "math.round" && !new.is_empty() {
        let places = by.unicode_len();
        #[expect(clippy::cast_possible_truncation, reason = "15 at most")]
        nearest_to(given, places as u32, why, whys.1)
    } else if name == "math.round" {
        nearest(given, why)
    } else if name == "re.replace" {
        swapped(given, by, new, open)
    } else if name == "re.capture" || name == "re.capture_all" {
        let every = name == "re.capture_all";
        let group = match groups_in(by, every) {
            Some(1) => 1,
            _ => 0,
        };
        found(given, by, group, every, open)
    } else {
        text_or_default(given, literal)
    }
}

/// How many groups a pattern has: what the evaluator reads, or a count of its parentheses
/// where it does not read it.
#[verus_spec(r =>
    ensures
        mir_groups(pattern@, every) matches Some(many) ==> r == many && (many <= 1 ==> has_group(pattern@, many as nat, every))
            && (forall|new: Seq<char>| every && #[trigger] names_groups(new, many as nat) ==> replaces(pattern@, new)),
)]
fn groups_of(pattern: &str, every: bool) -> usize {
    match groups_in(pattern, every) {
        Some(many) => many,
        None => groups(pattern),
    }
}

/// How many groups each of two readings has, and what `re.replace` puts for a match; none
/// where the function does not take one of them, or another number of arguments.
#[verus_spec(r =>
    requires
        readings@.len() == 2,
    ensures
        forall|part: Part, call: Call, depth: nat|
            #![trigger of_two(part, call, depth)]
            of_two(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len() && children(part).len()
                == args@.len() && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(part)[i])
                && (children(part)[1].is matches Kind::Text(of) && of@ == readings@) ==> (r matches Some((groups, new))
                && two_set(name@, readings@, groups, new@) && two_of(part, name@, readings@, new@)),
)]
fn two_setting(
    name: &str,
    args: &[(Option<&str>, &Part)],
    readings: &[String],
) -> Option<((usize, usize), String)> {
    let (short, long) = (readings[0].as_str(), readings[1].as_str());
    let every = name != "re.capture";
    proof! {
        reveal_strlit("re.capture");
        reveal_strlit("re.replace");
    }
    let groups = (groups_of(short, every), groups_of(long, every));
    if name == "re.replace" {
        if args.len() != 3 {
            return None;
        }
        proof! {
            assert forall|part: Part, call: Call, depth: nat|
                #![trigger of_two(part, call, depth)]
                (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(part)[i])
                    implies *args@[2].1 == children(part)[2] by {}
        }
        let new = string_of(args[2].1)?;
        if is_said(&new, groups.0) && is_said(&new, groups.1) {
            return Some((groups, new));
        }
        return None;
    }
    // `capture` has no empty pattern.
    if args.len() != 2 || short.is_empty() || long.is_empty() || groups.0 > 1 || groups.1 > 1 {
        return None;
    }
    Some((groups, String::new()))
}

/// How many groups each of two readings has, what `re.replace` puts for a match, and the
/// readings.
type Two<'p> = (((usize, usize), String), &'p [String]);

/// [`two_setting`] of the readings that the second argument has, and those.
#[verus_spec(r =>
    ensures
        r matches Some((_, readings)) ==> readings@.len() == 2 && args@.len() > 1,
        forall|part: Part, call: Call, depth: nat|
            #![trigger of_two(part, call, depth)]
            of_two(part, call, depth) && call.name@ == name@ && call.args@.len() == args@.len() && children(part).len()
                == args@.len() && (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(part)[i])
                ==> (r matches Some(((groups, new), readings)) && two_set(name@, readings@, groups, new@)
                && two_of(part, name@, readings@, new@)),
)]
fn two_settings<'p>(name: &str, args: &[(Option<&str>, &'p Part)]) -> Option<Two<'p>> {
    if args.len() < 2 {
        return None;
    }
    let Kind::Text(readings) = &args[1].1.is else {
        return None;
    };
    if readings.len() != 2 {
        return None;
    }
    proof! {
        assert forall|part: Part, call: Call, depth: nat|
            #![trigger of_two(part, call, depth)]
            (forall|i: int| 0 <= i < args@.len() ==> *(#[trigger] args@[i]).1 == children(part)[i])
                implies *args@[1].1 == children(part)[1] by {}
    }
    let found = two_setting(name, args, readings)?;
    Some((found, readings.as_slice()))
}

/// Whether a call takes a regular expression that is one of two.
#[verus_spec(r =>
    ensures
        !has_metric_argument(*call) ==> forall|part: Part|
            #![trigger children(part)]
            part.is == Kind::Call(*call) ==> r == two_read(call.name@, part),
)]
fn reads_two(call: &Call) -> bool {
    let name = call.name.as_str();
    if name != "re.capture" && name != "re.capture_all" && name != "re.replace" {
        return false;
    }
    let args = arguments(call);
    proof! {
        if !has_metric_argument(*call) {
            lemma_arguments(*call);
        }
    }
    if args.len() < 2 {
        return false;
    }
    match &args[1].1.is {
        Kind::Text(readings) => readings.len() == 2,
        _ => false,
    }
}

/// A pattern without the `(?i)` that it may start with.
#[verus_spec(r =>
    ensures
        r@ == unflagged(pattern@).0,
)]
fn unflagged_text(pattern: &str) -> String {
    match behind_flag(pattern) {
        Some(rest) => rest.to_owned(),
        None => pattern.to_owned(),
    }
}

/// The delimiter of `strings.split`: "The default delimiter is a comma". There is none
/// where it is no literal with one reading.
#[verus_spec(r =>
    ensures
        r matches Some(by) ==> (args@.len() == 1 && by@ == seq![','] || (args@.len()
            == 2 && (args@[1].1.is matches Kind::Text(readings) && readings@.len() == 1 && readings@[0]@
            == by@))),
        args@.len() == 1 ==> r is Some,
        args@.len() == 2 && (args@[1].1.is matches Kind::Text(readings) && readings@.len() == 1) ==> r is Some,
)]
fn delimiter(args: &[(Option<&str>, &Part)]) -> Option<String> {
    if args.len() == 1 {
        proof! {
            reveal_strlit(",");
            assert(","@ =~= seq![',']);
        }
        return Some(",".to_owned());
    }
    if args.len() != 2 {
        return None;
    }
    string_of(args[1].1)
}

/// Which arguments are texts for sure: the string literals, but for one so deep that it is
/// a box.
#[verus_spec(r =>
    requires
        depth < NEST,
    ensures
        r@.len() == args@.len(),
        forall|i: int|
            0 <= i < r@.len() && #[trigger] r@[i] ==> is_text(*args@[i].1) && depth + 1 < depth_limit(),
)]
fn literals(args: &[(Option<&str>, &Part)], depth: u32) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth < NEST,
            i <= args@.len(),
            out@.len() == i,
            forall|k: int|
                0 <= k < i && #[trigger] out@[k] ==> is_text(*args@[k].1) && depth + 1 < depth_limit(),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        let text = match &args[i].1.is {
            Kind::Text(readings) => readings.len() == 1 || readings.len() == 2,
            _ => false,
        };
        out.push(text && depth + 1 < NEST);
        i += 1;
    }
    out
}

/// The text of a call's second argument, where the query writes one.
#[verus_spec(r =>
    ensures
        match r {
            Some(text) => values_of(call.args@).len() > 1 && (values_of(call.args@)[1].is matches Kind::Text(readings)
                && readings@.len() == 1 && text@ == readings@[0]@),
            None => values_of(call.args@).len() > 1 ==> !(values_of(call.args@)[1].is matches Kind::Text(readings)
                && readings@.len() == 1),
        },
)]
fn second_text(call: &Call) -> Option<String> {
    let args = arguments(call);
    if args.len() > 1 {
        string_of(args[1].1)
    } else {
        None
    }
}

/// Whether a function's row tests a text in a letter case that is not its own. A test of the
/// profile holds that the others have none for [`put_case`] to change.
#[verus_spec(r =>
    ensures
        r == goes_by_case(name@),
)]
fn reads_case(name: &str) -> bool {
    name == "strings.contains"
        || name == "strings.starts_with"
        || name == "strings.ends_with"
        || name == "arrays.contains"
        || name == "re.regex"
}

/// [`put_case`] of a case.
#[verus_spec(r =>
    ensures
        json(r) == with_case(json(filled), case.formal()),
)]
fn put_case_of(filled: Json, case: Choice<Case>) -> Json {
    put_case(filled, &case.json())
}

verus! {

/// A box is asked of what it was in a lowering that has grown.
pub(super) proof fn lemma_same_readable_part(was: Lowering, is: Lowering, ctx: Ctx, part: Part)
    requires
        grows(was, is),
    ensures
        forall|q: Asked| #[trigger]
            readable(is, ctx, q, part, false) == readable(was, ctx, q, part, false),
{
    assert forall|q: Asked| #[trigger]
        readable(is, ctx, q, part, false) == readable(was, ctx, q, part, false) by {
        assert forall|k: int| 0 <= k < preorder(part).len() implies readable_one(
            is,
            ctx,
            q,
            #[trigger] preorder(part)[k],
        ) == readable_one(was, ctx, q, preorder(part)[k]) by {
            lemma_same_readable(was, is, ctx, q, preorder(part)[k]);
        }
    }
}

/// A pattern of `re.regex` tells what the meaning says of the call.
#[verifier::spinoff_prover]
proof fn lemma_regex_tests(
    was: Lowering,
    is: Lowering,
    read: Term,
    letters: Option<Choice<Case>>,
    bare: Predicate,
    r: Predicate,
    part: Part,
    call: Call,
    pattern: Seq<char>,
    ctx: Ctx,
    depth: nat,
)
    requires
        part.is == Kind::Call(call),
        depth < depth_limit(),
        covered(part, depth),
        !is_boxed(call),
        call.name@ == "re.regex"@,
        defined(call.name@) matches Some(Defined::Test(_)),
        call.nocase || was.search,
        call.args@.len() == 2,
        children(part).len() == 2,
        call.nocase ==> one_text(children(part)[1]) == Some(pattern),
        proved_in(was),
        grows(was, is),
        gives_value(was, is, read, children(part)[0], ctx, depth + 1),
        without_letters(pattern) ==> letters is None,
        !without_letters(pattern) && is.profile.says().language == "yaral"@ ==> goes_by(
            letters,
            None,
            is.search,
            call.nocase,
        ),
        forall|w: World, s: Scope, v: Has, by: Case|
            #![trigger worth(w, read, s, v), literal_found(pattern, v, by)]
            worth(w, read, s, v) && single(v) && call.nocase && (is_read(letters) ==> case_taken(
                letters,
                w.env,
            ) == by) ==> true_when(w, bare, s, literal_found(pattern, v, by)),
        dressed(r.formal(), bare.formal()),
    ensures
        tests(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(values_at);
    hide(list_ready);
    let below = depth + 1;
    let of = children(part)[0];
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies meant(
        q,
        part,
        depth,
        None,
    ) is Bool && true_when(w, r, s, meant(q, part, depth, None) == Has::Bool(true)) by {
        assert(call_ready(was, ctx, q, part, depth));
        let v = values_at(q, part, below)[0];
        lemma_regex_of(q, part, below);
        lemma_child_below(part, 0);
        lemma_child_below(part, 1);
        assert(ready(was, ctx, q, of, below));
        assert(ready(was, ctx, q, children(part)[1], below));
        assert(worth(w, read, s, meant(q, of, below, None)));
        lemma_regex_meant(q, part, call, pattern, depth);
        let asked = letter_case(q, true);
        let by = if without_letters(pattern) {
            Case::Exact
        } else {
            asked
        };
        assert(is_read(letters) ==> case_taken(letters, w.env) == by);
        assert(literal_found(pattern, v, by) == literal_found(pattern, v, asked));
        assert(true_when(w, bare, s, literal_found(pattern, v, by)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            literal_found(pattern, v, asked),
        ) by {
            lemma_dressed(r.formal(), bare.formal(), p);
        }
    }
}

/// A test that a row writes, as a value.
#[verifier::spinoff_prover]
proof fn lemma_tested_value(
    was: Lowering,
    is: Lowering,
    test: Predicate,
    bare: Term,
    r: Term,
    part: Part,
    ctx: Ctx,
    depth: nat,
)
    requires
        tests(was, is, test, part, ctx, depth),
        plainly(r.formal()),
        dressed(r.formal(), bare.formal()),
        forall|x: means::Term| #[trigger]
            says_term(bare.formal(), x) ==> (x matches means::Term::Bool(p) && (
            *p matches means::Predicate::Settle(inner) && says(test.formal(), *inner))),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    hide(meant);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, part, depth, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, part, depth) implies worth(
        w,
        r,
        s,
        meant(q, part, depth, None),
    ) by {
        let v = meant(q, part, depth, None);
        let so = v == Has::Bool(true);
        assert(v == Has::Bool(so));
        assert(true_when(w, test, s, so));
        assert forall|x: means::Term| #[trigger] says_term(bare.formal(), x) implies gives(
            w,
            x,
            s,
            v,
        ) by {
            let inner = *(*x->Bool_0)->Settle_0;
            assert(says(test.formal(), inner));
            lemma_settled_gives(w, inner, s, so);
        }
        lemma_placed_worth(w, r, bare, s, v);
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_, '_> {
    /// `group(..)` of the fields of one event, in a search: the column that has each of their
    /// values in a copy of its own. Nothing where it is not that.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            r is None ==> *final(self) == *old(self),
            gathers_fields(*call) ==> forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), group(q, *call)]
                fits(*final(self), ctx, q, w, s) && group_ready(*old(self), ctx, q, *call)
                    ==> (r matches Some(r) && plainly(r.formal()) && worth(w, r, s, group(q, *call))),
            r matches Some(r) ==> plainly(r.formal()),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::question_mark, reason = "Verus has no `?`")
    )]
    fn gathered_call(&mut self, call: &Call, ctx: Ctx, at: ByteSpan) -> Option<Term> {
        proof! { lemma_still(*self); }
        if call.nocase
            || !self.search
            || matches!(ctx, Ctx::Grouped)
            || call.args.is_empty()
            || metric_arguments(call)
        {
            return None;
        }
        let place = self.session.place(at);
        let mut input = 0;
        let mut paths: Vec<fields::Path> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= call.args@.len(),
                *self == *old(self),
                paths@.len() == i,
                i > 0 ==> input < self.inputs@.len(),
                gathers_fields(*call) && i > 0 ==> input_of(*self, Seq::empty()) == Some(input as int),
                gathers_fields(*call) ==> forall|k: int| 0 <= k < i ==> read_as(*self, path_at(*call, k), #[trigger] paths@[k]),
            decreases call.args@.len() - i,
        ))]
        while i < call.args.len() {
            proof! { assert(gathers_fields(*call) ==> call.args@[i as int].name is None && path_at(*call, i as int).of@ =~= Seq::<char>::empty()); }
            let Some(of) = &call.args[i].value else {
                return None;
            };
            let Some((found, path)) = self.locate(of) else {
                return None;
            };
            if i > 0 && found != input {
                return None;
            }
            input = found;
            paths.push(path);
            i += 1;
        }
        if !matches!(
            self.inputs[input].source,
            Source::Events | Source::Detections
        ) {
            return None;
        }
        proof_decl! { let ghost was = *self; }
        let column = self.inputs[input].gathered(self.profile, paths.as_slice(), place);
        proof! {
            lemma_one_grew(was, *self, input as int);
        }
        let named = self.named(input, column.as_str(), ctx);
        proof_decl! { let ghost bare = named; }
        let r = named.at(place, self.session.via());
        proof! {
            if gathers_fields(*call) {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), group(q, *call)]
                    fits(*self, ctx, q, w, s) && group_ready(was, ctx, q, *call)
                        implies worth(w, r, s, group(q, *call)) by {
                    lemma_same_group(was, *self, ctx, q, *call);
                    lemma_group_column(was, *call, paths@);
                    assert(group_fits(*self, ctx, q, w, s, *call));
                    lemma_same_input(was.inputs@, self.inputs@, Seq::empty(), 0);
                    assert(path_at(*call, 0) == path_at(*call, 0));
                    assert(read_as(was, path_at(*call, 0), paths@[0]));
                    lemma_has_zero(was, q, path_at(*call, 0), paths@[0]);
                    assert(has_column(self.inputs@[input as int], column@));
                    assert(worth(w, bare, s, group(q, *call)));
                    lemma_placed_worth(w, r, bare, s, group(q, *call));
                }
            }
        }
        Some(r)
    }

    /// A call of a function that only the vendor answers, or that is not one expression
    /// with holes.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
            call.args@.len() <= ARGUMENTS,
        ensures
            // One that only the vendor answers.
            proved_in(*old(self)) && is_row_of(row.says(), call.name@) && asks_vendor(*call, depth as nat) ==> answered_by_vendor(
                *old(self),
                *final(self),
                r,
                *call,
                ctx,
                depth as nat,
            ),
            // One that has no meaning here, but for an aggregate, is the box of the part.
            proved_in(*old(self)) && is_row_of(row.says(), call.name@) && !is_aggregate(*call) && (call.nocase || has_metric_argument(*call))
                && defined(call.name@) != Some(Defined::Vendor) ==> is_part_box(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
            ),
            // One of a regular expression of one text.
            is_row_of(row.says(), call.name@) && codes_covered(*old(self), *expr, *call, depth as nat) ==> coded_as(
                *old(self),
                *final(self),
                r,
                *expr,
                *call,
                ctx,
                depth as nat,
            ),
        decreases *expr, 4nat,
    )]
    fn call_elsewhere(
        &mut self,
        expr: &Part,
        call: &Call,
        row: &Row,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        proof! { lemma_no_aggregate_regex(*call); }
        let name = call.name.as_str();
        if AGGREGATES.contains(&name) && !names_arguments(call) {
            return self.aggregate(expr, name, call, depth);
        }
        if call.nocase {
            return self.boxed_call(expr, Why::Unsupported, ctx);
        }
        if let Lowers::Box(signature) = &row.lowers {
            return self.asked_of_vendor(call, signature, expr.at, ctx, depth);
        }
        if metric_arguments(call) {
            return self.boxed_call(expr, Why::Unsupported, ctx);
        }
        self.made_in_code(expr, call, ctx, depth)
    }

    /// A call that only the vendor answers: the box of its arguments.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            proved_in(*old(self)) && asks_vendor(*call, depth as nat) ==> answered_by_vendor(
                *old(self),
                *final(self),
                r,
                *call,
                ctx,
                depth as nat,
            ),
        decreases *call, 1nat,
    )]
    fn asked_of_vendor(
        &mut self,
        call: &Call,
        signature: &Signature,
        at: ByteSpan,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        proof_decl! { let ghost was = *self; }
        let args = self.box_arguments(call, ctx, depth);
        let of = signature.of(call.name.as_str(), args);
        proof_decl! { let ghost boxed = of; }
        let made = Term::boxed(of);
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if proved_in(was) && asks_vendor(*call, depth as nat) {
                lemma_boxed_answer(was, *self, bare, boxed, *call, ctx, depth as nat);
                lemma_placed_answer(was, *self, bare, r, *call, ctx, depth as nat);
            }
        }
        r
    }

    /// A call that is made here in code, or the box of the part where the code makes nothing.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
            !has_metric_argument(*call),
        ensures
            codes_covered(*old(self), *expr, *call, depth as nat) ==> coded_as(
                *old(self),
                *final(self),
                r,
                *expr,
                *call,
                ctx,
                depth as nat,
            ),
        decreases *expr, 3nat, 1nat,
    )]
    fn made_in_code(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Term {
        proof_decl! { let ghost was = *self; }
        let at = expr.at;
        let Some(made) = self.coded(expr, call.name.as_str(), call, ctx, depth) else {
            proof_decl! { let ghost mid = *self; }
            let r = self.boxed_call(expr, Why::Unsupported, ctx);
            proof! {
                if codes_covered(was, *expr, *call, depth as nat) {
                    lemma_part_boxed(was, mid, *self, r, *expr, ctx);
                }
            }
            return r;
        };
        proof! { name_letters!(); }
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if codes_covered(was, *expr, *call, depth as nat) {
                lemma_placed_coded(was, *self, bare, r, *expr, *call, ctx, depth as nat);
            }
        }
        r
    }

    /// The arguments of a function that only the vendor answers, one for each written one,
    /// each the list of its name, where it has one, and its value (`vendor_told`). A word is
    /// its own text, and `*` a list of nothing. A filter is told as a box of it is:
    /// [`Self::filter_told`].
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            arguments_covered(*call, depth as nat + 1) && proved_in(*old(self)) ==> {
                &&& grows(*old(self), *final(self))
                &&& r@.len() == call.args@.len()
                &&& forall|i: int|
                    0 <= i < r@.len() ==> (#[trigger] r@[i] matches Argument::Of(term) && plainly(
                        term.formal(),
                    ))
                &&& forall|q: Asked, w: World, s: Scope, i: int|
                    #![trigger fits(*final(self), ctx, q, w, s), r@[i]]
                    fits(*final(self), ctx, q, w, s) && 0 <= i < r@.len() && argument_ready(
                        *old(self),
                        ctx,
                        q,
                        call.args@[i],
                        depth as nat + 1,
                    ) ==> worth(
                        w,
                        term_in(r@[i]),
                        s,
                        vendor_told(q, *call, argument_values(q, *call, depth as nat + 1))[i],
                    )
            },
        decreases *call, 0nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    fn box_arguments(&mut self, call: &Call, ctx: Ctx, depth: u32) -> Vec<Argument> {
        let mut out: Vec<Argument> = Vec::new();
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost all = arguments_covered(*call, below) && proved_in(was);
        }
        proof! { lemma_still(was); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                below == depth as nat + 1,
                i <= call.args@.len(),
                out@.len() == i,
                all ==> arguments_covered(*call, below) && proved_in(was) && grows(was, *self),
                all ==> forall|k: int|
                    0 <= k < out@.len() ==> (#[trigger] out@[k] matches Argument::Of(term) && plainly(
                        term.formal(),
                    )),
                all ==> forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), out@[k]]
                    fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && argument_ready(
                        was,
                        ctx,
                        q,
                        call.args@[k],
                        below,
                    ) ==> worth(w, term_in(out@[k]), s, argument_told(q, *call, k, below)),
            decreases call.args@.len() - i,
        ))]
        while i < call.args.len() {
            let argument = &call.args[i];
            let place = self.session.place(argument.at);
            proof_decl! { let ghost (before, had) = (*self, out@); }
            proof! { lemma_still(before); }
            let filter = match &argument.value {
                Some(of) => match &argument.name {
                    Some(name) => is_filter(Some(name.as_str()), of),
                    None => is_filter(None, of),
                },
                None => false,
            };
            proof! {
                if argument.value is Some {
                    assert(meaning_filter(call.args@[i as int]) == filter);
                }
                if all && !filter {
                    assert(argument_covered(call.args@[i as int], below));
                }
            }
            let value = match &argument.value {
                None => {
                    let made = list_of(Vec::new());
                    proof_decl! { let ghost bare = made; }
                    let value = made.at(place, self.session.via());
                    proof! {
                        assert forall|w: World, s: Scope| #[trigger] worth(w, value, s, Has::List(Seq::empty())) by {
                            assert(all_worth(w, Seq::empty(), s, Seq::empty()));
                            lemma_placed_worth(w, value, bare, s, Has::List(Seq::empty()));
                        }
                    }
                    value
                }
                Some(of) if filter => self.filter_told(of, ctx),
                Some(Part {
                    is: Kind::Word(word),
                    at,
                    ..
                }) => {
                    let made = Term::text(word);
                    proof_decl! { let ghost bare = made; }
                    let value = made.at(self.session.place(*at), self.session.via());
                    proof! {
                        assert forall|w: World, s: Scope| #[trigger] worth(w, value, s, Has::Str(word@)) by {
                            lemma_text_worth(w, bare, s, word@);
                            lemma_placed_worth(w, value, bare, s, Has::Str(word@));
                        }
                    }
                    value
                }
                Some(of) => self.value(of, ctx, depth + 1),
            };
            proof_decl! { let ghost (between, told_value) = (*self, value); }
            proof! {
                if all {
                    if !filter && argument.value is Some && !(argument.value->0.is is Word) {
                        lemma_grows_on(was, before, between);
                    } else if filter {
                        lemma_grows_on(was, before, between);
                    }
                    assert(grows(was, between));
                }
            }
            let mut told = Vec::new();
            if let Some(name) = &argument.name {
                let made = Term::text(name);
                proof_decl! { let ghost bare = made; }
                let named = made.at(place, self.session.via());
                proof! {
                    assert forall|w: World, s: Scope| #[trigger] worth(w, named, s, Has::Str(name@)) by {
                        lemma_text_worth(w, bare, s, name@);
                        lemma_placed_worth(w, named, bare, s, Has::Str(name@));
                    }
                }
                told.push(named);
            }
            told.push(value);
            proof_decl! { let ghost items = told@; }
            let made = list_of(told);
            proof_decl! { let ghost bare = made; }
            let listed = made.at(place, self.session.via());
            proof_decl! { let ghost one = listed; }
            out.push(Argument::Of(listed));
            proof! {
                if all {
                    assert(out@[i as int] == Argument::Of(one));
                    assert forall|k: int| 0 <= k < out@.len() implies (#[trigger] out@[k] matches Argument::Of(term) && plainly(term.formal())) by {
                        if k < i {
                            assert(out@[k] == had[k]);
                        }
                    }
                    assert forall|q: Asked, w: World, s: Scope, k: int|
                        #![trigger fits(*self, ctx, q, w, s), out@[k]]
                        fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && argument_ready(
                            was,
                            ctx,
                            q,
                            call.args@[k],
                            below,
                        ) implies worth(w, term_in(out@[k]), s, argument_told(q, *call, k, below)) by {
                        if k == i {
                            let given = call.args@[k];
                            let held = argument_value(q, given, below);
                            let said = vendor_told_of(q, given, held);
                            if given.value is Some && meaning_filter(given) {
                                let of = given.value->0;
                                lemma_same_filter(was, before, ctx, q, of);
                                assert(worth(w, told_value, s, Has::List(super::meaning::told(q, of).push(Has::Str(source_at(q.query, of.at))))));
                            } else if given.value is Some && !(given.value->0.is is Word) {
                                let of = given.value->0;
                                lemma_same_ready(was, before, ctx, q, of, below);
                                assert(worth(w, told_value, s, held));
                            }
                            assert(worth(w, told_value, s, said));
                            let values = match given.name {
                                Some(name) => seq![Has::Str(name@), said],
                                None => seq![said],
                            };
                            assert(all_worth(w, items, s, values));
                            assert forall|j: int| 0 <= j < values.len() implies !((#[trigger] values[j]) is Missing) by {}
                            assert(worth(w, bare, s, Has::List(values)));
                            lemma_placed_worth(w, one, bare, s, Has::List(values));
                        } else {
                            assert(out@[k] == had[k]);
                            lemma_fits_fewer(before, *self, ctx, q, w, s);
                            assert(worth(w, term_in(had[k]), s, argument_told(q, *call, k, below)));
                        }
                    }
                }
            }
            i += 1;
        }
        proof! {
            if all {
                assert forall|q: Asked, k: int| 0 <= k < call.args@.len() implies #[trigger] argument_told(q, *call, k, below)
                    == vendor_told(q, *call, argument_values(q, *call, below))[k] by {}
            }
        }
        out
    }

    /// What a metrics function is told of a filter: what the filter reads, and its text,
    /// which are what a box of it is asked of. It tests each value of the metric, so
    /// whether it holds of this event is not told. As `list` leaves out what is missing,
    /// the meaning's list is said where nothing the filter reads is ([`filter_ready`]).
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), told(q, *of)]
                fits(*final(self), ctx, q, w, s) && filter_ready(*old(self), ctx, q, *of) ==> worth(
                    w,
                    r,
                    s,
                    Has::List(told(q, *of).push(Has::Str(source_at(q.query, of.at)))),
                ),
    )]
    fn filter_told(&mut self, of: &Part, ctx: Ctx) -> Term {
        let (args, _, _) = self.part_args(of, ctx, true);
        let mut items: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                forall|w: World, s: Scope, values: Seq<Has>|
                    #[trigger] carry(w, args@, s, values) ==> all_worth(w, items@, s, values.take(i as int)),
                items@.len() == i,
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            proof_decl! { let ghost had = items@; }
            let term = match &args[i] {
                Argument::Of(term) => term.again(),
                _ => Term::constant(Constant::Missing),
            };
            proof_decl! { let ghost taken = term; }
            items.push(term);
            proof! {
                assert forall|w: World, s: Scope, values: Seq<Has>|
                    #[trigger] carry(w, args@, s, values) implies all_worth(w, items@, s, values.take(i + 1)) by {
                    assert(all_worth(w, had, s, values.take(i as int)));
                    assert(args@[i as int] matches Argument::Of(t) && worth(w, t, s, values[i as int]));
                    assert(worth(w, taken, s, values[i as int]));
                    assert forall|k: int| 0 <= k < items@.len() implies worth(w, #[trigger] items@[k], s, values.take(i + 1)[k]) by {
                        if k < i {
                            assert(items@[k] == had[k]);
                            assert(worth(w, had[k], s, values.take(i as int)[k]));
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = items@; }
        let made = list_of(items);
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(of.at), self.session.via());
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), told(q, *of)]
                fits(*self, ctx, q, w, s) && filter_ready(*old(self), ctx, q, *of) implies worth(
                w,
                r,
                s,
                Has::List(told(q, *of).push(Has::Str(source_at(q.query, of.at)))),
            ) by {
                let values = told(q, *of).push(Has::Str(source_at(q.query, of.at)));
                assert(asked(q, *of, true) == told(q, *of));
                assert(carry(w, args@, s, values));
                assert(values.take(values.len() as int) =~= values);
                assert(all_worth(w, given, s, values));
                assert forall|k: int| 0 <= k < values.len() implies !((#[trigger] values[k]) is Missing) by {
                    if k < values.len() - 1 {
                        assert(values[k] == told(q, *of)[k]);
                    }
                }
                assert(worth(w, bare, s, Has::List(values)));
                lemma_placed_worth(w, r, bare, s, Has::List(values));
            }
        }
        r
    }

    /// `re.regex` with a pattern that the query writes, where something says how it takes
    /// letter case: `nocase`, or a search. None with any other pattern.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
            call.nocase || old(self).search,
            !has_metric_argument(*call),
        ensures
            covered(*expr, depth as nat) && simple(*expr) && !is_boxed(*call) && call.name@ == "re.regex"@
                && proved_in(*old(self)) && (defined(call.name@) matches Some(Defined::Test(_))) ==> match r {
                Some(test) => tests(*old(self), *final(self), test, *expr, ctx, depth as nat),
                None => *final(self) == *old(self) && !call.nocase,
            },
        decreases *expr, 3nat,
    )]
    fn regex_call(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Option<Predicate> {
        proof_decl! {
            let ghost was = *self;
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && !is_boxed(*call)
                && call.name@ == "re.regex"@ && proved_in(was) && (defined(call.name@) matches Some(Defined::Test(_)));
        }
        let at = expr.at;
        let args = arguments(call);
        proof! { lemma_arguments(*call); }
        if args.len() != 2 {
            return None;
        }
        let of = args[0].1;
        let patterns = patterns_of(args[1].1)?;
        if patterns.is_empty() {
            return None;
        }
        proof! {
            lemma_child_below(*expr, 0);
            lemma_child_below(*expr, 1);
            assert(children(*expr)[0] == *of);
            assert(children(*expr)[1] == *args@[1].1);
        }
        let value = self.value(of, ctx, depth + 1);
        proof_decl! { let ghost read = value; }
        let case = self.case_of_letters(patterns[0].as_str(), call.nocase);
        proof_decl! { let ghost letters = case; }
        let made = self.pattern(value, &patterns, case, at, false);
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if all {
                lemma_regex_tests(was, *self, read, letters, bare, r, *expr, *call, patterns@[0]@, ctx, depth as nat);
            }
        }
        Some(r)
    }
}

verus! {

/// The meaning's [`coded_of`] of a value and a pattern: a name for a trigger, which takes no
/// sequence literal.
pub(super) open spec fn capture_coded(
    q: Asked,
    call: Call,
    v: Has,
    text: Seq<char>,
    unknown: Has,
) -> Has {
    coded_of(q, call, seq![v, Has::Str(text)], unknown)
}

/// The same of a value, a pattern and a replacement.
pub(super) open spec fn replace_coded(
    q: Asked,
    call: Call,
    v: Has,
    text: Seq<char>,
    new: Seq<char>,
    unknown: Has,
) -> Has {
    coded_of(q, call, seq![v, Has::Str(text), Has::Str(new)], unknown)
}

// ---- The functions that are not one expression
/// Whether a row of the profile is a box, or the code's, just where the meaning names the function
/// as one.
pub(super) open spec fn is_row_of(row: EntrySays, name: Seq<char>) -> bool {
    &&& (row.lowers is Box) == (defined(name) == Some(Defined::Vendor))
    &&& (row.lowers is Code) == (defined(name) == Some(Defined::Here))
}

/// The box of the arguments as they are told is worth the vendor's answer for them.
proof fn lemma_boxed_answer(
    was: Lowering,
    is: Lowering,
    made: Term,
    of: Boxed,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        grows(was, is),
        of.name@ == call.name@,
        of.args@.len() == call.args@.len(),
        plainly(made.formal()),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(said) && box_says(
                of,
                said,
            )),
        forall|i: int|
            0 <= i < of.args@.len() ==> (#[trigger] of.args@[i] matches Argument::Of(term)
                && plainly(term.formal())),
        forall|q: Asked, w: World, s: Scope, i: int|
            #![trigger fits(is, ctx, q, w, s), of.args@[i]]
            fits(is, ctx, q, w, s) && 0 <= i < of.args@.len() && argument_ready(
                was,
                ctx,
                q,
                call.args@[i],
                depth + 1,
            ) ==> worth(
                w,
                term_in(of.args@[i]),
                s,
                vendor_told(q, call, argument_values(q, call, depth + 1))[i],
            ),
    ensures
        answered_by_vendor(was, is, made, call, ctx, depth),
{
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), argument_values(q, call, depth + 1)]
        fits(is, ctx, q, w, s) && (forall|i: int|
            0 <= i < call.args@.len() ==> argument_ready(
                was,
                ctx,
                q,
                #[trigger] call.args@[i],
                depth + 1,
            )) implies worth(
        w,
        made,
        s,
        (q.said)(call.name@, vendor_told(q, call, argument_values(q, call, depth + 1))),
    ) by {
        let values = vendor_told(q, call, argument_values(q, call, depth + 1));
        assert(values.len() == of.args@.len());
        assert forall|i: int| 0 <= i < of.args@.len() implies (
        #[trigger] of.args@[i] matches Argument::Of(term) && plainly(term.formal()) && worth(
            w,
            term,
            s,
            values[i],
        )) by {
            assert(argument_ready(was, ctx, q, call.args@[i], depth + 1));
            assert(worth(w, term_in(of.args@[i]), s, values[i]));
        }
        assert(carry(w, of.args@, s, values));
        lemma_boxed_worth(w, q, s, of, made, values);
    }
}

/// The same of the term at its place.
proof fn lemma_placed_answer(
    was: Lowering,
    is: Lowering,
    made: Term,
    r: Term,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        answered_by_vendor(was, is, made, call, ctx, depth),
        dressed(r.formal(), made.formal()),
        plainly(r.formal()),
    ensures
        answered_by_vendor(was, is, r, call, ctx, depth),
{
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), argument_values(q, call, depth + 1)]
        fits(is, ctx, q, w, s) && (forall|i: int|
            0 <= i < call.args@.len() ==> argument_ready(
                was,
                ctx,
                q,
                #[trigger] call.args@[i],
                depth + 1,
            )) implies worth(
        w,
        r,
        s,
        (q.said)(call.name@, vendor_told(q, call, argument_values(q, call, depth + 1))),
    ) by {
        let v = (q.said)(call.name@, vendor_told(q, call, argument_values(q, call, depth + 1)));
        assert(worth(w, made, s, v));
        lemma_placed_worth(w, r, made, s, v);
    }
}

/// What the code made of a function of a regular expression is said of it at its place.
proof fn lemma_placed_coded(
    was: Lowering,
    is: Lowering,
    made: Term,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
)
    requires
        codes_covered(was, part, call, depth),
        call.name@ != "re.replace"@ ==> captures_as(
            was,
            is,
            made,
            call,
            children(part)[0],
            one_text(children(part)[1])->0,
            ctx,
            depth + 1,
        ),
        call.name@ == "re.replace"@ ==> swaps_as(
            was,
            is,
            made,
            call,
            children(part)[0],
            one_text(children(part)[1])->0,
            string_text(children(part)[2])->0,
            ctx,
            depth + 1,
        ),
        dressed(r.formal(), made.formal()),
        plainly(r.formal()),
    ensures
        coded_as(was, is, r, part, call, ctx, depth),
{
    let of = children(part)[0];
    let text = one_text(children(part)[1])->0;
    let below = depth + 1;
    if call.name@ == "re.replace"@ {
        let new = string_text(children(part)[2])->0;
        assert forall|q: Asked, w: World, s: Scope, unknown: Has|
            #![trigger fits(is, ctx, q, w, s), replace_coded(q, call, meant(q, of, below, None), text, new, unknown)]
            fits(is, ctx, q, w, s) && ready(was, ctx, q, of, below) && meant(
                q,
                of,
                below,
                None,
            ) is Str implies worth(
            w,
            r,
            s,
            replace_coded(q, call, meant(q, of, below, None), text, new, unknown),
        ) by {
            let v = replace_coded(q, call, meant(q, of, below, None), text, new, unknown);
            assert(worth(w, made, s, v));
            lemma_placed_worth(w, r, made, s, v);
        }
        assert(swaps_as(was, is, r, call, of, text, new, ctx, below));
    } else {
        assert forall|q: Asked, w: World, s: Scope, unknown: Has|
            #![trigger fits(is, ctx, q, w, s), capture_coded(q, call, meant(q, of, below, None), text, unknown)]
            fits(is, ctx, q, w, s) && ready(was, ctx, q, of, below) && meant(
                q,
                of,
                below,
                None,
            ) is Str && (call.name@ == "re.capture_all"@ ==> each_holds(
                text,
                meant(q, of, below, None),
            )) implies worth(
            w,
            r,
            s,
            capture_coded(q, call, meant(q, of, below, None), text, unknown),
        ) by {
            let v = capture_coded(q, call, meant(q, of, below, None), text, unknown);
            assert(worth(w, made, s, v));
            lemma_placed_worth(w, r, made, s, v);
        }
        assert(captures_as(was, is, r, call, of, text, ctx, below));
    }
}

/// The box of a part in a lowering that has grown is the box of the part.
proof fn lemma_part_boxed(was: Lowering, mid: Lowering, is: Lowering, r: Term, part: Part, ctx: Ctx)
    requires
        grows(was, mid),
        grows(mid, is),
        plainly(r.formal()),
        forall|q: Asked, w: World, s: Scope|
            #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
            fits(is, ctx, q, w, s) && simple(part) && readable(mid, ctx, q, part, false) ==> worth(
                w,
                r,
                s,
                box_value(q, "yaral"@, part, false),
            ),
    ensures
        is_part_box(was, is, r, part, ctx),
{
    lemma_grows_on(was, mid, is);
    lemma_same_readable_part(was, mid, ctx, part);
}

/// No function of a regular expression is an aggregate.
proof fn lemma_no_aggregate_regex(call: Call)
    ensures
        is_aggregate(call) ==> !is_regex(call.name@),
{
    if !is_aggregate(call) {
        return;
    }
    let k = choose|k: int| 0 <= k < AGGREGATES@.len() && (#[trigger] AGGREGATES@[k])@ == call.name@;
    reveal_strlit("re.capture");
    reveal_strlit("re.capture_all");
    reveal_strlit("re.replace");
    reveal_strlit("array");
    reveal_strlit("array_distinct");
    reveal_strlit("avg");
    reveal_strlit("count");
    reveal_strlit("count_distinct");
    reveal_strlit("earliest");
    reveal_strlit("latest");
    reveal_strlit("max");
    reveal_strlit("min");
    reveal_strlit("stddev");
    reveal_strlit("sum");
    reveal_strlit("window.avg");
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    reveal_strlit("window.median");
    reveal_strlit("window.range");
    reveal_strlit("window.stddev");
    reveal_strlit("window.variance");
    assert(AGGREGATES@[k]@.len() > 0 && AGGREGATES@[k]@[0] != 'r');
    assert("re.capture"@[0] == 'r' && "re.capture_all"@[0] == 'r' && "re.replace"@[0] == 'r');
}

/// Whether a call is one of an aggregate: a metrics function of the same name has names.
pub(super) open spec fn is_aggregate(call: Call) -> bool {
    &&& exists|k: int| 0 <= k < AGGREGATES@.len() && (#[trigger] AGGREGATES@[k])@ == call.name@
    &&& forall|i: int| 0 <= i < call.args@.len() ==> (#[trigger] call.args@[i]).name is None
}

/// Whether a call is one that only the vendor answers, of arguments whose lowering is proved.
pub(super) open spec fn asks_vendor(call: Call, depth: nat) -> bool
    decreases call, 1nat,
{
    &&& defined(call.name@) == Some(Defined::Vendor)
    &&& !is_aggregate(call)
    &&& !call.nocase
    &&& arguments_covered(call, depth + 1)
}

/// Whether the term of such a call is worth the vendor's answer for what the meaning tells it.
pub(super) open spec fn answered_by_vendor(
    was: Lowering,
    is: Lowering,
    r: Term,
    call: Call,
    ctx: Ctx,
    depth: nat,
) -> bool {
    &&& grows(was, is)
    &&& plainly(r.formal())
    &&& forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), argument_values(q, call, depth + 1)]
        fits(is, ctx, q, w, s) && (forall|i: int|
            0 <= i < call.args@.len() ==> argument_ready(
                was,
                ctx,
                q,
                #[trigger] call.args@[i],
                depth + 1,
            )) ==> worth(
            w,
            r,
            s,
            (q.said)(call.name@, vendor_told(q, call, argument_values(q, call, depth + 1))),
        )
}

/// Whether a term is the box of a part that has no meaning here.
pub(super) open spec fn is_part_box(
    was: Lowering,
    is: Lowering,
    r: Term,
    part: Part,
    ctx: Ctx,
) -> bool {
    &&& grows(was, is)
    &&& plainly(r.formal())
    &&& forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), box_value(q, "yaral"@, part, false)]
        fits(is, ctx, q, w, s) && simple(part) && readable(was, ctx, q, part, false) ==> worth(
            w,
            r,
            s,
            box_value(q, "yaral"@, part, false),
        )
}

/// Whether a call is `re.capture`, `re.capture_all` or `re.replace` of a covered part, by one
/// pattern whose groups the module has, in a rule.
pub(super) open spec fn codes_covered(l: Lowering, part: Part, call: Call, depth: nat) -> bool {
    &&& proved_in(l) && !l.search
    &&& defined(call.name@) == Some(Defined::Here)
    &&& !call.nocase && !has_metric_argument(call)
    &&& children(part).len() > 1 && value_covered(children(part)[0], depth + 1)
    &&& one_text(children(part)[1]) matches Some(text) && mir_groups(
        text,
        call.name@ != "re.capture"@,
    ) is Some
    &&& {
        ||| (call.name@ == "re.capture"@ || call.name@ == "re.capture_all"@) && call.args@.len()
            == 2
        ||| call.name@ == "re.replace"@ && call.args@.len() == 3 && string_text(
            children(part)[2],
        ) is Some
    }
}

/// Whether the term of such a call is worth what the meaning gives for it, or the code made the
/// box of the part: a pattern that the module's own reading does not take.
pub(super) open spec fn coded_as(
    was: Lowering,
    is: Lowering,
    r: Term,
    part: Part,
    call: Call,
    ctx: Ctx,
    depth: nat,
) -> bool {
    let of = children(part)[0];
    let text = one_text(children(part)[1])->0;
    ||| is_part_box(was, is, r, part, ctx)
    ||| call.name@ != "re.replace"@ && captures_as(was, is, r, call, of, text, ctx, depth + 1)
    ||| call.name@ == "re.replace"@ && swaps_as(
        was,
        is,
        r,
        call,
        of,
        text,
        string_text(children(part)[2])->0,
        ctx,
        depth + 1,
    )
}

/// What the term of `re.capture` or `re.capture_all` of `of` by the pattern `text` is worth:
/// the meaning's [`coded_of`], on every row that fits, where the value is a text.
pub(super) open spec fn captures_as(
    was: Lowering,
    is: Lowering,
    r: Term,
    call: Call,
    of: Part,
    text: Seq<char>,
    ctx: Ctx,
    depth: nat,
) -> bool {
    &&& grows(was, is)
    &&& plainly(r.formal())
    &&& forall|q: Asked, w: World, s: Scope, unknown: Has|
        #![trigger fits(is, ctx, q, w, s), capture_coded(q, call, meant(q, of, depth, None), text, unknown)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, of, depth) && meant(q, of, depth, None) is Str
            && (call.name@ == "re.capture_all"@ ==> each_holds(text, meant(q, of, depth, None)))
            ==> worth(w, r, s, capture_coded(q, call, meant(q, of, depth, None), text, unknown))
}

/// The same of `re.replace` of `of`, with the replacement `new`.
pub(super) open spec fn swaps_as(
    was: Lowering,
    is: Lowering,
    r: Term,
    call: Call,
    of: Part,
    text: Seq<char>,
    new: Seq<char>,
    ctx: Ctx,
    depth: nat,
) -> bool {
    &&& grows(was, is)
    &&& plainly(r.formal())
    &&& forall|q: Asked, w: World, s: Scope, unknown: Has|
        #![trigger fits(is, ctx, q, w, s), replace_coded(q, call, meant(q, of, depth, None), text, new, unknown)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, of, depth) && meant(q, of, depth, None) is Str
            ==> worth(
            w,
            r,
            s,
            replace_coded(q, call, meant(q, of, depth, None), text, new, unknown),
        )
}

/// What [`coded_of`] says of a text and a pattern.
proof fn lemma_capture_of(q: Asked, call: Call, v: Has, text: Seq<char>, unknown: Has)
    requires
        v is Str,
        call.name@ == "re.capture"@ || call.name@ == "re.capture_all"@,
    ensures
        coded_of(q, call, seq![v, Has::Str(text)], unknown) == capture(
            v,
            text,
            call.name@ == "re.capture_all"@,
            unknown,
        ),
{
    let args = seq![v, Has::Str(text)];
    assert(one(v) == v);
    assert(argument(args, 0) == v);
    assert(argument(args, 1) == Has::Str(text));
}

proof fn lemma_replace_of(
    q: Asked,
    call: Call,
    v: Has,
    text: Seq<char>,
    new: Seq<char>,
    unknown: Has,
)
    requires
        v is Str,
        call.name@ == "re.replace"@,
    ensures
        coded_of(q, call, seq![v, Has::Str(text), Has::Str(new)], unknown) == replace(
            v,
            text,
            new,
            unknown,
        ),
{
    name_letters!();
    let args = seq![v, Has::Str(text), Has::Str(new)];
    assert(one(v) == v);
    assert(argument(args, 0) == v);
    assert(argument(args, 1) == Has::Str(text));
    assert(argument(args, 2) == Has::Str(new));
}

} // verus!
#[verus_verify]
impl Lowering<'_, '_> {
    /// A call that the meaning has no value for: the box of the part, named
    /// `yaral`, which is told what the part reads and then its text.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, "yaral"@, *expr, false)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) ==> worth(w, r, s, box_value(q, "yaral"@, *expr, false)),
        decreases *expr, 2nat,
    )]
    pub(super) fn boxed_call(&mut self, expr: &Part, why: Why, ctx: Ctx) -> Term {
        self.boxed_term(expr, "yaral", why, ctx)
    }

    /// The functions that are not one expression with holes. Nothing where the function is
    /// none of these or is not written as it takes its arguments. A function of a regular
    /// expression of one text is worth the meaning's [`coded_of`] ([`captures_as`],
    /// [`swaps_as`]).
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
            name@ == call.name@,
            !has_metric_argument(*call),
        ensures
            r matches Some(made) ==> ((name@ == "re.capture"@ || name@ == "re.capture_all"@) && !call.nocase
                ==> call.args@.len() == 2 && (value_covered(children(*expr)[0], depth as nat + 1) && proved_in(
                *old(self),
            ) && !old(self).search ==> (one_text(children(*expr)[1]) matches Some(text) ==> (mir_groups(
                text,
                name@ == "re.capture_all"@,
            ) is Some ==> captures_as(
                *old(self),
                *final(self),
                made,
                *call,
                children(*expr)[0],
                text,
                ctx,
                depth as nat + 1,
            ))))),
            r matches Some(made) ==> (name@ == "re.replace"@ && !call.nocase ==> call.args@.len() == 3 && (
            value_covered(children(*expr)[0], depth as nat + 1) && proved_in(*old(self)) && !old(self).search
                ==> (one_text(children(*expr)[1]) matches Some(text) ==> (string_text(children(*expr)[2]) matches Some(
                new,
            ) ==> (mir_groups(text, true) is Some ==> swaps_as(
                *old(self),
                *final(self),
                made,
                *call,
                children(*expr)[0],
                text,
                new,
                ctx,
                depth as nat + 1,
            )))))),
            r is None && codes_covered(*old(self), *expr, *call, depth as nat) ==> grows(*old(self), *final(self)),
        decreases *expr, 3nat, 0nat,
    )]
    fn coded(
        &mut self,
        expr: &Part,
        name: &str,
        call: &Call,
        ctx: Ctx,
        depth: u32,
    ) -> Option<Term> {
        let args = arguments(call);
        let place = self.session.place(expr.at);
        proof! {
            lemma_still(*self);
            lemma_arguments(*call);
            name_letters!();
            assert forall|i: int| 0 <= i < args@.len() implies *(#[trigger] args@[i]).1 == children(*expr)[i]
                && is_smaller_than(children(*expr)[i], *expr) by {
                lemma_child_below(*expr, i);
            }
        }
        if name == "re.capture" || name == "re.capture_all" {
            if args.len() != 2 {
                return None;
            }
            self.coded_capture(call, (args[0].1, args[1].1), ctx, depth, place)
        } else if name == "re.replace" {
            if args.len() != 3 {
                return None;
            }
            self.coded_replace(call, (args[0].1, args[1].1, args[2].1), ctx, depth, place)
        } else if name == "arrays.length" {
            if args.len() != 1 {
                return None;
            }
            self.coded_length(args[0].1, ctx, place)
        } else if name == "arrays.min" {
            if args.len() == 1 {
                Some(self.coded_min(args[0].1, false, ctx, depth, place))
            } else if args.len() == 2 {
                let flag = args[1].1;
                if !is_literal(flag) {
                    return None;
                }
                let ignore = matches!(flag.is, Kind::Bool(true));
                Some(self.coded_min(args[0].1, ignore, ctx, depth, place))
            } else {
                None
            }
        } else {
            None
        }
    }

    /// `re.capture`, or `re.capture_all`, of a value by one pattern with at most one group.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            r matches Some(made) ==> (!call.nocase ==> (value_covered(*of, depth as nat + 1) && proved_in(*old(self))
                && !old(self).search ==> (one_text(*pattern) matches Some(text) ==> (mir_groups(
                text,
                call.name@ == "re.capture_all"@,
            ) is Some && (call.name@ == "re.capture"@ || call.name@ == "re.capture_all"@) ==> captures_as(
                *old(self),
                *final(self),
                made,
                *call,
                *of,
                text,
                ctx,
                depth as nat + 1,
            ))))),
            r is None ==> *final(self) == *old(self),
        decreases *of, value_measure(*of) + 1,
    )]
    fn coded_capture(
        &mut self,
        call: &Call,
        (of, pattern): (&Part, &Part),
        ctx: Ctx,
        depth: u32,
        place: ByteSpan,
    ) -> Option<Term> {
        proof_decl! { let ghost was = *self; }
        proof! { name_letters!(); }
        let every = call.name.as_str() == "re.capture_all";
        let patterns = patterns_of(pattern)?;
        // One with two readings is made before ([`Self::two_code`]).
        if patterns.len() != 1 {
            return None;
        }
        let reading = patterns[0].as_str();
        let count = groups_of(reading, every);
        // `capture` has no empty pattern.
        if reading.is_empty() || count > 1 {
            return None;
        }
        let value = self.value(of, ctx, depth + 1);
        proof_decl! { let ghost read = value; }
        let open = self.case_of_letters(reading, call.nocase);
        // Verus says nothing of `u32::from` of a `bool`.
        let group = match count {
            0 => 0,
            _ => 1,
        };
        let r = found_by(&value, reading, group, every, open, place);
        proof! {
            if value_covered(*of, depth as nat + 1) && proved_in(was) && !was.search && !call.nocase {
                if one_text(*pattern) is Some && mir_groups(one_text(*pattern)->0, every) is Some && (call.name@
                    == "re.capture"@ || call.name@ == "re.capture_all"@) {
                    let text = one_text(*pattern)->0;
                    assert(reading@ == text);
                    assert(gives_value(was, *self, read, *of, ctx, depth as nat + 1));
                    assert forall|q: Asked, w: World, s: Scope, unknown: Has|
                        #![trigger fits(*self, ctx, q, w, s), capture_coded(q, *call, meant(q, *of, depth as nat + 1, None), text, unknown)]
                        fits(*self, ctx, q, w, s) && ready(was, ctx, q, *of, depth as nat + 1) && meant(q, *of, depth as nat + 1, None) is Str
                            && (every ==> each_holds(text, meant(q, *of, depth as nat + 1, None))) implies worth(
                        w,
                        r,
                        s,
                        capture_coded(q, *call, meant(q, *of, depth as nat + 1, None), text, unknown),
                    ) by {
                        let v = meant(q, *of, depth as nat + 1, None);
                        lemma_capture_of(q, *call, v, text, unknown);
                        assert(worth(w, read, s, v));
                        assert(worth(w, r, s, capture(v, text, every, unknown)));
                    }
                }
            }
        }
        Some(r)
    }

    /// `re.replace` of a value by one pattern, with a replacement that says only what the
    /// pattern has.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            r matches Some(made) ==> (!call.nocase ==> (value_covered(*of, depth as nat + 1) && proved_in(*old(self))
                && !old(self).search ==> (one_text(*pattern) matches Some(text) ==> (string_text(*by) matches Some(new)
                ==> (mir_groups(text, true) is Some && call.name@ == "re.replace"@ ==> swaps_as(
                *old(self),
                *final(self),
                made,
                *call,
                *of,
                text,
                new,
                ctx,
                depth as nat + 1,
            )))))),
            r is None && value_covered(*of, depth as nat + 1) && proved_in(*old(self)) ==> grows(*old(self), *final(self)),
        decreases *of, value_measure(*of) + 1,
    )]
    fn coded_replace(
        &mut self,
        call: &Call,
        (of, pattern, by): (&Part, &Part, &Part),
        ctx: Ctx,
        depth: u32,
        place: ByteSpan,
    ) -> Option<Term> {
        proof_decl! { let ghost was = *self; }
        proof! {
            lemma_still(was);
            name_letters!();
        }
        let patterns = patterns_of(pattern)?;
        if patterns.len() != 1 {
            return None;
        }
        let reading = patterns[0].as_str();
        let new = string_of(by)?;
        let groups = groups_of(reading, true);
        if !is_said(&new, groups) {
            return None;
        }
        let value = self.value(of, ctx, depth + 1);
        proof_decl! { let ghost read = value; }
        let flagged = behind_flag(reading).is_some();
        let open = if flagged {
            None
        } else {
            self.case_of_letters(reading, call.nocase)
        };
        // Where the argument is written, its parentheses too.
        if call.args.len() < 2 {
            return None;
        }
        let from = call.args[1].value_at?;
        let texts = vec![unflagged_text(reading)];
        let what = self.text_of(&texts, from);
        proof_decl! { let ghost sought = what; }
        let r = swapped_by(&value, what, flagged, new.as_str(), open, place);
        proof! {
            if value_covered(*of, depth as nat + 1) && proved_in(was) && !was.search && !call.nocase {
                if one_text(*pattern) is Some && string_text(*by) is Some && mir_groups(one_text(*pattern)->0, true)
                    is Some && call.name@ == "re.replace"@ {
                    let text = one_text(*pattern)->0;
                    let said = string_text(*by)->0;
                    assert(reading@ == text && new@ == said);
                    assert(gives_value(was, *self, read, *of, ctx, depth as nat + 1));
                    assert(replaces(text, said));
                    assert forall|q: Asked, w: World, s: Scope, unknown: Has|
                        #![trigger fits(*self, ctx, q, w, s), replace_coded(q, *call, meant(q, *of, depth as nat + 1, None), text, said, unknown)]
                        fits(*self, ctx, q, w, s) && ready(was, ctx, q, *of, depth as nat + 1) && meant(q, *of, depth as nat + 1, None) is Str
                            implies worth(
                        w,
                        r,
                        s,
                        replace_coded(q, *call, meant(q, *of, depth as nat + 1, None), text, said, unknown),
                    ) by {
                        let v = meant(q, *of, depth as nat + 1, None);
                        lemma_replace_of(q, *call, v, text, said, unknown);
                        assert(worth(w, read, s, v));
                        assert(texts@[0]@ == unflagged(text).0);
                        assert(worth(w, sought, s, Has::Str(unflagged(text).0)));
                        assert(worth(w, r, s, replace(v, text, said, unknown)));
                    }
                }
            }
        }
        Some(r)
    }

    /// `arrays.length` of a path through repeated fields: the size of the innermost list,
    /// added up over each level above it. The page: the elements of all the levels of the
    /// path.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
    )]
    fn coded_length(&mut self, of: &Part, ctx: Ctx, place: ByteSpan) -> Option<Term> {
        // Of a path through one repeated field, its last: `array_code`.
        let (input, path) = self.locate(of)?;
        if !path.list {
            return None;
        }
        let mut levels = self.levels(input, &path, place, ctx)?.levels;
        let (innermost, _) = levels.pop()?;
        let mut count = Term::call("size", vec![innermost]).at(place, &[]);
        #[cfg_attr(verus_keep_ghost, verus_spec(decreases levels.len()))]
        while let Some((list, element)) = levels.pop() {
            count = Term::call("list_map", vec![list])
                .at(place, &[])
                .with("as", element.as_str())
                .with("do", count);
            count = Term::call("list_sum", vec![count]).at(place, &[]);
        }
        Some(count)
    }

    /// `arrays.min`: the first of the sorted list, as a number, and 0 where there is none.
    /// `ignore` leaves the zeros out.
    #[verus_spec(r =>
        requires
            depth < NEST,
        decreases *arg, value_measure(*arg) + 2,
    )]
    fn coded_min(
        &mut self,
        arg: &Part,
        ignore: bool,
        ctx: Ctx,
        depth: u32,
        place: ByteSpan,
    ) -> Term {
        let number = |n: i64| Term::constant(Constant::Int(n)).at(place, &[]);
        let call_of = |name: &str, args: Vec<Term>| Term::call(name, args).at(place, &[]);
        let mut of = self.listed(arg, ctx, depth);
        if ignore {
            let element = Term::element("$x").at(place, &[]);
            let keep = Predicate::test(
                element,
                crate::form::Op::Eq(None),
                vec![number(0)],
                Truth::False,
            )
            .negated()
            .at(place, &[]);
            of = call_of("list_filter", vec![of])
                .with("as", "$x")
                .with("where", keep);
        }
        let first = call_of("get", vec![call_of("list_sort", vec![of]), number(0)]);
        let first = crate::cast::number(first).at(place, &[]);
        let zero = Term::constant(Constant::Real(0.0)).at(place, &[]);
        call_of("coalesce", vec![first, zero])
    }
}

/// Whether an argument of a metrics function is a filter of the metric: its
/// name is `filter`, or it is a test.
#[verus_spec(r =>
    ensures
        r == (text_in(name) == Some("filter"@) || is_boolean(of.is)),
        forall|written: Written| written.value == Some(*of) && name_of(written) == text_in(name)
            ==> r == #[trigger] meaning_filter(written),
)]
fn is_filter(name: Option<&str>, of: &Part) -> bool {
    let named = match name {
        Some(name) => name == "filter",
        None => false,
    };
    named
        || matches!(
            of.is,
            Kind::And(_)
                | Kind::Or(_)
                | Kind::Not(_)
                | Kind::Compare(..)
                | Kind::In(..)
                | Kind::Of(..)
        )
}

/// A window's duration.
#[verus_spec(r =>
    ensures
        i64::MIN <= seconds * 1_000_000_000 <= i64::MAX ==> r.0 == seconds * 1_000_000_000,
)]
pub(super) fn duration(seconds: i64) -> Duration {
    Duration::seconds(seconds)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fill::fill;
    use crate::form::{copy, under};
    use crate::told::filled::single::{has_lists, some_has_lists};
    use crate::told::filled::{is_tidy, is_tidy_test};
    use crate::yaral::profile;

    /// How many arguments a function of arrays takes as lists (`listed::lists_of`).
    fn lists(name: &str) -> usize {
        if name == "arrays.concat" { 32 } else { 1 }
    }

    /// What the proof takes of the profile's data (`fits::rows_hold`), and that each
    /// aggregate is left to code.
    #[test]
    fn each_function_that_is_a_term_or_a_test_is_tidy() {
        let profile = profile().expect("the profile is read");
        let mut seen = 0;
        for (of, name, row) in profile.rows() {
            if of != "function" {
                continue;
            }
            match &row.lowers {
                Lowers::Term(template) => {
                    assert!(is_tidy(template), "{name}");
                    assert!(under(template.as_json(), "row").is_none(), "{name}");
                    assert!(row.absent.is_none(), "{name}");
                    let gets = name.starts_with("arrays.index_to_");
                    let lists = !takes_list(name) || has_lists(template, lists(name), gets);
                    assert!(lists, "{name}");
                }
                Lowers::Test(template) => {
                    assert!(is_tidy_test(template), "{name}");
                    let gets = name.starts_with("arrays.index_to_");
                    let lists = !takes_list(name) || some_has_lists(template, lists(name), gets);
                    assert!(lists, "{name}");
                }
                _ => continue,
            }
            seen += 1;
        }
        assert!(seen > 25, "{seen}");
        for name in AGGREGATES {
            let row = profile.row("function", name);
            assert!(
                row.is_some_and(|row| matches!(row.lowers, Lowers::Code(_))),
                "{name}"
            );
        }
    }

    /// A search's letter case changes the tests that read one alone ([`reads_case`]), which are
    /// those that the meaning folds a text for, and `re.regex`.
    #[test]
    fn a_case_changes_the_rows_that_read_one() {
        let profile = profile().expect("the profile is read");
        let case = Choice::of(Case::Simple).json();
        let mut read = Vec::new();
        for (of, name, row) in profile.rows() {
            let Lowers::Test(template) = &row.lowers else {
                continue;
            };
            if of != "function" {
                continue;
            }
            let own = template.as_json();
            let changed = format!("{:?}", put_case(copy(own), &case)) != format!("{own:?}");
            assert_eq!(reads_case(name), changed, "{name}");
            if changed {
                read.push(name);
            }
        }
        assert_eq!(read.len(), 5, "{read:?}");
    }

    /// A row is of as many arguments as it reads: one more or one fewer is another call.
    #[test]
    fn a_row_takes_the_arguments_it_reads() {
        let argument = || Given {
            term: Term::text("a"),
            test: None,
        };
        for (text, takes) in [
            (r#"{"call": "lower", "args": [{"arg": 0}]}"#, 1..=1),
            (
                r#"{"call": "concat", "args": [{"arg": 0}, {"arg": 2}]}"#,
                3..=3,
            ),
            (r#"{"run": "now"}"#, 0..=0),
            (
                r#"{"call": "concat", "args": [{"arg": 0}, {"args": 1}]}"#,
                1..=4,
            ),
        ] {
            let template = Template::read(text).expect("a template");
            for n in 0..=4 {
                assert_eq!(takes_all(&template, n), takes.contains(&n), "{text} of {n}");
                let given: Vec<Given> = (0..n).map(|_| argument()).collect();
                assert_eq!(
                    fill(&template, &given).is_some(),
                    takes.contains(&n),
                    "{text} of {n}"
                );
            }
        }
    }
}
