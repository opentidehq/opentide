//! Calls: which way a call goes, by the profile's row for its function, and
//! the functions that are made here.
//!
//! Verus: pending #5246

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
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::NEST;
use super::aggs::AGGREGATES;
#[cfg(verus_keep_ghost)]
use super::boxes::{
    box_value, lemma_box_value, lemma_grows_on, lemma_same_readable, lemma_simple_has_no_each,
    readable, readable_one, simple,
};
use super::captures::replacement;
#[cfg(verus_keep_ghost)]
use super::captures::{each_holds, mir_groups, text_or_none};
use super::captures::{found, groups_in, is_said, swapped};
#[cfg(verus_keep_ghost)]
use super::coded::{as_flagged, speaks_of, terms_of};
use super::coded::{cut_at, first_written, in_a_row, text_or_default};
#[cfg(verus_keep_ghost)]
use super::compare::single;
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
    lemma_still, ready,
};
use super::fields::Source;
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, lemma_fits_elsewhere, lemma_fits_fewer, proved_in, row_says, rows_hold,
};
#[cfg(verus_keep_ghost)]
use super::kinds::{case_taken, is_read, without_letters};
use super::kinds::{pattern_cased, put_case};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Defined, defined};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::column_value;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    argument, as_string, call_value, capture, coalesce, coded, coded_of, concat, folded, found_in,
    has_metric_argument, letter_case, literal_at, math_log, math_round, metric_argument,
    names_groups, replace, replaces, settings_written, split_text, takes, tests_text, text_or,
    time_part, trim, unix_seconds, vendor_told,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    boxed_as, boxed_as_at, calculated, called, counted, depth_limit, each_list, eaches_of,
    field_here, given, held, holds, leaf, literal_found, nested, tested, towers, value_in as meant,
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
use super::stamps::seconds_of;
#[cfg(verus_keep_ghost)]
use super::stamps::{is_stamp, stamped};
use super::times::zone_of;
use super::trims::trimmed;
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_one_again};
#[cfg(verus_keep_ghost)]
use crate::fill::{Hole, expression_gives, has, number};
use crate::form::{
    Argument, Choice, Constant, Duration, Json, Predicate, Term, Unknown, Value, Why, copy, under,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed, plainly, says, says_term};
use crate::profile::{Given, Lowers, Row, Template, asks};
use crate::texts::behind_flag;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{lemma_only_tells, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{
    elsewhere, lemma_row_plainly, lemma_row_truth, lemma_row_worth, row_truth, row_value,
    stays_worth, tidy, tidy_test,
};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_settled_gives, lemma_truth_tells, tells, true_when, worth};
use crate::words::{Case, Truth};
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
macro_rules! open_letters {
    () => {
        verus_proof_expr! {{
            reveal_strlit("yaral");
            reveal_strlit("trimmed_space");
            reveal_strlit("yaral:trimmed_space");
            reveal_strlit("round_half");
            reveal_strlit("log_domain");
            reveal_strlit("yaral:log_domain");
            reveal_strlit("bad_time");
            reveal_strlit("yaral:bad_time");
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

/// Whether a call is one of the functions of texts that [`super::coded`],
/// [`super::trims`] and [`super::captures`] make, written as they take them. For later:
/// `strings.split` by `""`, and a regular expression with two readings.
pub(super) open spec fn of_texts(part: Part, call: Call, depth: nat) -> bool {
    let (name, many) = (call.name@, call.args@.len());
    &&& !refused(call)
    &&& ((name == "strings.concat"@ || name == "strings.coalesce"@) && many > 0) || (name
        == "cast.as_string"@ && 1 <= many <= 2) || (is_trim(name) && many == 2 && depth + 1
        < depth_limit() && (children(part)[1].is matches Kind::Text(readings) && readings@.len()
        == 1)) || (name == "strings.split"@ && (many == 1 || (many == 2 && depth + 1 < depth_limit()
        && (children(part)[1].is matches Kind::Text(readings) && readings@.len() == 1
        && readings@[0]@.len() > 0)))) || of_regex(part, call, depth) || ((name == "math.round"@
        || name == "math.log"@) && many == 1) || (name == "math.round"@ && many == 2 && depth + 1
        < depth_limit() && (children(part)[1].is matches Kind::Int(places) && 0 <= places <= 15))
        || of_date(part, call, depth) || of_stamp(part, call, depth)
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
/// For later: `re.regex` with `nocase` and a pattern of the event, the functions of arrays, and those that the profile leaves to code and to the vendor.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 1nat,
{
    part.is matches Kind::Call(call) && (is_boxed(call) || (match defined(call.name@) {
        Some(Defined::Value(_)) | Some(Defined::Test(_)) => true,
        Some(Defined::Here) => of_texts(part, call, depth),
        _ => false,
    } && (call.nocase ==> matches_literal(part, call, depth)) && !takes_list_of(call.name@)
        && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> value_covered(
            #[trigger] children(part)[i],
            depth + 1,
        )))
}

/// What a call needs beside what its arguments need: a box is asked of all that the
/// meaning tells it, and a test stands in a rule, as a search's own setting may have it
/// ignore case, and so does a regular expression. `cast.as_string` is asked of a value that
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
        &&& defined(call.name@) matches Some(Defined::Test(_)) ==> !q.search
        &&& call.name@ == "cast.as_string"@ && defined(call.name@) == Some(Defined::Here)
            ==> speaks_of(values_at(q, part, depth + 1))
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
            &&& children(part).len() > 1 ==> (string_text(children(part)[1]) matches Some(zone) && (
            zone_text(zone) matches Some(by) ==> reads_zone(zone, by)))
        }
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
    Seq::new(children(part).len(), |i: int| meant(q, children(part)[i], below, None))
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
        defined(call.name@) matches Some(Defined::Test(_)) ==> !q.search,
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

/// The value of an argument that is no list, no word and no `*`.
#[verifier::spinoff_prover]
proof fn lemma_given(q: Asked, part: Part, call: Call, i: int, depth: nat)
    requires
        part.is == Kind::Call(call),
        !has_metric_argument(call),
        !takes_list_of(call.name@),
        0 <= i < call.args@.len(),
    ensures
        given(q, part, call, i, depth, None) == meant(q, children(part)[i], depth + 1, None),
{
    hide(call_value);
    hide(field_here);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    assert(!metric_argument(call, i));
    lemma_arguments(call);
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
        !takes_list_of(call.name@),
        defined(call.name@) matches Some(Defined::Test(_)) ==> !q.search,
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
        math_log(q, args)
    } else if name == "timestamp.as_unix_seconds"@ {
        unix_seconds(q, args, unknown)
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
    &&& name == "strings.split"@ ==> text_or(values, 1, seq![',']) == by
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

/// Whether what a function of a time gives of a value that is no whole number is worth the
/// vendor's answer. There is none of the others, nor where the query writes the number.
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
        None => is_dated(name) ==> argument(values, 0) is Int,
    }
}

/// Whether a text is one that the term of a function takes as its setting.
spec fn takes_setting(name: Seq<char>, by: Seq<char>, new: Seq<char>) -> bool {
    &&& name == "strings.split"@ ==> by.len() > 0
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
    } else if name == "math.log"@ {
        "yaral:log_domain"@
    } else if name == "timestamp.as_unix_seconds"@ {
        "yaral:bad_time"@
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
        of_texts(part, call, depth),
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
        other is Some == (is_dated(call.name@) && !(children(part)[0].is is Int)),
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
    hide(meant);
    hide(texts_give);
    hide(speaks_of);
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
        if is_dated(call.name@) {
            lemma_dated_takes(was, ctx, q, part, call, by, new, depth);
            if other is Some {
                lemma_box_value(q, "yaral"@, part, false);
                assert(worth(w, other->0, s, box_value(q, "yaral"@, part, false)));
            }
        } else if call.name@ == "timestamp.as_unix_seconds"@ {
            lemma_stamp_takes(was, ctx, q, part, call, by, new, depth);
        } else {
            if call.name@ == "math.round"@ && children(part).len() == 2 && children(
                part,
            )[1].is is Int {
                lemma_child_below(part, 1);
                assert(ready(was, ctx, q, children(part)[1], depth + 1));
                lemma_number_meant(q, children(part)[1], depth + 1);
            }
            lemma_text_takes(was, ctx, q, part, call, by, new, depth);
        }
        assert(other_worth(w, call.name@, other, s, args, boxed_as(q, "yaral"@, part)));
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
        #![trigger fits(is, ctx, q, w, s), worth(w, given[i].term, s, meant(q, children(part)[i], below, None))]
        fits(is, ctx, q, w, s) && 0 <= i < given.len() && ready(
            was,
            ctx,
            q,
            children(part)[i],
            below,
        ) implies worth(w, given[i].term, s, meant(q, children(part)[i], below, None)) by {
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
        #![trigger fits(is, ctx, q, w, s), worth(w, given[i].term, s, meant(q, children(part)[i], below, None))]
        fits(is, ctx, q, w, s) && 0 <= i < given.len() && ready(
            was,
            ctx,
            q,
            children(part)[i],
            below,
        ) ==> worth(w, given[i].term, s, meant(q, children(part)[i], below, None))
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
        depth < depth_limit(),
        carries(was, is, given, part, ctx, depth + 1),
        fits(is, ctx, q, w, s),
        ready(was, ctx, q, part, depth),
    ensures
        values_at(q, part, depth + 1).len() == given.len(),
        forall|i: int|
            0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                s,
                values_at(q, part, depth + 1)[i],
            ),
{
    hide(meant);
    assert forall|i: int| 0 <= i < given.len() implies plainly((#[trigger] given[i]).term.formal())
        && stays_worth(w, given[i].term, s, values_at(q, part, depth + 1)[i]) by {
        let of = children(part)[i];
        lemma_child_below(part, i);
        assert(ready(was, ctx, q, of, depth + 1));
        assert forall|here: Scope| #[trigger] elsewhere(here, s) implies worth(
            w,
            given[i].term,
            here,
            values_at(q, part, depth + 1)[i],
        ) by {
            lemma_fits_elsewhere(is, ctx, q, w, s, here);
            assert(worth(w, given[i].term, here, meant(q, of, depth + 1, None)));
        }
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
        !takes_list_of(call.name@),
        expression_gives(row, None, given, bare.formal()),
        plainly(bare.formal()) ==> plainly(r.formal()),
        dressed(r.formal(), bare.formal()),
    ensures
        gives_value(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(takes);
    assert(tidy(row) && get(row, "row"@) is None) by {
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
        lemma_row_worth(w, row, given, s, args, bare);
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
        !takes_list_of(call.name@),
        !was.search ==> expression_gives(row, None, given, bare.formal()),
        dressed(r.formal(), bare.formal()),
    ensures
        tests(was, is, r, part, ctx, depth),
{
    hide(meant);
    hide(takes);
    assert(tidy_test(row)) by {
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
        lemma_row_truth(w, row, given, s, args, bare);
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
        decreases *expr, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus does not read let chains")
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
                        return match self.text_code(expr, call, ctx, depth) {
                            Some(r) => r,
                            None => self.call_elsewhere(expr, call, row, ctx, depth),
                        };
                    }
                    Lowers::Box(_) => {
                        return self.call_elsewhere(expr, call, row, ctx, depth);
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
        decreases *expr, 6nat,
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
            covered(*expr, depth as nat) && simple(*expr) && !is_boxed(*call) && proved_in(*old(self)) && defined(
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
            let ghost all = covered(*expr, depth as nat) && simple(*expr) && !is_boxed(*call) && proved_in(was)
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
        // another value gives, which is the box of the call.
        let other = if of_time(name) && !matches!(args[0].1.is, Kind::Int(_)) {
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
        } else if name == "math.log" {
            "log_domain"
        } else if name == "timestamp.as_unix_seconds" {
            "bad_time"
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
        let open = if behind_flag(&by).is_none() && pattern_cased(&by) {
            self.case_of(false, None)
        } else {
            None
        };
        let made = made_term(
            name,
            &given,
            &literal,
            (&by, &new),
            (&why, &digits),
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

    /// The test of a filled row with the letter case that it goes by: of a rule's,
    /// which has no `nocase`, the row's own.
    #[verus_spec(r =>
        ensures
            !call.nocase && !self.search ==> r == filled,
    )]
    fn cased_test(&self, filled: Json, call: &Call) -> Json {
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
    /// of arrays has whole lists, of which nothing is claimed yet.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof speaks of the whole part")
    )]
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Call(of) && of == *call,
        ensures
            covered(*expr, depth as nat) && !is_boxed(*call) && proved_in(*old(self)) ==> grows(
                *old(self),
                *final(self),
            ) && carries(*old(self), *final(self), r@, *expr, ctx, depth as nat + 1),
        decreases *expr, 3nat,
    )]
    fn givens(&mut self, expr: &Part, call: &Call, ctx: Ctx, depth: u32) -> Vec<Given> {
        let name = call.name.as_str();
        if takes_list(name) {
            return self.lists_given(call, ctx, depth);
        }
        let args = arguments(call);
        let mut out: Vec<Given> = Vec::new();
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost of = children(*expr);
            let ghost all = covered(*expr, depth as nat) && !is_boxed(*call) && proved_in(was);
        }
        proof! { lemma_still(was); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                below == depth as nat + 1,
                expr.is matches Kind::Call(of) && of == *call,
                of == children(*expr),
                args@.len() == of.len(),
                forall|k: int| 0 <= k < args@.len() ==> *(#[trigger] args@[k]).1 == of[k],
                i <= args@.len(),
                out@.len() == i,
                all ==> covered(*expr, depth as nat) && !is_boxed(*call) && proved_in(was) && grows(
                    was,
                    *self,
                ),
                all ==> forall|k: int|
                    0 <= k < out@.len() ==> plainly((#[trigger] out@[k]).term.formal()),
                all ==> forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), worth(w, out@[k].term, s, meant(q, of[k], below, None))]
                    fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && ready(
                        was,
                        ctx,
                        q,
                        of[k],
                        below,
                    ) ==> worth(w, out@[k].term, s, meant(q, of[k], below, None)),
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
            let term = self.value(args[i].1, ctx, depth + 1);
            proof_decl! { let ghost one = term; }
            out.push(Given { term, test: None });
            proof! {
                if all {
                    lemma_grows_on(was, before, *self);
                    assert forall|q: Asked, w: World, s: Scope, k: int|
                        #![trigger fits(*self, ctx, q, w, s), worth(w, out@[k].term, s, meant(q, of[k], below, None))]
                        fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && ready(
                            was,
                            ctx,
                            q,
                            of[k],
                            below,
                        ) implies worth(w, out@[k].term, s, meant(q, of[k], below, None)) by {
                        if k == i {
                            lemma_same_ready(was, before, ctx, q, of[k], below);
                            assert(worth(w, one, s, meant(q, of[k], below, None)));
                        } else {
                            assert(out@[k] == had[k]);
                            lemma_fits_fewer(before, *self, ctx, q, w, s);
                            assert(worth(w, had[k].term, s, meant(q, of[k], below, None)));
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

/// The term of a function of texts or of a time. `open` is the letter case that a search leaves open.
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
    whys: (&Unknown, &Unknown),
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
        let r = seconds_of(given, setting.0, whys.0);
        proof! {
            name_letters!();
            if whys.0.name() == open_of(name@) {
                assert forall|
                    q: Asked,
                    w: World,
                    at: Scope,
                    values: Seq<Has>,
                    unknown: Has,
                |
                    #![trigger all_worth(w, terms_of(given@), at, values), texts_give(q, name@, values, unknown)]
                    q.env == w.env && all_worth(w, terms_of(given@), at, values) && takes_these(name@, values, setting.0@, setting.1@) implies worth(w, r, at, texts_give(q, name@, values, unknown)) by {
                    assert(texts_give(q, name@, values, unknown) == unix_seconds(q, values, unknown));
                }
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
        !is_dated(name@) && name@ != "timestamp.as_unix_seconds"@,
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
    whys: (&Unknown, &Unknown),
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
        cut_at(given, literal, by)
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
    } else if name == "math.log" {
        logarithm(given, why)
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
// unproved(pending #5246)
#[verus_verify(external_body)]
fn groups_of(pattern: &str, every: bool) -> usize {
    groups_in(pattern, every).unwrap_or_else(|| groups(pattern))
}

/// The delimiter of `strings.split`: "The default delimiter is a comma". There is none
/// where it is `""`, or no literal with one reading.
#[verus_spec(r =>
    ensures
        r matches Some(by) ==> by@.len() > 0 && (args@.len() == 1 && by@ == seq![','] || (args@.len()
            == 2 && (args@[1].1.is matches Kind::Text(readings) && readings@.len() == 1 && readings@[0]@
            == by@))),
        args@.len() == 1 ==> r is Some,
        args@.len() == 2 && (args@[1].1.is matches Kind::Text(readings) && readings@.len() == 1
            && readings@[0]@.len() > 0) ==> r is Some,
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
    let by = string_of(args[1].1)?;
    if by.is_empty() { None } else { Some(by) }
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

/// [`put_case`] of a case.
// unproved(pending #5246)
#[verus_verify(external_body)]
fn put_case_of(filled: Json, case: Choice<Case>) -> Json {
    put_case(filled, &case.json())
}

verus! {

/// A box is asked of what it was in a lowering that has grown.
proof fn lemma_same_readable_part(was: Lowering, is: Lowering, ctx: Ctx, part: Part)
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
    /// A call of a function that only the vendor answers, or that is not one expression
    /// with holes.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn call_elsewhere(
        &mut self,
        expr: &Part,
        call: &Call,
        row: &Row,
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let name = call.name.as_str();
        let at = expr.at;
        if AGGREGATES.contains(&name) && !names_arguments(call) {
            return self.aggregate(expr, name, call, depth);
        }
        let made = match &row.lowers {
            _ if call.nocase => None,
            Lowers::Box(signature) => {
                let args = self.box_arguments(call, ctx, depth);
                Some(Term::boxed(signature.of(name, args)))
            }
            _ if metric_arguments(call) => None,
            _ => self.coded(expr, name, call, ctx, depth),
        };
        match made {
            Some(term) => term.at(self.session.place(at), self.session.via()),
            None => self.boxed_call(expr, Why::Unsupported, ctx),
        }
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
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                    fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                        implies meant(q, *expr, depth as nat, None) is Bool && true_when(w, r, s, meant(q, *expr, depth as nat, None) == Has::Bool(true)) by {
                    assert(call_ready(was, ctx, q, *expr, depth as nat));
                    let below = depth as nat + 1;
                    let v = values_at(q, *expr, below)[0];
                    let pattern = patterns@[0]@;
                    assert(ready(was, ctx, q, *of, below));
                    assert(ready(was, ctx, q, children(*expr)[1], below));
                    assert(worth(w, read, s, v));
                    lemma_regex_meant(q, *expr, *call, pattern, depth as nat);
                    let asked = letter_case(q, true);
                    let by = if without_letters(pattern) { Case::Exact } else { asked };
                    assert(is_read(letters) ==> case_taken(letters, w.env) == by);
                    assert(literal_found(pattern, v, by) == literal_found(pattern, v, asked));
                    assert(true_when(w, bare, s, literal_found(pattern, v, by) != false));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, literal_found(pattern, v, asked)) by {
                        lemma_dressed(r.formal(), bare.formal(), p);
                    }
                }
            }
        }
        Some(r)
    }

    /// The arguments of a function of arrays as terms. Both sides of `arrays.concat` are
    /// lists; of the others only the first.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn lists_given(&mut self, call: &Call, ctx: Ctx, depth: u32) -> Vec<Given> {
        arguments(call)
            .iter()
            .enumerate()
            .map(|(n, (_, arg))| {
                let term = if n == 0 || call.name == "arrays.concat" {
                    self.listed(arg, ctx, depth)
                } else {
                    self.value(arg, ctx, depth + 1)
                };
                Given { term, test: None }
            })
            .collect()
    }
}

impl Lowering<'_, '_> {
    /// A list argument: a repeated field as one value.
    // unproved(pending #5246)
    fn listed(&mut self, arg: &Part, ctx: Ctx, depth: u32) -> Term {
        if matches!(arg.is, Kind::Field(_)) {
            if let Some(values) = self.values_below(arg, ctx) {
                return values;
            }
            self.field(arg, ctx, true)
        } else {
            self.value(arg, ctx, depth + 1)
        }
    }

    /// The whole list of a field below a repeated one, without unnesting.
    // unproved(pending #5246)
    fn values_below(&mut self, arg: &Part, ctx: Ctx) -> Option<Term> {
        if ctx == Ctx::Grouped {
            return None;
        }
        let (input, path) = self.locate(arg)?;
        let place = self.session.place(arg.at);
        let one = self.inputs.get_mut(input)?;
        // A column of a stage or a table is no list of an event.
        if matches!(one.source, Source::Stage(_) | Source::Table(_)) {
            return None;
        }
        let column = one.values_below(self.profile, &path, place)?;
        Some(
            self.named(input, &column, ctx)
                .at(place, self.session.via()),
        )
    }

    /// The arguments of a function that only the vendor answers, each told as
    /// the meaning says (`vendor_told`): the list of its name, where it has
    /// one, and its value. A word is its own text, and `*` a list of nothing.
    // unproved(pending #5246)
    fn box_arguments(&mut self, call: &Call, ctx: Ctx, depth: u32) -> Vec<Argument> {
        call.args
            .iter()
            .map(|argument| {
                let place = self.session.place(argument.at);
                let value = match &argument.value {
                    None => Term::call("list", Vec::new()).at(place, self.session.via()),
                    Some(of) if is_filter(argument.name.as_deref(), of) => {
                        self.filter_told(of, ctx)
                    }
                    Some(Part {
                        is: Kind::Word(word),
                        at,
                        ..
                    }) => Term::text(word).at(self.session.place(*at), self.session.via()),
                    Some(of) => self.value(of, ctx, depth + 1),
                };
                let mut told = Vec::new();
                if let Some(name) = &argument.name {
                    told.push(Term::text(name).at(place, self.session.via()));
                }
                told.push(value);
                Argument::Of(Term::call("list", told).at(place, self.session.via()))
            })
            .collect()
    }

    /// What a metrics function is told of a filter: what the filter reads, and
    /// its text, which are what a box of it is asked of. It tests each value of
    /// the metric, so whether it holds of this event is not told.
    // unproved(pending #5246)
    fn filter_told(&mut self, of: &Part, ctx: Ctx) -> Term {
        let boxed = self.boxed_deep(of, ctx);
        let told = match under(boxed.draft(), "args").map(|args| &args.kind) {
            Some(opentide_mir::Kind::List(args)) => {
                args.iter().map(|arg| Term::from_json(copy(arg))).collect()
            }
            _ => Vec::new(),
        };
        Term::call("list", told).at(self.session.place(of.at), self.session.via())
    }

    /// A call that the meaning has no value for: the box of the part, named
    /// `yaral`, which is told what the part reads and then its text.
    pub(super) fn boxed_call(&mut self, expr: &Part, why: Why, ctx: Ctx) -> Term {
        self.boxed_term(expr, "yaral", why, ctx)
    }

    /// The functions that are not one expression with holes.
    // unproved(pending #5246)
    #[expect(clippy::too_many_lines, reason = "one arm for each function")]
    fn coded(
        &mut self,
        expr: &Part,
        name: &str,
        call: &Call,
        ctx: Ctx,
        depth: u32,
    ) -> Option<Term> {
        let args = arguments(call);
        let at = expr.at;
        let place = self.session.place(at);
        let text = |t: &str| Term::text(t).at(place, &[]);
        let number = |n: i64| Term::constant(Constant::Int(n)).at(place, &[]);
        let call_of = |name: &str, args: Vec<Term>| Term::call(name, args).at(place, &[]);
        Some(match name {
            "re.capture" | "re.capture_all" => {
                let [(_, of), (_, pattern)] = args.as_slice() else {
                    return None;
                };
                let patterns = patterns_of(pattern)?;
                // `capture` has no empty pattern.
                if patterns
                    .iter()
                    .any(|p| p.is_empty() || groups_of(p, name == "re.capture_all") > 1)
                {
                    return None;
                }
                let of = self.value(of, ctx, depth + 1);
                let mut made: Vec<Term> = patterns
                    .iter()
                    .map(|pattern| {
                        let count = groups_of(pattern, name == "re.capture_all");
                        let (pattern, case) = self.case_of_pattern(pattern, call.nocase);
                        let found = call_of("capture", vec![of.again()])
                            .with("pattern", pattern)
                            .with("dialect", "re2")
                            .with("case", case)
                            .with("group", u32::try_from(count).unwrap_or(0))
                            .with("no_match", "empty");
                        if name == "re.capture_all" {
                            found.with("all", true)
                        } else {
                            found
                        }
                    })
                    .collect();
                let last = made.pop()?;
                match made.pop() {
                    Some(first) => Term::open(&self.profile.unknown("string_escape"), first, last),
                    None => last,
                }
            }
            "re.replace" => {
                let [(_, of), (_, pattern), (_, with)] = args.as_slice() else {
                    return None;
                };
                let patterns = patterns_of(pattern)?;
                let with = string_of(with)?;
                if !patterns.iter().all(|p| is_said(&with, groups_of(p, true))) {
                    return None;
                }
                let with = replacement(&with);
                let of = self.value(of, ctx, depth + 1);
                let nocase = call.nocase;
                let (_, case) = self.case_of_pattern(patterns.first()?, nocase);
                let texts: Vec<String> = patterns
                    .iter()
                    .map(|p| self.case_of_pattern(p, nocase).0.to_owned())
                    .collect();
                // Where the argument is written, its parentheses too.
                let pattern = self.text_of(&texts, call.args.get(1)?.value_at?);
                call_of("replace", vec![of, pattern, text(&with)])
                    .with("dialect", "re2")
                    .with("case", case)
            }
            "group" => {
                let mut of = None;
                let mut paths = Vec::new();
                for (named, arg) in &args {
                    let (input, path) = self.locate(arg)?;
                    if named.is_some() || *of.get_or_insert(input) != input {
                        return None;
                    }
                    paths.push(path);
                }
                let input = of.filter(|_| self.search && ctx != Ctx::Grouped)?;
                let read = self
                    .inputs
                    .get(input)
                    .is_some_and(|i| matches!(i.source, Source::Events | Source::Detections));
                if !read {
                    return None;
                }
                let column = self.inputs[input].gathered(self.profile, &paths, place);
                self.named(input, &column, ctx)
            }
            "arrays.length" => {
                let [(_, of)] = args.as_slice() else {
                    return None;
                };
                // The page: the elements of all the levels of the path.
                let levels = self
                    .locate(of)
                    .filter(|(_, path)| path.list)
                    .and_then(|(input, path)| self.levels(input, &path, place, ctx))
                    .map(|made| made.levels);
                let Some(mut levels) = levels else {
                    let of = self.listed(of, ctx, depth);
                    return Some(call_of(
                        "coalesce",
                        vec![call_of("size", vec![of]), number(0)],
                    ));
                };
                let mut count = call_of("size", vec![levels.pop()?.0]);
                while let Some((list, element)) = levels.pop() {
                    count = call_of("list_map", vec![list])
                        .with("as", element.as_str())
                        .with("do", count);
                    count = call_of("list_sum", vec![count]);
                }
                count
            }
            // By `""`: each character.
            "strings.split" => {
                let [(_, of), (_, delimiter)] = args.as_slice() else {
                    return None;
                };
                if !string_of(delimiter)?.is_empty() {
                    return None;
                }
                let of = self.value(of, ctx, depth + 1);
                call_of("capture", vec![of])
                    .with("pattern", "(?s).")
                    .with("dialect", "re2")
                    .with("case", "exact")
                    .with("group", 0u32)
                    .with("all", true)
                    .with("no_match", "empty")
            }
            "arrays.join_string" => {
                let (of, delimiter) = match args.as_slice() {
                    [(_, of)] => (of, None),
                    [(_, of), (_, d)] => (of, Some(d)),
                    _ => return None,
                };
                let of = self.listed(of, ctx, depth);
                let delimiter = match delimiter {
                    Some(d) => self.value(d, ctx, depth + 1),
                    None => text(""),
                };
                call_of("join", vec![of, delimiter])
            }
            "arrays.min" => {
                let (of, ignore) = match args.as_slice() {
                    [(_, of)] => (of, false),
                    [(_, of), (_, flag)] => {
                        if !is_literal(flag) {
                            return None;
                        }
                        (of, flag.is == Kind::Bool(true))
                    }
                    _ => return None,
                };
                let mut of = self.listed(of, ctx, depth);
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
                call_of("coalesce", vec![first, number(0)])
            }
            _ => return None,
        })
    }
}

/// Whether an argument of a metrics function is a filter of the metric: its
/// name is `filter`, or it is a test.
// unproved(pending #5246)
fn is_filter(name: Option<&str>, of: &Part) -> bool {
    name == Some("filter")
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
pub(super) fn duration(seconds: i64) -> Duration {
    Duration::seconds(seconds)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fill::fill;
    use crate::told::filled::{is_tidy, is_tidy_test};
    use crate::yaral::profile;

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
                }
                Lowers::Test(template) => assert!(is_tidy_test(template), "{name}"),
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
