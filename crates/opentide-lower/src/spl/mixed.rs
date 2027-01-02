//! The order of `sort` by a field that may be a text, of `dedup sortby` by one, and of the rows of
//! `chart` by one field.
//!
//! Splunk compares two such values by rules that go in a circle among some: `10 a` is after 10 and
//! before `10.0`, and 10 and `10.0` are tied; 10.2.0.1 is before the address 10.10.0.1, and 10.15 is
//! between 10.10.0.1 and 10.2.0.1. No list of keys gives such an order, and what Splunk's own sort
//! makes of such rows goes by where they stood before. So the keys here ([`natural`]) are those of
//! texts that go together. Where a column has two [`kind`]s that do not ([`mixes`]), the order of its
//! rows is a box's answer: not known.
//!
//! Left out, and told by nothing: a number that a double has as another (`0.1e309`, `5e-400`).
//!
//! What is proved: `sort` by such fields where it keeps a number of rows ([`sorted`]), of the columns
//! whose texts go together ([`mixed_told`](super::mixed_told)). Of `sort 0`, of `num()`, `str()` and
//! `ip()`, and of `dedup` and `chart`, nothing is promised.
//!
//! Measured on Splunk 10.6.1, of each two of 40 texts and of some 34,000 pairs more, both ways. The
//! columns in `tests/cases/spl.json` are of those.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expression::finds::one_found;
use super::expression::lines::in_lines;
#[cfg(verus_keep_ghost)]
use super::expression::texted::lemma_read;
use super::expression::{is, matches};
use super::headed::{count_of, limit_of, limited};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::octets;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{hex_value, is_hex, sort_number};
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{
    digit_table, hex_digits_of, lemma_char_worth, lemma_hex_value, lemma_place, lemma_plain_read,
    lemma_signed, lemma_sorting, lemma_substring_read, lemma_weights, place_value, place_worth,
    plain_function, pow16, sorting_worth,
};
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{lemma_constant_text, lemma_number_part};
#[cfg(verus_keep_ghost)]
use super::mixed_keys::{
    HALF, known_at, lemma_address_small, lemma_half_added, lemma_not_known, natural_worth,
    size_worth,
};
#[cfg(verus_keep_ghost)]
use super::mixed_kinds::{
    are_kinds, circle_holds, has_word, kind_value, lemma_absent_of, lemma_added_worth,
    lemma_all_of, lemma_any_of, lemma_before_text, lemma_circles, lemma_kind_among,
    lemma_kind_patterns, lemma_missing_found, lemma_not_huge, lemma_not_long, lemma_place_patterns,
    lemma_present_of, lemma_size_test, lemma_start_sized, lemma_words_test, signed_name, some_kind,
    started_name,
};
#[cfg(verus_keep_ghost)]
use super::mixed_said::lemma_chosen;
#[cfg(verus_keep_ghost)]
use super::mixed_said::{
    address_worth, lemma_address, lemma_part_gives, lemma_part_read, part_call, part_value,
    sortable,
};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{
    double_of, lemma_address_found, lemma_address_part, lemma_digits_cast, lemma_one_text_found,
};
#[cfg(verus_keep_ghost)]
use super::mixed_typed::{counted_number, infinite, num_worth};
#[cfg(verus_keep_ghost)]
use super::stages::NUMBER;
#[cfg(verus_keep_ghost)]
use super::text_kinds::{circles, goes_on as goes_on_by, spelled};
#[cfg(verus_keep_ghost)]
use super::text_shapes::in_double;
#[cfg(verus_keep_ghost)]
use super::text_shapes::negative;
#[cfg(verus_keep_ghost)]
use super::text_shapes::rest;
#[cfg(verus_keep_ghost)]
use super::text_shapes::{
    all_digits, alone, decimal_start, found_by, huge, is_long as is_long_of, marked, plain,
};
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::between;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::unsigned;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, texts};

#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::expression::lines::lines;
#[cfg(verus_keep_ghost)]
use super::filled_all::window_fields;
#[cfg(verus_keep_ghost)]
use super::firsts::keeps;
#[cfg(verus_keep_ghost)]
use super::flows::{cols_of, lemma_goes_on_itself};
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_maps, maps, no_names, sets};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{sign_before, sort_keys as sort_keys_said};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, place_of};
#[cfg(verus_keep_ghost)]
use super::mixed_flows::{kinds_at, text_at};
#[cfg(verus_keep_ghost)]
use super::mixed_gathered::{is_gathering, kind_held, kinds_held, lemma_gathering, text_held};
#[cfg(verus_keep_ghost)]
use super::mixed_order::{looked, start};
#[cfg(verus_keep_ghost)]
use super::mixed_run::{all_said, lemma_look_count, look_fields, reads_kept};
#[cfg(verus_keep_ghost)]
use super::mixed_stage::{
    gives_kind, is_through, lemma_gives_kinds, lemma_next_key, lemma_some_start, look_fits,
    look_worth, named_said, says_text, sorted_through, text_kept, text_set,
};
#[cfg(verus_keep_ghost)]
use super::mixed_told::{
    is_auto, lemma_some_looked, lemma_texts_first, lemma_told_keys_any, told_any_sort,
};
use super::pins::pin_all;
#[cfg(verus_keep_ghost)]
use super::pins::pins;
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Dedup, Sort, SortKey, Stage};
use super::search::any_order;
use super::sorted::MOST_SORTED;
#[cfg(verus_keep_ghost)]
use super::sorted::told_sort;
#[cfg(verus_keep_ghost)]
use super::staged::stage_said;
use super::stages::numbered;
#[cfg(verus_keep_ghost)]
use super::stopped::{
    carries, lemma_carries_first, lemma_carries_placed, lemma_carries_rests, lemma_node_rests,
    lemma_rests_over, lemma_rests_through, rests,
};
use super::table::read_column;
use super::table::{Kind, Running, Table, number, own, whole};
#[cfg(verus_keep_ghost)]
use super::table::{keys_of, runs_by};
use super::{Lowering, Made, Why};
#[cfg(verus_keep_ghost)]
use crate::called::bare;
use crate::called::{in_ascii_case, plain_call};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_arguments_give, lemma_calls};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Argument, Boxed, Constant, Frame, Keys, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen, Order as By, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, says_term};
use crate::profile::Profile;
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use crate::words::Kind as Cast;
use crate::words::{
    Case, Depends, Dialect, MissingKey as Lacking, OnFailure, Repeats, TextUnit, Truth,
};
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one};

/// A text that is a number and nothing else.
#[verus_verify]
pub(in crate::spl) const ALONE: &str =
    r"^[\t-\r ]*[+-]?(?:0[xX][0-9a-fA-F]+|(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)\z";

/// A hexadecimal number at the start of a text: its sign and its digits.
#[verus_verify]
pub(in crate::spl) const HEX: &str = r"^[\t-\r ]*([+-]?)0[xX]([0-9a-fA-F]+)";

/// An address: four numbers, of any size (a version such as 10.0.19041.1 is one to Splunk).
#[verus_verify]
pub(in crate::spl) const ADDRESS: &str = r"^(\d+)\.(\d+)\.(\d+)\.(\d+)\z";

/// An address as `sort ip(…)` takes one: of four numbers or of six, each with a plus or none, and
/// blanks before the first. Splunk 10.6.1: one of five, seven or eight is a text to it.
#[verus_verify]
const ADDRESS_OF_IP: &str =
    r"^[\t-\r ]*\+?(\d+)\.\+?(\d+)\.\+?(\d+)\.\+?(\d+)(?:\.\+?(\d+)\.\+?(\d+))?\z";

/// A whole number as it is mostly written, or no text at all: they go together with every other.
#[verus_verify]
pub(in crate::spl) const PLAIN: &str = r"^(?:0|-?[1-9]\d*)?\z";

/// A hexadecimal number of 14 digits or more, with its sign: from 2^52.
#[verus_verify]
pub(in crate::spl) const LONG_HEX: &str = r"^[\t-\r ]*[+-]?0[xX]0*[1-9a-fA-F][0-9a-fA-F]{13}";

/// The least whole number beside which another is the same double: 2^53.
#[verus_verify]
pub(super) const LEAST_LONG: i64 = 0x20_0000_0000_0000;

/// Digits and nothing else.
#[verus_verify]
pub(in crate::spl) const DIGITS: &str = r"^\d+\z";

/// The start of an address whose first number has a zero before it.
#[verus_verify]
pub(in crate::spl) const PADDED: &str = r"^0\d";

/// What a number that is less than 0 starts with.
#[verus_verify]
pub(in crate::spl) const NEGATIVE: &str = r"^[\t-\r ]*-(?:0*(?:\.0*)?[1-9]|0[xX]0*[1-9a-fA-F])";

/// A number that is too large for a double, which Splunk has as infinite: `1e400`, and a hash that
/// starts with `7e8901`.
#[verus_verify]
pub(in crate::spl) const HUGE: &str = r"^[\t-\r ]*\+?(?:0*[1-9]\d*\.?\d*|0*\.0*[1-9]\d*)[eE]\+?0*(?:309|3[1-9]\d|[4-9]\d\d|[1-9]\d{3,})";

/// A text that starts as the word for an infinite number, which `num()` reads as one.
#[verus_verify]
pub(in crate::spl) const INFINITE: &str = r"^[iI][nN][fF]";

/// Another spelling of it.
#[verus_verify]
pub(in crate::spl) const MISSPELLED: &str =
    r"^(?!(?:inf|INF|Inf|Infinity|INFINITY)\z)[iI][nN][fF](?:[iI][nN][iI][tT][yY])?\z";

/// The start of a number that a text without one may stand beside: a blank, a plus or a point, and a
/// zero with a minus.
#[verus_verify]
pub(in crate::spl) const SIGNED: &str = r"^(?:[\t-\r +.]|-(?:\.|0+(?:\z|[^0-9xX.]|\.0*(?:\z|[^0-9]))|00+[xX]|0[xX]0*(?:\z|[^0-9a-fA-F])))";

/// A number that is not read here: hexadecimal with a point or a power (`0x1p3` is 8), infinite or none
/// with a sign or a blank before it (`-info`, `+nan`), and one too large below 0.
#[verus_verify]
pub(in crate::spl) const UNREAD: &str = r"^(?:[\t-\r ]*[+-]?0[xX](?:[0-9a-fA-F]+(?:\.|[pP][+-]?\d)|\.[0-9a-fA-F])|(?:[\t-\r ]+[+-]?|[+-])(?:[iI][nN][fF]|[nN][aA][nN])|[\t-\r ]*-(?:0*[1-9]\d*\.?\d*|0*\.0*[1-9]\d*)[eE]\+?0*(?:309|3[1-9]\d|[4-9]\d\d|[1-9]\d{3,}))";

/// A part of a text that a pattern finds.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            ==> worth(w, r, at, part_value(pattern@, group as nat, v)),
)]
fn part(of: &Term, pattern: &str, group: u32) -> Term {
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let r = part_of(copy, pattern, group);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            implies worth(w, r, at, part_value(pattern@, group as nat, v)) by {
            assert(worth(w, own, at, v));
        }
    }
    r
}

/// The same of a term that is read once.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && (v is Str || v is Missing)
            ==> worth(w, r, at, part_value(pattern@, group as nat, v)),
)]
pub(super) fn part_of(of: Term, pattern: &str, group: u32) -> Term {
    proof_decl! { let ghost own = of; }
    let args = vec![of];
    proof! { assert(args@ =~= seq![own]); }
    let first = Term::call("capture", args);
    proof_decl! { let ghost t0 = first; }
    let with_pattern = first.with("pattern", pattern);
    proof_decl! { let ghost t1 = with_pattern; }
    let with_dialect = with_pattern.with("dialect", Dialect::Pcre);
    proof_decl! { let ghost t2 = with_dialect; }
    let with_case = with_dialect.with("case", Case::Exact);
    proof_decl! { let ghost t3 = with_case; }
    let r = with_case.with("group", group);
    proof! {
        letters!["call" "args" "lists" "field" "const" "row" "pattern" "dialect" "case" "group" "all" "flags" "no_match" "max"];
        lemma_calls("capture"@, each(seq![own]));
        lemma_part_read(r.formal(), pattern@, group);
        lemma_read(r.formal(), "capture"@, each(seq![own]), false, part_call(pattern@, group as nat));
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && (v is Str || v is Missing)
            implies worth(w, r, at, part_value(pattern@, group as nat, v)) by {
            let u = part_value(pattern@, group as nat, v);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, u) by {
                lemma_arguments_give(w, seq![own], x->Call_1, at, seq![v]);
                lemma_part_gives(w, at, x, pattern@, group as nat, v);
            }
        }
    }
    r
}

/// A call of a function that is written without options.
#[verus_spec(r =>
    requires
        plain_function(name@) is Some,
    ensures
        plainly(r.formal()),
        made_call(r, plain_function(name@)->0, args@),
)]
fn called(name: &str, args: Vec<Term>) -> Term {
    proof_decl! { let ghost given = args@; }
    let r = Term::call(name, args);
    proof! {
        lemma_plain_read(r.formal(), name@, each(given));
    }
    r
}

/// The character at a place of a text.
#[verus_spec(r =>
    requires
        0 <= place < 64,
    ensures
        forall|w: World, at: Scope, s: Text| #[trigger] worth(w, *of, at, Value::Str(s))
            ==> worth(w, r, at, Value::Str(between(s, TextUnit::Char, place as int, place + 1))),
)]
fn char_at(of: &Term, place: i64) -> Term {
    let (copy, from, one) = (of.again(), whole(place), whole(1));
    proof_decl! { let ghost given = seq![copy, from, one]; }
    let args = vec![copy, from, one];
    proof! { assert(args@ =~= given); }
    let first = Term::call("substring", args);
    proof_decl! { let ghost before = first; }
    let r = first.with("unit", TextUnit::Char);
    proof! {
        lemma_substring_read(before, r, given);
        assert forall|w: World, at: Scope, s: Text| #[trigger] worth(w, *of, at, Value::Str(s))
            implies worth(w, r, at, Value::Str(between(s, TextUnit::Char, place as int, place + 1))) by {
            assert(worth(w, given[0], at, Value::Str(s)));
            lemma_char_worth(w, at, r, given, s, place as int);
        }
    }
    r
}

/// What the digit at a place of the turned digits adds to the number.
#[verus_spec(r =>
    requires
        0 <= place < 14,
        weight == pow16(place as nat),
    ensures
        place_worth(r, *digits, place as int),
)]
fn hex_place(digits: &Term, place: i64, weight: i64) -> Term {
    // Before the first digit there is none.
    let table = Term::text("0123456789abcdef");
    proof_decl! { let ghost table_term = table; }
    let character = char_at(digits, place);
    proof_decl! { let ghost character_term = character; }
    let args = vec![table, character];
    proof_decl! { let ghost places = args@; }
    proof! {
        reveal_strlit("index_of");
        reveal_strlit("coalesce");
        reveal_strlit("multiply");
        reveal_strlit("list_sum");
        reveal_strlit("reverse");
    }
    let digit = called("index_of", args);
    proof_decl! { let ghost found = digit; }
    let args = vec![digit, whole(0)];
    proof_decl! { let ghost counted = args@; }
    let digit = called("coalesce", args);
    proof_decl! { let ghost counts = digit; }
    let args = vec![digit, whole(weight)];
    proof_decl! { let ghost weighed = args@; }
    let r = called("multiply", args);
    proof! {
        assert(places =~= seq![table_term, character_term]);
        assert(counted[0] == found && counted.len() == 2);
        assert(weighed[0] == counts && weighed.len() == 2);
        assert forall|w: World, at: Scope, s: Text| #[trigger] worth(w, *digits, at, Value::Str(s))
            implies worth(w, r, at, Value::Int(place_value(s, place as int))) by {
            assert(worth(w, character_term, at, Value::Str(between(s, TextUnit::Char, place as int, place + 1))));
            lemma_place(w, at, table_term, places, found, counted, counts, weighed, r, s, place as int, weight as int);
        }
    }
    r
}

/// The number that hexadecimal digits write, the digits taken from the last: the first `14` of
/// them are all of a number that a double holds.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            && is_hex(unsigned(rest(t))) ==> worth(w, r, at, Value::Int(hex_value(hex_digits_of(t)) as int)),
)]
fn hex_number(of: &Term) -> Term {
    let digits = part(of, HEX, 2);
    proof_decl! { let ghost held = digits; }
    let lower = in_ascii_case(digits, false);
    proof_decl! { let ghost lowered = lower; }
    proof! { reveal_strlit("reverse"); reveal_strlit("list_sum"); reveal_strlit("multiply"); reveal_strlit("list"); }
    let args = vec![lower];
    proof_decl! { let ghost turn = args@; }
    let digits = called("reverse", args);
    let mut places = Vec::new();
    let (mut place, mut weight) = (0_i64, 1_i64);
    proof! { assert(pow16(0) == 1); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= place <= 14,
            weight == pow16(place as nat),
            places@.len() == place,
            forall|i: int| 0 <= i < place ==> place_worth(#[trigger] places@[i], digits, i),
        decreases 14 - place,
    ))]
    while place < 14 {
        proof! { lemma_weights(place as nat); }
        places.push(hex_place(&digits, place, weight));
        proof! { assert(pow16((place + 1) as nat) == 16 * pow16(place as nat)); }
        place += 1;
        weight *= 16;
    }
    proof_decl! { let ghost given = places@; }
    proof! { assert(bare("list"@) == Some(means::Function::List)) by { reveal_strlit("split"); reveal_strlit("join"); reveal_strlit("size"); } }
    let listed = plain_call("list", places);
    proof_decl! { let ghost all = listed; }
    let args = vec![listed];
    proof_decl! { let ghost summed = args@; }
    let r = called("list_sum", args);
    proof! {
        assert(turn =~= seq![lowered]);
        assert(summed =~= seq![all]);
        lemma_hex_value(*of, held, lowered, turn, digits, given, all, summed, r);
    }
    r
}

/// That number with the sign before it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            && is_hex(unsigned(rest(t))) ==> worth(w, r, at, (sort_number(t)->0).0),
)]
fn signed_hex(of: &Term) -> Term {
    let value = hex_number(of);
    proof_decl! { let ghost size = value; }
    let sign = part(of, HEX, 1);
    proof_decl! { let ghost held = sign; }
    let dash = Term::text("-");
    proof_decl! { let ghost given = dash; }
    let asked = is(sign, Op::Eq(None), dash);
    proof_decl! { let ghost before = asked; }
    let minus = asked.with("case", Case::Exact);
    proof_decl! { let ghost test = minus; }
    let (one, again) = (whole(-1), value.again());
    proof_decl! { let ghost both = seq![one, again]; }
    let args = vec![one, again];
    proof! { assert(args@ =~= both); reveal_strlit("multiply"); reveal_strlit("list_sum"); reveal_strlit("reverse"); reveal_strlit("index_of"); reveal_strlit("coalesce"); }
    let negated = called("multiply", args);
    proof_decl! { let ghost turned = negated; }
    let cases = vec![(minus, negated)];
    proof_decl! { let ghost given_cases = cases@; }
    let r = Term::choose(cases, Some(value));
    proof! {
        assert(given_cases =~= seq![(test, turned)]);
        lemma_signed(*of, size, held, given, before, test, both, turned, given_cases, r);
    }
    r
}

/// The same of a number that a double has others for: by doubles, of which the last 64 count.
// unproved(pending #5244)
#[verus_spec]
fn long_hex_number(of: &Term) -> Term {
    let lower = Term::call("lower", vec![part(of, HEX, 2)]).with("case", "ascii");
    let digits = Term::call("reverse", vec![lower]);
    let digit = Term::call(
        "index_of",
        vec![
            Term::text("0123456789abcdef"),
            Term::call("substring", vec![digits, Term::element("at"), whole(1)])
                .with("unit", TextUnit::Char),
        ],
    );
    // Before the first digit there is none.
    let digit = Term::call("coalesce", vec![digit, whole(0)]);
    let weight = Term::call(
        "pow",
        vec![Term::constant(Constant::Real(16.0)), Term::element("at")],
    );
    let mut all = Vec::new();
    let mut place = 0_i64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= place <= 64,
        decreases 64 - place,
    ))]
    while place < 64 {
        all.push(whole(place));
        place += 1;
    }
    let places = Term::call("list", all);
    let digits = Term::call("list_map", vec![places])
        .with("as", "at")
        .with("do", Term::call("multiply", vec![digit, weight]));
    Term::call("list_sum", vec![digits])
}

/// The number that a text starts with, as `sort` reads it: `0x1A` is 26. None of a [`HUGE`] one.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> worth(w, r, at, sorting_worth(v)),
)]
fn sorting_number(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(part_value); hide(in_double); hide(sorting_worth); hide(one_found); hide(as_kind); } };
    let long = long_hex_number(of);
    let value = signed_hex(of);
    proof_decl! { let ghost signed = value; }
    let (first, second, third) = (of.again(), of.again(), of.again());
    let copy = of.again();
    proof_decl! { let ghost read = copy; }
    let start = numbered(copy, 1);
    proof_decl! { let ghost started = start; }
    let other = number(start);
    proof_decl! { let ghost decimal = other; let ghost copies = seq![first, second, third]; }
    let huge = matches(first, HUGE);
    let longer = matches(second, LONG_HEX);
    let hexed = matches(third, HEX);
    let missing = Term::constant(Constant::Missing);
    proof_decl! { let ghost tests = seq![huge, longer, hexed]; let ghost values = seq![missing, long, value]; }
    let cases = vec![(huge, missing), (longer, long), (hexed, value)];
    proof_decl! { let ghost given = cases@; }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert(given =~= seq![(tests[0], values[0]), (tests[1], values[1]), (tests[2], values[2])]);
        assert(values[2] == signed);
        assert forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            && is_hex(unsigned(rest(t))) implies worth(w, values[2], at, (sort_number(t)->0).0) by {
            assert(worth(w, signed, at, (sort_number(t)->0).0));
        }
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            implies worth(w, started, at, part_value(NUMBER@, 1, v)) by {
            reveal(crate::told::worth);
            assert(worth(w, read, at, v));
        }
        lemma_sorting(*of, copies, tests, values, given, started, decimal, r);
    }
    r
}

/// A text the query writes, worth it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(text@)),
)]
fn word(text: &str) -> Term {
    let r = Term::text(text);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Str(text@)) by {
            lemma_constant_text(w, at, r, text@);
        }
    }
    r
}

/// No value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Missing),
)]
fn nothing() -> Term {
    let r = Term::constant(Constant::Missing);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Missing) by {
            lemma_constant_worth(w, Constant::Missing, r, at);
        }
    }
    r
}

/// Whether a pattern finds something in a text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *of, at, u)
            ==> true_when(w, r, at, one_found(u, pattern@)),
)]
fn has(of: &Term, pattern: &str) -> Predicate {
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let r = matches(copy, pattern);
    proof! {
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *of, at, u)
            implies true_when(w, r, at, one_found(u, pattern@)) by {
            assert(worth(w, own, at, u));
        }
    }
    r
}

/// Whether the number that a text starts with is from [`LEAST_LONG`] in size, on one side: of a
/// text that a double holds, it is not.
#[verus_spec(r =>
    requires
        (op == Op::Ge && n == LEAST_LONG) || (op == Op::Le && n == -LEAST_LONG),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> true_when(w, r, at, false),
)]
fn size_test(of: &Term, op: Op, n: i64) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(part_value); hide(in_double); hide(one_found); hide(as_kind); } };
    let copy = of.again();
    proof_decl! { let ghost read = copy; }
    let start = numbered(copy, 1);
    proof_decl! { let ghost started = start; }
    let other = number(start);
    proof_decl! { let ghost decimal = other; }
    let bound = whole(n);
    proof_decl! { let ghost given = bound; }
    let r = is(other, op, bound);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies true_when(w, r, at, false) by {
            let (first, u) = (part_value(NUMBER@, 1, v), as_kind(part_value(NUMBER@, 1, v), Cast::Real, None));
            assert(worth(w, started, at, first)) by {
                reveal(crate::told::worth);
                assert(worth(w, read, at, v));
            }
            assert(worth(w, decimal, at, u));
            assert(worth(w, given, at, Value::Int(n as int)));
            lemma_start_sized(v);
            lemma_size_test(w, at, r, decimal, op, given, u, n as int);
        }
    }
    r
}

/// Whether the number that a text starts with is so large that a double has others as the same one:
/// of a text that a double holds, it is not.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> true_when(w, r, at, v matches Value::Str(t) && is_long_of(t)),
)]
fn is_long(of: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let more = size_test(of, Op::Ge, LEAST_LONG);
    let less = size_test(of, Op::Le, -LEAST_LONG);
    let hexed = has(of, LONG_HEX);
    proof_decl! { let ghost given = seq![more, less, hexed]; }
    let tests = vec![more, less, hexed];
    proof! { assert(tests@ =~= given); }
    let r = Predicate::some_of(tests);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies true_when(w, r, at, v matches Value::Str(t) && is_long_of(t)) by {
            if let Value::Str(t) = v {
                lemma_kind_patterns(t);
                lemma_not_long(t);
            } else {
                lemma_missing_found(LONG_HEX@);
            }
            assert(!one_found(v, LONG_HEX@));
            let hold = seq![false, false, false];
            assert forall|i: int| 0 <= i < 3 implies true_when(w, #[trigger] given[i], at, hold[i]) by {
                assert(i == 0 || i == 1 || i == 2);
            }
            lemma_any_of(w, at, r, given, hold);
        }
    }
    r
}

/// `long` of a long one, and else `short`: of a text that a double holds, `short`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> worth(w, r, at, Value::Str(short@)),
)]
fn gone_on(of: &Term, short: &str, long: &str) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(is_long_of); } };
    let (test, then, other) = (is_long(of), word(long), word(short));
    proof_decl! { let ghost given = seq![(test, then)]; let ghost last = other; let ghost asked = test; }
    let cases = vec![(test, then)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies worth(w, r, at, Value::Str(short@)) by {
            let holds = seq![v matches Value::Str(t) && is_long_of(t)];
            assert(true_when(w, asked, at, holds[0]));
            assert(!holds[0]) by {
                if let Value::Str(t) = v {
                    lemma_not_long(t);
                    reveal(is_long_of);
                }
            }
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            assert(worth(w, last, at, Value::Str(short@)));
            lemma_chosen(w, at, r, given, Some(last), 1, holds, Value::Str(short@));
        }
    }
    r
}

/// The kind of a number with a mark before it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            ==> worth(w, r, at, Value::Str(signed_name(t))),
)]
fn signed_kind(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (test, then) = (has(of, ALONE), word("signed"));
    let other = gone_on(of, "signed started", "signed long started");
    proof_decl! { let ghost given = seq![(test, then)]; let ghost last = other; let ghost (asked, said) = (test, then); }
    let cases = vec![(test, then)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            implies worth(w, r, at, Value::Str(signed_name(t))) by {
            lemma_kind_patterns(t);
            let holds = seq![alone(t)];
            assert(true_when(w, asked, at, one_found(Value::Str(t), ALONE@)));
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            assert(worth(w, said, at, Value::Str("signed"@)));
            assert(worth(w, last, at, Value::Str("signed started"@)));
            lemma_chosen(w, at, r, given, Some(last), if alone(t) { 0 } else { 1 }, holds, Value::Str(signed_name(t)));
        }
    }
    r
}

/// One word where a pattern finds the text, and else another.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *of, at, u)
            ==> worth(w, r, at, Value::Str(if one_found(u, pattern@) { found@ } else { other@ })),
)]
fn either_word(of: &Term, pattern: &str, found: &str, other: &str) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(one_found); } };
    let (test, then, last) = (has(of, pattern), word(found), word(other));
    proof_decl! { let ghost given = seq![(test, then)]; let ghost (asked, said, rest) = (test, then, last); }
    let cases = vec![(test, then)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(last));
    proof! {
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *of, at, u)
            implies worth(w, r, at, Value::Str(if one_found(u, pattern@) { found@ } else { other@ })) by {
            let holds = seq![one_found(u, pattern@)];
            assert(true_when(w, asked, at, holds[0]));
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            assert(worth(w, said, at, Value::Str(found@)));
            assert(worth(w, rest, at, Value::Str(other@)));
            lemma_chosen(w, at, r, given, Some(rest), if one_found(u, pattern@) { 0 } else { 1 }, holds,
                Value::Str(if one_found(u, pattern@) { found@ } else { other@ }));
        }
    }
    r
}

/// The kind of a text that starts with a number.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            ==> worth(w, r, at, Value::Str(started_name(t))),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn started_kind(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (marks, signed) = (has(of, SIGNED), signed_kind(of));
    let (alone_too, huge_too) = (has(of, ALONE), has(of, HUGE));
    proof_decl! { let ghost both = seq![alone_too, huge_too]; }
    let two = vec![alone_too, huge_too];
    proof! { assert(two@ =~= both); }
    let (large, large_word) = (Predicate::all(two), word("huge"));
    let (number_alone, number_word) = (has(of, ALONE), word("number"));
    let other = gone_on(of, "started", "long started");
    proof_decl! {
        let ghost given = seq![(marks, signed), (large, large_word), (number_alone, number_word)];
        let ghost last = other;
        let ghost (t0, t1, t2) = (marks, large, number_alone);
        let ghost (v0, v1, v2) = (signed, large_word, number_word);
    }
    let cases = vec![
        (marks, signed),
        (large, large_word),
        (number_alone, number_word),
    ];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            implies worth(w, r, at, Value::Str(started_name(t))) by {
            lemma_kind_patterns(t);
            let u = Value::Str(t);
            let pair = seq![alone(t), huge(t)];
            assert(true_when(w, both[0], at, one_found(u, ALONE@)));
            assert(true_when(w, both[1], at, one_found(u, HUGE@)));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] both[i], at, pair[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_all_of(w, at, t1, both, pair);
            let large_holds = forall|i: int| 0 <= i < pair.len() ==> pair[i];
            assert(large_holds == (alone(t) && huge(t))) by {
                if large_holds {
                    assert(pair[0] && pair[1]);
                }
            }
            let holds = seq![marked(t), alone(t) && huge(t), alone(t)];
            assert(true_when(w, t0, at, one_found(u, SIGNED@)));
            assert(true_when(w, t2, at, one_found(u, ALONE@)));
            assert forall|i: int| 0 <= i < 3 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {
                assert(i == 0 || i == 1 || i == 2);
            }
            assert(worth(w, v0, at, Value::Str(signed_name(t))));
            assert(worth(w, v1, at, Value::Str("huge"@)));
            assert(worth(w, v2, at, Value::Str("number"@)));
            assert(worth(w, last, at, Value::Str("started"@)));
            let k: int = if marked(t) { 0 } else if alone(t) && huge(t) { 1 } else if alone(t) { 2 } else { 3 };
            lemma_chosen(w, at, r, given, Some(last), k, holds, Value::Str(started_name(t)));
        }
    }
    r
}

/// Whether a text is one of the five spellings of the word for an infinite number.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t))
            ==> true_when(w, r, at, spelled(t)),
        forall|w: World, at: Scope| #[trigger] worth(w, *of, at, Value::Missing) ==> true_when(w, r, at, false),
)]
fn is_spelled(of: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); } };
    let (w0, w1, w2) = (word("inf"), word("INF"), word("Inf"));
    let (w3, w4) = (word("Infinity"), word("INFINITY"));
    proof_decl! { let ghost given = seq![w0, w1, w2, w3, w4]; }
    let words = vec![w0, w1, w2, w3, w4];
    proof! { assert(words@ =~= given); }
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let before = Predicate::test(copy, Op::Eq(None), words, Truth::False);
    proof_decl! { let ghost first = before; }
    let r = before.with("case", Case::Exact);
    proof! {
        assert forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t))
            implies true_when(w, r, at, spelled(t)) by {
            let texts = seq!["inf"@, "INF"@, "Inf"@, "Infinity"@, "INFINITY"@];
            assert(worth(w, own, at, Value::Str(t))) by {
                reveal(crate::told::worth);
            }
            assert forall|i: int| 0 <= i < 5 implies worth(w, #[trigger] given[i], at, Value::Str(texts[i])) by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
            }
            lemma_words_test(w, at, first, r, own, given, texts, Value::Str(t));
            assert((exists|j: int| 0 <= j < texts.len() && Value::Str(t) == Value::Str(#[trigger] texts[j])) == spelled(t)) by {
                if spelled(t) {
                    let j: int = if t == texts[0] { 0 } else if t == texts[1] { 1 } else if t == texts[2] { 2 } else if t == texts[3] { 3 } else { 4 };
                    assert(Value::Str(t) == Value::Str(texts[j]));
                }
            }
        }
        assert forall|w: World, at: Scope| #[trigger] worth(w, *of, at, Value::Missing) implies true_when(w, r, at, false) by {
            let texts = seq!["inf"@, "INF"@, "Inf"@, "Infinity"@, "INFINITY"@];
            assert(worth(w, own, at, Value::Missing)) by {
                reveal(crate::told::worth);
            }
            assert forall|i: int| 0 <= i < 5 implies worth(w, #[trigger] given[i], at, Value::Str(texts[i])) by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
            }
            lemma_words_test(w, at, first, r, own, given, texts, Value::Missing);
        }
    }
    r
}

/// Whether a text stands before another.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            ==> true_when(w, r, at, v matches Value::Str(t) && texts(t, before@) is Before),
)]
fn is_before(of: &Term, before: &str) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); } };
    let (copy, other) = (of.again(), word(before));
    proof_decl! { let ghost own = copy; let ghost given = other; }
    let asked = is(copy, Op::Lt, other);
    proof_decl! { let ghost first = asked; }
    let r = asked.with("case", Case::Exact);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            implies true_when(w, r, at, v matches Value::Str(t) && texts(t, before@) is Before) by {
            assert(worth(w, own, at, v)) by {
                reveal(crate::told::worth);
            }
            assert(worth(w, given, at, Value::Str(before@)));
            lemma_before_text(w, at, first, r, own, given, v, before@);
        }
    }
    r
}

/// Whether a text starts with a number.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            ==> true_when(w, r, at, v matches Value::Str(t) && decimal_start(t) is Some),
)]
fn starts_number(of: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(part_value); } };
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let start = numbered(copy, 1);
    proof_decl! { let ghost started = start; }
    let r = Predicate::present(start);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            implies true_when(w, r, at, v matches Value::Str(t) && decimal_start(t) is Some) by {
            let first = part_value(NUMBER@, 1, v);
            assert(worth(w, own, at, v)) by {
                reveal(crate::told::worth);
            }
            assert(worth(w, started, at, first));
            if let Value::Str(t) = v {
                lemma_number_part(t);
            } else {
                reveal(part_value);
            }
            lemma_present_of(w, at, r, started, first);
        }
    }
    r
}

/// What kind of text one is, by what it goes together with. None of one that goes with all.
///
/// - `address`: 10.2.0.1, and `padded address`: 010.2.0.1;
/// - `whole`: 10, and `number`: one that is written another way, `10.0`, `1e1`, `010`, `0xA`;
/// - `long`: a whole number as it is mostly written, from 2^53: 9007199254740993 is tied with
///   9007199254740992, and `9007199254740992 a` stands between them. So it does not go together with a
///   `long started` text or a `signed long started` one, which start with a number of that size;
/// - `huge`: one that is too large, `1e400`, with which the five spellings of the word for an
///   infinite one are tied, each a kind of its own: `inf`, `INF`, `Inf`, `Infinity`, `INFINITY`;
/// - `started`: what starts with a number and goes on, `10 a`, `10.2.0.1:80`;
/// - `signed`: a number that starts with a blank, a plus or a point; `signed started` one that goes on;
/// - `unread`: one that is not read here ([`UNREAD`]), which goes with none;
/// - `early`: what starts with no number and stands before the digits, `-`, `/a`, `(none)`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            ==> worth(w, r, at, kind_value(t)),
        forall|w: World, at: Scope| #[trigger] worth(w, *of, at, Value::Missing) ==> worth(w, r, at, Value::Missing),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
fn kind(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (plain_one, long_one) = (has(of, PLAIN), is_long(of));
    proof_decl! { let ghost both = seq![plain_one, long_one]; }
    let two = vec![plain_one, long_one];
    proof! { assert(two@ =~= both); }
    let (t0, v0) = (Predicate::all(two), word("long"));
    let (t1, v1) = (has(of, DIGITS), either_word(of, PLAIN, "whole", "number"));
    let (t2, v2) = (has(of, PLAIN), nothing());
    let (t3, v3) = (has(of, UNREAD), word("unread"));
    let (t4, v4) = (has(of, MISSPELLED), word("unread"));
    let (t5, v5) = (is_spelled(of), of.again());
    let (t6, v6) = (
        has(of, ADDRESS),
        either_word(of, PADDED, "padded address", "address"),
    );
    let (t7, v7) = (starts_number(of), started_kind(of));
    let (t8, v8) = (is_before(of, "0"), word("early"));
    proof_decl! {
        let ghost tests = seq![t0, t1, t2, t3, t4, t5, t6, t7, t8];
        let ghost values = seq![v0, v1, v2, v3, v4, v5, v6, v7, v8];
        let ghost given = seq![(t0, v0), (t1, v1), (t2, v2), (t3, v3), (t4, v4), (t5, v5), (t6, v6), (t7, v7), (t8, v8)];
    }
    let cases = vec![
        (t0, v0),
        (t1, v1),
        (t2, v2),
        (t3, v3),
        (t4, v4),
        (t5, v5),
        (t6, v6),
        (t7, v7),
        (t8, v8),
    ];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            implies worth(w, r, at, kind_value(t)) by {
            let u = Value::Str(t);
            lemma_kind_patterns(t);
            lemma_not_long(t);
            let holds = seq![false, all_digits(t), plain(t), found_by(UNREAD@, t), found_by(MISSPELLED@, t),
                spelled(t), octets(t) is Some, decimal_start(t) is Some, texts(t, "0"@) is Before];
            assert(true_when(w, tests[0], at, holds[0])) by {
                let pair = seq![plain(t), false];
                assert(true_when(w, both[0], at, one_found(u, PLAIN@)));
                assert(true_when(w, both[1], at, false));
                assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] both[i], at, pair[i]) by {
                    assert(i == 0 || i == 1);
                }
                lemma_all_of(w, at, tests[0], both, pair);
                assert(!(forall|i: int| 0 <= i < pair.len() ==> pair[i])) by {
                    assert(!pair[1]);
                }
            }
            assert(true_when(w, tests[1], at, one_found(u, DIGITS@)));
            assert(true_when(w, tests[2], at, one_found(u, PLAIN@)));
            assert(true_when(w, tests[3], at, one_found(u, UNREAD@)));
            assert(true_when(w, tests[4], at, one_found(u, MISSPELLED@)));
            assert(true_when(w, tests[5], at, spelled(t)));
            assert(true_when(w, tests[6], at, one_found(u, ADDRESS@)));
            assert(true_when(w, tests[7], at, holds[7]));
            assert(true_when(w, tests[8], at, holds[8]));
            assert forall|i: int| 0 <= i < 9 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {
                assert(given[i].0 == tests[i]);
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8);
            }
            let k: int = if holds[1] { 1 } else if holds[2] { 2 } else if holds[3] { 3 } else if holds[4] { 4 }
                else if holds[5] { 5 } else if holds[6] { 6 } else if holds[7] { 7 } else if holds[8] { 8 } else { 9 };
            if k == 1 {
                assert(worth(w, values[1], at, Value::Str(if one_found(u, PLAIN@) { "whole"@ } else { "number"@ })));
            } else if k == 2 {
                assert(worth(w, values[2], at, Value::Missing));
            } else if k == 3 {
                assert(worth(w, values[3], at, Value::Str("unread"@)));
            } else if k == 4 {
                assert(worth(w, values[4], at, Value::Str("unread"@)));
            } else if k == 5 {
                assert(worth(w, values[5], at, u)) by {
                    reveal(crate::told::worth);
                }
            } else if k == 6 {
                assert(worth(w, values[6], at, Value::Str(if one_found(u, PADDED@) { "padded address"@ } else { "address"@ })));
            } else if k == 7 {
                assert(worth(w, values[7], at, Value::Str(started_name(t))));
            } else if k == 8 {
                assert(worth(w, values[8], at, Value::Str("early"@)));
            }
            assert(k < 9 ==> worth(w, given[k].1, at, kind_value(t)));
            lemma_chosen(w, at, r, given, None, k, holds, kind_value(t));
        }
        assert forall|w: World, at: Scope| #[trigger] worth(w, *of, at, Value::Missing) implies worth(w, r, at, Value::Missing) by {
            let u = Value::Missing;
            let holds = Seq::new(9, |i: int| false);
            lemma_missing_found(PLAIN@);
            lemma_missing_found(DIGITS@);
            lemma_missing_found(UNREAD@);
            lemma_missing_found(MISSPELLED@);
            lemma_missing_found(ADDRESS@);
            assert(true_when(w, tests[0], at, false)) by {
                let pair = seq![false, false];
                assert(true_when(w, both[0], at, one_found(u, PLAIN@)));
                assert(true_when(w, both[1], at, false));
                assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] both[i], at, pair[i]) by {
                    assert(i == 0 || i == 1);
                }
                lemma_all_of(w, at, tests[0], both, pair);
                assert(!(forall|i: int| 0 <= i < pair.len() ==> pair[i])) by {
                    assert(!pair[1]);
                }
            }
            assert(true_when(w, tests[1], at, one_found(u, DIGITS@)));
            assert(true_when(w, tests[2], at, one_found(u, PLAIN@)));
            assert(true_when(w, tests[3], at, one_found(u, UNREAD@)));
            assert(true_when(w, tests[4], at, one_found(u, MISSPELLED@)));
            assert(true_when(w, tests[5], at, false));
            assert(true_when(w, tests[6], at, one_found(u, ADDRESS@)));
            assert(true_when(w, tests[7], at, false));
            assert(true_when(w, tests[8], at, false));
            assert forall|i: int| 0 <= i < 9 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {
                assert(given[i].0 == tests[i]);
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8);
            }
            lemma_chosen(w, at, r, given, None, 9, holds, u);
        }
    }
    r
}

/// Whether a column has one of these [`kind`]s.
#[verus_spec(r =>
    requires
        words@.len() > 0,
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            ==> true_when(w, r, at, some_kind(v, words@.map_values(|s: &str| s@)))
                && (!(v is Missing) ==> known_at(w, r, at)),
)]
fn has_kind(kinds: &Term, words: &[&str]) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); } };
    proof_decl! { let ghost texts = words@.map_values(|s: &str| s@); }
    let mut given = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= words@.len(),
            given@.len() == at,
            forall|w: World, here: Scope, i: int| 0 <= i < at
                ==> #[trigger] worth(w, given@[i], here, Value::Str(words@[i]@)),
        decreases words@.len() - at,
    ))]
    while at < words.len() {
        given.push(word(words[at]));
        at += 1;
    }
    proof_decl! { let ghost said = given@; }
    let element = Term::element("kind");
    proof_decl! { let ghost own = element; }
    let before = Predicate::test(element, Op::Eq(None), given, Truth::False);
    proof_decl! { let ghost first = before; }
    let is = before.with("case", Case::Exact);
    proof_decl! { let ghost test = is; }
    let copy = kinds.again();
    proof_decl! { let ghost listing = copy; }
    let r = Predicate::some(copy, "kind", is);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            implies true_when(w, r, at, some_kind(v, words@.map_values(|s: &str| s@)))
                && (!(v is Missing) ==> known_at(w, r, at)) by {
            assert(worth(w, listing, at, v)) by {
                reveal(crate::told::worth);
            }
            assert forall|i: int, here: Scope| 0 <= i < said.len()
                implies #[trigger] worth(w, said[i], here, Value::Str(texts[i])) by {
                assert(worth(w, said[i], here, Value::Str(words@[i]@)));
            }
            lemma_kind_among(w, at, r, listing, own, first, test, said, texts, v);
        }
    }
    r
}

/// Whether a column has a text that starts with a number and goes on behind it, of the [`kind`]s it
/// has.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            ==> true_when(w, r, at, goes_on_by(|k: Text| has_word(v, k)))
                && (!(v is Missing) ==> known_at(w, r, at)),
)]
fn goes_on(kinds: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); } };
    let words = [
        "started",
        "long started",
        "signed started",
        "signed long started",
    ];
    proof_decl! { let ghost texts = words@.map_values(|s: &str| s@); }
    let r = has_kind(kinds, &words);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            implies true_when(w, r, at, goes_on_by(|k: Text| has_word(v, k)))
                && (!(v is Missing) ==> known_at(w, r, at)) by {
            assert(texts =~= seq!["started"@, "long started"@, "signed started"@, "signed long started"@]);
            reveal_with_fuel(some_kind, 5);
            assert(some_kind(v, texts) == goes_on_by(|k: Text| has_word(v, k)));
        }
    }
    r
}

/// Whether a column has one kind, and one of some others.
#[verus_spec(r =>
    requires
        others@.len() > 0,
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            ==> true_when(w, r, at, has_word(v, one@) && some_kind(v, others@.map_values(|s: &str| s@))),
)]
fn both(kinds: &Term, one: &str, others: &[&str]) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); } };
    let words = [one];
    proof_decl! { let ghost first_texts = words@.map_values(|s: &str| s@); let ghost texts = others@.map_values(|s: &str| s@); }
    let (first, second) = (has_kind(kinds, &words), has_kind(kinds, others));
    proof_decl! { let ghost given = seq![first, second]; }
    let two = vec![first, second];
    proof! { assert(two@ =~= given); }
    let r = Predicate::all(two);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            implies true_when(w, r, at, has_word(v, one@) && some_kind(v, texts)) by {
            assert(first_texts =~= seq![one@]);
            reveal_with_fuel(some_kind, 2);
            assert(some_kind(v, first_texts) == has_word(v, one@)) by {
                assert(first_texts.skip(1).len() == 0);
            }
            let hold = seq![has_word(v, one@), some_kind(v, texts)];
            assert(true_when(w, given[0], at, some_kind(v, first_texts)));
            assert(true_when(w, given[1], at, some_kind(v, texts)));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] given[i], at, hold[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_all_of(w, at, r, given, hold);
            assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (hold[0] && hold[1]));
        }
    }
    r
}

/// Whether a column has two kinds whose order goes in a circle, of the [`kind`]s it has.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            ==> true_when(w, r, at, circles(|k: Text| has_word(v, k))),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(clippy::too_many_lines, reason = "its proof stands in it")]
fn mixes(kinds: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(has_word); } };
    let besides = [
        "number",
        "huge",
        "started",
        "long started",
        "signed",
        "signed started",
        "signed long started",
    ];
    let beside_started = [
        "number",
        "huge",
        "signed",
        "signed started",
        "signed long started",
    ];
    let unread = ["unread"];
    let c0 = has_kind(kinds, &unread);
    let c1 = both(kinds, "address", &besides);
    let c2 = both(kinds, "padded address", &besides);
    // `010.0.0.1` is before 10, which is before 10.0.0.1, and the two addresses are tied.
    let o3 = ["whole", "long"];
    let c3 = both(kinds, "padded address", &o3);
    let c4 = both(kinds, "started", &beside_started);
    let c5 = both(kinds, "long started", &beside_started);
    let o6 = ["signed", "signed started", "signed long started"];
    let c6 = both(kinds, "early", &o6);
    let o7 = ["number", "huge", "signed"];
    let c7 = both(kinds, "signed started", &o7);
    let o8 = ["number", "huge", "signed"];
    let c8 = both(kinds, "signed long started", &o8);
    let o9 = ["long started", "signed long started"];
    let c9 = both(kinds, "long", &o9);
    // A text may stand between `1e400` and `inf`, or between `INF` and `inf`, which are tied.
    let o10 = ["INF", "Inf", "Infinity", "INFINITY", "huge", "signed"];
    let c10 = both(kinds, "inf", &o10);
    let o11 = ["Inf", "Infinity", "INFINITY", "huge", "signed"];
    let c11 = both(kinds, "INF", &o11);
    let o12 = ["Infinity", "INFINITY", "huge", "signed"];
    let c12 = both(kinds, "Inf", &o12);
    let o13 = ["INFINITY", "huge", "signed"];
    let c13 = both(kinds, "Infinity", &o13);
    let o14 = ["huge", "signed"];
    let c14 = both(kinds, "INFINITY", &o14);
    proof_decl! { let ghost c0_ = c0; let ghost c1_ = c1; let ghost c2_ = c2; let ghost c3_ = c3; let ghost c4_ = c4; let ghost c5_ = c5; let ghost c6_ = c6; let ghost c7_ = c7; let ghost c8_ = c8; let ghost c9_ = c9; let ghost c10_ = c10; let ghost c11_ = c11; let ghost c12_ = c12; let ghost c13_ = c13; let ghost c14_ = c14; }
    proof_decl! { let ghost given = seq![c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]; }
    let circles_of = vec![
        c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14,
    ];
    proof! { assert(circles_of@ =~= given); }
    let r = Predicate::some_of(circles_of);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *kinds, at, v) && are_kinds(v)
            implies true_when(w, r, at, circles(|k: Text| has_word(v, k))) by {
            reveal_with_fuel(some_kind, 2);
            let has = |k: Text| has_word(v, k);
            let hold = circle_holds(v);
            assert(true_when(w, c0_, at, hold[0])) by {
                assert(unread@.map_values(|s: &str| s@) =~= seq!["unread"@]);
                assert(some_kind(v, seq!["unread"@]) == has("unread"@)) by {
                    assert(seq!["unread"@].skip(1).len() == 0);
                }
            }
            assert(true_when(w, c1_, at, hold[1])) by {
                assert(besides@.map_values(|s: &str| s@) =~= seq!["number"@, "huge"@, "started"@, "long started"@, "signed"@, "signed started"@, "signed long started"@]);
            }
            assert(true_when(w, c2_, at, hold[2])) by {
                assert(besides@.map_values(|s: &str| s@) =~= seq!["number"@, "huge"@, "started"@, "long started"@, "signed"@, "signed started"@, "signed long started"@]);
            }
            assert(true_when(w, c3_, at, hold[3])) by {
                assert(o3@.map_values(|s: &str| s@) =~= seq!["whole"@, "long"@]);
            }
            assert(true_when(w, c4_, at, hold[4])) by {
                assert(beside_started@.map_values(|s: &str| s@) =~= seq!["number"@, "huge"@, "signed"@, "signed started"@, "signed long started"@]);
            }
            assert(true_when(w, c5_, at, hold[5])) by {
                assert(beside_started@.map_values(|s: &str| s@) =~= seq!["number"@, "huge"@, "signed"@, "signed started"@, "signed long started"@]);
            }
            assert(true_when(w, c6_, at, hold[6])) by {
                assert(o6@.map_values(|s: &str| s@) =~= seq!["signed"@, "signed started"@, "signed long started"@]);
            }
            assert(true_when(w, c7_, at, hold[7])) by {
                assert(o7@.map_values(|s: &str| s@) =~= seq!["number"@, "huge"@, "signed"@]);
            }
            assert(true_when(w, c8_, at, hold[8])) by {
                assert(o8@.map_values(|s: &str| s@) =~= seq!["number"@, "huge"@, "signed"@]);
            }
            assert(true_when(w, c9_, at, hold[9])) by {
                assert(o9@.map_values(|s: &str| s@) =~= seq!["long started"@, "signed long started"@]);
            }
            assert(true_when(w, c10_, at, hold[10])) by {
                assert(o10@.map_values(|s: &str| s@) =~= seq!["INF"@, "Inf"@, "Infinity"@, "INFINITY"@, "huge"@, "signed"@]);
            }
            assert(true_when(w, c11_, at, hold[11])) by {
                assert(o11@.map_values(|s: &str| s@) =~= seq!["Inf"@, "Infinity"@, "INFINITY"@, "huge"@, "signed"@]);
            }
            assert(true_when(w, c12_, at, hold[12])) by {
                assert(o12@.map_values(|s: &str| s@) =~= seq!["Infinity"@, "INFINITY"@, "huge"@, "signed"@]);
            }
            assert(true_when(w, c13_, at, hold[13])) by {
                assert(o13@.map_values(|s: &str| s@) =~= seq!["INFINITY"@, "huge"@, "signed"@]);
            }
            assert(true_when(w, c14_, at, hold[14])) by {
                assert(o14@.map_values(|s: &str| s@) =~= seq!["huge"@, "signed"@]);
            }
            assert forall|i: int| 0 <= i < 15 implies true_when(w, #[trigger] given[i], at, hold[i]) by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8
                    || i == 9 || i == 10 || i == 11 || i == 12 || i == 13 || i == 14);
            }
            lemma_any_of(w, at, r, given, hold);
            lemma_circles(v);
        }
    }
    r
}

/// The place of a text in an order that is not known: the same for the same text.
// unproved(pending #5244)
#[verus_spec]
fn unknown_place(of: &Term) -> Term {
    let mut place = Boxed::new(
        "sort of mixed values",
        Why::Unsupported,
        vec![Argument::Of(of.again())],
    );
    place.reads = Some(Depends::Args);
    place.same_answer = Some(Repeats::Run);
    place.on_failure = Some(OnFailure::Missing);
    Term::boxed(place)
}

/// The four numbers of an address; nothing for another text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> worth(w, r, at, address_worth(v)),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn address(of: &Term) -> Term {
    // The proof needs what each term is worth as a whole alone.
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(part_value); hide(in_double); hide(address_worth); hide(one_found); hide(as_kind); } };
    let (p1, p2) = (part(of, ADDRESS, 1), part(of, ADDRESS, 2));
    let (p3, p4) = (part(of, ADDRESS, 3), part(of, ADDRESS, 4));
    proof_decl! { let ghost parts = seq![p1, p2, p3, p4]; }
    let (first, second) = (number(p1), number(p2));
    let (third, fourth) = (number(p3), number(p4));
    proof_decl! { let ghost given = seq![first, second, third, fourth]; }
    let four = vec![first, second, third, fourth];
    proof! { assert(four@ =~= given); }
    proof! {
        letters!["split" "join" "size" "list"];
        assert(bare("list"@) == Some(means::Function::List));
    }
    let four = plain_call("list", four);
    proof_decl! { let ghost listed = four; }
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let is_one = matches(copy, ADDRESS);
    proof_decl! { let ghost test = is_one; }
    let cases = vec![(is_one, four)];
    proof_decl! { let ghost both = cases@; }
    let r = Term::choose(cases, None);
    proof! {
        assert(both =~= seq![(test, listed)]);
        lemma_address(*of, parts, given, own, listed, test, both, r);
    }
    r
}

/// Whether there is no value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            ==> true_when(w, r, at, v is Missing),
)]
fn is_absent(of: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); } };
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let present = Predicate::present(copy);
    proof_decl! { let ghost there = present; }
    let r = Predicate::not(present);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && (v is Str || v is Missing)
            implies true_when(w, r, at, v is Missing) by {
            assert(worth(w, own, at, v)) by {
                reveal(crate::told::worth);
            }
            lemma_absent_of(w, at, r, there, own, v);
        }
    }
    r
}

/// Where the number of a text stands: below 0, too large, or else.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            ==> worth(w, r, at, Value::Int(if negative(t) { 1 } else { 3 })),
)]
fn signed_place(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (minus, huge_one) = (has(of, NEGATIVE), has(of, HUGE));
    let (first, fourth, third) = (whole(1), whole(4), whole(3));
    proof_decl! { let ghost given = seq![(minus, first), (huge_one, fourth)]; let ghost (t0, t1, v0, last) = (minus, huge_one, first, third); }
    let cases = vec![(minus, first), (huge_one, fourth)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(third));
    proof! {
        assert forall|w: World, at: Scope, t: Text| #[trigger] worth(w, *of, at, Value::Str(t)) && in_double(t)
            implies worth(w, r, at, Value::Int(if negative(t) { 1 } else { 3 })) by {
            lemma_place_patterns(t);
            lemma_kind_patterns(t);
            lemma_not_huge(t);
            let holds = seq![negative(t), false];
            assert(true_when(w, t0, at, one_found(Value::Str(t), NEGATIVE@)));
            assert(true_when(w, t1, at, one_found(Value::Str(t), HUGE@)));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {
                assert(i == 0 || i == 1);
            }
            assert(worth(w, v0, at, Value::Int(1)));
            assert(worth(w, last, at, Value::Int(3)));
            lemma_chosen(w, at, r, given, Some(last), if negative(t) { 0 } else { 2 }, holds,
                Value::Int(if negative(t) { 1 } else { 3 }));
        }
    }
    r
}

/// The first key: where a text stands among the numbers.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && true_when(w, mixed, at, false)
            ==> worth(w, r, at, natural_worth(v, true)[0]),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn natural_place(of: &Term, mixed: Predicate) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); } };
    proof_decl! { let ghost unmixed = mixed; }
    let (absent, none) = (is_absent(of), nothing());
    let unknown = unknown_place(of);
    let (counts, size) = (starts_number(of), signed_place(of));
    // `-:` is after each minus that a digit follows.
    let (signs, first) = (is_before(of, "-:"), whole(0));
    let (early, third) = (is_before(of, "0"), whole(2));
    let last = whole(5);
    proof_decl! {
        let ghost given = seq![(absent, none), (mixed, unknown), (counts, size), (signs, first), (early, third)];
        let ghost (t0, t2, t3, t4) = (absent, counts, signs, early);
        let ghost (v0, v2, v3, v4, otherwise) = (none, size, first, third, last);
    }
    let places = vec![
        (absent, none),
        (mixed, unknown),
        (counts, size),
        (signs, first),
        (early, third),
    ];
    proof! { assert(places@ =~= given); }
    let r = Term::choose(places, Some(last));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && true_when(w, unmixed, at, false)
            implies worth(w, r, at, natural_worth(v, true)[0]) by {
            assert(v is Str || v is Missing);
            let counted = v matches Value::Str(t) && decimal_start(t) is Some;
            let before_signs = v matches Value::Str(t) && texts(t, "-:"@) is Before;
            let before_digits = v matches Value::Str(t) && texts(t, "0"@) is Before;
            let holds = seq![v is Missing, false, counted, before_signs, before_digits];
            assert(true_when(w, t0, at, v is Missing));
            assert(true_when(w, t2, at, counted));
            assert(true_when(w, t3, at, before_signs));
            assert(true_when(w, t4, at, before_digits));
            assert forall|i: int| 0 <= i < 5 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
            }
            let k: int = if v is Missing { 0 } else if counted { 2 } else if before_signs { 3 } else if before_digits { 4 } else { 5 };
            let value = natural_worth(v, true)[0];
            if k == 0 {
                assert(worth(w, v0, at, Value::Missing));
            } else if k == 2 {
                let t = v->Str_0;
                assert(v == Value::Str(t));
                assert(worth(w, v2, at, Value::Int(if negative(t) { 1 } else { 3 })));
            } else if k == 3 {
                assert(worth(w, v3, at, Value::Int(0)));
            } else if k == 4 {
                assert(worth(w, v4, at, Value::Int(2)));
            } else {
                assert(worth(w, otherwise, at, Value::Int(5)));
            }
            assert(k < 5 ==> worth(w, given[k].1, at, value));
            lemma_chosen(w, at, r, given, Some(otherwise), k, holds, value);
        }
    }
    r
}

/// The second key: the number that a text starts with, and of an address the first one and a half.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> worth(w, r, at, size_worth(v)),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn natural_size(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(part_value); hide(in_double); hide(one_found); hide(as_kind); hide(sorting_worth); } };
    // After `10`, and before 11.
    let of_half = Constant::Real(double(0x3FE0_0000_0000_0000));
    let half = Term::constant(of_half);
    proof_decl! { let ghost added = half; }
    let digits = part(of, ADDRESS, 1);
    proof_decl! { let ghost held = digits; }
    let leading = number(digits);
    proof_decl! { let ghost read = leading; let ghost terms = seq![leading, half]; }
    let args = vec![leading, half];
    proof! { assert(args@ =~= terms); reveal_strlit("add"); reveal_strlit("reverse"); reveal_strlit("index_of"); reveal_strlit("coalesce"); reveal_strlit("multiply"); reveal_strlit("list_sum"); }
    let first = called("add", args);
    let test = has(of, ADDRESS);
    let other = sorting_number(of);
    proof_decl! { let ghost given = seq![(test, first)]; let ghost (asked, sum, otherwise) = (test, first, other); }
    let cases = vec![(test, first)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies worth(w, r, at, size_worth(v)) by {
            assert(v is Str || v is Missing);
            let listed_one = v matches Value::Str(t) && octets(t) is Some;
            assert(one_found(v, ADDRESS@) == listed_one) by {
                if let Value::Str(t) = v {
                    lemma_address_found(t);
                    lemma_one_text_found(t, ADDRESS@);
                } else {
                    lemma_missing_found(ADDRESS@);
                }
            }
            let holds = seq![listed_one];
            assert(true_when(w, asked, at, one_found(v, ADDRESS@)));
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            if listed_one {
                let t = v->Str_0;
                assert(v == Value::Str(t));
                let text = part_value(ADDRESS@, 1, v);
                let n = octets(t)->0[0];
                lemma_address_small(t);
                lemma_address_part(t, 1);
                lemma_digits_cast(text->Str_0, n);
                assert(worth(w, held, at, text));
                assert(worth(w, read, at, as_kind(text, Cast::Real, None)));
                assert(text == Value::Str(text->Str_0));
                lemma_constant_worth(w, of_half, added, at);
                assert(worth(w, added, at, Value::Real(HALF)));
                lemma_half_added(n, double_of(n));
                lemma_added_worth(w, at, sum, terms, double_of(n), Value::Real(HALF));
                assert(worth(w, given[0].1, at, size_worth(v)));
            } else {
                assert(size_worth(v) == sorting_worth(v)) by {
                    reveal(sorting_worth);
                }
                assert(worth(w, otherwise, at, sorting_worth(v)));
            }
            lemma_chosen(w, at, r, given, Some(otherwise), if listed_one { 0 } else { 1 }, holds, size_worth(v));
        }
    }
    r
}

/// The last key: the text, and one text for a number of a column where none goes on behind one.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, b: bool| #[trigger] worth(w, *of, at, v) && sortable(v)
            && #[trigger] true_when(w, more, at, b) && known_at(w, more, at)
            ==> worth(w, r, at, natural_worth(v, b)[3]),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn natural_text(of: &Term, more: Predicate) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); hide(known_at); } };
    proof_decl! { let ghost gone = more; }
    let (plain_one, long_one) = (has(of, PLAIN), is_long(of));
    proof_decl! { let ghost both = seq![plain_one, long_one]; }
    let two = vec![plain_one, long_one];
    proof! { assert(two@ =~= both); }
    let long = Predicate::all(two);
    let none_goes_on = Predicate::not(more);
    proof_decl! { let ghost either = seq![long, none_goes_on]; let ghost (long_too, not_more) = (long, none_goes_on); }
    let two = vec![long, none_goes_on];
    proof! { assert(two@ =~= either); }
    let ties = Predicate::some_of(two);
    let counts = starts_number(of);
    proof_decl! { let ghost joined = seq![counts, ties]; let ghost (counted_too, tied_too) = (counts, ties); }
    let two = vec![counts, ties];
    proof! { assert(two@ =~= joined); }
    let (alone_one, one_word) = (Predicate::all(two), word("1"));
    let copy = of.again();
    proof_decl! { let ghost given = seq![(alone_one, one_word)]; let ghost (asked, said, own) = (alone_one, one_word, copy); }
    let cases = vec![(alone_one, one_word)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(copy));
    proof! {
        assert forall|w: World, at: Scope, v: Value, b: bool| #[trigger] worth(w, *of, at, v) && sortable(v)
            && #[trigger] true_when(w, gone, at, b) && known_at(w, gone, at)
            implies worth(w, r, at, natural_worth(v, b)[3]) by {
            assert(v is Str || v is Missing);
            assert(worth(w, own, at, v)) by {
                reveal(crate::told::worth);
            }
            lemma_not_known(w, at, not_more, gone, b);
            if let Value::Str(t) = v {
                lemma_kind_patterns(t);
                lemma_not_long(t);
            } else {
                lemma_missing_found(PLAIN@);
            }
            let long_holds = seq![one_found(v, PLAIN@), false];
            assert(true_when(w, both[0], at, one_found(v, PLAIN@)));
            assert(true_when(w, both[1], at, false));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] both[i], at, long_holds[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_all_of(w, at, long_too, both, long_holds);
            assert(!(forall|i: int| 0 <= i < long_holds.len() ==> long_holds[i])) by {
                assert(!long_holds[1]);
            }
            let tie_holds = seq![false, !b];
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] either[i], at, tie_holds[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_any_of(w, at, tied_too, either, tie_holds);
            assert((exists|i: int| 0 <= i < tie_holds.len() && tie_holds[i]) == !b) by {
                if !b {
                    assert(tie_holds[1]);
                }
            }
            let counted = v matches Value::Str(t) && decimal_start(t) is Some;
            assert(true_when(w, counted_too, at, counted));
            let alone_holds = seq![counted, !b];
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] joined[i], at, alone_holds[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_all_of(w, at, asked, joined, alone_holds);
            let yes = counted && !b;
            assert((forall|i: int| 0 <= i < alone_holds.len() ==> alone_holds[i]) == yes) by {
                if forall|i: int| 0 <= i < alone_holds.len() ==> alone_holds[i] {
                    assert(alone_holds[0] && alone_holds[1]);
                }
            }
            let holds = seq![yes];
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            if yes {
                assert(worth(w, said, at, Value::Str("1"@)));
            }
            lemma_chosen(w, at, r, given, Some(own), if yes { 0 } else { 1 }, holds, natural_worth(v, b)[3]);
        }
    }
    r
}

/// The keys Splunk's `sort` compares a text by: the number it starts with, or else the text. Where
/// `mixed` holds, its order is not known.
///
/// Two numbers stand by their size, and tie where both are numbers and nothing else (`10`, `010`,
/// `10.0`, `1e1`, `0xA`). Else, where the numbers are the same, and where a text starts with none, they
/// stand as texts: `1.0e1 x` is before `10`, and `10 a` after it. So numbers of one size stand as texts
/// where `more` holds, that a text of the column goes on behind one; two ways to write a number are
/// then not both in the column, or it is `mixed`. Two whole numbers that are the same double tie in
/// every column. Two addresses stand by their four numbers, and an
/// address beside anything else by the number it starts with, `10.2`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, b: bool| #[trigger] worth(w, *of, at, v) && sortable(v)
            && true_when(w, mixed, at, false) && #[trigger] true_when(w, more, at, b) && known_at(w, more, at)
            ==> forall|i: int| 0 <= i < 4 ==> worth(w, #[trigger] r@[i], at, natural_worth(v, b)[i]),
        r@.len() == 4,
)]
fn natural(of: &Term, mixed: Predicate, more: Predicate) -> Vec<Term> {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(known_at); } };
    proof_decl! { let ghost (unmixed, gone) = (mixed, more); }
    let place = natural_place(of, mixed);
    let size = natural_size(of);
    let address = address(of);
    let text = natural_text(of, more);
    proof_decl! { let ghost given = seq![place, size, address, text]; }
    let r = vec![place, size, address, text];
    proof! {
        assert(r@ =~= given);
        assert forall|w: World, at: Scope, v: Value, b: bool| #[trigger] worth(w, *of, at, v) && sortable(v)
            && true_when(w, unmixed, at, false) && #[trigger] true_when(w, gone, at, b) && known_at(w, gone, at)
            implies forall|i: int| 0 <= i < 4 ==> worth(w, #[trigger] r@[i], at, natural_worth(v, b)[i]) by {
            assert(natural_worth(v, true)[0] == natural_worth(v, b)[0]);
            assert(natural_worth(v, b)[1] == size_worth(v));
            assert(natural_worth(v, b)[2] == address_worth(v));
            assert(worth(w, place, at, natural_worth(v, b)[0]));
            assert(worth(w, size, at, natural_worth(v, b)[1]));
            assert(worth(w, address, at, natural_worth(v, b)[2]));
            assert(worth(w, text, at, natural_worth(v, b)[3]));
        }
    }
    r
}

/// Whether one of two things is so of a text: a number that is too large, or the word for an
/// infinite one. Of a text that a double holds, the word.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> true_when(w, r, at, v matches Value::Str(t) && infinite(t)),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn is_infinite(of: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (large, word_of) = (has(of, HUGE), has(of, INFINITE));
    proof_decl! { let ghost given = seq![large, word_of]; }
    let tests = vec![large, word_of];
    proof! { assert(tests@ =~= given); }
    let r = Predicate::some_of(tests);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies true_when(w, r, at, v matches Value::Str(t) && infinite(t)) by {
            let said = v matches Value::Str(t) && infinite(t);
            if let Value::Str(t) = v {
                lemma_kind_patterns(t);
                lemma_not_huge(t);
            } else {
                lemma_missing_found(HUGE@);
                lemma_missing_found(INFINITE@);
            }
            assert(!one_found(v, HUGE@));
            assert(said == one_found(v, INFINITE@));
            let holds = seq![false, said];
            assert(true_when(w, given[0], at, one_found(v, HUGE@)));
            assert(true_when(w, given[1], at, one_found(v, INFINITE@)));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] given[i], at, holds[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_any_of(w, at, r, given, holds);
            assert((exists|i: int| 0 <= i < holds.len() && holds[i]) == said) by {
                if said {
                    assert(holds[1]);
                }
            }
        }
    }
    r
}

/// Whether `num()` counts a text among the numbers: it starts with one, or with the word for an
/// infinite one.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> true_when(w, r, at, v matches Value::Str(t) && counted_number(t)),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn counts_as_number(of: &Term) -> Predicate {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (number, word_of) = (starts_number(of), has(of, INFINITE));
    proof_decl! { let ghost given = seq![number, word_of]; }
    let tests = vec![number, word_of];
    proof! { assert(tests@ =~= given); }
    let r = Predicate::some_of(tests);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies true_when(w, r, at, v matches Value::Str(t) && counted_number(t)) by {
            assert(v is Str || v is Missing);
            let first = v matches Value::Str(t) && decimal_start(t) is Some;
            let second = one_found(v, INFINITE@);
            let said = v matches Value::Str(t) && counted_number(t);
            if v is Missing {
                lemma_missing_found(INFINITE@);
            }
            assert(said == (first || second));
            let holds = seq![first, second];
            assert(true_when(w, given[0], at, first));
            assert(true_when(w, given[1], at, second));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, #[trigger] given[i], at, holds[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_any_of(w, at, r, given, holds);
            assert((exists|i: int| 0 <= i < holds.len() && holds[i]) == said) by {
                if first {
                    assert(holds[0]);
                }
                if second {
                    assert(holds[1]);
                }
            }
        }
    }
    r
}

/// The first key of `sort num(…)`: 0 for a number, 1 for an infinite one, nothing for another text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && !one_found(v, UNREAD@) ==> worth(w, r, at, num_worth(v)[0]),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn numeric_place(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (large, one) = (is_infinite(of), whole(1));
    let zero = whole(0);
    proof_decl! { let ghost sizes = seq![(large, one)]; let ghost (asked, said, other) = (large, one, zero); }
    let cases = vec![(large, one)];
    proof! { assert(cases@ =~= sizes); }
    let size = Term::choose(cases, Some(zero));
    let (unread, unknown) = (has(of, UNREAD), unknown_place(of));
    let counts = counts_as_number(of);
    let none = nothing();
    proof_decl! {
        let ghost given = seq![(unread, unknown), (counts, size)];
        let ghost (t0, t1, v1, last) = (unread, counts, size, none);
    }
    let cases = vec![(unread, unknown), (counts, size)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(none));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && !one_found(v, UNREAD@) implies worth(w, r, at, num_worth(v)[0]) by {
            let counted = v matches Value::Str(t) && counted_number(t);
            let holds = seq![false, counted];
            assert(true_when(w, t0, at, one_found(v, UNREAD@)));
            assert(true_when(w, t1, at, counted));
            assert forall|i: int| 0 <= i < 2 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {
                assert(i == 0 || i == 1);
            }
            let value = num_worth(v)[0];
            if counted {
                let t = v->Str_0;
                assert(v == Value::Str(t));
                let great = seq![infinite(t)];
                assert(true_when(w, asked, at, infinite(t)));
                assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] sizes[i]).0, at, great[i]) by {}
                assert(worth(w, said, at, Value::Int(1)));
                assert(worth(w, other, at, Value::Int(0)));
                lemma_chosen(w, at, v1, sizes, Some(other), if infinite(t) { 0 } else { 1 }, great, value);
                lemma_chosen(w, at, r, given, Some(last), 1, holds, value);
            } else {
                assert(value == Value::Missing);
                assert(worth(w, last, at, Value::Missing));
                lemma_chosen(w, at, r, given, Some(last), 2, holds, value);
            }
        }
    }
    r
}

/// The second key of `sort num(…)`: the number that a text starts with.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && !one_found(v, UNREAD@) ==> worth(w, r, at, num_worth(v)[1]),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn numeric_size(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); hide(sorting_worth); } };
    let (unread, none) = (has(of, UNREAD), nothing());
    let read = sorting_number(of);
    proof_decl! { let ghost given = seq![(unread, none)]; let ghost (asked, last) = (unread, read); }
    let cases = vec![(unread, none)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(read));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && !one_found(v, UNREAD@) implies worth(w, r, at, num_worth(v)[1]) by {
            assert(v is Str || v is Missing);
            assert(num_worth(v)[1] == sorting_worth(v)) by {
                reveal(sorting_worth);
            }
            let holds = seq![false];
            assert(true_when(w, asked, at, one_found(v, UNREAD@)));
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            assert(worth(w, last, at, sorting_worth(v)));
            lemma_chosen(w, at, r, given, Some(last), 1, holds, num_worth(v)[1]);
        }
    }
    r
}

/// The last key of `sort num(…)`: the text of what is no number.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            ==> worth(w, r, at, num_worth(v)[2]),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn numeric_text(of: &Term) -> Term {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (counts, empty) = (counts_as_number(of), word(""));
    let copy = of.again();
    proof_decl! { let ghost given = seq![(counts, empty)]; let ghost (asked, said, own) = (counts, empty, copy); }
    let cases = vec![(counts, empty)];
    proof! { assert(cases@ =~= given); }
    let r = Term::choose(cases, Some(copy));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            implies worth(w, r, at, num_worth(v)[2]) by {
            assert(v is Str || v is Missing);
            assert(worth(w, own, at, v)) by {
                reveal(crate::told::worth);
            }
            let counted = v matches Value::Str(t) && counted_number(t);
            let holds = seq![counted];
            assert(true_when(w, asked, at, counted));
            assert forall|i: int| 0 <= i < 1 implies true_when(w, (#[trigger] given[i]).0, at, holds[i]) by {}
            if counted {
                assert(worth(w, said, at, Value::Str(""@)));
            }
            lemma_chosen(w, at, r, given, Some(own), if counted { 0 } else { 1 }, holds, num_worth(v)[2]);
        }
    }
    r
}

/// The keys of `sort num(…)`: the number that a text starts with. What starts with none is after
/// the numbers, in both directions, by the text. The place of an [`UNREAD`] one is not known.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && !one_found(v, UNREAD@)
            ==> forall|i: int| 0 <= i < 3 ==> worth(w, #[trigger] r@[i], at, num_worth(v)[i]),
        r@.len() == 3,
)]
fn numeric(of: &Term) -> Vec<Term> {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(one_found); } };
    let (place, size, text) = (numeric_place(of), numeric_size(of), numeric_text(of));
    proof_decl! { let ghost given = seq![place, size, text]; }
    let r = vec![place, size, text];
    proof! {
        assert(r@ =~= given);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && !one_found(v, UNREAD@)
            implies forall|i: int| 0 <= i < 3 ==> worth(w, #[trigger] r@[i], at, num_worth(v)[i]) by {
            assert(worth(w, place, at, num_worth(v)[0]));
            assert(worth(w, size, at, num_worth(v)[1]));
            assert(worth(w, text, at, num_worth(v)[2]));
        }
    }
    r
}

/// The keys of `sort ip(…)`: the addresses by their numbers, of which the shorter of two that begin
/// alike is first, and then the others by the text.
///
/// Nothing is promised of what they are worth (#5244).
#[verus_verify]
fn by_address(of: &Term) -> Vec<Term> {
    let six = Predicate::present(part(of, ADDRESS_OF_IP, 5));
    let (long, short) = (numbers_of(of, 6), numbers_of(of, 4));
    let cases = vec![(six, long), (has(of, ADDRESS_OF_IP), short)];
    let all = Term::choose(cases, None);
    let none = Term::constant(Constant::Missing);
    let text = Term::choose(vec![(has(of, ADDRESS_OF_IP), none)], Some(of.again()));
    vec![all, text]
}

/// The first numbers of an address, as a list.
#[verus_spec(
    requires
        upto < 10,
)]
fn numbers_of(of: &Term, upto: u32) -> Term {
    let mut all: Vec<Term> = Vec::new();
    let mut group = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            upto < 10,
            1 <= group <= upto + 1,
        decreases upto + 1 - group,
    ))]
    while group <= upto {
        all.push(number(part(of, ADDRESS_OF_IP, group)));
        group += 1;
    }
    Term::call("list", all)
}

/// The four keys of a text in a column of these kinds. Where the kinds are a list of words with no
/// circle, they are those of [`natural_keys`](super::text_kinds::natural_keys), a text going on
/// behind a number where one of the kinds says so.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, k: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && #[trigger] worth(w, *kinds, at, k) && are_kinds(k) && !(k is Missing)
            && !circles(|word: Text| has_word(k, word))
            ==> forall|i: int| 0 <= i < 4 ==> worth(w, #[trigger] r@[i], at,
                natural_worth(v, goes_on_by(|word: Text| has_word(k, word)))[i]),
        r@.len() == 4,
)]
fn keys_of_text(of: &Term, kinds: &Term) -> Vec<Term> {
    verus_exec_expr! { { hide(crate::told::worth); hide(crate::told::true_when); hide(in_double); hide(known_at); hide(has_word); } };
    let (mixed, more) = (mixes(kinds), goes_on(kinds));
    proof_decl! { let ghost (unmixed, gone) = (mixed, more); }
    let r = natural(of, mixed, more);
    proof! {
        assert forall|w: World, at: Scope, v: Value, k: Value| #[trigger] worth(w, *of, at, v) && sortable(v)
            && #[trigger] worth(w, *kinds, at, k) && are_kinds(k) && !(k is Missing)
            && !circles(|word: Text| has_word(k, word))
            implies forall|i: int| 0 <= i < 4 ==> worth(w, #[trigger] r@[i], at,
                natural_worth(v, goes_on_by(|word: Text| has_word(k, word)))[i]) by {
            let b = goes_on_by(|word: Text| has_word(k, word));
            assert(true_when(w, unmixed, at, false));
            assert(true_when(w, gone, at, b) && known_at(w, gone, at));
        }
    }
    r
}

/// A column that is looked at as a whole before it is put in order.
#[verus_verify]
struct Look {
    /// The name that its text gets, and the text.
    text: (String, Term),
    /// What gathers the kinds of texts it has, under a name of the same number.
    agg: Aggregate,
}

verus! {

/// Whether a look is at this field, with this number among those of a stage.
spec fn looks_at(look: Look, cols: Layout, name: Text, l: int) -> bool {
    &&& look.text.0@ == text_at(l)
    &&& says_text(cols, name, look.text.1)
    &&& gathers_kind(look.agg, l)
}

/// Whether an aggregate gathers the kinds of the texts of this number.
spec fn gathers_kind(agg: Aggregate, l: int) -> bool {
    exists|term: Term| #[trigger]
        gives_kind(term, l) && agg.formal() == aggregate_json(kinds_at(l), Agg::Set(term))
}

/// Whether these are the keys of a sort, and the looks at its fields.
spec fn keys_told(
    cols: Layout,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
    looks: Seq<Look>,
    n: nat,
) -> bool {
    &&& keys.len() == start(cols, by, n)
    &&& all_said(cols, by, keys, n)
    &&& looks.len() == look_fields(cols, by, n).len()
    &&& forall|l: int|
        0 <= l < looks.len() ==> looks_at(#[trigger] looks[l], cols, look_fields(cols, by, n)[l], l)
}

} // verus!

/// A name of the module's own with a number behind it.
#[verus_spec(r => ensures r@ == first@ + decimal_text(at as nat))]
fn numbered_name(first: &str, at: usize) -> String {
    let mut name = first.to_owned();
    name.push_str(&decimal_of(at as u64));
    name
}

/// A look at a value as a text, by its number among those of a stage, and the keys that go by it.
#[verus_spec(r =>
    ensures
        r.0.text.0@ == text_at(at as int),
        forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v)
            ==> worth(w, r.0.text.1, here, as_kind(v, Cast::Str, None)),
        gathers_kind(r.0.agg, at as int),
        r.1@.len() == 4,
        forall|w: World, here: Scope, c: int| 0 <= c < 4 && is_plain_row(here.row) && look_fits(at as int, here.row)
            ==> #[trigger] worth(w, r.1@[c], here, look_worth(at as int, here.row)[c]),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn look_of(at: usize, of: Term) -> (Look, Vec<Term>) {
    verus_exec_expr! { { hide(crate::told::worth); hide(in_double); hide(as_kind); hide(natural_worth); hide(has_word); hide(circles); hide(goes_on_by); } };
    let (name, kinds) = (numbered_name("$text", at), numbered_name("$kinds", at));
    let (text, had) = (read_column(&name), read_column(&kinds));
    let kind_of = kind(&text);
    proof_decl! { let ghost (term, l) = (kind_of, at as int); }
    let agg = Aggregate::new(&kinds, Agg::Set(kind_of));
    let keys = keys_of_text(&text, &had);
    proof! {
        assert(gives_kind(term, l)) by {
            assert forall|w: World, here: Scope| is_plain_row(here.row) && sortable(text_held(here.row, l))
                implies #[trigger] worth(w, term, here, kind_held(here.row, l)) by {
                lemma_reads_itself(here.row, text_at(l));
                assert(worth(w, text, here, text_held(here.row, l)));
            }
        }
        assert forall|w: World, here: Scope, c: int| 0 <= c < 4 && is_plain_row(here.row) && look_fits(l, here.row)
            implies #[trigger] worth(w, keys@[c], here, look_worth(l, here.row)[c]) by {
            lemma_reads_itself(here.row, text_at(l));
            lemma_reads_itself(here.row, kinds_at(l));
            let (v, k) = (text_held(here.row, l), kinds_held(here.row, l));
            assert(worth(w, text, here, v));
            assert(worth(w, had, here, k));
        }
    }
    let look = Look {
        text: (name, as_a(of, Cast::Str, None)),
        agg,
    };
    (look, keys)
}

/// A field as one text where it has several values, a line feed between them.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> worth(w, r, at, if list { lines(v) } else { v }),
)]
fn in_one(of: &Term, list: bool) -> Term {
    let copy = of.again();
    proof_decl! { let ghost own = copy; }
    let r = if list { in_lines(copy) } else { copy };
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies worth(w, r, at, if list { lines(v) } else { v }) by {
            assert(worth(w, own, at, v)) by {
                reveal(crate::told::worth);
            }
        }
    }
    r
}

/// The terms of a key by a field as it is, and the look that they go by where it may be a text.
#[verus_spec(r =>
    ensures
        named_said(cols_of(*table), name@, old(looks)@.len() as int, r@),
        if looked(cols_of(*table), name@) {
            &&& final(looks)@.len() == old(looks)@.len() + 1
            &&& final(looks)@ == old(looks)@.push(final(looks)@.last())
            &&& looks_at(final(looks)@.last(), cols_of(*table), name@, old(looks)@.len() as int)
        } else {
            final(looks)@ == old(looks)@
        },
)]
fn auto_key(name: &str, table: &Table, looks: &mut Vec<Look>) -> Vec<Term> {
    verus_exec_expr! { { hide(crate::told::worth); hide(as_kind); hide(natural_worth); hide(is_plain_row); } };
    let known = table.column(name);
    let read = table.read(name);
    proof_decl! { let ghost (cols, place) = (cols_of(*table), place_of(cols_of(*table), name@)); let ghost given = read; }
    proof! {
        assert forall|w: World, here: Scope| is_plain_row(here.row) implies #[trigger] worth(w, given, here, one(cell(here.row, place))) by {
            lemma_reads_itself(here.row, place);
        }
    }
    if matches!(known.kind, Kind::Num | Kind::Time) {
        let r = vec![read];
        proof! { assert(r@ =~= seq![given]); }
        return r;
    }
    let text = in_one(&read, known.list);
    let (look, keys) = look_of(looks.len(), text);
    proof! {
        assert(says_text(cols, name@, look.text.1)) by {
            assert forall|w: World, here: Scope| is_plain_row(here.row) implies #[trigger] worth(w, look.text.1, here,
                text_kept(known.list, one(cell(here.row, place)))) by {
                assert(worth(w, given, here, one(cell(here.row, place))));
            }
        }
    }
    looks.push(look);
    keys
}

/// The terms of a key of a sort. None where it has a function that is not known.
#[verus_spec(r =>
    ensures
        is_auto(*item) ==> {
            &&& r is Some
            &&& named_said(cols_of(*table), item.name@, old(looks)@.len() as int, r->0@)
            &&& if looked(cols_of(*table), item.name@) {
                &&& final(looks)@.len() == old(looks)@.len() + 1
                &&& final(looks)@ == old(looks)@.push(final(looks)@.last())
                &&& looks_at(final(looks)@.last(), cols_of(*table), item.name@, old(looks)@.len() as int)
            } else {
                final(looks)@ == old(looks)@
            }
        },
)]
fn one_key(item: &SortKey, table: &Table, looks: &mut Vec<Look>) -> Option<Vec<Term>> {
    let name = item.name.as_str();
    let known = table.column(name);
    let Some(how) = &item.how else {
        return Some(auto_key(name, table, looks));
    };
    if how.as_str() == "auto" || matches!(known.kind, Kind::Time) {
        return Some(auto_key(name, table, looks));
    }
    let read = table.read(name);
    if how.as_str() == "num" && matches!(known.kind, Kind::Num) {
        return Some(vec![read]);
    }
    let text = in_one(&read, known.list);
    if how.as_str() == "num" {
        Some(numeric(&text))
    } else if how.as_str() == "str" {
        Some(vec![text])
    } else if how.as_str() == "ip" {
        Some(by_address(&text))
    } else {
        None
    }
}

/// The keys of a sort, each with whether it goes down, and the looks that they go by.
type Keyed = (Vec<(Term, bool)>, Vec<Look>);

/// The keys of a sort, and the columns to look at first.
#[verus_spec(r =>
    ensures
        sort_keys_said(items@, turned) matches Some(by) ==> (r matches Some((keys, looks))
            && keys_told(cols_of(*table), by, keys@, looks@, by.len())),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn sort_keys(items: &[Option<SortKey>], turned: bool, table: &Table) -> Option<Keyed> {
    verus_exec_expr! { { hide(all_said); hide(named_said); hide(looks_at); hide(looked); } };
    let mut keys: Vec<(Term, bool)> = Vec::new();
    let mut looks: Vec<Look> = Vec::new();
    // `- a b` is descending by both, and `-a b` by the first alone.
    let mut held = false;
    let mut i = 0;
    proof_decl! { let ghost (cols, by) = (cols_of(*table), sort_keys_said(items@, turned)->0); }
    proof! { assert(all_said(cols, by, Seq::empty(), 0)) by { reveal(all_said); } }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            held == sign_before(items@, i - 1),
            cols == cols_of(*table),
            by == sort_keys_said(items@, turned)->0,
            sort_keys_said(items@, turned) is Some ==> keys_told(cols, by, keys@, looks@, i as nat),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        proof_decl! { let ghost (told, had, seen) = (sort_keys_said(items@, turned) is Some, keys@, looks@); }
        proof! {
            if told {
                assert(items@[i as int] is Some);
            }
        }
        let Some(item) = &items[i] else {
            return None;
        };
        let down = match item.sign {
            Some(down) => down,
            None => held,
        };
        if item.apart && item.sign.is_some() {
            held = down;
        }
        let down = down != turned;
        let of = one_key(item, table, &mut looks)?;
        proof_decl! { let ghost (terms, more) = (of@, of@.map_values(|t: Term| (t, down))); }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == terms,
                more == terms.map_values(|t: Term| (t, down)),
                keys@ == had + more.take(iter.index() as int),
        ))]
        for key in of {
            keys.push((key, down));
            proof! { assert(more.take(iter.index() as int + 1) =~= more.take(iter.index() as int).push((key, down))); }
        }
        proof! {
            assert(more.take(more.len() as int) =~= more);
            if told {
                let n = i as nat;
                assert(by[n as int] == (item.name@, down));
                assert(more.map_values(|k: (Term, bool)| k.0) =~= terms);
                lemma_look_count(cols, by, n);
                lemma_next_key(cols, by, had, more, n);
                let (before, after) = (look_fields(cols, by, n), look_fields(cols, by, n + 1));
                assert forall|l: int| 0 <= l < looks@.len() implies looks_at(#[trigger] looks@[l], cols, after[l], l) by {
                    if l < seen.len() {
                        assert(looks@[l] == seen[l]);
                        assert(after[l] == before[l]);
                    }
                }
            }
        }
        i += 1;
    }
    if keys.is_empty() {
        proof! {
            if sort_keys_said(items@, turned) is Some {
                lemma_some_start(cols, by, by.len());
            }
        }
        return None;
    }
    Some((keys, looks))
}

/// A table with what some of its columns hold as a whole, in no order.
#[verus_spec(r =>
    ensures
        r.order is Unknown,
        cols_of(r) == cols_of(table),
        r.listed == table.listed,
        exists|texts: Plan| #[trigger] looked_through(table, texts, r, looks@),
)]
fn looked_at(table: Table, looks: Vec<Look>) -> Table {
    let mut texts: Vec<(String, Term)> = Vec::new();
    let mut aggs: Vec<Aggregate> = Vec::new();
    proof_decl! { let ghost (from, all) = (table, looks@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            texts@ =~= Seq::new(iter.index() as nat, |l: int| all[l].text),
            aggs@ =~= Seq::new(iter.index() as nat, |l: int| all[l].agg),
    ))]
    for look in looks {
        texts.push(look.text);
        aggs.push(look.agg);
    }
    proof_decl! { let ghost (set, gathers) = (texts@, aggs@); }
    let plan = table.plan.map(texts);
    proof_decl! { let ghost mid = plan; }
    let order = any_order();
    proof_decl! { let ghost by = Chosen::<By>::chosen(order); }
    let r = Table {
        plan: plan.window(Keys::None, order, Frame::All, aggs),
        columns: table.columns,
        closed: table.closed,
        clock: table.clock,
        arrival: table.arrival,
        order: Running::Unknown,
        listed: table.listed,
    };
    proof! {
        lemma_maps(mid.formal(), from.plan.formal(), set);
        assert(is_node(r.plan.formal(), "window"@, window_fields(mid.formal(), by, gathers))) by {
            let keys = Keys::<Term>::None;
            assert(keys.of() =~= Seq::<Term>::empty());
            assert(seq![("input"@, mid.formal()), ("partition"@, each(keys.of()))] + keys.options() + seq![("order"@, by)]
                + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(gathers))] =~= window_fields(mid.formal(), by, gathers));
        }
        assert(looked_through(from, mid, r, all));
    }
    r
}

verus! {

/// Whether the plan of a table sets the texts of some looks, and then gathers their kinds.
spec fn looked_through(from: Table, texts: Plan, to: Table, looks: Seq<Look>) -> bool {
    &&& maps(
        texts.formal(),
        from.plan.formal(),
        sets(Seq::new(looks.len(), |l: int| looks[l].text)),
        None,
        no_names(),
    )
    &&& runs_by(formal::Json::List(Seq::empty()), Seq::empty())
    &&& is_node(
        to.plan.formal(),
        "window"@,
        window_fields(
            texts.formal(),
            formal::Json::List(Seq::empty()),
            Seq::new(looks.len(), |l: int| looks[l].agg),
        ),
    )
}

/// Whether the keys of a sort are fields, and the column of one is looked at as a whole.
spec fn goes_by_looks(cols: Layout, items: Seq<Option<SortKey>>, turned: bool) -> bool {
    sort_keys_said(items, turned) matches Some(by) && look_fields(cols, by, by.len()).len() > 0
}

/// So the table goes through those with the texts, the kinds and the keys.
#[verifier::spinoff_prover]
proof fn lemma_goes_through(
    from: Table,
    texts: Plan,
    gathered: Table,
    ordered: Table,
    to: Table,
    by: Seq<(Text, bool)>,
    keys: Seq<(Term, bool)>,
    looks: Seq<Look>,
)
    requires
        looked_through(from, texts, gathered, looks),
        gathered.order is Unknown,
        cols_of(gathered) == cols_of(from),
        ordered == (Table { order: ordered.order, ..gathered }),
        ordered.order matches Running::By(all) && all@ == keys,
        pins(ordered, to),
        keys_told(cols_of(from), by, keys, looks, by.len()),
    ensures
        sorted_through(from, to, by),
{
    hide(all_said);
    hide(says_text);
    hide(gives_kind);
    hide(is_gathering);
    let cols = cols_of(from);
    let wrote = Seq::new(looks.len(), |l: int| looks[l].text.1);
    let kinds = Seq::new(
        looks.len(),
        |l: int|
            choose|term: Term| #[trigger]
                gives_kind(term, l) && looks[l].agg.formal() == aggregate_json(
                    kinds_at(l),
                    Agg::Set(term),
                ),
    );
    let fields = look_fields(cols, by, by.len());
    assert forall|l: int| 0 <= l < looks.len() implies gives_kind(#[trigger] kinds[l], l)
        && looks[l].agg.formal() == aggregate_json(kinds_at(l), Agg::Set(kinds[l])) by {
        assert(looks_at(looks[l], cols, fields[l], l));
    }
    lemma_gives_kinds(kinds);
    let with = Table { plan: texts, order: Running::Unknown, ..from };
    let kept = Table { order: Running::Unknown, ..to };
    assert forall|l: int| 0 <= l < fields.len() implies says_text(
        cols,
        #[trigger] fields[l],
        wrote[l],
    ) by {
        assert(looks_at(looks[l], cols, fields[l], l));
    }
    assert(sets(Seq::new(looks.len(), |l: int| looks[l].text)) =~= text_set(wrote)) by {
        assert forall|l: int| 0 <= l < looks.len() implies (#[trigger] looks[l]).text.0@ == text_at(
            l,
        ) by {
            assert(looks_at(looks[l], cols, fields[l], l));
        }
    }
    let aggs = Seq::new(looks.len(), |l: int| looks[l].agg);
    assert forall|p: means::Plan| #[trigger]
        says_plan(gathered.plan.formal(), p) implies is_gathering(p, with.plan.formal(), kinds) by {
        assert forall|k: int| 0 <= k < aggs.len() implies (#[trigger] aggs[k]).formal()
            == aggregate_json(kinds_at(k), Agg::Set(kinds[k])) by {
            let term = kinds[k];
            assert(aggs[k] == looks[k].agg);
        }
        lemma_gathering(gathered.plan.formal(), with.plan.formal(), kinds, aggs, p);
    }
    let held = keys_of(to.order);
    assert(reads_kept(keys, held));
    assert(is_through(from, to, by, with, gathered, kept, wrote, kinds, keys, held));
}

/// And its plan stops where that of the table does.
proof fn lemma_look_carries(from: Table, texts: Plan, gathered: Table, looks: Seq<Look>)
    requires
        looked_through(from, texts, gathered, looks),
    ensures
        rests(gathered.plan.formal(), from.plan.formal()),
{
    letters!["node" "input" "partition" "order" "frame" "aggs"];
    lemma_rests_over(texts.formal(), from.plan.formal());
    lemma_node_rests(
        gathered.plan.formal(),
        "window"@,
        texts.formal(),
        window_fields(
            texts.formal(),
            formal::Json::List(Seq::empty()),
            Seq::new(looks.len(), |l: int| looks[l].agg),
        ),
    );
    lemma_rests_through(gathered.plan.formal(), texts.formal(), from.plan.formal());
}

} // verus!

/// A table in the order of a sort; the flag says whether it goes by what a column holds as a whole.
/// Then its keys are columns from here on where `read` says that a stage reads them, and no later
/// stage works them out again.
#[verus_spec(r =>
    ensures
        match r {
            Ok((to, any)) => {
                &&& to.order is By
                &&& rests(to.plan.formal(), table.plan.formal()) || to.plan == table.plan
                &&& read && goes_by_looks(cols_of(table), items@, turned) ==> any
                    && sorted_through(table, to, sort_keys_said(items@, turned)->0)
            },
            Err(from) => from == table && sort_keys_said(items@, turned) is None,
        },
)]
fn in_order(
    items: &[Option<SortKey>],
    turned: bool,
    read: bool,
    table: Table,
) -> Result<(Table, bool), Table> {
    verus_exec_expr! { { hide(keys_told); hide(looked_through); hide(pins); } };
    #[cfg(test)]
    if items
        .iter()
        .flatten()
        .any(|item| item.how.as_ref().is_some_and(|how| how != "auto"))
    {
        super::untold::note("sort by", "a function of a field");
    }
    let Some((keys, looks)) = sort_keys(items, turned, &table) else {
        return Err(table);
    };
    proof_decl! { let ghost (from, all, seen) = (table, keys@, looks@); }
    if looks.is_empty() {
        proof! { reveal(keys_told); }
        let order = Running::By(keys);
        return Ok((Table { order, ..table }, false));
    }
    let gathered = looked_at(table, looks);
    proof_decl! { let ghost (mid, texts) = (gathered, choose|texts: Plan| #[trigger] looked_through(from, texts, gathered, seen)); }
    let order = Running::By(keys);
    let ordered = Table { order, ..gathered };
    proof_decl! { let ghost with = ordered; }
    proof! { lemma_look_carries(from, texts, mid, seen); }
    if !read {
        #[cfg(test)]
        super::untold::note("sort by", "a field of no known kind, all rows");
        return Ok((ordered, true));
    }
    let to = pin_all(ordered);
    proof! {
        reveal(pins);
        lemma_rests_over(to.plan.formal(), mid.plan.formal());
        lemma_rests_through(to.plan.formal(), mid.plan.formal(), from.plan.formal());
        if let Some(by) = sort_keys_said(items@, turned) {
            lemma_goes_through(from, texts, mid, with, to, by, all, seen);
        }
    }
    Ok((to, true))
}

/// The rows of a `chart` by one field: by its key as `sort` compares a text, and then by the key
/// itself. A time stands by the time.
// unproved(pending #5244)
pub(super) fn charted(name: &str, table: Table) -> Table {
    let read = Term::field(&own(name), None);
    if table.column(name).kind == Kind::Time {
        let order = Running::By(vec![(read, false)]);
        return Table { order, ..table };
    }
    let (look, keys) = look_of(0, read.again());
    let keys = keys.into_iter().chain([read]).map(|key| (key, false));
    let order = Running::By(keys.collect());
    Table {
        order,
        ..looked_at(table, vec![look])
    }
}

/// `sort` by a field that may be a text: the running order, and the first 10000 rows, or as many as
/// it says; 0 is all. Of all the rows nothing is promised: it may be that no stage reads their
/// order, so the keys are no columns, which no run could say of texts that go in a circle.
#[verus_spec(r =>
    requires
        !told_sort(cols_of(table), *of, *sort),
    ensures
        match r {
            Ok(made) => (forall|me: Lowering| #[trigger] carries(me, table, me, made.table))
                && forall|me: Lowering, first: bool| #![trigger stage_said(me, table, me, made.table, *of, first)]
                    of.does == Does::Sort(*sort) ==> stage_said(me, table, me, made.table, *of, first),
            Err(from) => from == table && !told_any_sort(cols_of(table), *of, *sort),
        },
)]
pub(super) fn sorted(
    profile: &Profile,
    of: &Stage,
    sort: &Sort,
    table: Table,
) -> Result<Made, Table> {
    verus_exec_expr! { { hide(rests); hide(sorted_through); } };
    proof! { reveal(told_any_sort); }
    // `limit` wins over a number that stands by itself, wherever they are.
    let Some(limit) = limit_of(of) else {
        return Err(table);
    };
    let number = match (limit, &sort.number) {
        (Some(limit), _) => Some(limit),
        (None, Some(number)) => Some(number.as_str()),
        (None, None) => None,
    };
    let (n, stated) = match number {
        None => (MOST_SORTED, false),
        Some(number) => match count_of(number) {
            Some(n) => (n, true),
            None => return Err(table),
        },
    };
    proof_decl! { let ghost from = table; }
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::question_mark,
            reason = "Verus does not know what `?` gives of an error"
        )
    )]
    let (table, any) = match in_order(sort.keys.as_slice(), sort.turned, n > 0, table) {
        Ok(found) => found,
        Err(table) => return Err(table),
    };
    proof_decl! { let ghost mid = table; }
    proof! {
        if told_any_sort(cols_of(from), *of, *sort) {
            lemma_some_looked(cols_of(from), *of, *sort);
        }
        assert forall|me: Lowering| #[trigger] carries(me, from, me, mid) by {
            lemma_goes_on_itself(me);
            if mid.plan == from.plan {
                lemma_carries_placed(me, from, mid);
            } else {
                lemma_carries_rests(me, from, me, mid);
            }
        }
    }
    if n == 0 {
        let left_out = if any {
            None
        } else {
            Some("an order is written in the stage that reads it")
        };
        proof! {
            assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, mid, *of, first)]
                of.does == Does::Sort(*sort) implies stage_said(me, from, me, mid, *of, first) by {
                lemma_goes_on_itself(me);
                assert(!told_any_sort(cols_of(from), *of, *sort)) by {
                    if told_any_sort(cols_of(from), *of, *sort) {
                        reveal(told_any_sort);
                        lemma_told_keys_any(cols_of(from), *of, *sort);
                    }
                }
            }
        }
        return Ok(Made { table, left_out });
    }
    let order = table.running(profile);
    let limit = limited(n, stated);
    proof_decl! { let ghost (said, most, keys) = (order.formal(), limit.formal(), keys_of(mid.order)); }
    let to = Table {
        plan: table.plan.keep(limit, Keys::None, order),
        ..table
    };
    proof! {
        let none = Seq::<formal::Json>::empty();
        let start = seq![("input"@, mid.plan.formal()), ("n"@, most), ("per"@, formal::Json::List(none))];
        assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
        assert(each(Seq::<Term>::empty()) == formal::Json::List(none)) by {
            assert(each(Seq::<Term>::empty())->List_0 =~= none);
        }
        assert(keeps(to.plan.formal(), mid.plan.formal(), n as nat, none, Lacking::Drop, keys)) by {
            assert(super::firsts::counts(most, n as nat) && runs_by(said, keys));
        }
        let fields = start + seq![("order"@, said)];
        letters!["node" "input" "n" "per" "order"];
        assert forall|me: Lowering| #[trigger] carries(me, from, me, to) by {
            lemma_goes_on_itself(me);
            assert(carries(me, from, me, mid));
            lemma_carries_first(me, mid, me, to, fields);
        }
        assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, to, *of, first)]
            of.does == Does::Sort(*sort) implies stage_said(me, from, me, to, *of, first) by {
            lemma_goes_on_itself(me);
            if told_any_sort(cols_of(from), *of, *sort) {
                lemma_texts_first(me, from, mid, to, *of, first, *sort, keys, n as nat);
            }
        }
    }
    Ok(Made {
        table: to,
        left_out: None,
    })
}

/// `dedup` with a `sortby` of a field that may be a text: the first rows of each key in that order.
// unproved(pending #5244)
pub(super) fn deduped(
    me: &Lowering<'_>,
    of: &Stage,
    dedup: &Dedup,
    table: Table,
) -> Result<Table, Table> {
    if dedup.other || dedup.names.is_empty() || dedup.keys.is_empty() {
        return Err(table);
    }
    let (n, stated) = match dedup.number.as_deref().map(count_of) {
        None => (1, false),
        Some(Some(n)) if n > 0 => (n, true),
        Some(_) => return Err(table),
    };
    let missing = match super::deduped::keeps_empty(of) {
        None => return Err(table),
        Some(true) => Lacking::Alone,
        Some(false) => Lacking::Drop,
    };
    let keys = me.keys_named(&dedup.names, &table);
    let (table, _) = in_order(&dedup.keys, false, true, table)?;
    let order = table.running(me.session.profile());
    Ok(table.with(|plan| plan.keep(limited(n, stated), Keys::by(keys, missing), order)))
}
