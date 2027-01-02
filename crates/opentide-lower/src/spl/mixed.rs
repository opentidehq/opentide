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
use super::meaning::stages::rows::{hex_value, is_hex, sort_number};
#[cfg(verus_keep_ghost)]
use super::mixed_hex::{
    digit_table, hex_digits_of, lemma_char_worth, lemma_hex_value, lemma_place, lemma_plain_read,
    lemma_signed, lemma_sorting, lemma_substring_read, lemma_weights, place_value, place_worth,
    plain_function, pow16, sorting_worth,
};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{
    address_worth, lemma_address, lemma_part_gives, lemma_part_read, part_call, part_value,
    sortable,
};
#[cfg(verus_keep_ghost)]
use super::stages::NUMBER;
#[cfg(verus_keep_ghost)]
use super::text_shapes::in_double;
#[cfg(verus_keep_ghost)]
use super::text_shapes::rest;
#[cfg(verus_keep_ghost)]
use crate::called::made_call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::between;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::unsigned;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use super::pins::pinned;
use super::plain::{Dedup, Sort, SortKey, Stage};
use super::sorted::MOST_SORTED;
use super::stages::numbered;
use super::table::{Kind, Running, Table, number, own, whole};
use super::{Lowering, Made, Why, search};
#[cfg(verus_keep_ghost)]
use crate::called::bare;
use crate::called::{in_ascii_case, plain_call};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_arguments_give, lemma_calls};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Argument, Boxed, Constant, Frame, Keys, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Kind as Cast;
use crate::words::{
    Case, Depends, Dialect, MissingKey as Lacking, OnFailure, Repeats, TextUnit, Truth,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;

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
const ADDRESS_OF_IP: &str =
    r"^[\t-\r ]*\+?(\d+)\.\+?(\d+)\.\+?(\d+)\.\+?(\d+)(?:\.\+?(\d+)\.\+?(\d+))?\z";

/// A whole number as it is mostly written, or no text at all: they go together with every other.
#[verus_verify]
pub(in crate::spl) const PLAIN: &str = r"^(?:0|-?[1-9]\d*)?\z";

/// A hexadecimal number of 14 digits or more, with its sign: from 2^52.
#[verus_verify]
pub(in crate::spl) const LONG_HEX: &str = r"^[\t-\r ]*[+-]?0[xX]0*[1-9a-fA-F][0-9a-fA-F]{13}";

/// The least whole number beside which another is the same double: 2^53.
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
const INFINITE: &str = r"^[iI][nN][fF]";

/// The spellings of the word for an infinite number, which is tied with a [`HUGE`] one.
const SPELLED: [&str; 5] = ["inf", "INF", "Inf", "Infinity", "INFINITY"];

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

/// Whether the number that a text starts with is so large that a double has others as the same one.
// unproved(pending #5244)
fn is_long(of: &Term) -> Predicate {
    let than = |op: Op, n: i64| is(number(numbered(of.again(), 1)), op, whole(n));
    Predicate::some_of(vec![
        than(Op::Ge, LEAST_LONG),
        than(Op::Le, -LEAST_LONG),
        matches(of.again(), LONG_HEX),
    ])
}

/// What kind of text one is, by what it goes together with. None of one that goes with all.
///
/// - `address`: 10.2.0.1, and `padded address`: 010.2.0.1;
/// - `whole`: 10, and `number`: one that is written another way, `10.0`, `1e1`, `010`, `0xA`;
/// - `long`: a whole number as it is mostly written, from 2^53: 9007199254740993 is tied with
///   9007199254740992, and `9007199254740992 a` stands between them. So it does not go together with a
///   `long started` text or a `signed long started` one, which start with a number of that size;
/// - `huge`: one that is too large, `1e400`, with which the five of [`SPELLED`] are tied;
/// - `started`: what starts with a number and goes on, `10 a`, `10.2.0.1:80`;
/// - `signed`: a number that starts with a blank, a plus or a point; `signed started` one that goes on;
/// - `unread`: one that is not read here ([`UNREAD`]), which goes with none;
/// - `early`: what starts with no number and stands before the digits, `-`, `/a`, `(none)`.
// unproved(pending #5244): it goes by patterns.
fn kind(of: &Term) -> Term {
    let has = |pattern: &str| matches(of.again(), pattern);
    let a = |word: &str| Term::text(word);
    let digits = is(of.again(), Op::Lt, Term::text("0")).with("case", Case::Exact);
    let goes_on =
        |short: &str, long: &str| Term::choose(vec![(is_long(of), a(long))], Some(a(short)));
    let signed = Term::choose(
        vec![(has(ALONE), a("signed"))],
        Some(goes_on("signed started", "signed long started")),
    );
    let words = SPELLED.iter().map(|word| a(word)).collect();
    let spelled =
        Predicate::test(of.again(), Op::Eq(None), words, Truth::False).with("case", Case::Exact);
    let whole = Term::choose(vec![(has(PLAIN), a("whole"))], Some(a("number")));
    let padded = vec![(has(PADDED), a("padded address"))];
    let address = Term::choose(padded, Some(a("address")));
    let started = Term::choose(
        vec![
            (has(SIGNED), signed),
            (Predicate::all(vec![has(ALONE), has(HUGE)]), a("huge")),
            (has(ALONE), a("number")),
        ],
        Some(goes_on("started", "long started")),
    );
    Term::choose(
        vec![
            (Predicate::all(vec![has(PLAIN), is_long(of)]), a("long")),
            (has(DIGITS), whole),
            (has(PLAIN), Term::constant(Constant::Missing)),
            (has(UNREAD), a("unread")),
            (has(MISSPELLED), a("unread")),
            (spelled, of.again()),
            (has(ADDRESS), address),
            (Predicate::present(numbered(of.again(), 1)), started),
            (digits, a("early")),
        ],
        None,
    )
}

/// Whether a column has one of these [`kind`]s.
// unproved(pending #5244)
fn has_kind(kinds: &Term, words: &[&str]) -> Predicate {
    let words = words.iter().map(|word| Term::text(word)).collect();
    let is = Predicate::test(Term::element("kind"), Op::Eq(None), words, Truth::False)
        .with("case", Case::Exact);
    Predicate::some(kinds.again(), "kind", is)
}

/// Whether a column has a text that starts with a number and goes on behind it, of the [`kind`]s it
/// has.
// unproved(pending #5244)
fn goes_on(kinds: &Term) -> Predicate {
    has_kind(
        kinds,
        &[
            "started",
            "long started",
            "signed started",
            "signed long started",
        ],
    )
}

/// Whether a column has two kinds whose order goes in a circle, of the [`kind`]s it has.
// unproved(pending #5244)
fn mixes(kinds: &Term) -> Predicate {
    let has = |words: &[&str]| has_kind(kinds, words);
    let both = |one: &str, others: &[&str]| Predicate::all(vec![has(&[one]), has(others)]);
    let signed = ["signed started", "signed long started"];
    let besides = [
        &["number", "huge", "started", "long started", "signed"][..],
        &signed,
    ]
    .concat();
    let beside_started = [&["number", "huge", "signed"][..], &signed].concat();
    // A text may stand between `1e400` and `inf`, or between `INF` and `inf`, which are tied.
    let tied = SPELLED.iter().enumerate().map(|(at, word)| {
        let others = [&SPELLED[at + 1..], &["huge", "signed"]].concat();
        both(word, &others)
    });
    let circles = vec![
        has(&["unread"]),
        both("address", &besides),
        both("padded address", &besides),
        // `010.0.0.1` is before 10, which is before 10.0.0.1, and the two addresses are tied.
        both("padded address", &["whole", "long"]),
        both("started", &beside_started),
        both("long started", &beside_started),
        both(
            "early",
            &["signed", "signed started", "signed long started"],
        ),
        both("signed started", &["number", "huge", "signed"]),
        both("signed long started", &["number", "huge", "signed"]),
        both("long", &["long started", "signed long started"]),
    ];
    Predicate::some_of(circles.into_iter().chain(tied).collect())
}

/// The place of a text in an order that is not known: the same for the same text.
// unproved(pending #5244)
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
// unproved(pending #5244)
fn natural(of: &Term, mixed: Predicate, more: Predicate) -> [Term; 4] {
    let before = |text: &str| is(of.again(), Op::Lt, Term::text(text)).with("case", Case::Exact);
    let counts = || Predicate::present(numbered(of.again(), 1));
    let mut places = vec![
        (
            Predicate::not(Predicate::present(of.again())),
            Term::constant(Constant::Missing),
        ),
        (mixed, unknown_place(of)),
    ];
    let has = |pattern: &str| matches(of.again(), pattern);
    let size = vec![(has(NEGATIVE), whole(1)), (has(HUGE), whole(4))];
    places.push((counts(), Term::choose(size, Some(whole(3)))));
    // `-:` is after each minus that a digit follows.
    places.push((before("-:"), whole(0)));
    places.push((before("0"), whole(2)));
    let place = Term::choose(places, Some(whole(5)));
    // After `10`, and before 11.
    let half = Term::constant(Constant::Real(0.5));
    let first = Term::call("add", vec![number(part(of, ADDRESS, 1)), half]);
    let size = Term::choose(vec![(has(ADDRESS), first)], Some(sorting_number(of)));
    let address = address(of);
    let long = Predicate::all(vec![has(PLAIN), is_long(of)]);
    let ties = Predicate::some_of(vec![long, Predicate::not(more)]);
    let alone = Predicate::all(vec![counts(), ties]);
    let text = Term::choose(vec![(alone, Term::text("1"))], Some(of.again()));
    [place, size, address, text]
}

/// The keys of `sort num(…)`: the number that a text starts with. What starts with none is after
/// the numbers, in both directions, by the text. The place of an [`UNREAD`] one is not known.
// unproved(pending #5244)
fn numeric(of: &Term) -> [Term; 3] {
    let has = |pattern: &str| matches(of.again(), pattern);
    let infinite = || Predicate::some_of(vec![has(HUGE), has(INFINITE)]);
    let counts = || {
        let number = Predicate::present(numbered(of.again(), 1));
        Predicate::some_of(vec![number, has(INFINITE)])
    };
    let size = Term::choose(vec![(infinite(), whole(1))], Some(whole(0)));
    let place = Term::choose(
        vec![(has(UNREAD), unknown_place(of)), (counts(), size)],
        Some(Term::constant(Constant::Missing)),
    );
    let size = Term::choose(
        vec![(has(UNREAD), Term::constant(Constant::Missing))],
        Some(sorting_number(of)),
    );
    let text = Term::choose(vec![(counts(), Term::text(""))], Some(of.again()));
    [place, size, text]
}

/// The keys of `sort ip(…)`: the addresses by their numbers, of which the shorter of two that begin
/// alike is first, and then the others by the text.
// unproved(pending #5244)
fn by_address(of: &Term) -> [Term; 2] {
    let is_one = || matches(of.again(), ADDRESS_OF_IP);
    let numbers = |upto: u32| {
        let all = (1..=upto).map(|group| number(part(of, ADDRESS_OF_IP, group)));
        Term::call("list", all.collect())
    };
    let six = Predicate::present(part(of, ADDRESS_OF_IP, 5));
    let all = Term::choose(vec![(six, numbers(6)), (is_one(), numbers(4))], None);
    let none = Term::constant(Constant::Missing);
    let text = Term::choose(vec![(is_one(), none)], Some(of.again()));
    [all, text]
}

/// A column that is looked at as a whole before it is put in order.
struct Look {
    /// The name that its text gets, and the text.
    text: (String, Term),
    /// The name of the kinds of texts it has.
    kinds: String,
    /// What gathers them.
    agg: Aggregate,
}

impl Look {
    /// A look at a value as a text, by its number among those of a stage, and the keys that go by it.
    // unproved(pending #5244)
    fn of(at: usize, of: Term) -> (Self, [Term; 4]) {
        let (name, kinds) = (format!("$text{at}"), format!("$kinds{at}"));
        let (text, had) = (Term::field(&name, None), Term::field(&kinds, None));
        let look = Self {
            agg: Aggregate::new(&kinds, Agg::Set(kind(&text))),
            text: (name, Term::call("cast", vec![of]).with("to", "string")),
            kinds,
        };
        (look, natural(&text, mixes(&had), goes_on(&had)))
    }
}

/// The order of a sort, and the columns to look at first.
// unproved(pending #5244)
fn sort_keys(
    items: &[Option<SortKey>],
    turned: bool,
    table: &Table,
) -> Option<(Running, Vec<Look>)> {
    let (mut keys, mut looks) = (Vec::new(), Vec::new());
    // `- a b` is descending by both, and `-a b` by the first alone.
    let mut held = false;
    for item in items {
        let item = item.as_ref()?;
        let down = item.sign.unwrap_or(held);
        if item.apart && item.sign.is_some() {
            held = down;
        }
        let known = table.column(&item.name);
        let read = table.read(&item.name);
        let how = item.how.as_deref().unwrap_or("auto");
        // Several values are one text, a line feed between them.
        let text = || {
            let field = read.again();
            if known.list { in_lines(field) } else { field }
        };
        let of = match how {
            _ if known.kind == Kind::Time => vec![read],
            "num" | "auto" if known.kind == Kind::Num => vec![read],
            "num" => numeric(&text()).into(),
            "str" => vec![text()],
            "ip" => by_address(&text()).into(),
            "auto" => {
                let (look, of) = Look::of(looks.len(), text());
                looks.push(look);
                of.into()
            }
            _ => return None,
        };
        keys.extend(of.into_iter().map(|key| (key, down != turned)));
    }
    (!keys.is_empty()).then_some((Running::By(keys), looks))
}

/// A table in the order of a sort, and the columns that it reads of a node that looks at the whole
/// column first.
// unproved(pending #5244)
fn in_order(
    items: &[Option<SortKey>],
    turned: bool,
    table: Table,
) -> Result<(Table, Vec<String>), Table> {
    #[cfg(test)]
    super::untold::note("sort by", "a field of no known kind");
    let Some((order, looks)) = sort_keys(items, turned, &table) else {
        return Err(table);
    };
    let reads = looks
        .iter()
        .flat_map(|look| [look.text.0.clone(), look.kinds.clone()])
        .collect();
    let table = looked_at(table, looks);
    Ok((Table { order, ..table }, reads))
}

/// A table with what some of its columns hold as a whole.
// unproved(pending #5244)
fn looked_at(table: Table, looks: Vec<Look>) -> Table {
    if looks.is_empty() {
        return table;
    }
    let all = Keys::by(Vec::new(), Lacking::Same);
    let (texts, aggs) = looks.into_iter().map(|look| (look.text, look.agg)).unzip();
    table.with(|plan| {
        plan.map(texts)
            .window(all, search::any_order(), Frame::All, aggs)
    })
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
    let (look, keys) = Look::of(0, read.again());
    let keys = keys.into_iter().chain([read]).map(|key| (key, false));
    let order = Running::By(keys.collect());
    Table {
        order,
        ..looked_at(table, vec![look])
    }
}

/// `sort` by a field that may be a text: the running order, and the first 10000 rows, or as many as
/// it says; 0 is all.
// unproved(pending #5244)
pub(super) fn sorted(
    profile: &Profile,
    of: &Stage,
    sort: &Sort,
    table: Table,
) -> Result<Made, Table> {
    // `limit` wins over a number that stands by itself, wherever they are.
    let Some(limit) = limit_of(of) else {
        return Err(table);
    };
    let (n, stated) = match limit.or(sort.number.as_deref()).map(count_of) {
        None => (MOST_SORTED, false),
        Some(Some(n)) => (n, true),
        Some(None) => return Err(table),
    };
    let (table, looks) = in_order(&sort.keys, sort.turned, table)?;
    if n == 0 {
        let left_out = looks
            .is_empty()
            .then_some("an order is written in the stage that reads it");
        return Ok(Made { table, left_out });
    }
    // The keys are columns from here on, and no later stage works them out again.
    let table = pinned(table, &looks);
    let order = table.running(profile);
    Ok(table
        .with(|plan| plan.keep(limited(n, stated), Keys::None, order))
        .into())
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
    let (table, looks) = in_order(&dedup.keys, false, table)?;
    let table = pinned(table, &looks);
    let order = table.running(me.session.profile());
    Ok(table.with(|plan| plan.keep(limited(n, stated), Keys::by(keys, missing), order)))
}
