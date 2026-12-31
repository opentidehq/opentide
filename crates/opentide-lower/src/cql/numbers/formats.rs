//! `format()`: the text there is between the conversions, and each value as its
//! conversion writes it, put together by `concat`.
//!
//! What is proved: a call of `format()` is worth what `meaning`'s `format_given` says
//! of it, and is the vendor's where that says nothing ([`Lowerer::format_term`],
//! [`Lowerer::format_value`]). The format may be a saved search's parameter: its
//! default, or `*` where the vendor says so or it has none. The whole numbers are
//! written by [`super::format_numbers`].
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::{Call, Given, Kind};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    all_texts, between, call, function, group_text, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term as evaluated};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{fraction, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_open_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, joined, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
use vstd::prelude::*;

use crate::called::concat;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_arguments_give, lemma_call_worth, lemma_called, lemma_calls,
    lemma_option, made_call,
};
use crate::form::Value as _;
use crate::form::{Choice, Constant, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads, call_json, each, lemma_open_read, lemma_read_term, open_json, open_object, put_in,
    says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{any, term};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_constant_worth, lemma_text_worth, true_when, worth};
use crate::words::TextUnit as Unit;

use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::vendors_worth;
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
use super::super::given::listed;
#[cfg(verus_keep_ghost)]
use super::super::meaning::format::{
    Conversion, Written, conversion, flag_run, followed, format_given, format_of, formatted,
    is_said, one_written,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::listed_fields;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, args_of, field, literal, literal_of, open_name, other, parameter_text,
};
#[cfg(verus_keep_ghost)]
use super::super::seen::{Place, lemma_field_seen, one_string};
use super::super::steps::given;
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::super::texts::{fields_of, strings};
use super::super::{Columns, Lowerer};
use super::format_numbers::Numbered;
#[cfg(verus_keep_ghost)]
use super::format_numbers::{
    lemma_one_written, missing_reading, number_unsaid, number_value, shapes,
};

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// What a call of `format()` gives under the other reading of `parameter_default`,
/// which says `*` for a parameter that has a default.
#[verus_verify]
#[derive(Clone, Copy)]
pub(in crate::cql) enum Otherwise {
    /// No parameter has a default: the same.
    Same,
    /// A field is the default of one: the call is the vendor's.
    Boxed,
    /// Only the format is the default of one: then it writes `*`.
    Star,
}

/// What a call of `format()` is lowered to.
#[verus_verify]
pub(in crate::cql) enum Formatted {
    /// Nothing is said of the call: it is the vendor's. But where the format is the
    /// default of a parameter and the vendor says `*`, it writes that.
    Unsaid(bool),
    /// The value, what the other reading of the defaults gives, and, where a number
    /// is written, where nothing is said of it.
    Said(Term, Otherwise, Option<Predicate>),
}

/// A specification as it is read off a format. A number that is written is `None`
/// where it is past `usize`.
#[expect(
    clippy::option_option,
    reason = "not written, or written and past `usize`"
)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one mark of a specification"
)]
#[verus_verify]
pub(in crate::cql) struct Specified {
    position: Option<Option<usize>>,
    previous: bool,
    flagged: bool,
    zero: bool,
    comma: bool,
    stray: bool,
    width: Option<Option<usize>>,
    precision: Option<Option<usize>>,
    short: bool,
    letter: char,
    end: usize,
}

verus! {

// ---- Reading a specification
/// Whether a flag is one that no conversion here has.
spec fn a_stray_flag(flags: Text) -> bool {
    exists|i: int| 0 <= i < flags.len() && #[trigger] flags[i] != '0' && flags[i] != ','
}

/// Whether a number as it is read is the number that the meaning reads.
spec fn number_read(r: Option<Option<usize>>, m: Option<nat>) -> bool {
    match r {
        None => m is None,
        Some(Some(v)) => m == Some(v as nat),
        Some(None) => m matches Some(n) && n > usize::MAX,
    }
}

/// Whether a specification as it is read is the one that the meaning reads.
spec fn read_as(c: Specified, m: Conversion) -> bool {
    &&& number_read(c.position, m.position)
    &&& number_read(c.width, m.width)
    &&& number_read(c.precision, m.precision)
    &&& c.previous == m.previous
    &&& c.short == m.short
    &&& c.letter == m.letter
    &&& c.end == m.end
    &&& c.flagged == (m.flags.len() > 0)
    &&& c.zero == m.flags.contains('0')
    &&& c.comma == m.flags.contains(',')
    &&& c.stray == a_stray_flag(m.flags)
}

/// What is skipped in two steps is skipped in one.
proof fn lemma_skipped(f: Text, a: int, b: int)
    requires
        0 <= a,
        0 <= b,
        a + b <= f.len(),
    ensures
        f.skip(a).skip(b) == f.skip(a + b),
        f.skip(a).take(b) == f.subrange(a, a + b),
{
    assert(f.skip(a).skip(b) =~= f.skip(a + b));
    assert(f.skip(a).take(b) =~= f.subrange(a, a + b));
}

/// Where the digits from `at` on end, and the number they write.
fn digits_at(f: &[char], at: usize) -> (r: (usize, Option<usize>))
    requires
        at <= f@.len(),
    ensures
        at <= r.0 <= f@.len(),
        (r.0 - at) as nat == leading(f@.skip(at as int)),
        r.1 matches Some(v) ==> v as nat == digits_value(f@.subrange(at as int, r.0 as int)),
        r.1 is None ==> digits_value(f@.subrange(at as int, r.0 as int)) > usize::MAX,
{
    let mut end = at;
    let mut value: Option<usize> = Some(0);
    proof {
        assert(f@.subrange(at as int, at as int) =~= Seq::empty());
    }
    while end < f.len() && '0' <= f[end] && f[end] <= '9'
        invariant
            at <= end <= f@.len(),
            leading(f@.skip(at as int)) == (end - at) as nat + leading(f@.skip(end as int)),
            value matches Some(v) ==> v as nat == digits_value(f@.subrange(at as int, end as int)),
            value is None ==> digits_value(f@.subrange(at as int, end as int)) > usize::MAX,
        decreases f@.len() - end,
    {
        proof {
            assert(f@.skip(end as int).skip(1) =~= f@.skip(end + 1));
            assert(f@.subrange(at as int, end + 1).drop_last() =~= f@.subrange(
                at as int,
                end as int,
            ));
            assert(f@.subrange(at as int, end + 1).last() == f@[end as int]);
        }
        let digit = (f[end] as u32 - '0' as u32) as usize;
        value =
        match value {
            Some(v) => match v.checked_mul(10) {
                Some(tens) => tens.checked_add(digit),
                None => None,
            },
            None => None,
        };
        end += 1;
    }
    proof {
        assert(leading(f@.skip(end as int)) == 0);
    }
    (end, value)
}

/// What stands between two places is what stands at the places between them.
proof fn lemma_flags(f: Text, at: int, end: int)
    requires
        0 <= at <= end <= f.len(),
    ensures
        f.subrange(at, end).contains('0') == exists|j: int| at <= j < end && #[trigger] f[j] == '0',
        f.subrange(at, end).contains(',') == exists|j: int| at <= j < end && #[trigger] f[j] == ',',
        a_stray_flag(f.subrange(at, end)) == exists|j: int|
            at <= j < end && #[trigger] f[j] != '0' && f[j] != ',',
{
    let flags = f.subrange(at, end);
    assert forall|j: int| at <= j < end implies flags[j - at] == #[trigger] f[j] by {}
    assert forall|i: int| 0 <= i < flags.len() implies #[trigger] flags[i] == f[at + i] by {}
    if flags.contains('0') {
        let i = choose|i: int| 0 <= i < flags.len() && flags[i] == '0';
        assert(f[at + i] == '0');
    }
    if exists|j: int| at <= j < end && #[trigger] f[j] == '0' {
        let j = choose|j: int| at <= j < end && #[trigger] f[j] == '0';
        assert(flags[j - at] == '0');
    }
    if flags.contains(',') {
        let i = choose|i: int| 0 <= i < flags.len() && flags[i] == ',';
        assert(f[at + i] == ',');
    }
    if exists|j: int| at <= j < end && #[trigger] f[j] == ',' {
        let j = choose|j: int| at <= j < end && #[trigger] f[j] == ',';
        assert(flags[j - at] == ',');
    }
    if a_stray_flag(flags) {
        let i = choose|i: int|
            0 <= i < flags.len() && #[trigger] flags[i] != '0' && flags[i] != ',';
        assert(f[at + i] != '0');
    }
    if exists|j: int| at <= j < end && #[trigger] f[j] != '0' && f[j] != ',' {
        let j = choose|j: int| at <= j < end && #[trigger] f[j] != '0' && f[j] != ',';
        assert(flags[j - at] != '0');
    }
}

/// Where the flags from `at` on end, and which they are: a `0`, a `,`, another.
#[verifier::spinoff_prover]
fn flags_at(f: &[char], at: usize) -> (r: (usize, bool, bool, bool))
    requires
        at <= f@.len(),
    ensures
        at <= r.0 <= f@.len(),
        (r.0 - at) as nat == flag_run(f@.skip(at as int)),
        r.1 == f@.subrange(at as int, r.0 as int).contains('0'),
        r.2 == f@.subrange(at as int, r.0 as int).contains(','),
        r.3 == a_stray_flag(f@.subrange(at as int, r.0 as int)),
{
    let mut end = at;
    let mut zero = false;
    let mut comma = false;
    let mut stray = false;
    while end < f.len() && (f[end] == '-' || f[end] == '#' || f[end] == '+' || f[end] == ' '
        || f[end] == '0' || f[end] == ',' || f[end] == '(')
        invariant
            at <= end <= f@.len(),
            flag_run(f@.skip(at as int)) == (end - at) as nat + flag_run(f@.skip(end as int)),
            zero == exists|j: int| at <= j < end && #[trigger] f@[j] == '0',
            comma == exists|j: int| at <= j < end && #[trigger] f@[j] == ',',
            stray == exists|j: int| at <= j < end && #[trigger] f@[j] != '0' && f@[j] != ',',
        decreases f@.len() - end,
    {
        proof {
            assert(f@.skip(end as int).skip(1) =~= f@.skip(end + 1));
        }
        let c = f[end];
        if c == '0' {
            zero = true;
        } else if c == ',' {
            comma = true;
        } else {
            stray = true;
        }
        end += 1;
    }
    proof {
        lemma_flags(f@, at as int, end as int);
        assert(flag_run(f@.skip(end as int)) == 0);
    }
    (end, zero, comma, stray)
}

/// Whether an argument is named by `n$` at `at`.
spec fn is_named(f: Text, at: nat) -> bool {
    let rest = f.skip(at as int);
    let digits = leading(rest);
    digits > 0 && digits < rest.len() && rest[digits as int] == '$'
}

/// Where the flags of the specification at `at` start.
spec fn flags_start(f: Text, at: nat) -> nat {
    if is_named(f, at) {
        at + leading(f.skip(at as int)) + 1
    } else if at < f.len() && f[at as int] == '<' {
        at + 1
    } else {
        at
    }
}

/// The `n$` or `<` at the start: the argument it names, and where the flags start.
#[expect(clippy::option_option, reason = "not written, or written and past `usize`")]
fn argument_at(f: &[char], at: usize) -> (r: (usize, Option<Option<usize>>, bool))
    requires
        at <= f@.len(),
    ensures
        at <= r.0 <= f@.len(),
        r.0 == flags_start(f@, at as nat),
        r.1 is Some == is_named(f@, at as nat),
        number_read(
            r.1,
            if is_named(f@, at as nat) {
                Some(digits_value(f@.skip(at as int).take(leading(f@.skip(at as int)) as int)))
            } else {
                None
            },
        ),
        r.2 == (at < f@.len() && f@[at as int] == '<'),
{
    let len = f.len();
    let (digits_end, number) = digits_at(f, at);
    proof {
        lemma_skipped(f@, at as int, (digits_end - at) as int);
    }
    let named = digits_end > at && digits_end < len && f[digits_end] == '$';
    let previous = at < len && f[at] == '<';
    let start = if named {
        digits_end + 1
    } else if previous {
        at + 1
    } else {
        at
    };
    let position = if named {
        Some(number)
    } else {
        None
    };
    (start, position, previous)
}

/// The precision that stands at `at`, where there is a point, and what is after it.
#[expect(clippy::option_option, reason = "not written, or written and past `usize`")]
fn precision_at(f: &[char], at: usize) -> (r: (usize, Option<Option<usize>>))
    requires
        at <= f@.len(),
    ensures
        at <= r.0 <= f@.len(),
        ({
            let pointed = f@.skip(at as int);
            let dotted = pointed.len() > 0 && pointed[0] == '.';
            let precise = leading(pointed.skip(1));
            &&& r.0 - at == if dotted {
                precise + 1
            } else {
                0
            }
            &&& dotted ==> number_read(r.1, Some(digits_value(f@.subrange(at + 1, r.0 as int))))
            &&& !dotted ==> r.1 is None
        }),
{
    if at < f.len() && f[at] == '.' {
        let (end, value) = digits_at(f, at + 1);
        proof {
            lemma_skipped(f@, at as int, 1);
            lemma_skipped(f@, at + 1, end - (at + 1));
        }
        (end, Some(value))
    } else {
        (at, None)
    }
}

/// The specification that the meaning reads, by the places its pieces end at.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_conversion(f: Text, at: nat, start: nat, sized: nat, pointed: nat, measured: nat)
    requires
        at <= start <= sized <= pointed <= measured <= f.len(),
        start == flags_start(f, at),
        sized - start == flag_run(f.skip(start as int)),
        pointed - sized == leading(f.skip(sized as int)),
        measured - pointed == if f.skip(pointed as int).len() > 0 && f.skip(pointed as int)[0]
            == '.' {
            leading(f.skip(pointed as int).skip(1)) + 1
        } else {
            0
        },
    ensures
        ({
            let short = measured < f.len() && f[measured as int] == 'h';
            let letter_at: nat = if short {
                measured + 1
            } else {
                measured
            };
            let rest = f.skip(at as int);
            conversion(f, at) == if letter_at >= f.len() {
                None
            } else {
                Some(
                    Conversion {
                        position: if is_named(f, at) {
                            Some(digits_value(rest.take(leading(rest) as int)))
                        } else {
                            None
                        },
                        previous: at < f.len() && f[at as int] == '<',
                        flags: f.subrange(start as int, sized as int),
                        width: if pointed > sized {
                            Some(digits_value(f.subrange(sized as int, pointed as int)))
                        } else {
                            None
                        },
                        precision: if pointed < f.len() && f[pointed as int] == '.' {
                            Some(digits_value(f.subrange(pointed as int + 1, measured as int)))
                        } else {
                            None
                        },
                        short,
                        letter: f[letter_at as int],
                        end: letter_at + 1,
                    },
                )
            }
        }),
{
    hide(leading);
    hide(flag_run);
    hide(digits_value);
    reveal(conversion);
    lemma_skipped(f, at as int, (start - at) as int);
    lemma_skipped(f, start as int, (sized - start) as int);
    lemma_skipped(f, sized as int, (pointed - sized) as int);
    lemma_skipped(f, pointed as int, (measured - pointed) as int);
    if pointed < f.len() && f[pointed as int] == '.' {
        lemma_skipped(f, pointed as int, 1);
        lemma_skipped(f, pointed as int + 1, measured - (pointed + 1));
    }
    if measured < f.len() && f[measured as int] == 'h' {
        lemma_skipped(f, measured as int, 1);
    } else {
        assert(f.skip(measured as int).skip(0) =~= f.skip(measured as int));
    }
}

/// The specification that stands after a `%` at `at - 1`.
#[verifier::spinoff_prover]
fn conversion_at(f: &[char], at: usize) -> (r: Option<Specified>)
    requires
        at <= f@.len(),
    ensures
        r is None <==> conversion(f@, at as nat) is None,
        r matches Some(c) ==> read_as(c, conversion(f@, at as nat)->0) && at < c.end <= f@.len(),
{
    let len = f.len();
    let (start, position, previous) = argument_at(f, at);
    let (sized, zero, comma, stray) = flags_at(f, start);
    let (pointed, width) = digits_at(f, sized);
    let (measured, precision) = precision_at(f, pointed);
    proof {
        lemma_conversion(
            f@,
            at as nat,
            start as nat,
            sized as nat,
            pointed as nat,
            measured as nat,
        );
    }
    let short = measured < len && f[measured] == 'h';
    let letter_at = if short {
        measured + 1
    } else {
        measured
    };
    if letter_at >= len {
        return None;
    }
    Some(
        Specified {
            position,
            previous,
            flagged: sized > start,
            zero,
            comma,
            stray,
            width: if pointed > sized {
                Some(width)
            } else {
                None
            },
            precision,
            short,
            letter: f[letter_at],
            end: letter_at + 1,
        },
    )
}

/// Whether a number that is written is one that a call may write.
#[expect(clippy::ref_option, reason = "Verus matches on the reference")]
#[expect(clippy::option_option, reason = "not written, or written and past `usize`")]
fn is_sized(of: &Option<Option<usize>>) -> (r: bool)
    ensures
        r == (*of matches Some(n) ==> (n matches Some(v) && v <= 0x7fff_ffff)),
{
    match of {
        None => true,
        Some(None) => false,
        Some(Some(v)) => *v <= 0x7fff_ffff,
    }
}

/// Whether a specification is one that has a meaning.
fn is_told(c: &Specified) -> (r: bool)
    ensures
        forall|m: Conversion| #[trigger] read_as(*c, m) ==> r == is_said(m),
{
    let only = !c.stray;
    proof {
        assert forall|m: Conversion| #[trigger] read_as(*c, m) implies only == forall|i: int|
            0 <= i < m.flags.len() ==> (#[trigger] m.flags[i] == '0' || m.flags[i] == ',') by {}
    }
    if !only || c.zero != c.width.is_some() || !is_sized(&c.width) || !is_sized(&c.precision) {
        false
    } else if c.letter == 's' {
        !c.flagged && !c.short
    } else if c.letter == 'd' || c.letter == 'i' {
        c.precision.is_none()
    } else {
        (c.letter == 'x' || c.letter == 'X') && c.precision.is_none() && !c.comma
    }
}

/// What a `%` that is not `%%` or `%n` asks for.
enum Asks {
    /// Nothing is said of it.
    Unsaid,
    /// A whole number: the field, what is asked of it, whether it moves on to the
    /// next argument, and where the format goes on.
    Number(usize, Numbered, bool, usize),
    /// A `%s`: the field, the most of it that is taken, whether it moves on to the
    /// next argument, and where the format goes on.
    Text(usize, Option<usize>, bool, usize),
}

// ---- What the parts write
/// A part of the text: what the query writes, or a field as `%s` writes it, with
/// the most of it that is taken.
#[cfg(verus_keep_ghost)]
ghost enum Shown {
    Plain(Text),
    Field(int, Option<nat>),
    Number(int, Numbered),
}

/// Whether a part names a field that there is.
spec fn in_range(names: Seq<String>, p: Shown) -> bool {
    &&& p matches Shown::Field(i, _) ==> 0 <= i < names.len()
    &&& p matches Shown::Number(i, _) ==> 0 <= i < names.len()
}

/// The value of the term of a part.
spec fn part_value(q: Asked, names: Seq<String>, p: Shown) -> Value {
    match p {
        Shown::Plain(t) => Value::Str(t),
        Shown::Field(i, most) => taken_of(field(q, names[i]@), most),
        Shown::Number(i, sh) => number_value(sh, field(q, names[i]@)),
    }
}

/// Whether nothing is said of what a part writes.
spec fn part_unsaid(q: Asked, names: Seq<String>, p: Shown) -> bool {
    p matches Shown::Number(i, sh) && number_unsaid(sh, field(q, names[i]@))
}

/// Whether nothing is said of what one of some parts writes.
spec fn any_unsaid(q: Asked, names: Seq<String>, done: Seq<Shown>) -> bool {
    exists|i: int| 0 <= i < done.len() && part_unsaid(q, names, #[trigger] done[i])
}

/// Which of the readings of a missing value the run has.
spec fn reading_of(e: Env) -> nat {
    (e.opened)(open_name("format_missing"@)).nth
}

/// What a part writes.
spec fn part_written(q: Asked, names: Seq<String>, p: Shown) -> Written {
    match p {
        Shown::Plain(t) => Written::Said(t),
        Shown::Field(i, most) => {
            let v = field(q, names[i]@);
            match as_text(v) {
                None => {
                    let nth = reading_of(q.env);
                    if nth == 1 {
                        Written::Said(Seq::empty())
                    } else if nth == 2 {
                        Written::Said(seq!['n', 'u', 'l', 'l'])
                    } else {
                        Written::Nothing
                    }
                },
                Some(t) => Written::Said(
                    match most {
                        Some(most) => between(t, TextUnit::Utf16, 0, most as int),
                        None => t,
                    },
                ),
            }
        },
        Shown::Number(i, sh) => if number_unsaid(sh, field(q, names[i]@)) {
            Written::Vendor
        } else {
            match as_text(number_value(sh, field(q, names[i]@))) {
                Some(t) => Written::Said(t),
                None => missing_reading(q.env),
            }
        },
    }
}

/// What some parts write, one after another.
spec fn all_written(q: Asked, names: Seq<String>, done: Seq<Shown>) -> Written
    decreases done.len(),
{
    if done.len() == 0 {
        Written::Said(Seq::empty())
    } else {
        followed(all_written(q, names, done.drop_last()), part_written(q, names, done.last()))
    }
}

/// The parts with the pending text of the query after them.
spec fn flushed(done: Seq<Shown>, plain: Text) -> Seq<Shown> {
    if plain.len() == 0 {
        done
    } else {
        done.push(Shown::Plain(plain))
    }
}

/// It does not matter which parts of a text are put together first.
proof fn lemma_followed_assoc(a: Written, b: Written, c: Written)
    ensures
        followed(followed(a, b), c) == followed(a, followed(b, c)),
{
    if a is Said && b is Said && c is Said {
        assert((a->0 + b->0) + c->0 =~= a->0 + (b->0 + c->0));
    }
}

/// Nothing before a text leaves it as it is.
proof fn lemma_followed_nothing(a: Written)
    ensures
        followed(a, Written::Said(Seq::empty())) == a,
        followed(Written::Said(Seq::empty()), a) == a,
{
    if a is Said {
        assert(a->0 + Seq::<char>::empty() =~= a->0);
        assert(Seq::<char>::empty() + a->0 =~= a->0);
    }
}

/// What the format from a place on leaves to be said, after the parts that are done.
#[verifier::opaque]
spec fn so_far(
    f: Text,
    names: Seq<String>,
    done: Seq<Shown>,
    plain: Text,
    at: nat,
    next: nat,
    last: Option<nat>,
) -> bool {
    forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), 0, 0, None) == followed(
            followed(all_written(q, names, done), Written::Said(plain)),
            formatted(q, f, fields_of(q, names), at, next, last),
        )
}

/// The meaning says nothing of the format from a place on, whatever is asked.
#[verifier::opaque]
spec fn silent_at(f: Text, names: Seq<String>, at: nat, next: nat, last: Option<nat>) -> bool {
    forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), at, next, last) == Written::Vendor
}

/// The format from a place on is what a part writes, and the format from where it goes on.
#[verifier::opaque]
spec fn shows_at(
    f: Text,
    names: Seq<String>,
    at: nat,
    next: nat,
    last: Option<nat>,
    p: Shown,
    then: nat,
    after_next: nat,
    after_last: Option<nat>,
) -> bool {
    forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), at, next, last) == followed(
            part_written(q, names, p),
            formatted(q, f, fields_of(q, names), then, after_next, after_last),
        )
}

/// The meaning of the whole format is what these parts write, whatever is asked.
#[verifier::opaque]
spec fn all_said(f: Text, names: Seq<String>, all: Seq<Shown>) -> bool {
    forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), 0, 0, None) == all_written(q, names, all)
}

/// Nothing is done at the start.
proof fn lemma_start(f: Text, names: Seq<String>)
    ensures
        so_far(f, names, Seq::empty(), Seq::empty(), 0, 0, None),
{
    reveal(so_far);
    assert forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), 0, 0, None) == followed(
            followed(all_written(q, names, Seq::empty()), Written::Said(Seq::empty())),
            formatted(q, f, fields_of(q, names), 0, 0, None),
        ) by {
        lemma_followed_nothing(Written::Said(Seq::empty()));
        lemma_followed_nothing(formatted(q, f, fields_of(q, names), 0, 0, None));
    }
}

/// A character of the query's text is said after those before it.
proof fn lemma_plain_step(
    f: Text,
    names: Seq<String>,
    done: Seq<Shown>,
    plain: Text,
    at: nat,
    then: nat,
    c: char,
    next: nat,
    last: Option<nat>,
)
    requires
        so_far(f, names, done, plain, at, next, last),
        at < f.len(),
        f[at as int] != '%' && c == f[at as int] && then == at + 1 || f[at as int] == '%' && at + 1
            < f.len() && then == at + 2 && (f[at + 1int] == '%' && c == '%' || f[at + 1int] == 'n'
            && c == '\n'),
    ensures
        so_far(f, names, done, plain.push(c), then, next, last),
{
    reveal(so_far);
    assert forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), 0, 0, None) == followed(
            followed(all_written(q, names, done), Written::Said(plain.push(c))),
            formatted(q, f, fields_of(q, names), then, next, last),
        ) by {
        let values = fields_of(q, names);
        let after = formatted(q, f, values, then, next, last);
        let one_ = Written::Said(seq![c]);
        assert(formatted(q, f, values, at, next, last) == followed(one_, after));
        let before = followed(all_written(q, names, done), Written::Said(plain));
        lemma_followed_assoc(before, one_, after);
        lemma_followed_assoc(all_written(q, names, done), Written::Said(plain), one_);
        assert(plain.push(c) =~= plain + seq![c]);
    }
}

/// A conversion is said after the text before it.
proof fn lemma_shown_step(
    f: Text,
    names: Seq<String>,
    done: Seq<Shown>,
    plain: Text,
    at: nat,
    next: nat,
    last: Option<nat>,
    p: Shown,
    then: nat,
    after_next: nat,
    after_last: Option<nat>,
)
    requires
        so_far(f, names, done, plain, at, next, last),
        shows_at(f, names, at, next, last, p, then, after_next, after_last),
    ensures
        so_far(f, names, flushed(done, plain).push(p), Seq::empty(), then, after_next, after_last),
{
    reveal(shows_at);
    reveal(so_far);
    let all = flushed(done, plain).push(p);
    assert forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), 0, 0, None) == followed(
            followed(all_written(q, names, all), Written::Said(Seq::empty())),
            formatted(q, f, fields_of(q, names), then, after_next, after_last),
        ) by {
        let values = fields_of(q, names);
        let after = formatted(q, f, values, then, after_next, after_last);
        let before = followed(all_written(q, names, done), Written::Said(plain));
        lemma_flushed_written(q, names, done, plain);
        assert(all.drop_last() =~= flushed(done, plain));
        lemma_followed_assoc(before, part_written(q, names, p), after);
        lemma_followed_nothing(all_written(q, names, all));
    }
}

/// The parts with the pending text are what the two write.
proof fn lemma_flushed_written(q: Asked, names: Seq<String>, done: Seq<Shown>, plain: Text)
    ensures
        all_written(q, names, flushed(done, plain)) == followed(
            all_written(q, names, done),
            Written::Said(plain),
        ),
{
    if plain.len() == 0 {
        assert(plain =~= Seq::<char>::empty());
        lemma_followed_nothing(all_written(q, names, done));
    } else {
        assert(done.push(Shown::Plain(plain)).drop_last() =~= done);
    }
}

/// What a `%s` that is said writes is what its part writes.
proof fn lemma_one_text(
    q: Asked,
    f: Text,
    names: Seq<String>,
    at: nat,
    next: nat,
    last: Option<nat>,
    m: Conversion,
    i: nat,
)
    requires
        at + 1 < f.len(),
        f[at as int] == '%',
        f[at + 1int] != '%' && f[at + 1int] != 'n',
        conversion(f, at + 1) == Some(m),
        is_said(m),
        m.letter == 's',
        at < m.end <= f.len(),
        i < names.len(),
        m.position matches Some(p) ==> p == i + 1,
        m.position is None && m.previous ==> last == Some(i),
        m.position is None && !m.previous ==> next == i,
    ensures
        formatted(q, f, fields_of(q, names), at, next, last) == followed(
            part_written(q, names, Shown::Field(i as int, m.precision)),
            formatted(
                q,
                f,
                fields_of(q, names),
                m.end,
                if m.position is None && !m.previous {
                    next + 1
                } else {
                    next
                },
                Some(i),
            ),
        ),
{
    let values = fields_of(q, names);
    assert(values[i as int] == field(q, names[i as int]@));
    assert(one_written(q, m, values[i as int]) == part_written(
        q,
        names,
        Shown::Field(i as int, m.precision),
    ));
}

/// What a specification of a whole number writes is what its part writes.
proof fn lemma_one_number(
    q: Asked,
    f: Text,
    names: Seq<String>,
    at: nat,
    next: nat,
    last: Option<nat>,
    m: Conversion,
    i: nat,
    sh: Numbered,
)
    requires
        at + 1 < f.len(),
        f[at as int] == '%',
        f[at + 1int] != '%' && f[at + 1int] != 'n',
        conversion(f, at + 1) == Some(m),
        is_said(m),
        shapes(sh, m),
        at < m.end <= f.len(),
        i < names.len(),
        m.position matches Some(p) ==> p == i + 1,
        m.position is None && m.previous ==> last == Some(i),
        m.position is None && !m.previous ==> next == i,
    ensures
        formatted(q, f, fields_of(q, names), at, next, last) == followed(
            part_written(q, names, Shown::Number(i as int, sh)),
            formatted(
                q,
                f,
                fields_of(q, names),
                m.end,
                if m.position is None && !m.previous {
                    next + 1
                } else {
                    next
                },
                Some(i),
            ),
        ),
{
    let values = fields_of(q, names);
    assert(values[i as int] == field(q, names[i as int]@));
    lemma_one_written(q, m, sh, values[i as int]);
    assert(one_written(q, m, values[i as int]) == part_written(
        q,
        names,
        Shown::Number(i as int, sh),
    ));
}

/// A format from a place where the meaning says nothing says nothing as a whole.
proof fn lemma_unsaid(
    f: Text,
    names: Seq<String>,
    done: Seq<Shown>,
    plain: Text,
    at: nat,
    next: nat,
    last: Option<nat>,
)
    requires
        so_far(f, names, done, plain, at, next, last),
        silent_at(f, names, at, next, last),
    ensures
        forall|q: Asked| #[trigger] format_of(q, f, fields_of(q, names)) is None,
{
    reveal(silent_at);
    reveal(so_far);
    assert forall|q: Asked| #[trigger] format_of(q, f, fields_of(q, names)) is None by {
        assert(formatted(q, f, fields_of(q, names), at, next, last) == Written::Vendor);
        assert(formatted(q, f, fields_of(q, names), 0, 0, None) == Written::Vendor);
    }
}

/// What is said at the end is what the parts write.
proof fn lemma_end(
    f: Text,
    names: Seq<String>,
    done: Seq<Shown>,
    plain: Text,
    next: nat,
    last: Option<nat>,
)
    requires
        so_far(f, names, done, plain, f.len(), next, last),
    ensures
        all_said(f, names, flushed(done, plain)),
{
    reveal(all_said);
    reveal(so_far);
    assert forall|q: Asked| #[trigger]
        formatted(q, f, fields_of(q, names), 0, 0, None) == all_written(
            q,
            names,
            flushed(done, plain),
        ) by {
        let before = followed(all_written(q, names, done), Written::Said(plain));
        assert(formatted(q, f, fields_of(q, names), f.len(), next, last) == Written::Said(
            Seq::empty(),
        ));
        lemma_followed_nothing(before);
        lemma_flushed_written(q, names, done, plain);
    }
}

// ---- What the module computes
/// The text that a value has in a `concat`, `word` for a missing one.
spec fn filled(v: Value, word: Text) -> Text {
    match as_text(v) {
        Some(t) => t,
        None => word,
    }
}

spec fn all_filled(values: Seq<Value>, word: Text) -> Seq<Text> {
    values.map_values(|v: Value| filled(v, word))
}

/// What the three readings of the `concat` give of these values.
spec fn read_by(values: Seq<Value>, nth: nat) -> Value {
    if nth == 1 {
        Value::Str(joined(all_filled(values, Seq::empty()), Seq::empty()))
    } else if nth == 2 {
        Value::Str(joined(all_filled(values, seq!['n', 'u', 'l', 'l']), Seq::empty()))
    } else {
        match all_texts(values) {
            Some(texts) => Value::Str(joined(texts, Seq::empty())),
            None => Value::Missing,
        }
    }
}

/// A part after some others stands after them with nothing between.
proof fn lemma_joined_push(of: Seq<Text>, x: Text)
    ensures
        joined(of.push(x), Seq::empty()) == joined(of, Seq::empty()) + x,
{
    assert(of.push(x).drop_last() =~= of);
    if of.len() == 0 {
        assert(Seq::<char>::empty() + x =~= x);
    } else {
        assert(joined(of, Seq::empty()) + Seq::<char>::empty() =~= joined(of, Seq::empty()));
    }
}

/// The values of the terms of some parts.
spec fn part_values(q: Asked, names: Seq<String>, done: Seq<Shown>) -> Seq<Value> {
    done.map_values(|p: Shown| part_value(q, names, p))
}

/// Whether the value of a part is one that has a text unless it is missing.
spec fn has_text_or_none(q: Asked, names: Seq<String>, p: Shown) -> bool {
    let v = part_value(q, names, p);
    &&& one_string(v)
    &&& as_text(v) is None <==> v is Missing
    &&& p matches Shown::Field(i, _) ==> one_string(field(q, names[i]@)) && (as_text(
        field(q, names[i]@),
    ) is None <==> field(q, names[i]@) is Missing)
}

/// One part of the `concat` writes what one part of the text does.
proof fn lemma_part_read(q: Asked, names: Seq<String>, p: Shown)
    requires
        has_text_or_none(q, names, p),
    ensures
        ({
            let v = part_value(q, names, p);
            let nth = reading_of(q.env);
            part_written(q, names, p) == if part_unsaid(q, names, p) {
                Written::Vendor
            } else if nth == 1 {
                Written::Said(filled(v, Seq::empty()))
            } else if nth == 2 {
                Written::Said(filled(v, seq!['n', 'u', 'l', 'l']))
            } else {
                match as_text(v) {
                    Some(t) => Written::Said(t),
                    None => Written::Nothing,
                }
            }
        }),
{
    reveal_with_fuel(one, 2);
}

/// The text of what one part more writes follows the text of those before it.
proof fn lemma_joined_step(e: Env, earlier: Seq<Value>, v: Value)
    requires
        v is Missing || as_text(v) is Some,
    ensures
        read_by(earlier.push(v), reading_of(e)) == (match followed(
            match read_by(earlier, reading_of(e)) {
                Value::Str(t) => Written::Said(t),
                _ => Written::Nothing,
            },
            match as_text(v) {
                Some(t) => Written::Said(t),
                None => missing_reading(e),
            },
        ) {
            Written::Said(t) => Value::Str(t),
            _ => Value::Missing,
        }),
{
    let values = earlier.push(v);
    let null = seq!['n', 'u', 'l', 'l'];
    assert(values.drop_last() =~= earlier);
    assert(all_filled(values, Seq::empty()) =~= all_filled(earlier, Seq::empty()).push(
        filled(v, Seq::empty()),
    ));
    assert(all_filled(values, null) =~= all_filled(earlier, null).push(filled(v, null)));
    lemma_joined_push(all_filled(earlier, Seq::empty()), filled(v, Seq::empty()));
    lemma_joined_push(all_filled(earlier, null), filled(v, null));
    if let Some(texts) = all_texts(earlier) {
        if let Some(t) = as_text(v) {
            lemma_joined_push(texts, t);
        }
    }
}

/// What the parts write is what the `concat` of their values gives.
proof fn lemma_written_read(q: Asked, names: Seq<String>, done: Seq<Shown>)
    requires
        forall|i: int| 0 <= i < done.len() ==> has_text_or_none(q, names, #[trigger] done[i]),
    ensures
        all_written(q, names, done) == (if any_unsaid(q, names, done) {
            Written::Vendor
        } else {
            match read_by(part_values(q, names, done), reading_of(q.env)) {
                Value::Str(t) => Written::Said(t),
                _ => Written::Nothing,
            }
        }),
    decreases done.len(),
{
    let values = part_values(q, names, done);
    let null = seq!['n', 'u', 'l', 'l'];
    if done.len() == 0 {
        assert(values =~= Seq::empty());
        assert(all_filled(values, Seq::empty()) =~= Seq::empty());
        assert(all_filled(values, null) =~= Seq::empty());
    } else {
        let before = done.drop_last();
        let p = done.last();
        assert forall|i: int| 0 <= i < before.len() implies has_text_or_none(
            q,
            names,
            #[trigger] before[i],
        ) by {
            assert(before[i] == done[i]);
        }
        lemma_written_read(q, names, before);
        assert(has_text_or_none(q, names, done[done.len() - 1]));
        lemma_part_read(q, names, p);
        lemma_one_more(q, names, before, p);
        assert(before.push(p) =~= done);
        let v = part_value(q, names, p);
        let earlier = part_values(q, names, before);
        assert(values =~= earlier.push(v));
        if !any_unsaid(q, names, done) {
            lemma_joined_step(q.env, earlier, v);
        }
    }
}

/// Texts of strings and of what has a text are all of them.
proof fn lemma_all_texts_of(values: Seq<Value>, texts: Seq<Text>)
    requires
        values.len() == texts.len(),
        forall|i: int| 0 <= i < values.len() ==> as_text(#[trigger] values[i]) == Some(texts[i]),
    ensures
        all_texts(values) == Some(texts),
    decreases values.len(),
{
    if values.len() == 0 {
        assert(texts =~= Seq::empty());
    } else {
        let n = values.len() - 1;
        let (before, earlier) = (values.drop_last(), texts.drop_last());
        assert forall|i: int| 0 <= i < before.len() implies as_text(#[trigger] before[i]) == Some(
            earlier[i],
        ) by {
            assert(before[i] == values[i]);
        }
        lemma_all_texts_of(before, earlier);
        assert(as_text(values[n]) == Some(texts[n]));
        assert(earlier.push(texts[n]) =~= texts);
    }
}

/// `concat` with a text for a missing value.
proof fn lemma_concat_filled(
    e: Env,
    values: Seq<Value>,
    word: Text,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        values.len() > 0,
        strings(values),
        forall|i: int|
            0 <= i < values.len() ==> (as_text(#[trigger] values[i]) is None
                <==> values[i] is Missing),
        word != "spread"@,
    ensures
        call(e, means::Function::Concat { missing: means::Choice::Set(word) }, values, false, inner)
            == Ok::<Value, Stop>(Value::Str(joined(all_filled(values, word), Seq::empty()))),
{
    reveal(call);
    reveal(function);
    let own = values.map_values(|v: Value| one(v));
    assert(own =~= values) by {
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] own[i] == values[i] by {
            assert(one_string(values[i]));
            reveal_with_fuel(one, 2);
        }
    }
    let given = own.map_values(
        |v: Value|
            if v is Missing {
                Value::Str(word)
            } else {
                v
            },
    );
    assert(opentide_semantics::env::taken(e, means::Choice::Set(word)) == word);
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] given[i]
        == if values[i] is Missing {
        Value::Str(word)
    } else {
        values[i]
    } by {
        assert(own[i] == values[i]);
    }
    let texts = all_filled(values, word);
    assert forall|i: int| 0 <= i < given.len() implies as_text(#[trigger] given[i]) == Some(
        texts[i],
    ) by {
        assert(texts[i] == filled(values[i], word));
        reveal_with_fuel(one, 2);
    }
    lemma_all_texts_of(given, texts);
    assert(!some_missing(given)) by {
        assert forall|i: int| 0 <= i < given.len() implies !((#[trigger] given[i]) is Missing) by {}
    }
    assert(!some_list(given, 0)) by {
        assert forall|i: int| 0 <= i < given.len() implies !((#[trigger] given[i]) is List) by {
            assert(one_string(values[i]));
        }
    }
}

/// An open term of three is read as one.
proof fn lemma_three(
    why: crate::form::Unknown,
    a: formal::Json,
    b: formal::Json,
    c: formal::Json,
    x: means::Term,
)
    requires
        says_term(open_json(why, formal::Json::List(seq![a, b, c])), x),
    ensures
        x matches means::Term::Open(of) && of.id == why.name() && (of.candidates matches Some(xs)
            && xs.len() == 3 && says_term(a, xs[0]) && says_term(b, xs[1]) && says_term(c, xs[2])),
{
    let all = seq![a, b, c];
    let of = formal::Json::List(all);
    let j = open_object(of, why);
    assert(open_json(why, of)->Object_0 =~= j->Object_0);
    let deep = lemma_read_term(j, x);
    lemma_open_read(readers(deep), of, why, x);
    reveal(says_term);
    assert(all[0] == a && all[1] == b && all[2] == c);
}

/// A `concat` with a text for a missing value is worth that.
proof fn lemma_filled_worth(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    word: Text,
    w: World,
    at: Scope,
    values: Seq<Value>,
)
    requires
        first == call_json("concat"@, each(args)),
        put_in(first, "missing"@, formal::Json::Str(word), r.formal()),
        args.len() > 0,
        all_worth(w, args, at, values),
        strings(values),
        forall|i: int|
            0 <= i < values.len() ==> (as_text(#[trigger] values[i]) is None
                <==> values[i] is Missing),
        word != "spread"@,
    ensures
        worth(w, r, at, Value::Str(joined(all_filled(values, word), Seq::empty()))),
{
    letters!["missing" "call" "args" "concat" "open" "lower" "upper" "length" "substring" "truncate"];
    lemma_calls("concat"@, each(args));
    lemma_option(first, "concat"@, each(args), "missing"@, formal::Json::Str(word), r.formal());
    let v = Value::Str(joined(all_filled(values, word), Seq::empty()));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let deep = lemma_called(r.formal(), "concat"@, each(args), x);
        reveal(form::function_form);
        reveal(form::concat_form);
        let f = x->Call_0;
        assert(f == means::Function::Concat { missing: means::Choice::Set(word) });
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(v) by {
            lemma_concat_filled(w.env, values, word, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, v);
    }
}

/// An open term of three is worth what the candidate that the run takes is.
proof fn lemma_taken(
    why: crate::form::Unknown,
    a: Term,
    b: Term,
    c: Term,
    r: Term,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        r.formal() == open_json(why, formal::Json::List(seq![a.formal(), b.formal(), c.formal()])),
        why.name() == open_name("format_missing"@),
        reading_of(w.env) == 1 ==> worth(w, b, at, v),
        reading_of(w.env) == 2 ==> worth(w, c, at, v),
        reading_of(w.env) != 1 && reading_of(w.env) != 2 ==> worth(w, a, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_three(why, a.formal(), b.formal(), c.formal(), x);
        let open = x->Open_0;
        let of = open.candidates->0;
        let nth = reading_of(w.env);
        let n: int = if nth < 3 {
            nth as int
        } else {
            0
        };
        assert(gives(w, of[n], at, v));
        reveal(gives);
        broadcast use lemma_open_term;

        assert forall|here: Scope| #[trigger] alike(here, at) implies (evaluated(
            w,
            x,
            here,
        ) matches Ok(u) && u == v) by {
            assert(evaluated(w, of[n], here) matches Ok(u) && u == v);
        }
    }
}

// ---- A text cut to a precision
/// The `substring` of a module in UTF-16 units.
spec fn substring_utf16() -> means::Function {
    means::Function::Substring { unit: means::Choice::Set(TextUnit::Utf16) }
}

/// A `substring` call in that unit is that function of its arguments.
proof fn lemma_substring_utf16(first: formal::Json, r: Term, args: Seq<Term>)
    requires
        first == call_json("substring"@, each(args)),
        put_in(first, "unit"@, Unit::Utf16.formal(), r.formal()),
    ensures
        made_call(r, substring_utf16(), args),
{
    letters!["unit" "call" "args" "lists" "field" "const" "row" "substring"];
    Unit::Utf16.lemma_reads();
    lemma_calls("substring"@, each(args));
    lemma_option(first, "substring"@, each(args), "unit"@, Unit::Utf16.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == substring_utf16() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "substring"@, each(args), x);
        reveal(form::function_form);
        reveal(form::substring_form);
    }
}

/// One string, 0 and a length are read as they are.
#[verifier::spinoff_prover]
proof fn lemma_cut_read(v: Value, most: int)
    requires
        one_string(v),
        0 <= most <= 0x7fff_ffff,
    ensures
        ({
            let args = seq![v, Value::Int(0), Value::Int(most)];
            &&& args.map_values(|v: Value| one(v)) == args
            &&& some_missing(args) == (v is Missing)
            &&& !some_list(args, 0)
            &&& whole(args[1]) == Some(0int)
            &&& whole(args[2]) == Some(most)
            &&& !(v is Missing) ==> group_text(as_text(args[0])) == as_text(v)->0
        }),
{
    let args = seq![v, Value::Int(0), Value::Int(most)];
    reveal_with_fuel(one, 2);
    assert(args.map_values(|v: Value| one(v)) =~= args);
    if v is Missing {
        assert(args[0] is Missing);
    }
    assert(fraction(Value::Int(0)) == (0int, 1int));
    assert(fraction(Value::Int(most)) == (most, 1int));
}

/// What a `substring` from the start gives of one string.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_cut_out(e: Env, v: Value, most: int)
    requires
        one_string(v),
        0 <= most <= 0x7fff_ffff,
    ensures
        comes_out(
            e,
            substring_utf16(),
            seq![v, Value::Int(0), Value::Int(most)],
            if v is Missing {
                Value::Missing
            } else {
                Value::Str(between(as_text(v)->0, TextUnit::Utf16, 0, most))
            },
        ),
{
    hide(between);
    hide(one);
    hide(whole);
    hide(as_text);
    hide(some_list);
    hide(some_missing);
    let f = substring_utf16();
    let args = seq![v, Value::Int(0), Value::Int(most)];
    let out = if v is Missing {
        Value::Missing
    } else {
        Value::Str(between(as_text(v)->0, TextUnit::Utf16, 0, most))
    };
    lemma_cut_read(v, most);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        if !(v is Missing) {
            reveal(function);
            assert(taken(e, means::Choice::Set(TextUnit::Utf16)) == TextUnit::Utf16);
        }
    }
}

/// Only `missing`, a list and a map are without a plain text, and one string is
/// neither of the last two.
proof fn lemma_scalar_text(v: Value)
    requires
        one_string(v),
    ensures
        as_text(v) is None <==> v is Missing,
{
    reveal_with_fuel(one, 2);
}

/// What a part of a field writes: the whole value, or its first units.
spec fn taken_of(v: Value, most: Option<nat>) -> Value {
    match most {
        None => v,
        Some(n) => if v is Missing {
            Value::Missing
        } else {
            Value::Str(between(as_text(v)->0, TextUnit::Utf16, 0, n as int))
        },
    }
}

/// It is one string where the value is, and has a text unless it is missing.
proof fn lemma_taken_text(v: Value, most: Option<nat>)
    requires
        one_string(v),
    ensures
        one_string(taken_of(v, most)),
        as_text(v) is None <==> v is Missing,
        as_text(taken_of(v, most)) is None <==> taken_of(v, most) is Missing,
{
    hide(between);
    lemma_scalar_text(v);
    lemma_scalar_text(taken_of(v, most));
}

/// A `substring` from the start is worth the cut of what it is of.
proof fn lemma_cut_worth(w: World, s: Scope, r: Term, args: Seq<Term>, v: Value, most: usize)
    requires
        made_call(r, substring_utf16(), args),
        args.len() == 3,
        one_string(v),
        most <= 0x7fff_ffff,
        worth(w, args[0], s, v),
        worth(w, args[1], s, Value::Int(0)),
        worth(w, args[2], s, Value::Int(most as int)),
    ensures
        worth(w, r, s, taken_of(v, Some(most as nat))),
{
    hide(between);
    hide(as_text);
    let values = seq![v, Value::Int(0), Value::Int(most as int)];
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        s,
        values[i],
    ) by {}
    lemma_cut_out(w.env, v, most as int);
    lemma_call_worth(w, r, substring_utf16(), args, s, values, taken_of(v, Some(most as nat)));
}

/// The argument that the next conversion without a position takes.
spec fn moved(next: nat, moves: bool) -> nat {
    if moves {
        next + 1
    } else {
        next
    }
}

/// The conversion at `at`, of so many fields.
#[expect(clippy::too_many_lines, reason = "much of it is the proof")]
fn asked_at(f: &[char], at: usize, next: usize, last: Option<usize>, count: usize) -> (r: Asks)
    requires
        at < f@.len(),
        f@[at as int] == '%',
        !(at + 1 < f@.len() && (f@[at + 1int] == '%' || f@[at + 1int] == 'n')),
        next <= at,
    ensures
        r is Unsaid ==> forall|names: Seq<String>|
            names.len() == count ==> #[trigger] silent_at(
                f@,
                names,
                at as nat,
                next as nat,
                wide(last),
            ),
        r matches Asks::Number(index, sh, moves, end) ==> {
            &&& index < count
            &&& at < end <= f@.len()
            &&& sh.width matches Some(n) ==> n <= 0x7fff_ffff
            &&& forall|names: Seq<String>|
                names.len() == count ==> #[trigger] shows_at(
                    f@,
                    names,
                    at as nat,
                    next as nat,
                    wide(last),
                    Shown::Number(index as int, sh),
                    end as nat,
                    moved(next as nat, moves),
                    Some(index as nat),
                )
        },
        r matches Asks::Text(index, most, moves, end) ==> {
            &&& index < count
            &&& at < end <= f@.len()
            &&& most matches Some(n) ==> n <= 0x7fff_ffff
            &&& forall|names: Seq<String>|
                names.len() == count ==> #[trigger] shows_at(
                    f@,
                    names,
                    at as nat,
                    next as nat,
                    wide(last),
                    Shown::Field(index as int, wide(most)),
                    end as nat,
                    moved(next as nat, moves),
                    Some(index as nat),
                )
        },
{
    // The solver learns here that the places of `f` are numbers of the machine.
    let _len = f.len();
    let Some(of) = conversion_at(f, at + 1) else {
        proof {
            assert forall|names: Seq<String>| names.len() == count implies #[trigger] silent_at(
                f@,
                names,
                at as nat,
                next as nat,
                wide(last),
            ) by {
                reveal(silent_at);
            }
        }
        return Asks::Unsaid;
    };
    let ghost m = conversion(f@, (at + 1) as nat)->0;
    let taken = match of.position {
        Some(Some(n)) => n.checked_sub(1),
        Some(None) => None,
        None => {
            if of.previous {
                last
            } else {
                Some(next)
            }
        },
    };
    let told = is_told(&of);
    proof {
        assert(read_as(of, m));
    }
    let index = match taken {
        Some(index) if told && index < count => index,
        _ => {
            proof {
                assert forall|names: Seq<String>| names.len() == count implies #[trigger] silent_at(
                    f@,
                    names,
                    at as nat,
                    next as nat,
                    wide(last),
                ) by {
                    reveal(silent_at);
                }
            }
            return Asks::Unsaid;
        },
    };
    let moves = of.position.is_none() && !of.previous;
    if of.letter != 's' {
        let sh = Numbered {
            hex: of.letter == 'x' || of.letter == 'X',
            upper: of.letter == 'X',
            comma: of.comma,
            short: of.short,
            width: match of.width {
                Some(Some(width)) => Some(width),
                _ => None,
            },
        };
        proof {
            assert(shapes(sh, m));
            assert forall|names: Seq<String>| names.len() == count implies #[trigger] shows_at(
                f@,
                names,
                at as nat,
                next as nat,
                wide(last),
                Shown::Number(index as int, sh),
                of.end as nat,
                moved(next as nat, moves),
                Some(index as nat),
            ) by {
                reveal(shows_at);
                assert forall|q: Asked| #[trigger]
                    formatted(q, f@, fields_of(q, names), at as nat, next as nat, wide(last))
                        == followed(
                        part_written(q, names, Shown::Number(index as int, sh)),
                        formatted(
                            q,
                            f@,
                            fields_of(q, names),
                            of.end as nat,
                            moved(next as nat, moves),
                            Some(index as nat),
                        ),
                    ) by {
                    lemma_one_number(
                        q,
                        f@,
                        names,
                        at as nat,
                        next as nat,
                        wide(last),
                        m,
                        index as nat,
                        sh,
                    );
                }
            }
        }
        return Asks::Number(index, sh, moves, of.end);
    }
    let most = match of.precision {
        Some(Some(most)) => Some(most),
        _ => None,
    };
    proof {
        assert(wide(most) == m.precision);
        assert forall|names: Seq<String>| names.len() == count implies #[trigger] shows_at(
            f@,
            names,
            at as nat,
            next as nat,
            wide(last),
            Shown::Field(index as int, wide(most)),
            of.end as nat,
            moved(next as nat, moves),
            Some(index as nat),
        ) by {
            reveal(shows_at);
            assert forall|q: Asked| #[trigger]
                formatted(q, f@, fields_of(q, names), at as nat, next as nat, wide(last))
                    == followed(
                    part_written(q, names, Shown::Field(index as int, wide(most))),
                    formatted(
                        q,
                        f@,
                        fields_of(q, names),
                        of.end as nat,
                        moved(next as nat, moves),
                        Some(index as nat),
                    ),
                ) by {
                lemma_one_text(q, f@, names, at as nat, next as nat, wide(last), m, index as nat);
            }
        }
    }
    Asks::Text(index, most, moves, of.end)
}

// ---- The parts as terms
/// Whether a term is that of a part, wherever the row is seen.
#[verifier::opaque]
spec fn is_part(place: Place, t: Term, names: Seq<String>, p: Shown) -> bool {
    &&& in_range(names, p)
    &&& forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) ==> worth(w, t, s, part_value(q, names, p)) && has_text_or_none(
            q,
            names,
            p,
        )
}

#[verifier::opaque]
spec fn are_parts(place: Place, terms: Seq<Term>, names: Seq<String>, done: Seq<Shown>) -> bool {
    &&& terms.len() == done.len()
    &&& forall|i: int| 0 <= i < done.len() ==> is_part(place, #[trigger] terms[i], names, done[i])
}

spec fn wide(of: Option<usize>) -> Option<nat> {
    match of {
        Some(i) => Some(i as nat),
        None => None,
    }
}

/// One part more.
proof fn lemma_part_more(
    place: Place,
    terms: Seq<Term>,
    names: Seq<String>,
    done: Seq<Shown>,
    t: Term,
    p: Shown,
)
    requires
        are_parts(place, terms, names, done),
        is_part(place, t, names, p),
    ensures
        are_parts(place, terms.push(t), names, done.push(p)),
{
    reveal(are_parts);
    assert forall|i: int| 0 <= i < done.len() + 1 implies is_part(
        place,
        #[trigger] terms.push(t)[i],
        names,
        done.push(p)[i],
    ) by {
        if i < done.len() {
            assert(terms.push(t)[i] == terms[i] && done.push(p)[i] == done[i]);
        }
    }
}

/// The term of a text that the query writes is that of its part.
proof fn lemma_plain_part(place: Place, t: Term, names: Seq<String>, plain: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(t.formal(), x) ==> x == means::Term::Const(Value::Str(plain)),
    ensures
        is_part(place, t, names, Shown::Plain(plain)),
{
    reveal(is_part);
    let p = Shown::Plain(plain);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies worth(
        w,
        t,
        s,
        part_value(q, names, p),
    ) && has_text_or_none(q, names, p) by {
        lemma_text_worth(w, t, s, plain);
        reveal_with_fuel(one, 2);
    }
}

/// What a format given as the default of a parameter is where the vendor says `*`.
spec fn star() -> Text {
    seq!['*']
}

/// What the arguments of a call of `format()` are read as: the format, which is `*`
/// under the other reading where it is the default of a parameter, and the fields,
/// which are none there where one of them is.
#[verifier::opaque]
spec fn call_reads(
    args: Seq<(Text, Arg)>,
    f: Text,
    names: Seq<String>,
    hedged: bool,
    starred: bool,
) -> bool {
    &&& forall|q: Asked| #[trigger]
        literal_of(q, args, "format"@) == Some(
            if starred && other(q, "parameter_default"@) {
                star()
            } else {
                f
            },
        )
    &&& forall|q: Asked| #[trigger]
        listed_fields(q, args, "field"@) == if hedged && other(q, "parameter_default"@) {
            None
        } else {
            Some(fields_of(q, names))
        }
}

/// The format `*` writes itself.
proof fn lemma_star(q: Asked, values: Seq<Value>)
    ensures
        format_of(q, star(), values) == Some(Value::Str(star())),
{
    let f = star();
    assert(f.len() == 1 && f[0] == '*');
    assert(formatted(q, f, values, 1, 0, None) == Written::Said(Seq::empty()));
    assert(formatted(q, f, values, 0, 0, None) == followed(
        Written::Said(seq![f[0]]),
        formatted(q, f, values, 1, 0, None),
    ));
    assert(seq!['*'] + Seq::<char>::empty() =~= f);
    assert(seq![f[0]] =~= f);
}

/// Nothing is done with no parts.
proof fn lemma_no_parts(place: Place, names: Seq<String>)
    ensures
        are_parts(place, Seq::empty(), names, Seq::empty()),
{
    reveal(are_parts);
}

/// The term is worth the format's value wherever the row is seen and there is one.
spec fn is_format(place: Place, t: Term, f: Text, names: Seq<String>) -> bool {
    forall|q: Asked, w: World, s: Scope| #[trigger]
        place.sees(q, w, s) ==> (format_of(q, f, fields_of(q, names)) matches Some(v) ==> worth(
            w,
            t,
            s,
            v,
        ) && one_string(v))
}

/// Whether the predicate says where the format has no value; without one it always
/// has.
spec fn says_unsaid(w: World, s: Scope, doubt: Option<Predicate>, unsaid: bool) -> bool {
    match doubt {
        None => !unsaid,
        Some(p) => true_when(w, p, s, unsaid),
    }
}

/// What `format_given` says of a call, and what its lowering is then.
pub(in crate::cql) closed spec fn format_says(
    place: Place,
    of: Formatted,
    args: Seq<(Text, Arg)>,
) -> bool {
    match of {
        Formatted::Unsaid(starred) => forall|q: Asked| #[trigger]
            format_given(q, args) == if starred && other(q, "parameter_default"@) {
                Some(Value::Str(star()))
            } else {
                None
            },
        Formatted::Said(made, then, doubt) => forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> if !(then is Same) && other(q, "parameter_default"@) {
                format_given(q, args) == if then is Star {
                    Some(Value::Str(star()))
                } else {
                    None
                }
            } else {
                &&& says_unsaid(w, s, doubt, format_given(q, args) is None)
                &&& format_given(q, args) matches Some(v) ==> worth(w, made, s, v) && one_string(v)
            },
    }
}

/// What is said of a call, or else what is given.
pub(in crate::cql) open spec fn said_or(
    args: Seq<(Text, Arg)>,
    vendors: spec_fn(Asked) -> Value,
) -> spec_fn(Asked) -> Value {
    |q: Asked|
        match format_given(q, args) {
            Some(v) => v,
            None => vendors(q),
        }
}

/// What the parts say of their format says it of the call.
proof fn lemma_said_given(
    place: Place,
    t: Term,
    then: Otherwise,
    doubt: Option<Predicate>,
    args: Seq<(Text, Arg)>,
    f: Text,
    names: Seq<String>,
    hedged: bool,
    starred: bool,
)
    requires
        call_reads(args, f, names, hedged, starred),
        then == (if hedged {
            Otherwise::Boxed
        } else if starred {
            Otherwise::Star
        } else {
            Otherwise::Same
        }),
        is_format(place, t, f, names),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> says_unsaid(
                w,
                s,
                doubt,
                format_of(q, f, fields_of(q, names)) is None,
            ),
    ensures
        format_says(place, Formatted::Said(t, then, doubt), args),
{
    reveal(call_reads);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies if !(
    then is Same) && other(q, "parameter_default"@) {
        format_given(q, args) == if then is Star {
            Some(Value::Str(star()))
        } else {
            None
        }
    } else {
        &&& says_unsaid(w, s, doubt, format_given(q, args) is None)
        &&& format_given(q, args) matches Some(v) ==> worth(w, t, s, v) && one_string(v)
    } by {
        assert(literal_of(q, args, "format"@) == Some(
            if starred && other(q, "parameter_default"@) {
                star()
            } else {
                f
            },
        ));
        assert(listed_fields(q, args, "field"@) == if hedged && other(q, "parameter_default"@) {
            None
        } else {
            Some(fields_of(q, names))
        });
        if !(then is Same) && other(q, "parameter_default"@) {
            if !hedged {
                lemma_star(q, fields_of(q, names));
            }
        } else {
            assert(says_unsaid(w, s, doubt, format_of(q, f, fields_of(q, names)) is None));
        }
    }
}

/// Where a part of a format says nothing, the call says nothing, but for a `*`.
proof fn lemma_no_format(
    place: Place,
    args: Seq<(Text, Arg)>,
    f: Text,
    names: Seq<String>,
    hedged: bool,
    starred: bool,
)
    requires
        forall|q: Asked| #[trigger] format_of(q, f, fields_of(q, names)) is None,
        call_reads(args, f, names, hedged, starred),
    ensures
        format_says(place, Formatted::Unsaid(starred && !hedged), args),
{
    reveal(call_reads);
    assert forall|q: Asked| #[trigger]
        format_given(q, args) == if starred && !hedged && other(q, "parameter_default"@) {
            Some(Value::Str(star()))
        } else {
            None
        } by {
        assert(literal_of(q, args, "format"@) == Some(
            if starred && other(q, "parameter_default"@) {
                star()
            } else {
                f
            },
        ));
        assert(listed_fields(q, args, "field"@) == if hedged && other(q, "parameter_default"@) {
            None
        } else {
            Some(fields_of(q, names))
        });
        assert(format_of(q, f, fields_of(q, names)) is None);
        lemma_star(q, fields_of(q, names));
    }
}

// ---- Where nothing is said
/// Whether the predicate says where nothing is said of one of the parts; there is
/// none where no part is a number.
#[verifier::opaque]
spec fn doubted(
    place: Place,
    doubt: Option<Predicate>,
    names: Seq<String>,
    done: Seq<Shown>,
) -> bool {
    match doubt {
        None => forall|i: int| 0 <= i < done.len() ==> !(#[trigger] done[i] is Number),
        Some(p) => forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> true_when(w, p, s, any_unsaid(q, names, done)),
    }
}

proof fn lemma_no_doubt(place: Place, names: Seq<String>)
    ensures
        doubted(place, None, names, Seq::empty()),
{
    reveal(doubted);
}

/// One part more of which nothing is left unsaid changes nothing.
proof fn lemma_still_doubted(
    place: Place,
    doubt: Option<Predicate>,
    names: Seq<String>,
    done: Seq<Shown>,
    p: Shown,
)
    requires
        doubted(place, doubt, names, done),
        !(p is Number),
    ensures
        doubted(place, doubt, names, done.push(p)),
{
    reveal(doubted);
    let all = done.push(p);
    assert forall|q: Asked| #[trigger] any_unsaid(q, names, all) == any_unsaid(q, names, done) by {
        if any_unsaid(q, names, all) {
            let i = choose|i: int| 0 <= i < all.len() && part_unsaid(q, names, #[trigger] all[i]);
            assert(i < done.len() && all[i] == done[i]);
        }
        if any_unsaid(q, names, done) {
            let i = choose|i: int| 0 <= i < done.len() && part_unsaid(q, names, #[trigger] done[i]);
            assert(all[i] == done[i]);
        }
    }
    if doubt is None {
        assert forall|i: int| 0 <= i < all.len() implies !(#[trigger] all[i] is Number) by {
            if i < done.len() {
                assert(all[i] == done[i]);
            }
        }
    }
}

/// With a part more, something is unsaid where it was, or of that part.
proof fn lemma_one_more(q: Asked, names: Seq<String>, done: Seq<Shown>, p: Shown)
    ensures
        any_unsaid(q, names, done.push(p)) == (any_unsaid(q, names, done) || part_unsaid(
            q,
            names,
            p,
        )),
{
    let all = done.push(p);
    if any_unsaid(q, names, all) {
        let i = choose|i: int| 0 <= i < all.len() && part_unsaid(q, names, #[trigger] all[i]);
        if i < done.len() {
            assert(all[i] == done[i]);
        }
    }
    if any_unsaid(q, names, done) {
        let i = choose|i: int| 0 <= i < done.len() && part_unsaid(q, names, #[trigger] done[i]);
        assert(all[i] == done[i]);
    }
    if part_unsaid(q, names, p) {
        assert(all[done.len() as int] == p);
    }
}

/// Nothing is unsaid of parts none of which is a number.
proof fn lemma_none_unsaid(
    place: Place,
    doubt: Option<Predicate>,
    names: Seq<String>,
    done: Seq<Shown>,
)
    requires
        doubted(place, doubt, names, done),
    ensures
        forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> says_unsaid(w, s, doubt, any_unsaid(q, names, done)),
{
    reveal(doubted);
}

/// What the doubt says of the parts is what it says of their format.
proof fn lemma_doubt_of_format(
    place: Place,
    doubt: Option<Predicate>,
    f: Text,
    names: Seq<String>,
    done: Seq<Shown>,
)
    requires
        doubted(place, doubt, names, done),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> (format_of(q, f, fields_of(q, names)) is None) == any_unsaid(
                q,
                names,
                done,
            ),
    ensures
        forall|q: Asked, w: World, s: Scope| #[trigger]
            place.sees(q, w, s) ==> says_unsaid(
                w,
                s,
                doubt,
                format_of(q, f, fields_of(q, names)) is None,
            ),
{
    lemma_none_unsaid(place, doubt, names, done);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies says_unsaid(
        w,
        s,
        doubt,
        format_of(q, f, fields_of(q, names)) is None,
    ) by {
        assert(says_unsaid(w, s, doubt, any_unsaid(q, names, done)));
    }
}

/// What the parts write is what their `concat` gives, and it is the format's value.
proof fn lemma_value(
    q: Asked,
    w: World,
    s: Scope,
    place: Place,
    terms: Seq<Term>,
    f: Text,
    names: Seq<String>,
    all: Seq<Shown>,
)
    requires
        place.sees(q, w, s),
        are_parts(place, terms, names, all),
        formatted(q, f, fields_of(q, names), 0, 0, None) == all_written(q, names, all),
    ensures
        all_worth(w, terms, s, part_values(q, names, all)),
        strings(part_values(q, names, all)),
        forall|i: int|
            0 <= i < all.len() ==> (as_text(#[trigger] part_values(q, names, all)[i]) is None
                <==> part_values(q, names, all)[i] is Missing),
        format_of(q, f, fields_of(q, names)) == if any_unsaid(q, names, all) {
            None
        } else {
            Some(read_by(part_values(q, names, all), reading_of(w.env)))
        },
        one_string(read_by(part_values(q, names, all), reading_of(w.env))),
{
    reveal(is_part);
    reveal(are_parts);
    let values = part_values(q, names, all);
    assert(q.env == w.env);
    assert forall|i: int| 0 <= i < all.len() implies has_text_or_none(q, names, #[trigger] all[i])
        && worth(w, terms[i], s, values[i]) by {
        assert(is_part(place, terms[i], names, all[i]));
    }
    assert forall|i: int| 0 <= i < values.len() implies one_string(#[trigger] values[i]) && (
    as_text(values[i]) is None <==> values[i] is Missing) by {
        assert(has_text_or_none(q, names, all[i]));
    }
    lemma_written_read(q, names, all);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The value of a `format()`.
    #[verus_spec(r =>
        ensures
            format_says(self.place(*cols), r, args_of(*call)),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn format_term(&self, call: &Call, cols: &Columns) -> Formatted {
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost args = args_of(*call);
        }
        let Some((written, starred)) = format_of_call(call) else {
            return Formatted::Unsaid(false);
        };
        let Some((names, hedged)) = listed(call, "field") else {
            proof! {
                assert forall|q: Asked| #[trigger] format_given(q, args) is None by {
                    assert(listed_fields(q, args, "field"@) is None);
                }
            }
            return Formatted::Unsaid(false);
        };
        let then = if hedged {
            Otherwise::Boxed
        } else if starred {
            Otherwise::Star
        } else {
            Otherwise::Same
        };
        let items = call.every("field");
        let f = characters(written.as_str());
        let mut at = 0;
        let mut next = 0;
        let mut last: Option<usize> = None;
        let mut parts: Vec<Term> = Vec::new();
        let mut plain = String::new();
        let mut pending = false;
        let mut doubt: Option<Predicate> = None;
        proof_decl! { let ghost mut done: Seq<Shown> = Seq::empty(); }
        proof! {
            lemma_start(f@, names@);
            lemma_no_parts(place, names@);
            lemma_no_doubt(place, names@);
            reveal(call_reads);
            assert(call_reads(args, written@, names@, hedged, starred));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                place == self.place(*cols),
                args == args_of(*call),
                f@ == written@,
                at <= f@.len(),
                next <= at,
                last matches Some(i) ==> i < names@.len(),
                pending == (plain@.len() > 0),
                so_far(f@, names@, done, plain@, at as nat, next as nat, wide(last)),
                are_parts(place, parts@, names@, done),
                doubted(place, doubt, names@, done),
                call_reads(args, written@, names@, hedged, starred),
            decreases f@.len() - at,
        ))]
        while at < f.len() {
            let c = f[at];
            if c != '%' {
                proof! { lemma_plain_step(f@, names@, done, plain@, at as nat, (at + 1) as nat, c, next as nat, wide(last)); }
                plain.push(c);
                pending = true;
                at += 1;
                continue;
            }
            if at + 1 < f.len() && (f[at + 1] == '%' || f[at + 1] == 'n') {
                let said = if f[at + 1] == '%' { '%' } else { '\n' };
                proof! { lemma_plain_step(f@, names@, done, plain@, at as nat, (at + 2) as nat, said, next as nat, wide(last)); }
                plain.push(said);
                pending = true;
                at += 2;
                continue;
            }
            let (index, most, number, moves, end) = match asked_at(&f, at, next, last, names.len())
            {
                Asks::Text(index, most, moves, end) => (index, most, None, moves, end),
                Asks::Number(index, sh, moves, end) => (index, None, Some(sh), moves, end),
                Asks::Unsaid => {
                    proof! {
                        assert(silent_at(f@, names@, at as nat, next as nat, wide(last)));
                        lemma_unsaid(f@, names@, done, plain@, at as nat, next as nat, wide(last));
                        lemma_no_format(place, args, f@, names@, hedged, starred);
                    }
                    return Formatted::Unsaid(starred && !hedged);
                }
            };
            proof_decl! {
                let ghost shown = match number {
                    Some(sh) => Shown::Number(index as int, sh),
                    None => Shown::Field(index as int, wide(most)),
                };
                let ghost before = (done, plain@);
                let ghost after_next = moved(next as nat, moves);
            }
            proof! {
                assert(shows_at(f@, names@, at as nat, next as nat, wide(last), shown, end as nat, after_next, Some(index as nat)));
                lemma_shown_step(f@, names@, done, plain@, at as nat, next as nat, wide(last), shown, end as nat, after_next, Some(index as nat));
            }
            if pending {
                let text = self.text_part(plain.as_str(), cols, call.at);
                proof! {
                    assert(is_part(place, text, names@, Shown::Plain(plain@)));
                    lemma_part_more(place, parts@, names@, done, text, Shown::Plain(plain@));
                    lemma_still_doubted(place, doubt, names@, done, Shown::Plain(plain@));
                    done = done.push(Shown::Plain(plain@));
                }
                parts.push(text);
                plain = String::new();
                pending = false;
            } else {
                plain = String::new();
            }
            let written_at = if index < items.len() {
                items[index].at
            } else {
                call.at
            };
            let part = if let Some(sh) = number {
                let (part, unsaid) = self.number_part(&names, index, sh, written_at, cols, call.at);
                proof_with! { Ghost(names@), Ghost(done), Ghost(shown) }
                let more = self.doubt_more(doubt, unsaid, cols, call.at);
                doubt = more;
                part
            } else {
                let part = self.field_part(&names, index, most, written_at, cols, call.at);
                proof! { lemma_still_doubted(place, doubt, names@, done, shown); }
                part
            };
            proof! {
                lemma_part_more(place, parts@, names@, done, part, shown);
                done = done.push(shown);
                assert(done =~= flushed(before.0, before.1).push(shown));
            }
            parts.push(part);
            if moves {
                next += 1;
            }
            last = Some(index);
            at = end;
        }
        proof! { lemma_end(f@, names@, done, plain@, next as nat, wide(last)); }
        proof_with! { Ghost(f@), Ghost(names@), Ghost(done) }
        let made = self.put_together(parts, plain.as_str(), pending, cols, call.at);
        proof! {
            lemma_doubt_of_format(place, doubt, f@, names@, done);
            lemma_said_given(place, made, then, doubt, args, f@, names@, hedged, starred);
        }
        Formatted::Said(made, then, doubt)
    }

    /// Where nothing is said, with a part more.
    #[verus_spec(r =>
        with Ghost(names): Ghost<Seq<String>>, Ghost(done): Ghost<Seq<Shown>>, Ghost(p): Ghost<Shown>
        requires
            doubted(self.place(*_cols), doubt, names, done),
            forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*_cols).sees(q, w, s) ==> true_when(w, unsaid, s, part_unsaid(q, names, p)),
        ensures
            doubted(self.place(*_cols), r, names, done.push(p)),
    )]
    fn doubt_more(
        &self,
        doubt: Option<Predicate>,
        unsaid: Predicate,
        _cols: &Columns,
        at: ByteSpan,
    ) -> Option<Predicate> {
        proof! { reveal(doubted); }
        proof_decl! { let ghost (was, new) = (doubt, unsaid); }
        let Some(doubt) = doubt else {
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*_cols).sees(q, w, s) implies
                    true_when(w, new, s, any_unsaid(q, names, done.push(p))) by {
                    lemma_one_more(q, names, done, p);
                    assert(!any_unsaid(q, names, done)) by {
                        if any_unsaid(q, names, done) {
                            let i = choose|i: int| 0 <= i < done.len() && part_unsaid(q, names, #[trigger] done[i]);
                            assert(!(done[i] is Number));
                        }
                    }
                    assert(true_when(w, new, s, part_unsaid(q, names, p)));
                }
            }
            return Some(unsaid);
        };
        proof_decl! { let ghost old = doubt; }
        let of = vec![doubt, unsaid];
        proof_decl! { let ghost given = of@; }
        let r = any(&self.s, of, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*_cols).sees(q, w, s) implies
                true_when(w, r, s, any_unsaid(q, names, done.push(p))) by {
                lemma_one_more(q, names, done, p);
                let hold = seq![any_unsaid(q, names, done), part_unsaid(q, names, p)];
                assert(true_when(w, old, s, hold[0]));
                assert(true_when(w, new, s, hold[1]));
                assert(each_when(w, given, s, hold));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == any_unsaid(q, names, done.push(p))) by {
                    if any_unsaid(q, names, done.push(p)) {
                        let i: int = if hold[0] { 0 } else { 1 };
                        assert(0 <= i < hold.len() && hold[i]);
                    }
                }
            }
        }
        Some(r)
    }

    /// The term of a field that a specification of a whole number takes, and whether
    /// nothing is said of it.
    #[verus_spec(r =>
        requires
            index < names@.len(),
            sh.width matches Some(n) ==> n <= 0x7fff_ffff,
        ensures
            is_part(self.place(*cols), r.0, names@, Shown::Number(index as int, sh)),
            forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*cols).sees(q, w, s) ==> true_when(w, r.1, s, part_unsaid(q, names@, Shown::Number(index as int, sh))),
    )]
    fn number_part(
        &self,
        names: &[String],
        index: usize,
        sh: Numbered,
        place: ByteSpan,
        cols: &Columns,
        at: ByteSpan,
    ) -> (Term, Predicate) {
        let value = self.read(names[index].as_str(), cols, place).0;
        proof_decl! { let ghost read = value; }
        let (r, unsaid) = self.number_shown(&value, sh, at);
        proof! {
            reveal(is_part);
            let p = Shown::Number(index as int, sh);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, part_value(q, names@, p)) && has_text_or_none(q, names@, p)
                    && true_when(w, unsaid, s, part_unsaid(q, names@, p)) by {
                let v = field(q, names@[index as int]@);
                lemma_field_seen(self.place(*cols), q, w, s, names@[index as int]@);
                assert(worth(w, read, s, v));
                lemma_scalar_text(number_value(sh, v));
            }
        }
        (r, unsaid)
    }

    /// The value, or `*` where the vendor says that for a parameter.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, built, s, v)]
                self.place(*cols).sees(q, w, s) && !other(q, "parameter_default"@) && worth(w, built, s, v) ==> worth(w, r, s, v),
            forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*cols).sees(q, w, s) && other(q, "parameter_default"@) ==> worth(w, r, s, Value::Str(star())),
    )]
    fn or_star(&self, built: Term, cols: &Columns, at: ByteSpan) -> Term {
        let written = self.text_part("*", cols, at);
        proof_decl! { let ghost (starred, first) = (written, built); }
        let r = self.hedged(built, true, written, cols, at);
        proof! {
            reveal_strlit("*");
            assert("*"@ =~= star());
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) && other(q, "parameter_default"@)
                implies worth(w, r, s, Value::Str(star())) by {
                reveal(is_part);
                assert(is_part(self.place(*cols), starred, Seq::empty(), Shown::Plain("*"@)));
                assert(part_value(q, Seq::empty(), Shown::Plain("*"@)) == Value::Str(star()));
                assert(worth(w, starred, s, Value::Str(star())));
            }
        }
        r
    }

    /// The value made, or the call's box where nothing is said of a number.
    #[verus_spec(r =>
        requires
            doubt is Some ==> boxed is Some,
            boxed matches Some(b) ==> forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*_cols).sees(q, w, s) ==> worth(w, *b, s, vendors_worth(*_call, self.depth as nat)(q)),
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*_cols).sees(q, w, s), worth(w, made, s, v)]
                self.place(*_cols).sees(q, w, s) && worth(w, made, s, v) && says_unsaid(w, s, doubt, false) ==> worth(w, r.0, s, v),
            forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*_cols).sees(q, w, s) && says_unsaid(w, s, doubt, true) && doubt is Some ==> worth(w, r.0, s, vendors_worth(*_call, self.depth as nat)(q)),
            !(r.1 is Num),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn undoubted(
        &self,
        made: Term,
        doubt: Option<Predicate>,
        boxed: Option<&Term>,
        _cols: &Columns,
        _call: &Call,
    ) -> (Term, Ty) {
        let Some(doubt) = doubt else {
            return (made, Ty::Str);
        };
        let Some(boxed) = boxed else {
            proof! { assert(false); }
            return (made, Ty::Str);
        };
        let copy = boxed.again();
        proof_decl! { let ghost (test, asked, value) = (doubt, copy, made); }
        let r = chosen_if(doubt, copy, made);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*_cols).sees(q, w, s) && says_unsaid(w, s, Some(test), true) implies worth(w, r, s, vendors_worth(*_call, self.depth as nat)(q)) by {
                assert(true_when(w, test, s, true));
                assert(worth(w, *boxed, s, vendors_worth(*_call, self.depth as nat)(q)));
                assert(worth(w, asked, s, vendors_worth(*_call, self.depth as nat)(q)));
            }
            assert forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*_cols).sees(q, w, s), worth(w, value, s, v)]
                self.place(*_cols).sees(q, w, s) && worth(w, value, s, v) && says_unsaid(w, s, Some(test), false) implies worth(w, r, s, v) by {
                assert(true_when(w, test, s, false));
            }
        }
        (r, Ty::Any)
    }

    /// What `format()` is worth, with the call's box where it is asked for.
    #[verus_spec(r =>
        requires
            format_says(self.place(*cols), of, args_of(*call)),
            needs_box(of) ==> boxed is Some,
            boxed matches Some(b) ==> forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*cols).sees(q, w, s) ==> worth(w, b, s, vendors_worth(*call, self.depth as nat)(q))
                    && one_string(vendors_worth(*call, self.depth as nat)(q)),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*cols).sees(q, w, s) ==> worth(w, r.0, s, said_or(args_of(*call), vendors_worth(*call, self.depth as nat))(q))
                    && one_string(said_or(args_of(*call), vendors_worth(*call, self.depth as nat))(q)),
            !(r.1 is Num),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn format_value(
        &self,
        of: Formatted,
        boxed: Option<Term>,
        call: &Call,
        cols: &Columns,
    ) -> (Term, Ty) {
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost args = args_of(*call);
            let ghost vendors = vendors_worth(*call, self.depth as nat);
        }
        match of {
            Formatted::Unsaid(starred) => {
                let Some(boxed) = boxed else {
                    proof! { assert(false); }
                    return (self.text_part("*", cols, call.at), Ty::Str);
                };
                if !starred {
                    proof! {
                        assert forall|q: Asked| #[trigger] said_or(args, vendors)(q) == vendors(q) by {
                            assert(format_given(q, args) is None);
                        }
                    }
                    return (boxed, Ty::Any);
                }
                proof_decl! { let ghost asked = boxed; }
                let r = self.or_star(boxed, cols, call.at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                        worth(w, r, s, said_or(args, vendors)(q)) && one_string(said_or(args, vendors)(q)) by {
                        assert(worth(w, asked, s, vendors(q)));
                        assert(format_given(q, args) == if other(q, "parameter_default"@) {
                            Some(Value::Str(star()))
                        } else {
                            None
                        });
                        reveal_with_fuel(one, 2);
                    }
                }
                (r, Ty::Any)
            }
            Formatted::Said(made, then, doubt) => {
                proof_decl! { let ghost (built, unsure) = (made, doubt); }
                let (value, ty) = self.undoubted(made, doubt, boxed.as_ref(), cols, call);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #![trigger place.sees(q, w, s)]
                        place.sees(q, w, s) && !(!(then is Same) && other(q, "parameter_default"@)) implies
                            worth(w, value, s, said_or(args, vendors)(q)) && one_string(said_or(args, vendors)(q)) by {
                        assert(says_unsaid(w, s, unsure, format_given(q, args) is None));
                        if unsure is Some {
                            assert(worth(w, boxed->0, s, vendors(q)));
                        }
                    }
                }
                proof_decl! { let ghost first = value; }
                match then {
                    Otherwise::Same => (value, ty),
                    Otherwise::Boxed => {
                        let Some(boxed) = boxed else {
                            proof! { assert(false); }
                            return (value, ty);
                        };
                        proof_decl! { let ghost asked = boxed; }
                        let r = self.hedged(value, true, boxed, cols, call.at);
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                                worth(w, r, s, said_or(args, vendors)(q)) && one_string(said_or(args, vendors)(q)) by {
                                assert(worth(w, asked, s, vendors(q)));
                                if other(q, "parameter_default"@) {
                                    assert(format_given(q, args) is None);
                                } else {
                                    assert(worth(w, first, s, said_or(args, vendors)(q)));
                                }
                            }
                        }
                        (r, Ty::Any)
                    }
                    Otherwise::Star => {
                        let r = self.or_star(value, cols, call.at);
                        proof! {
                            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                                worth(w, r, s, said_or(args, vendors)(q)) && one_string(said_or(args, vendors)(q)) by {
                                if other(q, "parameter_default"@) {
                                    assert(format_given(q, args) == Some(Value::Str(star())));
                                    reveal_with_fuel(one, 2);
                                } else {
                                    assert(worth(w, first, s, said_or(args, vendors)(q)));
                                }
                            }
                        }
                        (r, ty)
                    }
                }
            }
        }
    }

    /// The parts that are made, with the text after them, as one value.
    #[verus_spec(r =>
        with Ghost(f): Ghost<Text>, Ghost(names): Ghost<Seq<String>>, Ghost(done): Ghost<Seq<Shown>>
        requires
            are_parts(self.place(*cols), parts@, names, done),
            all_said(f, names, flushed(done, plain@)),
            pending == (plain@.len() > 0),
        ensures
            is_format(self.place(*cols), r, f, names),
            forall|q: Asked, w: World, s: Scope| #[trigger]
                self.place(*cols).sees(q, w, s) ==> (format_of(q, f, fields_of(q, names)) is None) == any_unsaid(q, names, done),
    )]
    fn put_together(
        &self,
        parts: Vec<Term>,
        plain: &str,
        pending: bool,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        proof_decl! {
            let ghost place = self.place(*cols);
            let ghost all = flushed(done, plain@);
        }
        proof! {
            reveal(are_parts);
            reveal(all_said);
        }
        let mut parts = parts;
        if parts.is_empty() {
            let text = self.text_part(plain, cols, at);
            proof! {
                assert(done =~= Seq::empty());
                reveal(is_part);
                assert(is_part(place, text, names, Shown::Plain(plain@)));
                assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                    (format_of(q, f, fields_of(q, names)) matches Some(v) && worth(w, text, s, v) && one_string(v))
                        && !any_unsaid(q, names, done) by {
                    lemma_flushed_written(q, names, done, plain@);
                    lemma_followed_nothing(Written::Said(plain@));
                    assert(formatted(q, f, fields_of(q, names), 0, 0, None) == Written::Said(plain@));
                    assert(worth(w, text, s, part_value(q, names, Shown::Plain(plain@))));
                }
            }
            return text;
        }
        if pending {
            let text = self.text_part(plain, cols, at);
            proof! {
                assert(is_part(place, text, names, Shown::Plain(plain@)));
                lemma_part_more(place, parts@, names, done, text, Shown::Plain(plain@));
            }
            parts.push(text);
        }
        proof! { assert(are_parts(place, parts@, names, all)); }
        proof_decl! { let ghost terms = parts@; }
        let made = self.read_three_ways(parts, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] place.sees(q, w, s) implies
                (format_of(q, f, fields_of(q, names)) matches Some(v) ==> worth(w, made, s, v) && one_string(v))
                    && (format_of(q, f, fields_of(q, names)) is None) == any_unsaid(q, names, done) by {
                assert(formatted(q, f, fields_of(q, names), 0, 0, None) == all_written(q, names, all));
                lemma_value(q, w, s, place, terms, f, names, all);
                if plain@.len() > 0 {
                    lemma_one_more(q, names, done, Shown::Plain(plain@));
                }
            }
        }
        made
    }

    /// The term of a text that the query writes.
    #[verus_spec(r =>
        ensures
            forall|names: Seq<String>| #[trigger]
                is_part(self.place(*_cols), r, names, Shown::Plain(plain@)),
    )]
    fn text_part(&self, plain: &str, _cols: &Columns, at: ByteSpan) -> Term {
        let r = term(&self.s, Term::text(plain), at);
        proof! {
            assert forall|names: Seq<String>| #[trigger]
                is_part(self.place(*_cols), r, names, Shown::Plain(plain@)) by {
                lemma_plain_part(self.place(*_cols), r, names, plain@);
            }
        }
        r
    }

    /// The term of a field that a `%s` takes.
    #[verus_spec(r =>
        requires
            index < names@.len(),
            most matches Some(n) ==> n <= 0x7fff_ffff,
        ensures
            is_part(self.place(*cols), r, names@, Shown::Field(index as int, wide(most))),
    )]
    fn field_part(
        &self,
        names: &[String],
        index: usize,
        most: Option<usize>,
        place: ByteSpan,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let r = self.shown(names[index].as_str(), most, place, cols, at);
        proof! {
            reveal(is_part);
            let p = Shown::Field(index as int, wide(most));
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, part_value(q, names@, p)) && has_text_or_none(q, names@, p) by {}
        }
        r
    }

    /// A field as `%s` writes it: the whole of it, or its first units.
    #[verus_spec(r =>
        requires
            most matches Some(n) ==> n <= 0x7fff_ffff,
        ensures
            forall|q: Asked, w: World, s: Scope| #![trigger self.place(*cols).sees(q, w, s)]
                self.place(*cols).sees(q, w, s) ==> {
                    let v = field(q, name@);
                    &&& worth(w, r, s, taken_of(v, wide(most)))
                    &&& one_string(v)
                    &&& one_string(taken_of(v, wide(most)))
                    &&& as_text(v) is None <==> v is Missing
                    &&& as_text(taken_of(v, wide(most))) is None <==> taken_of(v, wide(most)) is Missing
                },
    )]
    fn shown(
        &self,
        name: &str,
        most: Option<usize>,
        place: ByteSpan,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let value = self.read(name, cols, place).0;
        proof_decl! { let ghost read = value; }
        let Some(most) = most else {
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #![trigger self.place(*cols).sees(q, w, s)]
                    self.place(*cols).sees(q, w, s) implies {
                        let v = field(q, name@);
                        &&& worth(w, value, s, taken_of(v, None))
                        &&& one_string(v)
                        &&& as_text(v) is None <==> v is Missing
                    } by {
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    lemma_scalar_text(field(q, name@));
                }
            }
            return value;
        };
        #[expect(clippy::cast_possible_wrap, reason = "at most i32::MAX")]
        let units = most as i64;
        let zero = term(&self.s, Term::constant(Constant::Int(0)), at);
        let count = term(&self.s, Term::constant(Constant::Int(units)), at);
        let args = vec![value, zero, count];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("substring", args);
        proof_decl! { let ghost before = first.formal(); }
        let r = first.with("unit", Unit::Utf16);
        proof! {
            lemma_substring_utf16(before, r, given);
            assert forall|q: Asked, w: World, s: Scope| #![trigger self.place(*cols).sees(q, w, s)]
                self.place(*cols).sees(q, w, s) implies {
                    let v = field(q, name@);
                    &&& worth(w, r, s, taken_of(v, Some(most as nat)))
                    &&& one_string(v)
                    &&& one_string(taken_of(v, Some(most as nat)))
                    &&& as_text(v) is None <==> v is Missing
                    &&& as_text(taken_of(v, Some(most as nat))) is None <==> taken_of(v, Some(most as nat)) is Missing
                } by {
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                lemma_taken_text(field(q, name@), Some(most as nat));
                assert(worth(w, read, s, field(q, name@)));
                lemma_constant_worth(w, Constant::Int(0), zero, s);
                lemma_constant_worth(w, Constant::Int(units), count, s);
                lemma_cut_worth(w, s, r, given, field(q, name@), most);
            }
        }
        term(&self.s, r, at)
    }
}

verus! {

/// Whether the call's box is a part of what a `format()` is worth.
pub(in crate::cql) open spec fn needs_box(of: Formatted) -> bool {
    match of {
        Formatted::Unsaid(_) => true,
        Formatted::Said(_, then, doubt) => doubt is Some || then is Boxed,
    }
}

} // verus!

/// The same, of the code.
#[verus_spec(r => ensures r == needs_box(*of))]
pub(in crate::cql) fn asks_box(of: &Formatted) -> bool {
    match of {
        Formatted::Unsaid(_) => true,
        Formatted::Said(_, then, doubt) => doubt.is_some() || matches!(then, Otherwise::Boxed),
    }
}

/// The text of the format of a call, and whether it is the default of a parameter.
/// `None` where the call has no format, or one that is no text: `format_given` says
/// nothing of it.
#[verus_spec(r =>
    ensures
        r is None ==> forall|q: Asked| #[trigger] format_given(q, args_of(*call)) is None,
        r matches Some((written, starred)) ==> forall|q: Asked| #[trigger]
            literal_of(q, args_of(*call), "format"@) == Some(
                if starred && other(q, "parameter_default"@) {
                    seq!['*']
                } else {
                    written@
                },
            ),
)]
#[expect(clippy::question_mark, reason = "the proof stands on the way out")]
#[expect(clippy::collapsible_if, reason = "Verus reads no chain of `let`")]
fn format_of_call(call: &Call) -> Option<(String, bool)> {
    proof_decl! { let ghost args = args_of(*call); }
    proof! { lemma_argument(call.args@, "format"@); }
    let Some(arg) = given(call, "format") else {
        proof! {
            assert forall|q: Asked| #[trigger] format_given(q, args) is None by {
                assert(literal_of(q, args, "format"@) is None);
            }
        }
        return None;
    };
    // A saved search's `?p`: its default, or `*`.
    if let Given::Expr(expr) = &arg.is {
        if let Kind::Parameter(parameter) = &expr.is {
            let r = match &parameter.default {
                Some(default) => (default.clone(), true),
                None => {
                    proof! { reveal_strlit("*"); }
                    ("*".to_owned(), false)
                }
            };
            proof! {
                reveal_strlit("*");
                assert("*"@ =~= seq!['*']);
                assert forall|q: Asked| #[trigger] literal_of(q, args, "format"@) == Some(
                    if r.1 && other(q, "parameter_default"@) {
                        seq!['*']
                    } else {
                        r.0@
                    },
                ) by {
                    assert(literal(q, *arg) == Some(parameter_text(q, *parameter)));
                }
            }
            return Some(r);
        }
    }
    let Some(written) = arg.literal() else {
        proof! {
            assert forall|q: Asked| #[trigger] format_given(q, args) is None by {
                assert(literal(q, *arg) is None);
            }
        }
        return None;
    };
    proof! {
        assert forall|q: Asked| #[trigger] literal_of(q, args, "format"@) == Some(written@) by {
            assert(literal(q, *arg) == Some(written@));
        }
    }
    Some((written, false))
}

/// A `concat` of copies of the parts, with `word` for a missing one.
#[verus_spec(r =>
    requires
        parts@.len() > 0,
        word@ != "spread"@,
    ensures
        forall|w: World, at: Scope, values: Seq<Value>| #![trigger all_worth(w, parts@, at, values)]
            all_worth(w, parts@, at, values) && strings(values) && (forall|i: int| 0 <= i < values.len()
                ==> (as_text(#[trigger] values[i]) is None <==> values[i] is Missing))
                ==> worth(w, r, at, Value::Str(joined(all_filled(values, word@), Seq::empty()))),
)]
fn filled_concat(parts: &[Term], word: &str) -> Term {
    let copies = copies(parts);
    proof_decl! { let ghost given = copies@; }
    let first = Term::call("concat", copies);
    proof_decl! { let ghost before = first.formal(); }
    let r = first.with("missing", word);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>| #![trigger all_worth(w, parts@, at, values)]
            all_worth(w, parts@, at, values) && strings(values) && (forall|i: int| 0 <= i < values.len()
                ==> (as_text(#[trigger] values[i]) is None <==> values[i] is Missing))
            implies worth(w, r, at, Value::Str(joined(all_filled(values, word@), Seq::empty()))) by {
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, values[i]) by {
                assert(given[i].formal() == parts@[i].formal());
                assert(worth(w, parts@[i], at, values[i]));
            }
            lemma_filled_worth(before, r, given, word@, w, at, values);
        }
    }
    r
}

/// The terms again.
#[verus_spec(r =>
    ensures
        r@.len() == parts@.len(),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).formal() == parts@[i].formal(),
)]
fn copies(parts: &[Term]) -> Vec<Term> {
    let mut out: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).formal() == parts@[j].formal(),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        out.push(parts[i].again());
        i += 1;
    }
    out
}

#[verus_verify]
impl Lowerer<'_> {
    /// The parts one after another, where one may be missing: that is no text at all,
    /// a text without the part, or one with the word `null`.
    #[verus_spec(r =>
        requires
            parts@.len() > 0,
        ensures
            forall|w: World, at: Scope, values: Seq<Value>| #![trigger all_worth(w, parts@, at, values)]
                all_worth(w, parts@, at, values) && strings(values) && (forall|i: int| 0 <= i < values.len()
                    ==> (as_text(#[trigger] values[i]) is None <==> values[i] is Missing))
                    ==> worth(w, r, at, read_by(values, reading_of(w.env))),
    )]
    fn read_three_ways(&self, parts: Vec<Term>, at: ByteSpan) -> Term {
        let why = self.unknown("format_missing");
        proof_decl! { let ghost reason = why; }
        let again = copies(&parts);
        proof_decl! { let ghost spread_of = again@; }
        let spread = term(&self.s, concat(again), at);
        let empty = term(&self.s, filled_concat(&parts, ""), at);
        let null = term(&self.s, filled_concat(&parts, "null"), at);
        proof_decl! { let ghost (a, b, c) = (spread, empty, null); }
        let of = vec![spread, empty, null];
        proof_decl! { let ghost all = of@; }
        let open = Choice::one_of(&why, of);
        let r = Term::from_json(open.json());
        proof! {
            reveal_strlit("");
            reveal_strlit("null");
            reveal_strlit("spread");
            assert(""@ =~= Seq::<char>::empty());
            assert("null"@ =~= seq!['n', 'u', 'l', 'l']);
            assert(""@ != "spread"@);
            assert("null"@ != "spread"@);
            assert(each(all)->List_0 =~= seq![a.formal(), b.formal(), c.formal()]);
            assert forall|w: World, at: Scope, values: Seq<Value>| #![trigger all_worth(w, parts@, at, values)]
                all_worth(w, parts@, at, values) && strings(values) && (forall|i: int| 0 <= i < values.len()
                    ==> (as_text(#[trigger] values[i]) is None <==> values[i] is Missing))
                implies worth(w, r, at, read_by(values, reading_of(w.env))) by {
                assert forall|i: int| 0 <= i < spread_of.len() implies worth(w, #[trigger] spread_of[i], at, values[i]) by {
                    assert(spread_of[i].formal() == parts@[i].formal());
                    assert(worth(w, parts@[i], at, values[i]));
                }
                assert(all_worth(w, spread_of, at, values));
                lemma_taken(reason, a, b, c, r, w, at, read_by(values, reading_of(w.env)));
            }
        }
        r
    }
}
