//! `parseTimestamp()` in its special formats, the numbers of seconds, milliseconds and
//! nanoseconds since the epoch (functions-parsetimestamp, the table of `format`).
//!
//! What is proved (see [`super::super::meaning::times`]): the call is worth what the
//! meaning says of the number, and what its box is worth where the meaning says nothing.
//! The other formats, and a call that may have to write `@timezone` or `@error` for a
//! later part of the query to read, are not proved yet and are lowered by
//! `parse_timestamp`.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, arg_written, each_once};
use opentide_cql::reading::{Call, Given, Kind as Written};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, number, real_times};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::lemma_one_again;
use crate::cast::{as_a, count};
use crate::form::{Duration, Term};
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};
use crate::words::{Fraction, Kind};

#[cfg(verus_keep_ghost)]
use super::super::DEPTH;
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::double;
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{
    is_special, parse_timestamp_given, reads_stamps, special_time, special_unit,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{
    call_value, given as said_of, has_parameter, named_as, takes, vendors_value,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, args_of, argument, field, field_of, flag, literal, parameter_of, room,
};
use super::super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::super::seen::{Place, one_string};
use super::super::texts::chosen_if;
use super::super::{Columns, Lowerer};
use super::stamps::holds_stamps;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// A text with its letters from A to Z made small.
spec fn lowered(of: Text) -> Text {
    of.map_values(|c: char| ascii_lower(c))
}

/// A parameter that a call does not give has no argument.
proof fn lemma_absent(args: Seq<(Text, Arg)>, name: Text)
    requires
        forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).0 != name,
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        assert(args[0].0 != name);
        assert forall|i: int| 0 <= i < args.skip(1).len() implies (#[trigger] args.skip(1)[i]).0
            != name by {
            assert(args.skip(1)[i] == args[i + 1]);
        }
        lemma_absent(args.skip(1), name);
    }
}

/// A call of these parameters, each once, is one the meaning speaks of, and it says
/// nothing of `addErrors`, `timezoneAs` or `timezoneField`.
pub(super) proof fn lemma_given(call: Call, names: Seq<&str>)
    requires
        call.name@ == "parseTimestamp"@,
        names.len() == 5,
        names[0]@ == "field"@,
        names[1]@ == "format"@,
        names[2]@ == "timezone"@,
        names[3]@ == "caseSensitive"@,
        names[4]@ == "as"@,
        each_once(call.args@, names),
    ensures
        takes(call.name@, args_of(call)),
        argument(args_of(call), "addErrors"@) is None,
        argument(args_of(call), "timezoneAs"@) is None,
        argument(args_of(call), "timezoneField"@) is None,
{
    letters!["parseTimestamp" "field" "format" "timezone" "caseSensitive" "as" "addErrors"
        "timezoneField" "timezoneAs" "if" "coalesce" "concat" "concatArray" "getField"
        "beta:param" "now" "start" "end" "array:length" "splitString" "formatTime"];
    let name = call.name@;
    let args = args_of(call);
    assert forall|i: int| 0 <= i < args.len() implies {
        let of = (#[trigger] args[i]).0;
        of == "field"@ || of == "format"@ || of == "timezone"@ || of == "caseSensitive"@ || of
            == "as"@
    } by {
        assert(args[i].0 == call.args@[i].0@);
    }
    assert forall|i: int, j: int| 0 <= i < j < args.len() implies (#[trigger] args[i]).0 != (
    #[trigger] args[j]).0 by {
        assert(args[i].0 == call.args@[i].0@ && args[j].0 == call.args@[j].0@);
    }
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 == "as"@
        || has_parameter(name, args[i].0) by {
        if args[i].0 != "as"@ {
            lemma_parameter(args[i].0);
        }
    }
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 != "addErrors"@ by {
        let of = args[i].0;
        assert(of.len() != 9 || of[0] != 'a');
    }
    lemma_absent(args, "addErrors"@);
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0 != "timezoneAs"@ by {
        let of = args[i].0;
        assert(of.len() != 10 || of[0] != 't');
    }
    lemma_absent(args, "timezoneAs"@);
    assert forall|i: int| 0 <= i < args.len() implies (#[trigger] args[i]).0
        != "timezoneField"@ by {
        let of = args[i].0;
        assert(of.len() != 13 || of[0] != 't');
    }
    lemma_absent(args, "timezoneField"@);
}

/// The parameters that are read here are the function's.
proof fn lemma_parameter(of: Text)
    requires
        of == "field"@ || of == "format"@ || of == "timezone"@ || of == "caseSensitive"@,
    ensures
        has_parameter("parseTimestamp"@, of),
{
    letters!["parseTimestamp" "if" "coalesce" "concat" "concatArray" "getField" "beta:param"
        "array:length" "splitString" "format" "formatTime"];
    let name = "parseTimestamp"@;
    assert(name.len() == 14 && name[0] == 'p');
}

/// What the meaning says of the function is what it says of `parseTimestamp()`.
pub(super) proof fn lemma_said(q: Asked, args: Seq<(Text, Arg)>, depth: nat)
    ensures
        said_of(q, "parseTimestamp"@, args, depth) == parse_timestamp_given(q, args),
{
    letters!["if" "coalesce" "concat" "concatArray" "getField" "beta:param" "now" "start" "end"
        "array:length" "splitString" "format" "formatTime" "parseTimestamp"];
    let name = "parseTimestamp"@;
    assert(name.len() == 14 && name[0] == 'p');
}

/// The value of a call that the meaning speaks of is what the function says, else the
/// vendor's.
pub(super) proof fn lemma_value(q: Asked, call: Call, depth: nat)
    requires
        depth < DEPTH,
        !call.stray,
        !call.negated,
        takes(call.name@, args_of(call)),
        named_as(q, args_of(call)),
    ensures
        call_value(q, call, depth) == match said_of(q, call.name@, args_of(call), depth) {
            Some(v) => v,
            None => vendors_worth(call, depth)(q),
        },
{
}

/// What a call of a number of a unit is worth, where the box of the call is worth `v0`.
#[verifier::opaque]
spec fn epoch_value(v: Value, unit: int, v0: Value) -> Value {
    if double(v) is Missing {
        Value::Missing
    } else {
        let at = match number(v) {
            Some(Value::Int(n)) => Some(n * unit),
            Some(Value::Real(x)) => Some(real_times(x, unit)),
            _ => None,
        };
        match at {
            Some(at) => if fits(at) && (unit != 1_000_000 || at % 1_000_000 == 0) {
                Value::Int(at / 1_000_000)
            } else {
                v0
            },
            None => v0,
        }
    }
}

/// What becomes of the part of a millisecond.
spec fn cut_of(unit: int) -> Fraction {
    if unit == 1_000_000 {
        Fraction::Missing
    } else {
        Fraction::Floor
    }
}

/// The milliseconds that the module counts of a value in a unit.
#[verifier::opaque]
spec fn counted_millis(v: Value, unit: int) -> Value {
    cast(
        cast(v, Kind::Time, Some(unit), Fraction::Cut),
        Kind::Int,
        Some(1_000_000int),
        cut_of(unit),
    )
}

/// The count where the value is a number, and the box where the count has none, is what
/// the call is worth.
#[verifier::spinoff_prover]
proof fn lemma_counted(v: Value, unit: int, v0: Value)
    requires
        unit == 1 || unit == 1_000_000 || unit == 1_000_000_000,
    ensures
        epoch_value(v, unit, v0) == if there(double(v)) {
            if there(counted_millis(v, unit)) {
                counted_millis(v, unit)
            } else {
                v0
            }
        } else {
            double(v)
        },
{
    reveal(epoch_value);
    reveal(counted_millis);
    reveal(opentide_semantics::number::int_value);
    lemma_one_again(v);
    assert(number(one(v)) == number(v));
}

/// The same of the terms that were built.
proof fn lemma_row(
    w: World,
    s: Scope,
    r: Term,
    number: Term,
    millis: Term,
    boxed: Term,
    v: Value,
    unit: int,
    v0: Value,
)
    requires
        unit == 1 || unit == 1_000_000 || unit == 1_000_000_000,
        worth(w, number, s, double(v)),
        worth(w, millis, s, counted_millis(v, unit)),
        worth(w, boxed, s, v0),
        forall|w: World, s: Scope, d: Value, c: Value, v0: Value|
            #![trigger worth(w, number, s, d), worth(w, millis, s, c), worth(w, boxed, s, v0)]
            worth(w, number, s, d) && worth(w, millis, s, c) && worth(w, boxed, s, v0) ==> worth(
                w,
                r,
                s,
                if there(d) {
                    if there(c) {
                        c
                    } else {
                        v0
                    }
                } else {
                    d
                },
            ),
    ensures
        worth(w, r, s, epoch_value(v, unit, v0)),
{
    hide(double);
    lemma_counted(v, unit, v0);
}

/// What a special format says of a number is what is counted.
proof fn lemma_special(format: Text, v: Value, v0: Value)
    ensures
        epoch_value(v, special_unit(format), v0) == match special_time(format, v) {
            Some(value) => value,
            None => v0,
        },
{
    reveal(epoch_value);
}

/// What `parseTimestamp()` says of a call of a special format.
proof fn lemma_parsed(q: Asked, call: Call, format: Arg, word: Text, at: Text)
    requires
        argument(args_of(call), "format"@) == Some(format),
        literal(q, format) == Some(word),
        field_of(q, args_of(call), "field"@) == Some(at),
        argument(args_of(call), "addErrors"@) is None,
        argument(args_of(call), "timezoneAs"@) is None,
        argument(args_of(call), "timezoneField"@) is None,
        !reads_stamps(q.query),
        flag(q, args_of(call), "caseSensitive"@, true) == Some(true),
        is_special(lowered(word)),
    ensures
        parse_timestamp_given(q, args_of(call)) == special_time(lowered(word), field(q, at)),
{
    assert(word.map_values(|c: char| ascii_lower(c)) =~= lowered(word));
}

/// What is read of a call of a special format: the field it names and the unit of
/// the format.
#[verifier::opaque]
spec fn reads_epoch(call: Call, name: Text, unit: int) -> bool {
    &&& !call.stray
    &&& !call.negated
    &&& takes(call.name@, args_of(call))
    &&& forall|q: Asked| #[trigger] named_as(q, args_of(call))
    &&& call.name@ == "parseTimestamp"@
    &&& argument(args_of(call), "addErrors"@) is None
    &&& argument(args_of(call), "timezoneAs"@) is None
    &&& argument(args_of(call), "timezoneField"@) is None
    &&& forall|q: Asked| #[trigger] field_of(q, args_of(call), "field"@) == Some(name)
    &&& forall|q: Asked| #[trigger] flag(q, args_of(call), "caseSensitive"@, true) == Some(true)
    &&& exists|format: Arg, word: Text|
        #![trigger is_epoch_format(call, format, word)]
        is_epoch_format(call, format, word) && unit == special_unit(lowered(word))
}

/// Whether a call writes this special format.
spec fn is_epoch_format(call: Call, format: Arg, word: Text) -> bool {
    &&& argument(args_of(call), "format"@) == Some(format)
    &&& arg_written(format) == Some(word)
    &&& parameter_of(format) is None
    &&& is_special(lowered(word))
}

/// A text that is written, and is no parameter, is read as it is.
proof fn lemma_literal(q: Asked, format: Arg, word: Text)
    requires
        arg_written(format) == Some(word),
        parameter_of(format) is None,
    ensures
        literal(q, format) == Some(word),
{
}

/// The module's value of a call of a special format is the call's.
proof fn lemma_stamped(
    of: Place,
    made: Term,
    call: Call,
    depth: nat,
    unit: int,
    name: Text,
    boxed: Term,
)
    requires
        depth < DEPTH,
        reads_epoch(call, name, unit),
        !reads_stamps(of.query),
        has_value(of, boxed, Ty::Any, vendors_worth(call, depth)),
        forall|q: Asked, w: World, s: Scope, v0: Value|
            #![trigger of.sees(q, w, s), worth(w, boxed, s, v0)]
            of.sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(
                w,
                made,
                s,
                epoch_value(field(q, name), unit, v0),
            ),
    ensures
        has_value(of, made, Ty::Any, |q: Asked| call_value(q, call, depth)),
{
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies worth(
        w,
        made,
        s,
        call_value(q, call, depth),
    ) && one_string(call_value(q, call, depth)) by {
        let f = field(q, name);
        let v0 = vendors_worth(call, depth)(q);
        assert(worth(w, boxed, s, v0) && one_string(v0));
        reveal(reads_epoch);
        let (format, word) = choose|format: Arg, word: Text|
            #![trigger is_epoch_format(call, format, word)]
            is_epoch_format(call, format, word) && unit == special_unit(lowered(word));
        lemma_literal(q, format, word);
        lemma_value(q, call, depth);
        lemma_said(q, args_of(call), depth);
        assert(named_as(q, args_of(call)));
        lemma_parsed(q, call, format, word, name);
        lemma_special(lowered(word), f, v0);
        lemma_one_special(lowered(word), f);
    }
}

/// A special format gives one value.
proof fn lemma_one_special(format: Text, v: Value)
    ensures
        special_time(format, v) matches Some(value) ==> one_string(value),
{
}

} // verus!

/// Whether a word is a text, its letters from A to Z made small.
#[verus_spec(r => ensures r == (lowered(of@) == word@))]
#[expect(clippy::cast_possible_truncation, reason = "a letter from A to Z")]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "Verus has no specification of `is_ascii_uppercase`"
)]
fn is_word(of: &str, word: &str) -> bool {
    let letters = characters(of);
    let wanted = characters(word);
    proof! { assert(lowered(of@).len() == of@.len()); }
    if letters.len() != wanted.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= letters@.len(),
            letters@ == of@,
            wanted@ == word@,
            letters@.len() == wanted@.len(),
            forall|j: int| 0 <= j < i ==> ascii_lower(#[trigger] of@[j]) == word@[j],
        decreases letters@.len() - i
    ))]
    while i < letters.len() {
        let c = letters[i];
        let small = if matches!(c, 'A'..='Z') {
            (c as u32 + 32) as u8 as char
        } else {
            c
        };
        if small != wanted[i] {
            proof! { assert(lowered(of@)[i as int] != word@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(lowered(of@) =~= word@); }
    true
}

/// The nanoseconds in one of the unit that a special format counts; `None` for another
/// format.
#[verus_spec(r =>
    ensures
        r matches Some(unit) ==> is_special(lowered(format@)) && unit as int == special_unit(lowered(format@))
            && (unit == 1 || unit == 1_000_000 || unit == 1_000_000_000),
)]
fn unit_of(format: &str) -> Option<i64> {
    proof! { letters!["millis" "milliseconds" "unixtimemillis" "seconds" "unixtimeseconds" "unixtime" "nanos"]; }
    if is_word(format, "millis")
        || is_word(format, "milliseconds")
        || is_word(format, "unixtimemillis")
    {
        Some(1_000_000)
    } else if is_word(format, "seconds")
        || is_word(format, "unixtimeseconds")
        || is_word(format, "unixtime")
    {
        proof! {
            let of = lowered(format@);
            assert(of != "millis"@ && of != "milliseconds"@ && of != "unixtimemillis"@) by {
                assert(of[0] == 's' || of[0] == 'u');
                assert(of[0] == 'u' ==> of.len() == 15 || of.len() == 8);
            }
            assert(of != "nanos"@);
        }
        Some(1_000_000_000)
    } else if is_word(format, "nanos") {
        Some(1)
    } else {
        None
    }
}

/// The field and the unit of a call of a special format; `None` for a call that is not
/// proved here.
#[expect(
    clippy::match_like_matches_macro,
    clippy::manual_let_else,
    reason = "Verus has no `matches!` and no `let … else` in code that it runs"
)]
#[verus_spec(r =>
    requires
        !call.stray,
        !call.negated,
        forall|q: Asked| #[trigger] named_as(q, args_of(*call)),
    ensures
        r matches Some((name, unit)) ==> reads_epoch(*call, name@, unit as int)
            && (unit == 1 || unit == 1_000_000 || unit == 1_000_000_000),
)]
fn epoch_call(call: &Call) -> Option<(String, i64)> {
    let names = ["field", "format", "timezone", "caseSensitive", "as"];
    if call.name.as_str() != "parseTimestamp" || !call.only(&names) {
        return None;
    }
    let case = turned_on(call, "caseSensitive", true);
    if !matches!(case, Some(true)) {
        return None;
    }
    let format = call.get("format")?;
    // A saved search's `?p` is a text only once the vendor says which.
    let parameter = match &format.is {
        Given::Expr(expr) => match &expr.is {
            Written::Parameter(_) => true,
            _ => false,
        },
        _ => false,
    };
    if parameter {
        return None;
    }
    let word = format.literal()?;
    let unit = unit_of(&word)?;
    let name = match named(call, "field") {
        Named::Field(name) => name,
        _ => return None,
    };
    proof! {
        let n = names@;
        assert(n[0]@ == "field"@ && n[1]@ == "format"@ && n[2]@ == "timezone"@
            && n[3]@ == "caseSensitive"@ && n[4]@ == "as"@);
        lemma_given(*call, n);
        lemma_argument(call.args@, "format"@);
        reveal(reads_epoch);
        assert(is_epoch_format(*call, *format, word@));
    }
    Some((name, unit))
}

#[verus_verify]
impl Lowerer<'_> {
    /// `parseTimestamp()` in a special format. `None` for a call that is not proved here.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            !call.stray,
            !call.negated,
            forall|q: Asked| #[trigger] named_as(q, args_of(*call)),
        ensures
            final(self).as_before(*old(self)),
            r matches Some(v) ==> has_value(old(self).place(*cols), v.0, v.1, |q: Asked| call_value(q, *call, old(self).depth as nat)),
        decreases room(old(self).depth as nat), 5nat,
    )]
    pub(in crate::cql) fn epoch_stamp(
        &mut self,
        call: &Call,
        cols: &Columns,
    ) -> Option<(Term, Ty)> {
        // `stamp_read` also covers the saved searches; the second test is the meaning's.
        if self.stamp_read || holds_stamps(self.query) {
            return None;
        }
        let (name, unit) = epoch_call(call)?;
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let value = self.read(&name, cols, written).0;
        let boxed = self.boxed_worth(call, cols);
        proof_decl! { let ghost other = boxed; }
        let made = self.epoch_millis_of(value, unit, boxed, call, cols);
        proof! {
            lemma_stamped(old(self).place(*cols), made, *call, old(self).depth as nat, unit as int, name@, other);
        }
        Some((made, Ty::Any))
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// A count where there is a number, the box of the call where the count has none, and
    /// nothing where there is no number.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, d: Value, c: Value, v0: Value|
                #![trigger worth(w, number, s, d), worth(w, millis, s, c), worth(w, boxed, s, v0)]
                worth(w, number, s, d) && worth(w, millis, s, c) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    if there(d) { if there(c) { c } else { v0 } } else { d }),
    )]
    pub(super) fn boxed_unless(
        &self,
        number: Term,
        millis: Term,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (doubled, whole, other) = (number, millis, boxed); }
        let absent = number.again();
        let there_is = present(&self.s, number, at);
        proof_decl! { let ghost numbered = there_is; }
        let kept = millis.again();
        let counted = present(&self.s, millis, at);
        proof_decl! { let ghost (timed, ours) = (counted, kept); }
        let inner = term(&self.s, chosen_if(counted, kept, boxed), at);
        proof_decl! { let ghost (yes, no) = (inner, absent); }
        let r = term(&self.s, chosen_if(there_is, inner, absent), at);
        proof! {
            assert forall|w: World, s: Scope, d: Value, c: Value, v0: Value|
                #![trigger worth(w, doubled, s, d), worth(w, whole, s, c), worth(w, other, s, v0)]
                worth(w, doubled, s, d) && worth(w, whole, s, c) && worth(w, other, s, v0) implies worth(w, r, s,
                    if there(d) { if there(c) { c } else { v0 } } else { d }) by {
                assert(true_when(w, numbered, s, there(d)));
                assert(true_when(w, timed, s, there(c)));
                assert(worth(w, ours, s, c));
                assert(worth(w, no, s, d));
                assert(worth(w, yes, s, if there(c) { c } else { v0 }));
            }
        }
        r
    }

    /// The milliseconds of the time that a number of a unit is.
    #[verus_spec(r =>
        requires
            unit == 1 || unit == 1_000_000 || unit == 1_000_000_000,
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, value, s, v)]
                worth(w, value, s, v) ==> worth(w, r, s, counted_millis(v, unit as int)),
    )]
    fn count_of_unit(&self, value: Term, unit: i64, at: ByteSpan) -> Term {
        let how = if unit == 1_000_000 {
            Fraction::Missing
        } else {
            Fraction::Floor
        };
        proof_decl! { let ghost read = value; }
        let time = term(&self.s, as_a(value, Kind::Time, Some(Duration(unit))), at);
        proof_decl! { let ghost timed = time; }
        let r = term(&self.s, count(time, Duration(1_000_000), how), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, read, s, v)]
                worth(w, read, s, v) implies worth(w, r, s, counted_millis(v, unit as int)) by {
                reveal(counted_millis);
                assert(worth(w, timed, s, cast(v, Kind::Time, Some(unit as int), Fraction::Cut)));
            }
        }
        r
    }

    /// The milliseconds of the time that a number of a unit is, and the box of the call
    /// where the number is of no time of the module's.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    #[verus_spec(r =>
        requires
            unit == 1 || unit == 1_000_000 || unit == 1_000_000_000,
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, value, s, v), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, value, s, v) && worth(w, boxed, s, v0)
                    ==> worth(w, r, s, epoch_value(v, unit as int, v0)),
    )]
    fn epoch_millis_of(
        &self,
        value: Term,
        unit: i64,
        boxed: Term,
        call: &Call,
        cols: &Columns,
    ) -> Term {
        proof_decl! { let ghost (read, other) = (value, boxed); }
        let again = value.again();
        let number = self.numeric(value, Ty::Any, call.at);
        proof_decl! { let ghost doubled = number; }
        proof_decl! { let ghost copy = again; }
        let millis = self.count_of_unit(again, unit, call.at);
        proof_decl! { let ghost whole = millis; }
        let r = self.boxed_unless(number, millis, boxed, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, read, s, v), worth(w, other, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, read, s, v) && worth(w, other, s, v0)
                    implies worth(w, r, s, epoch_value(v, unit as int, v0)) by {
                assert(worth(w, copy, s, v));
                assert(worth(w, doubled, s, double(v)));
                assert(worth(w, whole, s, counted_millis(v, unit as int)));
                lemma_row(w, s, r, doubled, whole, other, v, unit as int, v0);
            }
        }
        r
    }
}
