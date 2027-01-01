//! `parseTimestamp()` of a pattern of Java's with a `timezone` (functions-parsetimestamp,
//! `format`).
//!
//! What is proved (see [`super::super::meaning::times::custom_time`]): the call is worth
//! the milliseconds of the time the text reads as; its box where the text is read as no
//! time and its year is outside 1678 to 2261; nothing for any other text. This is of a
//! pattern with no optional part or offset, whose year stands after parts of fixed width
//! or before them.
//! The others are lowered by `parse_timestamp`.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, is_read_format, parse_time, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    all_texts, between, call, function, length, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, down, int_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fits, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{OnFail, TextUnit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
    together,
};
use crate::cast::{as_a, count};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in, says_term, terms_say};
use crate::placed::{present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_known, lemma_text_worth, there, true_when, worth};
use crate::words::{Fraction, Kind};

#[cfg(verus_keep_ghost)]
use super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::edits::characters::{cut, lemma_substring_node, lemma_substring_out};
#[cfg(verus_keep_ghost)]
use super::super::edits::made::lemma_length_worth;
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_field_one;
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{
    after_year, before_year, custom_time, dates, default_format, epoch_millis, far_year,
    first_read, has_piece, is_special, java_formats, near_year, parse_timestamp_given,
    reads_stamps, written_year, zone_of as zone_named,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{call_value, named_as, takes};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, args_of, argument, field, field_of, flag, literal, literal_of, room,
};
#[cfg(verus_keep_ghost)]
use super::super::numbers::held::{lemma_held, plussed, summed};
use super::super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::super::seen::{Place, one_string};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::spelled;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::held_number;
use super::super::steps::{given, text_written};
use super::super::texts::chosen_if;
use super::super::{Columns, Lowerer, names::chars_of};
#[cfg(verus_keep_ghost)]
use super::epochs::{lemma_given, lemma_said, lemma_value};
use super::pattern::translated;
use super::places::{Places, places};
#[cfg(verus_keep_ghost)]
use super::places::{is_day, is_month, placed};
use super::stamps::holds_stamps;
use super::zone_of;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What is read of a call of a pattern alone.
struct Zoneless {
    name: String,
}

/// What is read of a call of a pattern and a zone.
struct Zoned {
    name: String,
    format: String,
    zone: String,
    year: Spot,
}

// ---- What the module gives
/// The value of a text that is a time, and `other` for one that is read as none.
spec fn read_as(format: Text, zone: Text, s: Text, other: Value) -> Value {
    match parse_time(format, zone, s) {
        Some(at) if fits(at) => epoch_millis(at),
        _ => other,
    }
}

/// Where the four characters of a year stand: so many characters in, or so many before
/// the end.
#[derive(Clone, Copy)]
pub(super) enum Spot {
    Start(i64),
    End(i64),
}

pub(super) open spec fn in_range(spot: Spot) -> bool {
    match spot {
        Spot::Start(b) => 0 <= b <= 10_000,
        Spot::End(a) => 0 <= a <= 10_000,
    }
}

/// The four characters of a value's text at a year's place; nothing of no text, and of a
/// text too long to count from its end.
spec fn digits_of(spot: Spot, u: Value) -> Value {
    match u {
        Value::Str(s) => match spot {
            Spot::Start(b) => Value::Str(between(s, TextUnit::Char, b as int, b + 4)),
            Spot::End(a) => if fits(length(s, TextUnit::Char) as int) {
                let from = length(s, TextUnit::Char) - (a + 4);
                Value::Str(between(s, TextUnit::Char, from, from + 4))
            } else {
                Value::Missing
            },
        },
        _ => Value::Missing,
    }
}

/// Whether the parts of a format have the year there.
spec fn year_stands(ps: Seq<Piece>, spot: Spot) -> bool {
    match spot {
        Spot::Start(b) => before_year(ps) == Some(b as int),
        Spot::End(a) => before_year(ps) is None && after_year(ps) == Some(a as int),
    }
}

/// What a text read as no time gives, by the four characters at its year's place.
#[verifier::opaque]
spec fn outside(digits: Value, v0: Value) -> Value {
    if held_number(digits) is Some && !(digits matches Value::Str(t) && near_year(t)) {
        v0
    } else {
        Value::Missing
    }
}

/// What the call gives of a value, whose year stands at `year`, where its box gives `v0`.
#[verifier::opaque]
spec fn zoned_value(format: Text, zone: Text, year: Spot, v: Value, v0: Value) -> Value {
    match as_text(v) {
        Some(s) => read_as(format, zone, s, outside(digits_of(year, Value::Str(s)), v0)),
        None => Value::Missing,
    }
}

/// The `format` of a call is a text, and that one.
spec fn says(q: Asked, args: Seq<(Text, Arg)>, java: Text) -> bool {
    argument(args, "format"@) matches Some(a) && literal(q, a) == Some(java)
}

/// A call of a pattern and a zone, and what is read of them.
#[verifier::opaque]
spec fn reads_zoned(
    call: Call,
    name: Text,
    java: Text,
    zone: Text,
    format: Text,
    year: Spot,
) -> bool {
    &&& !call.stray
    &&& !call.negated
    &&& call.name@ == "parseTimestamp"@
    &&& takes(call.name@, args_of(call))
    &&& argument(args_of(call), "addErrors"@) is None
    &&& argument(args_of(call), "timezoneAs"@) is None
    &&& argument(args_of(call), "timezoneField"@) is None
    &&& argument(args_of(call), "timezone"@) is Some
    &&& java != default_format()
    &&& !is_special(java.map_values(|c: char| ascii_lower(c)))
    &&& forall|q: Asked| #[trigger] field_of(q, args_of(call), "field"@) == Some(name)
    &&& forall|q: Asked| #[trigger] flag(q, args_of(call), "caseSensitive"@, true) == Some(true)
    &&& forall|q: Asked| #[trigger] says(q, args_of(call), java)
    &&& forall|q: Asked| #[trigger]
        literal_of(q, args_of(call), "timezone"@) matches Some(t) && zone_named(t) == Some(zone)
    &&& java_formats(java) == Some(seq![format])
    &&& dates(format)
    &&& !has_piece(format, Piece::Offset)
    &&& pieces(format) matches Some(ps) && year_stands(ps, year)
}

/// What `parseTimestamp()` says of such a call.
proof fn lemma_zoned(
    q: Asked,
    call: Call,
    name: Text,
    java: Text,
    zone: Text,
    format: Text,
    year: Spot,
    v0: Value,
)
    requires
        reads_zoned(call, name, java, zone, format, year),
        !reads_stamps(q.query),
    ensures
        zoned_value(format, zone, year, field(q, name), v0) == match parse_timestamp_given(
            q,
            args_of(call),
        ) {
            Some(value) => value,
            None => v0,
        },
{
    reveal(reads_zoned);
    reveal(zoned_value);
    reveal(outside);
    let args = args_of(call);
    let v = field(q, name);
    assert(field_of(q, args, "field"@) == Some(name));
    assert(flag(q, args, "caseSensitive"@, true) == Some(true));
    assert(says(q, args, java));
    let t = literal_of(q, args, "timezone"@);
    assert(t matches Some(t) && zone_named(t) == Some(zone));
    assert(parse_timestamp_given(q, args) == custom_time(q, args, java, v));
    let formats = seq![format];
    assert(formats[0] == format);
    assert forall|i: int| 0 <= i < formats.len() implies dates(#[trigger] formats[i]) by {}
    assert(!(exists|i: int|
        0 <= i < formats.len() && has_piece(#[trigger] formats[i], Piece::Offset)));
    if let Some(s) = as_text(v) {
        reveal_with_fuel(first_read, 2);
        assert(formats.skip(1) =~= Seq::<Text>::empty());
        assert(first_read(formats, zone, s) == parse_time(format, zone, s));
        let ps = pieces(format)->0;
        match year {
            Spot::Start(b) => {
                assert(written_year(ps, s) == Some(between(s, TextUnit::Char, b as int, b + 4)));
            },
            Spot::End(a) => {
                let from = length(s, TextUnit::Char) - (a + 4);
                assert(written_year(ps, s) == Some(between(s, TextUnit::Char, from, from + 4)));
                if !fits(length(s, TextUnit::Char) as int) {
                    assert(!far_year(format, s));
                    assert(held_number(Value::Missing) is None);
                }
            },
        }
        assert((exists|i: int| 0 <= i < formats.len() && far_year(#[trigger] formats[i], s))
            == far_year(format, s)) by {
            if far_year(format, s) {
                assert(far_year(formats[0], s));
            }
        }
    }
}

/// The module's value of such a call is the call's.
proof fn lemma_zoned_value(
    of: Place,
    made: Term,
    call: Call,
    depth: nat,
    name: Text,
    java: Text,
    zone: Text,
    format: Text,
    year: Spot,
    boxed: Term,
)
    requires
        depth < DEPTH,
        reads_zoned(call, name, java, zone, format, year),
        forall|q: Asked| #[trigger] named_as(q, args_of(call)),
        !reads_stamps(of.query),
        has_value(of, boxed, Ty::Any, vendors_worth(call, depth)),
        forall|q: Asked, w: World, s: Scope, v0: Value|
            #![trigger of.sees(q, w, s), worth(w, boxed, s, v0)]
            of.sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(
                w,
                made,
                s,
                zoned_value(format, zone, year, field(q, name), v0),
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
        let v0 = vendors_worth(call, depth)(q);
        assert(worth(w, boxed, s, v0) && one_string(v0));
        assert(named_as(q, args_of(call)));
        assert(!call.stray && !call.negated && takes(call.name@, args_of(call)) && call.name@
            == "parseTimestamp"@) by {
            reveal(reads_zoned);
        }
        lemma_value(q, call, depth);
        lemma_said(q, args_of(call), depth);
        lemma_zoned(q, call, name, java, zone, format, year, v0);
        lemma_one_zoned(format, zone, year, field(q, name), v0);
    }
}

proof fn lemma_one_zoned(format: Text, zone: Text, year: Spot, v: Value, v0: Value)
    requires
        one_string(v0),
    ensures
        one_string(zoned_value(format, zone, year, v, v0)),
{
    reveal(zoned_value);
    reveal(outside);
    reveal(int_value);
}

/// What the terms put together, which is the value of the call.
proof fn lemma_assembled(format: Text, zone: Text, year: Spot, v: Value, v0: Value)
    ensures
        ({
            let u = match as_text(v) {
                Some(s) => Value::Str(s),
                None => Value::Missing,
            };
            let x = time_of(u, format, zone);
            zoned_value(format, zone, year, v, v0) == if there(x) {
                cast(x, Kind::Int, Some(1_000_000int), Fraction::Floor)
            } else {
                outside(digits_of(year, u), v0)
            }
        }),
{
    reveal(zoned_value);
    if let Some(s) = as_text(v) {
        lemma_counted(format, zone, s);
    } else {
        reveal(outside);
        reveal(cast);
    }
}

/// Whether four characters are read as a year, and as the December of one.
spec fn january(y: Value) -> bool {
    there(time_of(y, "%Y"@, "UTC"@))
}

spec fn december(y: Value) -> bool {
    there(
        time_of(
            match y {
                Value::Str(t) => Value::Str(t + "12"@),
                _ => Value::Missing,
            },
            "%Y%m"@,
            "UTC"@,
        ),
    )
}

/// The four characters from a place on, where there are both.
spec fn four_at(u: Value, start: Value) -> Value {
    match (u, start) {
        (Value::Str(t), Value::Int(from)) => Value::Str(
            between(t, TextUnit::Char, from as int, from as int + 4),
        ),
        _ => Value::Missing,
    }
}

/// Where four characters and `after` more start, counted from the end of a text.
spec fn start_of(u: Value, after: int) -> Value {
    match u {
        Value::Str(t) => if fits(length(t, TextUnit::Char) as int) {
            Value::Int((length(t, TextUnit::Char) - (after + 4)) as int as _)
        } else {
            Value::Missing
        },
        _ => Value::Missing,
    }
}

/// `substring` of four characters, from a place that may be missing.
proof fn lemma_four_out(e: Env, u: Value, v: Value)
    requires
        u is Str || u is Missing,
        v is Missing || v is Int && fits(v->Int_0 as int),
    ensures
        comes_out(
            e,
            means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) },
            seq![u, v, Value::Int(4)],
            four_at(u, v),
        ),
{
    if v is Missing {
        let f = means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) };
        let args = seq![u, v, Value::Int(4)];
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, f, args, false, inner) == Ok::<Value, Stop>(Value::Missing) by {
            reveal(call);
            let own = args.map_values(|v: Value| one(v));
            assert(own =~= args);
            assert(own[1] is Missing);
            assert(some_missing(own));
        }
    } else {
        let from = v->Int_0 as int;
        lemma_substring_out(e, u, from, 4);
        assert(v == Value::Int(from as int as _));
        assert(cut(u, from, 4) == four_at(u, v));
    }
}

/// What `subtract` works out of two values.
#[verifier::spinoff_prover]
proof fn lemma_subtracting(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Subtract, args, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Subtract, args[0], args[1]),
        ),
{
    reveal(function);
}

/// `subtract` of a small number from a length, which may be missing.
#[verifier::spinoff_prover]
proof fn lemma_less(e: Env, n: Value, less: int)
    requires
        n is Missing || n is Int && 0 <= n->Int_0 && fits(n->Int_0 as int),
        0 <= less <= 20_000,
    ensures
        comes_out(
            e,
            means::Function::Subtract,
            seq![n, Value::Int(less as int as _)],
            match n {
                Value::Int(x) => Value::Int((x - less) as int as _),
                _ => Value::Missing,
            },
        ),
{
    let args = seq![n, Value::Int(less as int as _)];
    let f = means::Function::Subtract;
    let out = match n {
        Value::Int(x) => Value::Int((x - less) as int as _),
        _ => Value::Missing,
    };
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(out) by {
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        if n is Missing {
            assert(own[0] is Missing);
            assert(some_missing(own));
        } else {
            lemma_subtracting(e, args, inner);
            assert(!some_missing(own));
            assert(!some_list(own, 0));
            assert(arithmetic(Operation::Subtract, args[0], args[1]) == out);
        }
        reveal(call);
    }
}

// ---- Without a `timezone`
/// A call of a pattern alone.
#[verifier::opaque]
spec fn reads_zoneless(call: Call, name: Text, java: Text) -> bool {
    &&& !call.stray
    &&& !call.negated
    &&& call.name@ == "parseTimestamp"@
    &&& takes(call.name@, args_of(call))
    &&& argument(args_of(call), "addErrors"@) is None
    &&& argument(args_of(call), "timezoneAs"@) is None
    &&& argument(args_of(call), "timezoneField"@) is None
    &&& argument(args_of(call), "timezone"@) is None
    &&& java != default_format()
    &&& !is_special(java.map_values(|c: char| ascii_lower(c)))
    &&& forall|q: Asked| #[trigger] field_of(q, args_of(call), "field"@) == Some(name)
    &&& forall|q: Asked| #[trigger] flag(q, args_of(call), "caseSensitive"@, true) == Some(true)
    &&& forall|q: Asked| #[trigger] says(q, args_of(call), java)
    &&& java_formats(java) matches Some(of) && of.len() == 1 && dates(of[0]) && !has_piece(
        of[0],
        Piece::Offset,
    )
}

/// Such a call of that field, whatever its pattern.
spec fn zoneless_read(call: Call, name: Text) -> bool {
    exists|java: Text| #[trigger] reads_zoneless(call, name, java)
}

/// The module's value of such a call is the call's: no time where the event has no
/// field `@timezone`, and else the call's box.
#[verifier::spinoff_prover]
proof fn lemma_zoneless(
    of: Place,
    made: Term,
    call: Call,
    depth: nat,
    name: Text,
    java: Text,
    boxed: Term,
)
    requires
        depth < DEPTH,
        reads_zoneless(call, name, java),
        forall|q: Asked| #[trigger] named_as(q, args_of(call)),
        !reads_stamps(of.query),
        has_value(of, boxed, Ty::Any, vendors_worth(call, depth)),
        forall|q: Asked, w: World, s: Scope, v0: Value|
            #![trigger of.sees(q, w, s), worth(w, boxed, s, v0)]
            of.sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(
                w,
                made,
                s,
                if there(field(q, "@timezone"@)) {
                    v0
                } else {
                    Value::Missing
                },
            ),
    ensures
        has_value(of, made, Ty::Any, |q: Asked| call_value(q, call, depth)),
{
    reveal(reads_zoneless);
    assert forall|q: Asked, w: World, s: Scope| #[trigger] of.sees(q, w, s) implies worth(
        w,
        made,
        s,
        call_value(q, call, depth),
    ) && one_string(call_value(q, call, depth)) by {
        let v0 = vendors_worth(call, depth)(q);
        assert(worth(w, boxed, s, v0) && one_string(v0));
        assert(named_as(q, args_of(call)));
        lemma_value(q, call, depth);
        lemma_said(q, args_of(call), depth);
        let args = args_of(call);
        let v = field(q, name);
        assert(field_of(q, args, "field"@) == Some(name));
        assert(flag(q, args, "caseSensitive"@, true) == Some(true));
        assert(says(q, args, java));
        assert(parse_timestamp_given(q, args) == custom_time(q, args, java, v));
        let formats = java_formats(java)->0;
        assert forall|i: int| 0 <= i < formats.len() implies dates(#[trigger] formats[i]) by {}
        assert(!(exists|i: int|
            0 <= i < formats.len() && has_piece(#[trigger] formats[i], Piece::Offset)));
    }
}

// ---- The terms
/// The formats that tell a year are read.
proof fn lemma_year_formats()
    ensures
        is_read_format("%Y"@),
        is_read_format("%Y%m"@),
{
    reveal(is_read_format);
    reveal_strlit("%Y");
    reveal_strlit("%Y%m");
    let one = "%Y"@;
    let two = "%Y%m"@;
    assert(pieces(one) == Some(seq![Piece::Year])) by {
        reveal_with_fuel(pieces, 2);
        assert(one.skip(1)[0] == 'Y');
        assert(one.skip(2) =~= Seq::<char>::empty());
        assert(seq![Piece::Year] + Seq::<Piece>::empty() =~= seq![Piece::Year]);
    }
    let month = Piece::Month { short: false };
    assert(pieces(two) == Some(seq![Piece::Year, month])) by {
        reveal_with_fuel(pieces, 3);
        assert(two.skip(1)[0] == 'Y');
        let rest = two.skip(2);
        assert(rest[0] == '%' && rest.skip(1)[0] == 'm');
        assert(rest.skip(2) =~= Seq::<char>::empty());
        assert(seq![month] + Seq::<Piece>::empty() =~= seq![month]);
        assert(seq![Piece::Year] + seq![month] =~= seq![Piece::Year, month]);
    }
}

/// What `parse_time` gives of a text, or of nothing.
spec fn time_of(v: Value, format: Text, zone: Text) -> Value {
    match v {
        Value::Str(s) => match parse_time(format, zone, s) {
            Some(at) if fits(at) => Value::Time(at as int as _),
            _ => Value::Missing,
        },
        _ => Value::Missing,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_parse_worth(
    first: Term,
    dressed: Term,
    r: Term,
    arg: Term,
    format: Text,
    zone: Text,
    w: World,
    s: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("parse_time"@, each(seq![arg])),
        put_in(first.formal(), "format"@, formal::Json::Str(format), dressed.formal()),
        put_in(dressed.formal(), "zone"@, formal::Json::Str(zone), r.formal()),
        zone.len() > 0,
        is_read_format(format),
        v is Str || v is Missing,
        worth(w, arg, s, v),
    ensures
        worth(w, r, s, time_of(v, format, zone)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"];
    letters!["truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"];
    letters!["sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"];
    letters!["format_time" "parse_time" "call" "args" "lists" "field" "const" "format" "zone" "on_fail" "open"];
    let args = each(seq![arg]);
    let (i, j) = (formal::Json::Str(format), formal::Json::Str(zone));
    lemma_calls("parse_time"@, args);
    lemma_option(first.formal(), "parse_time"@, args, "format"@, i, dressed.formal());
    lemma_option(dressed.formal(), "parse_time"@, args, "zone"@, j, r.formal());
    assert(form::name_option(j) matches Some(c) ==> c == means::Choice::Set(zone)) by {
        assert(!opentide_semantics::canonical::has_key(j, "open"@));
    }
    let f = means::Function::ParseTime {
        format,
        zone: means::Choice::Set(zone),
        on_fail: means::Choice::Set(OnFail::Missing),
    };
    assert(made_call(r, f, seq![arg])) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == f && terms_say(args, xs)) by {
            let deep = lemma_called(r.formal(), "parse_time"@, args, x);
            reveal(form::function_form);
            reveal(form::parse_time_form);
            assert(opentide_semantics::canonical::get(r.formal(), "zone"@) == Some(j));
            assert(opentide_semantics::canonical::get(r.formal(), "format"@) == Some(i));
            assert(opentide_semantics::canonical::get(r.formal(), "on_fail"@) is None);
        }
    }
    let values = seq![v];
    let out = time_of(v, format, zone);
    assert(comes_out(w.env, f, values, out)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            let own = values.map_values(|v: Value| one(v));
            assert(own =~= values);
            reveal(call);
            reveal(function);
            assert(taken(w.env, means::Choice::Set(OnFail::Missing)) == OnFail::Missing);
        }
    }
    lemma_call_worth(w, r, f, seq![arg], s, values, out);
}

/// The milliseconds counted of a time are those of the meaning.
proof fn lemma_counted(format: Text, zone: Text, s: Text)
    ensures
        cast(time_of(Value::Str(s), format, zone), Kind::Int, Some(1_000_000int), Fraction::Floor)
            == match parse_time(format, zone, s) {
            Some(at) if fits(at) => epoch_millis(at),
            _ => Value::Missing,
        },
{
    reveal(cast);
    reveal(int_value);
    if let Some(at) = parse_time(format, zone, s) {
        if fits(at) {
            assert(fits(down(at, 1_000_000)));
        }
    }
}

/// The text of one value is its text, or nothing.
proof fn lemma_texted(v: Value)
    requires
        one(v) == v,
    ensures
        cast(v, Kind::Str, None, Fraction::Cut) == match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        },
{
    reveal(cast);
}

/// Two texts put together are one.
proof fn lemma_two_together(a: Value, b: Text)
    requires
        a is Str || a is Missing,
    ensures
        together(seq![a, Value::Str(b)], Seq::empty()) == match a {
            Value::Str(t) => Value::Str(t + b),
            _ => Value::Missing,
        },
{
    let values = seq![a, Value::Str(b)];
    assert(values.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Value>::empty());
    reveal_with_fuel(all_texts, 3);
    reveal_with_fuel(joined, 3);
    if let Value::Str(t) = a {
        let texts = seq![t, b];
        assert(all_texts(values)->0 =~= texts);
        assert(texts.drop_last() =~= seq![t]);
        assert(t + Seq::<char>::empty() + b =~= t + b);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `parse_time` of a text in a format.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
            is_read_format(format@),
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, text, s, v)]
                worth(w, text, s, v) && (v is Str || v is Missing) ==> worth(w, r, s, time_of(v, format@, zone@)),
    )]
    fn parsed(&self, text: Term, format: &str, zone: &str, at: ByteSpan) -> Term {
        let args = vec![text];
        proof_decl! { let ghost asked = args@; }
        let first = Term::call("parse_time", args);
        proof_decl! { let ghost bare = first; }
        let dressed = first.with("format", format);
        proof_decl! { let ghost shaped = dressed; }
        let time = dressed.with("zone", zone);
        proof_decl! { let ghost when = time; }
        let r = term(&self.s, time, at);
        proof! {
            assert(asked =~= seq![text]);
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, text, s, v)]
                worth(w, text, s, v) && (v is Str || v is Missing) implies worth(w, r, s, time_of(v, format@, zone@)) by {
                lemma_parse_worth(bare, shaped, when, text, format@, zone@, w, s, v);
            }
        }
        r
    }

    /// The four characters of a text from a place on.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, text, s, u), worth(w, start, s, v)]
                worth(w, text, s, u) && worth(w, start, s, v) && (u is Str || u is Missing) && (v is Missing
                    || v is Int && fits(v->Int_0 as int)) ==> worth(w, r, s, four_at(u, v)),
    )]
    fn four(&self, text: Term, start: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (of, from) = (text, start); }
        let four = self.whole(4, at);
        proof_decl! { let ghost many = four; }
        let args = vec![text, start, four];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("substring", args);
        proof_decl! { let ghost bare = first; }
        let cut_ = first.with("unit", "char");
        proof_decl! { let ghost dressed = cut_; }
        let r = term(&self.s, cut_, at);
        proof! {
            reveal_strlit("char");
            assert(given =~= seq![of, from, many]);
            lemma_substring_node(bare.formal(), dressed, given);
            assert forall|w: World, s: Scope, u: Value, v: Value|
                #![trigger worth(w, of, s, u), worth(w, from, s, v)]
                worth(w, of, s, u) && worth(w, from, s, v) && (u is Str || u is Missing) && (v is Missing
                    || v is Int && fits(v->Int_0 as int)) implies worth(w, r, s, four_at(u, v)) by {
                let values = seq![u, v, Value::Int(4)];
                lemma_four_out(w.env, u, v);
                assert(worth(w, many, s, values[2]));
                assert forall|i: int| 0 <= i < 3 implies worth(w, #[trigger] given[i], s, values[i]) by {}
                lemma_call_worth(w, dressed, means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) }, given, s, values, four_at(u, v));
            }
        }
        r
    }

    /// The four characters of a text at a year's place.
    #[verus_spec(r =>
        requires
            in_range(year),
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, text, s, u)]
                worth(w, text, s, u) && (u is Str || u is Missing) ==> worth(w, r, s, digits_of(year, u)),
    )]
    fn digits(&self, text: Term, year: Spot, at: ByteSpan) -> Term {
        proof_decl! { let ghost of = text; }
        match year {
            Spot::Start(before) => {
                let start = self.whole(before, at);
                proof_decl! { let ghost from = start; }
                let r = self.four(text, start, at);
                proof! {
                    assert forall|w: World, s: Scope, u: Value|
                        #![trigger worth(w, of, s, u)]
                        worth(w, of, s, u) && (u is Str || u is Missing) implies worth(w, r, s, digits_of(year, u)) by {
                        assert(worth(w, from, s, Value::Int(before as int as _)));
                        assert(four_at(u, Value::Int(before as int as _)) == digits_of(year, u));
                    }
                }
                r
            }
            Spot::End(after) => {
                let copy = text.again();
                proof_decl! { let ghost copied = copy; }
                let start = self.start_from_end(copy, after, at);
                proof_decl! { let ghost from = start; }
                let r = self.four(text, start, at);
                proof! {
                    assert forall|w: World, s: Scope, u: Value|
                        #![trigger worth(w, of, s, u)]
                        worth(w, of, s, u) && (u is Str || u is Missing) implies worth(w, r, s, digits_of(year, u)) by {
                        assert(worth(w, copied, s, u));
                        let v = start_of(u, after as int);
                        assert(worth(w, from, s, v));
                        assert(four_at(u, v) == digits_of(year, u));
                    }
                }
                r
            }
        }
    }

    /// Where four characters and `after` more start, counted from the end of a text.
    #[verus_spec(r =>
        requires
            0 <= after <= 10_000,
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, text, s, u)]
                worth(w, text, s, u) && (u is Str || u is Missing) ==> worth(w, r, s, start_of(u, after as int)),
    )]
    fn start_from_end(&self, text: Term, after: i64, at: ByteSpan) -> Term {
        proof_decl! { let ghost of = text; }
        let args = vec![text];
        proof_decl! { let ghost asked = args@; }
        let first = Term::call("length", args);
        proof_decl! { let ghost bare = first; }
        let counted = first.with("unit", "char");
        proof_decl! { let ghost dressed = counted; }
        let length_ = term(&self.s, counted, at);
        proof_decl! { let ghost long = length_; }
        let much = self.whole(after + 4, at);
        proof_decl! { let ghost taken_ = much; }
        let r = self.two("subtract", length_, much, at);
        proof! {
            reveal_strlit("char");
            reveal_strlit("subtract");
            reveal_strlit("add");
            assert(asked =~= seq![of]);
            let both = seq![long, taken_];
            let f = means::Function::Subtract;
            assert(made_call(r, f, both)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
                x matches means::Term::Call(g, xs, false) && g == f && terms_say(each(both), xs)) by {
                    lemma_known("subtract"@, each(both), x->Call_0);
                }
            }
            assert forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, of, s, u)]
                worth(w, of, s, u) && (u is Str || u is Missing) implies worth(w, r, s, start_of(u, after as int)) by {
                lemma_length_worth(bare.formal(), dressed, of, crate::words::TextUnit::Char, w, s, u);
                let n = if u is Missing {
                    Value::Missing
                } else {
                    int_value(length(as_text(u)->0, TextUnit::Char) as int)
                };
                assert(worth(w, long, s, n));
                let values = seq![n, Value::Int((after + 4) as int as _)];
                assert(worth(w, taken_, s, values[1]));
                assert forall|i: int| 0 <= i < 2 implies worth(w, #[trigger] both[i], s, values[i]) by {}
                reveal(int_value);
                lemma_less(w.env, n, after + 4);
                lemma_call_worth(w, r, f, both, s, values, start_of(u, after as int));
            }
        }
        r
    }

    /// Whether a text is a time in a format, and its milliseconds.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
            is_read_format(format@),
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, text, s, u)]
                worth(w, text, s, u) && (u is Str || u is Missing) ==> true_when(w, r.0, s, there(time_of(u, format@, zone@)))
                    && worth(w, r.1, s, cast(time_of(u, format@, zone@), Kind::Int, Some(1_000_000int), Fraction::Floor)),
    )]
    fn read_time(&self, text: Term, format: &str, zone: &str, at: ByteSpan) -> (Predicate, Term) {
        proof_decl! { let ghost read = text; }
        let time = self.parsed(text, format, zone, at);
        let again = time.again();
        proof_decl! { let ghost (timed, timed_too) = (time, again); }
        let counted = term(
            &self.s,
            count(again, Duration(1_000_000), Fraction::Floor),
            at,
        );
        proof_decl! { let ghost millis = counted; }
        let r = (present(&self.s, time, at), counted);
        proof! {
            assert forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, read, s, u)]
                worth(w, read, s, u) && (u is Str || u is Missing) implies true_when(w, r.0, s, there(time_of(u, format@, zone@)))
                    && worth(w, r.1, s, cast(time_of(u, format@, zone@), Kind::Int, Some(1_000_000int), Fraction::Floor)) by {
                let x = time_of(u, format@, zone@);
                assert(worth(w, timed, s, x));
                assert(worth(w, timed_too, s, x));
                assert(worth(w, millis, s, cast(x, Kind::Int, Some(1_000_000int), Fraction::Floor)));
            }
        }
        r
    }

    /// Whether four characters are read as a year, and as the December of one.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, y: Value|
                #![trigger worth(w, digits, s, y)]
                worth(w, digits, s, y) && (y is Str || y is Missing) ==> true_when(w, r.0, s, january(y))
                    && true_when(w, r.1, s, december(y)),
    )]
    fn probes(&self, digits: Term, at: ByteSpan) -> (Predicate, Predicate) {
        proof_decl! { let ghost cut_ = digits; }
        let (one_more, two_more) = (digits.again(), digits);
        proof_decl! { let ghost (d1, d2) = (one_more, two_more); }
        proof! {
            lemma_year_formats();
            reveal_strlit("UTC");
        }
        let january_ = self.parsed(one_more, "%Y", "UTC", at);
        proof_decl! { let ghost jan = january_; }
        let month = term(&self.s, Term::text("12"), at);
        proof_decl! { let ghost twelve = month; }
        let both = vec![two_more, month];
        proof_decl! { let ghost put = both@; }
        let joined_ = crate::called::concat(both);
        proof_decl! { let ghost bare = joined_; }
        let twelfth = term(&self.s, joined_, at);
        proof_decl! { let ghost last = twelfth; }
        let december_ = self.parsed(twelfth, "%Y%m", "UTC", at);
        proof_decl! { let ghost dec = december_; }
        let r = (
            present(&self.s, january_, at),
            present(&self.s, december_, at),
        );
        proof! {
            assert forall|w: World, s: Scope, y: Value|
                #![trigger worth(w, cut_, s, y)]
                worth(w, cut_, s, y) && (y is Str || y is Missing) implies true_when(w, r.0, s, january(y))
                    && true_when(w, r.1, s, december(y)) by {
                assert(worth(w, d1, s, y));
                assert(worth(w, d2, s, y));
                let a = time_of(y, "%Y"@, "UTC"@);
                assert(worth(w, jan, s, a));
                lemma_text_worth(w, twelve, s, "12"@);
                let values = seq![y, Value::Str("12"@)];
                assert forall|i: int| 0 <= i < 2 implies worth(w, #[trigger] put[i], s, values[i]) by {}
                assert(all_worth(w, put, s, values));
                lemma_two_together(y, "12"@);
                let z = together(values, Seq::empty());
                assert(worth(w, bare, s, z));
                assert(worth(w, last, s, z));
                let b = time_of(z, "%Y%m"@, "UTC"@);
                assert(worth(w, dec, s, b));
                assert(true_when(w, r.0, s, there(a)));
                assert(true_when(w, r.1, s, there(b)));
            }
        }
        r
    }

    /// The box for a number, unsigned, that is not read as a year and its December, and
    /// nothing for any other.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, j: bool, d: bool, i: bool, p: bool, v0: Value|
                #![trigger true_when(w, jan, s, j), true_when(w, dec, s, d), true_when(w, whole, s, i), true_when(w, plus, s, p), worth(w, boxed, s, v0)]
                true_when(w, jan, s, j) && true_when(w, dec, s, d) && true_when(w, whole, s, i) && true_when(w, plus, s, p)
                    && worth(w, boxed, s, v0) ==> worth(w, r, s, if i && !p && !(j && d) { v0 } else { Value::Missing }),
    )]
    fn picked(
        &self,
        jan: Predicate,
        dec: Predicate,
        whole: Predicate,
        plus: Predicate,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (j_, d_, i_, p_, other) = (jan, dec, whole, plus, boxed); }
        let far = boxed.again();
        proof_decl! { let ghost far_too = far; }
        let nothing = term(&self.s, Term::constant(Constant::Missing), at);
        let none_too = nothing.again();
        let none_three = nothing.again();
        proof_decl! { let ghost (gone, gone_too, gone_three) = (nothing, none_too, none_three); }
        let near = term(&self.s, chosen_if(dec, nothing, boxed), at);
        proof_decl! { let ghost by_dec = near; }
        let near = term(&self.s, chosen_if(jan, near, far), at);
        proof_decl! { let ghost by_jan = near; }
        let signed = term(&self.s, chosen_if(plus, none_too, near), at);
        proof_decl! { let ghost by_plus = signed; }
        let r = term(&self.s, chosen_if(whole, signed, none_three), at);
        proof! {
            assert forall|w: World, s: Scope, j: bool, d: bool, i: bool, p: bool, v0: Value|
                #![trigger true_when(w, j_, s, j), true_when(w, d_, s, d), true_when(w, i_, s, i), true_when(w, p_, s, p), worth(w, other, s, v0)]
                true_when(w, j_, s, j) && true_when(w, d_, s, d) && true_when(w, i_, s, i) && true_when(w, p_, s, p)
                    && worth(w, other, s, v0) implies worth(w, r, s, if i && !p && !(j && d) { v0 } else { Value::Missing }) by {
                lemma_constant_worth(w, Constant::Missing, gone, s);
                assert(worth(w, gone_too, s, Value::Missing));
                assert(worth(w, gone_three, s, Value::Missing));
                assert(worth(w, far_too, s, v0));
                let after_dec = if d { Value::Missing } else { v0 };
                assert(worth(w, by_dec, s, after_dec));
                let after_jan = if j { after_dec } else { v0 };
                assert(worth(w, by_jan, s, after_jan));
                if i {
                    assert(worth(w, by_plus, s, if p { Value::Missing } else { after_jan }));
                }
            }
        }
        r
    }

    /// The box where the four characters are a year outside 1678 to 2261, and nothing
    /// for any other text.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, y: Value, v0: Value|
                #![trigger worth(w, digits, s, y), worth(w, boxed, s, v0)]
                worth(w, digits, s, y) && (y is Str || y is Missing) && worth(w, boxed, s, v0) ==> worth(w, r, s, outside(y, v0)),
    )]
    fn beyond(&self, digits: Term, boxed: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (cut_, other) = (digits, boxed); }
        let again = digits.again();
        proof_decl! { let ghost copied = again; }
        let (_, whole, plus) = self.held(digits, at);
        proof_decl! { let ghost (is_int, is_plus) = (whole, plus); }
        let (jan, dec) = self.probes(again, at);
        proof_decl! { let ghost (j_, d_) = (jan, dec); }
        let r = self.picked(jan, dec, whole, plus, boxed, at);
        proof! {
            assert forall|w: World, s: Scope, y: Value, v0: Value|
                #![trigger worth(w, cut_, s, y), worth(w, other, s, v0)]
                worth(w, cut_, s, y) && (y is Str || y is Missing) && worth(w, other, s, v0) implies worth(w, r, s, outside(y, v0)) by {
                reveal(outside);
                lemma_held(y);
                assert(one(y) == y);
                assert(true_when(w, is_int, s, summed(y) is Int));
                assert(true_when(w, is_plus, s, plussed(y)));
                assert(worth(w, copied, s, y));
                assert(true_when(w, j_, s, january(y)));
                assert(true_when(w, d_, s, december(y)));
                if let Value::Str(t) = y {
                    assert((january(y) && december(y)) == near_year(t));
                }
            }
        }
        r
    }

    /// The milliseconds of the time a text is in a format; `boxed` where it is read as
    /// none and the year, `year` characters in, is outside 1678 to 2261.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
            is_read_format(format@),
            in_range(year),
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one(v) == v && worth(w, boxed, s, v0) ==> worth(w, r, s, zoned_value(format@, zone@, year, v, v0)),
    )]
    fn zoned_millis(
        &self,
        value: Term,
        boxed: Term,
        format: &str,
        zone: &str,
        year: Spot,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (read, other) = (value, boxed); }
        let text = term(&self.s, as_a(value, Kind::Str, None), at);
        proof_decl! { let ghost texted = text; }
        let first = text.again();
        proof_decl! { let ghost (one_copy, two_copy) = (first, text); }
        let (has_time, counted) = self.read_time(first, format, zone, at);
        proof_decl! { let ghost (t, millis) = (has_time, counted); }
        let digits = self.digits(text, year, at);
        proof_decl! { let ghost cut_ = digits; }
        let beyond = self.beyond(digits, boxed, at);
        proof_decl! { let ghost far = beyond; }
        let r = term(&self.s, chosen_if(has_time, counted, beyond), at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, read, s, v), worth(w, other, s, v0)]
                worth(w, read, s, v) && one(v) == v && worth(w, other, s, v0) implies worth(w, r, s, zoned_value(format@, zone@, year, v, v0)) by {
                lemma_texted(v);
                let u = cast(v, Kind::Str, None, Fraction::Cut);
                assert(worth(w, texted, s, u));
                assert(worth(w, one_copy, s, u));
                assert(worth(w, two_copy, s, u));
                let x = time_of(u, format@, zone@);
                assert(true_when(w, t, s, there(x)));
                let c = cast(x, Kind::Int, Some(1_000_000int), Fraction::Floor);
                assert(worth(w, millis, s, c));
                let y = digits_of(year, u);
                assert(worth(w, cut_, s, y));
                assert(y is Str || y is Missing);
                let rest = outside(y, v0);
                assert(worth(w, far, s, rest));
                assert(worth(w, r, s, if there(x) { c } else { rest }));
                lemma_assembled(format@, zone@, year, v, v0);
            }
        }
        r
    }

    /// No time where the event has no field `@timezone`, and else the box.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, *boxed, s, v0) ==> worth(w, r, s,
                    if there(field(q, "@timezone"@)) { v0 } else { Value::Missing }),
    )]
    fn unless_named(&self, boxed: &Term, cols: &Columns, at: ByteSpan) -> Term {
        let nothing = term(&self.s, Term::constant(Constant::Missing), at);
        proof_decl! { let ghost gone = nothing; }
        let r = self.unless_zoned(nothing, boxed, cols, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, *boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, *boxed, s, v0) implies worth(w, r, s,
                    if there(field(q, "@timezone"@)) { v0 } else { Value::Missing }) by {
                lemma_constant_worth(w, Constant::Missing, gone, s);
                assert(worth(w, gone, s, Value::Missing));
            }
        }
        r
    }

    /// `parseTimestamp()` of a pattern without a `timezone`: "the timestamp will not be
    /// parsed" unless the field `@timezone` names one, which only the vendor reads.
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
    pub(in crate::cql) fn zoneless_stamp(
        &mut self,
        call: &Call,
        cols: &Columns,
    ) -> Option<(Term, Ty)> {
        if self.stamp_read || holds_stamps(self.query) {
            return None;
        }
        let _field = zoneless_call(call)?.name;
        let boxed = self.boxed_worth(call, cols);
        proof_decl! { let ghost other = boxed; }
        let made = self.unless_named(&boxed, cols, call.at);
        proof! {
            let java = choose|j: Text| #[trigger] reads_zoneless(*call, _field@, j);
            lemma_zoneless(old(self).place(*cols), made, *call, old(self).depth as nat, _field@, java, other);
        }
        Some((made, Ty::Any))
    }

    /// `parseTimestamp()` of a pattern with a `timezone`. `None` for a call that is not
    /// proved here.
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
    pub(in crate::cql) fn zoned_stamp(
        &mut self,
        call: &Call,
        cols: &Columns,
    ) -> Option<(Term, Ty)> {
        // `stamp_read` also covers the saved searches; the second test is the meaning's.
        if self.stamp_read || holds_stamps(self.query) {
            return None;
        }
        let read = zoned_call(call)?;
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let value = self.read(&read.name, cols, written).0;
        let boxed = self.boxed_worth(call, cols);
        proof_decl! { let ghost other = boxed; }
        let made = self.zoned_millis(
            value,
            boxed,
            read.format.as_str(),
            read.zone.as_str(),
            read.year,
            call.at,
        );
        proof! {
            let (name, format, zone, year) = (read.name@, read.format@, read.zone@, read.year);
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, other, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, other, s, v0) implies worth(
                    w,
                    made,
                    s,
                    zoned_value(format, zone, year, field(q, name), v0),
                ) by {
                lemma_field_one(q, name);
            }
            let java = choose|java: Text| #[trigger] reads_zoned(*call, name, java, zone, format, year);
            lemma_zoned_value(old(self).place(*cols), made, *call, old(self).depth as nat, name, java, zone, format, year, other);
        }
        Some((made, Ty::Any))
    }
}

verus! {

spec fn no_y(s: Text) -> bool
    decreases s.len(),
{
    s.len() == 0 || (s.last() != 'y' && no_y(s.drop_last()))
}

proof fn lemma_no_y(s: Text, i: int)
    requires
        no_y(s),
        0 <= i < s.len(),
    ensures
        s[i] != 'y',
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_no_y(s.drop_last(), i);
    }
}

proof fn lemma_special_have_no_y()
    ensures
        forall|s: Text| #[trigger] is_special(s) ==> no_y(s),
{
    letters!["millis" "milliseconds" "unixtimemillis" "seconds" "unixtimeseconds" "unixtime" "nanos"];
    reveal_with_fuel(no_y, 16);
    assert(no_y("millis"@));
    assert(no_y("milliseconds"@));
    assert(no_y("unixtimemillis"@));
    assert(no_y("seconds"@));
    assert(no_y("unixtimeseconds"@));
    assert(no_y("unixtime"@));
    assert(no_y("nanos"@));
}

} // verus!

/// Whether a pattern has a `y`, which no special format has.
#[verus_spec(r =>
    ensures
        r ==> !is_special(java@.map_values(|c: char| ascii_lower(c))),
)]
fn has_y(java: &str) -> bool {
    let all = chars_of(java);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == java@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == 'y' {
            proof! {
                let small = java@.map_values(|c: char| ascii_lower(c));
                assert(small[i as int] == 'y');
                lemma_special_have_no_y();
                assert(is_special(small) ==> no_y(small));
                if no_y(small) {
                    lemma_no_y(small, i as int);
                }
            }
            return true;
        }
        i += 1;
    }
    false
}

/// The pattern of a call, where it is written as a text.
#[verus_spec(r =>
    ensures
        r matches Some(java) ==> java@ != default_format() && !is_special(
            java@.map_values(|c: char| ascii_lower(c)),
        ) && forall|q: Asked| #[trigger] says(q, args_of(*call), java@),
)]
fn pattern_of(call: &Call) -> Option<&String> {
    let java = text_written(given(call, "format")?)?;
    if java.as_str() == "yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX" || !has_y(java.as_str()) {
        return None;
    }
    Some(java)
}

/// The zone that the `timezone` of a call names.
#[verus_spec(r =>
    ensures
        r matches Some(zone) ==> zone@.len() > 0 && argument(args_of(*call), "timezone"@) is Some
            && forall|q: Asked|
            #[trigger] literal_of(q, args_of(*call), "timezone"@) matches Some(t) && zone_named(t)
                == Some(zone@),
)]
fn zone_written(call: &Call) -> Option<String> {
    let written = text_written(given(call, "timezone")?)?;
    let zone = zone_of(written.as_str())?;
    proof! {
        assert forall|q: Asked|
            #[trigger] literal_of(q, args_of(*call), "timezone"@) matches Some(t) && zone_named(t)
                == Some(zone@) by {}
    }
    Some(zone)
}

/// A pattern that tells a date, in the letters of `strftime`, and what those say.
#[verus_spec(r =>
    ensures
        r matches Some((format, of)) ==> java_formats(java@) == Some(seq![format@]) && dates(
            format@,
        ) && !has_piece(format@, Piece::Offset) && is_read_format(format@) && (pieces(format@) matches Some(
            ps,
        ) && placed(ps, of)) && (of.before matches Some(b) ==> b <= 10_000 || of.after is None || true),
)]
fn dated_format(java: &str) -> Option<(String, Places)> {
    let format = translated(java)?;
    let all = chars_of(format.as_str());
    if all.len() > 1024 {
        return None;
    }
    let of = places(&all, 0)?;
    if of.day && !of.month {
        return None;
    }
    proof! {
        reveal(is_read_format);
        assert(all@.skip(0) =~= format@);
        let f = format@;
        let ps = pieces(f)->0;
        let has = |p: Piece| has_piece(f, p);
        assert(has_piece(f, Piece::Day { short: true }) || has_piece(f, Piece::Day { short: false }) ==> of.day) by {
            if has_piece(f, Piece::Day { short: true }) {
                let k = choose|k: int| 0 <= k < ps.len() && ps[k] == (Piece::Day { short: true });
                assert(is_day(ps[k]));
            }
            if has_piece(f, Piece::Day { short: false }) {
                let k = choose|k: int| 0 <= k < ps.len() && ps[k] == (Piece::Day { short: false });
                assert(is_day(ps[k]));
            }
        }
        if of.month {
            let k = choose|k: int| 0 <= k < ps.len() && is_month(#[trigger] ps[k]);
            match ps[k] {
                Piece::Month { short } => {
                    assert(has_piece(f, Piece::Month { short })) by {
                        assert(ps.contains(Piece::Month { short }));
                    }
                },
                Piece::MonthName { short } => {
                    assert(has_piece(f, Piece::MonthName { short })) by {
                        assert(ps.contains(Piece::MonthName { short }));
                    }
                },
                _ => {},
            }
        }
    }
    Some((format, of))
}

/// The format of a pattern that is proved with a zone, and where its year stands.
#[verus_spec(r =>
    ensures
        r matches Some((format, year)) ==> java_formats(java@) == Some(seq![format@]) && dates(
            format@,
        ) && !has_piece(format@, Piece::Offset) && is_read_format(format@) && (pieces(format@) matches Some(
            ps,
        ) && year_stands(ps, year)) && in_range(year),
)]
fn format_of(java: &str) -> Option<(String, Spot)> {
    let (format, of) = dated_format(java)?;
    let year = match (of.before, of.after) {
        (Some(before), _) if before <= 10_000 => Spot::Start(before),
        (None, Some(after)) if after <= 10_000 => Spot::End(after),
        _ => return None,
    };
    Some((format, year))
}

/// The field of a call of a pattern alone that is proved here.
#[expect(
    clippy::manual_let_else,
    reason = "Verus has no `let … else` in code that it runs"
)]
#[verus_spec(r =>
    requires
        !call.stray,
        !call.negated,
    ensures
        r matches Some(read) ==> zoneless_read(*call, read.name@),
)]
fn zoneless_call(call: &Call) -> Option<Zoneless> {
    let names = ["field", "format", "timezone", "caseSensitive", "as"];
    if call.name.as_str() != "parseTimestamp"
        || !call.only(&names)
        || call.get("timezone").is_some()
    {
        return None;
    }
    let case = turned_on(call, "caseSensitive", true);
    if !matches!(case, Some(true)) {
        return None;
    }
    let java = pattern_of(call)?;
    let _ = dated_format(java.as_str())?;
    let name = match named(call, "field") {
        Named::Field(name) => name,
        _ => return None,
    };
    let read = Zoneless { name };
    proof! {
        let n = names@;
        assert(n[0]@ == "field"@ && n[1]@ == "format"@ && n[2]@ == "timezone"@
            && n[3]@ == "caseSensitive"@ && n[4]@ == "as"@);
        lemma_given(*call, n);
        lemma_argument(call.args@, "format"@);
        lemma_argument(call.args@, "timezone"@);
        reveal(reads_zoneless);
        assert(reads_zoneless(*call, read.name@, java@));
        assert(zoneless_read(*call, read.name@));
    }
    Some(read)
}

/// A call of a pattern and a zone that is proved here.
#[expect(
    clippy::manual_let_else,
    reason = "Verus has no `let … else` in code that it runs"
)]
#[verus_spec(r =>
    requires
        !call.stray,
        !call.negated,
    ensures
        r matches Some(read) ==> (exists|java: Text| #[trigger]
            reads_zoned(*call, read.name@, java, read.zone@, read.format@, read.year))
            && read.zone@.len() > 0 && is_read_format(read.format@) && in_range(read.year),
)]
fn zoned_call(call: &Call) -> Option<Zoned> {
    let names = ["field", "format", "timezone", "caseSensitive", "as"];
    if call.name.as_str() != "parseTimestamp" || !call.only(&names) {
        return None;
    }
    let case = turned_on(call, "caseSensitive", true);
    if !matches!(case, Some(true)) {
        return None;
    }
    let java = pattern_of(call)?;
    let zone = zone_written(call)?;
    let (format, year) = format_of(java.as_str())?;
    let name = match named(call, "field") {
        Named::Field(name) => name,
        _ => return None,
    };
    let read = Zoned {
        name,
        format,
        zone,
        year,
    };
    proof! {
        let n = names@;
        assert(n[0]@ == "field"@ && n[1]@ == "format"@ && n[2]@ == "timezone"@
            && n[3]@ == "caseSensitive"@ && n[4]@ == "as"@);
        lemma_given(*call, n);
        lemma_argument(call.args@, "format"@);
        lemma_argument(call.args@, "timezone"@);
        reveal(reads_zoned);
        assert(reads_zoned(*call, read.name@, java@, read.zone@, read.format@, read.year));
        assert(exists|j: Text| #[trigger] reads_zoned(*call, read.name@, j, read.zone@, read.format@, read.year));
        assert(read.zone@.len() > 0);
        assert(is_read_format(read.format@));
        assert(in_range(read.year));
    }
    Some(read)
}
