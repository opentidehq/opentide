//! `timestamp.as_unix_seconds`: the seconds of a time that is written as a text.
//!
//! What is proved: the term is worth what `meaning::functions` says of a text, in a zone that
//! the lowering writes as one with the same clocks (`reads_zone`).
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{
    Piece, Said, digits_end, is_read, is_read_format, is_time, lettered, number_here, parse_time,
    pieces, said, time_said, unsaid,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_at, fits, number_at, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFail;
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, shown_at};
use vstd::prelude::*;

use super::coded::or_else;
#[cfg(verus_keep_ghost)]
use super::coded::terms_of;
#[cfg(verus_keep_ghost)]
use super::dates::{is_near, lemma_alone, lemma_zone_set, reads_zone};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    argument, shown, supported_zone, text_or, unix_seconds, written_offset, zone_ahead,
};
#[cfg(verus_keep_ghost)]
use super::numbers::lemma_open_worth;
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Duration, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, put_in, says_term, terms_say};
use crate::profile::Given;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::Kind;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether `timestamp.as_unix_seconds` is asked of what its page speaks of: one text, or
/// nothing. A time that it writes is two days or more inside those that the module has, and the
/// zone's clocks are never more than a day from those of UTC.
pub(super) open spec fn is_stamp(values: Seq<Value>, by: Text) -> bool {
    &&& values.len() > 0
    &&& values[0] is Str || values[0] is Missing
    &&& is_near(by)
    &&& values[0] matches Value::Str(text) ==> (shown(text) matches Some(wall) ==> fits(
        (wall - 172_800) * second(),
    ) && fits((wall + 172_800) * second()))
}

/// Whether it is asked of these values, by the module's zone.
pub(super) open spec fn stamped(values: Seq<Value>, by: Text) -> bool {
    &&& is_stamp(values, by)
    &&& reads_zone(text_or(values, 1, "GMT"@), by)
}

/// The parts of `%Y-%m-%d %H:%M:%S`.
spec fn stamp_parts() -> Seq<Piece> {
    seq![
        Piece::Year,
        Piece::Plain('-'),
        Piece::Month { short: false },
        Piece::Plain('-'),
        Piece::Day { short: false },
        Piece::Plain(' '),
        Piece::Hour { short: false },
        Piece::Plain(':'),
        Piece::Minute,
        Piece::Plain(':'),
        Piece::Second,
    ]
}

/// They are what is read of that format.
#[verifier::spinoff_prover]
proof fn lemma_stamp_parts()
    ensures
        pieces("%Y-%m-%d %H:%M:%S"@) == Some(stamp_parts()),
        is_read_format("%Y-%m-%d %H:%M:%S"@),
{
    reveal_strlit("%Y-%m-%d %H:%M:%S");
    let f = "%Y-%m-%d %H:%M:%S"@;
    let ps = stamp_parts();
    assert(f.len() == 17);
    let end = f.skip(17);
    assert(end.len() == 0);
    assert(pieces(end) == Some(Seq::<Piece>::empty())) by {
        reveal_with_fuel(pieces, 1);
        assert(Seq::<Piece>::empty() =~= seq![]);
    }
    lemma_letter(f, 15, ps, 10);
    lemma_plain(f, 14, ps, 9);
    lemma_letter(f, 12, ps, 8);
    lemma_plain(f, 11, ps, 7);
    lemma_letter(f, 9, ps, 6);
    lemma_plain(f, 8, ps, 5);
    lemma_letter(f, 6, ps, 4);
    lemma_plain(f, 5, ps, 3);
    lemma_letter(f, 3, ps, 2);
    lemma_plain(f, 2, ps, 1);
    lemma_letter(f, 0, ps, 0);
    assert(f.skip(0) =~= f);
    assert(ps.skip(0) =~= ps);
    reveal(is_read_format);
    assert forall|i: int| 0 <= i < ps.len() implies is_read(#[trigger] ps[i]) by {}
}

/// An element of a format, before the parts of the rest.
proof fn lemma_letter(f: Text, at: int, ps: Seq<Piece>, n: int)
    requires
        0 <= at <= f.len() - 2,
        0 <= n < ps.len(),
        f[at] == '%',
        lettered(f.skip(at).skip(1)) == Some((seq![ps[n]], 1int)),
        pieces(f.skip(at + 2)) == Some(ps.skip(n + 1)) || (n + 1 == ps.len() && pieces(
            f.skip(at + 2),
        ) == Some(Seq::<Piece>::empty())),
    ensures
        pieces(f.skip(at)) == Some(ps.skip(n)),
{
    let here = f.skip(at);
    assert(here[0] == '%');
    assert(here.skip(2) =~= f.skip(at + 2));
    assert(seq![ps[n]] + ps.skip(n + 1) =~= ps.skip(n));
    if n + 1 == ps.len() {
        assert(ps.skip(n + 1) =~= Seq::<Piece>::empty());
    }
    reveal_with_fuel(pieces, 2);
}

/// A character of a format that stands for itself, before the parts of the rest.
proof fn lemma_plain(f: Text, at: int, ps: Seq<Piece>, n: int)
    requires
        0 <= at < f.len(),
        0 <= n < ps.len(),
        f[at] != '%',
        ps[n] == Piece::Plain(f[at]),
        pieces(f.skip(at + 1)) == Some(ps.skip(n + 1)),
    ensures
        pieces(f.skip(at)) == Some(ps.skip(n)),
{
    let here = f.skip(at);
    assert(here[0] == f[at]);
    assert(here.skip(1) =~= f.skip(at + 1));
    assert(seq![ps[n]] + ps.skip(n + 1) =~= ps.skip(n));
    reveal_with_fuel(pieces, 2);
}

/// Where so many digits end.
proof fn lemma_digits_end(s: Text, at: int, many: nat)
    requires
        0 <= at,
    ensures
        digits_end(s, at, many) <= at + many,
        (digits_end(s, at, many) == at + many) == (many == 0 || digits_at(s, at, many)),
    decreases many,
{
    if many > 0 && at < s.len() && '0' <= s[at] <= '9' {
        lemma_digits_end(s, at + 1, (many - 1) as nat);
        if many > 1 && digits_at(s, at + 1, (many - 1) as nat) {
            assert forall|i: int| at <= i < at + many implies '0' <= #[trigger] s[i] && s[i]
                <= '9' by {}
        }
    } else if many > 0 && digits_at(s, at, many) {
        assert('0' <= s[at]);
    }
}

/// The number of so many digits, where they stand.
proof fn lemma_number(s: Text, at: int, many: nat)
    requires
        0 <= at,
        many > 0,
    ensures
        number_here(s, at, many, many) == if digits_at(s, at, many) {
            Some((number_at(s, at, many) as int, at + many))
        } else {
            None
        },
{
    lemma_digits_end(s, at, many);
}

/// Whether a text is written as `%F %T` writes a time, whatever its numbers are.
spec fn is_shaped(s: Text) -> bool {
    s.len() == 19 && digits_at(s, 0, 4) && s[4] == '-' && digits_at(s, 5, 2) && s[7] == '-'
        && digits_at(s, 8, 2) && s[10] == ' ' && digits_at(s, 11, 2) && s[13] == ':' && digits_at(
        s,
        14,
        2,
    ) && s[16] == ':' && digits_at(s, 17, 2)
}

/// What such a text says.
spec fn stamp_said(s: Text) -> Said {
    Said {
        year: Some(number_at(s, 0, 4) as int),
        month: Some(number_at(s, 5, 2) as int),
        day: Some(number_at(s, 8, 2) as int),
        hour: Some(number_at(s, 11, 2) as int),
        minute: Some(number_at(s, 14, 2) as int),
        second: Some(number_at(s, 17, 2) as int),
        ..unsaid()
    }
}

/// It is what the core reads of it, and nothing of another text.
#[verifier::spinoff_prover]
proof fn lemma_stamp_said(s: Text)
    ensures
        said(stamp_parts(), 0, s, 0, unsaid()) == if is_shaped(s) {
            Some(stamp_said(s))
        } else {
            None
        },
{
    hide(digits_at);
    hide(number_at);
    hide(number_here);
    lemma_number(s, 0, 4);
    lemma_number(s, 5, 2);
    lemma_number(s, 8, 2);
    lemma_number(s, 11, 2);
    lemma_number(s, 14, 2);
    lemma_number(s, 17, 2);
    reveal_with_fuel(said, 12);
}

/// The time of such a text on the clocks of a zone.
#[verifier::spinoff_prover]
proof fn lemma_parsed(s: Text, by: Text)
    ensures
        parse_time("%Y-%m-%d %H:%M:%S"@, by, s) == match shown(s) {
            Some(wall) => Some(shown_at(by, wall) * second()),
            None => None,
        },
{
    hide(digits_at);
    hide(number_at);
    lemma_stamp_parts();
    lemma_stamp_said(s);
    reveal(parse_time);
}

/// The second that clocks show, in the zone of the query and in the module's.
#[verifier::spinoff_prover]
proof fn lemma_moment(zone: Text, by: Text, wall: int)
    requires
        reads_zone(zone, by),
        is_near(by),
    ensures
        ({
            let at = match written_offset(zone) {
                Some(far) => wall - far,
                None => shown_at(zone, wall),
            };
            &&& at == shown_at(by, wall)
            &&& wall - 86400 <= at <= wall + 86400
        }),
{
    reveal(shown_at);
    let before = ahead(by, wall - 86400);
    let after = ahead(by, wall + 86400);
    assert(before == zone_ahead(zone, wall - 86400));
    assert(after == zone_ahead(zone, wall + 86400));
    assert(ahead(by, wall - before) == zone_ahead(zone, wall - before));
    assert(ahead(by, wall - after) == zone_ahead(zone, wall - after));
    assert(-86400 <= before <= 86400 && -86400 <= after <= 86400);
}

/// A time as its seconds.
#[verifier::spinoff_prover]
proof fn lemma_in_seconds(at: int)
    requires
        fits(at * second()),
    ensures
        as_kind(Value::Time(at * second()), Kind::Int, Some(1_000_000_000)) == Value::Int(at),
        as_kind(Value::Missing, Kind::Int, Some(1_000_000_000)) == Value::Missing,
{
    let one = second();
    assert(one == 1_000_000_000);
    assert(at * one / one == at) by (nonlinear_arith)
        requires
            one == 1_000_000_000,
    ;
    assert(-(at * one) / one == -at) by (nonlinear_arith)
        requires
            one == 1_000_000_000,
    ;
}

/// Nothing is nothing as another type.
proof fn lemma_nothing_cast()
    ensures
        as_kind(Value::Missing, Kind::Int, Some(1_000_000_000)) == Value::Missing,
{
}

/// The time that a value writes, or nothing.
spec fn time_of(v: Value, by: Text) -> Value {
    match v {
        Value::Str(text) => match parse_time("%Y-%m-%d %H:%M:%S"@, by, text) {
            Some(at) if fits(at) => Value::Time(at),
            _ => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// `parse_time` of a text, or of nothing.
#[verifier::spinoff_prover]
proof fn lemma_parse_worth(
    first: Term,
    dressed: Term,
    r: Term,
    arg: Term,
    by: Text,
    w: World,
    s: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("parse_time"@, each(seq![arg])),
        put_in(
            first.formal(),
            "format"@,
            formal::Json::Str("%Y-%m-%d %H:%M:%S"@),
            dressed.formal(),
        ),
        put_in(dressed.formal(), "zone"@, formal::Json::Str(by), r.formal()),
        by.len() > 0,
        v is Str || v is Missing,
        worth(w, arg, s, v),
    ensures
        worth(w, r, s, time_of(v, by)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"];
    letters!["truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"];
    letters!["sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"];
    letters!["format_time" "parse_time" "call" "args" "lists" "field" "const" "format" "zone" "on_fail"];
    let format = "%Y-%m-%d %H:%M:%S"@;
    let args = each(seq![arg]);
    let (i, j) = (formal::Json::Str(format), formal::Json::Str(by));
    lemma_stamp_parts();
    lemma_calls("parse_time"@, args);
    lemma_option(first.formal(), "parse_time"@, args, "format"@, i, dressed.formal());
    lemma_option(dressed.formal(), "parse_time"@, args, "zone"@, j, r.formal());
    lemma_zone_set(by);
    let f = means::Function::ParseTime {
        format,
        zone: means::Choice::Set(by),
        on_fail: means::Choice::Set(OnFail::Missing),
    };
    assert(made_call(r, f, seq![arg])) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(g, xs, false) && g == f && terms_say(args, xs)) by {
            let deep = lemma_called(r.formal(), "parse_time"@, args, x);
            reveal(form::function_form);
            reveal(form::parse_time_form);
            assert(get(r.formal(), "zone"@) == Some(j));
            assert(get(r.formal(), "format"@) == Some(i));
            assert(get(r.formal(), "on_fail"@) is None);
        }
    }
    let values = seq![v];
    let out = time_of(v, by);
    assert(comes_out(w.env, f, values, out)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_alone(v);
            reveal(call);
            reveal(function);
            assert(taken(w.env, means::Choice::Set(OnFail::Missing)) == OnFail::Missing);
        }
    }
    lemma_call_worth(w, r, f, seq![arg], s, values, out);
}

/// What the module gives is the meaning's answer.
#[verifier::spinoff_prover]
proof fn lemma_unix(q: Asked, values: Seq<Value>, by: Text, unknown: Value)
    requires
        stamped(values, by),
    ensures
        ({
            let made = as_kind(time_of(values[0], by), Kind::Int, Some(1_000_000_000));
            unix_seconds(q, values, unknown) == if made is Missing {
                (q.env.opened)("yaral:bad_time"@).value
            } else {
                made
            }
        }),
{
    hide(shown);
    let zone = text_or(values, 1, "GMT"@);
    let v = values[0];
    assert(argument(values, 0) == v);
    lemma_nothing_cast();
    if let Value::Str(text) = v {
        assert(text_or(values, 0, Seq::empty()) == text);
        lemma_parsed(text, by);
        if let Some(wall) = shown(text) {
            lemma_moment(zone, by, wall);
            let at = match written_offset(zone) {
                Some(far) => wall - far,
                None => shown_at(zone, wall),
            };
            assert(second() == 1_000_000_000);
            assert(fits(at * second()));
            lemma_in_seconds(at);
        }
    } else {
        assert(text_or(values, 0, Seq::empty()) == Seq::<char>::empty());
        assert(shown(Seq::<char>::empty()) is None) by {
            reveal(shown);
        }
    }
}

} // verus!

/// The seconds of the time that a text writes, and the open value where it writes none.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        by@.len() > 0,
    ensures
        plainly(r.formal()),
        why.name() == "yaral:bad_time"@ ==> forall|q: Asked, w: World, at: Scope, values: Seq<Value>, unknown: Value|
            #![trigger all_worth(w, terms_of(given@), at, values), unix_seconds(q, values, unknown)]
            q.env == w.env && all_worth(w, terms_of(given@), at, values) && stamped(values, by@)
                ==> worth(w, r, at, unix_seconds(q, values, unknown)),
)]
pub(super) fn seconds_of(given: &[Given], by: &str, why: &Unknown) -> Term {
    let args = vec![given[0].term.again()];
    proof_decl! { let ghost asked = args@; }
    let first = Term::call("parse_time", args);
    proof_decl! { let ghost bare = first; }
    let dressed = first.with("format", "%Y-%m-%d %H:%M:%S");
    proof_decl! { let ghost shaped = dressed; }
    let time = dressed.with("zone", by);
    proof_decl! { let ghost when = time; }
    let made = as_a(time, Kind::Int, Some(Duration::seconds(1)));
    proof_decl! { let ghost whole = made; }
    let bad = Term::any(why);
    proof_decl! { let ghost nothing = bad; }
    let r = or_else(made, bad);
    proof! {
        letters!["row" "format" "zone" "call" "args"];
        assert(asked =~= seq![asked[0]]);
        if why.name() == "yaral:bad_time"@ {
            assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>, unknown: Value|
                #![trigger all_worth(w, terms_of(given@), at, values), unix_seconds(q, values, unknown)]
                q.env == w.env && all_worth(w, terms_of(given@), at, values) && stamped(values, by@)
                    implies worth(w, r, at, unix_seconds(q, values, unknown)) by {
                let v = values[0];
                assert(terms_of(given@)[0] == given@[0].term);
                assert(worth(w, given@[0].term, at, v));
                assert(asked[0].formal() == given@[0].term.formal());
                assert(worth(w, asked[0], at, v));
                lemma_parse_worth(bare, shaped, when, asked[0], by@, w, at, v);
                lemma_unix(q, values, by@, unknown);
                lemma_open_worth(nothing, *why, w, at);
                assert(worth(w, whole, at, as_kind(time_of(v, by@), Kind::Int, Some(1_000_000_000))));
            }
        }
    }
    r
}
