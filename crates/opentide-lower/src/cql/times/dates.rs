//! `parseTimestamp()` in its default format, ISO 8601 (functions-parsetimestamp,
//! `format`: `yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX`), where the call names no
//! `timezone`.
//!
//! What is proved (see [`super::super::meaning::times::iso_time`]): a text without a
//! `T` gives nothing, a time that reads gives its milliseconds, and the call is what its
//! box is worth for any other text with a `T`, which the meaning leaves to the vendor.
//! Where it names a zone, and the other patterns, are lowered by `parse_timestamp` and
//! are not proved.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::arg_written;
use opentide_cql::reading::{Call, Given, Kind as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, down, int_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    contains, digits_value, ends, fits, leading, read_time, read_zone, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

use crate::cast::{as_a, count};
use crate::form::{Choice, Constant, Duration, Op, Predicate, Term};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, there, true_when, worth};
use crate::words::{Case, Fraction, Kind};

#[cfg(verus_keep_ghost)]
use super::super::DEPTH;
use super::super::expr::Ty;
#[cfg(verus_keep_ghost)]
use super::super::expr::{has_value, vendors_worth};
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_field_one;
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
use super::super::given::{Named, named};
#[cfg(verus_keep_ghost)]
use super::super::holding::holds_text;
use super::super::holding::text_in;
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{
    default_format, epoch_millis, is_special, iso_time, parse_timestamp_given, reads_stamps,
    written_offset,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::{call_value, named_as, takes};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    Asked, args_of, argument, field, field_of, flag, literal, literal_of, parameter_of, room,
};
use super::super::passing::turned_on;
#[cfg(verus_keep_ghost)]
use super::super::seen::{Place, one_string};
use super::super::texts::chosen_if;
use super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::epochs::{lemma_given, lemma_said, lemma_value};
use super::stamps::holds_stamps;

verus! {

// ---- What a time that reads is made of
/// The digits that lead a text are digits.
proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> '0' <= #[trigger] s[i] && s[i] <= '9',
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        lemma_leading(s.skip(1));
        assert forall|i: int| 0 <= i < leading(s) implies '0' <= #[trigger] s[i] && s[i] <= '9' by {
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// A text that reads as a time and has a `T` has it after its date, and its offset
/// is a written one but where it ends in a small `z`.
proof fn lemma_iso(s: Text)
    requires
        read_time(s) is Some,
    ensures
        s.len() >= 20,
        s.contains('T') ==> s[10] == 'T',
        written_offset(s) is None <==> s.last() == 'z',
{
    let dotted = s.len() > 19 && s[19] == '.';
    let many: nat = if dotted {
        leading(s.skip(20))
    } else {
        0
    };
    let zone: int = if dotted {
        20 + many as int
    } else {
        19
    };
    assert(s.len() >= 20);
    lemma_leading(s.skip(20));
    let z = s.skip(zone);
    assert(read_zone(z) is Some);
    assert(z.len() == 1 || z.len() == 6);
    assert(z.last() == s.last());
    if s.contains('T') {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == 'T';
        if k >= zone {
            assert(z[k - zone] == 'T');
            // No letter of a zone is a `T`.
            assert(false);
        } else if k >= 20 {
            assert(s.skip(20)[k - 20] == s[k]);
            assert(false);
        }
        assert(k == 10);
    }
    if z.len() == 1 {
        assert(s.last() == 'Z' || s.last() == 'z');
        if s.last() == 'z' {
            let tail = s.skip(s.len() - 6);
            assert(tail[5] == 'z');
        }
    } else {
        assert(s.skip(s.len() - 6) =~= z);
        lemma_two(z, 1);
        lemma_two(z, 4);
        assert('0' <= z[5] <= '9');
        assert(z.last() == z[5]);
    }
}

/// Two digits write the number that their places say.
proof fn lemma_two(z: Text, at: int)
    requires
        0 <= at,
        at + 2 <= z.len(),
        '0' <= z[at] <= '9',
        '0' <= z[at + 1] <= '9',
    ensures
        digits_value(z.subrange(at, at + 2)) == 10 * (z[at] as int - '0' as int) + (z[at + 1] as int
            - '0' as int),
{
    let two = z.subrange(at, at + 2);
    assert(two.drop_last() =~= seq![z[at]]);
    assert(seq![z[at]].drop_last() =~= Seq::<char>::empty());
    assert(two.last() == z[at + 1]);
    reveal_with_fuel(digits_value, 3);
}

/// To hold a text of one letter is to have the letter.
proof fn lemma_has(s: Text, c: char)
    ensures
        contains(s, seq![c]) == s.contains(c),
{
    if s.contains(c) {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == c;
        assert(starts(s.skip(k), seq![c])) by {
            assert(s.skip(k).take(1) =~= seq![c]);
        }
    }
    if contains(s, seq![c]) {
        let k = choose|k: int| 0 <= k <= s.len() && starts(#[trigger] s.skip(k), seq![c]);
        assert(s.skip(k).take(1)[0] == c);
        assert(s[k] == c);
    }
}

/// To end with a text of one letter is to have it last.
proof fn lemma_ends_in(s: Text, c: char)
    ensures
        ends(s, seq![c]) == (s.len() > 0 && s.last() == c),
{
    if s.len() > 0 && s.last() == c {
        assert(s.skip(s.len() - 1) =~= seq![c]);
    }
    if ends(s, seq![c]) {
        assert(s.skip(s.len() - 1)[0] == c);
    }
}

// ---- What the module counts
/// The milliseconds that the module counts of the time a text is.
#[verifier::opaque]
spec fn timed_millis(u: Value) -> Value {
    cast(cast(u, Kind::Time, None, Fraction::Cut), Kind::Int, Some(1_000_000int), Fraction::Floor)
}

/// Whether a text has a `T`, or ends in a small `z`.
spec fn marks(u: Value, capital: bool) -> bool {
    as_text(u) matches Some(t) && if capital {
        t.contains('T')
    } else {
        t.len() > 0 && t.last() == 'z'
    }
}

/// What the module gives of a value, where the box of the call gives `v0`.
#[verifier::opaque]
spec fn made_of(v: Value, v0: Value) -> Value {
    match as_text(v) {
        Some(s) => if s.contains('T') {
            if s.len() > 0 && s.last() == 'z' {
                v0
            } else if there(timed_millis(Value::Str(s))) {
                timed_millis(Value::Str(s))
            } else {
                v0
            }
        } else {
            Value::Missing
        },
        None => Value::Missing,
    }
}

/// The tests and the count make that value.
proof fn lemma_gated(v: Value, v0: Value)
    requires
        one(v) == v,
    ensures
        ({
            let u = cast(v, Kind::Str, None, Fraction::Cut);
            let d = if marks(u, true) {
                u
            } else {
                Value::Missing
            };
            let c = if marks(u, false) {
                Value::Missing
            } else {
                timed_millis(u)
            };
            made_of(v, v0) == if there(d) {
                if there(c) {
                    c
                } else {
                    v0
                }
            } else {
                d
            }
        }),
{
    reveal(made_of);
    lemma_text_of(v);
}

/// The count of a text with a `T` is what the meaning says where it says something.
proof fn lemma_counted_time(s: Text, v0: Value)
    requires
        s.contains('T'),
    ensures
        iso_time(s, None) == if s.len() > 0 && s.last() == 'z' {
            None
        } else if there(timed_millis(Value::Str(s))) {
            Some(timed_millis(Value::Str(s)))
        } else {
            None
        },
{
    reveal(timed_millis);
    reveal(cast);
    reveal(int_value);
    match read_time(s) {
        Some(at) => {
            lemma_iso(s);
            if fits(at) {
                let millis = down(at, 1_000_000);
                assert(fits(millis));
                assert(timed_millis(Value::Str(s)) == epoch_millis(at));
            }
        },
        None => {},
    }
}

/// What the module gives is what the meaning says of the value.
proof fn lemma_made_of(v: Value, v0: Value)
    ensures
        made_of(v, v0) == match as_text(v) {
            Some(s) => match iso_time(s, None) {
                Some(value) => value,
                None => v0,
            },
            None => Value::Missing,
        },
{
    reveal(made_of);
    match as_text(v) {
        Some(s) => {
            if s.contains('T') {
                lemma_counted_time(s, v0);
            }
        },
        None => {},
    }
}

/// What is read of a call in the default format: the field it names.
#[verifier::opaque]
spec fn reads_date(call: Call, name: Text) -> bool {
    &&& !call.stray
    &&& !call.negated
    &&& takes(call.name@, args_of(call))
    &&& forall|q: Asked| #[trigger] named_as(q, args_of(call))
    &&& call.name@ == "parseTimestamp"@
    &&& argument(args_of(call), "timezone"@) is None
    &&& argument(args_of(call), "addErrors"@) is None
    &&& argument(args_of(call), "timezoneAs"@) is None
    &&& argument(args_of(call), "timezoneField"@) is None
    &&& forall|q: Asked| #[trigger] field_of(q, args_of(call), "field"@) == Some(name)
    &&& forall|q: Asked| #[trigger] flag(q, args_of(call), "caseSensitive"@, true) == Some(true)
    &&& forall|q: Asked| #[trigger] written_default(q, args_of(call))
}

/// Whether a call leaves the format out, or writes the default one.
spec fn written_default(q: Asked, args: Seq<(Text, opentide_cql::reading::Arg)>) -> bool {
    argument(args, "format"@) is None || literal_of(q, args, "format"@) == Some(default_format())
}

/// What `parseTimestamp()` says of such a call.
proof fn lemma_parsed(q: Asked, call: Call, name: Text)
    requires
        reads_date(call, name),
        !reads_stamps(q.query),
    ensures
        parse_timestamp_given(q, args_of(call)) == match as_text(field(q, name)) {
            Some(s) => iso_time(s, None),
            None => Some(Value::Missing),
        },
{
    reveal(reads_date);
    let args = args_of(call);
    let format = default_format();
    assert(field_of(q, args, "field"@) == Some(name));
    assert(flag(q, args, "caseSensitive"@, true) == Some(true));
    assert(written_default(q, args));
    let small = format.map_values(|c: char| opentide_semantics::text::ascii_lower(c));
    assert(!is_special(small)) by {
        reveal_strlit("yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX");
        reveal_strlit("millis");
        reveal_strlit("milliseconds");
        reveal_strlit("unixtimemillis");
        reveal_strlit("seconds");
        reveal_strlit("unixtimeseconds");
        reveal_strlit("unixtime");
        reveal_strlit("nanos");
        assert(small.len() == format.len());
        assert(format.len() > 20);
    }
}

/// The module's value of a call in the default format is the call's.
proof fn lemma_dated(of: Place, made: Term, call: Call, depth: nat, name: Text, boxed: Term)
    requires
        depth < DEPTH,
        reads_date(call, name),
        !reads_stamps(of.query),
        has_value(of, boxed, Ty::Any, vendors_worth(call, depth)),
        forall|q: Asked, w: World, s: Scope, v0: Value|
            #![trigger of.sees(q, w, s), worth(w, boxed, s, v0)]
            of.sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(
                w,
                made,
                s,
                made_of(field(q, name), v0),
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
        reveal(reads_date);
        lemma_value(q, call, depth);
        lemma_said(q, args_of(call), depth);
        assert(named_as(q, args_of(call)));
        lemma_parsed(q, call, name);
        lemma_made_of(f, v0);
        lemma_one_date(f);
    }
}

/// The default format gives one value.
proof fn lemma_one_date(v: Value)
    ensures
        as_text(v) matches Some(s) ==> (iso_time(s, None) matches Some(value) ==> one_string(
            value,
        )),
{
    reveal(int_value);
}

} // verus!

/// The field of a call in the default format without a `timezone`; `None` for a call that
/// is not proved here.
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
        r matches Some(name) ==> reads_date(*call, name@),
)]
fn date_call(call: &Call) -> Option<String> {
    let names = ["field", "format", "timezone", "caseSensitive", "as"];
    if call.name.as_str() != "parseTimestamp" || !call.only(&names) {
        return None;
    }
    let case = turned_on(call, "caseSensitive", true);
    if !matches!(case, Some(true)) || call.get("timezone").is_some() {
        return None;
    }
    if let Some(format) = call.get("format") {
        // A saved search's `?p` is a text only once the vendor says which.
        let parameter = match &format.is {
            Given::Expr(expr) => match &expr.is {
                Written::Parameter(_) => true,
                _ => false,
            },
            _ => false,
        };
        let word = format.literal();
        let written = match word {
            Some(word) => word.as_str() == "yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX",
            None => false,
        };
        if parameter || !written {
            return None;
        }
    }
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
        lemma_argument(call.args@, "timezone"@);
        assert forall|q: Asked| #[trigger] written_default(q, args_of(*call)) by {}
        reveal(reads_date);
    }
    Some(name)
}

#[verus_verify]
impl Lowerer<'_> {
    /// `parseTimestamp()` in the default format. `None` for a call that is not proved here.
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
    pub(in crate::cql) fn date_stamp(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        // `stamp_read` also covers the saved searches; the second test is the meaning's.
        if self.stamp_read || holds_stamps(self.query) {
            return None;
        }
        let name = date_call(call)?;
        let written = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let value = self.read(&name, cols, written).0;
        let boxed = self.boxed_worth(call, cols);
        proof_decl! { let ghost other = boxed; }
        let made = self.iso_millis(value, boxed, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*cols).sees(q, w, s), worth(w, other, s, v0)]
                old(self).place(*cols).sees(q, w, s) && worth(w, other, s, v0) implies worth(
                    w,
                    made,
                    s,
                    made_of(field(q, name@), v0),
                ) by {
                lemma_field_one(q, name@);
            }
            lemma_dated(old(self).place(*cols), made, *call, old(self).depth as nat, name@, other);
        }
        Some((made, Ty::Any))
    }

    /// The milliseconds of the time that a text with a `T` is; the box of the call where it
    /// is none or ends in a small `z`, and nothing where the text has no `T`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, value, s, v), worth(w, boxed, s, v0)]
                worth(w, value, s, v) && one(v) == v && worth(w, boxed, s, v0) ==> worth(w, r, s, made_of(v, v0)),
    )]
    fn iso_millis(&self, value: Term, boxed: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (read, other) = (value, boxed); }
        let text = term(&self.s, as_a(value, Kind::Str, None), at);
        proof_decl! { let ghost texted = text; }
        let first = text.again();
        let second = text.again();
        let third = text.again();
        proof_decl! { let ghost (one_copy, two_copy, three_copy) = (first, second, third); }
        let dated = self.marked(first, true, at);
        let zulu = self.marked(second, false, at);
        proof_decl! { let ghost (has, lower) = (dated, zulu); }
        let shaped = self.only_when(dated, true, third, at);
        proof_decl! { let ghost kept = shaped; }
        let millis = self.read_millis(text, at);
        proof_decl! { let ghost whole = millis; }
        let ours = self.only_when(zulu, false, millis, at);
        proof_decl! { let ghost chosen = ours; }
        let r = self.boxed_unless(shaped, ours, boxed, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value, v0: Value|
                #![trigger worth(w, read, s, v), worth(w, other, s, v0)]
                worth(w, read, s, v) && one(v) == v && worth(w, other, s, v0) implies worth(w, r, s, made_of(v, v0)) by {
                let u = cast(v, Kind::Str, None, Fraction::Cut);
                lemma_text_of(v);
                assert(worth(w, texted, s, u));
                assert(one_string(u));
                assert(worth(w, one_copy, s, u));
                assert(worth(w, two_copy, s, u));
                assert(worth(w, three_copy, s, u));
                let d = if marks(u, true) { u } else { Value::Missing };
                assert(true_when(w, has, s, marks(u, true)));
                assert(worth(w, kept, s, d));
                let m = timed_millis(u);
                assert(worth(w, whole, s, m));
                let c = if marks(u, false) { Value::Missing } else { m };
                assert(true_when(w, lower, s, marks(u, false)));
                assert(worth(w, chosen, s, c));
                assert(worth(w, r, s, if there(d) { if there(c) { c } else { v0 } } else { d }));
                lemma_gated(v, v0);
            }
        }
        r
    }

    /// Whether a text has a `T`, or ends in a small `z`.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, text, s, u)]
                worth(w, text, s, u) && one_string(u) ==> true_when(w, r, s, marks(u, capital)),
    )]
    fn marked(&self, text: Term, capital: bool, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost asked_of = text; }
        let written = if capital { "T" } else { "z" };
        let letter = term(&self.s, Term::text(written), at);
        proof_decl! { let ghost one = letter; }
        let op = if capital {
            Op::Contains(Choice::of(Case::Exact))
        } else {
            Op::Suffix(Choice::of(Case::Exact))
        };
        proof_decl! { let ghost asked = op; }
        let r = text_in(text, op, letter);
        proof! {
            assert forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, asked_of, s, u)]
                worth(w, asked_of, s, u) && one_string(u) implies true_when(w, r, s, marks(u, capital)) by {
                reveal_strlit("T");
                reveal_strlit("z");
                lemma_text_worth(w, one, s, written@);
                let c = if capital { 'T' } else { 'z' };
                assert(written@ =~= seq![c]);
                assert(true_when(w, r, s, holds_text(asked, u, Value::Str(written@))));
                match as_text(u) {
                    Some(t) => {
                        lemma_has(t, 'T');
                        lemma_ends_in(t, 'z');
                    },
                    None => {},
                }
                assert(holds_text(asked, u, Value::Str(written@)) == marks(u, capital));
            }
        }
        r
    }

    /// A value where a test is as asked, else nothing.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, b: bool, x: Value|
                #![trigger true_when(w, test, s, b), worth(w, value, s, x)]
                true_when(w, test, s, b) && worth(w, value, s, x) ==> worth(w, r, s, if b == when { x } else { Value::Missing }),
    )]
    fn only_when(&self, test: Predicate, when: bool, value: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (tested, of) = (test, value); }
        let nothing = term(&self.s, Term::constant(Constant::Missing), at);
        proof_decl! { let ghost gone = nothing; }
        let r = if when {
            chosen_if(test, value, nothing)
        } else {
            chosen_if(test, nothing, value)
        };
        let r = term(&self.s, r, at);
        proof! {
            assert forall|w: World, s: Scope, b: bool, x: Value|
                #![trigger true_when(w, tested, s, b), worth(w, of, s, x)]
                true_when(w, tested, s, b) && worth(w, of, s, x) implies worth(w, r, s, if b == when { x } else { Value::Missing }) by {
                lemma_constant_worth(w, Constant::Missing, gone, s);
            }
        }
        r
    }

    /// The milliseconds of the time that a text is.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, text, s, u)]
                worth(w, text, s, u) ==> worth(w, r, s, timed_millis(u)),
    )]
    fn read_millis(&self, text: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost asked_of = text; }
        let time = term(&self.s, as_a(text, Kind::Time, None), at);
        proof_decl! { let ghost timed = time; }
        let r = term(
            &self.s,
            count(time, Duration(1_000_000), Fraction::Floor),
            at,
        );
        proof! {
            assert forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, asked_of, s, u)]
                worth(w, asked_of, s, u) implies worth(w, r, s, timed_millis(u)) by {
                reveal(timed_millis);
                assert(worth(w, timed, s, cast(u, Kind::Time, None, Fraction::Cut)));
            }
        }
        r
    }
}

verus! {

/// The text of one value is its text, or nothing.
proof fn lemma_text_of(v: Value)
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

} // verus!
