//! `formatTime()`: the time that a field holds, written by a format.
//!
//! The format is read letter by letter. The letters that the module's `format_time` writes alike
//! are gathered into one of its formats; `%p`, `%s`, `%Q` and `%C` are written by terms of their
//! own, and the texts are joined.

use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, all_written, format_time, lettered, pieces, written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, between, call, function, length, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, down};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Civil, civil, date, decimal, fits, int_text, joined, last_digits};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, TextUnit as Unit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, lemma_call_worth, made_call};
use crate::called::{in_ascii_case, plain_call};
use crate::cast::{as_a, count, number, whole_number};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Duration, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says, says_term};
use crate::placed::{both, not, present, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_tests_tell, one_meets, there, true_when, worth};
use crate::words::{Fraction, Kind, TextUnit};

use super::super::Columns;
use super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::edits::characters::{cut, lemma_substring_node, lemma_substring_out};
use super::super::given::Named;
#[cfg(verus_keep_ghost)]
use super::super::given::lemma_argument;
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::{double, no_bool};
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{
    clock_time, format_time_given, format_time_of, hour_minute, names_the_zone, stamp, stamped_at,
    time_at, time_millis, writes_english, written_or_left,
};
#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{written_literal, zone_of as zone_named};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::field_value;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, field, other};
#[cfg(verus_keep_ghost)]
use super::super::numbers::made::lemma_double_kind;
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_field_seen, lemma_seen};
use super::super::texts::chosen_if;
#[cfg(verus_keep_ghost)]
use super::made::{lemma_set_zone, reads_as};
#[cfg(verus_keep_ghost)]
use super::weeks::lemma_stand;
use super::{field_or, zone_of};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The greatest number that `formatTime()` takes for seconds.
const LAST_SECONDS: i64 = 100_000_000_000;

} // verus!

/// What `unit` says a number is.
#[verus_verify]
#[derive(Clone, Copy)]
enum Counted {
    Auto,
    Seconds,
    Millis,
}

verus! {

/// The word of a `unit`.
spec fn unit_word(of: Counted) -> Text {
    match of {
        Counted::Auto => "auto"@,
        Counted::Seconds => "seconds"@,
        Counted::Millis => "milliseconds"@,
    }
}

/// The time that a value is read as: none where `formatTime` says of none.
spec fn timed(v: Value, unit: Text) -> Value {
    match time_at(v, unit) {
        Some(at) => Value::Time(at),
        None => Value::Missing,
    }
}

// ---- The formats of the module
/// The letters after a `%` are the same whatever follows them.
proof fn lemma_lettered_longer(s: Text, b: Text)
    requires
        lettered(s) is Some,
    ensures
        lettered(s + b) == lettered(s),
        0 < (lettered(s)->0).1 <= s.len(),
{
    assert((s + b)[0] == s[0]);
    if s.len() >= 2 {
        assert((s + b)[1] == s[1]);
    }
}

/// The parts of two formats one after another are the parts of each.
proof fn lemma_pieces_joined(a: Text, b: Text)
    requires
        pieces(a) is Some,
        pieces(b) is Some,
    ensures
        pieces(a + b) == Some(pieces(a)->0 + pieces(b)->0),
    decreases a.len(),
{
    reveal(pieces);
    let (p, q) = (pieces(a)->0, pieces(b)->0);
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(p + q =~= q);
    } else if a[0] != '%' {
        let rest = a.skip(1);
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= rest + b);
        lemma_pieces_joined(rest, b);
        assert(seq![Piece::Plain(a[0])] + (pieces(rest)->0 + q) =~= p + q);
    } else {
        let (made, many) = lettered(a.skip(1))->0;
        lemma_lettered_longer(a.skip(1), b);
        let rest = a.skip(1 + many);
        assert((a + b)[0] == a[0]);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert((a + b).skip(1 + many) =~= rest + b);
        lemma_pieces_joined(rest, b);
        assert(made + (pieces(rest)->0 + q) =~= p + q);
    }
}

/// What the first parts write does not depend on what stands after them.
proof fn lemma_written_front(p: Seq<Piece>, q: Seq<Piece>, n: nat, c: Civil, ahead: int)
    requires
        n <= p.len(),
    ensures
        all_written(p + q, n, c, ahead) == all_written(p, n, c, ahead),
    decreases n,
{
    if n > 0 {
        lemma_written_front(p, q, (n - 1) as nat, c, ahead);
        assert((p + q)[n - 1] == p[n - 1]);
    }
}

/// And what follows them writes its own after theirs.
proof fn lemma_written_after(p: Seq<Piece>, q: Seq<Piece>, n: nat, c: Civil, ahead: int)
    requires
        n <= q.len(),
    ensures
        all_written(p + q, p.len() + n, c, ahead) == all_written(p, p.len(), c, ahead)
            + all_written(q, n, c, ahead),
    decreases n,
{
    if n == 0 {
        lemma_written_front(p, q, p.len(), c, ahead);
        assert(all_written(p, p.len(), c, ahead) + Seq::<char>::empty() =~= all_written(
            p,
            p.len(),
            c,
            ahead,
        ));
    } else {
        lemma_written_after(p, q, (n - 1) as nat, c, ahead);
        assert((p + q)[p.len() + n - 1] == q[n - 1]);
        assert(all_written(p + q, p.len() + n, c, ahead) =~= all_written(p, p.len(), c, ahead)
            + all_written(q, n, c, ahead));
    }
}

/// Two formats one after another write what each writes.
proof fn lemma_format_joined(a: Text, b: Text, zone: Text, at: int)
    requires
        pieces(a) is Some,
        pieces(b) is Some,
    ensures
        pieces(a + b) is Some,
        format_time(a + b, zone, at) == format_time(a, zone, at) + format_time(b, zone, at),
{
    reveal(format_time);
    lemma_pieces_joined(a, b);
    let (p, q) = (pieces(a)->0, pieces(b)->0);
    lemma_written_after(
        p,
        q,
        q.len(),
        civil(zone, at),
        opentide_semantics::zone::ahead(zone, at / opentide_semantics::text::second()),
    );
}

/// Nothing writes nothing.
proof fn lemma_format_empty(zone: Text, at: int)
    ensures
        pieces(Seq::<char>::empty()) is Some,
        format_time(Seq::<char>::empty(), zone, at) == Seq::<char>::empty(),
{
    reveal(pieces);
    reveal(format_time);
}

/// What the clocks of a zone are ahead by at a time.
spec fn ahead_at(zone: Text, at: int) -> int {
    opentide_semantics::zone::ahead(zone, at / opentide_semantics::text::second())
}

/// A format of one part writes it.
proof fn lemma_one_part(f: Text, p: Piece, zone: Text, at: int)
    requires
        pieces(f) == Some(seq![p]),
    ensures
        format_time(f, zone, at) == written(p, civil(zone, at), ahead_at(zone, at)),
{
    reveal(format_time);
    reveal_with_fuel(all_written, 2);
    let c = civil(zone, at);
    assert(Seq::<char>::empty() + written(p, c, ahead_at(zone, at)) =~= written(
        p,
        c,
        ahead_at(zone, at),
    ));
}

/// A character that is no `%` stands for itself.
proof fn lemma_plain_letter(c: char, zone: Text, at: int)
    requires
        c != '%',
    ensures
        pieces(seq![c]) is Some,
        format_time(seq![c], zone, at) == seq![c],
{
    reveal_with_fuel(pieces, 2);
    assert(seq![c].skip(1) =~= Seq::<char>::empty());
    assert(seq![Piece::Plain(c)] + Seq::<Piece>::empty() =~= seq![Piece::Plain(c)]);
    assert(pieces(seq![c]) =~= Some(seq![Piece::Plain(c)]));
    lemma_one_part(seq![c], Piece::Plain(c), zone, at);
}

/// The format of a `%` and one letter.
spec fn single(x: char) -> Text {
    seq!['%', x]
}

/// Such a format writes the part that its letter is.
proof fn lemma_single(x: char, p: Piece, zone: Text, at: int)
    requires
        lettered(seq![x]) == Some((seq![p], 1int)),
    ensures
        pieces(single(x)) is Some,
        format_time(single(x), zone, at) == written(p, civil(zone, at), ahead_at(zone, at)),
{
    reveal_with_fuel(pieces, 2);
    let f = single(x);
    assert(f.skip(1) =~= seq![x]);
    assert(f.skip(2) =~= Seq::<char>::empty());
    assert(seq![p] + Seq::<Piece>::empty() =~= seq![p]);
    assert(pieces(f) =~= Some(seq![p]));
    lemma_one_part(f, p, zone, at);
}

/// The same of a `%` and two letters.
proof fn lemma_double_letter(x: char, y: char, p: Piece, zone: Text, at: int)
    requires
        lettered(seq![x, y]) == Some((seq![p], 2int)),
    ensures
        pieces(seq!['%', x, y]) is Some,
        format_time(seq!['%', x, y], zone, at) == written(p, civil(zone, at), ahead_at(zone, at)),
{
    reveal_with_fuel(pieces, 2);
    let f = seq!['%', x, y];
    assert(f.skip(1) =~= seq![x, y]);
    assert(f.skip(3) =~= Seq::<char>::empty());
    assert(seq![p] + Seq::<Piece>::empty() =~= seq![p]);
    assert(pieces(f) =~= Some(seq![p]));
    lemma_one_part(f, p, zone, at);
}

/// Texts one after another.
spec fn glued(of: Seq<Text>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        glued(of.drop_last()) + of.last()
    }
}

/// What each of some formats writes.
spec fn each_of(of: Seq<Text>, zone: Text, at: int) -> Seq<Text> {
    of.map_values(|f: Text| format_time(f, zone, at))
}

/// Formats one after another write what each writes.
proof fn lemma_glued(of: Seq<Text>, zone: Text, at: int)
    requires
        forall|i: int| 0 <= i < of.len() ==> pieces(#[trigger] of[i]) is Some,
    ensures
        pieces(glued(of)) is Some,
        format_time(glued(of), zone, at) == glued(each_of(of, zone, at)),
    decreases of.len(),
{
    let all = each_of(of, zone, at);
    if of.len() == 0 {
        lemma_format_empty(zone, at);
        assert(all =~= Seq::<Text>::empty());
    } else {
        let front = of.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies pieces(#[trigger] front[i]) is Some by {
            assert(front[i] == of[i]);
        }
        lemma_glued(front, zone, at);
        assert(pieces(of[of.len() - 1]) is Some);
        lemma_format_joined(glued(front), of.last(), zone, at);
        assert(all.drop_last() =~= each_of(front, zone, at));
    }
}

/// Texts one after another, by one more.
proof fn lemma_glued_push(of: Seq<Text>, x: Text)
    ensures
        glued(of.push(x)) == glued(of) + x,
{
    assert(of.push(x).drop_last() =~= of);
}

// ---- The letters
/// The module's letters for a letter of `formatTime`'s that one `format_time` writes.
spec fn parts_of(x: char) -> Option<Seq<Text>> {
    if x == 'H' || x == 'I' || x == 'M' || x == 'S' || x == 'z' || x == 'B' || x == 'b' || x == 'A'
        || x == 'a' || x == 'Y' || x == 'y' || x == 'j' || x == 'm' || x == 'd' || x == '%' {
        Some(seq![single(x)])
    } else if x == 'h' {
        Some(seq![single('b')])
    } else if x == 'k' {
        Some(seq![seq!['%', '-', 'H']])
    } else if x == 'l' {
        Some(seq![seq!['%', '-', 'I']])
    } else if x == 'e' {
        Some(seq![seq!['%', '-', 'd']])
    } else if x == 'L' {
        Some(seq![seq!['%', '3', 'f']])
    } else if x == 'N' {
        Some(seq![seq!['%', '9', 'f']])
    } else if x == 'Z' {
        Some(seq![seq!['U'], seq!['T'], seq!['C']])
    } else if x == 'R' {
        Some(seq![single('H'), seq![':'], single('M')])
    } else if x == 'T' {
        Some(seq![single('H'), seq![':'], single('M'), seq![':'], single('S')])
    } else if x == 'r' {
        Some(
            seq![
                single('I'),
                seq![':'],
                single('M'),
                seq![':'],
                single('S'),
                seq![' '],
                single('p'),
            ],
        )
    } else if x == 'D' {
        Some(seq![single('m'), seq!['/'], single('d'), seq!['/'], single('y')])
    } else if x == 'F' {
        Some(seq![single('Y'), seq!['-'], single('m'), seq!['-'], single('d')])
    } else if x == 'c' {
        Some(
            seq![
                single('a'),
                seq![' '],
                single('b'),
                seq![' '],
                single('d'),
                seq![' '],
                single('H'),
                seq![':'],
                single('M'),
                seq![':'],
                single('S'),
                seq![' '],
                seq!['U'],
                seq!['T'],
                seq!['C'],
                seq![' '],
                single('Y'),
            ],
        )
    } else {
        None
    }
}

/// The last two digits of what is left of a number by a hundred are its own.
proof fn lemma_last_two(n: int)
    ensures
        last_digits(n % 100, 2) == last_digits(n, 2),
{
    reveal_with_fuel(last_digits, 3);
    assert((n % 100) % 10 == n % 10);
    assert(((n % 100) / 10) % 10 == (n / 10) % 10);
}

/// A number under a hundred without a zero before it is its digits.
proof fn lemma_short(n: int)
    requires
        0 <= n < 100,
    ensures
        opentide_semantics::dated::two(n, true) == decimal(n as nat),
{
    reveal_with_fuel(last_digits, 3);
    reveal_with_fuel(decimal, 3);
    if n < 10 {
        assert(n % 10 == n);
        assert(last_digits(n, 1) =~= decimal(n as nat));
    } else {
        assert((n / 10) % 10 == n / 10);
        assert(last_digits(n, 2) =~= decimal(n as nat));
    }
}

/// A day of a month is at most the 31st, in every era of 400 years.
proof fn lemma_a_day(days: int)
    ensures
        1 <= date(days).2 <= 31,
{
    let within = (days + 719468) % 146097 - 719468;
    assert((within + 719468) % 146097 == (days + 719468) % 146097);
    crate::clock::lemma_date(within);
    assert(date(within).2 == date(days).2);
}

/// The day of a time is at most the 31st.
proof fn lemma_civil_day(zone: Text, at: int)
    ensures
        1 <= civil(zone, at).day <= 31,
        0 <= civil(zone, at).second < 86400,
{
    let wall = at / opentide_semantics::text::second() + opentide_semantics::zone::ahead(
        zone,
        at / opentide_semantics::text::second(),
    );
    lemma_a_day(wall / 86400);
}

/// What one format of the module's writes for a letter is what `formatTime` says of it.
#[verifier::spinoff_prover]
proof fn lemma_one_letter(x: char, zone: Text, at: int)
    requires
        x == 'H' || x == 'I' || x == 'M' || x == 'S' || x == 'z' || x == 'B' || x == 'b' || x == 'A'
            || x == 'a' || x == 'Y' || x == 'y' || x == 'j' || x == 'm' || x == 'd' || x == '%' || x
            == 'h' || x == 'k' || x == 'l' || x == 'e' || x == 'L' || x == 'N',
    ensures
        pieces(parts_of(x)->0[0]) is Some,
        Some(format_time(parts_of(x)->0[0], zone, at)) == stamp(x, civil(zone, at), zone, at),
        parts_of(x)->0.len() == 1,
{
    let c = civil(zone, at);
    let hour = c.second / 3600;
    lemma_civil_day(zone, at);
    lemma_last_two(c.year);
    if x == 'H' {
        lemma_single('H', Piece::Hour { short: false }, zone, at);
    } else if x == 'I' {
        lemma_single('I', Piece::Twelve { short: false }, zone, at);
    } else if x == 'M' {
        lemma_single('M', Piece::Minute, zone, at);
    } else if x == 'S' {
        lemma_single('S', Piece::Second, zone, at);
    } else if x == 'z' {
        lemma_single('z', Piece::Offset, zone, at);
        assert(Some(format_time(single('z'), zone, at)) =~= stamp('z', c, zone, at));
    } else if x == 'B' {
        lemma_single('B', Piece::MonthName { short: false }, zone, at);
    } else if x == 'b' || x == 'h' {
        lemma_single('b', Piece::MonthName { short: true }, zone, at);
    } else if x == 'A' {
        lemma_single('A', Piece::DayName { short: false }, zone, at);
    } else if x == 'a' {
        lemma_single('a', Piece::DayName { short: true }, zone, at);
    } else if x == 'Y' {
        lemma_single('Y', Piece::Year, zone, at);
    } else if x == 'y' {
        lemma_single('y', Piece::ShortYear, zone, at);
    } else if x == 'j' {
        lemma_single('j', Piece::YearDay, zone, at);
    } else if x == 'm' {
        lemma_single('m', Piece::Month { short: false }, zone, at);
    } else if x == 'd' {
        lemma_single('d', Piece::Day { short: false }, zone, at);
    } else if x == '%' {
        lemma_single('%', Piece::Plain('%'), zone, at);
    } else if x == 'k' {
        lemma_double_letter('-', 'H', Piece::Hour { short: true }, zone, at);
        lemma_short(hour);
    } else if x == 'l' {
        lemma_double_letter('-', 'I', Piece::Twelve { short: true }, zone, at);
        lemma_short(opentide_semantics::dated::twelve(hour));
    } else if x == 'e' {
        lemma_double_letter('-', 'd', Piece::Day { short: true }, zone, at);
        lemma_short(c.day);
    } else if x == 'L' {
        lemma_double_letter('3', 'f', Piece::Milli, zone, at);
    } else {
        lemma_double_letter('9', 'f', Piece::Nano, zone, at);
    }
}

/// The formats of a letter that several write each have their parts.
proof fn lemma_parts_read(of: Seq<Text>, zone: Text, at: int)
    requires
        forall|i: int|
            0 <= i < of.len() ==> {
                ||| (#[trigger] of[i]).len() == 1 && of[i][0] != '%'
                ||| exists|x: char| #[trigger]
                    single(x) == of[i] && (x == 'H' || x == 'M' || x == 'S' || x == 'I' || x == 'p'
                        || x == 'm' || x == 'd' || x == 'y' || x == 'Y' || x == 'a' || x == 'b')
            },
    ensures
        forall|i: int| 0 <= i < of.len() ==> pieces(#[trigger] of[i]) is Some,
{
    assert forall|i: int| 0 <= i < of.len() implies pieces(#[trigger] of[i]) is Some by {
        if of[i].len() == 1 {
            assert(of[i] =~= seq![of[i][0]]);
            lemma_plain_letter(of[i][0], zone, at);
        } else {
            let x = choose|x: char| #[trigger]
                single(x) == of[i] && (x == 'H' || x == 'M' || x == 'S' || x == 'I' || x == 'p' || x
                    == 'm' || x == 'd' || x == 'y' || x == 'Y' || x == 'a' || x == 'b');
            let p = if x == 'H' {
                Piece::Hour { short: false }
            } else if x == 'M' {
                Piece::Minute
            } else if x == 'S' {
                Piece::Second
            } else if x == 'I' {
                Piece::Twelve { short: false }
            } else if x == 'p' {
                Piece::Half
            } else if x == 'm' {
                Piece::Month { short: false }
            } else if x == 'd' {
                Piece::Day { short: false }
            } else if x == 'y' {
                Piece::ShortYear
            } else if x == 'Y' {
                Piece::Year
            } else if x == 'a' {
                Piece::DayName { short: true }
            } else {
                Piece::MonthName { short: true }
            };
            lemma_single(x, p, zone, at);
        }
    }
}

/// `%Z`, the name of UTC.
proof fn lemma_utc_letters(zone: Text, at: int)
    requires
        zone == "UTC"@,
    ensures
        pieces(glued(parts_of('Z')->0)) is Some,
        Some(format_time(glued(parts_of('Z')->0), zone, at)) == stamp(
            'Z',
            civil(zone, at),
            zone,
            at,
        ),
{
    reveal_strlit("UTC");
    reveal_with_fuel(glued, 4);
    let of = parts_of('Z')->0;
    lemma_plain_letter('U', zone, at);
    lemma_plain_letter('T', zone, at);
    lemma_plain_letter('C', zone, at);
    lemma_parts_read(of, zone, at);
    lemma_glued(of, zone, at);
    assert(glued(each_of(of, zone, at)) =~= "UTC"@);
}

/// `%R` and `%T`, the clock.
#[verifier::spinoff_prover]
proof fn lemma_clock_letters(x: char, zone: Text, at: int)
    requires
        x == 'R' || x == 'T',
    ensures
        pieces(glued(parts_of(x)->0)) is Some,
        Some(format_time(glued(parts_of(x)->0), zone, at)) == stamp(x, civil(zone, at), zone, at),
{
    reveal_with_fuel(glued, 6);
    let of = parts_of(x)->0;
    lemma_parts_read(of, zone, at);
    lemma_glued(of, zone, at);
    lemma_single('H', Piece::Hour { short: false }, zone, at);
    lemma_single('M', Piece::Minute, zone, at);
    lemma_single('S', Piece::Second, zone, at);
    lemma_plain_letter(':', zone, at);
    let c = civil(zone, at);
    let all = glued(each_of(of, zone, at));
    if x == 'R' {
        assert(all =~= hour_minute(c));
    } else {
        assert(all =~= clock_time(c));
    }
}

/// `%r`, the clock of twelve hours.
#[verifier::spinoff_prover]
proof fn lemma_twelve_letters(zone: Text, at: int)
    ensures
        pieces(glued(parts_of('r')->0)) is Some,
        Some(format_time(glued(parts_of('r')->0), zone, at)) == stamp(
            'r',
            civil(zone, at),
            zone,
            at,
        ),
{
    reveal_with_fuel(glued, 8);
    let of = parts_of('r')->0;
    lemma_parts_read(of, zone, at);
    lemma_glued(of, zone, at);
    lemma_single('I', Piece::Twelve { short: false }, zone, at);
    lemma_single('M', Piece::Minute, zone, at);
    lemma_single('S', Piece::Second, zone, at);
    lemma_single('p', Piece::Half, zone, at);
    lemma_plain_letter(':', zone, at);
    lemma_plain_letter(' ', zone, at);
    assert(Some(glued(each_of(of, zone, at))) =~= stamp('r', civil(zone, at), zone, at));
}

/// `%D` and `%F`, the date.
#[verifier::spinoff_prover]
proof fn lemma_date_letters(x: char, zone: Text, at: int)
    requires
        x == 'D' || x == 'F',
    ensures
        pieces(glued(parts_of(x)->0)) is Some,
        Some(format_time(glued(parts_of(x)->0), zone, at)) == stamp(x, civil(zone, at), zone, at),
{
    reveal_with_fuel(glued, 6);
    let of = parts_of(x)->0;
    lemma_parts_read(of, zone, at);
    lemma_glued(of, zone, at);
    lemma_single('m', Piece::Month { short: false }, zone, at);
    lemma_single('d', Piece::Day { short: false }, zone, at);
    lemma_single('y', Piece::ShortYear, zone, at);
    lemma_single('Y', Piece::Year, zone, at);
    lemma_plain_letter('/', zone, at);
    lemma_plain_letter('-', zone, at);
    lemma_last_two(civil(zone, at).year);
    assert(Some(glued(each_of(of, zone, at))) =~= stamp(x, civil(zone, at), zone, at));
}

/// `%c`, the date and the time in UTC.
#[verifier::spinoff_prover]
proof fn lemma_full_letters(zone: Text, at: int)
    requires
        zone == "UTC"@,
    ensures
        pieces(glued(parts_of('c')->0)) is Some,
        Some(format_time(glued(parts_of('c')->0), zone, at)) == stamp(
            'c',
            civil(zone, at),
            zone,
            at,
        ),
{
    reveal_strlit("UTC");
    let of = parts_of('c')->0;
    lemma_parts_read(of, zone, at);
    lemma_glued(of, zone, at);
    lemma_single('a', Piece::DayName { short: true }, zone, at);
    lemma_single('b', Piece::MonthName { short: true }, zone, at);
    lemma_single('d', Piece::Day { short: false }, zone, at);
    lemma_single('H', Piece::Hour { short: false }, zone, at);
    lemma_single('M', Piece::Minute, zone, at);
    lemma_single('S', Piece::Second, zone, at);
    lemma_single('Y', Piece::Year, zone, at);
    lemma_plain_letter(' ', zone, at);
    lemma_plain_letter(':', zone, at);
    lemma_plain_letter('U', zone, at);
    lemma_plain_letter('T', zone, at);
    lemma_plain_letter('C', zone, at);
    let c = civil(zone, at);
    let all = each_of(of, zone, at);
    let space = seq![' '];
    let date = seq![
        opentide_semantics::dated::day_name(super::super::meaning::times::weekday(c), true),
        space,
        opentide_semantics::dated::month_name(c.month, true),
        space,
        super::super::meaning::times::pair(c.day),
        space,
    ];
    let clock = seq![all[6], all[7], all[8], all[9], all[10]];
    let named = seq![
        space,
        seq!['U'],
        seq!['T'],
        seq!['C'],
        space,
        super::super::meaning::times::year_text(c),
    ];
    assert(all =~= date + clock + named);
    lemma_glued_joined(date + clock, named);
    lemma_glued_joined(date, clock);
    lemma_dressed_date(date);
    lemma_dressed_clock(clock, c);
    lemma_dressed_year(named);
    assert(glued(all) =~= glued(date) + glued(clock) + glued(named));
}

/// Texts one after another, in two halves.
proof fn lemma_glued_joined(a: Seq<Text>, b: Seq<Text>)
    ensures
        glued(a + b) == glued(a) + glued(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(glued(a) + Seq::<char>::empty() =~= glued(a));
    } else {
        lemma_glued_joined(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(glued(a + b) =~= glued(a) + glued(b));
    }
}

/// Six texts one after another.
proof fn lemma_dressed_date(of: Seq<Text>)
    requires
        of.len() == 6,
    ensures
        glued(of) == of[0] + of[1] + of[2] + of[3] + of[4] + of[5],
{
    reveal_with_fuel(glued, 7);
    assert(glued(of) =~= of[0] + of[1] + of[2] + of[3] + of[4] + of[5]);
}

/// The five texts of a clock.
proof fn lemma_dressed_clock(of: Seq<Text>, c: Civil)
    requires
        of.len() == 5,
        of[0] == super::super::meaning::times::pair(c.second / 3600),
        of[1] == seq![':'],
        of[2] == super::super::meaning::times::pair(c.second / 60 % 60),
        of[3] == seq![':'],
        of[4] == super::super::meaning::times::pair(c.second % 60),
    ensures
        glued(of) == clock_time(c),
{
    reveal_with_fuel(glued, 6);
    assert(glued(of) =~= clock_time(c));
}

/// The end of `%c`, six texts.
proof fn lemma_dressed_year(of: Seq<Text>)
    requires
        of.len() == 6,
    ensures
        glued(of) == of[0] + of[1] + of[2] + of[3] + of[4] + of[5],
{
    lemma_dressed_date(of);
}

/// The one format of the module's for a letter writes what `formatTime` says of the letter.
proof fn lemma_letter(x: char, zone: Text, at: int)
    requires
        parts_of(x) is Some,
        x == 'Z' || x == 'c' ==> zone == "UTC"@,
    ensures
        pieces(glued(parts_of(x)->0)) is Some,
        Some(format_time(glued(parts_of(x)->0), zone, at)) == stamp(x, civil(zone, at), zone, at),
{
    if x == 'Z' {
        lemma_utc_letters(zone, at);
    } else if x == 'R' || x == 'T' {
        lemma_clock_letters(x, zone, at);
    } else if x == 'r' {
        lemma_twelve_letters(zone, at);
    } else if x == 'D' || x == 'F' {
        lemma_date_letters(x, zone, at);
    } else if x == 'c' {
        lemma_full_letters(zone, at);
    } else {
        lemma_one_letter(x, zone, at);
        let of = parts_of(x)->0;
        assert(of =~= Seq::<Text>::empty().push(of[0]));
        lemma_glued_push(Seq::empty(), of[0]);
        assert(glued(of) =~= of[0]);
    }
}

/// The letters that terms of their own write are said of every time.
proof fn lemma_special_said(x: char, zone: Text, at: int)
    requires
        x == 'p' || x == 's' || x == 'Q' || x == 'C',
    ensures
        stamp(x, civil(zone, at), zone, at) is Some,
{
}

/// A letter that neither the module's formats nor a term writes is not said of any time.
proof fn lemma_letter_unsaid(x: char, zone: Text, at: int)
    requires
        parts_of(x) is None,
        !(x == 'p' || x == 's' || x == 'Q' || x == 'C'),
    ensures
        stamp(x, civil(zone, at), zone, at) is None,
{
}

/// The first two of the four digits of a year are those of its hundreds.
proof fn lemma_century_of(year: int)
    ensures
        between(last_digits(year, 4), Unit::Char, 0, 2) == last_digits(year / 100, 2),
{
    let front = last_digits(year / 100, 2);
    assert((year / 10) / 10 == year / 100);
    reveal_with_fuel(last_digits, 2);
    let tens = opentide_semantics::text::digit((year / 10) % 10);
    let ones = opentide_semantics::text::digit(year % 10);
    assert(last_digits(year / 10, 3) == front.push(tens));
    assert(last_digits(year, 4) == front.push(tens).push(ones));
    reveal_with_fuel(last_digits, 3);
    assert(front.len() == 2);
    let whole = last_digits(year, 4);
    reveal_with_fuel(length, 5);
    reveal_with_fuel(between, 5);
    let first = front.drop_last();
    assert(first.drop_last() =~= Seq::<char>::empty());
    assert(whole.drop_last() =~= front.push(tens));
    assert(front.push(tens).drop_last() =~= front);
    assert(length(Seq::<char>::empty(), Unit::Char) == 0);
    assert(length(first, Unit::Char) == 1);
    assert(length(front, Unit::Char) == 2);
    assert(length(front.push(tens), Unit::Char) == 3);
    assert(length(whole, Unit::Char) == 4);
    assert(between(first, Unit::Char, 0, 2) =~= first);
    assert(between(front, Unit::Char, 0, 2) =~= front);
    assert(between(front.push(tens), Unit::Char, 0, 2) =~= front);
    assert(between(whole, Unit::Char, 0, 2) =~= front);
}

// ---- What is written so far
/// What a term or a format writes of a time.
#[cfg(verus_keep_ghost)]
type Told = spec_fn(int) -> Text;

/// What some of them write, one after another.
spec fn glued_at(texts: Seq<Told>, at: int) -> Text
    decreases texts.len(),
{
    if texts.len() == 0 {
        Seq::empty()
    } else {
        glued_at(texts.drop_last(), at) + (texts.last())(at)
    }
}

/// Some text before what may follow.
spec fn after(text: Text, rest: Option<Text>) -> Option<Text> {
    match rest {
        Some(rest) => Some(text + rest),
        None => None,
    }
}

/// Whether what the first `i` characters write is in `texts` and then in the format `layout`.
#[verifier::opaque]
spec fn accounted(f: Text, zone: Text, texts: Seq<Told>, layout: Text, i: int) -> bool {
    &&& 0 <= i <= f.len()
    &&& pieces(layout) is Some
    &&& forall|at: int| #[trigger]
        stamped_at(f, zone, at) == after(
            glued_at(texts, at) + format_time(layout, zone, at),
            stamped_at(f.skip(i), zone, at),
        )
}

proof fn lemma_accounted_start(f: Text, zone: Text)
    ensures
        accounted(f, zone, Seq::empty(), Seq::empty(), 0),
{
    reveal(accounted);
    lemma_format_empty(zone, 0);
    assert(f.skip(0) =~= f);
    assert forall|at: int| #[trigger]
        stamped_at(f, zone, at) == after(
            glued_at(Seq::empty(), at) + format_time(Seq::empty(), zone, at),
            stamped_at(f.skip(0), zone, at),
        ) by {
        lemma_format_empty(zone, at);
        match stamped_at(f, zone, at) {
            Some(t) => {
                assert(Seq::<char>::empty() + Seq::<char>::empty() + t =~= t);
            },
            None => {},
        }
    }
}

/// A character that is no `%` stands for itself.
proof fn lemma_accounted_plain(f: Text, zone: Text, texts: Seq<Told>, layout: Text, i: int)
    requires
        accounted(f, zone, texts, layout, i),
        i < f.len(),
        f[i] != '%',
    ensures
        accounted(f, zone, texts, layout.push(f[i]), i + 1),
{
    reveal(accounted);
    let c = f[i];
    lemma_plain_letter(c, zone, 0);
    lemma_format_joined(layout, seq![c], zone, 0);
    assert(layout.push(c) =~= layout + seq![c]);
    assert forall|at: int| #[trigger]
        stamped_at(f, zone, at) == after(
            glued_at(texts, at) + format_time(layout.push(c), zone, at),
            stamped_at(f.skip(i + 1), zone, at),
        ) by {
        lemma_plain_letter(c, zone, at);
        lemma_format_joined(layout, seq![c], zone, at);
        let done = glued_at(texts, at) + format_time(layout, zone, at);
        assert(f.skip(i)[0] == c);
        assert(f.skip(i).skip(1) =~= f.skip(i + 1));
        match stamped_at(f.skip(i + 1), zone, at) {
            Some(rest) => {
                assert(stamped_at(f.skip(i), zone, at) == Some(seq![c] + rest));
                assert(done + (seq![c] + rest) =~= glued_at(texts, at) + format_time(
                    layout.push(c),
                    zone,
                    at,
                ) + rest);
            },
            None => {},
        }
    }
}

/// A letter that the module's `format_time` writes joins the format.
proof fn lemma_accounted_letter(
    f: Text,
    zone: Text,
    texts: Seq<Told>,
    layout: Text,
    i: int,
    add: Text,
)
    requires
        accounted(f, zone, texts, layout, i),
        i + 1 < f.len(),
        f[i] == '%',
        pieces(add) is Some,
        forall|at: int| #[trigger]
            stamp(f[i + 1], civil(zone, at), zone, at) == Some(format_time(add, zone, at)),
    ensures
        accounted(f, zone, texts, layout + add, i + 2),
{
    reveal(accounted);
    lemma_format_joined(layout, add, zone, 0);
    assert forall|at: int| #[trigger]
        stamped_at(f, zone, at) == after(
            glued_at(texts, at) + format_time(layout + add, zone, at),
            stamped_at(f.skip(i + 2), zone, at),
        ) by {
        lemma_format_joined(layout, add, zone, at);
        let done = glued_at(texts, at) + format_time(layout, zone, at);
        assert(f.skip(i)[0] == '%' && f.skip(i)[1] == f[i + 1]);
        assert(f.skip(i).skip(2) =~= f.skip(i + 2));
        let part = format_time(add, zone, at);
        assert(stamp(f[i + 1], civil(zone, at), zone, at) == Some(part));
        match stamped_at(f.skip(i + 2), zone, at) {
            Some(rest) => {
                assert(stamped_at(f.skip(i), zone, at) == Some(part + rest));
                assert(done + (part + rest) =~= glued_at(texts, at) + format_time(
                    layout + add,
                    zone,
                    at,
                ) + rest);
            },
            None => {},
        }
    }
}

/// The format so far as a text of its own.
spec fn laid(layout: Text, zone: Text) -> Told {
    |at: int| format_time(layout, zone, at)
}

/// The format so far is closed into a text.
proof fn lemma_accounted_closed(f: Text, zone: Text, texts: Seq<Told>, layout: Text, i: int)
    requires
        accounted(f, zone, texts, layout, i),
    ensures
        accounted(f, zone, texts.push(laid(layout, zone)), Seq::empty(), i),
{
    reveal(accounted);
    lemma_format_empty(zone, 0);
    let more = texts.push(laid(layout, zone));
    assert(more.drop_last() =~= texts);
    assert forall|at: int| #[trigger]
        stamped_at(f, zone, at) == after(
            glued_at(more, at) + format_time(Seq::empty(), zone, at),
            stamped_at(f.skip(i), zone, at),
        ) by {
        lemma_format_empty(zone, at);
        assert(glued_at(more, at) =~= glued_at(texts, at) + format_time(layout, zone, at));
        assert(glued_at(more, at) + format_time(Seq::empty(), zone, at) =~= glued_at(texts, at)
            + format_time(layout, zone, at));
    }
}

/// A letter that a term of its own writes.
proof fn lemma_accounted_special(f: Text, zone: Text, texts: Seq<Told>, i: int, said: Told)
    requires
        accounted(f, zone, texts, Seq::empty(), i),
        i + 1 < f.len(),
        f[i] == '%',
        forall|at: int| #[trigger] stamp(f[i + 1], civil(zone, at), zone, at) == Some(said(at)),
    ensures
        accounted(f, zone, texts.push(said), Seq::empty(), i + 2),
{
    reveal(accounted);
    lemma_format_empty(zone, 0);
    let more = texts.push(said);
    assert(more.drop_last() =~= texts);
    assert forall|at: int| #[trigger]
        stamped_at(f, zone, at) == after(
            glued_at(more, at) + format_time(Seq::empty(), zone, at),
            stamped_at(f.skip(i + 2), zone, at),
        ) by {
        lemma_format_empty(zone, at);
        assert(f.skip(i)[0] == '%' && f.skip(i)[1] == f[i + 1]);
        assert(f.skip(i).skip(2) =~= f.skip(i + 2));
        let part = said(at);
        assert(stamp(f[i + 1], civil(zone, at), zone, at) == Some(part));
        let done = glued_at(texts, at) + format_time(Seq::empty(), zone, at);
        match stamped_at(f.skip(i + 2), zone, at) {
            Some(rest) => {
                assert(stamped_at(f.skip(i), zone, at) == Some(part + rest));
                assert(done + (part + rest) =~= glued_at(more, at) + format_time(
                    Seq::empty(),
                    zone,
                    at,
                ) + rest);
            },
            None => {},
        }
    }
}

/// A `%` with no letter, or a letter that is not said, leaves nothing said.
proof fn lemma_accounted_unsaid(f: Text, zone: Text, texts: Seq<Told>, layout: Text, i: int)
    requires
        accounted(f, zone, texts, layout, i),
        i < f.len(),
        f[i] == '%',
        i + 1 < f.len() ==> forall|at: int| #[trigger]
            stamp(f[i + 1], civil(zone, at), zone, at) is None,
    ensures
        forall|at: int| #[trigger] stamped_at(f, zone, at) is None,
{
    reveal(accounted);
    assert forall|at: int| #[trigger] stamped_at(f, zone, at) is None by {
        assert(f.skip(i)[0] == '%');
        if i + 1 < f.len() {
            assert(f.skip(i)[1] == f[i + 1]);
            assert(stamp(f[i + 1], civil(zone, at), zone, at) is None);
        }
        assert(stamped_at(f.skip(i), zone, at) is None);
    }
}

/// At its end a format is all accounted for.
proof fn lemma_accounted_end(f: Text, zone: Text, texts: Seq<Told>, layout: Text)
    requires
        accounted(f, zone, texts, layout, f.len() as int),
    ensures
        forall|at: int| #[trigger]
            stamped_at(f, zone, at) == Some(glued_at(texts, at) + format_time(layout, zone, at)),
{
    reveal(accounted);
    assert forall|at: int| #[trigger]
        stamped_at(f, zone, at) == Some(glued_at(texts, at) + format_time(layout, zone, at)) by {
        assert(f.skip(f.len() as int) =~= Seq::<char>::empty());
        assert(stamped_at(f.skip(f.len() as int), zone, at) == Some(Seq::<char>::empty()));
        assert(glued_at(texts, at) + format_time(layout, zone, at) + Seq::<char>::empty()
            =~= glued_at(texts, at) + format_time(layout, zone, at));
    }
}

/// Whether the zone is named is asked of what is left of a format.
proof fn lemma_names_step(f: Text, i: int)
    requires
        0 <= i < f.len(),
    ensures
        f[i] != '%' ==> names_the_zone(f.skip(i)) == names_the_zone(f.skip(i + 1)),
        f[i] == '%' && i + 1 < f.len() && f[i + 1] != 'Z' && f[i + 1] != 'c' ==> names_the_zone(
            f.skip(i),
        ) == names_the_zone(f.skip(i + 2)),
        f[i] == '%' && i + 1 < f.len() && (f[i + 1] == 'Z' || f[i + 1] == 'c') ==> names_the_zone(
            f.skip(i),
        ),
{
    let rest = f.skip(i);
    assert(rest[0] == f[i]);
    if i + 1 < f.len() {
        assert(rest[1] == f[i + 1]);
        assert(rest.skip(1) =~= f.skip(i + 1));
        assert(rest.skip(2) =~= f.skip(i + 2));
    } else {
        assert(f.skip(i + 1) =~= Seq::<char>::empty());
    }
}

// ---- What the terms give
/// What a term that writes a time gives of the time that was read.
spec fn shown(v: Value, said: Told) -> Value {
    match v {
        Value::Time(at) => Value::Str(said(at)),
        _ => Value::Missing,
    }
}

/// Whether a value is a time that was read, or none.
spec fn read_time_value(v: Value) -> bool {
    v is Missing || (v matches Value::Time(at) && fits(at))
}

/// Whether a term writes that of the time of another.
#[verifier::opaque]
spec fn writes(time: Term, part: Term, said: Told) -> bool {
    forall|w: World, s: Scope, v: Value|
        #![trigger worth(w, time, s, v), shown(v, said)]
        worth(w, time, s, v) && read_time_value(v) ==> worth(w, part, s, shown(v, said))
}

/// Whether each of some terms writes its text.
#[verifier::opaque]
spec fn each_writes(time: Term, parts: Seq<Term>, texts: Seq<Told>) -> bool {
    &&& parts.len() == texts.len()
    &&& forall|j: int| 0 <= j < parts.len() ==> writes(time, #[trigger] parts[j], texts[j])
}

proof fn lemma_writes_none(time: Term)
    ensures
        each_writes(time, Seq::empty(), Seq::empty()),
{
    reveal(each_writes);
}

proof fn lemma_writes_more(time: Term, parts: Seq<Term>, texts: Seq<Told>, one: Term, said: Told)
    requires
        each_writes(time, parts, texts),
        writes(time, one, said),
    ensures
        each_writes(time, parts.push(one), texts.push(said)),
{
    reveal(each_writes);
}

/// A call of `format_time` of a time, by a format in a zone.
#[verifier::spinoff_prover]
proof fn lemma_format_node(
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
        first.formal() == call_json("format_time"@, each(seq![arg])),
        opentide_semantics::dated::is_format(format),
        crate::made::put_in(
            first.formal(),
            "format"@,
            opentide_semantics::json::Json::Str(format),
            dressed.formal(),
        ),
        crate::made::put_in(
            dressed.formal(),
            "zone"@,
            opentide_semantics::json::Json::Str(zone),
            r.formal(),
        ),
        zone.len() > 0,
        worth(w, arg, s, v),
        v is Missing || v is Time,
    ensures
        worth(w, r, s, shown(v, laid(format, zone))),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "call" "args" "lists" "field" "const" "part" "zone" "format" "on_fail" "missing"];
    let args = each(seq![arg]);
    let (i, j) = (
        opentide_semantics::json::Json::Str(format),
        opentide_semantics::json::Json::Str(zone),
    );
    crate::called::lemma_calls("format_time"@, args);
    crate::called::lemma_option(
        first.formal(),
        "format_time"@,
        args,
        "format"@,
        i,
        dressed.formal(),
    );
    crate::called::lemma_option(dressed.formal(), "format_time"@, args, "zone"@, j, r.formal());
    lemma_set_zone(w, zone);
    let out = shown(v, laid(format, zone));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(
        w,
        x,
        s,
        out,
    ) by {
        let deep = crate::called::lemma_called(r.formal(), "format_time"@, args, x);
        reveal(opentide_semantics::form::function_form);
        reveal(opentide_semantics::form::format_time_form);
        assert(opentide_semantics::canonical::get(r.formal(), "zone"@) == Some(j));
        assert(opentide_semantics::canonical::get(r.formal(), "format"@) == Some(i));
        let c = opentide_semantics::form::name_option(j)->0;
        let f = means::Function::FormatTime { format, zone: c };
        assert(x->Call_0 == f);
        let values = seq![v];
        crate::called::lemma_arguments_give(w, seq![arg], x->Call_1, s, values);
        assert forall|here: Scope| #[trigger] crate::told::alike(here, s) implies call(
            w.env,
            f,
            values,
            false,
            opentide_semantics::spelled::inner_of(w, f, here),
        ) == Ok::<Value, Stop>(out) by {
            lemma_format_out(
                w.env,
                format,
                c,
                v,
                opentide_semantics::spelled::inner_of(w, f, here),
            );
        }
        crate::called::lemma_call_gives(w, f, x->Call_1, s, values, out);
    }
}

/// `format_time` of a time, or of none.
proof fn lemma_format_out(
    e: Env,
    format: Text,
    c: means::Choice<Text>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        v is Missing || v is Time,
    ensures
        call(e, means::Function::FormatTime { format, zone: c }, seq![v], false, inner) == Ok::<
            Value,
            Stop,
        >(shown(v, laid(format, opentide_semantics::env::taken(e, c)))),
{
    let args = seq![v].map_values(|v: Value| one(v));
    assert(args =~= seq![v]);
    assert(args[0] == v);
    reveal(call);
    reveal(function);
    if v is Missing {
        assert(some_missing(args));
    } else {
        assert(!some_missing(args));
        assert(!opentide_semantics::function::some_list(args, 0));
    }
}

/// Texts joined by nothing are one after another.
proof fn lemma_joined_glued(of: Seq<Text>)
    ensures
        joined(of, Seq::empty()) == glued(of),
    decreases of.len(),
{
    if of.len() == 1 {
        assert(of.drop_last() =~= Seq::<Text>::empty());
        assert(glued(of.drop_last()) =~= Seq::<char>::empty());
        assert(glued(of) =~= of[0]);
    } else if of.len() > 1 {
        lemma_joined_glued(of.drop_last());
        assert(joined(of, Seq::empty()) =~= glued(of));
    }
}

/// Each value that is a text has its text.
proof fn lemma_texts_of(values: Seq<Value>, texts: Seq<Text>)
    requires
        values.len() == texts.len(),
        forall|i: int| 0 <= i < values.len() ==> #[trigger] values[i] == Value::Str(texts[i]),
    ensures
        all_texts(values) == Some(texts),
    decreases values.len(),
{
    if values.len() == 0 {
        assert(texts =~= Seq::<Text>::empty());
    } else {
        let (front, rest) = (values.drop_last(), texts.drop_last());
        assert forall|i: int| 0 <= i < front.len() implies #[trigger] front[i] == Value::Str(
            rest[i],
        ) by {
            assert(front[i] == values[i]);
        }
        lemma_texts_of(front, rest);
        assert(values[values.len() - 1] == Value::Str(texts[texts.len() - 1]));
        assert(rest.push(texts.last()) =~= texts);
    }
}

/// What the texts of some terms are at a time, one after another.
proof fn lemma_glued_at(texts: Seq<Told>, at: int)
    ensures
        glued(texts.map_values(|t: Told| t(at))) == glued_at(texts, at),
    decreases texts.len(),
{
    let all = texts.map_values(|t: Told| t(at));
    if texts.len() == 0 {
        assert(all =~= Seq::<Text>::empty());
    } else {
        lemma_glued_at(texts.drop_last(), at);
        assert(all.drop_last() =~= texts.drop_last().map_values(|t: Told| t(at)));
    }
}

/// `concat` of the texts, or of none of them.
proof fn lemma_concat_parts(e: Env, texts: Seq<Told>, v: Value)
    requires
        texts.len() > 0,
        v is Missing || v is Time,
    ensures
        comes_out(
            e,
            means::Function::Concat { missing: means::Choice::Set("spread"@) },
            texts.map_values(|t: Told| shown(v, t)),
            shown(v, |at: int| glued_at(texts, at)),
        ),
{
    let f = means::Function::Concat { missing: means::Choice::Set("spread"@) };
    let values = texts.map_values(|t: Told| shown(v, t));
    let out = shown(v, |at: int| glued_at(texts, at));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, values, false, inner) == Ok::<Value, Stop>(out) by {
        reveal(call);
        reveal(function);
        let own = values.map_values(|v: Value| one(v));
        assert(own =~= values);
        assert(opentide_semantics::env::taken(e, means::Choice::Set("spread"@)) == "spread"@);
        match v {
            Value::Time(at) => {
                let said = texts.map_values(|t: Told| t(at));
                assert forall|i: int| 0 <= i < values.len() implies #[trigger] values[i]
                    == Value::Str(said[i]) by {}
                lemma_texts_of(values, said);
                lemma_joined_glued(said);
                lemma_glued_at(texts, at);
                assert(!some_missing(values));
                assert(!opentide_semantics::function::some_list(values, 0));
            },
            _ => {
                assert(values[0] is Missing);
                assert(some_missing(values));
            },
        }
    }
}

/// A comparison of the number that was read with the last one that is taken for seconds.
spec fn greater(v: Value) -> bool {
    v matches Value::Int(n) && n > LAST_SECONDS
}

/// The whole number that a value is, or none.
spec fn whole_of(v: Value) -> Value {
    cast(v, Kind::Int, None, Fraction::Missing)
}

/// The whole number as a time of each unit.
proof fn lemma_timed(v: Value)
    requires
        !(v is List) && !(v is Map) && !(v is Bool),
    ensures
        ({
            let k = whole_of(v);
            let seconds = cast(k, Kind::Time, Some(1_000_000_000int), Fraction::Cut);
            let millis = cast(k, Kind::Time, Some(1_000_000int), Fraction::Cut);
            &&& k is Int || k is Missing
            &&& seconds == timed(v, "seconds"@)
            &&& millis == timed(v, "milliseconds"@)
            &&& (if greater(k) {
                millis
            } else {
                seconds
            }) == timed(v, "auto"@)
            &&& forall|unit: Text| read_time_value(#[trigger] timed(v, unit))
        }),
{
    reveal(super::super::meaning::counted);
    reveal(opentide_semantics::number::int_value);
    letters!["auto" "seconds" "milliseconds"];
    assert("auto"@[0] != "seconds"@[0]);
    assert("auto"@.len() != "milliseconds"@.len());
    assert("seconds"@.len() != "milliseconds"@.len());
    let k = whole_of(v);
    match k {
        Value::Int(n) => {
            assert(n * 1000 * 1_000_000 == n * 1_000_000_000) by (nonlinear_arith);
            assert(!fits(n * 1_000_000) ==> !fits(n * 1_000_000_000));
            assert(n > LAST_SECONDS && !fits(n * 1_000_000) ==> time_millis(v) is None);
        },
        _ => {},
    }
}

} // verus!

/// The module's format for a letter that one `format_time` writes.
#[verus_spec(r =>
    requires
        x == 'Z' || x == 'c' ==> utc,
    ensures
        r is Some <==> parts_of(x) is Some,
        r matches Some(f) ==> f@ == glued(parts_of(x)->0),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "what `utc` says is the proof's to read")
)]
fn module_letters(x: char, utc: bool) -> Option<&'static str> {
    let r = match x {
        'H' => "%H",
        'I' => "%I",
        'M' => "%M",
        'S' => "%S",
        'z' => "%z",
        'B' => "%B",
        'b' | 'h' => "%b",
        'A' => "%A",
        'a' => "%a",
        'Y' => "%Y",
        'y' => "%y",
        'j' => "%j",
        'm' => "%m",
        'd' => "%d",
        '%' => "%%",
        'k' => "%-H",
        'l' => "%-I",
        'e' => "%-d",
        'L' => "%3f",
        'N' => "%9f",
        'Z' => "UTC",
        'R' => "%H:%M",
        'T' => "%H:%M:%S",
        'r' => "%I:%M:%S %p",
        'D' => "%m/%d/%y",
        'F' => "%Y-%m-%d",
        'c' => "%a %b %d %H:%M:%S UTC %Y",
        _ => return None,
    };
    proof! {
        letters!["%H" "%I" "%M" "%S" "%z" "%B" "%b" "%A" "%a" "%Y" "%y" "%j" "%m" "%d" "%%" "%-H"
            "%-I" "%-d" "%3f" "%9f" "UTC" "%H:%M" "%H:%M:%S" "%I:%M:%S %p" "%m/%d/%y" "%Y-%m-%d"
            "%a %b %d %H:%M:%S UTC %Y"];
        lemma_parts_lengths(x);
        lemma_letters_written(x, r@);
    }
    Some(r)
}

verus! {

/// The texts of the letters above are the formats that they stand for.
proof fn lemma_letters_written(x: char, f: Text)
    requires
        parts_of(x) is Some,
        f == glued(parts_of(x)->0) || ({
            let of = parts_of(x)->0;
            &&& of.len() == 1 ==> f =~= of[0]
            &&& of.len() == 3 ==> f =~= of[0] + of[1] + of[2]
            &&& of.len() == 5 ==> f =~= of[0] + of[1] + of[2] + of[3] + of[4]
            &&& of.len() == 7 ==> f =~= of[0] + of[1] + of[2] + of[3] + of[4] + of[5] + of[6]
            &&& of.len() == 17 ==> f =~= of[0] + of[1] + of[2] + of[3] + of[4] + of[5] + of[6]
                + of[7] + of[8] + of[9] + of[10] + of[11] + of[12] + of[13] + of[14] + of[15]
                + of[16]
        }),
    ensures
        f == glued(parts_of(x)->0),
{
    hide(parts_of);
    let of = parts_of(x)->0;
    if of.len() == 1 {
        lemma_glued_one(of);
    } else if of.len() == 3 {
        lemma_glued_three(of);
    } else if of.len() == 5 {
        lemma_glued_five(of);
    } else if of.len() == 7 {
        lemma_glued_seven(of);
    } else {
        lemma_parts_lengths(x);
        let a = of.subrange(0, 6);
        let b = of.subrange(6, 11);
        let c = of.subrange(11, 17);
        assert(of =~= a + b + c);
        lemma_glued_joined(a + b, c);
        lemma_glued_joined(a, b);
        lemma_dressed_date(a);
        lemma_glued_five(b);
        lemma_dressed_date(c);
        assert(glued(of) =~= of[0] + of[1] + of[2] + of[3] + of[4] + of[5] + of[6] + of[7] + of[8]
            + of[9] + of[10] + of[11] + of[12] + of[13] + of[14] + of[15] + of[16]);
    }
}

/// A letter has one, three, five, seven or seventeen of the module's.
proof fn lemma_parts_lengths(x: char)
    requires
        parts_of(x) is Some,
    ensures
        (parts_of(x)->0).len() == 1 || (parts_of(x)->0).len() == 3 || (parts_of(x)->0).len() == 5
            || (parts_of(x)->0).len() == 7 || (parts_of(x)->0).len() == 17,
{
}

/// One text alone.
proof fn lemma_glued_one(of: Seq<Text>)
    requires
        of.len() == 1,
    ensures
        glued(of) == of[0],
{
    reveal_with_fuel(glued, 2);
    assert(glued(of) =~= of[0]);
}

/// Three texts one after another.
proof fn lemma_glued_three(of: Seq<Text>)
    requires
        of.len() == 3,
    ensures
        glued(of) == of[0] + of[1] + of[2],
{
    reveal_with_fuel(glued, 4);
    assert(glued(of) =~= of[0] + of[1] + of[2]);
}

/// Five texts one after another.
proof fn lemma_glued_five(of: Seq<Text>)
    requires
        of.len() == 5,
    ensures
        glued(of) == of[0] + of[1] + of[2] + of[3] + of[4],
{
    reveal_with_fuel(glued, 6);
    assert(glued(of) =~= of[0] + of[1] + of[2] + of[3] + of[4]);
}

/// Seven texts one after another.
proof fn lemma_glued_seven(of: Seq<Text>)
    requires
        of.len() == 7,
    ensures
        glued(of) == of[0] + of[1] + of[2] + of[3] + of[4] + of[5] + of[6],
{
    reveal_with_fuel(glued, 8);
    assert(glued(of) =~= of[0] + of[1] + of[2] + of[3] + of[4] + of[5] + of[6]);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `format_time` of the time that was read, by a format in a zone.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
            opentide_semantics::dated::pieces(layout@) is Some,
        ensures
            writes(*time, r, laid(layout@, zone@)),
    )]
    fn laid_out(&self, time: &Term, layout: &str, zone: &str, at: ByteSpan) -> Term {
        let copy = time.again();
        let args = vec![copy];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("format_time", args);
        proof_decl! { let ghost bare = first; }
        let dressed = first.with("format", layout);
        proof_decl! { let ghost second = dressed; }
        let made = dressed.with("zone", zone);
        proof_decl! { let ghost third = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![copy]);
            assert(opentide_semantics::dated::is_format(layout@)) by {
                reveal(opentide_semantics::dated::is_format);
            }
            assert(writes(*time, r, laid(layout@, zone@))) by {
                reveal(writes);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, *time, s, v), shown(v, laid(layout@, zone@))]
                    worth(w, *time, s, v) && read_time_value(v) implies worth(w, r, s, shown(v, laid(layout@, zone@))) by {
                    assert(worth(w, copy, s, v));
                    lemma_format_node(bare, second, third, copy, layout@, zone@, w, s, v);
                }
            }
        }
        r
    }

    /// `%p`: the half of the day in lower case.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
        ensures
            writes(*time, r, |at: int| stamp('p', civil(zone@, at), zone@, at)->0),
    )]
    fn half_of_day(&self, time: &Term, zone: &str, at: ByteSpan) -> Term {
        proof! {
            letters!["%p"];
            assert("%p"@ =~= single('p'));
            lemma_single('p', Piece::Half, zone@, 0);
        }
        let half = self.laid_out(time, "%p", zone, at);
        proof_decl! { let ghost written_half = half; }
        let lowered = in_ascii_case(half, false);
        let r = term(&self.s, lowered, at);
        proof! {
            let said = |at: int| stamp('p', civil(zone@, at), zone@, at)->0;
            assert(writes(*time, r, said)) by {
                reveal(writes);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, *time, s, v), shown(v, said)]
                    worth(w, *time, s, v) && read_time_value(v) implies worth(w, r, s, shown(v, said)) by {
                    let before = shown(v, laid("%p"@, zone@));
                    assert(worth(w, written_half, s, before));
                    if let Value::Time(t) = v {
                        lemma_single('p', Piece::Half, zone@, t);
                        let x = format_time("%p"@, zone@, t);
                        assert(x.map_values(|c: char| opentide_semantics::text::ascii_lower(c)) =~= said(t));
                    }
                }
            }
        }
        r
    }

    /// `%s` and `%Q`: the seconds or the milliseconds since the epoch.
    #[verus_spec(r =>
        requires
            letter == 's' || letter == 'Q',
        ensures
            writes(*time, r, |at: int| stamp(letter, civil(zone@, at), zone@, at)->0),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the zone is what the proof speaks of")
    )]
    fn since_epoch(&self, time: &Term, letter: char, zone: &str, at: ByteSpan) -> Term {
        let per: i64 = if letter == 's' {
            1_000_000_000
        } else {
            1_000_000
        };
        let copy = time.again();
        let made = count(copy, Duration(per), Fraction::Floor);
        let since = term(&self.s, made, at);
        proof_decl! { let ghost counted = since; }
        let texted = as_a(since, Kind::Str, None);
        let r = term(&self.s, texted, at);
        proof! {
            let said = |at: int| stamp(letter, civil(zone@, at), zone@, at)->0;
            assert(writes(*time, r, said)) by {
                reveal(writes);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, *time, s, v), shown(v, said)]
                    worth(w, *time, s, v) && read_time_value(v) implies worth(w, r, s, shown(v, said)) by {
                    assert(worth(w, copy, s, v));
                    let n = cast(v, Kind::Int, Some(per as int), Fraction::Floor);
                    assert(worth(w, counted, s, n));
                    let out = crate::cast::as_kind(n, Kind::Str, None);
                    assert(out == shown(v, said)) by {
                        reveal(cast);
                        reveal(opentide_semantics::number::int_value);
                    }
                }
            }
        }
        r
    }

    /// `%C`: the first two of the four digits of the year.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
        ensures
            writes(*time, r, |at: int| stamp('C', civil(zone@, at), zone@, at)->0),
    )]
    fn century(&self, time: &Term, zone: &str, at: ByteSpan) -> Term {
        proof! {
            letters!["%Y"];
            assert("%Y"@ =~= single('Y'));
            lemma_single('Y', Piece::Year, zone@, 0);
        }
        let year = self.laid_out(time, "%Y", zone, at);
        let zero = Term::constant(Constant::Int(0));
        let two = Term::constant(Constant::Int(2));
        proof_decl! { let ghost (a, b) = (zero, two); }
        let from = term(&self.s, zero, at);
        let many = term(&self.s, two, at);
        proof_decl! { let ghost (x, y, whole_year) = (from, many, year); }
        let args = vec![year, from, many];
        proof_decl! { let ghost given = args@; }
        let first = Term::call("substring", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", TextUnit::Char);
        proof_decl! { let ghost part = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert(given =~= seq![whole_year, x, y]);
            lemma_substring_node(before, part, given);
            let said = |at: int| stamp('C', civil(zone@, at), zone@, at)->0;
            assert(writes(*time, r, said)) by {
                reveal(writes);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, *time, s, v), shown(v, said)]
                    worth(w, *time, s, v) && read_time_value(v) implies worth(w, r, s, shown(v, said)) by {
                    let y4 = shown(v, laid("%Y"@, zone@));
                    assert(worth(w, whole_year, s, y4));
                    lemma_constant_worth(w, Constant::Int(0), a, s);
                    lemma_constant_worth(w, Constant::Int(2), b, s);
                    let values = seq![y4, Value::Int(0), Value::Int(2)];
                    lemma_substring_out(w.env, y4, 0, 2);
                    if let Value::Time(t) = v {
                        lemma_single('Y', Piece::Year, zone@, t);
                        lemma_century_of(civil(zone@, t).year);
                    }
                    assert(cut(y4, 0, 2) == shown(v, said));
                    lemma_call_worth(w, part, means::Function::Substring { unit: means::Choice::Set(Unit::Char) }, given, s, values, shown(v, said));
                }
            }
        }
        r
    }

    /// The text that a format writes of the time that was read; none for a format with a letter
    /// that is not said, or with the name of a zone that is not written `UTC`.
    #[verus_spec(r =>
        requires
            zone@.len() > 0,
            utc ==> zone@ == "UTC"@,
        ensures
            r matches Some(of) ==> {
                &&& forall|at: int| #[trigger] stamped_at(f@, zone@, at) is Some
                &&& writes(*time, of, |at: int| stamped_at(f@, zone@, at)->0)
                &&& !utc ==> !names_the_zone(f@)
            },
            r is None ==> (forall|at: int| #[trigger] stamped_at(f@, zone@, at) is None) || (!utc
                && names_the_zone(f@)),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn format_read(
        &self,
        f: &[char],
        utc: bool,
        zone: &str,
        time: &Term,
        at: ByteSpan,
    ) -> Option<Term> {
        let mut parts: Vec<Term> = Vec::new();
        let mut layout = String::new();
        proof_decl! { let ghost mut texts = Seq::<Told>::empty(); }
        proof! {
            lemma_writes_none(*time);
            lemma_accounted_start(f@, zone@);
            lemma_format_empty(zone@, 0);
            assert(f@.skip(0) =~= f@);
        }
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= f@.len(),
                zone@.len() > 0,
                utc ==> zone@ == "UTC"@,
                opentide_semantics::dated::pieces(layout@) is Some,
                accounted(f@, zone@, texts, layout@, i as int),
                each_writes(*time, parts@, texts),
                !utc ==> names_the_zone(f@) == names_the_zone(f@.skip(i as int)),
            decreases f@.len() - i,
        ))]
        while i < f.len() {
            let c = f[i];
            proof! { lemma_names_step(f@, i as int); }
            if c != '%' {
                proof! {
                    lemma_plain_letter(c, zone@, 0);
                    lemma_format_joined(layout@, seq![c], zone@, 0);
                    assert(layout@.push(c) =~= layout@ + seq![c]);
                    lemma_accounted_plain(f@, zone@, texts, layout@, i as int);
                }
                layout.push(c);
                i += 1;
                continue;
            }
            if f.len() - i < 2 {
                proof! { lemma_accounted_unsaid(f@, zone@, texts, layout@, i as int); }
                return None;
            }
            let letter = f[i + 1];
            if (letter == 'Z' || letter == 'c') && !utc {
                return None;
            }
            if letter == 'p' || letter == 's' || letter == 'Q' || letter == 'C' {
                if !layout.is_empty() {
                    let closed = self.laid_out(time, layout.as_str(), zone, at);
                    proof! {
                        lemma_writes_more(*time, parts@, texts, closed, laid(layout@, zone@));
                        lemma_accounted_closed(f@, zone@, texts, layout@, i as int);
                        texts = texts.push(laid(layout@, zone@));
                    }
                    parts.push(closed);
                    layout = String::new();
                }
                proof! {
                    lemma_format_empty(zone@, 0);
                    assert(layout@ =~= Seq::<char>::empty());
                }
                let special = if letter == 'p' {
                    self.half_of_day(time, zone, at)
                } else if letter == 'C' {
                    self.century(time, zone, at)
                } else {
                    self.since_epoch(time, letter, zone, at)
                };
                proof! {
                    let said = |at: int| stamp(letter, civil(zone@, at), zone@, at)->0;
                    assert forall|t: int| #[trigger] stamp(f@[i + 1], civil(zone@, t), zone@, t) == Some(said(t)) by {
                        lemma_special_said(letter, zone@, t);
                    }
                    lemma_writes_more(*time, parts@, texts, special, said);
                    lemma_accounted_special(f@, zone@, texts, i as int, said);
                    texts = texts.push(said);
                }
                parts.push(special);
            } else {
                match module_letters(letter, utc) {
                    Some(add) => {
                        proof! {
                            lemma_letter(letter, zone@, 0);
                            assert forall|t: int| #[trigger] stamp(f@[i + 1], civil(zone@, t), zone@, t) == Some(format_time(add@, zone@, t)) by {
                                lemma_letter(letter, zone@, t);
                            }
                            lemma_accounted_letter(f@, zone@, texts, layout@, i as int, add@);
                            lemma_format_joined(layout@, add@, zone@, 0);
                        }
                        layout.push_str(add);
                    }
                    None => {
                        proof! {
                            assert forall|t: int| #[trigger] stamp(f@[i + 1], civil(zone@, t), zone@, t) is None by {
                                lemma_letter_unsaid(letter, zone@, t);
                            }
                            lemma_accounted_unsaid(f@, zone@, texts, layout@, i as int);
                        }
                        return None;
                    }
                }
            }
            i += 2;
        }
        proof! {
            assert(f@.skip(f@.len() as int) =~= Seq::<char>::empty());
        }
        proof_decl! { let ghost mut left = layout@; }
        if !layout.is_empty() || parts.is_empty() {
            let closed = self.laid_out(time, layout.as_str(), zone, at);
            proof! {
                lemma_writes_more(*time, parts@, texts, closed, laid(layout@, zone@));
                lemma_accounted_closed(f@, zone@, texts, layout@, i as int);
                texts = texts.push(laid(layout@, zone@));
                lemma_format_empty(zone@, 0);
            }
            parts.push(closed);
            proof! { left = Seq::empty(); }
        }
        proof! {
            assert(left =~= Seq::<char>::empty());
            lemma_accounted_end(f@, zone@, texts, left);
            let all = |at: int| stamped_at(f@, zone@, at)->0;
            assert forall|t: int| #[trigger] all(t) == glued_at(texts, t) && stamped_at(f@, zone@, t) is Some by {
                lemma_format_empty(zone@, t);
                assert(glued_at(texts, t) + format_time(left, zone@, t) =~= glued_at(texts, t));
                assert(stamped_at(f@, zone@, t) == Some(glued_at(texts, t) + format_time(left, zone@, t)));
            }
        }
        proof_decl! { let ghost glued_texts = texts; }
        proof_with! { Ghost(glued_texts) }
        let of = self.joined_parts(parts, time, at);
        proof! {
            let all = |at: int| stamped_at(f@, zone@, at)->0;
            assert(all =~= (|at: int| glued_at(glued_texts, at)));
        }
        Some(of)
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The texts one after another, as one term.
    #[verus_spec(r =>
        with
            Ghost(texts): Ghost<Seq<Told>>,
        requires
            parts@.len() > 0,
            each_writes(*time, parts@, texts),
        ensures
            writes(*time, r, |at: int| glued_at(texts, at)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the time is what the proof speaks of")
    )]
    fn joined_parts(&self, mut parts: Vec<Term>, time: &Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = parts@; }
        if parts.len() == 1 {
            let r = parts.remove(0);
            proof! {
                assert(writes(*time, r, |at: int| glued_at(texts, at))) by {
                    reveal(each_writes);
                    assert(writes(*time, given[0], texts[0]));
                    assert(texts.drop_last() =~= Seq::<Told>::empty());
                    assert forall|t: int| #[trigger] glued_at(texts, t) == texts[0](t) by {
                        assert(glued_at(texts.drop_last(), t) =~= Seq::<char>::empty());
                        assert(Seq::<char>::empty() + texts[0](t) =~= texts[0](t));
                    }
                    assert(texts[0] =~= (|at: int| glued_at(texts, at)));
                }
            }
            return r;
        }
        proof! { letters!["split" "join" "size" "list" "get" "concat"]; }
        let made = plain_call("concat", parts);
        proof_decl! { let ghost first = made; }
        let r = term(&self.s, made, at);
        proof! {
            let spread = means::Function::Concat { missing: means::Choice::Set("spread"@) };
            assert(made_call(first, spread, given));
            assert(made_call(r, spread, given));
            let said = |at: int| glued_at(texts, at);
            assert(writes(*time, r, said)) by {
                reveal(each_writes);
                reveal(writes);
                assert forall|w: World, s: Scope, v: Value|
                    #![trigger worth(w, *time, s, v), shown(v, said)]
                    worth(w, *time, s, v) && read_time_value(v) implies worth(w, r, s, shown(v, said)) by {
                    let values = texts.map_values(|t: Told| shown(v, t));
                    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {
                        assert(writes(*time, given[i], texts[i]));
                        assert(values[i] == shown(v, texts[i]));
                    }
                    lemma_concat_parts(w.env, texts, v);
                    lemma_call_worth(w, r, spread, given, s, values, shown(v, said));
                }
            }
        }
        r
    }

    /// The time that the field holds, a whole number of the unit; no value where it is none.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && !(v is List) && !(v is Map) && !(v is Bool) ==> worth(w, r, s, timed(v, unit_word(unit))),
    )]
    fn counted_time(&self, read: &Term, unit: Counted, at: ByteSpan) -> Term {
        let copy = read.again();
        let made = whole_number(copy);
        let whole = term(&self.s, made, at);
        proof_decl! { let ghost counted = whole; }
        let seconds = self.unit_time(&whole, 1_000_000_000, at);
        let millis = self.unit_time(&whole, 1_000_000, at);
        proof_decl! { let ghost (in_seconds, in_millis) = (seconds, millis); }
        let r = match unit {
            Counted::Seconds => seconds,
            Counted::Millis => millis,
            Counted::Auto => {
                let r = self.later_of(whole, seconds, millis, at);
                proof! {
                    assert forall|w: World, s: Scope, v: Value|
                        #![trigger worth(w, *read, s, v)]
                        worth(w, *read, s, v) && !(v is List) && !(v is Map) && !(v is Bool) implies worth(w, r, s, timed(v, "auto"@)) by {
                        lemma_timed(v);
                        let k = whole_of(v);
                        assert(worth(w, copy, s, v));
                        assert(worth(w, counted, s, k));
                        let x = cast(k, Kind::Time, Some(1_000_000_000int), Fraction::Cut);
                        let y = cast(k, Kind::Time, Some(1_000_000int), Fraction::Cut);
                        assert(worth(w, in_seconds, s, x));
                        assert(worth(w, in_millis, s, y));
                        assert(worth(w, r, s, if greater(k) { y } else { x }));
                    }
                }
                return r;
            }
        };
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, *read, s, v)]
                worth(w, *read, s, v) && !(v is List) && !(v is Map) && !(v is Bool) implies worth(w, r, s, timed(v, unit_word(unit))) by {
                lemma_timed(v);
                let k = whole_of(v);
                assert(worth(w, copy, s, v));
                assert(worth(w, counted, s, k));
                assert(worth(w, in_seconds, s, cast(k, Kind::Time, Some(1_000_000_000int), Fraction::Cut)));
                assert(worth(w, in_millis, s, cast(k, Kind::Time, Some(1_000_000int), Fraction::Cut)));
            }
        }
        r
    }

    /// A whole number as a time of a unit of so many nanoseconds.
    #[verus_spec(r =>
        requires
            per > 0,
        ensures
            forall|w: World, s: Scope, k: Value|
                #![trigger worth(w, *whole, s, k)]
                worth(w, *whole, s, k) && (k is Int || k is Missing)
                    ==> worth(w, r, s, cast(k, Kind::Time, Some(per as int), Fraction::Cut)),
    )]
    fn unit_time(&self, whole: &Term, per: i64, at: ByteSpan) -> Term {
        let copy = whole.again();
        let made = as_a(copy, Kind::Time, Some(Duration(per)));
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, k: Value|
                #![trigger worth(w, *whole, s, k)]
                worth(w, *whole, s, k) && (k is Int || k is Missing)
                    implies worth(w, r, s, cast(k, Kind::Time, Some(per as int), Fraction::Cut)) by {
                assert(worth(w, copy, s, k));
            }
        }
        r
    }

    /// The second time where a whole number is greater than the last number of seconds,
    /// else the first.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, k: Value, x: Value, y: Value|
                #![trigger worth(w, whole, s, k), worth(w, seconds, s, x), worth(w, millis, s, y)]
                (k is Int || k is Missing) && worth(w, whole, s, k) && worth(w, seconds, s, x) && worth(w, millis, s, y)
                    ==> worth(w, r, s, if greater(k) { y } else { x }),
    )]
    fn later_of(&self, whole: Term, seconds: Term, millis: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost counted = whole; }
        let last = term(&self.s, Term::constant(Constant::Int(LAST_SECONDS)), at);
        proof_decl! { let ghost bound = last; }
        let greater_than = self.holds(whole, Op::Gt, last, at);
        proof_decl! { let ghost test = greater_than; }
        let picked = chosen_if(greater_than, millis, seconds);
        proof_decl! { let ghost chosen = picked; }
        let r = term(&self.s, picked, at);
        proof! {
            assert forall|w: World, s: Scope, k: Value, x: Value, y: Value|
                #![trigger worth(w, counted, s, k), worth(w, seconds, s, x), worth(w, millis, s, y)]
                (k is Int || k is Missing) && worth(w, counted, s, k) && worth(w, seconds, s, x) && worth(w, millis, s, y)
                    implies worth(w, r, s, if greater(k) { y } else { x }) by {
                lemma_constant_worth(w, Constant::Int(LAST_SECONDS), bound, s);
                assert(true_when(w, test, s, greater(k))) by {
                    assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies
                        crate::told::tells(w, p, s, greater(k)) by {
                        lemma_tests_tell(w, p, counted, Op::Gt, seq![bound], s, k, seq![Value::Int(LAST_SECONDS as int)]);
                        let t = p->Test_0;
                        assert(opentide_semantics::env::taken(w.env, t.case) == Case::Exact);
                        lemma_greater_met(w.env, w.module.tokenizers, t.op, k);
                    }
                }
                assert(worth(w, chosen, s, if greater(k) { y } else { x }));
            }
        }
        r
    }

    /// The box for a row whose number is no time, else what is written.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, f: Value, held: Value, out: Value, v0: Value|
                #![trigger worth(w, read, s, f), worth(w, *time, s, held), worth(w, said, s, out), worth(w, *boxed, s, v0)]
                (held is Time || held is Missing) && worth(w, read, s, f) && !(f is Bool) && worth(w, *time, s, held)
                    && worth(w, said, s, out) && worth(w, *boxed, s, v0)
                    ==> worth(w, r, s, if there(crate::cql::meaning::numbers::double(f)) && !there(held) { v0 } else { out }),
    )]
    fn boxed_row(&self, read: Term, time: &Term, said: Term, boxed: &Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost tested = read; }
        let unread = self.no_time_read(read, time, at);
        proof_decl! { let ghost (when, so) = (unread, said); }
        let missed = boxed.again();
        proof_decl! { let ghost copy = missed; }
        let picked = chosen_if(unread, missed, said);
        proof_decl! { let ghost chosen = picked; }
        let r = term(&self.s, picked, at);
        proof! {
            assert forall|w: World, s: Scope, f: Value, held: Value, out: Value, v0: Value|
                #![trigger worth(w, tested, s, f), worth(w, *time, s, held), worth(w, so, s, out), worth(w, *boxed, s, v0)]
                (held is Time || held is Missing) && worth(w, tested, s, f) && !(f is Bool) && worth(w, *time, s, held)
                    && worth(w, so, s, out) && worth(w, *boxed, s, v0)
                    implies worth(w, r, s, if there(double(f)) && !there(held) { v0 } else { out }) by {
                let b = there(double(f)) && !there(held);
                assert(true_when(w, when, s, b));
                assert(worth(w, copy, s, v0));
                assert(worth(w, chosen, s, if b { v0 } else { out }));
            }
        }
        r
    }

    /// Whether a row has a number that is no time.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, f: Value, held: Value|
                #![trigger worth(w, read, s, f), worth(w, *time, s, held)]
                (held is Time || held is Missing) && worth(w, read, s, f) && !(f is Bool) && worth(w, *time, s, held)
                    ==> true_when(w, r, s, there(crate::cql::meaning::numbers::double(f)) && !there(held)),
    )]
    fn no_time_read(&self, read: Term, time: &Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested = read; }
        let has_number = self.has_number(read, at);
        let no_time = self.lacks_time(time, at);
        proof_decl! { let ghost (some_number, none_read) = (has_number, no_time); }
        let r = both(&self.s, has_number, no_time, at);
        proof! {
            assert forall|w: World, s: Scope, f: Value, held: Value|
                #![trigger worth(w, tested, s, f), worth(w, *time, s, held)]
                (held is Time || held is Missing) && worth(w, tested, s, f) && !(f is Bool) && worth(w, *time, s, held)
                    implies true_when(w, r, s, there(double(f)) && !there(held)) by {
                assert(true_when(w, some_number, s, there(double(f))));
                assert(true_when(w, none_read, s, !there(held)));
            }
        }
        r
    }

    /// Whether a value, which is no boolean, is a number.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, f: Value|
                #![trigger worth(w, read, s, f)]
                worth(w, read, s, f) && !(f is Bool) ==> true_when(w, r, s, there(crate::cql::meaning::numbers::double(f))),
    )]
    fn has_number(&self, read: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost tested = read; }
        let made = number(read);
        let numbered = term(&self.s, made, at);
        proof_decl! { let ghost counted = numbered; }
        let r = present(&self.s, numbered, at);
        proof! {
            assert forall|w: World, s: Scope, f: Value|
                #![trigger worth(w, tested, s, f)]
                worth(w, tested, s, f) && !(f is Bool) implies true_when(w, r, s, there(double(f))) by {
                lemma_double_kind(f);
                assert(worth(w, counted, s, double(f)));
            }
        }
        r
    }

    /// Whether a term has no time.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, held: Value|
                #![trigger worth(w, *time, s, held)]
                (held is Time || held is Missing) && worth(w, *time, s, held) ==> true_when(w, r, s, !there(held)),
    )]
    fn lacks_time(&self, time: &Term, at: ByteSpan) -> Predicate {
        let again = time.again();
        proof_decl! { let ghost copy = again; }
        let has_time = present(&self.s, again, at);
        proof_decl! { let ghost some_time = has_time; }
        let r = not(&self.s, has_time, at);
        proof! {
            assert forall|w: World, s: Scope, held: Value|
                #![trigger worth(w, *time, s, held)]
                (held is Time || held is Missing) && worth(w, *time, s, held) implies true_when(w, r, s, !there(held)) by {
                assert(worth(w, copy, s, held));
                assert(true_when(w, some_time, s, there(held)));
            }
        }
        r
    }

    /// `formatTime()`, or the box where its value is not said: of the whole call for a format,
    /// a unit, a zone or a locale that nothing says, and of a row for a number that is no time.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, boxed, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, boxed, s, v0) ==> worth(w, r, s,
                    match format_time_given(q, args_of(*call)) { Some(v) => v, None => v0 }),
    )]
    pub(in crate::cql) fn formatted_time(&self, call: &Call, cols: &Columns, boxed: Term) -> Term {
        let (name, hedged) = match field_or(call, "field", "@timestamp") {
            Named::Nothing => return boxed,
            Named::Field(name) => (name, false),
            Named::Default(name) => (name, true),
        };
        proof! {
            lemma_argument(call.args@, "format"@);
            lemma_argument(call.args@, "unit"@);
            lemma_argument(call.args@, "timezone"@);
        }
        let Some(format) = call.literal("format") else {
            return boxed;
        };
        if !in_english(call) {
            return boxed;
        }
        let Some(unit) = unit_of(call) else {
            return boxed;
        };
        let written = match call.get("timezone") {
            Some(zone) => match zone.literal() {
                Some(zone) => zone,
                None => return boxed,
            },
            None => "UTC".to_owned(),
        };
        let Some(zone) = zone_of(&written) else {
            return boxed;
        };
        let utc = written.as_str() == "UTC";
        let written_at = match call.get("field") {
            Some(field) => field.at,
            None => call.at,
        };
        let read = self.countable(&name, cols, written_at, call.at);
        let time = self.counted_time(&read, unit, call.at);
        let chars = characters(&format);
        let Some(said) = self.format_read(chars.as_slice(), utc, zone.as_str(), &time, call.at)
        else {
            return boxed;
        };
        proof_decl! { let ghost (tested, when_read, so, no) = (read, time, said, boxed); }
        let core = self.boxed_row(read, &time, said, &boxed, call.at);
        proof_decl! { let ghost cored = core; }
        let r = self.hedged(core, hedged, boxed, cols, call.at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, no, s, v0)]
                self.place(*cols).sees(q, w, s) && worth(w, no, s, v0) implies worth(w, r, s,
                    match format_time_given(q, args_of(*call)) { Some(v) => v, None => v0 }) by {
                if !(hedged && other(q, "parameter_default"@)) {
                    lemma_seen(self.place(*cols), q, w, s);
                    lemma_field_seen(self.place(*cols), q, w, s, name@);
                    let f = no_bool(field(q, name@));
                    lemma_written_no_bool(format@, unit_word(unit), zone@, field(q, name@));
                    let word = unit_word(unit);
                    let held = timed(f, word);
                    assert(worth(w, tested, s, f));
                    assert(worth(w, when_read, s, held));
                    lemma_timed(f);
                    assert(read_time_value(held));
                    let text = |at: int| stamped_at(format@, zone@, at)->0;
                    assert(worth(w, so, s, shown(held, text))) by {
                        reveal(writes);
                        assert(worth(w, when_read, s, held));
                    }
                    assert(stamped_at(format@, zone@, 0) is Some);
                    assert forall|at: int| #[trigger] stamped_at(format@, zone@, at) is Some by {}
                    lemma_written(f, word, format@, zone@);
                    let meant = match format_time_given(q, args_of(*call)) { Some(v) => v, None => v0 };
                    assert(meant == if there(double(f)) && !there(held) { v0 } else { shown(held, text) });
                    assert(worth(w, cored, s, meant));
                }
            }
        }
        r
    }
}

verus! {

/// It says the same of a value without the booleans.
proof fn lemma_written_no_bool(format: Text, word: Text, zone: Text, f: Value)
    ensures
        format_time_of(format, word, zone, no_bool(f)) == format_time_of(format, word, zone, f),
{
    hide(stamped_at);
    super::super::expr::lemma_no_bool(f);
}

/// What `formatTime` says of a value, where every time is written.
proof fn lemma_written(f: Value, word: Text, format: Text, zone: Text)
    requires
        forall|at: int| #[trigger] stamped_at(format, zone, at) is Some,
        word == "auto"@ || word == "seconds"@ || word == "milliseconds"@,
    ensures
        format_time_of(format, word, zone, f) == if there(double(f)) && !there(timed(f, word)) {
            None::<Value>
        } else {
            Some(shown(timed(f, word), |at: int| stamped_at(format, zone, at)->0))
        },
{
    hide(stamped_at);
    hide(time_millis);
    let held = timed(f, word);
    let text = |at: int| stamped_at(format, zone, at)->0;
    assert(stamped_at(format, zone, 0) is Some);
    match time_at(f, word) {
        Some(at) => {
            assert(stamped_at(format, zone, at) is Some);
            assert(held == Value::Time(at));
        },
        None => {
            assert(held is Missing);
        },
    }
}

} // verus!

verus! {

/// What `formatTime()` writes is a text, or nothing.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_one_stamped(q: Asked, args: Seq<(Text, Arg)>)
    ensures
        format_time_given(q, args) matches Some(v) ==> one_string(v),
{
    hide(format_time_of);
    hide(field_value);
    hide(zone_named);
    hide(writes_english);
    hide(written_or_left);
    hide(written_literal);
    hide(names_the_zone);
    assert forall|f: Text, unit: Text, zone: Text, v: Value|
        #![trigger format_time_of(f, unit, zone, v)]
        format_time_of(f, unit, zone, v) matches Some(x) ==> one_string(x) by {
        lemma_one_stamp(f, unit, zone, v);
    }
}

/// The same of the time that a value is.
proof fn lemma_one_stamp(f: Text, unit: Text, zone: Text, v: Value)
    ensures
        format_time_of(f, unit, zone, v) matches Some(x) ==> one_string(x),
{
    hide(stamped_at);
    hide(time_at);
    hide(double);
}

} // verus!

/// Whether a call writes no `locale`, or one of English.
#[verus_spec(r =>
    ensures
        r == writes_english(args_of(*call)),
)]
fn in_english(call: &Call) -> bool {
    proof! { lemma_argument(call.args@, "locale"@); }
    let Some(locale) = call.get("locale") else {
        return true;
    };
    match locale.literal() {
        Some(of) => {
            let of = of.as_str();
            of == "en" || of == "en_US" || of == "en_GB" || of == "US"
        }
        None => false,
    }
}

/// The `unit` of a call, `auto` where it says none.
#[verus_spec(r =>
    ensures
        r matches Some(unit) ==> written_or_left(args_of(*call), "unit"@, "auto"@) == Some(unit_word(unit)),
        r is None ==> !(written_or_left(args_of(*call), "unit"@, "auto"@) matches Some(word)
            && (word == "auto"@ || word == "seconds"@ || word == "milliseconds"@)),
)]
fn unit_of(call: &Call) -> Option<Counted> {
    proof! { lemma_argument(call.args@, "unit"@); }
    let Some(unit) = call.get("unit") else {
        return Some(Counted::Auto);
    };
    let word = unit.literal()?;
    let of = word.as_str();
    if of == "auto" {
        Some(Counted::Auto)
    } else if of == "seconds" {
        Some(Counted::Seconds)
    } else if of == "milliseconds" {
        Some(Counted::Millis)
    } else {
        None
    }
}

verus! {

/// Whether a whole number, or none, is greater than the last number of seconds.
proof fn lemma_greater_met(e: Env, own: Map<Text, Text>, op: means::Op, v: Value)
    requires
        op is Gt,
        v is Int || v is Missing,
    ensures
        one_meets(e, own, op, Case::Exact, v, seq![Value::Int(LAST_SECONDS as int)]) == greater(v),
{
    match v {
        Value::Int(n) => lemma_stand(e, own, op, n, LAST_SECONDS as int),
        _ => {
            reveal(opentide_semantics::test::compare);
        },
    }
}

} // verus!
