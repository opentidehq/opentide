//! A pattern of Java's `DateTimeFormatter` in the letters of `strftime`, for
//! `parseTimestamp()` (functions-parsetimestamp, `format`).
//!
//! What is proved: the format made is the one format that `java_formats` says of the
//! pattern, it has a year and it has no offset (`custom_time`). Optional parts `[..]` and
//! offsets are not translated.
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, lettered, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::times::{
    digits_first, each_after, has_piece, java_formats, java_letter, literal_letters, run_length,
};
use super::super::names::{chars_of, text_of};

verus! {

/// What is proved of a format made from what a pattern has left.
spec fn made_of(java: Text, out: Text, year: bool) -> bool {
    &&& java_formats(java) == Some(seq![out])
    &&& pieces(out) matches Some(ps) && (ps.contains(Piece::Year) == year) && !ps.contains(
        Piece::Offset,
    )
}

/// The letters of one part before a format are that part before its parts.
pub(super) proof fn lemma_part_before(part: Text, tail: Text, made: Seq<Piece>)
    requires
        (part.len() == 1 && part[0] != '%' && made == seq![Piece::Plain(part[0])]) || (part.len()
            >= 2 && part[0] == '%' && lettered(part.skip(1) + tail) == Some(
            (made, part.len() - 1),
        )),
    ensures
        pieces(part + tail) == match pieces(tail) {
            Some(rest) => Some(made + rest),
            None => None,
        },
{
    reveal(pieces);
    let all = part + tail;
    assert(all[0] == part[0]);
    if part.len() == 1 {
        assert(all.skip(1) =~= tail);
    } else {
        assert(all.skip(1) =~= part.skip(1) + tail);
        assert(all.skip(1 + (part.len() - 1)) =~= tail);
    }
}

proof fn lemma_joined_has(a: Seq<Piece>, b: Seq<Piece>, x: Piece)
    ensures
        (a + b).contains(x) == (a.contains(x) || b.contains(x)),
{
    if a.contains(x) {
        let k = choose|k: int| 0 <= k < a.len() && a[k] == x;
        assert((a + b)[k] == x);
    }
    if b.contains(x) {
        let k = choose|k: int| 0 <= k < b.len() && b[k] == x;
        assert((a + b)[a.len() + k] == x);
    }
}

/// A text that stands for itself before a format is its characters before its parts.
proof fn lemma_literal_before(text: Text, tail: Text)
    requires
        pieces(tail) is Some,
    ensures
        pieces(literal_letters(text) + tail) == Some(
            text.map_values(|c: char| Piece::Plain(c)) + pieces(tail)->0,
        ),
    decreases text.len(),
{
    let plain = |c: char| Piece::Plain(c);
    if text.len() == 0 {
        assert(literal_letters(text) + tail =~= tail);
        assert(text.map_values(plain) + pieces(tail)->0 =~= pieces(tail)->0);
    } else {
        let c = text[0];
        let head = if c == '%' {
            seq!['%', '%']
        } else {
            seq![c]
        };
        let rest = literal_letters(text.skip(1)) + tail;
        lemma_literal_before(text.skip(1), tail);
        assert(literal_letters(text) + tail =~= head + rest);
        if c == '%' {
            assert((head.skip(1) + rest)[0] == '%');
        }
        lemma_part_before(head, rest, seq![Piece::Plain(c)]);
        assert(text.map_values(plain) + pieces(tail)->0 =~= seq![Piece::Plain(c)] + (text.skip(
            1,
        ).map_values(plain) + pieces(tail)->0));
    }
}

proof fn lemma_found(s: Text, q: char, from: nat, at: nat)
    requires
        from <= at < s.len(),
        s[at as int] == q,
        forall|j: int| from <= j < at ==> #[trigger] s[j] != q,
    ensures
        find(s, seq![q], from) == Some(at),
    decreases at - from,
{
    let rest = s.skip(from as int);
    assert(rest[0] == s[from as int]);
    if from == at {
        assert(rest.take(1) =~= seq![q]);
    } else {
        assert(!starts(rest, seq![q])) by {
            if starts(rest, seq![q]) {
                assert(rest.take(1)[0] == q);
            }
        }
        lemma_found(s, q, from + 1, at);
    }
}

proof fn lemma_run(s: Text, many: nat)
    requires
        0 < many <= s.len(),
        forall|k: int| 0 <= k < many ==> #[trigger] s[k] == s[0],
        many < s.len() ==> s[many as int] != s[0],
    ensures
        run_length(s) == many,
    decreases many,
{
    if many > 1 {
        let rest = s.skip(1);
        assert(s[1] == s[0]);
        assert forall|k: int| 0 <= k < many - 1 implies #[trigger] rest[k] == rest[0] by {
            assert(rest[k] == s[k + 1]);
        }
        if many - 1 < rest.len() {
            assert(rest[many - 1] == s[many as int]);
        }
        lemma_run(rest, (many - 1) as nat);
    } else if s.len() >= 2 {
        assert(s[1] != s[0]);
    }
}

} // verus!

/// The text of some characters that stands for itself: `%` twice.
#[verus_spec(r =>
    requires
        from <= to <= f@.len(),
    ensures
        r@ == literal_letters(f@.subrange(from as int, to as int)),
)]
fn quoted(f: &[char], from: usize, to: usize) -> Vec<char> {
    let mut out = Vec::new();
    let mut at = to;
    proof! { assert(f@.subrange(to as int, to as int) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= to <= f@.len(),
            out@ == literal_letters(f@.subrange(at as int, to as int)),
        decreases at,
    ))]
    while at > from {
        at -= 1;
        let c = f[at];
        let mut head = if c == '%' { vec!['%', '%'] } else { vec![c] };
        proof_decl! { let ghost first = head@; }
        head.append(&mut out);
        out = head;
        proof! {
            let now = f@.subrange(at as int, to as int);
            assert(now.skip(1) =~= f@.subrange(at + 1, to as int));
            assert(first =~= if now[0] == '%' { seq!['%', '%'] } else { seq![now[0]] });
        }
    }
    out
}

/// The letters of `strftime` for a run of one letter of Java's, and whether it is the
/// year; none for one that is not translated.
#[verus_spec(r =>
    ensures
        r matches Some((part, year)) ==> java_letter(c, many as nat) == Some(part@)
            && (part@.len() == 2 || part@.len() == 3) && part@[0] == '%' && forall|tail: Text|
            #![trigger pieces(part@ + tail)]
            pieces(tail) is Some ==> (pieces(part@ + tail) matches Some(ps) && ps.contains(
                Piece::Year,
            ) == (year || pieces(tail)->0.contains(Piece::Year)) && ps.contains(Piece::Offset)
                == pieces(tail)->0.contains(Piece::Offset)),
)]
fn letters(c: char, many: usize) -> Option<(Vec<char>, bool)> {
    let part = match (c, many) {
        ('y', 4) => vec!['%', 'Y'],
        ('M', 1) => vec!['%', '-', 'm'],
        ('M', 2) => vec!['%', 'm'],
        ('M', 3) => vec!['%', 'b'],
        ('M', 4) => vec!['%', 'B'],
        ('d', 1) => vec!['%', '-', 'd'],
        ('d', 2) => vec!['%', 'd'],
        ('H', 1) => vec!['%', '-', 'H'],
        ('H', 2) => vec!['%', 'H'],
        ('m', 2) => vec!['%', 'M'],
        ('s', 2) => vec!['%', 'S'],
        ('S', 3) => vec!['%', '3', 'f'],
        ('S', 6) => vec!['%', '6', 'f'],
        ('S', 9) => vec!['%', '9', 'f'],
        _ => return None,
    };
    let year = c == 'y';
    proof! {
        assert(part@ =~= java_letter(c, many as nat)->0);
        assert forall|tail: Text| #![trigger pieces(part@ + tail)] pieces(tail) is Some implies (
            pieces(part@ + tail) matches Some(ps) && ps.contains(Piece::Year) == (year || pieces(tail)->0.contains(Piece::Year))
                && ps.contains(Piece::Offset) == pieces(tail)->0.contains(Piece::Offset)) by {
            let after = part@.skip(1) + tail;
            assert(after[0] == part@[1]);
            if part@.len() == 3 {
                assert(after[1] == part@[2]);
            }
            let made = lettered(after)->Some_0.0;
            assert(made.len() == 1 && (made[0] is Year) == year && !(made[0] is Offset));
            lemma_part_before(part@, tail, made);
            let rest = pieces(tail)->0;
            lemma_joined_has(made, rest, Piece::Year);
            lemma_joined_has(made, rest, Piece::Offset);
            assert(made.contains(Piece::Year) == year) by {
                if year {
                    assert(made[0] == Piece::Year);
                }
            }
            assert(!made.contains(Piece::Offset));
        }
    }
    Some((part, year))
}

/// The format of what a pattern has from a place on, and whether it has the year.
#[verus_spec(r =>
    requires
        i <= f@.len() <= 128,
    ensures
        r matches Some((out, year)) ==> made_of(f@.skip(i as int), out@, year),
    decreases f@.len() - i, 1nat,
)]
#[expect(clippy::manual_range_contains, reason = "Verus reads the comparisons")]
fn from_here(f: &[char], i: usize) -> Option<(Vec<char>, bool)> {
    let n = f.len();
    proof_decl! { let ghost s = f@.skip(i as int); }
    if i == n {
        let out: Vec<char> = Vec::new();
        proof! {
            reveal(pieces);
            assert(s =~= Seq::<char>::empty());
            assert(out@ =~= Seq::<char>::empty());
            assert(java_formats(s) == Some(seq![out@])) by {
                assert(java_formats(s)->0 =~= seq![out@]);
            }
        }
        return Some((out, false));
    }
    let c = f[i];
    if c == '[' || c == ']' || c == '{' || c == '}' || c == '#' {
        return None;
    }
    if c == '\'' {
        quoted_here(f, i)
    } else if ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') {
        letter_here(f, i)
    } else {
        mark_here(f, i)
    }
}

/// [`from_here`] at a text in quotes.
#[verus_spec(r =>
    requires
        i < f@.len() <= 128,
        f@[i as int] == '\'',
    ensures
        r matches Some((out, year)) ==> made_of(f@.skip(i as int), out@, year),
    decreases f@.len() - i, 0nat,
)]
fn quoted_here(f: &[char], i: usize) -> Option<(Vec<char>, bool)> {
    let n = f.len();
    proof_decl! { let ghost s = f@.skip(i as int); }
    let mut k = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < k <= n == f@.len(),
            forall|j: int| i < j < k ==> #[trigger] f@[j] != '\'',
        decreases n - k,
    ))]
    while k < n && f[k] != '\'' {
        k += 1;
    }
    if k == n {
        return None;
    }
    let mut head = if k == i + 1 {
        vec!['%', '%']
    } else {
        quoted(f, i + 1, k)
    };
    if k == i + 1 {
        // `''` is one quote.
        head = vec!['\''];
    }
    let (mut rest, year) = from_here(f, k + 1)?;
    proof_decl! { let ghost (first, tail) = (head@, rest@); }
    head.append(&mut rest);
    proof! {
        let end = (k - i) as nat;
        assert forall|j: int| 1 <= j < end implies #[trigger] s[j] != '\'' by {
            assert(s[j] == f@[i + j]);
        }
        assert(s[end as int] == f@[k as int]);
        lemma_found(s, '\'', 1, end);
        let inner = if end == 1 { seq!['\''] } else { s.subrange(1, end as int) };
        if end > 1 {
            assert(inner =~= f@.subrange(i + 1, k as int));
        } else {
            reveal_with_fuel(literal_letters, 2);
            assert(inner.skip(1) =~= Seq::<char>::empty());
            assert(literal_letters(inner) =~= seq!['\'']);
        }
        assert(first =~= literal_letters(inner));
        assert(s.skip(end + 1int) =~= f@.skip(k + 1));
        assert(java_formats(s) == each_after(literal_letters(inner), java_formats(s.skip(end + 1int))));
        assert(java_formats(s)->0 =~= seq![head@]);
        lemma_literal_before(inner, tail);
        let made = inner.map_values(|c: char| Piece::Plain(c));
        lemma_joined_has(made, pieces(tail)->0, Piece::Year);
        lemma_joined_has(made, pieces(tail)->0, Piece::Offset);
        assert(!made.contains(Piece::Year) && !made.contains(Piece::Offset));
    }
    Some((head, year))
}

/// [`from_here`] at a run of one letter.
#[verus_spec(r =>
    requires
        i < f@.len() <= 128,
        ('a' <= f@[i as int] <= 'z') || ('A' <= f@[i as int] <= 'Z'),
    ensures
        r matches Some((out, year)) ==> made_of(f@.skip(i as int), out@, year),
    decreases f@.len() - i, 0nat,
)]
fn letter_here(f: &[char], i: usize) -> Option<(Vec<char>, bool)> {
    let n = f.len();
    proof_decl! { let ghost s = f@.skip(i as int); }
    let c = f[i];
    let mut end = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < end <= n == f@.len(),
            forall|k: int| i <= k < end ==> #[trigger] f@[k] == c,
        decreases n - end,
    ))]
    while end < n && f[end] == c {
        end += 1;
    }
    let (mut part, first_year) = letters(c, end - i)?;
    // A part of one digit or two takes all the digits it finds: only a mark may follow.
    if part.len() == 3 && part[1] == '-' && end < n {
        let next = f[end];
        if !(next == ' '
            || next == ':'
            || next == '-'
            || next == '/'
            || next == ','
            || next == '.'
            || next == '\'')
        {
            return None;
        }
    }
    let (mut rest, year) = from_here(f, end)?;
    proof_decl! { let ghost (first, tail) = (part@, rest@); }
    part.append(&mut rest);
    proof! {
        let many = (end - i) as nat;
        assert forall|k: int| 0 <= k < many implies #[trigger] s[k] == s[0] by {
            assert(s[k] == f@[i + k]);
        }
        if many < s.len() {
            assert(s[many as int] == f@[end as int]);
        }
        lemma_run(s, many);
        assert(s.skip(many as int) =~= f@.skip(end as int));
        if first.len() == 3 && first[1] == '-' {
            let after = f@.skip(end as int);
            if after.len() > 0 {
                assert(after[0] == f@[end as int]);
            }
            assert(!digits_first(after));
        }
        assert(java_formats(s) == each_after(first, java_formats(s.skip(many as int))));
        assert(java_formats(s)->0 =~= seq![part@]);
        assert(pieces(first + tail) is Some);
    }
    Some((part, first_year || year))
}

/// [`from_here`] at a mark that stands for itself.
#[verus_spec(r =>
    requires
        i < f@.len() <= 128,
        !(('a' <= f@[i as int] <= 'z') || ('A' <= f@[i as int] <= 'Z')),
        f@[i as int] != '[' && f@[i as int] != ']' && f@[i as int] != '{' && f@[i as int] != '}'
            && f@[i as int] != '#' && f@[i as int] != '\'',
    ensures
        r matches Some((out, year)) ==> made_of(f@.skip(i as int), out@, year),
    decreases f@.len() - i, 0nat,
)]
fn mark_here(f: &[char], i: usize) -> Option<(Vec<char>, bool)> {
    proof_decl! { let ghost s = f@.skip(i as int); }
    let c = f[i];
    let mut head = if c == '%' { vec!['%', '%'] } else { vec![c] };
    let (mut rest, year) = from_here(f, i + 1)?;
    proof_decl! { let ghost (first, tail) = (head@, rest@); }
    head.append(&mut rest);
    proof! {
        let one = seq![c];
        reveal_with_fuel(literal_letters, 2);
        assert(one.skip(1) =~= Seq::<char>::empty());
        assert(literal_letters(one) =~= first);
        assert(s.skip(1) =~= f@.skip(i + 1));
        assert(s.subrange(0, 1) =~= one);
        assert(java_formats(s) == each_after(literal_letters(one), java_formats(s.skip(1))));
        assert(java_formats(s)->0 =~= seq![head@]);
        lemma_literal_before(one, tail);
        let made = one.map_values(|c: char| Piece::Plain(c));
        lemma_joined_has(made, pieces(tail)->0, Piece::Year);
        lemma_joined_has(made, pieces(tail)->0, Piece::Offset);
        assert(!made.contains(Piece::Year) && !made.contains(Piece::Offset));
    }
    Some((head, year))
}

/// The one format of `strftime` of a pattern with a year and no optional part or offset.
#[verus_spec(r =>
    ensures
        r matches Some(format) ==> java_formats(java@) == Some(seq![format@]) && has_piece(
            format@,
            Piece::Year,
        ) && !has_piece(format@, Piece::Offset),
)]
pub(in crate::cql) fn translated(java: &str) -> Option<String> {
    let f = chars_of(java);
    if f.len() > 128 {
        return None;
    }
    let (out, year) = from_here(&f, 0)?;
    proof! { assert(f@.skip(0) =~= java@); }
    if !year {
        return None;
    }
    let format = text_of(&out, 0, out.len());
    proof! { assert(format@ =~= out@); }
    Some(format)
}
