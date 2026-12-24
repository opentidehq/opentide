//! Whether a text starts with, ends with or contains another, or matches a
//! pattern with wildcards (specs/mir.md, "Predicates").
//!
//! A text is its characters here, so that a place in it is a number of them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{self as formal, ascii_lower, fold, glob, starts, wild};
use opentide_semantics::words::{Case, Wildcards};

/// A letter from A to Z as the one from a to z.
#[verus_spec(r =>
    ensures
        r == ascii_lower(c),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the number of a letter from a to z is below 256"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_uppercase` has no specification"
)]
pub(crate) fn lower(c: char) -> char {
    if matches!(c, 'A'..='Z') {
        (c as u32 + 32) as u8 as char
    } else {
        c
    }
}

/// A text with its letter case folded; `None` where that takes Unicode's
/// tables, which this crate does not have.
#[verus_spec(r =>
    ensures
        r is Some == (case is Exact || case is Ascii),
        r matches Some(t) ==> t@ == fold(case, s@),
)]
pub(crate) fn folded(case: Case, s: &[char]) -> Option<Vec<char>> {
    let ascii = match case {
        Case::Exact => false,
        Case::Ascii => true,
        Case::Simple | Case::Full => return None,
    };
    let mut all: Vec<char> = Vec::with_capacity(s.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            ascii == (case is Ascii),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] all@[k] == if ascii {
                ascii_lower(s@[k])
            } else {
                s@[k]
            },
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        all.push(if ascii { lower(s[i]) } else { s[i] });
        i += 1;
    }
    proof! {
        if ascii {
            assert(all@ =~= s@.map_values(|c: char| ascii_lower(c)));
        } else {
            assert(all@ =~= s@);
        }
    }
    Some(all)
}

/// Whether a text has another at a place.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        r == starts(s@.skip(at as int), v@),
)]
pub(crate) fn starts_at(s: &[char], at: usize, v: &[char]) -> bool {
    proof_decl! { let ghost rest = s@.skip(at as int); }
    let size = s.len();
    if v.len() > size - at {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            size == s@.len(),
            i <= v@.len() <= size - at,
            rest == s@.skip(at as int),
            forall|k: int| 0 <= k < i ==> rest[k] == #[trigger] v@[k],
        decreases v@.len() - i,
    ))]
    while i < v.len() {
        proof! {
            assert(rest[i as int] == s@[at + i]);
            assert(rest.take(v@.len() as int)[i as int] == rest[i as int]);
        }
        if s[at + i] != v[i] {
            return false;
        }
        i += 1;
    }
    proof! { assert(rest.take(v@.len() as int) =~= v@); }
    true
}

/// "The text ends with" the value.
#[verus_spec(r =>
    ensures
        r == formal::ends(s@, v@),
)]
pub(crate) fn ends(s: &[char], v: &[char]) -> bool {
    if v.len() > s.len() {
        return false;
    }
    let at = s.len() - v.len();
    proof! {
        let rest = s@.skip(at as int);
        assert(rest.take(v@.len() as int) =~= rest);
    }
    starts_at(s, at, v)
}

/// "Or contains the value."
#[verus_spec(r =>
    ensures
        r == formal::contains(s@, v@),
)]
pub(crate) fn contains(s: &[char], v: &[char]) -> bool {
    if v.len() > s.len() {
        return false;
    }
    let last = s.len() - v.len();
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            last == s@.len() - v@.len(),
            at <= last + 1,
            forall|k: int| 0 <= k < at ==> !starts(#[trigger] s@.skip(k), v@),
        decreases last + 1 - at,
    ))]
    while at <= last {
        if starts_at(s, at, v) {
            return true;
        }
        if at == last {
            return false;
        }
        at += 1;
    }
    false
}

/// A part of a pattern.
#[verus_verify]
pub(crate) enum Piece {
    /// "Any run."
    Run,
    /// "One character."
    One,
    /// These characters.
    Is(Vec<char>),
}

verus! {

/// What it is to the definition.
pub open(crate) spec fn piece_of(of: Piece) -> formal::Piece {
    match of {
        Piece::Run => formal::Piece::Run,
        Piece::One => formal::Piece::One,
        Piece::Is(c) => formal::Piece::Is(c@),
    }
}

/// Several of them.
pub open(crate) spec fn pieces_of(of: Seq<Piece>) -> Seq<formal::Piece> {
    of.map_values(|p: Piece| piece_of(p))
}

/// With one more.
proof fn lemma_piece_more(all: Seq<Piece>, last: Piece, rest: Seq<formal::Piece>)
    ensures
        pieces_of(all.push(last)) + rest == pieces_of(all) + (seq![piece_of(last)] + rest),
{
    assert(pieces_of(all.push(last)) =~= pieces_of(all).push(piece_of(last)));
    assert(pieces_of(all).push(piece_of(last)) + rest =~= pieces_of(all) + (seq![piece_of(last)]
        + rest));
}

} // verus!

/// The characters that are wildcards: for any run, and for one character.
#[verus_spec(r =>
    ensures
        r == wild(w),
)]
fn wildcards(w: Wildcards) -> (char, Option<char>) {
    match w {
        Wildcards::StarMark => ('*', Some('?')),
        Wildcards::Star => ('*', None),
        Wildcards::Sql => ('%', Some('_')),
    }
}

/// Whether a character is the wildcard for one.
#[verus_spec(r =>
    ensures
        r == (Some(c) == single),
)]
fn is_single(c: char, single: Option<char>) -> bool {
    match single {
        Some(one) => c == one,
        None => false,
    }
}

/// One character of a pattern that stands for itself.
#[verus_spec(r =>
    ensures
        r is Some == (case is Exact || case is Ascii),
        r matches Some(p) ==> piece_of(p) == formal::Piece::Is(fold(case, seq![c])),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn itself(case: Case, c: char) -> Option<Piece> {
    let mut only: Vec<char> = Vec::new();
    only.push(c);
    proof! { assert(only@ =~= seq![c]); }
    match folded(case, only.as_slice()) {
        Some(c) => Some(Piece::Is(c)),
        None => None,
    }
}

/// The parts of a pattern; `None` where its letter case takes Unicode's
/// tables.
#[verus_spec(r =>
    ensures
        case is Exact || case is Ascii ==> r is Some,
        r matches Some(all) ==> pieces_of(all@) == formal::pieces(p@, w, case),
)]
pub(crate) fn pieces(p: &[char], w: Wildcards, case: Case) -> Option<Vec<Piece>> {
    let (run, single) = wildcards(w);
    let mut all: Vec<Piece> = Vec::with_capacity(p.len());
    let mut at: usize = 0;
    proof! {
        assert(p@.skip(0) =~= p@);
        assert(pieces_of(all@) + formal::pieces(p@, w, case) =~= formal::pieces(p@, w, case));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= p@.len(),
            (run, single) == wild(w),
            pieces_of(all@) + formal::pieces(p@.skip(at as int), w, case) == formal::pieces(
                p@, w, case),
        decreases p@.len() - at,
    ))]
    while at < p.len() {
        let c = p[at];
        proof_decl! {
            let ghost rest = p@.skip(at as int);
            let ghost was = all@;
        }
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= p@.skip(at + 1));
        }
        if c == '\\' && at + 1 < p.len() {
            let next = p[at + 1];
            proof! {
                assert(rest[1] == next);
                assert(rest.skip(2) =~= p@.skip(at + 2));
            }
            if next == '\\' || next == run || is_single(next, single) {
                let piece = itself(case, next)?;
                proof! {
                    lemma_piece_more(was, piece, formal::pieces(p@.skip(at + 2), w, case));
                }
                all.push(piece);
                at += 2;
                continue;
            }
        }
        let piece = if c == run {
            Piece::Run
        } else if is_single(c, single) {
            Piece::One
        } else {
            itself(case, c)?
        };
        proof! { lemma_piece_more(was, piece, formal::pieces(p@.skip(at + 1), w, case)); }
        all.push(piece);
        at += 1;
    }
    proof! {
        assert(formal::pieces(p@.skip(at as int), w, case) =~= Seq::empty());
        assert(pieces_of(all@) + Seq::empty() =~= pieces_of(all@));
    }
    Some(all)
}

verus! {

/// Whether the rest of a text from each place on matches some parts.
pub open(crate) spec fn answers(row: Seq<bool>, s: Seq<char>, p: Seq<formal::Piece>) -> bool {
    &&& row.len() == s.len() + 1
    &&& forall|j: int| 0 <= j <= s.len() ==> #[trigger] row[j] == glob(s.skip(j), p)
}

/// What one part more in front asks at a place.
proof fn lemma_glob(s: Seq<char>, j: int, p: Seq<formal::Piece>)
    requires
        0 <= j <= s.len(),
        p.len() > 0,
    ensures
        glob(s.skip(j), p) == match p[0] {
            formal::Piece::Run => glob(s.skip(j), p.skip(1)) || (j < s.len() && glob(
                s.skip(j + 1),
                p,
            )),
            formal::Piece::One => j < s.len() && glob(s.skip(j + 1), p.skip(1)),
            formal::Piece::Is(c) => starts(s.skip(j), c) && glob(s.skip(j + c.len()), p.skip(1)),
        },
{
    if j < s.len() {
        assert(s.skip(j).skip(1) =~= s.skip(j + 1));
    }
    if let formal::Piece::Is(c) = p[0] {
        if starts(s.skip(j), c) {
            assert(s.skip(j).skip(c.len() as int) =~= s.skip(j + c.len()));
        }
    }
}

} // verus!

/// A list of as many `false`.
#[verus_spec(r =>
    ensures
        r@.len() == n,
        forall|k: int| 0 <= k < n ==> !#[trigger] r@[k],
)]
fn blank(n: usize) -> Vec<bool> {
    let mut all: Vec<bool> = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@.len() <= n,
            forall|k: int| 0 <= k < all@.len() ==> !#[trigger] all@[k],
        decreases n - all@.len(),
    ))]
    while all.len() < n {
        all.push(false);
    }
    all
}

/// The answers with the part at `i` in front, from those without it.
#[verus_spec(r =>
    requires
        i < p@.len(),
        answers(after@, s@, pieces_of(p@).skip(i + 1)),
    ensures
        answers(r@, s@, pieces_of(p@).skip(i as int)),
)]
fn before(s: &[char], p: &Vec<Piece>, i: usize, after: &Vec<bool>) -> Vec<bool> {
    proof_decl! { let ghost parts = pieces_of(p@).skip(i as int); }
    proof! {
        assert(parts.skip(1) =~= pieces_of(p@).skip(i + 1));
        assert(parts[0] == piece_of(p@[i as int]));
    }
    let size = s.len();
    let mut row = blank(after.len());
    let mut at: usize = after.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            size == s@.len(),
            at <= row@.len() == s@.len() + 1,
            i < p@.len(),
                answers(after@, s@, parts.skip(1)),
            parts.len() > 0,
            parts[0] == piece_of(p@[i as int]),
            forall|k: int| at <= k <= s@.len() ==> #[trigger] row@[k] == glob(s@.skip(k), parts),
        decreases at,
    ))]
    while at > 0 {
        at -= 1;
        proof! { lemma_glob(s@, at as int, parts); }
        let here = match &p[i] {
            Piece::Run => after[at] || (at < s.len() && row[at + 1]),
            Piece::One => at < s.len() && after[at + 1],
            Piece::Is(c) => {
                let many = c.len();
                many <= size - at && starts_at(s, at, c.as_slice()) && after[at + many]
            }
        };
        row.set(at, here);
    }
    row
}

/// "The whole text matches the pattern." The time it takes is the text's
/// length times the pattern's, whatever the wildcards are.
#[verus_spec(r =>
    ensures
        r == glob(s@, pieces_of(p@)),
)]
pub(crate) fn matches(s: &[char], p: &Vec<Piece>) -> bool {
    let mut row = blank(s.len());
    row.push(true);
    let mut i: usize = p.len();
    proof! {
        assert forall|j: int| 0 <= j <= s@.len() implies #[trigger] row@[j] == glob(
            s@.skip(j), pieces_of(p@).skip(p@.len() as int)) by {
            assert(s@.skip(j).len() == s@.len() - j);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= p@.len(),
                answers(row@, s@, pieces_of(p@).skip(i as int)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        row = before(s, p, i, &row);
    }
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(pieces_of(p@).skip(0) =~= pieces_of(p@));
    }
    row[0]
}
