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

/// The places from which the rest of a text matches the last parts of a
/// pattern.
#[verus_verify]
enum Places {
    /// Every one up to this.
    Upto(usize),
    /// These.
    At(Vec<usize>),
}

verus! {

/// Whether a place is one of them.
spec fn has(of: Places, j: int) -> bool {
    match of {
        Places::Upto(m) => 0 <= j <= m,
        Places::At(all) => among(all@, j),
    }
}

/// Whether a place is in a list.
spec fn among(all: Seq<usize>, j: int) -> bool {
    exists|k: int| 0 <= k < all.len() && #[trigger] all[k] == j
}

/// A list with one more place in it.
proof fn lemma_one_more(all: Seq<usize>, x: usize)
    ensures
        forall|j: int| #[trigger] among(all.push(x), j) == (among(all, j) || j == x),
{
    let more = all.push(x);
    assert forall|j: int| #[trigger] among(more, j) == (among(all, j) || j == x) by {
        if among(all, j) {
            let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == j;
            assert(more[k] == j);
        }
        if j == x {
            assert(more[all.len() as int] == j);
        }
        if among(more, j) {
            let k = choose|k: int| 0 <= k < more.len() && #[trigger] more[k] == j;
            assert(k < all.len() ==> all[k] == j);
        }
    }
}

/// Whether they are those from which a text matches some parts.
spec fn answers(of: Places, s: Seq<char>, p: Seq<formal::Piece>) -> bool {
    &&& forall|j: int| #[trigger] has(of, j) ==> 0 <= j <= s.len()
    &&& forall|j: int| 0 <= j <= s.len() ==> has(of, j) == #[trigger] glob(s.skip(j), p)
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

/// A run matches from a place when the parts behind it do from there or later.
proof fn lemma_run(s: Seq<char>, j: int, p: Seq<formal::Piece>)
    requires
        0 <= j <= s.len(),
        p.len() > 0,
        p[0] is Run,
    ensures
        glob(s.skip(j), p) == exists|k: int|
            j <= k <= s.len() && #[trigger] glob(s.skip(k), p.skip(1)),
    decreases s.len() - j,
{
    lemma_glob(s, j, p);
    if j < s.len() {
        lemma_run(s, j + 1, p);
    }
}

} // verus!

/// The last of some places.
#[verus_spec(r =>
    ensures
        r is None == (of@.len() == 0),
        r matches Some(most) ==> (exists|k: int| 0 <= k < of@.len() && #[trigger] of@[k] == most)
            && forall|k: int| 0 <= k < of@.len() ==> #[trigger] of@[k] <= most,
)]
fn last_of(of: &Vec<usize>) -> Option<usize> {
    if of.is_empty() {
        return None;
    }
    let mut most: usize = of[0];
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= of@.len(),
            exists|k: int| 0 <= k < of@.len() && #[trigger] of@[k] == most,
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] <= most,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] > most {
            most = of[i];
        }
        i += 1;
    }
    Some(most)
}

/// The places with a run in front.
#[verus_spec(r =>
    with
        Ghost(s): Ghost<Seq<char>>,
        Ghost(p): Ghost<Seq<formal::Piece>>,
    requires
        p.len() > 0,
        p[0] is Run,
        answers(after, s, p.skip(1)),
    ensures
        answers(r, s, p),
)]
fn with_run(after: Places) -> Places {
    proof_decl! { let ghost was = after; }
    let r = match after {
        Places::Upto(m) => Places::Upto(m),
        Places::At(all) => match last_of(&all) {
            Some(most) => Places::Upto(most),
            None => Places::At(all),
        },
    };
    proof! {
        assert forall|j: int| #[trigger] has(r, j) implies 0 <= j <= s.len() by {
            if let Places::Upto(m) = r {
                assert(has(was, m as int));
            }
        }
        assert forall|j: int| 0 <= j <= s.len() implies has(r, j) == #[trigger] glob(s.skip(j), p) by {
            lemma_run(s, j, p);
            if let Places::Upto(m) = r {
                assert(has(was, m as int));
                assert(glob(s.skip(m as int), p.skip(1)));
            }
            assert forall|k: int| j <= k <= s.len() && #[trigger] glob(s.skip(k), p.skip(1)) implies has(r, j) by {
                assert(has(was, k));
            }
        }
    }
    r
}

/// The places with one more character in front.
#[verus_spec(r =>
    with
        Ghost(s): Ghost<Seq<char>>,
        Ghost(p): Ghost<Seq<formal::Piece>>,
    requires
        p.len() > 0,
        p[0] is One,
        answers(*after, s, p.skip(1)),
    ensures
        answers(r, s, p),
)]
fn with_one(after: &Places) -> Places {
    let r = match after {
        Places::Upto(0) => Places::At(Vec::new()),
        Places::Upto(m) => Places::Upto(*m - 1),
        Places::At(all) => {
            let mut out: Vec<usize> = Vec::new();
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    forall|j: int| #[trigger] among(out@, j) ==> 0 <= j && among(all@, j + 1),
                    forall|k: int| 0 <= k < i && #[trigger] all@[k] > 0 ==> among(out@, all@[k] - 1),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                if all[i] > 0 {
                    let x = all[i] - 1;
                    proof! {
                        lemma_one_more(out@, x);
                        assert(all@[i as int] == x + 1);
                        assert(among(all@, x + 1));
                    }
                    out.push(x);
                }
                i += 1;
            }
            Places::At(out)
        }
    };
    proof! {
        assert forall|j: int| 0 <= j implies #[trigger] has(r, j) == has(*after, j + 1) by {
            if let Places::At(all) = after {
                if among(all@, j + 1) {
                    let k = choose|k: int| 0 <= k < all@.len() && #[trigger] all@[k] == j + 1;
                    assert(all@[k] > 0);
                }
            }
        }
        assert forall|j: int| #[trigger] has(r, j) implies 0 <= j <= s.len() by {
            assert(has(*after, j + 1));
        }
        assert forall|j: int| 0 <= j <= s.len() implies has(r, j) == #[trigger] glob(s.skip(j), p) by {
            lemma_glob(s, j, p);
            assert(has(r, j) == has(*after, j + 1));
        }
    }
    r
}

/// The places with a text in front.
#[verus_spec(r =>
    with
        Ghost(p): Ghost<Seq<formal::Piece>>,
    requires
        p.len() > 0,
        p[0] == formal::Piece::Is(c@),
        answers(*after, s@, p.skip(1)),
    ensures
        answers(r, s@, p),
)]
fn with_text(s: &[char], c: &[char], after: &Places) -> Places {
    let mut out: Vec<usize> = Vec::new();
    let many = c.len();
    match after {
        Places::Upto(m) => {
            proof! { assert(has(*after, *m as int)); }
            let mut at: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    many == c@.len(),
                    *m <= s@.len(),
                    at == 0 || at + many <= *m + 1,
                    forall|j: int| #[trigger] among(out@, j) ==> 0 <= j && j + many <= *m && starts(
                        s@.skip(j), c@),
                    forall|j: int| 0 <= j < at && #[trigger] starts(s@.skip(j), c@) ==> among(out@, j),
                ensures
                    forall|j: int| 0 <= j && j + many <= *m && #[trigger] starts(s@.skip(j), c@) ==> among(out@, j),
                decreases *m + 1 - at,
            ))]
            while many <= *m && at <= *m - many {
                if starts_at(s, at, c) {
                    proof! { lemma_one_more(out@, at); }
                    out.push(at);
                }
                if at == *m - many {
                    break;
                }
                at += 1;
            }
        }
        Places::At(all) => {
            proof! {
                assert forall|j: int| #[trigger] among(all@, j) implies 0 <= j <= s@.len() by {
                    assert(has(*after, j));
                }
            }
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    many == c@.len(),
                    forall|j: int| #[trigger] among(all@, j) ==> 0 <= j <= s@.len(),
                    forall|j: int| #[trigger] among(out@, j) ==> 0 <= j && among(all@, j + many)
                        && starts(s@.skip(j), c@),
                    forall|k: int| 0 <= k < i && #[trigger] all@[k] >= many && starts(
                        s@.skip(all@[k] - many), c@) ==> among(out@, all@[k] - many),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                proof! { assert(among(all@, all@[i as int] as int)); }
                if all[i] >= many && starts_at(s, all[i] - many, c) {
                    let x = all[i] - many;
                    proof! {
                        lemma_one_more(out@, x);
                        assert(among(all@, x + many));
                    }
                    out.push(x);
                }
                i += 1;
            }
        }
    }
    let r = Places::At(out);
    proof! {
        assert forall|j: int| #[trigger] has(r, j) implies 0 <= j && has(*after, j + many) by {}
        assert forall|j: int| #[trigger] has(r, j) implies 0 <= j <= s@.len() by {
            assert(has(*after, j + many));
        }
        assert forall|j: int| 0 <= j <= s@.len() implies has(r, j) == #[trigger] glob(s@.skip(j), p) by {
            lemma_glob(s@, j, p);
            if has(r, j) {
                assert(has(*after, j + many));
            }
            if starts(s@.skip(j), c@) && has(*after, j + many) {
                if let Places::At(all) = after {
                    let k = choose|k: int| 0 <= k < all@.len() && #[trigger] all@[k] == j + many;
                    assert(all@[k] >= many);
                }
                assert(has(r, j));
            }
        }
    }
    r
}

/// The places with the part at `i` in front, from those without it.
#[verus_spec(r =>
    requires
        i < p@.len(),
        answers(after, s@, pieces_of(p@).skip(i + 1)),
    ensures
        answers(r, s@, pieces_of(p@).skip(i as int)),
)]
fn before(s: &[char], p: &Vec<Piece>, i: usize, after: Places) -> Places {
    proof_decl! { let ghost parts = pieces_of(p@).skip(i as int); }
    proof! {
        assert(parts.skip(1) =~= pieces_of(p@).skip(i + 1));
        assert(parts[0] == piece_of(p@[i as int]));
    }
    match &p[i] {
        Piece::Run => {
            proof_with! { Ghost(s@), Ghost(parts) }
            let r = with_run(after);
            r
        }
        Piece::One => {
            proof_with! { Ghost(s@), Ghost(parts) }
            let r = with_one(&after);
            r
        }
        Piece::Is(only) => {
            proof_with! { Ghost(parts) }
            let r = with_text(s, only.as_slice(), &after);
            r
        }
    }
}

/// "The whole text matches the pattern." The time it takes is at most the
/// text's length times the pattern's, whatever the wildcards are; a part that
/// stands at few places takes no more than those.
#[verus_spec(r =>
    ensures
        r == glob(s@, pieces_of(p@)),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
pub(crate) fn matches(s: &[char], p: &Vec<Piece>) -> bool {
    let mut all: Vec<usize> = Vec::new();
    all.push(s.len());
    proof! { assert(all@ =~= Seq::empty().push(s.len())); }
    let mut places = Places::At(all);
    let mut i: usize = p.len();
    proof! {
        lemma_one_more(Seq::empty(), s.len());
        assert forall|j: int| 0 <= j <= s@.len() implies has(places, j) == #[trigger] glob(
            s@.skip(j), pieces_of(p@).skip(p@.len() as int)) by {
            assert(s@.skip(j).len() == s@.len() - j);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= p@.len(),
            answers(places, s@, pieces_of(p@).skip(i as int)),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        places = before(s, p, i, places);
    }
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(pieces_of(p@).skip(0) =~= pieces_of(p@));
    }
    match &places {
        Places::Upto(_) => true,
        Places::At(all) => holds_start(all),
    }
}

/// Whether the start is one of some places.
#[verus_spec(r =>
    ensures
        r == among(of@, 0),
)]
fn holds_start(of: &Vec<usize>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != 0,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == 0 {
            return true;
        }
        i += 1;
    }
    false
}
