//! What a glob of Falco finds: `fnmatch` of the GNU C library, in the C locale
//! and without flags (`glob`) or with `FNM_CASEFOLD` (`iglob`), and what is under
//! a path of `pmatch`. Definitions alone: they name nothing that the lowering
//! writes.
//!
//! In the C locale a character is a byte, so `?` and a bracket take one byte of
//! an `é`, which has two.
use opentide_semantics::pattern::{Named, among};
use opentide_semantics::perl::posix_named;
use opentide_semantics::text::{ascii_lower, split};
use opentide_semantics::value::Text;
use vstd::prelude::*;
use vstd::utf8::encode_utf8;

verus! {

/// What a bracket lists.
pub ghost enum Member {
    /// From one character to another, each of one byte.
    Range(char, char),
    /// A class, such as `[:alpha:]`.
    Class(Named),
    /// What is not read here: a character of more than one byte, a range that
    /// goes down, an unknown class, an element of a collation (`[.a.]`), or
    /// another `[` that may start one. Where it stands in a bracket that does not
    /// end, that bracket is not read either.
    Beyond,
}

/// A part of a glob.
pub ghost enum Part {
    /// A character as itself.
    Is(char),
    /// `*`: any bytes.
    Run,
    /// `?`: one byte.
    One,
    /// `[...]`: one byte, of the members or, negated, of none of them.
    Of(bool, Seq<Member>),
    /// The `[` of a bracket that stops behind the `-` of a range: a `[` that is a
    /// character only where the members before that range have it.
    Dangling(Seq<Member>),
}

/// What is read behind a `[`.
pub ghost enum Bracket {
    /// It does not end, so that the `[` is a character.
    Open,
    /// The members, and the text behind the `]`.
    Ends(Seq<Member>, Text),
    /// It does not end, and the C library does not take its `[` as a character:
    /// the text stops right behind the `-` of a range (`[0-`). It compares the
    /// members as it reads them, so one of these that is the byte ends the
    /// reading before the `-`, and the `[` is a character after all (`[[a-`).
    Never(Seq<Member>),
}

/// Where the first `:]` of a text is.
pub open spec fn class_end(p: Text) -> Option<nat>
    decreases p.len(),
{
    if p.len() < 2 {
        None
    } else if p[0] == ':' && p[1] == ']' {
        Some(0)
    } else {
        match class_end(p.skip(1)) {
            Some(n) => Some(n + 1),
            None => None,
        }
    }
}

/// The class of a name; `word` is none of the C library's.
pub open spec fn class_named(name: Text) -> Member {
    match posix_named(name) {
        Some(of) if name != "word"@ => Member::Class(of),
        _ => Member::Beyond,
    }
}

/// With one member more before the others.
pub open spec fn and(one: Member, behind: Bracket) -> Bracket {
    match behind {
        Bracket::Open => if one is Beyond {
            Bracket::Never(Seq::empty())
        } else {
            Bracket::Open
        },
        Bracket::Never(more) => Bracket::Never(seq![one] + more),
        Bracket::Ends(more, rest) => Bracket::Ends(seq![one] + more, rest),
    }
}

/// From one character to another, where that is said here.
pub open spec fn range(low: char, high: char) -> Member {
    if low <= high && high <= '\u{7f}' {
        Member::Range(low, high)
    } else {
        Member::Beyond
    }
}

/// What is read in a bracket of a text, behind its `[` or its `[!`. A `]` at its
/// very start is a member.
pub open spec fn members(p: Text, first: bool) -> Bracket
    decreases p.len(), 0nat,
{
    if p.len() == 0 {
        Bracket::Open
    } else if p[0] == ']' && !first {
        Bracket::Ends(Seq::empty(), p.skip(1))
    } else if p[0] == '[' && p.len() > 1 && p[1] == ':' && class_end(p.skip(2)) is Some {
        let n = class_end(p.skip(2))->0;
        if n + 4 <= p.len() {
            and(class_named(p.subrange(2, 2 + n as int)), members(p.skip(4 + n as int), false))
        } else {
            Bracket::Open
        }
    } else if p[0] == '[' && p.len() > 1 && (p[1] == ':' || p[1] == '.' || p[1] == '=') {
        and(Member::Beyond, members(p.skip(1), false))
    } else if p[0] == '\\' {
        if p.len() < 2 {
            Bracket::Open
        } else {
            ranged(p[1], p.skip(2))
        }
    } else {
        ranged(p[0], p.skip(1))
    }
}

/// The same behind a character, which may start a range. A `-` before the end of
/// the bracket is a character.
pub open spec fn ranged(low: char, p: Text) -> Bracket
    decreases p.len(), 1nat,
{
    if p.len() == 1 && p[0] == '-' {
        and(range(low, low), Bracket::Never(Seq::empty()))
    } else if p.len() < 2 || p[0] != '-' || p[1] == ']' {
        and(range(low, low), members(p, false))
    } else if p[1] == '\\' {
        if p.len() < 3 {
            Bracket::Open
        } else {
            and(range(low, p[2]), members(p.skip(3), false))
        }
    } else if p[1] == '[' {
        and(Member::Beyond, members(p.skip(2), false))
    } else {
        and(range(low, p[1]), members(p.skip(2), false))
    }
}

/// The parts of a glob; `None` for one with a `\` at its very end, which finds
/// nothing.
pub open spec fn parts(p: Text) -> Option<Seq<Part>>
    decreases p.len(),
{
    if p.len() == 0 {
        Some(Seq::empty())
    } else if p[0] == '*' {
        before(Part::Run, parts(p.skip(1)))
    } else if p[0] == '?' {
        before(Part::One, parts(p.skip(1)))
    } else if p[0] == '\\' {
        if p.len() < 2 {
            None
        } else {
            before(Part::Is(p[1]), parts(p.skip(2)))
        }
    } else if p[0] == '[' {
        let negated = p.len() > 1 && (p[1] == '!' || p[1] == '^');
        let inside = p.skip(
            if negated {
                2
            } else {
                1
            },
        );
        match members(inside, true) {
            // `members` leaves less of a text than it is given.
            Bracket::Ends(of, rest) if rest.len() < p.len() => before(
                Part::Of(negated, of),
                parts(rest),
            ),
            Bracket::Never(of) => before(Part::Dangling(of), parts(p.skip(1))),
            _ => before(Part::Is('['), parts(p.skip(1))),
        }
    } else {
        before(Part::Is(p[0]), parts(p.skip(1)))
    }
}

/// With one part more before the others.
pub open spec fn before(one: Part, behind: Option<Seq<Part>>) -> Option<Seq<Part>> {
    match behind {
        Some(more) => Some(seq![one] + more),
        None => None,
    }
}

/// A byte as a character, in lower case where letters count in either.
pub open spec fn folded(b: u8, folds: bool) -> char {
    if folds {
        ascii_lower(b as char)
    } else {
        b as char
    }
}

/// Whether a member has a byte. Where letters count in either case, the ends of
/// a range and the byte are read in lower case, and a class is asked of the byte
/// as it is: `iglob "[[:upper:]]"` does not find `a`.
pub open spec fn has(of: Member, b: u8, folds: bool) -> bool {
    match of {
        Member::Range(low, high) => if folds {
            ascii_lower(low) <= folded(b, true) <= ascii_lower(high)
        } else {
            low <= b as char <= high
        },
        Member::Class(of) => b < 0x80 && among(of, b as char),
        Member::Beyond => false,
    }
}

/// Whether one of some members has a byte.
pub open spec fn some_has(of: Seq<Member>, b: u8, folds: bool) -> bool {
    exists|i: int| 0 <= i < of.len() && has(#[trigger] of[i], b, folds)
}

/// Whether the parts of a glob are the whole of some bytes.
pub open spec fn finds(of: Seq<Part>, b: Seq<u8>, folds: bool) -> bool
    decreases of.len(),
{
    if of.len() == 0 {
        b.len() == 0
    } else {
        match of[0] {
            Part::Is(c) => {
                let own = encode_utf8(seq![c]);
                &&& own.len() <= b.len()
                &&& forall|i: int|
                    0 <= i < own.len() ==> folded(#[trigger] own[i], folds) == folded(b[i], folds)
                &&& finds(of.skip(1), b.skip(own.len() as int), folds)
            },
            Part::Run => exists|n: int|
                0 <= n <= b.len() && finds(of.skip(1), #[trigger] b.skip(n), folds),
            Part::One => b.len() > 0 && finds(of.skip(1), b.skip(1), folds),
            Part::Of(negated, members) => {
                &&& b.len() > 0
                &&& some_has(members, b[0], folds) != negated
                &&& finds(of.skip(1), b.skip(1), folds)
            },
            Part::Dangling(members) => {
                &&& b.len() > 0
                &&& b[0] == 0x5b
                &&& some_has(members, b[0], folds)
                &&& finds(of.skip(1), b.skip(1), folds)
            },
        }
    }
}

/// Whether a glob finds a text: `fnmatch(glob, text, 0)`, and with `folds`
/// `fnmatch(glob, text, FNM_CASEFOLD)`. That it is what the C library does is
/// said only of a glob without [`Member::Beyond`] in its brackets, also in those
/// of [`Part::Dangling`]: what such a member has is not said here.
pub open spec fn fnmatch(glob: Text, s: Text, folds: bool) -> bool {
    parts(glob) matches Some(of) && finds(of, encode_utf8(s), folds)
}

/// Whether a text has a glob character, without which a component of a path is
/// compared as it is.
pub open spec fn is_globbed(of: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i] == '*' || of[i] == '?' || of[i] == '[')
}

/// The components of a path: what stands between its slashes, without the empty
/// ones.
pub open spec fn components(path: Text) -> Seq<Text> {
    split(path, seq!['/']).filter(|of: Text| of.len() > 0)
}

/// Whether a path is under another, or is it (`pmatch`): the components of the
/// one are the first ones of the other.
pub open spec fn is_under(prefix: Text, path: Text) -> bool {
    let (own, all) = (components(prefix), components(path));
    &&& own.len() <= all.len()
    &&& forall|i: int|
        0 <= i < own.len() ==> if is_globbed(#[trigger] own[i]) {
            fnmatch(own[i], all[i], false)
        } else {
            own[i] == all[i]
        }
}

} // verus!
