//! How the six dialects of regular expressions that descend from Perl's are
//! read (specs/mir.md, "Regular expressions", "What is read"): their
//! characters, classes and items. `groups.rs` reads what is made of those.
//!
//! Each function does what the one with its name does in the definition: it
//! takes the place it reads from and gives the one behind what it read, or
//! `None` for a pattern that is not read.

#![cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::many_single_char_names,
        reason = "a pattern `p`, a dialect `d`, flags `f` and places `i`, `j`, `k`, as the definition has them"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::among;
use opentide_semantics::pattern::{Chars, Edge, How, Named, Part, Place};
use opentide_semantics::perl::Flags;
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl::{self as formal, Quoted, most_passes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Case, Dialect};

use crate::compared::same_text;
use crate::tree::is_among;

/// The longest pattern that is read.
#[verus_verify]
pub(crate) const LONGEST: usize = 0x1_0000;

verus! {

/// Whether a place is one of a pattern that is read, or just behind it.
pub(crate) open(crate) spec fn fits(p: Quoted, i: nat) -> bool {
    p.len() <= 0x1_0000 && i <= p.len() + 16
}

/// Whether what is read from a place ends behind it.
pub(crate) open(crate) spec fn is_on(p: Quoted, i: nat, j: nat) -> bool {
    i < j <= p.len()
}

/// A count of passes that is told apart from others up to one past the most.
pub(crate) open(crate) spec fn capped(n: nat) -> nat {
    if n > most_passes() {
        most_passes() + 1
    } else {
        n
    }
}

/// The same of one that may not be.
pub(crate) open(crate) spec fn capped_if(n: Option<nat>) -> Option<nat> {
    match n {
        Some(n) => Some(capped(n)),
        None => None,
    }
}

} // verus!

/// The character at a place, `None` at the end and where it is quoted.
#[verus_spec(r =>
    ensures
        r == formal::at(p@, i as nat),
        r is Some ==> i < p@.len(),
)]
pub(crate) fn at(p: &[(char, bool)], i: usize) -> Option<char> {
    if i < p.len() && !p[i].1 {
        Some(p[i].0)
    } else {
        None
    }
}

/// Whether this character stands at a place.
#[verus_spec(r =>
    ensures
        r == (formal::at(p@, i as nat) == Some(c)),
        r ==> i < p@.len(),
)]
pub(crate) fn stands(p: &[(char, bool)], i: usize, c: char) -> bool {
    i < p.len() && !p[i].1 && p[i].0 == c
}

/// Whether the dialect has look-around, `(?>…)` and references.
#[verus_spec(r =>
    ensures
        r == formal::is_backtracking(d),
)]
pub(crate) fn is_backtracking(d: Dialect) -> bool {
    matches!(d, Dialect::Pcre | Dialect::Java | Dialect::Oniguruma)
}

/// The characters of a pattern, each with whether `\Q…\E` quotes it.
#[verus_spec(r =>
    requires
        p@.len() <= 0x1_0000,
    ensures
        match r {
            Some(q) => formal::unquoted(d, p@, false) == Some(q@) && q@.len() <= p@.len(),
            None => formal::unquoted(d, p@, false) is None,
        },
)]
pub(crate) fn unquoted(d: Dialect, p: &[char]) -> Option<Vec<(char, bool)>> {
    let may_quote = matches!(
        d,
        Dialect::Re2 | Dialect::Kusto | Dialect::Pcre | Dialect::Java
    );
    let mut out: Vec<(char, bool)> = Vec::new();
    let mut quoted = false;
    let mut i: usize = 0;
    proof_decl! { let ghost all = formal::unquoted(d, p@, false); }
    proof! { assert(p@.skip(0) =~= p@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p@.len() <= 0x1_0000,
            i <= p@.len(),
            out@.len() <= i,
            may_quote == (d is Re2 || d is Kusto || d is Pcre || d is Java),
            all == formal::unquoted(d, p@, false),
            all == match formal::unquoted(d, p@.skip(i as int), quoted) {
                Some(rest) => Some(out@ + rest),
                None => None,
            },
        decreases p@.len() - i,
    ))]
    while i < p.len() {
        proof_decl! {
            let ghost rest = p@.skip(i as int);
            let ghost was = out@;
        }
        proof! {
            assert(rest[0] == p@[i as int]);
            assert(rest.skip(1) =~= p@.skip(i + 1));
            if rest.len() > 1 {
                assert(rest[1] == p@[i + 1]);
                assert(rest.skip(2) =~= p@.skip(i + 2));
            }
        }
        if may_quote && p.len() - i > 1 && p[i] == '\\' {
            let next = p[i + 1];
            if next == (if quoted { 'E' } else { 'Q' }) {
                quoted = !quoted;
                i += 2;
                proof! {
                    assert forall|b: Quoted| was + (Seq::empty() + b) =~= #[trigger] (was + b) by {}
                }
                continue;
            }
            if !quoted {
                if next == 'E' {
                    return None;
                }
                out.push((p[i], false));
                out.push((next, false));
                i += 2;
                proof! {
                    let now = seq![(rest[0], false), (rest[1], false)];
                    assert(out@ =~= was + now);
                    assert forall|b: Quoted| was + (now + b) =~= #[trigger] (out@ + b) by {}
                }
                continue;
            }
        }
        out.push((p[i], quoted));
        i += 1;
        proof! {
            let now = seq![(rest[0], quoted)];
            assert(out@ =~= was + now);
            assert forall|b: Quoted| was + (now + b) =~= #[trigger] (out@ + b) by {}
        }
    }
    proof! { assert(out@ + Seq::<(char, bool)>::empty() =~= out@); }
    Some(out)
}

/// "U+0085, U+200E, U+200F, U+2028 and U+2029."
#[verus_spec(r =>
    ensures
        r == formal::is_doubtful(c),
)]
fn is_doubtful(c: char) -> bool {
    let n = c as u32;
    n == 0x85 || n == 0x200E || n == 0x200F || n == 0x2028 || n == 0x2029
}

/// Behind a comment.
#[verus_spec(r =>
    requires
        i <= p@.len(),
        p@.len() <= 0x1_0000,
    ensures
        match r {
            Some(j) => formal::behind_comment(d, p@, i as nat) == Some(j as nat) && i <= j <= p@.len(),
            None => formal::behind_comment(d, p@, i as nat) is None,
        },
)]
fn behind_comment(d: Dialect, p: &[(char, bool)], i: usize) -> Option<usize> {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= p@.len(),
            formal::behind_comment(d, p@, i as nat) == formal::behind_comment(d, p@, j as nat),
        decreases p@.len() - j,
    ))]
    while j < p.len() && p[j].0 != '\n' {
        if matches!(d, Dialect::Java) && is_among(Named::LineEnd, p[j].0) {
            return None;
        }
        j += 1;
    }
    Some(j)
}

/// Behind what the flag `x` passes over.
#[verus_spec(r =>
    requires
        i <= p@.len(),
        p@.len() <= 0x1_0000,
    ensures
        match r {
            Some(j) => formal::passed(d, p@, i as nat, f) == Some(j as nat) && i <= j <= p@.len(),
            None => formal::passed(d, p@, i as nat, f) is None,
        },
)]
pub(crate) fn passed(d: Dialect, p: &[(char, bool)], i: usize, f: Flags) -> Option<usize> {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= p@.len(),
            p@.len() <= 0x1_0000,
            formal::passed(d, p@, i as nat, f) == formal::passed(d, p@, j as nat, f),
        decreases p@.len() - j,
    ))]
    loop {
        if !f.spaced {
            return Some(j);
        }
        let Some(c) = at(p, j) else {
            return Some(j);
        };
        if is_doubtful(c) {
            return None;
        }
        if c == '#' {
            j = behind_comment(d, p, j + 1)?;
        } else if is_among(Named::SpacePerl, c) {
            j += 1;
        } else {
            return Some(j);
        }
    }
}

/// The flags of a group, and where the `)` or `:` behind them stands.
#[verus_spec(r =>
    requires
        i <= p@.len(),
        p@.len() <= 0x1_0000,
    ensures
        match r {
            Some((g, j)) => formal::flags(d, p@, i as nat, f, true, false) == Some((g, j as nat))
                && i <= j < p@.len(),
            None => formal::flags(d, p@, i as nat, f, true, false) is None,
        },
)]
pub(crate) fn flags(d: Dialect, p: &[(char, bool)], i: usize, f: Flags) -> Option<(Flags, usize)> {
    let mut g = f;
    let mut on = true;
    let mut some = false;
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= p@.len(),
            p@.len() <= 0x1_0000,
            formal::flags(d, p@, i as nat, f, true, false) == formal::flags(d, p@, j as nat, g, on, some),
        decreases p@.len() - j,
    ))]
    loop {
        let c = at(p, j)?;
        if c == ')' || c == ':' {
            return if some { Some((g, j)) } else { None };
        }
        if c == '-' && on {
            on = false;
            some = false;
            j += 1;
            continue;
        }
        if c == 'i' {
            let case = if !on {
                Case::Exact
            } else if matches!(d, Dialect::Java) {
                Case::Ascii
            } else {
                Case::Simple
            };
            g = Flags { case, ..g };
        } else if (c == 's' && !matches!(d, Dialect::Oniguruma))
            || (c == 'm' && matches!(d, Dialect::Oniguruma))
        {
            g = Flags { dot: on, ..g };
        } else if c == 'm' {
            g = Flags { lines: on, ..g };
        } else if c == 'x' && !matches!(d, Dialect::Re2 | Dialect::Kusto) {
            g = Flags { spaced: on, ..g };
        } else if c == 'U' && matches!(d, Dialect::Re2 | Dialect::Kusto | Dialect::Rust) {
            g = Flags { swapped: on, ..g };
        } else {
            return None;
        }
        some = true;
        j += 1;
    }
}

/// Whether a flag, or the `-` before one, may start here.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::starts_flags(p@, i as nat),
        r ==> i + 2 < p@.len(),
)]
pub(crate) fn starts_flags(p: &[(char, bool)], i: usize) -> bool {
    stands(p, i, '(')
        && stands(p, i + 1, '?')
        && match at(p, i + 2) {
            Some(c) => c == 'i' || c == 'm' || c == 's' || c == 'x' || c == 'U' || c == '-',
            None => false,
        }
}

/// A name, and the place behind the `>` that ends it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((name, j)) => formal::name(d, p@, i as nat, Seq::empty()) == Some((name@, j as nat))
                && is_on(p@, i as nat, j as nat),
            None => formal::name(d, p@, i as nat, Seq::empty()) is None,
        },
)]
pub(crate) fn name(d: Dialect, p: &[(char, bool)], i: usize) -> Option<(Vec<char>, usize)> {
    let mut read: Vec<char> = Vec::new();
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            j <= p@.len() || j == i,
            formal::name(d, p@, i as nat, Seq::empty()) == formal::name(d, p@, j as nat, read@),
        decreases p@.len() + 16 - j,
    ))]
    loop {
        let c = at(p, j)?;
        if c == '>' {
            return if read.is_empty() {
                None
            } else {
                Some((read, j + 1))
            };
        }
        if is_among(Named::Alpha, c)
            || (is_among(Named::Digit, c) && !read.is_empty())
            || (c == '_' && !matches!(d, Dialect::Java))
        {
            read.push(c);
            j += 1;
        } else {
            return None;
        }
    }
}

verus! {

/// One character more of what stands between two places.
proof fn lemma_plain(p: Quoted, i: nat, j: nat)
    requires
        i <= j < p.len(),
    ensures
        formal::plain(p, i, j + 1) == formal::plain(p, i, j).push(p[j as int].0),
        formal::plain(p, i, j + 1).drop_last() == formal::plain(p, i, j),
        formal::plain(p, i, j + 1).last() == p[j as int].0,
{
    assert(formal::plain(p, i, j + 1) =~= formal::plain(p, i, j).push(p[j as int].0));
    assert(formal::plain(p, i, j + 1).drop_last() =~= formal::plain(p, i, j));
}

/// Nothing stands between a place and itself.
proof fn lemma_plain_none(p: Quoted, i: nat)
    requires
        i <= p.len(),
    ensures
        formal::plain(p, i, i) == Seq::<char>::empty(),
{
    assert(formal::plain(p, i, i) =~= Seq::empty());
}

} // verus!

/// The number that the digits at a place write, up to one past the most passes,
/// and the place behind them.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r.1 == i + formal::digits_here(p@, i as nat),
        r.1 <= p@.len() || r.1 == i,
        r.1 > i ==> r.0 == capped(digits_value(formal::plain(p@, i as nat, r.1 as nat))),
)]
fn number(p: &[(char, bool)], i: usize) -> (u32, usize) {
    let mut n: u32 = 0;
    let mut j = i;
    proof! { if i <= p@.len() { lemma_plain_none(p@, i as nat); } }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            j <= p@.len() || j == i,
            i + formal::digits_here(p@, i as nat) == j + formal::digits_here(p@, j as nat),
            n <= 1001,
            j <= p@.len() ==> n == capped(digits_value(formal::plain(p@, i as nat, j as nat))),
        decreases p@.len() + 16 - j,
    ))]
    loop {
        match at(p, j) {
            Some(c) if '0' <= c && c <= '9' => {
                proof! { lemma_plain(p@, i as nat, j as nat); }
                n = n * 10 + (c as u32 - 48);
                if n > 1000 {
                    n = 1001;
                }
                j += 1;
            }
            _ => return (n, j),
        }
    }
}

/// The counts in braces, and the place behind them.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((least, most, j)) => formal::counts(p@, i as nat) matches Some((a, b, k)) && k == j
                && least == capped(a) && crate::tree::count_of(most) == capped_if(b)
                && is_on(p@, i as nat, j as nat),
            None => formal::counts(p@, i as nat) is None,
        },
)]
fn counts(p: &[(char, bool)], i: usize) -> Option<(u32, Option<u32>, usize)> {
    if !stands(p, i, '{') {
        return None;
    }
    let (least, first) = number(p, i + 1);
    if first == i + 1 {
        return None;
    }
    if stands(p, first, '}') {
        return Some((least, Some(least), first + 1));
    }
    if !stands(p, first, ',') {
        return None;
    }
    let (most, second) = number(p, first + 1);
    if !stands(p, second, '}') {
        return None;
    }
    if second == first + 1 {
        return Some((least, None, second + 1));
    }
    Some((least, Some(most), second + 1))
}

/// A repetition's counts, whether they stand in braces, and the place behind
/// them; `None` where no repetition starts.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((least, most, counted, j)) => formal::sign(p@, i as nat) matches Some((a, b, c, k))
                && k == j && counted == c && least == capped(a)
                && crate::tree::count_of(most) == capped_if(b) && is_on(p@, i as nat, j as nat),
            None => formal::sign(p@, i as nat) is None,
        },
)]
fn sign(p: &[(char, bool)], i: usize) -> Option<(u32, Option<u32>, bool, usize)> {
    if stands(p, i, '*') {
        Some((0, None, false, i + 1))
    } else if stands(p, i, '+') {
        Some((1, None, false, i + 1))
    } else if stands(p, i, '?') {
        Some((0, Some(1), false, i + 1))
    } else {
        match counts(p, i) {
            Some((least, most, j)) => Some((least, most, true, j)),
            None => None,
        }
    }
}

/// "A `{` […] before a digit, a comma or a space."
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::doubtful_brace(p@, i as nat),
)]
pub(crate) fn doubtful_brace(p: &[(char, bool)], i: usize) -> bool {
    stands(p, i, '{')
        && match at(p, i + 1) {
            Some(c) => ('0' <= c && c <= '9') || c == ',' || c == ' ',
            None => false,
        }
}

/// A repetition behind an item.
#[verus_verify]
pub(crate) struct Sign {
    /// At least so many passes.
    pub least: u32,
    /// At most.
    pub most: Option<u32>,
    /// Which outcome it prefers.
    pub how: How,
}

/// The repetition behind an item, if there is one, and the place behind that.
#[verus_spec(r =>
    requires
        i <= p@.len(),
        p@.len() <= 0x1_0000,
    ensures
        match r {
            Some((sign, j)) => i <= j <= p@.len() && forall|t: opentide_semantics::pattern::Tree|
                #[trigger] formal::repeated(d, p@, i as nat, f, t) == Some(
                    (
                        match sign {
                            Some(x) => opentide_semantics::pattern::Tree::Repeat(
                                Box::new(t),
                                x.least as nat,
                                crate::tree::count_of(x.most),
                                x.how,
                                d is Re2 || d is Kusto || d is Rust,
                            ),
                            None => t,
                        },
                        j as nat,
                    ),
                ),
            None => forall|t: opentide_semantics::pattern::Tree|
                #[trigger] formal::repeated(d, p@, i as nat, f, t) is None,
        },
)]
pub(crate) fn repeated(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
) -> Option<(Option<Sign>, usize)> {
    let i = passed(d, p, i, f)?;
    let Some((least, most, counted, j)) = sign(p, i) else {
        return Some((None, i));
    };
    let lazy = stands(p, j, '?');
    let possessive = stands(p, j, '+') && is_backtracking(d);
    let how = if possessive {
        How::Possessive
    } else if lazy != f.swapped {
        How::Lazy
    } else {
        How::Greedy
    };
    let end = if lazy || possessive { j + 1 } else { j };
    if least > 1000 {
        return None;
    }
    if let Some(most) = most {
        if least > most || most > 1000 {
            return None;
        }
    }
    if matches!(d, Dialect::Oniguruma) && counted && (lazy || possessive) {
        return None;
    }
    let k = passed(d, p, end, f)?;
    if stands(p, k, '*') || stands(p, k, '+') || stands(p, k, '?') || doubtful_brace(p, k) {
        return None;
    }
    Some((Some(Sign { least, most, how }), k))
}

/// A named set, or what is not in it.
#[verus_spec(r =>
    ensures
        r == formal::set(of, negated),
)]
pub(crate) fn set(of: Named, negated: bool) -> Part {
    Part {
        of: Chars::Of(of),
        negated,
        case: Case::Exact,
    }
}

/// "A general category in its short form."
#[verus_spec(r =>
    ensures
        r == formal::is_category(first, second),
)]
fn is_category(first: char, second: Option<char>) -> bool {
    let Some(c) = second else {
        return first == 'L'
            || first == 'M'
            || first == 'N'
            || first == 'P'
            || first == 'S'
            || first == 'Z'
            || first == 'C';
    };
    match first {
        'L' => c == 'u' || c == 'l' || c == 't' || c == 'm' || c == 'o',
        'M' => c == 'n' || c == 'c' || c == 'e',
        'N' => c == 'd' || c == 'l' || c == 'o',
        'P' => c == 'c' || c == 'd' || c == 's' || c == 'e' || c == 'i' || c == 'f' || c == 'o',
        'S' => c == 'm' || c == 'c' || c == 'k' || c == 'o',
        'Z' => c == 's' || c == 'l' || c == 'p',
        'C' => c == 'c' || c == 'f',
        _ => false,
    }
}

/// The property behind `\p` or `\P`, and the place behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((part, j)) => formal::property(d, p@, i as nat, f, negated) == Some((part, j as nat))
                && is_on(p@, i as nat, j as nat),
            None => formal::property(d, p@, i as nat, f, negated) is None,
        },
)]
fn property(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
    negated: bool,
) -> Option<(Part, usize)> {
    if !matches!(f.case, Case::Exact) {
        return None;
    }
    if !stands(p, i, '{') {
        if matches!(d, Dialect::Oniguruma) {
            return None;
        }
        let first = at(p, i)?;
        if !is_category(first, None) {
            return None;
        }
        return Some((set(Named::Category(first, None), negated), i + 1));
    }
    if stands(p, i + 2, '}') {
        let first = at(p, i + 1)?;
        if !is_category(first, None) {
            return None;
        }
        return Some((set(Named::Category(first, None), negated), i + 3));
    }
    let first = at(p, i + 1)?;
    let second = at(p, i + 2)?;
    if !stands(p, i + 3, '}') || !is_category(first, Some(second)) {
        return None;
    }
    Some((set(Named::Category(first, Some(second)), negated), i + 4))
}

/// The set that `\d` and its like stand for in a dialect.
#[verus_spec(r =>
    ensures
        r == formal::letter_set(d, c, f),
)]
fn letter_set(d: Dialect, c: char, f: Flags) -> Option<Named> {
    let rust = matches!(d, Dialect::Rust | Dialect::Kusto);
    let re2 = matches!(d, Dialect::Re2);
    let more = matches!(d, Dialect::Pcre | Dialect::Java);
    match c {
        'd' => Some(if rust {
            Named::UnicodeDigit
        } else {
            Named::Digit
        }),
        'w' => Some(if rust {
            Named::UnicodeWord
        } else if re2 && matches!(f.case, Case::Simple) {
            Named::WordFolded
        } else {
            Named::Word
        }),
        's' => Some(if rust {
            Named::UnicodeSpace
        } else if re2 {
            Named::SpaceRe2
        } else {
            Named::SpacePerl
        }),
        'h' if more => Some(Named::Horizontal),
        'v' if more => Some(Named::Vertical),
        _ => None,
    }
}

/// The small letter of `D`, `W`, `S`, `H` and `V`.
#[verus_spec(r =>
    ensures
        r == formal::small(c),
)]
fn small(c: char) -> Option<char> {
    match c {
        'D' => Some('d'),
        'W' => Some('w'),
        'S' => Some('s'),
        'H' => Some('h'),
        'V' => Some('v'),
        _ => None,
    }
}

/// The set that an escape stands for, `i` behind its `\`: `Some(None)` when it
/// stands for none.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        match r {
            Some(Some((part, j))) => formal::set_escape(d, p@, i as nat, f) == Some(
                Some((part, j as nat)),
            ) && is_on(p@, i as nat, j as nat),
            Some(None) => formal::set_escape(d, p@, i as nat, f) == Some(None::<(Part, nat)>),
            None => formal::set_escape(d, p@, i as nat, f) is None,
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::option_option,
        reason = "`None` is a pattern that is not read, `Some(None)` nothing of the kind here"
    )
)]
pub(crate) fn set_escape(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
) -> Option<Option<(Part, usize)>> {
    let Some(c) = at(p, i) else {
        return Some(None);
    };
    if c == 'p' || c == 'P' {
        return match property(d, p, i + 1, f, c == 'P') {
            Some(found) => Some(Some(found)),
            None => None,
        };
    }
    let (letter, negated) = match small(c) {
        Some(letter) => (letter, true),
        None => (c, false),
    };
    match letter_set(d, letter, f) {
        Some(of) => Some(Some((set(of, negated), i + 1))),
        None => Some(None),
    }
}

/// How many hexadecimal digits stand at a place.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::hex_here(p@, i as nat),
        i + r <= p@.len() || r == 0,
)]
fn hex_here(p: &[(char, bool)], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            j <= p@.len() || j == i,
            i + formal::hex_here(p@, i as nat) == j + formal::hex_here(p@, j as nat),
        decreases p@.len() + 16 - j,
    ))]
    loop {
        match at(p, j) {
            Some(c) if is_among(Named::Xdigit, c) => j += 1,
            _ => return j - i,
        }
    }
}

verus! {

/// How many numbers so many hexadecimal digits write.
spec fn sixteens(k: usize) -> int {
    match k {
        0 => 1,
        1 => 0x10,
        2 => 0x100,
        3 => 0x1000,
        4 => 0x1_0000,
        5 => 0x10_0000,
        6 => 0x100_0000,
        7 => 0x1000_0000,
        _ => 0x1_0000_0000,
    }
}

/// Where so many hexadecimal digits stand, each is one.
proof fn lemma_hex(p: Quoted, i: nat, k: nat)
    requires
        k < formal::hex_here(p, i),
    ensures
        i + k < p.len(),
        among(Named::Xdigit, p[(i + k) as int].0),
    decreases k,
{
    if k > 0 {
        lemma_hex(p, i + 1, (k - 1) as nat);
    }
}

} // verus!

/// The number of a hexadecimal digit.
#[verus_spec(r =>
    requires
        among(Named::Xdigit, c),
    ensures
        r == formal::hex(c),
        r < 16,
)]
fn hex(c: char) -> u32 {
    proof! { reveal(among); }
    if '0' <= c && c <= '9' {
        c as u32 - 48
    } else if 'A' <= c && c <= 'F' {
        c as u32 - 55
    } else {
        c as u32 - 87
    }
}

/// The character with a number, `many` digits from a place on.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        1 <= many <= 8,
    ensures
        r == formal::numbered(p@, i as nat, many as nat),
        r is Some ==> i + many <= p@.len(),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::cast_possible_truncation,
        reason = "it is below 0x11_0000 there"
    )
)]
fn numbered(p: &[(char, bool)], i: usize, many: usize) -> Option<char> {
    if hex_here(p, i) < many {
        return None;
    }
    let mut n: u64 = 0;
    let mut k: usize = 0;
    proof! { lemma_plain_none(p@, i as nat); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= many <= 8,
            many <= formal::hex_here(p@, i as nat),
            i + many <= p@.len(),
            p@.len() <= 0x1_0000,
            n == formal::hex_value(formal::plain(p@, i as nat, (i + k) as nat)),
            n < sixteens(k),
        decreases many - k,
    ))]
    while k < many {
        let c = p[i + k].0;
        proof! {
            lemma_hex(p@, i as nat, k as nat);
            lemma_plain(p@, i as nat, (i + k) as nat);
        }
        n = n * 16 + u64::from(hex(c));
        k += 1;
    }
    if n < 0xD800 || (0xE000 <= n && n <= 0x10_FFFF) {
        char::from_u32(n as u32)
    } else {
        None
    }
}

/// The character that an escape stands for, `i` behind its `\`, and the place
/// behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        match r {
            Some((c, j)) => formal::character(d, p@, i as nat, inside) == Some((c, j as nat)) && is_on(
                p@,
                i as nat,
                j as nat,
            ),
            None => formal::character(d, p@, i as nat, inside) is None,
        },
)]
pub(crate) fn character(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    inside: bool,
) -> Option<(char, usize)> {
    let c = at(p, i)?;
    let oniguruma = matches!(d, Dialect::Oniguruma);
    if c == 'a' {
        Some(('\u{7}', i + 1))
    } else if c == 'f' {
        Some(('\u{c}', i + 1))
    } else if c == 'n' {
        Some(('\n', i + 1))
    } else if c == 'r' {
        Some(('\r', i + 1))
    } else if c == 't' {
        Some(('\t', i + 1))
    } else if c == 'v'
        && matches!(
            d,
            Dialect::Re2 | Dialect::Kusto | Dialect::Rust | Dialect::Oniguruma
        )
    {
        Some(('\u{b}', i + 1))
    } else if c == 'e' && is_backtracking(d) {
        Some(('\u{1b}', i + 1))
    } else if c == 'b' && inside && matches!(d, Dialect::Pcre | Dialect::Oniguruma) {
        Some(('\u{8}', i + 1))
    } else if c == 'x' && !oniguruma && stands(p, i + 1, '{') {
        let many = hex_here(p, i + 2);
        if many < 1 || many > 8 || !stands(p, i + 2 + many, '}') {
            return None;
        }
        match numbered(p, i + 2, many) {
            Some(c) => Some((c, i + 3 + many)),
            None => None,
        }
    } else if c == 'x'
        || (c == 'u' && matches!(d, Dialect::Java | Dialect::Rust | Dialect::Oniguruma))
    {
        let many: usize = if c == 'x' { 2 } else { 4 };
        match numbered(p, i + 1, many) {
            Some(c) if !(oniguruma && c > '\u{7f}') => Some((c, i + 1 + many)),
            _ => None,
        }
    } else if ' ' <= c && c <= '~' && !is_among(Named::Alnum, c) && c != '<' && c != '>' {
        Some((c, i + 1))
    } else {
        None
    }
}

/// The class of a name between `[:` and `:]`.
#[verus_spec(r =>
    ensures
        r == formal::posix_named(name@),
)]
fn posix_named(name: &[char]) -> Option<Named> {
    if same_text(name, "alpha") {
        Some(Named::Alpha)
    } else if same_text(name, "digit") {
        Some(Named::Digit)
    } else if same_text(name, "alnum") {
        Some(Named::Alnum)
    } else if same_text(name, "upper") {
        Some(Named::Upper)
    } else if same_text(name, "lower") {
        Some(Named::Lower)
    } else if same_text(name, "space") {
        Some(Named::SpacePerl)
    } else if same_text(name, "blank") {
        Some(Named::Blank)
    } else if same_text(name, "punct") {
        Some(Named::Punct)
    } else if same_text(name, "xdigit") {
        Some(Named::Xdigit)
    } else if same_text(name, "word") {
        Some(Named::Word)
    } else if same_text(name, "cntrl") {
        Some(Named::Cntrl)
    } else if same_text(name, "graph") {
        Some(Named::Graph)
    } else if same_text(name, "print") {
        Some(Named::Print)
    } else {
        None
    }
}

/// The small letters at a place, and the place behind them.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        r.1 == i + formal::small_here(p@, i as nat),
        r.1 <= p@.len(),
        r.0@ == formal::plain(p@, i as nat, r.1 as nat),
)]
fn small_letters(p: &[(char, bool)], i: usize) -> (Vec<char>, usize) {
    let mut read: Vec<char> = Vec::new();
    let mut j = i;
    proof! { lemma_plain_none(p@, i as nat); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p@.len() <= 0x1_0000,
            i <= j <= p@.len(),
            i + formal::small_here(p@, i as nat) == j + formal::small_here(p@, j as nat),
            read@ == formal::plain(p@, i as nat, j as nat),
        decreases p@.len() - j,
    ))]
    loop {
        match at(p, j) {
            Some(c) if 'a' <= c && c <= 'z' => {
                proof! { lemma_plain(p@, i as nat, j as nat); }
                read.push(c);
                j += 1;
            }
            _ => return (read, j),
        }
    }
}

/// `[:alpha:]` and its like, at its `[`.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i + 2 <= p@.len(),
    ensures
        match r {
            Some((part, j)) => formal::posix(d, p@, i as nat, f) == Some((part, j as nat)) && is_on(
                p@,
                i as nat,
                j as nat,
            ),
            None => formal::posix(d, p@, i as nat, f) is None,
        },
)]
fn posix(d: Dialect, p: &[(char, bool)], i: usize, f: Flags) -> Option<(Part, usize)> {
    let negated = stands(p, i + 2, '^');
    let start = if negated { i + 3 } else { i + 2 };
    let (name, end) = small_letters(p, start);
    let of = posix_named(&name)?;
    let pcre = matches!(d, Dialect::Pcre);
    let plain = !matches!(d, Dialect::Pcre | Dialect::Kusto);
    let exact = matches!(f.case, Case::Exact);
    if !stands(p, end, ':') || !stands(p, end + 1, ']') || (negated && !(plain && exact)) {
        return None;
    }
    let part = if !pcre {
        Part {
            of: Chars::Of(of),
            negated,
            case: f.case,
        }
    } else if !exact && matches!(of, Named::Upper | Named::Lower) {
        set(Named::Alpha, false)
    } else {
        set(of, false)
    };
    Some((part, end + 2))
}

/// What stands at a place of a class.
#[verus_verify]
enum Member {
    /// A set.
    Part(Part),
    /// A character.
    Is(char),
}

verus! {

/// It as the definition has it.
spec fn member_of(of: Member) -> formal::Member {
    match of {
        Member::Part(part) => formal::Member::Part(part),
        Member::Is(c) => formal::Member::Is(c),
    }
}

} // verus!

/// A member of a class, and the place behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((of, j)) => formal::member(d, p@, i as nat, f) == Some((member_of(of), j as nat))
                && is_on(p@, i as nat, j as nat),
            None => formal::member(d, p@, i as nat, f) is None,
        },
)]
fn member(d: Dialect, p: &[(char, bool)], i: usize, f: Flags) -> Option<(Member, usize)> {
    if i >= p.len() {
        return None;
    }
    let perl = matches!(d, Dialect::Re2 | Dialect::Kusto | Dialect::Pcre);
    let Some(c) = at(p, i) else {
        return if matches!(d, Dialect::Re2 | Dialect::Kusto) {
            None
        } else {
            Some((Member::Is(p[i].0), i + 1))
        };
    };
    if c == '[' && stands(p, i + 1, ':') && !matches!(d, Dialect::Java | Dialect::Oniguruma) {
        return match posix(d, p, i, f) {
            Some((part, j)) => Some((Member::Part(part), j)),
            None => None,
        };
    }
    if c == '[' && (!perl || stands(p, i + 1, '.') || stands(p, i + 1, '=')) {
        return None;
    }
    if c == '\\' {
        return match set_escape(d, p, i + 1, f) {
            None => None,
            Some(Some((part, j))) => Some((Member::Part(part), j)),
            Some(None) => match character(d, p, i + 1, true) {
                Some((c, j)) => Some((Member::Is(c), j)),
                None => None,
            },
        };
    }
    if (c == '&' || c == '~') && stands(p, i + 1, c) && (!perl || matches!(d, Dialect::Kusto)) {
        return None;
    }
    if f.spaced
        && (is_doubtful(c)
            || (matches!(d, Dialect::Java | Dialect::Rust)
                && (is_among(Named::SpacePerl, c) || c == '#')))
    {
        return None;
    }
    Some((Member::Is(c), i + 1))
}

/// A member of a class or a range, and the place behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((part, j)) => formal::piece(d, p@, i as nat, f) == Some((part, j as nat)) && is_on(
                p@,
                i as nat,
                j as nat,
            ),
            None => formal::piece(d, p@, i as nat, f) is None,
        },
)]
fn piece(d: Dialect, p: &[(char, bool)], i: usize, f: Flags) -> Option<(Part, usize)> {
    let (low, j) = member(d, p, i, f)?;
    let ranges = stands(p, j, '-') && !stands(p, j + 1, ']');
    let c = match low {
        Member::Part(part) => return if ranges { None } else { Some((part, j)) },
        Member::Is(c) => c,
    };
    if !ranges {
        return Some((
            Part {
                of: Chars::Range(c, c),
                negated: false,
                case: f.case,
            },
            j,
        ));
    }
    if stands(p, j + 1, '[') || stands(p, j + 1, '-') {
        return None;
    }
    match member(d, p, j + 1, f) {
        Some((Member::Is(high), k)) if c <= high => Some((
            Part {
                of: Chars::Range(c, high),
                negated: false,
                case: f.case,
            },
            k,
        )),
        _ => None,
    }
}

/// Whether a hyphen stands "between members".
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::stray_hyphen(p@, i as nat, first),
)]
fn stray_hyphen(p: &[(char, bool)], i: usize, first: bool) -> bool {
    stands(p, i, '-') && ((!first && !stands(p, i + 1, ']')) || stands(p, i + 1, '-'))
}

/// The members of a class up to its `]`, whether one is a `[:…:]`, and the place
/// behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        match r {
            Some((parts, posix, j)) => formal::pieces(d, p@, i as nat, f, true) == Some(
                (parts@, posix, j as nat),
            ) && is_on(p@, i as nat, j as nat),
            None => formal::pieces(d, p@, i as nat, f, true) is None,
        },
)]
fn pieces(d: Dialect, p: &[(char, bool)], i: usize, f: Flags) -> Option<(Vec<Part>, bool, usize)> {
    let mut parts: Vec<Part> = Vec::new();
    let mut posix = false;
    let mut first = true;
    let mut j = i;
    proof_decl! { let ghost all = formal::pieces(d, p@, i as nat, f, true); }
    proof! {
        assert forall|b: Seq<Part>| parts@ + b =~= b by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fits(p@, i as nat),
            i <= j,
            first ==> j == i,
            !first ==> i < j <= p@.len(),
            all == formal::pieces(d, p@, i as nat, f, true),
            all == match formal::pieces(d, p@, j as nat, f, first) {
                Some((rest, more, k)) => Some((parts@ + rest, posix || more, k)),
                None => None,
            },
        decreases p@.len() + 16 - j,
    ))]
    loop {
        if !first && stands(p, j, ']') {
            proof! { assert(parts@ + Seq::<Part>::empty() =~= parts@); }
            return Some((parts, posix, j + 1));
        }
        if j >= p.len() || stray_hyphen(p, j, first) {
            return None;
        }
        let (part, k) = piece(d, p, j, f)?;
        proof_decl! { let ghost was = parts@; }
        parts.push(part);
        proof! {
            assert forall|b: Seq<Part>| was + (seq![part] + b) =~= #[trigger] (parts@ + b) by {}
        }
        if stands(p, j, '[') && stands(p, j + 1, ':') {
            posix = true;
        }
        first = false;
        j = k;
    }
}

/// Whether one of some parts is a negated set of `\D` and its like.
#[verus_spec(r =>
    ensures
        r == formal::has_other(parts@),
)]
fn has_other(parts: &Vec<Part>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|k: int| 0 <= k < i ==> !formal::is_other(#[trigger] parts@[k]),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let part = parts[i];
        let other = match part.of {
            Chars::Of(of) => part.negated && !matches!(of, Named::Category(..)),
            Chars::Range(..) => false,
        };
        proof! { assert(other == formal::is_other(parts@[i as int])); }
        if other {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of some parts ends past U+007F.
#[verus_spec(r =>
    ensures
        r == formal::has_wide(parts@),
)]
fn has_wide(parts: &Vec<Part>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] parts@[k]).of matches Chars::Range(_, high) && high
                > '\u{7f}'),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        if let Chars::Range(_, high) = parts[i].of {
            if high > '\u{7f}' {
                proof! { assert(parts@[i as int].of matches Chars::Range(_, high) && high > '\u{7f}'); }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// A class behind its `[`: its members, whether it is every other character
/// instead, and the place behind it.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
        i <= p@.len(),
    ensures
        match r {
            Some((parts, negated, j)) => formal::class(d, p@, i as nat, f) == Some(
                (opentide_semantics::pattern::Tree::One(parts@, negated), j as nat),
            ) && is_on(p@, i as nat, j as nat),
            None => formal::class(d, p@, i as nat, f) is None,
        },
)]
pub(crate) fn class(
    d: Dialect,
    p: &[(char, bool)],
    i: usize,
    f: Flags,
) -> Option<(Vec<Part>, bool, usize)> {
    let negated = stands(p, i, '^');
    let start = if negated { i + 1 } else { i };
    if stands(p, start, ']') && matches!(d, Dialect::Java | Dialect::Oniguruma | Dialect::Kusto) {
        return None;
    }
    let (parts, posix, j) = pieces(d, p, start, f)?;
    let mixed = matches!(d, Dialect::Pcre) && posix && has_other(&parts);
    let wide =
        matches!(d, Dialect::Oniguruma) && !matches!(f.case, Case::Exact) && has_wide(&parts);
    if mixed || wide {
        return None;
    }
    Some((parts, negated, j))
}

/// What `^` is.
#[verus_spec(r =>
    ensures
        r == formal::start_of(d, f),
)]
pub(crate) fn start_of(d: Dialect, f: Flags) -> Place {
    match d {
        Dialect::Oniguruma => Place::LineStart,
        _ if !f.lines => Place::Start,
        Dialect::Pcre => Place::LineStart,
        Dialect::Java => Place::JavaLineStart,
        _ => Place::AfterNewline,
    }
}

/// What `$` is.
#[verus_spec(r =>
    ensures
        r == formal::end_of(d, f),
)]
pub(crate) fn end_of(d: Dialect, f: Flags) -> Place {
    match d {
        Dialect::Oniguruma => Place::RubyLineEnd,
        Dialect::Java => {
            if f.lines {
                Place::JavaLineEnd
            } else {
                Place::LastLineEnd
            }
        }
        _ if f.lines => Place::BeforeNewline,
        Dialect::Pcre => Place::LastNewline,
        _ => Place::End,
    }
}

/// The place an escape stands for.
#[verus_spec(r =>
    requires
        fits(p@, i as nat),
    ensures
        r == formal::place_escape(d, p@, i as nat),
        r is Some ==> i < p@.len(),
)]
pub(crate) fn place_escape(d: Dialect, p: &[(char, bool)], i: usize) -> Option<Place> {
    let of = match d {
        Dialect::Java => Edge::Java,
        Dialect::Rust => Edge::Unicode,
        Dialect::Oniguruma => Edge::NoJoiner,
        _ => Edge::Ascii,
    };
    let edge = !stands(p, i + 1, '{');
    match at(p, i) {
        Some('A') => Some(Place::Start),
        Some('z') => Some(Place::End),
        Some('Z') if matches!(d, Dialect::Java) => Some(Place::LastLineEnd),
        Some('Z') if is_backtracking(d) => Some(Place::LastNewline),
        Some('b') if edge => Some(Place::Edge(of, true)),
        Some('B') if edge && !matches!(d, Dialect::Re2) => Some(Place::Edge(of, false)),
        _ => None,
    }
}
