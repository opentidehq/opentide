//! How a regular expression of Lucene is read (specs/mir.md, "Lucene's
//! syntax").
//!
//! Each function takes the place it reads from and gives the one behind what
//! it read, or `None` for a pattern that is not read.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::pattern::{Chars, How, Named, Part, Tree, among};
#[cfg(verus_keep_ghost)]
use crate::perl::{most_passes, one, set};
#[cfg(verus_keep_ghost)]
use crate::text::{digits_value, leading};
use crate::value::Text;
use crate::words::Case;

verus! {

/// The character at a place, where one stands.
pub open spec fn here(p: Text, i: nat) -> Option<char> {
    if i < p.len() {
        Some(p[i as int])
    } else {
        None
    }
}

/// Whether it may match "nothing, not even an empty text": it "holds `&`, `~`
/// or `#`".
pub open spec fn may_be_none(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Both(_, _) | Tree::Not(_) => true,
        Tree::One(parts, negated) => parts.len() == 0 && !negated,
        Tree::Row(a, b) | Tree::Either(a, b) => may_be_none(*a) || may_be_none(*b),
        Tree::Repeat(a, _, _, _, _) => may_be_none(*a),
        _ => false,
    }
}

/// One to nine digits, how many, and the place behind them.
pub open spec fn number(p: Text, i: nat) -> Option<(nat, nat, nat)> {
    let many = if i <= p.len() {
        leading(p.skip(i as int))
    } else {
        0
    };
    if 1 <= many <= 9 {
        Some((digits_value(p.subrange(i as int, (i + many) as int)), many, i + many))
    } else {
        None
    }
}

/// "`\d`, `\w`, `\s` and their negations", at their `\`.
pub open spec fn set_of(p: Text, i: nat) -> Option<Part> {
    if here(p, i) != Some('\\') {
        None
    } else {
        match here(p, i + 1) {
            Some('d') => Some(set(Named::Digit, false)),
            Some('D') => Some(set(Named::Digit, true)),
            Some('w') => Some(set(Named::Word, false)),
            Some('W') => Some(set(Named::Word, true)),
            Some('s') => Some(set(Named::SpaceLucene, false)),
            Some('S') => Some(set(Named::SpaceLucene, true)),
            _ => None,
        }
    }
}

/// "A character, which `\` may stand before unless it is a letter or a digit."
pub open spec fn character(p: Text, i: nat) -> Option<(char, nat)> {
    match here(p, i) {
        Some('\\') => match here(p, i + 1) {
            Some(c) if !among(Named::Alnum, c) => Some((c, i + 2)),
            _ => None,
        },
        Some(c) => Some((c, i + 1)),
        None => None,
    }
}

/// A member of a class, and the place behind it.
pub open spec fn piece(p: Text, i: nat, case: Case, negated: bool) -> Option<(Part, nat)> {
    match set_of(p, i) {
        // "A negated escape in a class with `^`."
        Some(part) => if negated && part.negated {
            None
        } else {
            Some((part, i + 2))
        },
        None => match character(p, i) {
            None => None,
            // "An escaped `\` starts none in either."
            Some((low, j)) => if here(p, j) != Some('-') || low == '\\' {
                Some((Part { of: Chars::Range(low, low), negated: false, case }, j))
            } else if here(p, i) == Some('\\') {
                // "An escaped character before a `-` in a class."
                None
            } else {
                match character(p, j + 1) {
                    // "A range from U+0000."
                    Some((high, k)) if low <= high && low != '\0' => Some(
                        (
                            Part {
                                of: Chars::Range(low, high),
                                negated: false,
                                // "`ascii` leaves a range as it is written."
                                case: if case is Ascii {
                                    Case::Exact
                                } else {
                                    case
                                },
                            },
                            k,
                        ),
                    ),
                    _ => None,
                }
            },
        },
    }
}

/// The members of a class up to its `]`, one at least, and the place behind it.
pub open spec fn pieces(p: Text, i: nat, case: Case, negated: bool) -> Option<(Seq<Part>, nat)>
    decreases p.len() - i,
{
    match piece(p, i, case, negated) {
        Some((part, j)) if i < j <= p.len() => if here(p, j) == Some(']') {
            Some((seq![part], j + 1))
        } else {
            match pieces(p, j, case, negated) {
                Some((rest, k)) => Some((seq![part] + rest, k)),
                None => None,
            }
        },
        _ => None,
    }
}

/// Some characters in a row.
pub open spec fn spelled(s: Text, case: Case) -> Tree
    decreases s.len(),
{
    if s.len() == 0 {
        Tree::Empty
    } else {
        Tree::Row(Box::new(one(s[0], case)), Box::new(spelled(s.skip(1), case)))
    }
}

/// The first `"` from a place on.
pub open spec fn quote(p: Text, i: nat) -> Option<nat>
    decreases p.len() - i,
{
    match here(p, i) {
        None => None,
        Some(c) => if c == '"' {
            Some(i)
        } else {
            quote(p, i + 1)
        },
    }
}

/// An item that is no group.
pub open spec fn item(p: Text, i: nat, case: Case) -> Option<(Tree, nat)> {
    let c = here(p, i);
    if set_of(p, i) is Some {
        Some((Tree::One(seq![set_of(p, i)->0], false), i + 2))
    } else if c == Some('[') {
        let negated = here(p, i + 1) == Some('^');
        match pieces(
            p,
            if negated {
                i + 2
            } else {
                i + 1
            },
            case,
            negated,
        ) {
            Some((parts, j)) => Some((Tree::One(parts, negated), j)),
            None => None,
        }
    } else if c == Some('.') {
        // "Any character."
        Some((Tree::One(Seq::empty(), true), i + 1))
    } else if c == Some('#') {
        // "Nothing, not even an empty text."
        Some((Tree::One(Seq::empty(), false), i + 1))
    } else if c == Some('@') {
        // "Any text."
        Some(
            (
                Tree::Repeat(Box::new(Tree::One(Seq::empty(), true)), 0, None, How::Greedy, false),
                i + 1,
            ),
        )
    } else if c == Some('"') {
        match quote(p, i + 1) {
            Some(j) if i < j <= p.len() => Some(
                (spelled(p.subrange((i + 1) as int, j as int), case), j + 1),
            ),
            _ => None,
        }
    } else if c == Some('<') {
        match number(p, i + 1) {
            Some((low, wide, j)) if here(p, j) == Some('-') => match number(p, j + 1) {
                Some((high, wider, k)) if here(p, k) == Some('>') => Some(
                    (
                        Tree::Number(
                            if low <= high {
                                low
                            } else {
                                high
                            },
                            if low <= high {
                                high
                            } else {
                                low
                            },
                            if wide == wider {
                                wide
                            } else {
                                0
                            },
                        ),
                        k + 1,
                    ),
                ),
                _ => None,
            },
            _ => None,
        }
    } else {
        match character(p, i) {
            Some((c, j)) => Some((one(c, case), j)),
            None => None,
        }
    }
}

/// A repetition's counts, and the place behind it: `Some(None)` where none
/// starts.
pub open spec fn sign(p: Text, i: nat) -> Option<Option<(nat, Option<nat>, nat)>> {
    match here(p, i) {
        Some('?') => Some(Some((0, Some(1), i + 1))),
        Some('*') => Some(Some((0, None, i + 1))),
        Some('+') => Some(Some((1, None, i + 1))),
        Some('{') => match number(p, i + 1) {
            None => None,
            Some((least, _, j)) => {
                let (most, k) = if here(p, j) != Some(',') {
                    (Some(least), Some(j))
                } else if !(here(p, j + 1) matches Some(c) && '0' <= c <= '9') {
                    (None, Some(j + 1))
                } else {
                    match number(p, j + 1) {
                        Some((most, _, k)) => (Some(most), Some(k)),
                        None => (None, None),
                    }
                };
                if k is None || here(p, k->0) != Some('}') || least > most_passes() || (most is Some
                    && !(least <= most->0 <= most_passes())) {
                    None
                } else {
                    Some(Some((least, most, (k->0 + 1) as nat)))
                }
            },
        },
        _ => Some(None),
    }
}

/// An item's repetitions, "any number of them", and the place behind them.
pub open spec fn repeated(p: Text, i: nat, t: Tree) -> Option<(Tree, nat)>
    decreases p.len() - i,
{
    match sign(p, i) {
        None => None,
        Some(None) => Some((t, i)),
        Some(Some((least, most, j))) => if i < j <= p.len() && !may_be_none(t) {
            repeated(p, j, Tree::Repeat(Box::new(t), least, most, How::Greedy, false))
        } else {
            None
        },
    }
}

/// An item with as many `~` before it as `not` says.
pub open spec fn complements(t: Tree, not: nat) -> Tree
    decreases not,
{
    if not == 0 {
        t
    } else {
        Tree::Not(Box::new(complements(t, (not - 1) as nat)))
    }
}

/// How many `~` stand at a place.
pub open spec fn tildes(p: Text, i: nat) -> nat
    decreases p.len() - i,
{
    if here(p, i) == Some('~') {
        1 + tildes(p, i + 1)
    } else {
        0
    }
}

/// Alternatives, "from the loosest: `|`; `&` […]; rows".
#[verifier::opaque_outside_module]
pub open spec fn union(p: Text, i: nat, case: Case) -> Option<(Tree, nat)>
    decreases p.len() - i, 3nat,
{
    match both(p, i, case) {
        Some((a, j)) if i <= j && here(p, j) == Some('|') => match union(p, j + 1, case) {
            Some((b, k)) => Some((Tree::Either(Box::new(a), Box::new(b)), k)),
            None => None,
        },
        found => found,
    }
}

/// Rows with `&` between them.
#[verifier::opaque_outside_module]
pub open spec fn both(p: Text, i: nat, case: Case) -> Option<(Tree, nat)>
    decreases p.len() - i, 2nat,
{
    match row(p, i, case) {
        Some((a, j)) if i <= j && here(p, j) == Some('&') => match both(p, j + 1, case) {
            Some((b, k)) => Some((Tree::Both(Box::new(a), Box::new(b)), k)),
            None => None,
        },
        found => found,
    }
}

/// A group or another item.
#[verifier::opaque_outside_module]
pub open spec fn part(p: Text, i: nat, case: Case) -> Option<(Tree, nat)>
    decreases p.len() - i, 0nat,
{
    if here(p, i) != Some('(') {
        item(p, i, case)
    } else if here(p, i + 1) == Some(')') {
        // "`()` (an empty text)."
        Some((Tree::Empty, i + 2))
    } else {
        match union(p, i + 1, case) {
            Some((t, j)) if here(p, j) == Some(')') => Some((t, j + 1)),
            _ => None,
        }
    }
}

/// A row of one item or more.
#[verifier::opaque_outside_module]
pub open spec fn row(p: Text, i: nat, case: Case) -> Option<(Tree, nat)>
    decreases p.len() - i, 1nat,
{
    match (if here(p, i + tildes(p, i)) is Some {
        part(p, i + tildes(p, i), case)
    } else {
        None
    }) {
        None => None,
        Some((t, j)) => match repeated(p, j, complements(t, tildes(p, i))) {
            Some((t, k)) if i < k => if k >= p.len() || p[k as int] == ')' || p[k as int] == '|'
                || p[k as int] == '&' {
                Some((Tree::Row(Box::new(t), Box::new(Tree::Empty)), k))
            } else {
                match row(p, k, case) {
                    Some((rest, end)) => Some((Tree::Row(Box::new(t), Box::new(rest)), end)),
                    None => None,
                }
            },
            _ => None,
        },
    }
}

// These four are hidden from other modules, since a solver follows each into
// the others. What each is, a lemma says.
/// What `union` is.
pub proof fn union_is(p: Text, i: nat, case: Case)
    ensures
        union(p, i, case) == ({
            match both(p, i, case) {
                Some((a, j)) if i <= j && here(p, j) == Some('|') => match union(p, j + 1, case) {
                    Some((b, k)) => Some((Tree::Either(Box::new(a), Box::new(b)), k)),
                    None => None,
                },
                found => found,
            }
        }),
{
}

/// What `both` is.
pub proof fn both_is(p: Text, i: nat, case: Case)
    ensures
        both(p, i, case) == ({
            match row(p, i, case) {
                Some((a, j)) if i <= j && here(p, j) == Some('&') => match both(p, j + 1, case) {
                    Some((b, k)) => Some((Tree::Both(Box::new(a), Box::new(b)), k)),
                    None => None,
                },
                found => found,
            }
        }),
{
}

/// What `part` is.
pub proof fn part_is(p: Text, i: nat, case: Case)
    ensures
        part(p, i, case) == ({
            if here(p, i) != Some('(') {
                item(p, i, case)
            } else if here(p, i + 1) == Some(')') {
                Some((Tree::Empty, i + 2))
            } else {
                match union(p, i + 1, case) {
                    Some((t, j)) if here(p, j) == Some(')') => Some((t, j + 1)),
                    _ => None,
                }
            }
        }),
{
}

/// What `row` is.
pub proof fn row_is(p: Text, i: nat, case: Case)
    ensures
        row(p, i, case) == ({
            match (if here(p, i + tildes(p, i)) is Some {
                part(p, i + tildes(p, i), case)
            } else {
                None
            }) {
                None => None,
                Some((t, j)) => match repeated(p, j, complements(t, tildes(p, i))) {
                    Some((t, k)) if i < k => if k >= p.len() || p[k as int] == ')' || p[k as int]
                        == '|' || p[k as int] == '&' {
                        Some((Tree::Row(Box::new(t), Box::new(Tree::Empty)), k))
                    } else {
                        match row(p, k, case) {
                            Some((rest, end)) => Some(
                                (Tree::Row(Box::new(t), Box::new(rest)), end),
                            ),
                            None => None,
                        }
                    },
                    _ => None,
                },
            }
        }),
{
}

/// A pattern of Lucene.
pub open spec fn read_lucene(p: Text, case: Case) -> Option<Tree> {
    if p.len() == 0 {
        Some(Tree::Empty)
    } else {
        match union(p, 0, case) {
            Some((t, end)) if end >= p.len() => Some(t),
            _ => None,
        }
    }
}

} // verus!
