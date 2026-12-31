//! A pattern read from the same text, `k` places further on, is read the same
//! (specs/mir.md, "Regular expressions", "What is read").
//!
//! The functions of `perl.rs` read a text from a place and look at nothing
//! before it. So a pattern with something in front of it, which the reader
//! passes over without a node (a flag group, `(?i)`), is read as the pattern is,
//! its places `k` further on. The theorems here say so for each function, in the
//! order they call one another; `same_case.rs` and `anchors.rs` use them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::pattern::{Named, Tree, among};
#[cfg(verus_keep_ghost)]
use crate::perl::*;
#[cfg(verus_keep_ghost)]
use crate::value::Text;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};

verus! {

/// Whether `p` is `q` with `k` characters in front of it.
pub open spec fn like(p: Quoted, q: Quoted, k: nat) -> bool {
    &&& p.len() == q.len() + k
    &&& forall|j: int| 0 <= j < q.len() ==> p[j + k] == #[trigger] q[j]
}

/// The character at a place is that at the place `k` before it.
pub proof fn lemma_like_at(p: Quoted, q: Quoted, k: nat)
    requires
        like(p, q, k),
    ensures
        forall|i: nat| #[trigger] at(q, i) == at(p, i + k),
{
    assert forall|i: nat| #[trigger] at(q, i) == at(p, i + k) by {
        if i < q.len() {
            assert(p[i as int + k] == q[i as int]);
        }
    }
}

/// The same, for one place.
pub proof fn lemma_at_eq(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        at(p, i + k) == at(q, i),
{
    if i < q.len() {
        assert(p[i as int + k] == q[i as int]);
    }
}

/// The characters between two places.
pub proof fn shift_plain(p: Quoted, q: Quoted, k: nat, i: nat, j: nat)
    requires
        like(p, q, k),
        i <= j <= q.len(),
    ensures
        plain(p, i + k, j + k) == plain(q, i, j),
{
    let a = plain(p, i + k, j + k);
    let b = plain(q, i, j);
    assert(a.len() == b.len());
    assert forall|m: int| 0 <= m < a.len() implies a[m] == b[m] by {
        assert(p[i + k + m] == q[i + m]);
    }
    assert(a =~= b);
}

/// Where a comment ends.
pub proof fn shift_behind_comment(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        behind_comment(d, p, i + k) == match behind_comment(d, q, i) {
            Some(n) => Some((n + k) as nat),
            None => None,
        },
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if i < q.len() {
        assert(p[i as int + k] == q[i as int]);
        shift_behind_comment(d, p, q, k, i + 1);
    }
}

/// What `x` passes over.
pub proof fn shift_passed(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags)
    requires
        like(p, q, k),
    ensures
        passed(d, p, i + k, f) == match passed(d, q, i, f) {
            Some(n) => Some((n + k) as nat),
            None => None,
        },
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if f.spaced {
        if let Some(c) = at(q, i) {
            if c == '#' {
                shift_behind_comment(d, p, q, k, i + 1);
                if let Some(j) = behind_comment(d, q, i + 1) {
                    if i < j <= q.len() {
                        shift_passed(d, p, q, k, j, f);
                    }
                }
            } else if is_ignored(c) && !is_doubtful(c) {
                shift_passed(d, p, q, k, i + 1, f);
            }
        }
    }
}

/// Where flags end.
pub proof fn shift_flags(
    d: Dialect,
    p: Quoted,
    q: Quoted,
    k: nat,
    i: nat,
    f: Flags,
    on: bool,
    some: bool,
)
    requires
        like(p, q, k),
    ensures
        flags(d, p, i + k, f, on, some) == match flags(d, q, i, f, on, some) {
            Some((g, n)) => Some((g, (n + k) as nat)),
            None => None,
        },
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if let Some(c) = at(q, i) {
        if c == ')' || c == ':' {
        } else if c == '-' && on {
            shift_flags(d, p, q, k, i + 1, f, false, false);
        } else if c == 'i' {
            shift_flags(
                d,
                p,
                q,
                k,
                i + 1,
                Flags {
                    case: if !on {
                        Case::Exact
                    } else if d is Java {
                        Case::Ascii
                    } else {
                        Case::Simple
                    },
                    ..f
                },
                on,
                true,
            );
        } else if (c == 's' && !(d is Oniguruma)) || (c == 'm' && d is Oniguruma) {
            shift_flags(d, p, q, k, i + 1, Flags { dot: on, ..f }, on, true);
        } else if c == 'm' {
            shift_flags(d, p, q, k, i + 1, Flags { lines: on, ..f }, on, true);
        } else if c == 'x' && !(d is Re2) {
            shift_flags(d, p, q, k, i + 1, Flags { spaced: on, ..f }, on, true);
        } else if c == 'U' && (d is Re2 || d is Rust) {
            shift_flags(d, p, q, k, i + 1, Flags { swapped: on, ..f }, on, true);
        }
    }
}

/// Where a group's name ends.
pub proof fn shift_name(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, read: Text)
    requires
        like(p, q, k),
    ensures
        name(d, p, i + k, read) == match name(d, q, i, read) {
            Some((n, j)) => Some((n, (j + k) as nat)),
            None => None,
        },
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if let Some(c) = at(q, i) {
        if c != '>' && (among(Named::Alpha, c) || (among(Named::Digit, c) && read.len() > 0) || (c
            == '_' && !(d is Java))) {
            shift_name(d, p, q, k, i + 1, read.push(c));
        }
    }
}

/// How many digits stand at a place.
pub proof fn shift_digits_here(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        digits_here(p, i + k) == digits_here(q, i),
        i <= q.len() ==> i + digits_here(q, i) <= q.len(),
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if let Some(c) = at(q, i) {
        if '0' <= c <= '9' {
            shift_digits_here(p, q, k, i + 1);
        }
    }
}

/// How many hexadecimal digits stand at a place.
pub proof fn shift_hex_here(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        hex_here(p, i + k) == hex_here(q, i),
        i <= q.len() ==> i + hex_here(q, i) <= q.len(),
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if let Some(c) = at(q, i) {
        if among(Named::Xdigit, c) {
            shift_hex_here(p, q, k, i + 1);
        }
    }
}

/// How many small letters stand at a place.
pub proof fn shift_small_here(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        small_here(p, i + k) == small_here(q, i),
        i <= q.len() ==> i + small_here(q, i) <= q.len(),
    decreases q.len() - i,
{
    lemma_like_at(p, q, k);
    if let Some(c) = at(q, i) {
        if 'a' <= c <= 'z' {
            shift_small_here(p, q, k, i + 1);
        }
    }
}

/// `{n}`, `{n,}` and `{n,m}`.
pub proof fn shift_counts(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        counts(p, i + k) == match counts(q, i) {
            Some((a, b, j)) => Some((a, b, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    shift_digits_here(p, q, k, i + 1);
    let first = i + 1 + digits_here(q, i + 1);
    if at(q, i) == Some('{') && first != i + 1 {
        shift_plain(p, q, k, i + 1, first);
        if at(q, first) == Some(',') {
            shift_digits_here(p, q, k, first + 1);
            let second = first + 1 + digits_here(q, first + 1);
            if at(q, second) == Some('}') && second != first + 1 {
                shift_plain(p, q, k, first + 1, second);
            }
        }
    }
}

/// A repetition's counts.
pub proof fn shift_sign(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        sign(p, i + k) == match sign(q, i) {
            Some((a, b, c, j)) => Some((a, b, c, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    shift_counts(p, q, k, i);
}

/// A brace that is doubtful.
pub proof fn shift_doubtful_brace(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        doubtful_brace(p, i + k) == doubtful_brace(q, i),
{
    lemma_like_at(p, q, k);
}

/// A flag group's start.
pub proof fn shift_starts_flags(p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        starts_flags(p, i + k) == starts_flags(q, i),
{
    lemma_like_at(p, q, k);
}

/// A repetition of an item.
#[verifier::spinoff_prover]
pub proof fn shift_repeated(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags, t: Tree)
    requires
        like(p, q, k),
    ensures
        repeated(d, p, i + k, f, t) == match repeated(d, q, i, f, t) {
            Some((u, j)) => Some((u, (j + k) as nat)),
            None => None,
        },
{
    // Only that the two read the same is needed of these.
    hide(sign);
    hide(doubtful_brace);
    shift_passed(d, p, q, k, i, f);
    if let Some(i1) = passed(d, q, i, f) {
        shift_sign(p, q, k, i1);
        if let Some((least, most, counted, j)) = sign(q, i1) {
            lemma_at_eq(p, q, k, j);
            let lazy = at(q, j) == Some('?');
            let possessive = at(q, j) == Some('+') && is_backtracking(d);
            let end = if lazy || possessive {
                j + 1
            } else {
                j
            };
            assert(sign(p, i1 + k) == Some((least, most, counted, (j + k) as nat)));
            assert(at(p, (j + k) as nat) == at(q, j));
            let end_p = if lazy || possessive {
                j + k + 1
            } else {
                j + k
            };
            assert(end_p == end + k);
            shift_passed(d, p, q, k, end, f);
            if let Some(k2) = passed(d, q, end, f) {
                shift_doubtful_brace(p, q, k, k2);
                lemma_at_eq(p, q, k, k2);
                assert(passed(d, p, end_p as nat, f) == Some((k2 + k) as nat));
            }
        }
    }
}

/// The property behind `\p`.
pub proof fn shift_property(
    d: Dialect,
    p: Quoted,
    q: Quoted,
    k: nat,
    i: nat,
    f: Flags,
    negated: bool,
)
    requires
        like(p, q, k),
    ensures
        property(d, p, i + k, f, negated) == match property(d, q, i, f, negated) {
            Some((x, j)) => Some((x, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
}

/// The set that an escape stands for.
pub proof fn shift_set_escape(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags)
    requires
        like(p, q, k),
    ensures
        set_escape(d, p, i + k, f) == match set_escape(d, q, i, f) {
            Some(Some((x, j))) => Some(Some((x, (j + k) as nat))),
            Some(None) => Some(None),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    if let Some(c) = at(q, i) {
        if c == 'p' || c == 'P' {
            shift_property(d, p, q, k, i + 1, f, c == 'P');
        }
    }
}

/// The number of a character's hexadecimal digits.
pub proof fn shift_numbered(p: Quoted, q: Quoted, k: nat, i: nat, many: nat)
    requires
        like(p, q, k),
        i <= q.len(),
    ensures
        numbered(p, i + k, many) == numbered(q, i, many),
{
    lemma_like_at(p, q, k);
    shift_hex_here(p, q, k, i);
    if hex_here(q, i) >= many {
        shift_plain(p, q, k, i, i + many);
    }
}

/// The character that an escape stands for.
pub proof fn shift_character(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, inside: bool)
    requires
        like(p, q, k),
    ensures
        character(d, p, i + k, inside) == match character(d, q, i, inside) {
            Some((c, j)) => Some((c, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    if at(q, i) is Some {
        if at(q, i + 1) == Some('{') {
            shift_hex_here(p, q, k, i + 2);
            shift_numbered(p, q, k, i + 2, hex_here(q, i + 2));
        }
        shift_numbered(p, q, k, i + 1, 2);
        shift_numbered(p, q, k, i + 1, 4);
    }
}

/// `[:alpha:]` and its like.
pub proof fn shift_posix(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags)
    requires
        like(p, q, k),
        i + 2 <= q.len(),
    ensures
        posix(d, p, i + k, f) == match posix(d, q, i, f) {
            Some((x, j)) => Some((x, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    let start = if at(q, i + 2) == Some('^') {
        i + 3
    } else {
        i + 2
    };
    shift_small_here(p, q, k, start);
    shift_plain(p, q, k, start, start + small_here(q, start));
}

/// A member of a class.
pub proof fn shift_member(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags)
    requires
        like(p, q, k),
    ensures
        member(d, p, i + k, f) == match member(d, q, i, f) {
            Some((m, j)) => Some((m, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    if i < q.len() {
        assert(p[i as int + k] == q[i as int]);
        if at(q, i) == Some('[') && at(q, i + 1) == Some(':') && !(d is Java || d is Oniguruma) {
            shift_posix(d, p, q, k, i, f);
        } else if at(q, i) == Some('\\') {
            shift_set_escape(d, p, q, k, i + 1, f);
            shift_character(d, p, q, k, i + 1, true);
        }
    }
}

/// A hyphen between members.
pub proof fn shift_stray_hyphen(p: Quoted, q: Quoted, k: nat, i: nat, first: bool)
    requires
        like(p, q, k),
    ensures
        stray_hyphen(p, i + k, first) == stray_hyphen(q, i, first),
{
    lemma_like_at(p, q, k);
}

/// A member of a class or a range.
pub proof fn shift_piece(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags)
    requires
        like(p, q, k),
    ensures
        piece(d, p, i + k, f) == match piece(d, q, i, f) {
            Some((x, j)) => Some((x, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    shift_member(d, p, q, k, i, f);
    if let Some((_, j)) = member(d, q, i, f) {
        shift_member(d, p, q, k, j + 1, f);
    }
}

/// The members of a class.
#[verifier::spinoff_prover]
pub proof fn shift_pieces(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags, first: bool)
    requires
        like(p, q, k),
    ensures
        pieces(d, p, i + k, f, first) == match pieces(d, q, i, f, first) {
            Some((x, y, j)) => Some((x, y, (j + k) as nat)),
            None => None,
        },
    decreases q.len() - i,
{
    // What a piece is made of is not needed, only that it is the same one.
    hide(piece);
    lemma_at_eq(p, q, k, i);
    lemma_at_eq(p, q, k, i + 1);
    shift_stray_hyphen(p, q, k, i, first);
    if !first && at(q, i) == Some(']') {
    } else if i >= q.len() || stray_hyphen(q, i, first) {
    } else {
        shift_piece(d, p, q, k, i, f);
        match piece(d, q, i, f) {
            Some((x, j)) => {
                if i < j <= q.len() {
                    shift_pieces(d, p, q, k, j, f, false);
                }
            },
            None => {},
        }
    }
}

/// A class.
pub proof fn shift_class(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags)
    requires
        like(p, q, k),
    ensures
        class(d, p, i + k, f) == match class(d, q, i, f) {
            Some((t, j)) => Some((t, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    let start = if at(q, i) == Some('^') {
        i + 1
    } else {
        i
    };
    shift_pieces(d, p, q, k, start, f, true);
}

/// The place an escape stands for.
pub proof fn shift_place_escape(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        place_escape(d, p, i + k) == place_escape(d, q, i),
{
    lemma_like_at(p, q, k);
}

/// The group that a reference refers to.
pub proof fn shift_reference(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, met: Met)
    requires
        like(p, q, k),
    ensures
        reference(d, p, i + k, met) == match reference(d, q, i, met) {
            Some(Some((n, j))) => Some(Some((n, (j + k) as nat))),
            Some(None) => Some(None),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    shift_digits_here(p, q, k, i + 1);
    shift_name(d, p, q, k, i + 2, Seq::empty());
}

/// An item that starts with `\`.
pub proof fn shift_escape(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags, met: Met)
    requires
        like(p, q, k),
    ensures
        escape(d, p, i + k, f, met) == match escape(d, q, i, f, met) {
            Some((t, j, m)) => Some((t, (j + k) as nat, m)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    shift_set_escape(d, p, q, k, i, f);
    shift_place_escape(d, p, q, k, i);
    shift_reference(d, p, q, k, i, met);
    shift_character(d, p, q, k, i, false);
}

/// An item that is no group.
pub proof fn shift_item(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags, met: Met)
    requires
        like(p, q, k),
    ensures
        item(d, p, i + k, f, met) == match item(d, q, i, f, met) {
            Some((t, j, m)) => Some((t, (j + k) as nat, m)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    if i < q.len() {
        assert(p[i as int + k] == q[i as int]);
        shift_class(d, p, q, k, i + 1, f);
        shift_escape(d, p, q, k, i + 1, f, met);
        shift_doubtful_brace(p, q, k, i);
    }
}

/// What a parenthesis opens.
pub proof fn shift_opened(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat)
    requires
        like(p, q, k),
    ensures
        opened(d, p, i + k) == match opened(d, q, i) {
            Some((o, j)) => Some((o, (j + k) as nat)),
            None => None,
        },
{
    lemma_like_at(p, q, k);
    shift_name(d, p, q, k, i + 3, Seq::empty());
    shift_name(d, p, q, k, i + 4, Seq::empty());
}

/// Alternatives.
pub proof fn shift_alternatives(
    d: Dialect,
    p: Quoted,
    q: Quoted,
    k: nat,
    i: nat,
    f: Flags,
    met: Met,
)
    requires
        like(p, q, k),
    ensures
        alternatives(d, p, i + k, f, met) == match alternatives(d, q, i, f, met) {
            Some((t, j, m)) => Some((t, (j + k) as nat, m)),
            None => None,
        },
    decreases q.len() - i, 2nat,
{
    alternatives_is(d, p, i + k, f, met);
    alternatives_is(d, q, i, f, met);
    lemma_like_at(p, q, k);
    shift_row(d, p, q, k, i, f, met, true);
    if let Some((_, j, g, m)) = row(d, q, i, f, met, true) {
        if at(q, j) == Some('|') && !(j < i) {
            shift_alternatives(d, p, q, k, j + 1, g, m);
        }
    }
}

/// What stands before the `)` of a group.
pub proof fn shift_enclosed(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags, met: Met)
    requires
        like(p, q, k),
    ensures
        enclosed(d, p, i + k, f, met) == match enclosed(d, q, i, f, met) {
            Some((t, j, m)) => Some((t, (j + k) as nat, m)),
            None => None,
        },
    decreases q.len() - i, 3nat,
{
    enclosed_is(d, p, i + k, f, met);
    enclosed_is(d, q, i, f, met);
    lemma_like_at(p, q, k);
    shift_alternatives(d, p, q, k, i, f, met);
}

/// A group or another item.
pub proof fn shift_part(d: Dialect, p: Quoted, q: Quoted, k: nat, i: nat, f: Flags, met: Met)
    requires
        like(p, q, k),
    ensures
        part(d, p, i + k, f, met) == match part(d, q, i, f, met) {
            Some((t, j, m)) => Some((t, (j + k) as nat, m)),
            None => None,
        },
    decreases q.len() - i, 0nat,
{
    part_is(d, p, i + k, f, met);
    part_is(d, q, i, f, met);
    lemma_like_at(p, q, k);
    if at(q, i) != Some('(') {
        shift_item(d, p, q, k, i, f, met);
    } else {
        shift_opened(d, p, q, k, i);
        if let Some((of, j)) = opened(d, q, i) {
            if i < j <= q.len() {
                if let Some(within) = opening(of, met) {
                    shift_enclosed(d, p, q, k, j, f, within);
                }
            }
        }
    }
}

/// A row of items.
#[verifier::rlimit(100)]
#[verifier::spinoff_prover]
pub proof fn shift_row(
    d: Dialect,
    p: Quoted,
    q: Quoted,
    k: nat,
    i: nat,
    f: Flags,
    met: Met,
    first: bool,
)
    requires
        like(p, q, k),
    ensures
        row(d, p, i + k, f, met, first) == match row(d, q, i, f, met, first) {
            Some((t, j, g, m)) => Some((t, (j + k) as nat, g, m)),
            None => None,
        },
    decreases q.len() - i, 1nat,
{
    row_is(d, p, i + k, f, met, first);
    row_is(d, q, i, f, met, first);
    shift_passed(d, p, q, k, i, f);
    if let Some(i1) = passed(d, q, i, f) {
        lemma_at_eq(p, q, k, i1);
        if i1 < i {
        } else if i1 >= q.len() || at(q, i1) == Some('|') || at(q, i1) == Some(')') {
        } else if starts_flags(q, i1) {
            shift_starts_flags(p, q, k, i1);
            shift_flags(d, p, q, k, i1 + 2, f, true, false);
            if let Some((g, j)) = flags(d, q, i1 + 2, f, true, false) {
                lemma_at_eq(p, q, k, j);
                if j < i1 + 2 || j >= q.len() {
                } else if at(q, j) == Some(')') {
                    if !(d is Oniguruma && !first) {
                        shift_row(d, p, q, k, j + 1, g, met, first);
                    }
                } else {
                    shift_enclosed(d, p, q, k, j + 1, g, met);
                    if let Some((t, k2, m)) = enclosed(d, q, j + 1, g, met) {
                        if i1 < k2 <= q.len() {
                            shift_then(d, p, q, k, k2, f, m, t);
                        }
                    }
                }
            }
        } else {
            shift_part(d, p, q, k, i1, f, met);
            if let Some((t, k2, m)) = part(d, q, i1, f, met) {
                if i1 < k2 <= q.len() {
                    shift_then(d, p, q, k, k2, f, m, t);
                }
            }
        }
    }
}

/// The rest of a row behind an item.
pub proof fn shift_then(
    d: Dialect,
    p: Quoted,
    q: Quoted,
    k: nat,
    i: nat,
    f: Flags,
    met: Met,
    t: Tree,
)
    requires
        like(p, q, k),
    ensures
        then(d, p, i + k, f, met, t) == match then(d, q, i, f, met, t) {
            Some((u, j, g, m)) => Some((u, (j + k) as nat, g, m)),
            None => None,
        },
    decreases q.len() - i, 2nat,
{
    then_is(d, p, i + k, f, met, t);
    then_is(d, q, i, f, met, t);
    lemma_like_at(p, q, k);
    shift_repeated(d, p, q, k, i, f, t);
    if let Some((u, j)) = repeated(d, q, i, f, t) {
        if i <= j <= q.len() {
            shift_row(d, p, q, k, j, f, met, false);
        }
    }
}

} // verus!
