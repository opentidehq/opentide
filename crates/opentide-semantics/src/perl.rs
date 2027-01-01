//! How the six dialects that descend from Perl's are read (specs/mir.md,
//! "Regular expressions", "What is read").
//!
//! Each function takes the place it reads from and gives the one behind what
//! it read, or `None` for a pattern that is not read.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::pattern::{Chars, Edge, How, Named, Place, among, captures, narrowest, widest};
use crate::pattern::{Part, Tree};
#[cfg(verus_keep_ghost)]
use crate::text::{digits_value, leading};
use crate::value::Text;
use crate::words::{Case, Dialect};

verus! {

/// A pattern's characters, each with whether `\Q…\E` quotes it.
pub type Quoted = Seq<(char, bool)>;

/// The flags that hold at a place of a pattern.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::struct_excessive_bools,
        reason = "each is one of the flags the specification names"
    )
)]
#[derive(Clone, Copy)]
pub struct Flags {
    /// Letter case.
    pub case: Case,
    /// `s`: "`.` takes every character".
    pub dot: bool,
    /// `m`: "`^` and `$` are the ends of a line".
    pub lines: bool,
    /// `x`: white space and comments are passed over.
    pub spaced: bool,
    /// `U`: "makes greedy lazy and lazy greedy".
    pub swapped: bool,
}

/// What was met so far.
pub ghost struct Met {
    /// How many groups were opened: "numbered from 1 by their opening
    /// parenthesis".
    pub groups: nat,
    /// The numbers of those that were closed.
    pub closed: Seq<nat>,
    /// The names, with their groups' numbers.
    pub names: Seq<(Text, nat)>,
    /// Whether the pattern refers back to a group.
    pub refers: bool,
    /// Whether it does by its number.
    pub by_number: bool,
}

/// The greatest count of a repetition.
pub open spec fn most_passes() -> nat {
    1000
}

/// Whether the dialect has look-around, `(?>…)` and references.
pub open spec fn is_backtracking(d: Dialect) -> bool {
    d is Pcre || d is Java || d is Oniguruma
}

/// The character at a place, `None` at the end and where it is quoted: such a
/// one is itself and nothing else.
pub open spec fn at(p: Quoted, i: nat) -> Option<char> {
    if i < p.len() && !p[i as int].1 {
        Some(p[i as int].0)
    } else {
        None
    }
}

/// "`\Q…\E`: the text between them, as it is written."
pub open spec fn unquoted(d: Dialect, p: Text, quoted: bool) -> Option<Quoted>
    decreases p.len(),
{
    if p.len() == 0 {
        Some(Seq::empty())
    } else {
        let one = seq![(p[0], quoted)];
        let more = p.len() > 1 && p[0] == '\\' && (d is Re2 || d is Kusto || d is Pcre
            || d is Java);
        let (now, after, rest) = if more && p[1] == (if quoted {
            'E'
        } else {
            'Q'
        }) {
            (Seq::empty(), !quoted, p.skip(2))
        } else if more && !quoted {
            (seq![(p[0], false), (p[1], false)], false, p.skip(2))
        } else {
            (one, quoted, p.skip(1))
        };
        if more && !quoted && p[1] == 'E' {
            None
        } else {
            match unquoted(d, rest, after) {
                Some(rest) => Some(now + rest),
                None => None,
            }
        }
    }
}

/// U+0009 to U+000D and U+0020.
pub open spec fn is_ignored(c: char) -> bool {
    among(Named::SpacePerl, c)
}

/// "U+0085, U+200E, U+200F, U+2028 and U+2029."
pub open spec fn is_doubtful(c: char) -> bool {
    let n = c as u32;
    n == 0x85 || n == 0x200E || n == 0x200F || n == 0x2028 || n == 0x2029
}

/// Behind a comment: "to the end of its line".
pub open spec fn behind_comment(d: Dialect, p: Quoted, i: nat) -> Option<nat>
    decreases p.len() - i,
{
    if i >= p.len() || p[i as int].0 == '\n' {
        Some(i)
    } else if d is Java && among(Named::LineEnd, p[i as int].0) {
        // "In `java`, a comment with U+000D, U+0085, U+2028 or U+2029 in it."
        None
    } else {
        behind_comment(d, p, i + 1)
    }
}

/// Behind what the flag `x` passes over.
pub open spec fn passed(d: Dialect, p: Quoted, i: nat, f: Flags) -> Option<nat>
    decreases p.len() - i,
{
    match at(p, i) {
        Some(c) if f.spaced => if is_doubtful(c) {
            None
        } else if c == '#' {
            match behind_comment(d, p, i + 1) {
                Some(j) if i < j <= p.len() => passed(d, p, j, f),
                _ => None,
            }
        } else if is_ignored(c) {
            passed(d, p, i + 1, f)
        } else {
            Some(i)
        },
        _ => Some(i),
    }
}

/// The flags of `(?i)`, `(?-s)` or `(?im-s:…)`, and where the `)` or `:` behind
/// them stands. `on` before a `-`, and `some` when one was read since.
pub open spec fn flags(d: Dialect, p: Quoted, i: nat, f: Flags, on: bool, some: bool) -> Option<
    (Flags, nat),
>
    decreases p.len() - i,
{
    match at(p, i) {
        None => None,
        Some(c) => if c == ')' || c == ':' {
            if some {
                Some((f, i))
            } else {
                None
            }
        } else if c == '-' && on {
            flags(d, p, i + 1, f, false, false)
        } else if c == 'i' {
            // "`(?i)` is `ascii` in `java` and `simple` elsewhere, and `(?-i)`
            // is `exact`."
            let case = if !on {
                Case::Exact
            } else if d is Java {
                Case::Ascii
            } else {
                Case::Simple
            };
            flags(d, p, i + 1, Flags { case, ..f }, on, true)
        } else if (c == 's' && !(d is Oniguruma)) || (c == 'm' && d is Oniguruma) {
            // "In `oniguruma` the letter `m` is the flag `s`, there is no `s`."
            flags(d, p, i + 1, Flags { dot: on, ..f }, on, true)
        } else if c == 'm' {
            flags(d, p, i + 1, Flags { lines: on, ..f }, on, true)
        } else if c == 'x' && !(d is Re2 || d is Kusto) {
            flags(d, p, i + 1, Flags { spaced: on, ..f }, on, true)
        } else if c == 'U' && (d is Re2 || d is Kusto || d is Rust) {
            flags(d, p, i + 1, Flags { swapped: on, ..f }, on, true)
        } else {
            None
        },
    }
}

/// Whether a flag, or the `-` before one, may start here.
pub open spec fn starts_flags(p: Quoted, i: nat) -> bool {
    at(p, i) == Some('(') && at(p, i + 1) == Some('?') && match at(p, i + 2) {
        Some(c) => c == 'i' || c == 'm' || c == 's' || c == 'x' || c == 'U' || c == '-',
        None => false,
    }
}

/// "A name is ASCII letters, digits and, but for `java`, `_`, and no digit
/// first": what was read of it, and the place behind the `>` that ends it.
pub open spec fn name(d: Dialect, p: Quoted, i: nat, read: Text) -> Option<(Text, nat)>
    decreases p.len() - i,
{
    match at(p, i) {
        None => None,
        Some(c) => if c == '>' {
            if read.len() > 0 {
                Some((read, i + 1))
            } else {
                None
            }
        } else if among(Named::Alpha, c) || (among(Named::Digit, c) && read.len() > 0) || (c == '_'
            && !(d is Java)) {
            name(d, p, i + 1, read.push(c))
        } else {
            None
        },
    }
}

/// The number of the group with a name.
pub open spec fn number_of(names: Seq<(Text, nat)>, name: Text) -> Option<nat>
    decreases names.len(),
{
    if names.len() == 0 {
        None
    } else if names[0].0 == name {
        Some(names[0].1)
    } else {
        number_of(names.skip(1), name)
    }
}

/// How many digits stand at a place.
pub open spec fn digits_here(p: Quoted, i: nat) -> nat
    decreases p.len() - i,
{
    match at(p, i) {
        Some(c) if '0' <= c <= '9' => 1 + digits_here(p, i + 1),
        _ => 0,
    }
}

/// The characters between two places.
pub open spec fn plain(p: Quoted, i: nat, j: nat) -> Text {
    p.subrange(i as int, j as int).map_values(|c: (char, bool)| c.0)
}

/// The counts of `{n}`, `{n,}` or `{n,m}`, and the place behind it.
pub open spec fn counts(p: Quoted, i: nat) -> Option<(nat, Option<nat>, nat)> {
    let first = i + 1 + digits_here(p, i + 1);
    if at(p, i) != Some('{') || first == i + 1 {
        None
    } else {
        let least = digits_value(plain(p, i + 1, first));
        if at(p, first) == Some('}') {
            Some((least, Some(least), first + 1))
        } else if at(p, first) != Some(',') {
            None
        } else {
            let second = first + 1 + digits_here(p, first + 1);
            if at(p, second) != Some('}') {
                None
            } else if second == first + 1 {
                Some((least, None, second + 1))
            } else {
                Some((least, Some(digits_value(plain(p, first + 1, second))), second + 1))
            }
        }
    }
}

/// A repetition's counts, whether they stand in braces, and the place behind
/// them; `None` where no repetition starts.
pub open spec fn sign(p: Quoted, i: nat) -> Option<(nat, Option<nat>, bool, nat)> {
    if at(p, i) == Some('*') {
        Some((0, None, false, i + 1))
    } else if at(p, i) == Some('+') {
        Some((1, None, false, i + 1))
    } else if at(p, i) == Some('?') {
        Some((0, Some(1), false, i + 1))
    } else {
        match counts(p, i) {
            Some((least, most, j)) => Some((least, most, true, j)),
            None => None,
        }
    }
}

/// "A `{` […] before a digit, a comma or a space."
pub open spec fn doubtful_brace(p: Quoted, i: nat) -> bool {
    at(p, i) == Some('{') && match at(p, i + 1) {
        Some(c) => '0' <= c <= '9' || c == ',' || c == ' ',
        None => false,
    }
}

/// An item with "at most one repetition".
pub open spec fn repeated(d: Dialect, p: Quoted, i: nat, f: Flags, t: Tree) -> Option<(Tree, nat)> {
    match passed(d, p, i, f) {
        None => None,
        Some(i) => match sign(p, i) {
            None => Some((t, i)),
            Some((least, most, counted, j)) => {
                let second = at(p, j);
                let lazy = second == Some('?');
                let possessive = second == Some('+') && is_backtracking(d);
                let how = if possessive {
                    How::Possessive
                } else if lazy != f.swapped {
                    How::Lazy
                } else {
                    How::Greedy
                };
                let end = if lazy || possessive {
                    j + 1
                } else {
                    j
                };
                if least > most_passes() || (most is Some && !(least <= most->0 <= most_passes())) {
                    None
                } else if d is Oniguruma && counted && (lazy || possessive) {
                    None
                } else {
                    match passed(d, p, end, f) {
                        // "A repetition of a repetition."
                        Some(k) if !(at(p, k) == Some('*') || at(p, k) == Some('+') || at(p, k)
                            == Some('?') || doubtful_brace(p, k)) => Some(
                            (
                                Tree::Repeat(
                                    Box::new(t),
                                    least,
                                    most,
                                    how,
                                    d is Re2 || d is Kusto || d is Rust,
                                ),
                                k,
                            ),
                        ),
                        _ => None,
                    }
                }
            },
        },
    }
}

/// One character under a letter case.
pub open spec fn one(c: char, case: Case) -> Tree {
    Tree::One(seq![Part { of: Chars::Range(c, c), negated: false, case }], false)
}

/// A named set, or what is not in it.
pub open spec fn set(of: Named, negated: bool) -> Part {
    Part { of: Chars::Of(of), negated, case: Case::Exact }
}

/// "A general category in its short form."
pub open spec fn is_category(first: char, second: Option<char>) -> bool {
    match second {
        None => first == 'L' || first == 'M' || first == 'N' || first == 'P' || first == 'S'
            || first == 'Z' || first == 'C',
        Some(c) => match first {
            'L' => c == 'u' || c == 'l' || c == 't' || c == 'm' || c == 'o',
            'M' => c == 'n' || c == 'c' || c == 'e',
            'N' => c == 'd' || c == 'l' || c == 'o',
            'P' => c == 'c' || c == 'd' || c == 's' || c == 'e' || c == 'i' || c == 'f' || c == 'o',
            'S' => c == 'm' || c == 'c' || c == 'k' || c == 'o',
            'Z' => c == 's' || c == 'l' || c == 'p',
            'C' => c == 'c' || c == 'f',
            _ => false,
        },
    }
}

/// The property behind `\p` or `\P`, and the place behind it.
pub open spec fn property(d: Dialect, p: Quoted, i: nat, f: Flags, negated: bool) -> Option<
    (Part, nat),
> {
    let braces = at(p, i) == Some('{');
    let (first, second, end) = if !braces {
        (at(p, i), None, i + 1)
    } else if at(p, i + 2) == Some('}') {
        (at(p, i + 1), None, i + 3)
    } else {
        (at(p, i + 1), at(p, i + 2), i + 4)
    };
    // "Under `exact` only; braces are REQUIRED in `oniguruma`."
    if !(f.case is Exact) || (!braces && d is Oniguruma) || first is None || (end == i + 4 && (
    second is None || at(p, i + 3) != Some('}'))) || !is_category(first->0, second) {
        None
    } else {
        Some((set(Named::Category(first->0, second), negated), end as nat))
    }
}

/// The set that `\d` and its like stand for in a dialect.
pub open spec fn letter_set(d: Dialect, c: char, f: Flags) -> Option<Named> {
    match c {
        'd' => Some(
            if d is Rust || d is Kusto {
                Named::UnicodeDigit
            } else {
                Named::Digit
            },
        ),
        'w' => Some(
            if d is Rust || d is Kusto {
                Named::UnicodeWord
            } else if d is Re2 && f.case is Simple {
                // "In `re2`, `\w` under `simple` holds U+017F and U+212A."
                Named::WordFolded
            } else {
                Named::Word
            },
        ),
        's' => Some(
            if d is Rust || d is Kusto {
                Named::UnicodeSpace
            } else if d is Re2 {
                Named::SpaceRe2
            } else {
                Named::SpacePerl
            },
        ),
        'h' if d is Pcre || d is Java => Some(Named::Horizontal),
        'v' if d is Pcre || d is Java => Some(Named::Vertical),
        _ => None,
    }
}

/// The small letter of `D`, `W`, `S`, `H` and `V`.
pub open spec fn small(c: char) -> Option<char> {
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
pub open spec fn set_escape(d: Dialect, p: Quoted, i: nat, f: Flags) -> Option<
    Option<(Part, nat)>,
> {
    match at(p, i) {
        None => Some(None),
        Some(c) => if c == 'p' || c == 'P' {
            match property(d, p, i + 1, f, c == 'P') {
                Some(found) => Some(Some(found)),
                None => None,
            }
        } else if small(c) is Some {
            // "For every other character."
            match letter_set(d, small(c)->0, f) {
                Some(of) => Some(Some((set(of, true), i + 1))),
                None => Some(None),
            }
        } else {
            match letter_set(d, c, f) {
                Some(of) => Some(Some((set(of, false), i + 1))),
                None => Some(None),
            }
        },
    }
}

/// The number of a hexadecimal digit.
pub open spec fn hex(c: char) -> nat {
    if '0' <= c <= '9' {
        (c as nat - 48) as nat
    } else if 'A' <= c <= 'F' {
        (c as nat - 55) as nat
    } else {
        (c as nat - 87) as nat
    }
}

/// How many hexadecimal digits stand at a place.
pub open spec fn hex_here(p: Quoted, i: nat) -> nat
    decreases p.len() - i,
{
    match at(p, i) {
        Some(c) if among(Named::Xdigit, c) => 1 + hex_here(p, i + 1),
        _ => 0,
    }
}

/// The number that some of them write.
pub open spec fn hex_value(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        16 * hex_value(s.drop_last()) + hex(s.last())
    }
}

/// Whether a number is a character's.
pub open spec fn is_scalar(n: nat) -> bool {
    n < 0xD800 || 0xE000 <= n <= 0x10FFFF
}

/// The character with a number, `many` digits from a place on.
pub open spec fn numbered(p: Quoted, i: nat, many: nat) -> Option<char> {
    let n = hex_value(plain(p, i, i + many));
    if hex_here(p, i) >= many && is_scalar(n) {
        Some(n as u32 as char)
    } else {
        None
    }
}

/// The character that an escape stands for, `i` behind its `\`, and the place
/// behind it.
pub open spec fn character(d: Dialect, p: Quoted, i: nat, inside: bool) -> Option<(char, nat)> {
    match at(p, i) {
        None => None,
        Some(c) => if c == 'a' {
            Some(('\u{7}', i + 1))
        } else if c == 'f' {
            Some(('\u{c}', i + 1))
        } else if c == 'n' {
            Some(('\n', i + 1))
        } else if c == 'r' {
            Some(('\r', i + 1))
        } else if c == 't' {
            Some(('\t', i + 1))
        } else if c == 'v' && (d is Re2 || d is Kusto || d is Rust || d is Oniguruma) {
            Some(('\u{b}', i + 1))
        } else if c == 'e' && is_backtracking(d) {
            Some(('\u{1b}', i + 1))
        } else if c == 'b' && inside && (d is Pcre || d is Oniguruma) {
            Some(('\u{8}', i + 1))
        } else if c == 'x' && !(d is Oniguruma) && at(p, i + 1) == Some('{') {
            let many = hex_here(p, i + 2);
            match numbered(p, i + 2, many) {
                Some(c) if 1 <= many <= 8 && at(p, i + 2 + many) == Some('}') => Some(
                    (c, i + 3 + many),
                ),
                _ => None,
            }
        } else if c == 'x' || (c == 'u' && (d is Java || d is Rust || d is Oniguruma)) {
            let many = if c == 'x' {
                2nat
            } else {
                4nat
            };
            match numbered(p, i + 1, many) {
                // "In `oniguruma` up to 7F."
                Some(c) if !(d is Oniguruma && c > '\u{7f}') => Some((c, i + 1 + many)),
                _ => None,
            }
        } else if ' ' <= c <= '~' && !among(Named::Alnum, c) && c != '<' && c != '>' {
            Some((c, i + 1))
        } else {
            None
        },
    }
}

/// The class of a name between `[:` and `:]`.
pub open spec fn posix_named(name: Text) -> Option<Named> {
    if name == "alpha"@ {
        Some(Named::Alpha)
    } else if name == "digit"@ {
        Some(Named::Digit)
    } else if name == "alnum"@ {
        Some(Named::Alnum)
    } else if name == "upper"@ {
        Some(Named::Upper)
    } else if name == "lower"@ {
        Some(Named::Lower)
    } else if name == "space"@ {
        Some(Named::SpacePerl)
    } else if name == "blank"@ {
        Some(Named::Blank)
    } else if name == "punct"@ {
        Some(Named::Punct)
    } else if name == "xdigit"@ {
        Some(Named::Xdigit)
    } else if name == "word"@ {
        Some(Named::Word)
    } else if name == "cntrl"@ {
        Some(Named::Cntrl)
    } else if name == "graph"@ {
        Some(Named::Graph)
    } else if name == "print"@ {
        Some(Named::Print)
    } else {
        None
    }
}

/// How many small letters stand at a place.
pub open spec fn small_here(p: Quoted, i: nat) -> nat
    decreases p.len() - i,
{
    match at(p, i) {
        Some(c) if 'a' <= c <= 'z' => 1 + small_here(p, i + 1),
        _ => 0,
    }
}

/// `[:alpha:]` and its like, at its `[`.
pub open spec fn posix(d: Dialect, p: Quoted, i: nat, f: Flags) -> Option<(Part, nat)> {
    let negated = at(p, i + 2) == Some('^');
    let start = if negated {
        i + 3
    } else {
        i + 2
    };
    let end = start + small_here(p, start);
    match posix_named(plain(p, start, end)) {
        // "`[:^alpha:]` under `exact`", and none in `pcre` and `kusto`.
        Some(of) if at(p, end) == Some(':') && at(p, end + 1) == Some(']') && !(negated && (
        d is Pcre || d is Kusto || !(f.case is Exact))) => {
            let part = if !(d is Pcre) {
                // "`[:…:]` is folded in `re2`, `rust` and `kusto`."
                Part { of: Chars::Of(of), negated, case: f.case }
            } else if !(f.case is Exact) && (of is Upper || of is Lower) {
                set(Named::Alpha, false)
            } else {
                set(of, false)
            };
            Some((part, end + 2))
        },
        _ => None,
    }
}

/// What stands at a place of a class.
pub ghost enum Member {
    /// A set.
    Part(Part),
    /// A character.
    Is(char),
}

/// A member of a class, and the place behind it.
pub open spec fn member(d: Dialect, p: Quoted, i: nat, f: Flags) -> Option<(Member, nat)> {
    if i >= p.len() {
        None
    } else {
        match at(p, i) {
            // A quoted character is itself, "not in a class in `re2`
            // and `kusto`".
            None => if d is Re2 || d is Kusto {
                None
            } else {
                Some((Member::Is(p[i as int].0), i + 1))
            },
            Some(c) => if c == '[' && at(p, i + 1) == Some(':') && !(d is Java || d is Oniguruma) {
                match posix(d, p, i, f) {
                    Some((part, j)) => Some((Member::Part(part), j)),
                    None => None,
                }
            } else if c == '[' && (!(d is Re2 || d is Kusto || d is Pcre) || at(p, i + 1) == Some(
                '.',
            ) || at(p, i + 1) == Some('=')) {
                None
            } else if c == '\\' {
                match set_escape(d, p, i + 1, f) {
                    None => None,
                    Some(Some((part, j))) => Some((Member::Part(part), j)),
                    Some(None) => match character(d, p, i + 1, true) {
                        Some((c, j)) => Some((Member::Is(c), j)),
                        None => None,
                    },
                }
            } else if (c == '&' || c == '~') && at(p, i + 1) == Some(c) && !(d is Re2
                || d is Pcre) {
                None
            } else if f.spaced && (is_doubtful(c) || ((d is Java || d is Rust) && (is_ignored(c)
                || c == '#'))) {
                None
            } else {
                Some((Member::Is(c), i + 1))
            },
        }
    }
}

/// Whether a hyphen stands "between members".
pub open spec fn stray_hyphen(p: Quoted, i: nat, first: bool) -> bool {
    at(p, i) == Some('-') && ((!first && at(p, i + 1) != Some(']')) || at(p, i + 1) == Some('-'))
}

/// A member of a class or a range, and the place behind it.
pub open spec fn piece(d: Dialect, p: Quoted, i: nat, f: Flags) -> Option<(Part, nat)> {
    match member(d, p, i, f) {
        None => None,
        Some((low, j)) => {
            let ranges = at(p, j) == Some('-') && at(p, j + 1) != Some(']');
            match low {
                Member::Part(part) => if ranges {
                    None
                } else {
                    Some((part, j))
                },
                Member::Is(c) => if !ranges {
                    Some((Part { of: Chars::Range(c, c), negated: false, case: f.case }, j))
                } else if at(p, j + 1) == Some('[') || at(p, j + 1) == Some('-') {
                    None
                } else {
                    match member(d, p, j + 1, f) {
                        Some((Member::Is(high), k)) if c <= high => Some(
                            (Part { of: Chars::Range(c, high), negated: false, case: f.case }, k),
                        ),
                        _ => None,
                    }
                },
            }
        },
    }
}

/// The members of a class up to its `]`, whether one is a `[:…:]`, and the place
/// behind it.
pub open spec fn pieces(d: Dialect, p: Quoted, i: nat, f: Flags, first: bool) -> Option<
    (Seq<Part>, bool, nat),
>
    decreases p.len() - i,
{
    if !first && at(p, i) == Some(']') {
        Some((Seq::empty(), false, i + 1))
    } else if i >= p.len() || stray_hyphen(p, i, first) {
        None
    } else {
        match piece(d, p, i, f) {
            Some((part, j)) if i < j <= p.len() => match pieces(d, p, j, f, false) {
                Some((rest, posix, k)) => Some(
                    (
                        seq![part] + rest,
                        posix || (at(p, i) == Some('[') && at(p, i + 1) == Some(':')),
                        k,
                    ),
                ),
                None => None,
            },
            _ => None,
        }
    }
}

/// Whether a part is a negated set of `\D` and its like.
pub open spec fn is_other(part: Part) -> bool {
    part.negated && (part.of matches Chars::Of(of) && !(of is Category))
}

/// Whether one of some parts is.
pub open spec fn has_other(parts: Seq<Part>) -> bool {
    exists|k: int| 0 <= k < parts.len() && is_other(#[trigger] parts[k])
}

/// Whether one of some parts ends past U+007F.
pub open spec fn has_wide(parts: Seq<Part>) -> bool {
    exists|k: int|
        0 <= k < parts.len() && ((#[trigger] parts[k]).of matches Chars::Range(_, high) && high
            > '\u{7f}')
}

/// A class behind its `[`.
pub open spec fn class(d: Dialect, p: Quoted, i: nat, f: Flags) -> Option<(Tree, nat)> {
    let negated = at(p, i) == Some('^');
    let start = if negated {
        i + 1
    } else {
        i
    };
    if at(p, start) == Some(']') && (d is Java || d is Oniguruma || d is Kusto) {
        None
    } else {
        match pieces(d, p, start, f, true) {
            None => None,
            Some((parts, posix, j)) => {
                // "In `pcre`, `[:…:]` beside `\D`, `\W`, `\S`, `\H` or `\V`; in
                // `oniguruma`, a character past U+007F without regard to letter
                // case."
                let mixed = d is Pcre && posix && has_other(parts);
                let wide = d is Oniguruma && !(f.case is Exact) && has_wide(parts);
                if mixed || wide {
                    None
                } else {
                    Some((Tree::One(parts, negated), j))
                }
            },
        }
    }
}

/// What `^`, `$` and `\Z` are.
pub open spec fn start_of(d: Dialect, f: Flags) -> Place {
    match d {
        Dialect::Oniguruma => Place::LineStart,
        _ if !f.lines => Place::Start,
        Dialect::Pcre => Place::LineStart,
        Dialect::Java => Place::JavaLineStart,
        _ => Place::AfterNewline,
    }
}

/// `$`.
pub open spec fn end_of(d: Dialect, f: Flags) -> Place {
    match d {
        Dialect::Oniguruma => Place::RubyLineEnd,
        Dialect::Java => if f.lines {
            Place::JavaLineEnd
        } else {
            Place::LastLineEnd
        },
        _ if f.lines => Place::BeforeNewline,
        Dialect::Pcre => Place::LastNewline,
        _ => Place::End,
    }
}

/// What `\b` is an edge of.
pub open spec fn edge_of(d: Dialect) -> Edge {
    match d {
        Dialect::Java => Edge::Java,
        Dialect::Rust => Edge::Unicode,
        Dialect::Oniguruma => Edge::NoJoiner,
        _ => Edge::Ascii,
    }
}

/// The place an escape stands for.
pub open spec fn place_escape(d: Dialect, p: Quoted, i: nat) -> Option<Place> {
    let edge = at(p, i + 1) != Some('{');
    match at(p, i) {
        Some('A') => Some(Place::Start),
        Some('z') => Some(Place::End),
        Some('Z') if d is Java => Some(Place::LastLineEnd),
        Some('Z') if is_backtracking(d) => Some(Place::LastNewline),
        Some('b') if edge => Some(Place::Edge(edge_of(d), true)),
        Some('B') if edge && !(d is Re2) => Some(Place::Edge(edge_of(d), false)),
        _ => None,
    }
}

/// The group that `\1` or `\k<name>` refers to, `i` behind the `\`:
/// `Some(None)` when it is no reference.
pub open spec fn reference(d: Dialect, p: Quoted, i: nat, met: Met) -> Option<Option<(nat, nat)>> {
    match at(p, i) {
        Some(c) if is_backtracking(d) && '1' <= c <= '9' => {
            let number = (c as nat - 48) as nat;
            if digits_here(p, i + 1) == 0 && met.closed.contains(number) {
                Some(Some((number, i + 1)))
            } else {
                None
            }
        },
        Some('k') if is_backtracking(d) && at(p, i + 1) == Some('<') => match name(
            d,
            p,
            i + 2,
            Seq::empty(),
        ) {
            Some((name, j)) => match number_of(met.names, name) {
                Some(number) if met.closed.contains(number) => Some(Some((number, j))),
                _ => None,
            },
            None => None,
        },
        _ => Some(None),
    }
}

/// An item that starts with `\`, `i` behind it.
pub open spec fn escape(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met) -> Option<
    (Tree, nat, Met),
> {
    match set_escape(d, p, i, f) {
        None => None,
        Some(Some((part, j))) => Some((Tree::One(seq![part], false), j, met)),
        Some(None) => match place_escape(d, p, i) {
            Some(place) => Some((Tree::At(place), i + 1, met)),
            None => match reference(d, p, i, met) {
                None => None,
                Some(Some((number, j))) => Some(
                    (
                        Tree::Back(number, f.case),
                        j,
                        Met {
                            refers: true,
                            by_number: met.by_number || at(p, i) != Some('k'),
                            ..met
                        },
                    ),
                ),
                Some(None) => match character(d, p, i, false) {
                    Some((c, j)) => Some((one(c, f.case), j, met)),
                    None => None,
                },
            },
        },
    }
}

/// An item that is no group.
pub open spec fn item(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met) -> Option<
    (Tree, nat, Met),
> {
    if i >= p.len() {
        None
    } else {
        match at(p, i) {
            None => Some((one(p[i as int].0, f.case), i + 1, met)),
            Some(c) => if c == '[' {
                match class(d, p, i + 1, f) {
                    Some((t, j)) => Some((t, j, met)),
                    None => None,
                }
            } else if c == '\\' {
                escape(d, p, i + 1, f, met)
            } else if c == '.' {
                let all_but = if f.dot {
                    Seq::empty()
                } else if d is Java {
                    seq![set(Named::LineEnd, false)]
                } else {
                    seq![Part { of: Chars::Range('\n', '\n'), negated: false, case: Case::Exact }]
                };
                Some((Tree::One(all_but, true), i + 1, met))
            } else if c == '^' {
                Some((Tree::At(start_of(d, f)), i + 1, met))
            } else if c == '$' {
                Some((Tree::At(end_of(d, f)), i + 1, met))
            } else if c == '*' || c == '+' || c == '?' {
                // "A repetition […] of nothing."
                None
            } else if c == '{' && (d is Java || d is Rust || doubtful_brace(p, i)) {
                None
            } else {
                Some((one(c, f.case), i + 1, met))
            },
        }
    }
}

/// What a parenthesis opens.
pub ghost enum Opened {
    /// `(?:`.
    Plain,
    /// `(?=`, `(?!`.
    Ahead(bool),
    /// `(?<=`, `(?<!`.
    Behind(bool),
    /// `(?>`.
    Atomic,
    /// `(`, `(?<name>`.
    Group(Option<Text>),
}

/// What the parenthesis at a place opens, and the place behind that.
pub open spec fn opened(d: Dialect, p: Quoted, i: nat) -> Option<(Opened, nat)> {
    let (first, second, third) = (at(p, i + 1), at(p, i + 2), at(p, i + 3));
    if first == Some('*') {
        None
    } else if first != Some('?') {
        Some((Opened::Group(None), i + 1))
    } else if second == Some(':') {
        Some((Opened::Plain, i + 3))
    } else if is_backtracking(d) && second == Some('=') {
        Some((Opened::Ahead(false), i + 3))
    } else if is_backtracking(d) && second == Some('!') {
        Some((Opened::Ahead(true), i + 3))
    } else if is_backtracking(d) && second == Some('>') {
        Some((Opened::Atomic, i + 3))
    } else if is_backtracking(d) && second == Some('<') && third == Some('=') {
        Some((Opened::Behind(false), i + 4))
    } else if is_backtracking(d) && second == Some('<') && third == Some('!') {
        Some((Opened::Behind(true), i + 4))
    } else {
        let start = if second == Some('<') {
            Some(i + 3)
        } else if second == Some('P') && third == Some('<') && (d is Re2 || d is Kusto || d is Pcre
            || d is Rust) {
            Some(i + 4)
        } else {
            None
        };
        match start {
            Some(start) => match name(d, p, start as nat, Seq::empty()) {
                Some((name, j)) => Some((Opened::Group(Some(name)), j)),
                None => None,
            },
            None => None,
        }
    }
}

/// What was met once a group is opened: "no two groups share" a name.
pub open spec fn opening(of: Opened, met: Met) -> Option<Met> {
    match of {
        Opened::Group(None) => Some(Met { groups: met.groups + 1, ..met }),
        Opened::Group(Some(name)) => if number_of(met.names, name) is Some {
            None
        } else {
            Some(
                Met {
                    groups: met.groups + 1,
                    names: met.names.push((name, met.groups + 1)),
                    ..met
                },
            )
        },
        _ => Some(met),
    }
}

/// A group, `number` being how many were open or closed before it.
pub open spec fn closing(of: Opened, number: nat, t: Tree, met: Met) -> Option<(Tree, Met)> {
    match of {
        Opened::Plain => Some((t, met)),
        Opened::Ahead(negated) => Some((Tree::Ahead(Box::new(t), negated), met)),
        Opened::Behind(negated) => match widest(t) {
            Some(most) => Some((Tree::Behind(Box::new(t), negated, narrowest(t), most), met)),
            None => None,
        },
        Opened::Atomic => Some((Tree::Atomic(Box::new(t)), met)),
        Opened::Group(_) => Some(
            (
                Tree::Group(Some(number + 1), Box::new(t)),
                Met { closed: met.closed.push(number + 1), ..met },
            ),
        ),
    }
}

/// Alternatives.
#[verifier::opaque_outside_module]
pub open spec fn alternatives(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met) -> Option<
    (Tree, nat, Met),
>
    decreases p.len() - i, 2nat,
{
    match row(d, p, i, f, met, true) {
        None => None,
        Some((a, j, f, met)) => if at(p, j) != Some('|') {
            Some((a, j, met))
        } else if j < i {
            None
        } else {
            // A flag holds "to the end of the group", in what follows too.
            match alternatives(d, p, j + 1, f, met) {
                Some((b, k, met)) => Some((Tree::Either(Box::new(a), Box::new(b)), k, met)),
                None => None,
            }
        },
    }
}

/// What stands before the `)` of a group, and the place behind that.
#[verifier::opaque_outside_module]
pub open spec fn enclosed(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met) -> Option<
    (Tree, nat, Met),
>
    decreases p.len() - i, 3nat,
{
    match alternatives(d, p, i, f, met) {
        Some((t, k, met)) if at(p, k) == Some(')') => Some((t, k + 1, met)),
        _ => None,
    }
}

/// A group or another item.
#[verifier::opaque_outside_module]
pub open spec fn part(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met) -> Option<(Tree, nat, Met)>
    decreases p.len() - i, 0nat,
{
    if at(p, i) != Some('(') {
        item(d, p, i, f, met)
    } else {
        match opened(d, p, i) {
            Some((of, j)) if i < j <= p.len() => match opening(of, met) {
                None => None,
                Some(within) => match enclosed(d, p, j, f, within) {
                    Some((t, k, after)) => match closing(of, met.groups, t, after) {
                        Some((t, met)) => Some((t, k, met)),
                        None => None,
                    },
                    None => None,
                },
            },
            _ => None,
        }
    }
}

/// A row of items, `first` when none was read yet, and the flags at its end.
#[verifier::opaque_outside_module]
pub open spec fn row(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met, first: bool) -> Option<
    (Tree, nat, Flags, Met),
>
    decreases p.len() - i, 1nat,
{
    match passed(d, p, i, f) {
        None => None,
        Some(i1) => if i1 < i {
            None
        } else if i1 >= p.len() || at(p, i1) == Some('|') || at(p, i1) == Some(')') {
            Some((Tree::Empty, i1, f, met))
        } else if starts_flags(p, i1) {
            match flags(d, p, i1 + 2, f, true, false) {
                None => None,
                Some((g, j)) => if j < i1 + 2 || j >= p.len() {
                    None
                } else if at(p, j) == Some(')') {
                    // "Flags without a colon stand first in their alternative."
                    if d is Oniguruma && !first {
                        None
                    } else {
                        row(d, p, j + 1, g, met, first)
                    }
                } else {
                    match enclosed(d, p, j + 1, g, met) {
                        Some((t, k, met)) if i1 < k <= p.len() => then(d, p, k, f, met, t),
                        _ => None,
                    }
                },
            }
        } else {
            match part(d, p, i1, f, met) {
                Some((t, k, met)) if i1 < k <= p.len() => then(d, p, k, f, met, t),
                _ => None,
            }
        },
    }
}

/// The rest of a row behind an item: its repetition, and more items.
#[verifier::opaque_outside_module]
pub open spec fn then(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met, t: Tree) -> Option<
    (Tree, nat, Flags, Met),
>
    decreases p.len() - i, 2nat,
{
    match repeated(d, p, i, f, t) {
        Some((t, j)) if i <= j <= p.len() => match row(d, p, j, f, met, false) {
            Some((rest, k, f, met)) => Some((Tree::Row(Box::new(t), Box::new(rest)), k, f, met)),
            None => None,
        },
        _ => None,
    }
}

// These five are hidden from other modules, since a solver follows each into
// the others. What each is, a lemma says.
/// What `alternatives` is.
pub proof fn alternatives_is(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met)
    ensures
        alternatives(d, p, i, f, met) == ({
            match row(d, p, i, f, met, true) {
                None => None,
                Some((a, j, f, met)) => if at(p, j) != Some('|') {
                    Some((a, j, met))
                } else if j < i {
                    None
                } else {
                    match alternatives(d, p, j + 1, f, met) {
                        Some((b, k, met)) => Some((Tree::Either(Box::new(a), Box::new(b)), k, met)),
                        None => None,
                    }
                },
            }
        }),
{
}

/// What `enclosed` is.
pub proof fn enclosed_is(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met)
    ensures
        enclosed(d, p, i, f, met) == ({
            match alternatives(d, p, i, f, met) {
                Some((t, k, met)) if at(p, k) == Some(')') => Some((t, k + 1, met)),
                _ => None,
            }
        }),
{
}

/// What `part` is.
pub proof fn part_is(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met)
    ensures
        part(d, p, i, f, met) == ({
            if at(p, i) != Some('(') {
                item(d, p, i, f, met)
            } else {
                match opened(d, p, i) {
                    Some((of, j)) if i < j <= p.len() => match opening(of, met) {
                        None => None,
                        Some(within) => match enclosed(d, p, j, f, within) {
                            Some((t, k, after)) => match closing(of, met.groups, t, after) {
                                Some((t, met)) => Some((t, k, met)),
                                None => None,
                            },
                            None => None,
                        },
                    },
                    _ => None,
                }
            }
        }),
{
}

/// What `row` is.
pub proof fn row_is(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met, first: bool)
    ensures
        row(d, p, i, f, met, first) == ({
            match passed(d, p, i, f) {
                None => None,
                Some(i1) => if i1 < i {
                    None
                } else if i1 >= p.len() || at(p, i1) == Some('|') || at(p, i1) == Some(')') {
                    Some((Tree::Empty, i1, f, met))
                } else if starts_flags(p, i1) {
                    match flags(d, p, i1 + 2, f, true, false) {
                        None => None,
                        Some((g, j)) => if j < i1 + 2 || j >= p.len() {
                            None
                        } else if at(p, j) == Some(')') {
                            if d is Oniguruma && !first {
                                None
                            } else {
                                row(d, p, j + 1, g, met, first)
                            }
                        } else {
                            match enclosed(d, p, j + 1, g, met) {
                                Some((t, k, met)) if i1 < k <= p.len() => then(d, p, k, f, met, t),
                                _ => None,
                            }
                        },
                    }
                } else {
                    match part(d, p, i1, f, met) {
                        Some((t, k, met)) if i1 < k <= p.len() => then(d, p, k, f, met, t),
                        _ => None,
                    }
                },
            }
        }),
{
}

/// What `then` is.
pub proof fn then_is(d: Dialect, p: Quoted, i: nat, f: Flags, met: Met, t: Tree)
    ensures
        then(d, p, i, f, met, t) == ({
            match repeated(d, p, i, f, t) {
                Some((t, j)) if i <= j <= p.len() => match row(d, p, j, f, met, false) {
                    Some((rest, k, f, met)) => Some(
                        (Tree::Row(Box::new(t), Box::new(rest)), k, f, met),
                    ),
                    None => None,
                },
                _ => None,
            }
        }),
{
}

/// Whether a lazy repetition stands somewhere in it.
pub open spec fn has_lazy(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) | Tree::Both(a, b) => has_lazy(*a) || has_lazy(*b),
        Tree::Repeat(a, _, _, how, _) => how is Lazy || has_lazy(*a),
        Tree::Group(_, a)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _)
        | Tree::Not(a) => has_lazy(*a),
        _ => false,
    }
}

/// Whether it holds "a group that a repetition holds already".
pub open spec fn repeats_group(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) | Tree::Both(a, b) => repeats_group(*a)
            || repeats_group(*b),
        Tree::Repeat(a, _, _, _, _) => captures(*a) > 0 || repeats_group(*a),
        Tree::Group(_, a)
        | Tree::Atomic(a)
        | Tree::Ahead(a, _)
        | Tree::Behind(a, _, _, _)
        | Tree::Not(a) => repeats_group(*a),
        _ => false,
    }
}

/// Whether "engines, their versions or their documentation" agree on a
/// repetition of something.
pub open spec fn may_repeat(d: Dialect, a: Tree, least: nat, most: Option<nat>, how: How) -> bool {
    let held = captures(a) > 0;
    // "Two passes or more are allowed."
    let repeated = most != Some(0nat) && most != Some(1nat);
    // "Something repeated that can be empty."
    let empty = repeated && narrowest(a) == 0;
    &&& !(a is At || a is Ahead || a is Behind)
    &&& !(held && most == Some(0nat))
    &&& d is Java ==> {
        &&& !(how is Possessive && (held || least > 1))
        &&& !(repeated && (captures(a) > 1 || repeats_group(a)))
        &&& !(empty && held && widest(a) == Some(0nat))
    }
    &&& !(empty && (most is Some || least > 1))
    &&& (d is Re2 || d is Kusto || d is Rust) ==> !(empty && has_lazy(a))
    &&& d is Oniguruma ==> !(empty && held)
}

/// Whether each alternative of a look behind has a fixed length.
pub open spec fn fixed(t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Either(a, b) => widest(*a) == Some(narrowest(*a)) && fixed(*b),
        _ => widest(t) == Some(narrowest(t)),
    }
}

/// Whether engines agree on a tree.
pub open spec fn agreed(d: Dialect, t: Tree) -> bool
    decreases t,
{
    match t {
        Tree::Row(a, b) | Tree::Either(a, b) => agreed(d, *a) && agreed(d, *b),
        Tree::Group(_, a) => agreed(d, *a),
        Tree::Repeat(a, least, most, how, _) => agreed(d, *a) && may_repeat(
            d,
            *a,
            least,
            most,
            how,
        ),
        Tree::Atomic(a) => agreed(d, *a) && (d is Java ==> captures(*a) == 0),
        Tree::Ahead(a, negated) => agreed(d, *a) && (negated || d is Java ==> captures(*a) == 0),
        Tree::Behind(a, _, _, _) => agreed(d, *a) && captures(*a) == 0 && (d is Java || fixed(*a)),
        _ => true,
    }
}

/// Which groups of a pattern capture.
pub ghost enum Kept {
    /// All.
    All,
    /// Those with a name.
    Named,
    /// None.
    None,
}

/// The number under which a group captures: that of its place among those that
/// do.
pub open spec fn kept(of: Kept, names: Seq<(Text, nat)>, number: nat) -> Option<nat> {
    match of {
        Kept::All => Some(number),
        Kept::Named => named_place(names, number),
        Kept::None => None,
    }
}

/// The place of a group among those with a name, from 1.
pub open spec fn named_place(names: Seq<(Text, nat)>, number: nat) -> Option<nat>
    decreases names.len(),
{
    if names.len() == 0 {
        None
    } else if names.last().1 == number {
        Some(names.len())
    } else {
        named_place(names.drop_last(), number)
    }
}

/// A tree in which only some groups capture.
pub open spec fn keeping(of: Kept, names: Seq<(Text, nat)>, t: Tree) -> Tree
    decreases t,
{
    match t {
        Tree::Back(number, case) => match kept(of, names, number) {
            Some(number) => Tree::Back(number, case),
            None => t,
        },
        Tree::Row(a, b) => Tree::Row(
            Box::new(keeping(of, names, *a)),
            Box::new(keeping(of, names, *b)),
        ),
        Tree::Either(a, b) => Tree::Either(
            Box::new(keeping(of, names, *a)),
            Box::new(keeping(of, names, *b)),
        ),
        Tree::Group(number, a) => Tree::Group(
            match number {
                Some(number) => kept(of, names, number),
                None => None,
            },
            Box::new(keeping(of, names, *a)),
        ),
        Tree::Repeat(a, least, most, how, once) => Tree::Repeat(
            Box::new(keeping(of, names, *a)),
            least,
            most,
            how,
            once,
        ),
        Tree::Atomic(a) => Tree::Atomic(Box::new(keeping(of, names, *a))),
        Tree::Ahead(a, negated) => Tree::Ahead(Box::new(keeping(of, names, *a)), negated),
        Tree::Behind(a, negated, least, most) => Tree::Behind(
            Box::new(keeping(of, names, *a)),
            negated,
            least,
            most,
        ),
        _ => t,
    }
}

/// A pattern that was read.
pub ghost struct Pattern {
    /// Its tree.
    pub tree: Tree,
    /// How many groups capture.
    pub groups: nat,
    /// The names, with their groups' numbers.
    pub names: Seq<(Text, nat)>,
}

/// A pattern of one of these six dialects. `seen` says that what a group holds
/// is asked for.
pub open spec fn read_perl(d: Dialect, p: Text, f: Flags, seen: bool) -> Option<Pattern> {
    match unquoted(d, p, false) {
        None => None,
        Some(q) => match alternatives(
            d,
            q,
            0,
            f,
            Met {
                groups: 0,
                closed: Seq::empty(),
                names: Seq::empty(),
                refers: false,
                by_number: false,
            },
        ) {
            Some((t, end, met)) if end >= q.len() => {
                // "Wherever nothing asks what a group holds, `(…)` and
                // `(?<name>…)` are read as `(?:…)`, unless the pattern refers
                // back to a group."
                let of = if !seen && !met.refers {
                    Kept::None
                } else if d is Oniguruma && met.names.len() > 0 {
                    // "In `oniguruma`, one without a name captures only where
                    // none has a name."
                    Kept::Named
                } else {
                    Kept::All
                };
                let tree = keeping(of, met.names, t);
                // "`\1` where a group has a name."
                if !agreed(d, tree) || (of is Named && met.by_number) {
                    None
                } else {
                    Some(
                        match of {
                            Kept::None => Pattern { tree, groups: 0, names: Seq::empty() },
                            Kept::Named => Pattern {
                                tree,
                                groups: met.names.len(),
                                names: Seq::new(
                                    met.names.len(),
                                    |i: int| (met.names[i].0, (i + 1) as nat),
                                ),
                            },
                            Kept::All => Pattern { tree, groups: met.groups, names: met.names },
                        },
                    )
                }
            },
            _ => None,
        },
    }
}

} // verus!
