//! The functions of several values: `mvindex`, `mvcount`, `mvjoin`, `mvappend`,
//! `mvsort`, `mvdedup`, `mvzip`, `mvfind` and `split`.
//!
//! A value of several is a list of the module; "a list of one value is that value,
//! and an empty one nothing" (`specs/mir.md`, "Values").
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain as parts;
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::values::{Made, Ty, as_text_of, written_text, written_whole};
#[cfg(verus_keep_ghost)]
use super::{gone, items, made_number, many, nothing, several, text_given, text_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, joined, regex_matches, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

verus! {

/// Whether a name is one of this file's.
pub open spec fn is_one(name: Text) -> bool {
    ||| name == "mvindex"@
    ||| name == "mvcount"@
    ||| name == "mvjoin"@
    ||| name == "mvappend"@
    ||| name == "mvsort"@
    ||| name == "mvdedup"@
    ||| name == "mvzip"@
    ||| name == "mvfind"@
    ||| name == "split"@
}

/// A call of one of them.
pub(in crate::spl) open spec fn given(
    name: Text,
    args: Seq<Made>,
    written: Seq<parts::Expr>,
) -> Option<Made> {
    let n = args.len();
    if name == "mvindex"@ && n == 2 {
        match written_whole(written[1]) {
            Some(at) => Some(element(args[0], at)),
            None => None,
        }
    } else if name == "mvindex"@ && n == 3 {
        match (written_whole(written[1]), written_whole(written[2])) {
            (Some(first), Some(last)) => elements(args[0], first, last),
            _ => None,
        }
    } else if name == "mvcount"@ && n == 1 {
        Some(count(args[0]))
    } else if name == "mvjoin"@ && n == 2 {
        Some(join(args[0], args[1]))
    } else if name == "mvappend"@ && n >= 2 {
        Some(many(all_values(args), Ty::Str))
    } else if name == "mvsort"@ && n == 1 {
        Some(in_order(args[0]))
    } else if name == "mvdedup"@ && n == 1 {
        Some(once_each(args[0]))
    } else if name == "mvzip"@ && n == 2 {
        zipped(args[0], args[1], ","@)
    } else if name == "mvzip"@ && n == 3 {
        match written_text(written[2]) {
            Some(by) => zipped(args[0], args[1], by),
            None => None,
        }
    } else if name == "mvfind"@ && n == 2 {
        match written_text(written[1]) {
            Some(pattern) => found_at(args[0], pattern),
            None => None,
        }
    } else if name == "split"@ && n == 2 {
        match written_text(written[1]) {
            // With no separator Splunk splits into characters: a box.
            Some(by) if by.len() > 0 => Some(splits(args[0], by)),
            _ => None,
        }
    } else {
        None
    }
}

/// The value at a place: one value is as it was, with its type, and one of several is
/// a text (Splunk: `typeof(mvindex(mvmap(l, 5), 0))` is `String`).
pub open spec fn part_of(of: Made, i: int) -> Made {
    if several(of) {
        Made { v: items(of)[i], ty: Ty::Str }
    } else {
        of
    }
}

/// `mvindex(x, at)`. The first place is 0, and a negative one counts from the end.
/// Outside the values there is nothing.
pub open spec fn element(of: Made, at: int) -> Made {
    let len = items(of).len();
    let i = if at >= 0 {
        at
    } else {
        at + len
    };
    if 0 <= i < len {
        part_of(of, i)
    } else {
        nothing(Ty::Str)
    }
}

/// `mvindex(x, first, last)`, both ends taken. What lies outside the values is left
/// off: Splunk: `mvindex(x, -5, 0)` of two values is the first. Two places of one
/// sign in the wrong order Splunk refuses ("arguments to mvindex are invalid").
pub open spec fn elements(of: Made, first: int, last: int) -> Option<Made> {
    if last < first && ((first >= 0 && last >= 0) || (first < 0 && last < 0)) {
        None
    } else {
        let len = items(of).len() as int;
        let i = if first >= 0 {
            first
        } else {
            first + len
        };
        let j = if last >= 0 {
            last
        } else {
            last + len
        };
        let from = if i < 0 {
            0
        } else {
            i
        };
        let to = if j > len - 1 {
            len - 1
        } else {
            j
        };
        Some(
            if from > to {
                nothing(Ty::Str)
            } else if from == to {
                part_of(of, from)
            } else {
                many(items(of).subrange(from, to + 1), Ty::Str)
            },
        )
    }
}

/// `mvcount(x)`: how many values, and nothing for none.
pub open spec fn count(of: Made) -> Made {
    if gone(of) {
        nothing(Ty::Num)
    } else {
        made_number(Value::Int(items(of).len() as int))
    }
}

/// `mvjoin(x, by)`: the values with `by` between them. One value is as it was.
pub open spec fn join(of: Made, by: Made) -> Made {
    match text_given(by) {
        Some(by) => if several(of) {
            Made {
                v: Value::Str(joined(items(of).map_values(|x: Value| text_in(x)), by)),
                ty: Ty::Str,
            }
        } else if gone(of) {
            nothing(Ty::Str)
        } else {
            of
        },
        None => nothing(Ty::Str),
    }
}

/// The values of every argument, one after another. "Nothing" gives none, and an
/// empty text is a value. A time among them is its seconds: a list holds no times.
pub open spec fn all_values(args: Seq<Made>) -> Seq<Value>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        items(args[0]).map_values(|x: Value| plain(x)) + all_values(args.skip(1))
    }
}

/// `mvsort(x)`: the values as texts in the order of their characters' numbers
/// (Splunk: `-1`, `10`, `1e1`, `9`, `B`, `_`, `a`, `é`). One value is as it was.
pub open spec fn in_order(of: Made) -> Made {
    if several(of) {
        many(sorted(items(of), |a: Value, b: Value| texts(text_in(a), text_in(b))), Ty::Str)
    } else {
        of
    }
}

/// Whether one of the values before `i` has the text of the one at `i`.
pub open spec fn seen(values: Seq<Value>, i: int) -> bool {
    exists|j: int| 0 <= j < i && text_in(#[trigger] values[j]) == text_in(values[i])
}

/// The first `n` values, each of a text only where it is met first.
pub open spec fn first_of_each(values: Seq<Value>, n: nat) -> Seq<Value>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let before = first_of_each(values, (n - 1) as nat);
        if seen(values, n - 1) {
            before
        } else {
            before.push(values[n - 1])
        }
    }
}

/// `mvdedup(x)`: each text once, in the order it is met first. `10` and `10.0` are
/// two. One value is as it was.
pub open spec fn once_each(of: Made) -> Made {
    if several(of) {
        many(first_of_each(items(of), items(of).len()), Ty::Str)
    } else {
        of
    }
}

/// `mvzip(a, b, by)`: the values of the two in pairs, as far as the shorter goes.
/// Nothing if either has none. One pair alone is still a `Multivalue` to Splunk
/// (`isstr(mvzip(n, n))` is false), which a module has no value for: a box.
pub open spec fn zipped(a: Made, b: Made, by: Text) -> Option<Made> {
    let len = if items(a).len() < items(b).len() {
        items(a).len()
    } else {
        items(b).len()
    };
    if len == 1 {
        None
    } else {
        Some(
            many(
                Seq::new(
                    len,
                    |i: int| Value::Str(text_in(items(a)[i]) + by + text_in(items(b)[i])),
                ),
                Ty::Str,
            ),
        )
    }
}

/// Whether a pattern, which is read, finds something in a text.
pub open spec fn finds(pattern: Text, s: Text) -> bool {
    match regex_matches(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Part, s) {
        Some(found) => found.len() > 0,
        None => false,
    }
}

/// Whether a module reads a pattern.
pub open spec fn reads(pattern: Text) -> bool {
    regex_matches(
        Dialect::Pcre,
        pattern,
        Seq::empty(),
        Case::Exact,
        Asks::Part,
        Seq::empty(),
    ) is Some
}

/// Whether a character is one of ASCII's.
pub open spec fn ascii(c: char) -> bool {
    c <= '\x7f'
}

/// Whether a pattern may ask for any letter case where it matters beyond ASCII. A
/// module's `(?i)` folds ASCII only and Splunk's every letter (`(?i)é` finds `É`), so
/// such a call is a box.
pub open spec fn beyond_ascii_case(pattern: Text, s: Text) -> bool {
    &&& opentide_semantics::text::contains(pattern, "(?"@)
    &&& pattern.contains('i')
    &&& exists|i: int|
        0 <= i < pattern.len() && !ascii(#[trigger] pattern[i]) || exists|i: int|
            0 <= i < s.len() && !ascii(#[trigger] s[i])
}

/// The first place from `i` on whose value the pattern finds something in.
pub open spec fn first_found(values: Seq<Value>, pattern: Text, i: nat) -> Option<nat>
    decreases values.len() - i,
{
    if i >= values.len() {
        None
    } else if finds(pattern, text_in(values[i as int])) {
        Some(i)
    } else {
        first_found(values, pattern, i + 1)
    }
}

/// `mvfind(x, pattern)`: the place of the first value in which the pattern is found.
pub open spec fn found_at(of: Made, pattern: Text) -> Option<Made> {
    if !reads(pattern) || exists|i: int|
        0 <= i < items(of).len() && beyond_ascii_case(pattern, text_in(#[trigger] items(of)[i])) {
        None
    } else {
        Some(
            match first_found(items(of), pattern, 0) {
                Some(i) => made_number(Value::Int(i as int)),
                None => nothing(Ty::Num),
            },
        )
    }
}

/// `split(x, by)`: the parts of a text between the places of `by`, empty ones too.
/// An empty text, nothing and a list give nothing.
pub open spec fn splits(of: Made, by: Text) -> Made {
    match text_given(of) {
        Some(s) => if s.len() == 0 {
            nothing(Ty::Str)
        } else {
            many(split(s, by).map_values(|p: Text| Value::Str(p)), Ty::Str)
        },
        None => nothing(Ty::Str),
    }
}

} // verus!
