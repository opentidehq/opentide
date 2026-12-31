//! The functions of texts: letter case, length, `trim`, `substr`, `replace`,
//! `urldecode`, the digests and `tostring`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain as parts;
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::values::{Made, Ty, as_text_of, written_text, written_whole};
#[cfg(verus_keep_ghost)]
use super::lists::beyond_ascii_case;
#[cfg(verus_keep_ghost)]
use super::{gone, items, made_number, made_text, many, nothing, several, text_given, text_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::{Coding, decoded, from_url};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{length, trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, digits_value, joined, leading, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Case, Dialect, TextUnit};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

verus! {

/// Whether a name is one of this file's.
pub open spec fn is_one(name: Text) -> bool {
    ||| name == "len"@
    ||| name == "length"@
    ||| name == "lower"@
    ||| name == "upper"@
    ||| name == "trim"@
    ||| name == "ltrim"@
    ||| name == "rtrim"@
    ||| name == "substr"@
    ||| name == "replace"@
    ||| name == "urldecode"@
    ||| name == "md5"@
    ||| name == "sha1"@
    ||| name == "sha256"@
    ||| name == "sha512"@
    ||| name == "tostring"@
}

/// A call of one of them.
pub(in crate::spl) open spec fn given(
    name: Text,
    args: Seq<Made>,
    written: Seq<parts::Expr>,
) -> Option<Made> {
    let n = args.len();
    if (name == "len"@ || name == "length"@) && n == 1 {
        Some(length_of(args[0]))
    } else if (name == "lower"@ || name == "upper"@) && n == 1 {
        Some(cased(name == "upper"@, args[0]))
    } else if (name == "trim"@ || name == "ltrim"@ || name == "rtrim"@) && (n == 1 || n == 2) {
        let chars = if n == 1 {
            Some(" \t"@)
        } else {
            written_text(written[1])
        };
        match chars {
            Some(chars) => Some(trimmed(name != "rtrim"@, name != "ltrim"@, chars, args[0])),
            None => None,
        }
    } else if name == "substr"@ && n == 2 {
        match written_whole(written[1]) {
            Some(start) => Some(substring(args[0], start, None)),
            None => None,
        }
    } else if name == "substr"@ && n == 3 {
        match (written_whole(written[1]), written_whole(written[2])) {
            (Some(start), Some(count)) => Some(substring(args[0], start, Some(count))),
            _ => None,
        }
    } else if name == "replace"@ && n == 3 {
        match (written_text(written[1]), written_text(written[2])) {
            (Some(pattern), Some(new)) => replaced(args[0], pattern, new),
            _ => None,
        }
    } else if name == "urldecode"@ && n == 1 {
        url_decoded(args[0])
    } else if name == "md5"@ && n == 1 {
        Some(digest(Algorithm::Md5, args[0]))
    } else if name == "sha1"@ && n == 1 {
        Some(digest(Algorithm::Sha1, args[0]))
    } else if name == "sha256"@ && n == 1 {
        Some(digest(Algorithm::Sha256, args[0]))
    } else if name == "sha512"@ && n == 1 {
        Some(digest(Algorithm::Sha512, args[0]))
    } else if name == "tostring"@ && n == 1 {
        Some(as_string(args[0]))
    } else {
        // "With a format it is a box" (profile, `tostring`).
        None
    }
}

/// `len(x)`, in characters. Splunk: `len("é")` is 1, `len("𝄞a")` 2, `len("")` 0, and
/// a list has no length.
pub open spec fn length_of(of: Made) -> Made {
    match text_given(of) {
        Some(s) => made_number(Value::Int(length(s, TextUnit::Char) as int)),
        None => nothing(Ty::Num),
    }
}

/// A text in the other case, by Unicode's simple mapping. Splunk: `upper("ß ǆ ﬁ ı")`
/// is `ß Ǆ ﬁ I`, `lower("İ Σ ẞ")` is `i σ ß`. (Splunk's `upper` leaves the four title
/// case letters such as `ǅ`; the module's mapping does not.)
pub open spec fn in_case(upper: bool, s: Text) -> Text {
    if upper {
        unicode_upper(s, false)
    } else {
        unicode_lower(s, false)
    }
}

/// `lower(x)` and `upper(x)`: "of each value of a list".
pub open spec fn cased(upper: bool, of: Made) -> Made {
    if several(of) {
        many(items(of).map_values(|x: Value| Value::Str(in_case(upper, text_in(x)))), Ty::Str)
    } else {
        match text_given(of) {
            Some(s) => made_text(in_case(upper, s)),
            None => nothing(Ty::Str),
        }
    }
}

/// A text without the characters of `chars` at its start, its end or both.
pub open spec fn cut_ends(start: bool, end: bool, chars: Text, s: Text) -> Text {
    let of = |c: char| chars.contains(c);
    let s = if start {
        trimmed_start(s, of)
    } else {
        s
    };
    if end {
        trimmed_end(s, of)
    } else {
        s
    }
}

/// `trim`, `ltrim` and `rtrim`, of each value of a list. Without characters they take
/// the space and the tab: Splunk keeps a line feed and a no-break space. With `""`
/// they take nothing. A character is whole: `trim("èaé", "é")` is `èa`.
pub open spec fn trimmed(start: bool, end: bool, chars: Text, of: Made) -> Made {
    if several(of) {
        many(
            items(of).map_values(|x: Value| Value::Str(cut_ends(start, end, chars, text_in(x)))),
            Ty::Str,
        )
    } else {
        match text_given(of) {
            Some(s) => made_text(cut_ends(start, end, chars, s)),
            None => nothing(Ty::Str),
        }
    }
}

/// `substr(x, start)` and `substr(x, start, count)`, in characters. The first place is
/// 1, and 0 is the first too; a negative one counts from the end. A start one past the
/// end gives `""` and one beyond gives nothing, as does a start before the text and a
/// negative count. Splunk: `substr("aBc", 4)` is `""`, `substr("aBc", -4)` nothing.
pub open spec fn substring(of: Made, start: int, count: Option<int>) -> Made {
    match text_given(of) {
        Some(s) => {
            let from = if start > 0 {
                start - 1
            } else if start == 0 {
                0
            } else {
                s.len() + start
            };
            if from < 0 || from > s.len() || (count matches Some(n) && n < 0) {
                nothing(Ty::Str)
            } else {
                let to = match count {
                    Some(n) if from + n < s.len() => from + n,
                    _ => s.len() as int,
                };
                made_text(s.subrange(from, to))
            }
        },
        None => nothing(Ty::Str),
    }
}

// ---- replace
/// Whether a text holds another.
pub open spec fn holds_text(s: Text, part: Text) -> bool {
    opentide_semantics::text::contains(s, part)
}

/// A pattern whose replacements Splunk does not find where the module does. Splunk
/// looks for each next match in the rest of the text, so what looks behind or at a
/// boundary reads it anew (`replace("aaa", "(?<=a)a", "_")` is `a_a`); and after a
/// match that is empty it goes on at the next character (`replace("abc", "|b", "_")`
/// is `_a_b_c`), where the pattern may first match nothing. Such a call is a box.
///
/// `(?!$)` takes the next character there, as `.` would (Splunk: `replace("aba",
/// "a(?!$)", "_")` is `_a`, `replace("ab", "(?!$)", "_")` is `__`), so it is a box too.
/// Every other look ahead is found as the module finds it (Splunk: `replace("abab",
/// "a(?=b)", "_")` is `_b_b`, `replace("aba", "a(?!b)", "_")` is `ab_`, `replace("aba",
/// "(?!a)", "_")` is `a_ba_`, `replace("aba", "a(?=$)", "_")` is `ab_`), and so are
/// POSIX classes, `\p{L}`, `(?m)` and a `$` that ends the pattern (`replace("ab",
/// "[[:alpha:]]", "_")` is `__`, `replace("a\nb", "^b", "_")` keeps it).
pub open spec fn read_anew(pattern: Text) -> bool {
    ||| holds_text(pattern, "(?<="@)
    ||| holds_text(pattern, "(?<!"@)
    ||| holds_text(pattern, "\\b"@)
    ||| holds_text(pattern, "\\B"@)
    ||| holds_text(pattern, "\\A"@)
    ||| holds_text(pattern, "\\G"@)
    ||| holds_text(pattern, "\\K"@)
    ||| holds_text(pattern, "*?"@)
    ||| holds_text(pattern, "??"@)
    ||| holds_text(pattern, "}?"@)
    ||| holds_text(pattern, "(?!$"@)
    ||| holds_text(pattern, "(|"@)
    ||| holds_text(pattern, "(?:|"@)
    ||| holds_text(pattern, "||"@)
    ||| pattern.len() > 0 && pattern[0] == '|'
    ||| holds_text(pattern, "|"@) && (holds_text(pattern, "(?="@) || holds_text(pattern, "(?!"@))
}

/// The matches that Splunk replaces: those of the pattern, but none that starts where
/// it no longer looks. It looks on while a character is left. So an empty match at the
/// end counts only where nothing was matched close before it: `replace("abc", "$", "_")`
/// is `abc_`, `replace("abc", "x*", "_")` is `_a_b_c`, and "an empty text stays".
pub open spec fn taken(found: Seq<Match>, len: nat) -> Seq<Match> {
    if found.len() == 0 {
        found
    } else {
        let last = found.last();
        let next = if found.len() == 1 {
            0int
        } else {
            let before = found[found.len() - 2];
            if before.end > before.start {
                before.end as int
            } else {
                before.start as int + 1
            }
        };
        if last.start == len && next >= len {
            found.drop_last()
        } else {
            found
        }
    }
}

/// How many characters a reference to a group takes, from its backslash on: the
/// backslash and every digit after it.
pub open spec fn reference(new: Text) -> nat {
    1 + leading(new.skip(1))
}

/// What is put for a match. `\\` is one backslash. A backslash with digits is the
/// group of that number, `\0` the whole match, and empty for a group that took no
/// part; where the pattern has no such group it stays as written. Every other
/// character is itself. Splunk: `\1\1` doubles the group, `\2` of one group is `\2`,
/// `$0` is `$0`.
pub open spec fn put(new: Text, m: Match) -> Text
    decreases new.len(),
{
    if new.len() == 0 {
        new
    } else if new.len() >= 2 && new[0] == '\\' && new[1] == '\\' {
        seq!['\\'] + put(new.skip(2), m)
    } else if new.len() >= 2 && new[0] == '\\' && leading(new.skip(1)) > 0 && reference(new)
        <= new.len() {
        let many = reference(new) as int;
        let n = digits_value(new.subrange(1, many));
        let written = if n < m.groups.len() {
            match m.groups[n as int] {
                Some(s) => s,
                None => Seq::empty(),
            }
        } else {
            new.take(many)
        };
        written + put(new.skip(many), m)
    } else {
        seq![new[0]] + put(new.skip(1), m)
    }
}

/// The text from `at` on with what is put for each match.
pub open spec fn rewritten(s: Text, found: Seq<Match>, new: Text, at: nat) -> Text
    decreases found.len(),
{
    if found.len() == 0 || !(at <= found[0].start <= found[0].end <= s.len()) {
        if at <= s.len() {
            s.skip(at as int)
        } else {
            Seq::empty()
        }
    } else {
        s.subrange(at as int, found[0].start as int) + put(new, found[0]) + rewritten(
            s,
            found.skip(1),
            new,
            found[0].end,
        )
    }
}

/// `replace(x, pattern, new)`. Where nothing is matched the value is as it was (a time
/// as its seconds), with its type (Splunk: `typeof(replace(n, "x", ""))` is `Number` for 5); where something
/// is, it is a text, also where it reads the same.
pub open spec fn replaced(of: Made, pattern: Text, new: Text) -> Option<Made> {
    match text_given(of) {
        Some(s) => if read_anew(pattern) || beyond_ascii_case(pattern, s) {
            None
        } else {
            match regex_matches(
                Dialect::Pcre,
                pattern,
                Seq::empty(),
                Case::Exact,
                Asks::Groups,
                s,
            ) {
                Some(found) => {
                    let found = taken(found, s.len());
                    Some(
                        if found.len() == 0 {
                            Made { v: plain(of.v), ty: of.ty }
                        } else {
                            made_text(rewritten(s, found, new, 0))
                        },
                    )
                },
                None => None,
            }
        },
        None => Some(nothing(Ty::Str)),
    }
}

// ---- Codes
/// `urldecode(x)`: a plus is a space, and bytes that are no UTF-8 give nothing
/// (Splunk: `%ff`). "Of a text with a broken escape it is a box."
pub open spec fn url_decoded(of: Made) -> Option<Made> {
    match text_given(of) {
        Some(s) => {
            let spaced = s.map_values(
                |c: char|
                    if c == '+' {
                        ' '
                    } else {
                        c
                    },
            );
            if from_url(encode_utf8(spaced)) is None {
                None
            } else {
                Some(
                    match decoded(Coding::Url, None, spaced) {
                        Some(t) => made_text(t),
                        None => nothing(Ty::Str),
                    },
                )
            }
        },
        None => Some(nothing(Ty::Str)),
    }
}

/// `md5`, `sha1`, `sha256`, `sha512`: "the hash of its bytes, in small letters; no
/// field for a list".
pub open spec fn digest(algorithm: Algorithm, of: Made) -> Made {
    match text_given(of) {
        Some(s) => made_text(hash(algorithm, s)),
        None => nothing(Ty::Str),
    }
}

/// `tostring(x)`: "the text, the values of a list with a space between them, and `Null`
/// for nothing". A condition is `True` or `False`, and `Null` where it is undecided.
pub open spec fn as_string(of: Made) -> Made {
    made_text(
        if of.ty is Bool {
            if of.v == Value::Bool(true) {
                "True"@
            } else if of.v == Value::Bool(false) {
                "False"@
            } else {
                "Null"@
            }
        } else if gone(of) {
            "Null"@
        } else if several(of) {
            joined(items(of).map_values(|x: Value| text_in(x)), " "@)
        } else {
            match as_text_of(of) {
                Some(s) => s,
                None => "Null"@,
            }
        },
    )
}

} // verus!
