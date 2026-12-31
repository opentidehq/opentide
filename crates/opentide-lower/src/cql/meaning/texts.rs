//! The functions of texts, codes and digests (see [`super::values`] for what
//! `x_given` is). Rows are of `functions.toml`, pages `functions-<name>.html`.
//! A function of a missing text gives no value unless said otherwise.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, arg_written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::{Coding, decoded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{length, rewritten, trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks as Matches, ascii_lower, ascii_upper, contains, fits, joined, regex_matches,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_space, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Charset, TextUnit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::values::{field_value, listed_fields, named_value, of_arg, text_or_empty, written_int};
#[cfg(verus_keep_ghost)]
use super::{
    Asked, all_flags, argument, dialect, module_flags, other, read_pattern, regex_case, room,
    starts_insensitive,
};
#[cfg(verus_keep_ghost)]
use crate::told::there;

verus! {

// ---- lower, upper
/// Each character in the other case: "No page says which Unicode case mapping
/// lower() and upper() use" (profile, `unicode_case`). The candidates stand in
/// the order the profile's reason names them: `simple`, Unicode's simple
/// mapping, then `ascii`, A to Z alone. A text that Java maps otherwise than
/// Unicode's simple mapping does is the vendor's ([`java_cased`]).
pub open spec fn cased(q: Asked, up: bool, s: Text) -> Text {
    if other(q, "unicode_case"@) {
        s.map_values(
            |c: char|
                if up {
                    ascii_upper(c)
                } else {
                    ascii_lower(c)
                },
        )
    } else if up {
        unicode_upper(s, false)
    } else {
        unicode_lower(s, false)
    }
}

/// `lower()` and `upper()` of a value.
pub open spec fn cased_of(q: Asked, up: bool, v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(cased(q, up, s)),
        None => Value::Missing,
    }
}

/// Whether a character is one whose upper case Java writes in several
/// characters: an unconditional row of Unicode's `SpecialCasing.txt`, as
/// `ß` to `SS`, `ŉ` to `ʼN`, `ǰ` to `J̌`, `ﬁ` to `FI`, and the Greek with an
/// iota below. A few spans are whole where most of their characters are such.
pub open spec fn upper_special(c: char) -> bool {
    ||| c == '\u{df}' || c == '\u{149}' || c == '\u{1f0}' || c == '\u{390}' || c == '\u{3b0}' || c
        == '\u{587}'
    ||| '\u{1e96}' <= c <= '\u{1e9a}'
    ||| '\u{1f50}' <= c <= '\u{1f56}'
    ||| '\u{1f80}' <= c <= '\u{1ffc}'
    ||| '\u{fb00}' <= c <= '\u{fb17}'
}

/// Whether a character's lower case is not Unicode's simple one in Java: `İ`
/// becomes `i̇` (`SpecialCasing.txt`), and `Σ` becomes `ς` where Java takes it
/// to end a word, which it decides by its own word boundaries and not by
/// Unicode's `Final_Sigma` (`A1Σ` gives `a1ς`).
pub open spec fn lower_special(c: char) -> bool {
    c == '\u{130}' || c == '\u{3a3}'
}

/// Whether a character was given its other case after Unicode 13.0, the
/// version of Java 17, or had it changed since: Java 17 to 21 map it otherwise
/// than Unicode 17.0, which a module's tables are (`ƛ` has the upper case `Ƛ`
/// only from Unicode 16.0).
pub open spec fn newer_case(c: char) -> bool {
    ||| c == '\u{19b}' || c == '\u{264}' || c == '\u{2c2f}' || c == '\u{2c5f}'
    ||| '\u{1c89}' <= c <= '\u{1c8a}'
    ||| '\u{a7c0}' <= c <= '\u{a7c1}'
    ||| '\u{a7cb}' <= c <= '\u{a7dc}'
    ||| '\u{10570}' <= c <= '\u{105bc}'
    ||| '\u{10d50}' <= c <= '\u{10d85}'
    ||| '\u{16ea0}' <= c <= '\u{16ed3}'
}

/// Whether Java's case of a text is Unicode's simple mapping of each of its
/// characters. LogScale "is a Scala-based application that requires a JVM
/// (Java Virtual Machine), version 17 or higher" (installation-jvm), and the
/// `locale` that its `lower()` and `upper()` take, "as ISO-639 language and an
/// optional ISO-3166 country (for example, en or en_US)", is Java's. Java's
/// `String.toUpperCase` and `toLowerCase` of a text, measured on OpenJDK 21 for
/// every character, are Unicode's full mapping of the characters of its
/// version, and `Σ` as [`lower_special`] says. They are its simple mapping but
/// for the characters of [`upper_special`] or [`lower_special`], and those of
/// [`newer_case`]. The system's locale is taken to be none of Turkish, Azeri and
/// Lithuanian, the three whose rows of `SpecialCasing.txt` Java reads.
pub open spec fn java_cased(up: bool, s: Text) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> !newer_case(#[trigger] s[i]) && if up {
            !upper_special(s[i])
        } else {
            !lower_special(s[i])
        }
}

/// `lower()` and `upper()` (functions-lower, functions-upper). A `locale` or a
/// `type`, the system's when left out, has no meaning here, and neither has a
/// text that Java does not case as Unicode's simple mapping does
/// ([`java_cased`]): `upper("straße")` is `STRASSE` in Java.
pub open spec fn lower_given(q: Asked, up: bool, args: Seq<(Text, Arg)>) -> Option<Value> {
    if argument(args, "locale"@) is Some || argument(args, "type"@) is Some {
        None
    } else {
        match named_value(q, args, "field"@) {
            Some(v) => match as_text(v) {
                Some(s) => if java_cased(up, s) {
                    Some(cased_of(q, up, v))
                } else {
                    None
                },
                None => Some(cased_of(q, up, v)),
            },
            None => None,
        }
    }
}

// ---- Arguments that are written
/// The text that an argument writes, where it writes one: a literal, a bare name or a
/// word. A parameter `?p` writes none: "a parameter's value is given when the query
/// runs" (profile, `parameter_value`), so a function that needs the text of its
/// argument has the vendor's answer for it.
pub open spec fn written_of(args: Seq<(Text, Arg)>, name: Text) -> Option<Text> {
    match argument(args, name) {
        Some(arg) => arg_written(arg),
        None => None,
    }
}

/// The same for a parameter that has a text when left out.
pub open spec fn written_or(args: Seq<(Text, Arg)>, name: Text, left_out: Text) -> Option<Text> {
    match argument(args, name) {
        None => Some(left_out),
        Some(arg) => arg_written(arg),
    }
}

// ---- length
/// The length in UTF-16 units, "the number of Java characters"
/// (functions-length). A length that no module holds, past 2^63, is none, as
/// `int_value` has it.
pub open spec fn utf16_length(v: Value) -> Value {
    match as_text(v) {
        Some(s) => int_value(length(s, TextUnit::Utf16) as int),
        None => Value::Missing,
    }
}

/// The `length()` function: of a field.
pub open spec fn length_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match named_value(q, args, "field"@) {
        Some(v) => Some(utf16_length(v)),
        None => None,
    }
}

/// A text in which each character is one grapheme cluster, as far as a module
/// can tell: only characters below U+0080 (the first of any that combine, or
/// that are written in several code points, is U+0300 or higher, but a module
/// has no test of a range of characters, only of the bytes of a text), and no
/// carriage return before a line feed (UAX #29, GB3).
pub open spec fn one_to_a_cluster(s: Text) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 0x80 && !(s[i] == '\r' && i + 1 < s.len()
            && s[i + 1] == '\n')
}

/// Such a text whose length is one of 64 bits, as LogScale's and a module's numbers are. No
/// field holds a longer one, and what a function would give of it no page says.
pub open spec fn by_character(s: Text) -> bool {
    one_to_a_cluster(s) && fits(s.len() as int)
}

/// "The number of grapheme clusters" (functions-text-length), which is not what
/// the row counts: only a text with one character to a cluster has a meaning
/// here, where both count the same.
pub open spec fn cluster_length(v: Value) -> Option<Value> {
    match as_text(v) {
        Some(s) => if by_character(s) {
            Some(int_value(s.len() as int))
        } else {
            None
        },
        None => Some(Value::Missing),
    }
}

/// The `text:length()` function: of an expression.
pub open spec fn text_length_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    if argument(args, "string"@) is Some {
        cluster_length(of_arg(q, args, "string"@, depth))
    } else {
        None
    }
}

// ---- replace
/// How many groups an expression captures, where each of them takes part in every
/// match: behind so many of them, in so many classes. It is none where a group may be
/// left out, by a `|` or by a `?`, `*` or `{` behind a `)`, and where one only looks
/// (`(?=`, `(?!`); a `\Q` is not read either. That is more than there need be: no page
/// says what a reference to a group that took no part gives, and this never says it of
/// one.
pub open spec fn sure_groups(s: Text, classes: nat, count: nat) -> Option<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(count)
    } else if s[0] == '\\' {
        if s.len() == 1 || s[1] == 'Q' {
            None
        } else {
            sure_groups(s.skip(2), classes, count)
        }
    } else if s[0] == '[' {
        sure_groups(s.skip(1), classes + 1, count)
    } else if classes > 0 {
        sure_groups(
            s.skip(1),
            if s[0] == ']' {
                (classes - 1) as nat
            } else {
                classes
            },
            count,
        )
    } else if s[0] == '|' {
        None
    } else if s[0] == ')' && s.len() > 1 && (s[1] == '?' || s[1] == '*' || s[1] == '{') {
        None
    } else if s[0] == '(' && s.len() > 1 && s[1] == '?' {
        if s.len() > 2 && s[2] == ':' {
            sure_groups(s.skip(1), classes, count)
        } else if s.len() > 3 && s[2] == '<' && s[3] != '=' && s[3] != '!' {
            sure_groups(s.skip(1), classes, count + 1)
        } else {
            None
        }
    } else if s[0] == '(' {
        sure_groups(s.skip(1), classes, count + 1)
    } else {
        sure_groups(s.skip(1), classes, count)
    }
}

/// Those of a pattern as the query writes it.
pub open spec fn groups_that_match(p: Text) -> nat {
    match sure_groups(
        if starts_insensitive(p) {
            p.skip(4)
        } else {
            p
        },
        0,
        0,
    ) {
        Some(n) => n,
        None => 0,
    }
}

/// Whether a replacement says the same in Java's syntax and in the module's:
/// no `\`, and every `$` before one digit that no other follows. `$0` is the whole
/// match, which every match has, and `$1` the first group: "This query uses the
/// replace function with numbered references to perform substitution", with
/// `replace("(\\d+)\\..*", with="$1", field=a, as=b)` (functions-replace). A group that
/// the pattern has not, or that a match may lack, is the vendor's.
pub open spec fn plain_replacement(new: Text, groups: nat) -> bool {
    &&& !new.contains('\\')
    &&& forall|i: int|
        0 <= i < new.len() && #[trigger] new[i] == '$' ==> (i + 1 < new.len() && '0' <= new[i + 1]
            <= '9' && new[i + 1] as int - 48 <= groups && !(i + 2 < new.len() && '0' <= new[i + 2]
            <= '9'))
}

/// The flags `replace()` has: `d`, `i` and `m` (functions-replace).
pub open spec fn replace_flags(flags: Text) -> bool {
    forall|i: int|
        0 <= i < flags.len() ==> {
            let c = #[trigger] flags[i];
            c == 'd' || c == 'i' || c == 'm'
        }
}

/// The text with every match replaced. A pattern that refers back to a group by
/// its name, or names one as `(?P<name>`, is the vendor's (`read_pattern`). One that
/// a module's dialect does not read finds nothing, as in `found`: it is a box
/// when the module is finished (`unread.rs`).
pub open spec fn replace_of(q: Asked, pattern: Text, new: Text, flags: Text, v: Value) -> Option<
    Value,
> {
    match read_pattern(pattern) {
        None => None,
        Some(plain) => match as_text(v) {
            None => Some(Value::Missing),
            Some(s) => match regex_matches(
                dialect(),
                plain,
                module_flags(flags),
                regex_case(q, all_flags(pattern, flags)),
                Matches::Groups,
                s,
            ) {
                Some(ms) => Some(Value::Str(rewritten(s, ms, new, 0, false))),
                None => Some(Value::Missing),
            },
        },
    }
}

/// `replace()` (functions-replace): on `@rawstring`, with the flag `m` and by
/// nothing when it says none of them. `with` and `replacement` are one
/// parameter, and are the vendor's together. Each of `regex`, the replacement
/// and `flags` is written in the query.
pub open spec fn replace_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let new = if argument(args, "with"@) is Some {
        if argument(args, "replacement"@) is Some {
            None
        } else {
            written_of(args, "with"@)
        }
    } else {
        written_or(args, "replacement"@, Seq::empty())
    };
    match (
        written_of(args, "regex"@),
        new,
        written_or(args, "flags"@, "m"@),
        field_value(q, args, "field"@, "@rawstring"@),
    ) {
        (Some(pattern), Some(new), Some(flags), Some(v)) => if plain_replacement(
            new,
            groups_that_match(pattern),
        ) && replace_flags(flags) {
            replace_of(q, pattern, new, flags, v)
        } else {
            None
        },
        _ => None,
    }
}

// ---- Codes and digests
/// The text with each `+` a space.
pub open spec fn spaced(s: Text) -> Text {
    s.map_values(
        |c: char|
            if c == '+' {
                ' '
            } else {
                c
            },
    )
}

/// `%xx` and `+` decoded (functions-urldecode). No page says what a text that
/// does not decode gives, as `100%`: the vendor's.
pub open spec fn url_decoded(v: Value) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => match decoded(Coding::Url, None, spaced(s)) {
            Some(t) => Some(Value::Str(t)),
            None => None,
        },
    }
}

/// The `urlDecode()` function.
pub open spec fn url_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match named_value(q, args, "field"@) {
        Some(v) => url_decoded(v),
        None => None,
    }
}

/// The digest of the texts one after another, a missing one being the empty
/// text: "When providing more than one field: … If a given field is missing from
/// an event — or if it has an empty value — it is treated as the empty string"
/// (functions-crypto-md5).
pub open spec fn digest_of(algorithm: Algorithm, values: Seq<Value>) -> Value {
    Value::Str(
        hash(algorithm, joined(values.map_values(|v: Value| text_or_empty(v)), Seq::empty())),
    )
}

/// `crypto:md5()`, `crypto:sha1()` and `crypto:sha256()` (functions-crypto-md5
/// and the like): of fields. The pages say what a missing field is only "when
/// providing more than one field", so one field that is missing is the
/// vendor's.
pub open spec fn hash_given(q: Asked, name: Text, args: Seq<(Text, Arg)>) -> Option<Value> {
    let algorithm = if name == "crypto:md5"@ {
        Algorithm::Md5
    } else if name == "crypto:sha1"@ {
        Algorithm::Sha1
    } else {
        Algorithm::Sha256
    };
    match listed_fields(q, args, "field"@) {
        Some(values) => if values.len() == 1 && !there(values[0]) {
            None
        } else {
            Some(digest_of(algorithm, values))
        },
        None => None,
    }
}

/// The charsets the pages name.
pub open spec fn charset_of(name: Text) -> Option<Charset> {
    if name == "UTF-8"@ {
        Some(Charset::Utf8)
    } else if name == "ISO-8859-1"@ {
        Some(Charset::Latin1)
    } else if name == "UTF-16BE"@ {
        Some(Charset::Utf16Be)
    } else if name == "UTF-16LE"@ {
        Some(Charset::Utf16Le)
    } else {
        None
    }
}

/// `base64Decode()` of a value (functions-base64decode). The page says that
/// characters outside the alphabet are ignored, that what is no valid Base64 makes
/// no field, and that bytes that are no text in the charset give a placeholder. It
/// does not say whether a last group without its `=` is valid, nor which character
/// the placeholder is. Only a text that is Base64 as a module reads it, that is to say
/// a text of the alphabet in groups of four, is given a value here; another, with
/// characters to pass over or not Base64, is the vendor's.
pub open spec fn base64_of(charset: Charset, v: Value) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => match decoded(Coding::Base64, Some(charset), s) {
            Some(t) => Some(Value::Str(t)),
            None => None,
        },
    }
}

/// The `base64Decode()` function: `charset` is UTF-8 when left out.
pub open spec fn base64_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (named_value(q, args, "field"@), written_or(args, "charset"@, "UTF-8"@)) {
        (Some(v), Some(name)) => match charset_of(name) {
            Some(charset) => base64_of(charset, v),
            None => None,
        },
        _ => None,
    }
}

/// `parseHexString()` of a value (functions-parsehexstring). The page says that a
/// leading `0x` or `16#` and every character that is no hexadecimal digit are
/// passed over, and no page says what an odd number of digits, or bytes that are
/// no text in the charset, give. Only a text of hexadecimal digits in pairs is
/// given a value here; a text with a prefix or other characters is the vendor's.
pub open spec fn hex_of(charset: Charset, v: Value) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => match decoded(Coding::Hex, Some(charset), s) {
            Some(t) => Some(Value::Str(t)),
            None => None,
        },
    }
}

/// The `parseHexString()` function: `charset` is UTF-8 when left out.
pub open spec fn hex_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (named_value(q, args, "field"@), written_or(args, "charset"@, "UTF-8"@)) {
        (Some(v), Some(name)) => match charset_of(name) {
            Some(charset) => hex_of(charset, v),
            None => None,
        },
        _ => None,
    }
}

// ---- text:substring, text:trim
/// The characters from `begin` up to `end` (functions-text-substring), the
/// bounds being written in the query. `end` is `None` when left out. "The system
/// passes events unchanged when the string, begin or end parameters contain
/// invalid values. In these cases, the system does not add the field": `begin`
/// is not negative and not past the length, `end` is positive and not past it,
/// else the value is none. An `end` before `begin`, and a text whose "extended
/// grapheme clusters" are not its characters (`by_character`), are the
/// vendor's.
pub open spec fn substring_of(v: Value, begin: int, end: Option<int>) -> Option<Value> {
    if end matches Some(e) && begin > e {
        None
    } else {
        match as_text(v) {
            None => Some(Value::Missing),
            Some(s) => if !by_character(s) {
                None
            } else {
                let stop = match end {
                    None => Some(s.len() as int),
                    Some(e) => if 0 < e <= s.len() {
                        Some(e)
                    } else {
                        None
                    },
                };
                match stop {
                    Some(e) => if 0 <= begin <= e {
                        Some(Value::Str(s.subrange(begin, e)))
                    } else {
                        Some(Value::Missing)
                    },
                    None => Some(Value::Missing),
                }
            },
        }
    }
}

/// The `text:substring()` function: `begin` is 0 and `end` the length when left
/// out. The string is an expression. The bounds are whole numbers written in the
/// query: one that is computed, or is no whole number, is the vendor's (#5724).
pub open spec fn substring_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    if argument(args, "string"@) is Some {
        let begin = if argument(args, "begin"@) is Some {
            written_int(written_of(args, "begin"@))
        } else {
            Some(0int)
        };
        let end = if argument(args, "end"@) is Some {
            match written_int(written_of(args, "end"@)) {
                Some(e) => Some(Some(e)),
                None => None,
            }
        } else {
            Some(None)
        };
        match (begin, end) {
            (Some(b), Some(e)) => substring_of(of_arg(q, args, "string"@, depth), b, e),
            _ => None,
        }
    } else {
        None
    }
}

/// Without the white space at the sides `mode` says (functions-trim): `both`,
/// `start` or `end`. White space is what Unicode's `White_Space` has. The page
/// takes "the combined patterns of `\h` (Unicode horizontal whitespace) and `\v`
/// (Unicode vertical whitespace)", which Java lists with U+180E, a character
/// that Unicode has not counted as white space since 6.3: a text that has one is
/// the vendor's.
pub open spec fn trimmed(mode: Text, v: Value) -> Option<Value> {
    let space = |c: char| unicode_space(c);
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => if contains(s, seq!['\u{180e}']) {
            None
        } else if mode == "both"@ {
            Some(Value::Str(trimmed_end(trimmed_start(s, space), space)))
        } else if mode == "start"@ {
            Some(Value::Str(trimmed_start(s, space)))
        } else if mode == "end"@ {
            Some(Value::Str(trimmed_end(s, space)))
        } else {
            None
        },
    }
}

/// The `text:trim()` function: `field` is an expression, `mode` is `both` when
/// left out, and is written in the query as one of the three words.
pub open spec fn trim_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    match written_or(args, "mode"@, "both"@) {
        Some(mode) => if argument(args, "field"@) is Some {
            trimmed(mode, of_arg(q, args, "field"@, depth))
        } else {
            None
        },
        None => None,
    }
}

// ---- Facts from the cases
/// "lower" and "upper into its default column": a missing field gives none, and
/// where only A to Z move, `AbC` is `abc` or `ABC`.
proof fn fact_case_of_letters(q: Asked)
    ensures
        cased_of(q, false, Value::Missing) == Value::Missing,
        other(q, "unicode_case"@) ==> cased_of(q, false, Value::Str(seq!['A', 'b', 'C']))
            == Value::Str(seq!['a', 'b', 'c']),
        other(q, "unicode_case"@) ==> cased_of(q, true, Value::Str(seq!['A', 'b', 'c']))
            == Value::Str(seq!['A', 'B', 'C']),
        !other(q, "unicode_case"@) ==> cased_of(q, false, Value::Str(seq!['A', 'B', 'C']))
            == Value::Str(unicode_lower(seq!['A', 'B', 'C'], false)),
{
    let s = seq!['A', 'b', 'C'];
    let t = seq!['A', 'b', 'c'];
    assert(s.map_values(|c: char| ascii_lower(c)) =~= seq!['a', 'b', 'c']);
    assert(t.map_values(|c: char| ascii_upper(c)) =~= seq!['A', 'B', 'C']);
    if other(q, "unicode_case"@) {
        assert(cased(q, false, s) =~= seq!['a', 'b', 'c']);
        assert(cased(q, true, t) =~= seq!['A', 'B', 'C']);
    }
}

/// "Java cases these otherwise" (OpenJDK 21): `straße` in upper case is
/// `STRASSE` and is the vendor's, in lower case it is Unicode's simple mapping;
/// `ΟΔΟΣ` ends in `ς` and `İ` becomes two characters in lower case; `ﬁ` is
/// `FI`; `ƛ` and `Ƛ` are cases of each other only from Unicode 16.0. Letters of
/// A to Z are cased as Unicode's simple mapping has them.
proof fn fact_java_cases_these_otherwise()
    ensures
        !java_cased(true, seq!['s', 't', 'r', 'a', '\u{df}', 'e']),
        java_cased(false, seq!['s', 't', 'r', 'a', '\u{df}', 'e']),
        java_cased(true, seq!['a', 'B', 'c']),
        java_cased(false, seq!['A', 'b', 'C']),
        !java_cased(false, seq!['\u{39f}', '\u{394}', '\u{39f}', '\u{3a3}']),
        !java_cased(false, seq!['\u{130}']),
        !java_cased(true, seq!['\u{fb01}']),
        !java_cased(true, seq!['\u{19b}']),
        !java_cased(false, seq!['\u{a7dc}']),
{
    assert(seq!['s', 't', 'r', 'a', '\u{df}', 'e'][4] == '\u{df}');
    assert(seq!['\u{39f}', '\u{394}', '\u{39f}', '\u{3a3}'][3] == '\u{3a3}');
    assert(seq!['\u{130}'][0] == '\u{130}');
    assert(seq!['\u{fb01}'][0] == '\u{fb01}');
    assert(seq!['\u{19b}'][0] == '\u{19b}');
    assert(seq!['\u{a7dc}'][0] == '\u{a7dc}');
}

/// "a digest of one missing field is the vendor's": the pages say what a
/// missing field is only of more than one.
proof fn fact_one_missing_field_is_the_vendors(q: Asked, name: Text, args: Seq<(Text, Arg)>)
    requires
        listed_fields(q, args, "field"@) == Some(seq![Value::Missing]),
    ensures
        hash_given(q, name, args) is None,
{
}

/// "length into its default column" and "length of a text": `abc` is 3 long,
/// `ab` 2.
proof fn fact_length_counts_units()
    ensures
        utf16_length(Value::Str(seq!['a', 'b', 'c'])) == Value::Int(3),
        utf16_length(Value::Str(seq!['a', 'b'])) == Value::Int(2),
        utf16_length(Value::Missing) == Value::Missing,
{
    reveal_with_fuel(length, 4);
    let s = seq!['a', 'b', 'c'];
    assert(s.drop_last() =~= seq!['a', 'b']);
    assert(seq!['a', 'b'].drop_last() =~= seq!['a']);
    assert(seq!['a'].drop_last() =~= Seq::<char>::empty());
}

/// "length of a text": `ab` is 2 long, and a missing field gives no value.
proof fn fact_a_text_of_two_letters()
    ensures
        cluster_length(Value::Str(seq!['a', 'b'])) == Some(Value::Int(2)),
        cluster_length(Value::Missing) == Some(Value::Missing),
        // "the string 🇩🇰 … returns 1": two characters to a cluster.
        cluster_length(Value::Str(seq!['\u{1f1e9}', '\u{1f1f0}'])) is None,
        // A carriage return before a line feed is one cluster (UAX #29, GB3).
        cluster_length(Value::Str(seq!['\r', '\n'])) is None,
{
    let flag = seq!['\u{1f1e9}', '\u{1f1f0}'];
    assert(flag[0] as u32 >= 0x80);
    let crlf = seq!['\r', '\n'];
    assert(crlf[0] == '\r' && crlf[1] == '\n');
}

/// "replace all matches into another field": `o+` found at 1 to 3 of `noone`
/// and replaced by `0` gives `n0ne`; no match leaves the text.
proof fn fact_a_match_is_replaced()
    ensures
        rewritten(
            seq!['n', 'o', 'o', 'n', 'e'],
            seq![
                opentide_semantics::text::Match {
                    start: 1,
                    end: 3,
                    groups: Seq::empty(),
                    names: Seq::empty(),
                },
            ],
            seq!['0'],
            0,
            false,
        ) == seq!['n', '0', 'n', 'e'],
        rewritten(seq!['n', 'O', 'n', 'e'], Seq::empty(), seq!['0'], 0, false) == seq![
            'n',
            'O',
            'n',
            'e',
        ],
{
    reveal_with_fuel(rewritten, 2);
    reveal_with_fuel(opentide_semantics::function::filled, 2);
    let s = seq!['n', 'o', 'o', 'n', 'e'];
    let m = opentide_semantics::text::Match {
        start: 1,
        end: 3,
        groups: Seq::empty(),
        names: Seq::empty(),
    };
    let found = seq![m];
    let new = seq!['0'];
    assert(found.skip(1) =~= Seq::<opentide_semantics::text::Match>::empty());
    assert(new.skip(1) =~= Seq::<char>::empty());
    assert(opentide_semantics::function::filled(new, m) =~= new);
    assert(s.subrange(0, 1) =~= seq!['n']);
    assert(s.skip(3) =~= seq!['n', 'e']);
    assert(rewritten(s, found, new, 0, false) =~= seq!['n', '0', 'n', 'e']);
    assert(seq!['n', 'O', 'n', 'e'].skip(0) =~= seq!['n', 'O', 'n', 'e']);
}

/// "a substring ends before end": `abcd` from 1 to 3 is `bc`; `a` has no
/// place 3.
proof fn fact_a_substring_ends_before_end()
    ensures
        substring_of(Value::Str(seq!['a', 'b', 'c', 'd']), 1, Some(3)) == Some(
            Value::Str(seq!['b', 'c']),
        ),
        substring_of(Value::Str(seq!['a']), 1, Some(3)) == Some(Value::Missing),
        substring_of(Value::Missing, 1, Some(3)) == Some(Value::Missing),
        // An `end` before `begin` is the vendor's, whatever the text.
        substring_of(Value::Str(seq!['a', 'b', 'c', 'd']), 3, Some(1)) is None,
        substring_of(Value::Missing, 3, Some(1)) is None,
        // Left out, `end` is the length.
        substring_of(Value::Str(seq!['a', 'b', 'c', 'd']), 2, None) == Some(
            Value::Str(seq!['c', 'd']),
        ),
{
    let s = seq!['a', 'b', 'c', 'd'];
    assert(one_to_a_cluster(s));
    assert(s.subrange(1, 3) =~= seq!['b', 'c']);
    assert(s.subrange(2, 4) =~= seq!['c', 'd']);
    assert(one_to_a_cluster(seq!['a']));
}

/// "trim": a missing field gives none, and a word that is no mode, or a text with
/// U+180E, is the vendor's.
proof fn fact_trim_has_three_modes()
    ensures
        trimmed("both"@, Value::Missing) == Some(Value::Missing),
        trimmed("both"@, Value::Str(seq!['\u{180e}'])) is None,
{
    let s = seq!['\u{180e}'];
    assert(s.skip(0) =~= s);
    assert(s.take(1) =~= seq!['\u{180e}']);
    assert(opentide_semantics::text::starts(s.skip(0), seq!['\u{180e}']));
    assert(contains(s, seq!['\u{180e}']));
}

/// "url decode": no value of a missing field. What `a+b%2Fc` holds is what the
/// module's decoding says of it with its `+` a space.
proof fn fact_url_decoding_reads_a_plus_as_a_space()
    ensures
        url_decoded(Value::Missing) == Some(Value::Missing),
        decoded(Coding::Url, None, seq!['a', ' ', 'b', '%', '2', 'F', 'c']) matches Some(t)
            ==> url_decoded(Value::Str(seq!['a', '+', 'b', '%', '2', 'F', 'c'])) == Some(
            Value::Str(t),
        ),
        // A text that does not decode is the vendor's.
        decoded(Coding::Url, None, seq!['1', '0', '0', '%']) is None ==> url_decoded(
            Value::Str(seq!['1', '0', '0', '%']),
        ) is None,
{
    let s = seq!['a', '+', 'b', '%', '2', 'F', 'c'];
    assert(spaced(s) =~= seq!['a', ' ', 'b', '%', '2', 'F', 'c']);
    let u = seq!['1', '0', '0', '%'];
    assert(spaced(u) =~= u);
}

/// "hashes read a missing field as an empty text": `ab` with `c` is `abc`, and
/// so is `abc` with a missing one.
proof fn fact_a_digest_is_of_the_texts_in_turn(algorithm: Algorithm)
    ensures
        digest_of(algorithm, seq![Value::Str(seq!['a', 'b']), Value::Str(seq!['c'])]) == Value::Str(
            hash(algorithm, seq!['a', 'b', 'c']),
        ),
        digest_of(algorithm, seq![Value::Str(seq!['a', 'b', 'c']), Value::Missing]) == Value::Str(
            hash(algorithm, seq!['a', 'b', 'c']),
        ),
{
    reveal_with_fuel(joined, 3);
    let a = seq![Value::Str(seq!['a', 'b']), Value::Str(seq!['c'])];
    let b = seq![Value::Str(seq!['a', 'b', 'c']), Value::Missing];
    let ta = a.map_values(|v: Value| text_or_empty(v));
    let tb = b.map_values(|v: Value| text_or_empty(v));
    assert(ta =~= seq![seq!['a', 'b'], seq!['c']]);
    assert(tb =~= seq![seq!['a', 'b', 'c'], Seq::empty()]);
    assert(ta.drop_last() =~= seq![seq!['a', 'b']]);
    assert(tb.drop_last() =~= seq![seq!['a', 'b', 'c']]);
    assert(joined(ta, Seq::empty()) =~= seq!['a', 'b', 'c']);
    assert(joined(tb, Seq::empty()) =~= seq!['a', 'b', 'c']);
}

/// "base64 decode" and "hex string": a missing field gives none, and a text that
/// does not decode is the vendor's.
proof fn fact_nothing_is_decoded_of_a_missing_field(charset: Charset, s: Text)
    ensures
        base64_of(charset, Value::Missing) == Some(Value::Missing),
        hex_of(charset, Value::Missing) == Some(Value::Missing),
        decoded(Coding::Base64, Some(charset), s) is None ==> base64_of(
            charset,
            Value::Str(s),
        ) is None,
        decoded(Coding::Hex, Some(charset), s) is None ==> hex_of(charset, Value::Str(s)) is None,
{
}

} // verus!
