//! The functions of texts, codes and digests (see [`super::values`] for what
//! `x_given` is). Rows are of `functions.toml`, pages `functions-<name>.html`.
//! A function of a missing text gives no value unless said otherwise.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
#[cfg(verus_keep_ghost)]
use opentide_semantics::coded::{Coding, decoded, from_base64, from_hex, in_charset};
#[cfg(verus_keep_ghost)]
use opentide_semantics::digest::hash;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{length, rewritten, trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::whole;
use opentide_semantics::perl::number_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks as Matches, Match, ascii_lower, ascii_upper, find, joined, regex_matches,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_lower, unicode_upper};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Algorithm, Charset, TextUnit};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::numbers::unprefixed;
#[cfg(verus_keep_ghost)]
use super::values::{field_value, listed_fields, literal_or, named_value, of_arg, text_or_empty};
#[cfg(verus_keep_ghost)]
use super::{Asked, argument, dialect, literal_of, module_flags, other, regex_case, room};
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

// ---- length
/// The length in UTF-16 units, "the number of Java characters"
/// (functions-length).
pub open spec fn utf16_length(v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Int(length(s, TextUnit::Utf16) as int),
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

/// "The number of grapheme clusters" (functions-text-length), which is not what
/// the row counts: only a text with one character to a cluster has a meaning
/// here, where both count the same.
pub open spec fn cluster_length(v: Value) -> Option<Value> {
    match as_text(v) {
        Some(s) => if one_to_a_cluster(s) {
            Some(Value::Int(s.len() as int))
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
/// A letter of A to Z.
pub open spec fn letter(c: char) -> bool {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z')
}

/// A name of a group as Java writes one: letters and digits, a letter first.
pub open spec fn group_name(name: Text) -> bool {
    name.len() > 0 && letter(name[0]) && forall|i: int|
        0 <= i < name.len() ==> letter(#[trigger] name[i]) || '0' <= name[i] <= '9'
}

/// The name in the braces that open at `at`.
pub open spec fn braced(new: Text, at: int) -> Text {
    match find(new, seq!['}'], (at + 1) as nat) {
        Some(end) => new.subrange(at + 1, end as int),
        None => Seq::empty(),
    }
}

/// Whether a replacement says the same in Java's syntax and in the module's:
/// no `\`, and every `$` before one digit that no other follows ("numbered
/// references", functions-replace), or before a name in braces.
pub open spec fn plain_replacement(new: Text) -> bool {
    &&& !new.contains('\\')
    &&& forall|i: int|
        0 <= i < new.len() && #[trigger] new[i] == '$' ==> {
            ||| i + 1 < new.len() && '0' <= new[i + 1] <= '9' && !(i + 2 < new.len() && '0' <= new[i
                + 2] <= '9')
            ||| i + 1 < new.len() && new[i + 1] == '{' && group_name(braced(new, i + 1))
        }
}

/// Whether each group a replacement names is one the pattern has. No page says
/// what naming another gives.
pub open spec fn has_groups(new: Text, m: Match) -> bool {
    forall|i: int|
        0 <= i && i + 1 < new.len() && #[trigger] new[i] == '$' ==> if new[i + 1] == '{' {
            number_of(m.names, braced(new, i + 1)) is Some
        } else {
            (new[i + 1] as int - '0' as int) < m.groups.len()
        }
}

/// The flags `replace()` has: `d`, `i` and `m` (functions-replace).
pub open spec fn replace_flags(flags: Text) -> bool {
    forall|i: int|
        0 <= i < flags.len() ==> {
            let c = #[trigger] flags[i];
            c == 'd' || c == 'i' || c == 'm'
        }
}

/// The text with every match replaced; none where a module does not read the
/// pattern, or the replacement names a group it lacks.
pub open spec fn replace_of(q: Asked, pattern: Text, new: Text, flags: Text, v: Value) -> Option<
    Value,
> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => match regex_matches(
            dialect(),
            pattern,
            module_flags(flags),
            regex_case(q, flags),
            Matches::Groups,
            s,
        ) {
            Some(found) => if forall|i: int|
                0 <= i < found.len() ==> has_groups(new, #[trigger] found[i]) {
                Some(Value::Str(rewritten(s, found, new, 0, false)))
            } else {
                None
            },
            None => None,
        },
    }
}

/// `replace()` (functions-replace): on `@rawstring`, with the flag `m` and by
/// nothing when it says none of them. `with` and `replacement` are one
/// parameter.
pub open spec fn replace_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let new = if argument(args, "with"@) is Some {
        if argument(args, "replacement"@) is Some {
            None
        } else {
            literal_of(q, args, "with"@)
        }
    } else {
        literal_or(q, args, "replacement"@, Seq::empty())
    };
    match (
        literal_of(q, args, "regex"@),
        new,
        literal_or(q, args, "flags"@, "m"@),
        field_value(q, args, "field"@, "@rawstring"@),
    ) {
        (Some(pattern), Some(new), Some(flags), Some(v)) => if plain_replacement(new)
            && replace_flags(flags) {
            replace_of(q, pattern, new, flags, v)
        } else {
            None
        },
        _ => None,
    }
}

// ---- Codes and digests
/// `%xx` and `+` decoded; no value where that fails (functions-urldecode).
pub open spec fn url_decoded(v: Value) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(s) => match decoded(
            Coding::Url,
            None,
            s.map_values(
                |c: char|
                    if c == '+' {
                        ' '
                    } else {
                        c
                    },
            ),
        ) {
            Some(t) => Value::Str(t),
            None => Value::Missing,
        },
    }
}

/// The `urlDecode()` function.
pub open spec fn url_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match named_value(q, args, "field"@) {
        Some(v) => Some(url_decoded(v)),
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

/// A character of Base64's: "non-alphabet characters are ignored"
/// (functions-base64decode).
pub open spec fn base64_char(c: char) -> bool {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9') || c == '+' || c == '/' || c == '='
}

/// `base64Decode()` of a value: no value for what is no Base64. The vendor's
/// answer for a last group of two or three characters without its `=`, which no
/// page calls valid or invalid, and for bytes that are no text in the charset,
/// since no page says which character stands for them.
pub open spec fn base64_of(charset: Charset, v: Value) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => {
            let kept = s.filter(|c: char| base64_char(c));
            if kept.len() % 4 > 1 {
                None
            } else {
                match from_base64(vstd::utf8::encode_utf8(kept)) {
                    None => Some(Value::Missing),
                    Some(bytes) => match in_charset(charset, bytes) {
                        Some(t) => Some(Value::Str(t)),
                        None => None,
                    },
                }
            }
        },
    }
}

/// The `base64Decode()` function: `charset` is UTF-8 when left out.
pub open spec fn base64_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (named_value(q, args, "field"@), literal_or(q, args, "charset"@, "UTF-8"@)) {
        (Some(v), Some(name)) => match charset_of(name) {
            Some(charset) => base64_of(charset, v),
            None => None,
        },
        _ => None,
    }
}

/// A hexadecimal digit.
pub open spec fn hex_char(c: char) -> bool {
    ('0' <= c <= '9') || ('a' <= c <= 'f') || ('A' <= c <= 'F')
}

/// `parseHexString()` of a value (functions-parsehexstring): a leading `0x`,
/// `0X` or `16#` and every other character that is no hexadecimal digit are
/// passed over. An odd number of digits, and bytes that are no text in the
/// charset, are the vendor's.
pub open spec fn hex_of(charset: Charset, v: Value) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => {
            let kept = unprefixed(s).filter(|c: char| hex_char(c));
            match from_hex(vstd::utf8::encode_utf8(kept)) {
                None => None,
                Some(bytes) => match in_charset(charset, bytes) {
                    Some(t) => Some(Value::Str(t)),
                    None => None,
                },
            }
        },
    }
}

/// The `parseHexString()` function: `charset` is UTF-8 when left out.
pub open spec fn hex_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (named_value(q, args, "field"@), literal_or(q, args, "charset"@, "UTF-8"@)) {
        (Some(v), Some(name)) => match charset_of(name) {
            Some(charset) => hex_of(charset, v),
            None => None,
        },
        _ => None,
    }
}

// ---- text:substring, text:trim
/// A text in which each character is one grapheme cluster: none from U+0300
/// up, where combining marks begin, and no carriage return before a line feed.
pub open spec fn one_to_a_cluster(s: Text) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 0x300 && !(s[i] == '\r' && i + 1 < s.len()
            && s[i + 1] == '\n')
}

/// The characters from `begin` up to `end` (functions-text-substring). `end`
/// is `None` when left out, and a bound is `None` where its argument is no
/// whole number. An invalid one, `begin` past the length or `end` not positive
/// or past it, gives no value; an `end` before `begin` and a text whose
/// "extended grapheme clusters" are not its characters are the vendor's.
pub open spec fn substring_of(v: Value, begin: Option<int>, end: Option<Option<int>>) -> Option<
    Value,
> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => if !one_to_a_cluster(s) {
            None
        } else {
            let stop = match end {
                None => Some(s.len() as int),
                Some(Some(e)) => if 0 < e <= s.len() {
                    Some(e)
                } else {
                    None
                },
                Some(None) => None,
            };
            match (begin, stop) {
                (Some(b), Some(e)) => if 0 <= b <= s.len() {
                    if b <= e {
                        Some(Value::Str(s.subrange(b, e)))
                    } else {
                        None
                    }
                } else {
                    Some(Value::Missing)
                },
                _ => Some(Value::Missing),
            }
        },
    }
}

/// The `text:substring()` function: `begin` is 0 and `end` the length when left
/// out. All three are expressions.
pub open spec fn substring_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    if argument(args, "string"@) is Some {
        let v = of_arg(q, args, "string"@, depth);
        let begin = if argument(args, "begin"@) is Some {
            whole(of_arg(q, args, "begin"@, depth))
        } else {
            Some(0int)
        };
        let end = if argument(args, "end"@) is Some {
            Some(whole(of_arg(q, args, "end"@, depth)))
        } else {
            None
        };
        substring_of(v, begin, end)
    } else {
        None
    }
}

/// White space as `text:trim()` takes it: "the combined patterns of `\h`
/// (Unicode horizontal whitespace) and `\v` (Unicode vertical whitespace)"
/// (functions-text-trim), as Java lists them.
pub open spec fn trim_space(c: char) -> bool {
    ||| c == ' ' || c == '\t' || c == '\u{a0}' || c == '\u{1680}' || c == '\u{180e}'
    ||| '\u{2000}' <= c <= '\u{200a}'
    ||| c == '\u{202f}' || c == '\u{205f}' || c == '\u{3000}'
    ||| '\n' <= c <= '\r'
    ||| c == '\u{85}' || c == '\u{2028}' || c == '\u{2029}'
}

/// Without the white space at the sides `mode` says (functions-text-trim):
/// `both`, `start` or `end`.
pub open spec fn trimmed(mode: Text, v: Value) -> Option<Value> {
    let space = |c: char| trim_space(c);
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => if mode == "both"@ {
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
/// left out.
pub open spec fn trim_given(q: Asked, args: Seq<(Text, Arg)>, depth: nat) -> Option<Value>
    decreases room(depth), 2nat, 0nat,
{
    match literal_or(q, args, "mode"@, "both"@) {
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
{
    let flag = seq!['\u{1f1e9}', '\u{1f1f0}'];
    assert(flag[0] as u32 >= 0x300);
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
        substring_of(Value::Str(seq!['a', 'b', 'c', 'd']), Some(1), Some(Some(3))) == Some(
            Value::Str(seq!['b', 'c']),
        ),
        substring_of(Value::Str(seq!['a']), Some(1), Some(Some(3))) == Some(Value::Missing),
        substring_of(Value::Missing, Some(1), Some(Some(3))) == Some(Value::Missing),
{
    let s = seq!['a', 'b', 'c', 'd'];
    assert(one_to_a_cluster(s));
    assert(s.subrange(1, 3) =~= seq!['b', 'c']);
}

/// "trim": a space at each side of `x` is taken off.
proof fn fact_trim_takes_off_both_sides()
    ensures
        trimmed("both"@, Value::Str(seq![' ', ' ', 'x', ' '])) == Some(Value::Str(seq!['x'])),
{
    reveal_with_fuel(trimmed_start, 3);
    reveal_with_fuel(trimmed_end, 3);
    let space = |c: char| trim_space(c);
    assert(space(' ') && !space('x'));
    let s = seq![' ', ' ', 'x', ' '];
    assert(s.skip(1) =~= seq![' ', 'x', ' ']);
    assert(s.skip(1).skip(1) =~= seq!['x', ' ']);
    assert(seq!['x', ' '].drop_last() =~= seq!['x']);
    assert(trimmed_start(s, space) == seq!['x', ' ']);
    assert(trimmed_end(seq!['x', ' '], space) == seq!['x']);
}

/// "url decode": no value of a missing field. What `a+b%2Fc` holds is what the
/// module's decoding says of it with its `+` a space.
proof fn fact_url_decoding_reads_a_plus_as_a_space()
    ensures
        url_decoded(Value::Missing) == Value::Missing,
        decoded(Coding::Url, None, seq!['a', ' ', 'b', '%', '2', 'F', 'c']) matches Some(t)
            ==> url_decoded(Value::Str(seq!['a', '+', 'b', '%', '2', 'F', 'c'])) == Value::Str(t),
{
    let s = seq!['a', '+', 'b', '%', '2', 'F', 'c'];
    assert(s.map_values(
        |c: char|
            if c == '+' {
                ' '
            } else {
                c
            },
    ) =~= seq!['a', ' ', 'b', '%', '2', 'F', 'c']);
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

/// "base64 decode": whether `aGk`, without its `=`, is Base64 is the vendor's.
proof fn fact_a_group_without_its_padding_is_open(charset: Charset)
    ensures
        base64_of(charset, Value::Str(seq!['a', 'G', 'k'])) is None,
{
    let s = seq!['a', 'G', 'k'];
    reveal_with_fuel(Seq::filter, 4);
    assert(s.drop_last() =~= seq!['a', 'G']);
    assert(s.drop_last().drop_last() =~= seq!['a']);
    assert(s.drop_last().drop_last().drop_last() =~= Seq::<char>::empty());
    assert(s.filter(|c: char| base64_char(c)) =~= s);
}

/// "base64 decode" and "hex string": a missing field gives none.
proof fn fact_nothing_is_decoded_of_a_missing_field(charset: Charset)
    ensures
        base64_of(charset, Value::Missing) == Some(Value::Missing),
        hex_of(charset, Value::Missing) == Some(Value::Missing),
{
}

} // verus!
