//! Falco's patterns that no operator of the MIR reads, written as RE2: a glob
//! with a bracket or a `?`, a path prefix of `pmatch`, and a `regex` with POSIX
//! quantifiers.
//!
//! `fnmatch` runs in the C locale, so `?` and a bracket take one byte, and an
//! `é` is two of them.
//!
//! The functions that write a pattern are trusted: the meaning only names what
//! they answer, and the tests below hold them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;

/// The most `?` in a run. Each more doubles the pattern.
const MAX_MARKS: usize = 6;

/// The characters of one, of two, of three and of four bytes.
const ONE: &str = r"[\x00-\x7f]";
const ONE_OF_PATH: &str = r"[\x00-.0-\x7f]";
const TWO: &str = "[\u{80}-\u{7ff}]";
const THREE: &str = "[\u{800}-\u{ffff}]";
const FOUR: &str = "[\u{10000}-\u{10ffff}]";

/// The text with every RE2 metacharacter escaped.
fn escaped(text: &str, into: &mut String) {
    for c in text.chars() {
        if r"\.+*?()|[]{}^$".contains(c) {
            into.push('\\');
        }
        into.push(c);
    }
}

/// What a `[` starts.
enum Bracket {
    /// It does not end, so `[` is a character.
    Literal,
    /// One that is not rewritten: it has bytes of longer characters, or a range
    /// that goes down.
    Beyond,
    Set {
        negated: bool,
        members: String,
        len: usize,
    },
}

/// A member of a class: what stands for it in RE2's.
fn member(c: char, into: &mut String) {
    if r"\]^-[&~|".contains(c) {
        into.push('\\');
    }
    into.push(c);
}

/// What a named class, such as `alpha`, has in the C locale.
fn named(name: &str) -> Option<&'static str> {
    Some(match name {
        "alnum" => "0-9A-Za-z",
        "alpha" => "A-Za-z",
        "blank" => r"\x09 ",
        "cntrl" => r"\x00-\x1f\x7f",
        "digit" => "0-9",
        "graph" => r"\x21-\x7e",
        "lower" => "a-z",
        "print" => r"\x20-\x7e",
        "punct" => r"\x21-\x2f\x3a-\x40\x5b-\x60\x7b-\x7e",
        "space" => r"\x09-\x0d ",
        "upper" => "A-Z",
        "xdigit" => "0-9A-Fa-f",
        _ => return None,
    })
}

/// The `[...]` of `fnmatch` that starts at the head of `rest`.
fn bracket(rest: &str) -> Bracket {
    let mut chars = rest.char_indices().skip(1).peekable();
    let negated = chars.next_if(|(_, c)| matches!(c, '!' | '^')).is_some();
    let mut members = String::new();
    let mut beyond = false;
    let mut first = true;
    while let Some((at, c)) = chars.next() {
        let mut low = c;
        match c {
            ']' if !first => {
                if beyond {
                    return Bracket::Beyond;
                }
                return Bracket::Set {
                    negated,
                    members,
                    len: at + 1,
                };
            }
            '[' if chars
                .peek()
                .is_some_and(|(_, c)| matches!(c, ':' | '.' | '=')) =>
            {
                let inside = rest.get(at + 2..).unwrap_or_default();
                if let Some(len) = inside.find(":]")
                    && rest.get(at + 1..=at + 1) == Some(":")
                {
                    match inside.get(..len).and_then(named) {
                        Some(named) => members.push_str(named),
                        None => beyond = true,
                    }
                    while chars.next_if(|(next, _)| *next < at + 4 + len).is_some() {}
                    first = false;
                    continue;
                }
                beyond = true;
            }
            '\\' => match chars.next() {
                Some((_, next)) => low = next,
                None => return Bracket::Literal,
            },
            _ => {}
        }
        first = false;
        let mut high = low;
        // A `-` before the end is a character.
        let mut ahead = chars.clone();
        if ahead.next().is_some_and(|(_, c)| c == '-')
            && ahead.next().is_some_and(|(_, c)| c != ']')
        {
            chars.next();
            high = match chars.next() {
                Some((_, '\\')) => match chars.next() {
                    Some((_, next)) => next,
                    None => return Bracket::Literal,
                },
                // An element of a collation, such as `[.a.]`.
                Some((_, '[')) => {
                    beyond = true;
                    '['
                }
                Some((_, next)) => next,
                None => return Bracket::Literal,
            };
        }
        beyond |= !low.is_ascii() || !high.is_ascii() || low > high;
        member(low, &mut members);
        if low != high {
            members.push('-');
            member(high, &mut members);
        }
    }
    Bracket::Literal
}

/// A part of a glob.
enum Piece {
    Text(String),
    /// One of some characters of one byte.
    Of(String),
    /// A run of wildcards.
    Wild(Run),
}

/// Wildcards that stand together.
#[derive(Default)]
struct Run {
    /// A `*`, which is any number of bytes more, before the brackets.
    before: bool,
    /// And after them.
    after: bool,
    /// How many bytes at the least.
    marks: usize,
    /// The members of the negated brackets among them, which take one byte each
    /// too.
    but: Vec<String>,
}

fn run(pieces: &mut Vec<Piece>) -> Option<&mut Run> {
    if !matches!(pieces.last(), Some(Piece::Wild(_))) {
        pieces.push(Piece::Wild(Run::default()));
    }
    match pieces.last_mut() {
        Some(Piece::Wild(run)) => Some(run),
        _ => None,
    }
}

/// The parts of a glob; `None` for one that is not rewritten.
fn pieces(pattern: &str) -> Option<Vec<Piece>> {
    let mut pieces = Vec::new();
    let mut rest = pattern;
    while let Some(c) = rest.chars().next() {
        let mut taken = c.len_utf8();
        let mut text = c;
        match c {
            '*' => {
                let run = run(&mut pieces)?;
                if run.but.is_empty() {
                    run.before = true;
                } else {
                    run.after = true;
                }
            }
            '?' => run(&mut pieces)?.marks += 1,
            // With one at the very end `fnmatch` matches nothing.
            '\\' => {
                text = rest.chars().nth(1)?;
                taken += text.len_utf8();
            }
            '[' => match bracket(rest) {
                Bracket::Literal => {}
                Bracket::Beyond => return None,
                Bracket::Set {
                    negated,
                    members,
                    len,
                } => {
                    if negated {
                        run(&mut pieces)?.but.push(members);
                    } else {
                        pieces.push(Piece::Of(members));
                    }
                    rest = rest.get(len..)?;
                    continue;
                }
            },
            _ => {}
        }
        rest = rest.get(taken..)?;
        if matches!(c, '*' | '?') {
            continue;
        }
        if let Some(Piece::Text(before)) = pieces.last_mut() {
            before.push(text);
        } else {
            pieces.push(Piece::Text(text.into()));
        }
    }
    Some(pieces)
}

/// `count` bytes, and with `more` any number after them, as whole characters.
fn bytes(count: usize, more: bool, path: bool, into: &mut String) {
    let (one, any, some) = if path {
        (ONE_OF_PATH, "[^/]*", "[^/]+")
    } else {
        (ONE, ".*", ".+")
    };
    match (count, more) {
        (0, true) => into.push_str(any),
        (0, false) => {}
        (1, true) => into.push_str(some),
        (1, false) => into.push_str(one),
        _ => {
            into.push_str("(?:");
            for (at, of) in [one, TWO, THREE, FOUR].into_iter().enumerate() {
                let size = at + 1;
                // A longer character is as good where more may follow.
                if size > count && !more {
                    break;
                }
                if at > 0 {
                    into.push('|');
                }
                into.push_str(of);
                bytes(count.saturating_sub(size), more, path, into);
            }
            into.push(')');
        }
    }
}

/// A glob of `fnmatch` as a pattern for a whole text; in a `path`, its wildcards
/// stay within one component. `None` for one that is not rewritten.
fn glob(pattern: &str, path: bool, into: &mut String) -> Option<()> {
    for piece in pieces(pattern)? {
        match piece {
            Piece::Text(text) => escaped(&text, into),
            Piece::Of(members) => {
                into.push('[');
                into.push_str(&members);
                into.push(']');
            }
            Piece::Wild(run) => match run.but.as_slice() {
                [] if run.marks <= MAX_MARKS => bytes(run.marks, run.before, path, into),
                [but] if run.marks == 0 => {
                    let any = if path { "[^/]*" } else { ".*" };
                    if run.before {
                        into.push_str(any);
                    }
                    into.push_str("[^");
                    into.push_str(but);
                    if path {
                        into.push('/');
                    }
                    // Next to a `*` it may take one byte of a longer character.
                    if !(run.before || run.after) {
                        into.push_str("\u{80}-\u{10ffff}");
                    }
                    into.push(']');
                    if run.after {
                        into.push_str(any);
                    }
                }
                _ => return None,
            },
        }
    }
    Some(())
}

/// Whether the MIR reads a glob another way than `fnmatch` does: a bracket, a
/// `?` that is one character there, and a `\` at the very end. A `?` next to a
/// `*` is one or more of either.
// unproved(no-promise): which globs `fnmatch` reads another way
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::beyond_glob(pattern@),
)]
pub(super) fn beyond_glob(pattern: &str) -> bool {
    pieces(pattern).is_none_or(|pieces| {
        pieces.iter().any(|piece| match piece {
            Piece::Text(_) => false,
            Piece::Of(_) => true,
            Piece::Wild(run) => {
                !run.but.is_empty() || run.marks > 1 || (run.marks == 1 && !run.before)
            }
        })
    })
}

/// A glob as RE2, with the flag `s`: its wildcards take line breaks too. `None`
/// for one that is not rewritten.
// unproved(no-promise): a glob of `fnmatch` as RE2
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::glob_regex(pattern@) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
pub(super) fn of_glob(pattern: &str) -> Option<String> {
    let mut made = String::new();
    glob(pattern, false, &mut made)?;
    Some(made)
}

/// The paths under `prefix` as `pmatch` has them: its components are the first
/// of the path's, and empty ones do not count. `None` for a prefix that is not
/// rewritten.
// unproved(no-promise): the paths under one as RE2
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::under_regex(prefix@) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
pub(super) fn under(prefix: &str) -> Option<String> {
    let mut made = String::from("/*");
    for (at, component) in prefix.split('/').filter(|c| !c.is_empty()).enumerate() {
        if at > 0 {
            made.push_str("/+");
        }
        if component.contains(['*', '?', '[']) {
            glob(component, true, &mut made)?;
        } else {
            escaped(component, &mut made);
        }
    }
    made.push_str("(/.*)?");
    Some(made)
}

/// The length of the `{n}`, `{n,}` or `{n,m}` at the head of a text.
fn repeat(rest: &str) -> Option<usize> {
    let inside = rest.strip_prefix('{')?;
    let inside = inside.get(..inside.find('}')?)?;
    let (least, most) = inside.split_once(',').unwrap_or((inside, ""));
    let digits = |of: &str| of.bytes().all(|b| b.is_ascii_digit());
    (!least.is_empty() && digits(least) && digits(most)).then_some(inside.len() + 2)
}

/// The length of the class at the head of a text; `None` where RE2 in POSIX
/// mode refuses it.
fn posix_class(rest: &str) -> Option<usize> {
    let mut chars = rest.char_indices().skip(1).peekable();
    chars.next_if(|(_, c)| *c == '^');
    let mut first = true;
    while let Some((at, c)) = chars.next() {
        match c {
            ']' if !first => return Some(at + 1),
            '\\' => posix_escape(chars.next()?.1, chars.peek().map(|(_, c)| *c))?,
            '[' if chars.peek().is_some_and(|(_, c)| *c == ':') => {
                if let Some(len) = rest.get(at + 2..)?.find(":]") {
                    while chars.next_if(|(next, _)| *next < at + 4 + len).is_some() {}
                }
            }
            _ => {}
        }
        first = false;
    }
    None
}

/// `None` for an escape that RE2 in POSIX mode refuses: a Perl or a Unicode
/// class, a boundary, a back reference.
fn posix_escape(of: char, next: Option<char>) -> Option<()> {
    let octal = matches!(of, '1'..='7') && matches!(next, Some('0'..='7'));
    (octal || !of.is_ascii_alphanumeric() || "0afnrtvx".contains(of)).then_some(())
}

/// A pattern of `regex` as RE2 reads one outside of its POSIX mode: a quantifier
/// after a quantifier is one more there, and never makes the first lazy. `None`
/// for a pattern that the POSIX mode refuses.
// unproved(no-promise): a POSIX pattern as RE2
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::posix_regex(pattern@) {
            Some(of) => r matches Some(it) && it@ == of,
            None => r is None,
        },
)]
pub(super) fn of_posix(pattern: &str) -> Option<String> {
    let mut made = String::with_capacity(pattern.len());
    // Where the groups that are open start, and the last atom.
    let mut groups = Vec::new();
    let mut atom: Option<usize> = None;
    let mut quantified = false;
    let mut rest = pattern;
    while let Some(c) = rest.chars().next() {
        let size = match c {
            '*' | '+' | '?' => Some(1),
            '{' => repeat(rest),
            _ => None,
        };
        let mut len = c.len_utf8();
        if let Some(size) = size {
            let from = atom?;
            len = size;
            let simple = made.ends_with(['*', '+', '?']);
            if quantified && size == 1 && simple {
                // Two different ones are `*`.
                if !made.ends_with(c) {
                    made.pop();
                    made.push('*');
                }
            } else {
                if quantified {
                    made.insert_str(from, "(?:");
                    made.push(')');
                }
                made.push_str(rest.get(..len)?);
            }
            quantified = true;
        } else {
            let start = made.len();
            quantified = false;
            atom = Some(start);
            match c {
                '\\' => {
                    let mut next = rest.chars().skip(1);
                    let of = next.next()?;
                    posix_escape(of, next.next())?;
                    len += of.len_utf8();
                }
                '[' => len = posix_class(rest)?,
                '(' if rest.starts_with("(?") => return None,
                '(' => {
                    groups.push(start);
                    atom = None;
                }
                '|' => atom = None,
                ')' => atom = Some(groups.pop()?),
                _ => {}
            }
            made.push_str(rest.get(..len)?);
        }
        rest = rest.get(len..)?;
    }
    groups.is_empty().then_some(made)
}

/// Whether a path has no component, so that every path is under it.
// unproved(no-promise): how `pmatch` cuts a path
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::is_root(path@),
)]
pub(super) fn has_no_component(path: &str) -> bool {
    path.split('/').all(str::is_empty)
}

/// The text that the hexadecimal digits of `bcontains` say.
#[verus_verify]
#[derive(Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) enum Unhexed {
    /// Falco refuses them.
    Refused,
    /// The bytes are no text.
    NoText,
    Text(String),
}

/// The text whose bytes some hexadecimal digits are.
// unproved(library): `std` reads the bytes as a text
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::bytes_in(digits@) {
            meaning::Bytes::Refused => r is Refused,
            meaning::Bytes::NoText => r is NoText,
            meaning::Bytes::Text(of) => r matches Unhexed::Text(it) && it@ == of,
        },
)]
pub(super) fn unhexed(digits: &str) -> Unhexed {
    let nibble = |b: &u8| {
        char::from(*b)
            .to_digit(16)
            .and_then(|d| u8::try_from(d).ok())
    };
    let mut bytes = Vec::with_capacity(digits.len() / 2);
    for pair in digits.as_bytes().chunks(2) {
        let (Some(high), Some(low)) = (pair.first().and_then(nibble), pair.get(1).and_then(nibble))
        else {
            return Unhexed::Refused;
        };
        bytes.push(high << 4 | low);
    }
    String::from_utf8(bytes).map_or(Unhexed::NoText, Unhexed::Text)
}

#[cfg(test)]
mod tests {
    use super::{Unhexed, beyond_glob, has_no_component, of_glob, of_posix, under, unhexed};

    #[test]
    fn a_glob_is_fnmatch_without_path_names() {
        let of = |glob| of_glob(glob).unwrap_or_default();
        assert_eq!(of("/home/*/.ssh/?"), r"/home/.*/\.ssh/[\x00-\x7f]");
        assert_eq!(of("a[!b-d]**"), "a[^b-d].*");
        assert_eq!(of("a*[!b]"), "a.*[^b]");
        assert_eq!(of("a[!b]c"), "a[^b\u{80}-\u{10ffff}]c");
        assert_eq!(of(r"a\*[x"), r"a\*\[x");
        assert_eq!(of(r"s\ystemd"), "systemd");
        assert_eq!(of("[[:digit:]_-]z"), r"[0-9_\-]z");
        assert_eq!(of("[]a-c]"), r"[\]a-c]");
        assert_eq!(of("*?"), ".+");
        assert_eq!(of("??"), "(?:[\\x00-\\x7f][\\x00-\\x7f]|[\u{80}-\u{7ff}])");
        for refused in [
            "[é]",
            "[!a]?",
            "[c-a]",
            "[[:nope:]]",
            "???????",
            r"a\",
            r"[a\",
        ] {
            assert_eq!(of_glob(refused), None, "{refused}");
        }
    }

    #[test]
    fn a_mark_is_a_byte() {
        for glob in ["a?", "?*?", "[a]", "[!a]*", "a\\"] {
            assert!(beyond_glob(glob), "{glob}");
        }
        for glob in ["a*?", "?*", r"a\?", "[a", "*.d"] {
            assert!(!beyond_glob(glob), "{glob}");
        }
    }

    #[test]
    fn a_path_prefix_takes_whole_components() {
        assert_eq!(under("/var//run/").as_deref(), Some("/*var/+run(/.*)?"));
        assert_eq!(under("/usr/lib*").as_deref(), Some("/*usr/+lib[^/]*(/.*)?"));
        assert_eq!(under("/a/[!b]*").as_deref(), Some("/*a/+[^b/][^/]*(/.*)?"));
    }

    #[test]
    fn a_path_of_slashes_has_no_component() {
        for root in ["", "/", "//"] {
            assert!(has_no_component(root), "{root}");
        }
        for path in ["/a", "a", "/ "] {
            assert!(!has_no_component(path), "{path}");
        }
    }

    #[test]
    fn digits_are_pairs_of_a_text() {
        assert_eq!(unhexed("48692e"), Unhexed::Text("Hi.".to_owned()));
        assert_eq!(unhexed("C3a9"), Unhexed::Text("\u{e9}".to_owned()));
        assert_eq!(unhexed(""), Unhexed::Text(String::new()));
        assert_eq!(unhexed("ff"), Unhexed::NoText);
        for refused in ["4", "486", "zz", "4g", "+1"] {
            assert_eq!(unhexed(refused), Unhexed::Refused, "{refused}");
        }
    }

    #[test]
    fn perl_syntax_is_beyond_posix() {
        for refused in [
            r"\d+", r"[\d]", "(?i)a", r"\z", r"\pL", r"\1", "a)", "(a", "*a", "a|+", "[a", "a\\",
        ] {
            assert_eq!(of_posix(refused), None, "{refused}");
        }
        for same in [
            r"a\.\\d[0-9]+",
            "sha[(?]*1",
            "(a|b)*c{2}",
            "a{,2}",
            "[]a]?",
            "^*x",
        ] {
            assert_eq!(of_posix(same).as_deref(), Some(same));
        }
    }

    #[test]
    fn a_quantifier_after_a_quantifier_is_one_more() {
        let of = |regex| of_posix(regex).unwrap_or_default();
        assert_eq!(of("ax+?"), "ax*");
        assert_eq!(of("a**b"), "a*b");
        assert_eq!(of("(ab){2}?"), "(?:(ab){2})?");
        assert_eq!(of("x{2}{0}y"), "(?:x{2}){0}y");
    }
}
