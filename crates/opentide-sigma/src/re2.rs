//! The regular expressions of the `re` modifier, read as RE2 reads them (sigma-1.0, "Value
//! modifiers": pySigma compiles every `re` value with google-re2, so a pattern RE2 refuses is an
//! error and one it takes is not).
//!
//! The `regex` crate is not RE2: it refuses `a{` (RE2 takes the brace for a literal unless it is
//! a repetition), `\101` and `\0` (octal), `\Q.*\E` (quoting) and `\C` (a byte), and it takes
//! `a*+`, `a**`, `a{1001}` and `(a{1000}){1000}`, which RE2 refuses. So the pattern is read
//! once here, by RE2's own rules, and handed to `regex` as a normalised one:
//!
//! - every literal is written as `\x{HEX}` (or as itself when alphanumeric), so no character of
//!   the source can mean anything else to `regex` (`[`, `&&` and `--` in a class, `\<`, `#`);
//! - a brace that is not a repetition is a literal, `\Q…\E` is its literals, an octal escape is
//!   its code point, `\C` is any character, a named group is a plain group (RE2 lets two
//!   groups share a name), and a `\p{…}` is one of RE2's: a general category, `Any` or a script;
//! - what RE2 refuses is refused here, with RE2's own words: a repetition after a repetition
//!   (`a**`, `a*+`, `a{2}{3}`), without an operand, over 1,000 (alone or nested: `(a{500}){3}`),
//!   a back-reference or any `\` + letter RE2 lacks, `(?=`, `(?<!` and the other look-arounds,
//!   a flag outside `imsU`, an unclosed group or class, a descending range.
//!
//! One pass over the pattern's characters, with the groups on a stack of its own (never the
//! call stack): any nesting depth is the heap's. The reader is `opentide_core::re2::read`, proved
//! once for Sigma, Exabeam and YARA-L (#4121), with RE2's own script names (`re2::Re2Scripts`:
//! `Latin`, not `Latn` or `Olditalic`, #4299); this module is Sigma's side of it: RE2's own words
//! for what the reader refuses. The proof
//! is the reader's, in `opentide_core::re2`; nothing of this module is verified code.
//!
//! Verus: proved in #4121

use opentide_core::re2::{self, Fault, Re2Scripts};

#[cfg(test)]
thread_local! {
    /// How many patterns reached the proved reader through its one entry, [`translate`]: what
    /// the test that the HarfangLab dialect never reaches it counts (#4202). Test builds only.
    pub(crate) static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The pattern as the `regex` crate reads it with RE2's meaning, or what RE2 says is wrong with
/// it.
pub(crate) fn translate(pattern: &str) -> Result<String, String> {
    #[cfg(test)]
    READS.with(|reads| reads.set(reads.get() + 1));
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::with_capacity(pattern.len());
    match re2::read(&chars, &mut Re2Scripts, &mut out) {
        Ok(()) => Ok(out),
        Err(fault) => Err(clip(describe(&chars, fault))),
    }
}

/// RE2's words for what it refused, quoting the text the fault's spans name.
fn describe(chars: &[char], fault: Fault) -> String {
    let text = |from: usize, to: usize| -> String {
        chars.get(from..to).unwrap_or_default().iter().collect()
    };
    let rest = |from: usize| text(from, chars.len());
    match fault {
        Fault::UnexpectedClose => format!("unexpected ): {}", rest(0)),
        Fault::MissingClose(from) => format!("missing ): {}", rest(from)),
        Fault::LookAround(from, to) => format!("invalid perl operator: (?{}", text(from, to)),
        Fault::NamedGroup(from, to) => format!("invalid named capture group: {}", text(from, to)),
        Fault::PerlOperator(from, to) => format!("invalid perl operator: {}", text(from, to)),
        Fault::BadRepetition(from, to) => format!("bad repetition operator: {}", text(from, to)),
        Fault::NoArgument(from, to) => {
            format!("no argument for repetition operator: {}", text(from, to))
        }
        Fault::RepetitionSize(from, to) => format!("invalid repetition size: {}", text(from, to)),
        Fault::TrailingBackslash => "trailing backslash at end of regexp".to_owned(),
        Fault::BadEscape(c) => format!("invalid escape sequence: \\{c}"),
        Fault::BadEscapeSpan(from, to) => format!("invalid escape sequence: {}", text(from, to)),
        Fault::BadEscapeBare => "invalid escape sequence".to_owned(),
        Fault::BadProperty(from, to) => {
            format!("invalid character class range: {}", text(from, to))
        }
        Fault::MissingBracket(from) => format!("missing ]: {}", rest(from)),
        Fault::BadClassName(from, to) => {
            format!("invalid character class range: [:{}:]", text(from, to))
        }
        Fault::BadRange(low, high) => format!("invalid character class range: {low}-{high}"),
    }
}

/// RE2 quotes the whole pattern in some errors: a message shows the first 60 characters of it.
fn clip(message: String) -> String {
    match message.char_indices().nth(60) {
        Some((end, _)) => format!("{}…", message.get(..end).unwrap_or_default()),
        None => message,
    }
}

#[cfg(test)]
mod tests;
