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
mod tests {
    use super::translate;

    /// The reader before it moved to `opentide_core::re2` (#4121), kept to check it against. It
    /// still asks `regex` about script names, which RE2 reads more strictly (#4299): the corpus
    /// holds only names both agree on, and `only_re2s_script_names_are_taken` holds the rest.
    mod before {
        use std::collections::HashMap;

        /// The most a counted repetition may repeat, alone or in the product of the ones it nests in
        /// (RE2's `kMaxRepeat`).
        const MAX_REPEAT: u64 = 1000;

        /// RE2's general categories: the one-letter groups and the two-letter categories.
        const CATEGORIES: &[&str] = &[
            "C", "Cc", "Cf", "Co", "Cs", "L", "Ll", "Lm", "Lo", "Lt", "Lu", "M", "Mc", "Me", "Mn",
            "N", "Nd", "Nl", "No", "P", "Pc", "Pd", "Pe", "Pf", "Pi", "Po", "Ps", "S", "Sc", "Sk",
            "Sm", "So", "Z", "Zl", "Zp", "Zs",
        ];

        /// RE2's POSIX class names (`[[:alpha:]]`).
        const POSIX: &[&str] = &[
            "alnum", "alpha", "ascii", "blank", "cntrl", "digit", "graph", "lower", "print",
            "punct", "space", "upper", "word", "xdigit",
        ];

        /// The pattern as the `regex` crate reads it with RE2's meaning, or what RE2 says is wrong with
        /// it.
        pub(crate) fn translate(pattern: &str) -> Result<String, String> {
            let mut reader = Reader {
                chars: pattern.chars().collect(),
                at: 0,
                out: String::with_capacity(pattern.len()),
                frames: vec![Frame::new()],
                flags: String::new(),
                scripts: HashMap::new(),
            };
            reader.run().map_err(clip)?;
            Ok(reader.out)
        }

        /// RE2 quotes the whole pattern in some errors: a message shows the first 60 characters of it.
        fn clip(message: String) -> String {
            match message.char_indices().nth(60) {
                Some((end, _)) => format!("{}…", message.get(..end).unwrap_or_default()),
                None => message,
            }
        }

        /// One group being read (the pattern itself is the first): what its next repetition may repeat.
        struct Frame {
            /// Whether something stands to be repeated: not at the start of the group or after `|`.
            operand: bool,
            /// Where the repetition operator that came last starts, until another token follows it.
            repeated: Option<usize>,
            /// The nested counted repetitions' product on the last thing read.
            last: u64,
            /// The largest such product in the group.
            widest: u64,
        }

        impl Frame {
            fn new() -> Self {
                Self {
                    operand: false,
                    repeated: None,
                    last: 1,
                    widest: 1,
                }
            }
        }

        /// What an escape is.
        enum Escape {
            /// A character.
            Char(char),
            /// A class (`\d`), a property (`\p{L}`), already as `regex` writes it.
            Class(String),
            /// A zero-width assertion (`\b`), as `regex` writes it.
            Assertion(&'static str),
            /// `\C`: any one character (RE2: any one byte).
            Any,
        }

        struct Reader {
            chars: Vec<char>,
            at: usize,
            out: String,
            frames: Vec<Frame>,
            /// Flag groups read and not yet written: a repetition after `(?i)` repeats what came before
            /// it (RE2), where `regex` has nothing for it to repeat, so the flags follow the repetition.
            flags: String,
            /// Whether a name is a script `regex` knows, per name.
            scripts: HashMap<String, bool>,
        }

        /// The text of `chars[from..to]`.
        fn text(chars: &[char], from: usize, to: usize) -> String {
            chars.get(from..to).unwrap_or_default().iter().collect()
        }

        /// `c` as a literal of the normalised pattern: alphanumerics as they are, anything else by code.
        fn literal(c: char) -> String {
            if c.is_ascii_alphanumeric() {
                c.to_string()
            } else {
                format!("\\x{{{:X}}}", u32::from(c))
            }
        }

        impl Reader {
            fn peek(&self, ahead: usize) -> Option<char> {
                self.chars.get(self.at + ahead).copied()
            }

            fn rest(&self) -> String {
                text(&self.chars, 0, self.chars.len())
            }

            fn frame(&mut self) -> &mut Frame {
                // The pattern's own frame is never popped.
                if self.frames.is_empty() {
                    self.frames.push(Frame::new());
                }
                let last = self.frames.len() - 1;
                &mut self.frames[last]
            }

            /// Something that can be repeated has been read.
            fn atom(&mut self) {
                let frame = self.frame();
                frame.operand = true;
                frame.repeated = None;
                frame.last = 1;
            }

            /// A token that is no repetition and no atom (a flag group, an empty `\Q\E`).
            fn other(&mut self) {
                self.frame().repeated = None;
            }

            /// Writes the flag groups waiting for a token that is no repetition.
            fn flush(&mut self) {
                let flags = std::mem::take(&mut self.flags);
                self.out.push_str(&flags);
            }

            fn push_literal(&mut self, c: char) {
                self.flush();
                self.out.push_str(&literal(c));
                self.atom();
            }

            fn run(&mut self) -> Result<(), String> {
                while let Some(c) = self.peek(0) {
                    if !matches!(c, '*' | '+' | '?' | '{' | '(') {
                        self.flush();
                    }
                    match c {
                        '(' => {
                            self.at += 1;
                            self.open()?;
                        }
                        ')' => {
                            if self.frames.len() < 2 {
                                return Err(format!("unexpected ): {}", self.rest()));
                            }
                            self.at += 1;
                            self.close();
                        }
                        '|' => {
                            self.at += 1;
                            self.out.push('|');
                            let frame = self.frame();
                            frame.operand = false;
                            frame.repeated = None;
                            frame.last = 1;
                        }
                        '*' | '+' | '?' => self.repeat(c)?,
                        '{' => self.counted()?,
                        '.' | '^' | '$' => {
                            self.at += 1;
                            self.out.push(c);
                            self.atom();
                        }
                        '[' => {
                            self.at += 1;
                            self.class()?;
                        }
                        '\\' => {
                            self.at += 1;
                            self.escape_outside()?;
                        }
                        _ => {
                            self.at += 1;
                            self.push_literal(c);
                        }
                    }
                }
                if self.frames.len() > 1 {
                    return Err(format!("missing ): {}", self.rest()));
                }
                self.flush();
                Ok(())
            }

            /// After `(`.
            fn open(&mut self) -> Result<(), String> {
                if self.peek(0) != Some('?') {
                    self.flush();
                    self.out.push('(');
                    self.push_frame();
                    return Ok(());
                }
                // Look-arounds: RE2 has none.
                let after = self.peek(1);
                if matches!(after, Some('=' | '!'))
                    || (after == Some('<') && matches!(self.peek(2), Some('=' | '!')))
                {
                    let shown = text(&self.chars, self.at, (self.at + 3).min(self.chars.len()));
                    return Err(format!(
                        "invalid perl operator: (?{}",
                        shown.get(1..).unwrap_or("")
                    ));
                }
                // A named group, `(?P<name>…)` or `(?<name>…)`: an ordinary group here.
                let name_at = match (after, self.peek(2)) {
                    (Some('P'), Some('<')) => Some(3),
                    (Some('<'), _) => Some(2),
                    _ => None,
                };
                if let Some(name_at) = name_at {
                    let from = self.at + name_at;
                    let Some(len) = self
                        .chars
                        .get(from..)
                        .and_then(|r| r.iter().position(|&c| c == '>'))
                    else {
                        return Err(format!(
                            "invalid named capture group: {}",
                            text(&self.chars, self.at - 1, self.chars.len())
                        ));
                    };
                    let name = text(&self.chars, from, from + len);
                    if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
                        return Err(format!(
                            "invalid named capture group: {}",
                            text(&self.chars, self.at - 1, from + len + 1)
                        ));
                    }
                    self.at = from + len + 1;
                    self.flush();
                    self.out.push('(');
                    self.push_frame();
                    return Ok(());
                }
                self.flag_group()
            }

            /// `(?i)`, `(?-s:…)`: `self.at` stands on the `?`.
            fn flag_group(&mut self) -> Result<(), String> {
                self.at += 1;
                let begin = self.at;
                let (mut on, mut off) = (String::new(), String::new());
                let (mut negated, mut saw) = (false, false);
                loop {
                    let Some(c) = self.peek(0) else {
                        return Err(format!(
                            "missing ): {}",
                            text(&self.chars, begin - 2, self.chars.len())
                        ));
                    };
                    self.at += 1;
                    match c {
                        'i' | 'm' | 's' | 'U' => {
                            saw = true;
                            if negated { &mut off } else { &mut on }.push(c);
                        }
                        '-' if !negated => {
                            negated = true;
                            saw = false;
                        }
                        ':' | ')' => {
                            if negated && !saw {
                                return Err(format!(
                                    "invalid perl operator: {}",
                                    text(&self.chars, begin - 2, self.at)
                                ));
                            }
                            let mut flags = on;
                            if !off.is_empty() {
                                flags.push('-');
                                flags.push_str(&off);
                            }
                            if c == ':' {
                                self.flush();
                                self.out.push_str("(?");
                                self.out.push_str(&flags);
                                self.out.push(':');
                                self.push_frame();
                            } else {
                                if !flags.is_empty() {
                                    self.flags.push_str(&format!("(?{flags})"));
                                }
                                self.other();
                            }
                            return Ok(());
                        }
                        _ => {
                            return Err(format!(
                                "invalid perl operator: {}",
                                text(&self.chars, begin - 2, self.at)
                            ));
                        }
                    }
                }
            }

            fn push_frame(&mut self) {
                self.other();
                self.frames.push(Frame::new());
            }

            /// After `)`: the group is what the enclosing group may repeat.
            fn close(&mut self) {
                let widest = self.frames.pop().map_or(1, |f| f.widest);
                self.out.push(')');
                let parent = self.frame();
                parent.operand = true;
                parent.repeated = None;
                parent.last = widest;
                parent.widest = parent.widest.max(widest);
            }

            /// `*`, `+`, `?`, and a non-greedy `?` after them.
            fn repeat(&mut self, op: char) -> Result<(), String> {
                let start = self.at;
                self.at += 1;
                let lazy = self.peek(0) == Some('?');
                if lazy {
                    self.at += 1;
                }
                if let Some(first) = self.frame().repeated {
                    return Err(format!(
                        "bad repetition operator: {}",
                        text(&self.chars, first, self.at)
                    ));
                }
                if !self.frame().operand {
                    // The reader this was quoted `op` alone; RE2 quotes the lazy `?` too (#4499).
                    return Err(format!(
                        "no argument for repetition operator: {}",
                        text(&self.chars, start, self.at)
                    ));
                }
                self.out.push(op);
                if lazy {
                    self.out.push('?');
                }
                self.frame().repeated = Some(start);
                Ok(())
            }

            /// `{n}`, `{n,}`, `{n,m}` as a repetition; any other `{` is a literal.
            fn counted(&mut self) -> Result<(), String> {
                let start = self.at;
                let Some((low, high, end)) = self.bounds(start + 1) else {
                    self.at += 1;
                    self.push_literal('{');
                    return Ok(());
                };
                self.at = end;
                let lazy = self.peek(0) == Some('?');
                if lazy {
                    self.at += 1;
                }
                let shown = text(&self.chars, start, self.at);
                if let Some(first) = self.frame().repeated {
                    return Err(format!(
                        "bad repetition operator: {}",
                        text(&self.chars, first, self.at)
                    ));
                }
                if low > MAX_REPEAT || high.is_some_and(|h| h > MAX_REPEAT || h < low) {
                    return Err(format!("invalid repetition size: {shown}"));
                }
                if !self.frame().operand {
                    return Err(format!("no argument for repetition operator: {shown}"));
                }
                // What the thing repeated nests: the product of the counts around it, at most 1,000.
                let times = high.unwrap_or(low);
                let frame = self.frame();
                if times > 0 {
                    frame.last = frame.last.saturating_mul(times);
                }
                frame.widest = frame.widest.max(frame.last);
                if frame.last > MAX_REPEAT {
                    return Err(format!("invalid repetition size: {shown}"));
                }
                frame.repeated = Some(start);
                match high {
                    Some(h) if h == low => self.out.push_str(&format!("{{{low}}}")),
                    Some(h) => self.out.push_str(&format!("{{{low},{h}}}")),
                    None => self.out.push_str(&format!("{{{low},}}")),
                }
                if lazy {
                    self.out.push('?');
                }
                Ok(())
            }

            /// The bounds of a repetition whose digits start at `from`, and where it ends, when it is
            /// one: RE2's `MaybeParseRepeat`.
            fn bounds(&self, from: usize) -> Option<(u64, Option<u64>, usize)> {
                let (low, mut at) = self.integer(from)?;
                let high = match self.chars.get(at) {
                    Some('}') => Some(low),
                    Some(',') => {
                        at += 1;
                        if self.chars.get(at) == Some(&'}') {
                            None
                        } else {
                            let (high, next) = self.integer(at)?;
                            at = next;
                            Some(high)
                        }
                    }
                    _ => return None,
                };
                (self.chars.get(at) == Some(&'}')).then_some((low, high, at + 1))
            }

            /// RE2's `ParseInteger`: digits, no leading zero before another digit, and not past nine of
            /// them.
            fn integer(&self, from: usize) -> Option<(u64, usize)> {
                let digits = self
                    .chars
                    .get(from..)?
                    .iter()
                    .take_while(|c| c.is_ascii_digit())
                    .count();
                let first = self.chars.get(from)?;
                if digits == 0 || (digits > 1 && *first == '0') || digits > 9 {
                    return None;
                }
                let value = self
                    .chars
                    .get(from..from + digits)?
                    .iter()
                    .filter_map(|c| c.to_digit(10))
                    .fold(0u64, |n, d| n * 10 + u64::from(d));
                Some((value, from + digits))
            }

            /// After a backslash, outside a class.
            fn escape_outside(&mut self) -> Result<(), String> {
                if self.peek(0) == Some('Q') {
                    self.at += 1;
                    // Everything to `\E` (or the end) is literal.
                    let mut any = false;
                    while let Some(c) = self.peek(0) {
                        if c == '\\' && self.peek(1) == Some('E') {
                            self.at += 2;
                            break;
                        }
                        self.at += 1;
                        self.push_literal(c);
                        any = true;
                    }
                    if !any {
                        self.other();
                    }
                    return Ok(());
                }
                match self.escape(false)? {
                    Escape::Char(c) => self.push_literal(c),
                    Escape::Class(class) => {
                        self.out.push_str(&class);
                        self.atom();
                    }
                    Escape::Assertion(a) => {
                        self.out.push_str(a);
                        self.atom();
                    }
                    Escape::Any => {
                        self.out.push_str("(?s:.)");
                        self.atom();
                    }
                }
                Ok(())
            }

            /// The escape after a backslash that `self.at` stands past.
            fn escape(&mut self, in_class: bool) -> Result<Escape, String> {
                let Some(c) = self.peek(0) else {
                    return Err("trailing backslash at end of regexp".to_owned());
                };
                self.at += 1;
                let bad = |c: char| Err(format!("invalid escape sequence: \\{c}"));
                match c {
                    '0'..='7' => {
                        // `\1` to `\7` alone is a back-reference; with an octal digit after it an
                        // octal escape, and `\0` always one: up to three digits.
                        if c != '0' && !matches!(self.peek(0), Some('0'..='7')) {
                            return bad(c);
                        }
                        let mut code = c.to_digit(8).unwrap_or(0);
                        for _ in 0..2 {
                            let Some(d) = self.peek(0).and_then(|d| d.to_digit(8)) else {
                                break;
                            };
                            code = code * 8 + d;
                            self.at += 1;
                        }
                        Ok(Escape::Char(char::from_u32(code).unwrap_or('\u{FFFD}')))
                    }
                    'x' => self.hex(),
                    'a' => Ok(Escape::Char('\u{7}')),
                    'f' => Ok(Escape::Char('\u{c}')),
                    'n' => Ok(Escape::Char('\n')),
                    'r' => Ok(Escape::Char('\r')),
                    't' => Ok(Escape::Char('\t')),
                    'v' => Ok(Escape::Char('\u{b}')),
                    'd' | 'D' | 's' | 'S' | 'w' | 'W' => Ok(Escape::Class(format!("\\{c}"))),
                    'p' | 'P' => self.property(c == 'P'),
                    'A' if !in_class => Ok(Escape::Assertion("\\A")),
                    'z' if !in_class => Ok(Escape::Assertion("\\z")),
                    'b' if !in_class => Ok(Escape::Assertion("\\b")),
                    'B' if !in_class => Ok(Escape::Assertion("\\B")),
                    'C' if !in_class => Ok(Escape::Any),
                    // Any other ASCII character that is no letter or digit stands for itself.
                    c if c.is_ascii() && !c.is_ascii_alphanumeric() => Ok(Escape::Char(c)),
                    c => bad(c),
                }
            }

            /// After `\x`: two hexadecimal digits, or any number in braces up to U+10FFFF.
            fn hex(&mut self) -> Result<Escape, String> {
                let begin = self.at - 2;
                let bad = |reader: &Self| {
                    Err(format!(
                        "invalid escape sequence: {}",
                        text(
                            &reader.chars,
                            begin,
                            (reader.at + 1).min(reader.chars.len())
                        )
                    ))
                };
                let digit = |c: Option<char>| c.and_then(|c| c.to_digit(16));
                let mut code = 0u32;
                if self.peek(0) == Some('{') {
                    self.at += 1;
                    let mut digits = 0;
                    while let Some(d) = digit(self.peek(0)) {
                        code = code.saturating_mul(16).saturating_add(d);
                        if code > 0x10_FFFF {
                            return bad(self);
                        }
                        digits += 1;
                        self.at += 1;
                    }
                    if digits == 0 || self.peek(0) != Some('}') {
                        return bad(self);
                    }
                    self.at += 1;
                } else {
                    for _ in 0..2 {
                        let Some(d) = digit(self.peek(0)) else {
                            return bad(self);
                        };
                        code = code * 16 + d;
                        self.at += 1;
                    }
                }
                // RE2 reads a surrogate; `regex` has no such character.
                Ok(Escape::Char(char::from_u32(code).unwrap_or('\u{FFFD}')))
            }

            /// After `\p` or `\P`: `\pL`, `\p{Greek}`, `\p{^Lu}`: RE2's categories, `Any` and scripts.
            fn property(&mut self, negated: bool) -> Result<Escape, String> {
                let begin = self.at - 2;
                let bad = |reader: &Self| {
                    Err(format!(
                        "invalid character class range: {}",
                        text(&reader.chars, begin, reader.at.min(reader.chars.len()))
                    ))
                };
                let name = match self.peek(0) {
                    Some('{') => {
                        let from = self.at + 1;
                        let Some(len) = self
                            .chars
                            .get(from..)
                            .and_then(|r| r.iter().position(|&c| c == '}'))
                        else {
                            self.at = self.chars.len();
                            return bad(self);
                        };
                        self.at = from + len + 1;
                        text(&self.chars, from, from + len)
                    }
                    Some(c) => {
                        self.at += 1;
                        c.to_string()
                    }
                    None => return bad(self),
                };
                let (negated, name) = match name.strip_prefix('^') {
                    Some(rest) => (!negated, rest.to_owned()),
                    None => (negated, name),
                };
                if !self.known_property(&name) {
                    return bad(self);
                }
                Ok(Escape::Class(format!(
                    "\\{}{{{name}}}",
                    if negated { 'P' } else { 'p' }
                )))
            }

            fn known_property(&mut self, name: &str) -> bool {
                if name == "Any" || CATEGORIES.contains(&name) {
                    return true;
                }
                // A script: a name `regex` knows as one. `regex` matches names loosely (`IsLatin`,
                // `latin`, `OldItalic`), RE2 exactly: words of one capital and lower-case letters, joined
                // by `_` (and `SignWriting`).
                let shaped = name == "SignWriting"
                    || name.split('_').all(|word| {
                        let mut chars = word.chars();
                        chars.next().is_some_and(|c| c.is_ascii_uppercase())
                            && chars.all(|c| c.is_ascii_lowercase())
                    });
                shaped
                    && *self.scripts.entry(name.to_owned()).or_insert_with(|| {
                        regex::Regex::new(&format!("\\p{{Script={name}}}")).is_ok()
                    })
            }

            /// After `[`: items are literals, ranges, `\d`-style classes and `[:alpha:]`.
            fn class(&mut self) -> Result<(), String> {
                let begin = self.at - 1;
                let mut class = String::from("[");
                if self.peek(0) == Some('^') {
                    self.at += 1;
                    class.push('^');
                }
                let mut first = true;
                loop {
                    let Some(c) = self.peek(0) else {
                        return Err(format!(
                            "missing ]: {}",
                            text(&self.chars, begin, self.chars.len())
                        ));
                    };
                    self.at += 1;
                    if c == ']' && !first {
                        break;
                    }
                    first = false;
                    if c == '[' && self.peek(0) == Some(':') {
                        let close = self
                            .chars
                            .get(self.at + 1..)
                            .and_then(|r| r.windows(2).position(|w| w == [':', ']']));
                        if let Some(len) = close {
                            let name = text(&self.chars, self.at + 1, self.at + 1 + len);
                            if !POSIX.contains(&name.strip_prefix('^').unwrap_or(&name)) {
                                return Err(format!("invalid character class range: [:{name}:]"));
                            }
                            self.at += len + 3;
                            class.push_str(&format!("[:{name}:]"));
                            continue;
                        }
                    }
                    let low = if c == '\\' {
                        match self.escape(true)? {
                            Escape::Char(c) => c,
                            Escape::Class(set) => {
                                class.push_str(&set);
                                continue;
                            }
                            Escape::Assertion(_) | Escape::Any => {
                                return Err("invalid escape sequence".to_owned());
                            }
                        }
                    } else {
                        c
                    };
                    // A range, unless the dash is the last thing in the class.
                    if self.peek(0) == Some('-') && self.peek(1).is_some_and(|n| n != ']') {
                        self.at += 1;
                        let Some(h) = self.peek(0) else {
                            break;
                        };
                        self.at += 1;
                        let high = if h == '\\' {
                            match self.escape(true)? {
                                Escape::Char(c) => c,
                                _ => return Err("invalid escape sequence".to_owned()),
                            }
                        } else {
                            h
                        };
                        if low > high {
                            return Err(format!("invalid character class range: {low}-{high}"));
                        }
                        class.push_str(&literal(low));
                        class.push('-');
                        class.push_str(&literal(high));
                    } else {
                        class.push_str(&literal(low));
                    }
                }
                class.push(']');
                self.out.push_str(&class);
                self.atom();
                Ok(())
            }
        }
    }

    /// The pieces the corpus is built from: every construct of RE2's syntax, its edges, and
    /// characters of more than one byte.
    const ALPHABET: &[&str] = &[
        "a",
        "b",
        "Z",
        "0",
        "1",
        "7",
        "8",
        "9",
        "12",
        "999999999",
        "1000",
        "1001",
        "500",
        "3",
        "-",
        "_",
        " ",
        "\\",
        ".",
        "^",
        "$",
        "|",
        "(",
        ")",
        "[",
        "]",
        "{",
        "}",
        ",",
        "*",
        "+",
        "?",
        ":",
        "<",
        ">",
        "=",
        "!",
        "&",
        "~",
        "#",
        "é",
        "\u{1F600}",
        "\\d",
        "\\D",
        "\\w",
        "\\s",
        "\\b",
        "\\B",
        "\\A",
        "\\z",
        "\\C",
        "\\Q",
        "\\E",
        "\\x",
        "\\x41",
        "\\x{263A}",
        "\\x{D800}",
        "\\x{110000}",
        "\\x{",
        "\\p",
        "\\P",
        "\\pL",
        "\\p{L}",
        "\\p{^Lu}",
        "\\p{Greek}",
        "\\p{Latin",
        "\\p{Bogus}",
        "\\p{Any}",
        "\\p{Old_Italic}",
        "\\p{SignWriting}",
        "\\1",
        "\\0",
        "\\012",
        "\\12",
        "\\n",
        "\\t",
        "\\.",
        "\\_",
        "\\é",
        "\\q",
        "(?",
        "(?i",
        "(?i)",
        "(?-s)",
        "(?i-s:",
        "(?-)",
        "(?x)",
        "(?P<n>",
        "(?<n>",
        "(?P<",
        "(?<",
        "(?=",
        "(?!",
        "(?<=",
        "(?<!",
        "(?>",
        "[:alpha:]",
        "[:^digit:]",
        "[:nope:]",
        "[[:",
        "{2}",
        "{2,}",
        "{2,3}",
        "{3,2}",
        "{,3}",
        "{0}",
        "{07}",
        "{1,1}",
        "*?",
        "+?",
        "a-z",
        "z-a",
    ];

    /// A deterministic corpus: short patterns of the pieces, every one of one and two pieces,
    /// and random ones of up to twelve.
    fn corpus() -> Vec<String> {
        let mut patterns = vec![String::new()];
        for a in ALPHABET {
            patterns.push((*a).to_owned());
            for b in ALPHABET {
                patterns.push(format!("{a}{b}"));
            }
        }
        let mut seed: u32 = 4121;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as usize
        };
        for _ in 0..60_000 {
            let n = next() % 12;
            patterns.push((0..n).map(|_| ALPHABET[next() % ALPHABET.len()]).collect());
        }
        patterns.push("(".repeat(5000) + "a");
        patterns.push(format!("({}", "a".repeat(5000)));
        patterns.push("(a{500}".repeat(3) + &")".repeat(3));
        patterns
    }

    /// RE2's words quote the operator whole, its lazy `?` too. Each message is google-re2's.
    #[test]
    fn a_repetition_of_nothing_is_quoted_with_its_lazy_mark() {
        for (pattern, quoted) in [
            ("*.exe", "*"),
            (r"cmd\.exe|+x", "+"),
            ("(*?a)", "*?"),
            ("a|+?", "+?"),
            ("??", "??"),
            ("a|{2}?", "{2}?"),
        ] {
            assert_eq!(
                translate(pattern),
                Err(format!("no argument for repetition operator: {quoted}")),
                "{pattern}"
            );
        }
    }

    #[test]
    fn the_core_reader_translates_as_the_reader_it_replaced() {
        for pattern in corpus() {
            assert_eq!(
                translate(&pattern),
                before::translate(&pattern),
                "{pattern:?}"
            );
        }
    }
}
