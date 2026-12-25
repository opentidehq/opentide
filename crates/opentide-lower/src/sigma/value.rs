//! A Sigma value as its characters and wildcards, and what the modifiers that rewrite a text make
//! of it: `windash`, `base64`, `base64offset` and the UTF-16 ones.
//!
//! Each function here is one of pySigma's: on `SigmaHQ`'s rules and on random values the two gave the
//! same texts (#4521).
//!
//! Verus: out of scope (rule 5): it mirrors the specification's modifiers, which nothing but
//! pySigma defines to the character

/// A part of a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Part {
    /// These characters.
    Text(String),
    /// `*`: any run of characters.
    Any,
    /// `?`: one character.
    One,
}

/// A value: its parts, no two texts next to each other.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Pattern(pub(super) Vec<Part>);

/// How a pattern is compared, when one plain text says it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Shape {
    /// The whole field is the text.
    Whole,
    /// It starts with the text.
    Prefix,
    /// It ends with it.
    Suffix,
    /// It has it.
    Contains,
    /// Only a pattern says it.
    Glob,
}

/// The dashes that `windash` takes for one another.
const DASHES: [char; 5] = ['-', '/', '\u{2013}', '\u{2014}', '\u{2015}'];

/// The most dashes of one value that pySigma replaces.
const MOST_DASHES: usize = 3;

impl Pattern {
    /// The value of a text as a rule writes it. A backslash makes a `*`, a `?` or a backslash after
    /// it a plain character, and is one itself before any other.
    pub(super) fn read(text: &str) -> Self {
        let mut of = Self::default();
        let mut rest = text.chars().peekable();
        while let Some(c) = rest.next() {
            match c {
                '\\' => match rest.next_if(|next| matches!(next, '*' | '?' | '\\')) {
                    Some(escaped) => of.push(escaped),
                    None => of.push('\\'),
                },
                '*' => of.0.push(Part::Any),
                '?' => of.0.push(Part::One),
                other => of.push(other),
            }
        }
        of
    }

    /// A text without wildcards.
    pub(super) fn plain(text: &str) -> Self {
        if text.is_empty() {
            Self::default()
        } else {
            Self(vec![Part::Text(text.to_owned())])
        }
    }

    fn push(&mut self, c: char) {
        if let Some(Part::Text(text)) = self.0.last_mut() {
            text.push(c);
        } else {
            self.0.push(Part::Text(c.to_string()));
        }
    }

    /// Whether it is the empty text.
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Its text, where it has no wildcard.
    pub(super) fn as_plain(&self) -> Option<&str> {
        match self.0.as_slice() {
            [] => Some(""),
            [Part::Text(text)] => Some(text),
            _ => None,
        }
    }

    /// The same with anything before it.
    pub(super) fn open_start(mut self) -> Self {
        if self.0.first() != Some(&Part::Any) {
            self.0.insert(0, Part::Any);
        }
        self
    }

    /// The same with anything after it.
    pub(super) fn open_end(mut self) -> Self {
        if self.0.last() != Some(&Part::Any) {
            self.0.push(Part::Any);
        }
        self
    }

    /// How it is compared, and with which text.
    pub(super) fn shape(&self) -> (Shape, &str) {
        match self.0.as_slice() {
            [] => (Shape::Whole, ""),
            [Part::Text(t)] => (Shape::Whole, t),
            [Part::Text(t), Part::Any] => (Shape::Prefix, t),
            [Part::Any, Part::Text(t)] => (Shape::Suffix, t),
            [Part::Any, Part::Text(t), Part::Any] => (Shape::Contains, t),
            _ => (Shape::Glob, ""),
        }
    }

    /// As a module's `glob` writes it.
    pub(super) fn glob(&self) -> String {
        let mut out = String::new();
        for part in &self.0 {
            match part {
                Part::Any => out.push('*'),
                Part::One => out.push('?'),
                Part::Text(text) => {
                    for c in text.chars() {
                        if matches!(c, '*' | '?' | '\\') {
                            out.push('\\');
                        }
                        out.push(c);
                    }
                }
            }
        }
        out
    }

    /// Whether how letter case is ignored can change what it matches. A folding turns no other
    /// character into one of ASCII that is not a letter, so a text of those alone is found alike
    /// under each; it may change how many characters there are, which a `?` counts.
    pub(super) fn has_case(&self) -> bool {
        self.0.iter().any(|part| match part {
            Part::Any => false,
            Part::One => true,
            Part::Text(text) => text
                .chars()
                .any(|c| c.is_ascii_alphabetic() || !c.is_ascii()),
        })
    }

    fn each_text(&self, with: impl Fn(&str) -> String) -> Self {
        Self(
            self.0
                .iter()
                .map(|part| match part {
                    Part::Text(text) => Part::Text(with(text)),
                    other => other.clone(),
                })
                .collect(),
        )
    }

    /// Every dash `windash` knows, written `-`.
    pub(super) fn one_dash(&self) -> Self {
        self.each_text(|text| text.replace(DASHES, "-"))
    }

    /// The values pySigma makes of it for `windash`: a `-` or `/` that starts a word, and has no
    /// word before it, as each of the five. With `any`, as the specification has it: every dash as
    /// each of them. `None` past three of them, which pySigma refuses.
    pub(super) fn windash(&self, any: bool) -> Option<Vec<Self>> {
        let mut made: Vec<Vec<Part>> = vec![Vec::new()];
        let mut found = 0;
        for part in &self.0 {
            let Part::Text(text) = part else {
                for of in &mut made {
                    of.push(part.clone());
                }
                continue;
            };
            let mut texts = vec![String::new()];
            let mut before = None;
            let mut rest = text.chars().peekable();
            while let Some(c) = rest.next() {
                let starts = matches!(c, '-' | '/')
                    && !before.is_some_and(is_word)
                    && rest.peek().copied().is_some_and(is_word);
                if starts || (any && DASHES.contains(&c)) {
                    found += 1;
                    if found > MOST_DASHES {
                        return None;
                    }
                    texts = texts
                        .iter()
                        .flat_map(|t| DASHES.iter().map(move |dash| format!("{t}{dash}")))
                        .collect();
                } else {
                    for text in &mut texts {
                        text.push(c);
                    }
                }
                before = Some(c);
            }
            made = made
                .iter()
                .flat_map(|of| {
                    texts.iter().map(move |text| {
                        let mut of = of.clone();
                        of.push(Part::Text(text.clone()));
                        of
                    })
                })
                .collect();
        }
        Some(made.into_iter().map(Self).collect())
    }

    /// How many of its characters are dashes `windash` knows.
    pub(super) fn dashes(&self) -> usize {
        self.0
            .iter()
            .map(|part| match part {
                Part::Text(text) => text.matches(DASHES).count(),
                _ => 0,
            })
            .sum()
    }

    /// The text with a NUL beside each character, as a UTF-16 text of ASCII is when its bytes are
    /// read one by one. `None` for any other text.
    pub(super) fn wide(&self, high_first: bool) -> Option<Self> {
        let ascii = self.0.iter().all(|part| match part {
            Part::Text(text) => text.is_ascii(),
            _ => true,
        });
        ascii.then(|| {
            self.each_text(|text| {
                text.chars()
                    .flat_map(|c| if high_first { ['\0', c] } else { [c, '\0'] })
                    .collect()
            })
        })
    }
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// How the bytes of a text are made before Base64 encodes them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Encoding {
    /// `utf16le`, `wide`.
    LittleEndian,
    /// `utf16be`.
    BigEndian,
    /// `utf16`: little endian after a byte order mark.
    Marked,
}

/// The bytes of a text.
pub(super) fn bytes(text: &str, encoding: Option<Encoding>) -> Vec<u8> {
    match encoding {
        None => text.as_bytes().to_vec(),
        Some(Encoding::BigEndian) => text.encode_utf16().flat_map(u16::to_be_bytes).collect(),
        Some(Encoding::LittleEndian) => text.encode_utf16().flat_map(u16::to_le_bytes).collect(),
        Some(Encoding::Marked) => [0xFF, 0xFE]
            .into_iter()
            .chain(text.encode_utf16().flat_map(u16::to_le_bytes))
            .collect(),
    }
}

/// Base64, padded.
pub(super) fn base64(of: &[u8]) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(of.len().div_ceil(3) * 4);
    for three in of.chunks(3) {
        let byte = |n: usize| u32::from(three.get(n).copied().unwrap_or(0));
        let bits = byte(0) << 16 | byte(1) << 8 | byte(2);
        for n in 0..4 {
            if n > three.len() {
                out.push('=');
                continue;
            }
            let digit = (bits >> (18 - 6 * n)) & 0x3F;
            let at = usize::try_from(digit).unwrap_or(0);
            out.push(DIGITS.get(at).copied().map_or('=', char::from));
        }
    }
    out
}

/// What of a text's Base64 is the same whatever stands around the text, for each of the three
/// places it may start at in a group of three bytes.
pub(super) fn base64_offsets(of: &[u8]) -> [String; 3] {
    [0_usize, 1, 2].map(|before| {
        let padded: Vec<u8> = std::iter::repeat_n(b' ', before)
            .chain(of.iter().copied())
            .collect();
        let whole = base64(&padded);
        let start = [0, 2, 3].get(before).copied().unwrap_or(0);
        // The last characters hold bits of what follows, unless the text fills its last group.
        let end = match padded.len() % 3 {
            0 => 0,
            1 => 3,
            _ => 2,
        };
        whole
            .get(start..whole.len().saturating_sub(end))
            .unwrap_or_default()
            .to_owned()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(of: &str) -> Part {
        Part::Text(of.to_owned())
    }

    #[test]
    fn a_backslash_escapes_a_wildcard_and_itself_alone() {
        let read = |of| Pattern::read(of).0;
        assert_eq!(read(r"\cmd.exe"), [text(r"\cmd.exe")]);
        assert_eq!(read(r"a\*b"), [text("a*b")]);
        assert_eq!(read(r"a\\*b"), [text(r"a\"), Part::Any, text("b")]);
        assert_eq!(read(r"a\\\*?"), [text(r"a\*"), Part::One]);
        assert_eq!(read(r"a\"), [text(r"a\")]);
        assert_eq!(Pattern::read(r"\\srv\*?*").glob(), r"\\srv\*?*");
        assert_eq!(Pattern::read(r"C:\x*y").glob(), r"C:\\x*y");
    }

    #[test]
    fn a_wildcard_at_the_ends_alone_needs_no_glob() {
        let shape = |of| Pattern::read(of).shape().0;
        assert_eq!(shape("ab"), Shape::Whole);
        assert_eq!(shape("ab*"), Shape::Prefix);
        assert_eq!(shape("*ab"), Shape::Suffix);
        assert_eq!(shape("*ab*"), Shape::Contains);
        assert_eq!(shape("*"), Shape::Glob);
        assert_eq!(shape("a*b"), Shape::Glob);
        assert_eq!(shape("*a?"), Shape::Glob);
    }

    #[test]
    fn a_dash_is_replaced_where_a_word_starts() {
        let made = |of: &str| {
            Pattern::read(of).windash(false).map(|all| {
                all.iter()
                    .map(|p| p.as_plain().unwrap_or_default().to_owned())
                    .collect::<Vec<_>>()
            })
        };
        assert_eq!(
            made(" -a-b "),
            Some(
                [" -a-b ", " /a-b ", " –a-b ", " —a-b ", " ―a-b "]
                    .map(str::to_owned)
                    .to_vec()
            )
        );
        assert_eq!(made("a - b"), Some(vec!["a - b".to_owned()]));
        assert_eq!(made("-a /b").map(|all| all.len()), Some(25));
        assert_eq!(made("-a -b -c -d"), None);
        assert_eq!(
            Pattern::read("a-b").windash(true).map(|all| all.len()),
            Some(5)
        );
    }

    #[test]
    fn base64_is_that_of_the_bytes() {
        assert_eq!(base64(b""), "");
        assert_eq!(base64(b"a"), "YQ==");
        assert_eq!(base64(b"ab"), "YWI=");
        assert_eq!(base64(b"foobar"), "Zm9vYmFy");
        assert_eq!(
            base64_offsets(b"foobar"),
            ["Zm9vYmFy", "Zvb2Jhc", "mb29iYX"]
        );
        assert_eq!(base64(&bytes("é", Some(Encoding::Marked))), "//7pAA==");
        assert_eq!(base64(&bytes("a", Some(Encoding::BigEndian))), "AGE=");
        assert_eq!(base64(&bytes("a", Some(Encoding::LittleEndian))), "YQA=");
    }
}
