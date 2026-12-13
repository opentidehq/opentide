//! A TOML string value as the text it holds, with each byte of that text
//! mapped back to the bytes that wrote it (basic and literal strings, one
//! line or many), so a check of the text can be placed in the file: an
//! escape (`\n`, `\"`, `é`) is one place however many bytes it writes,
//! and a multi-line string's first newline and line-ending backslashes are
//! not part of the text.

/// The text a string holds and where each of its bytes was written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decoded {
    /// What the string holds.
    pub text: String,
    /// For each byte of `text`, where the character that holds it starts in
    /// the file.
    pub starts: Vec<usize>,
    /// For each byte of `text`, where that character's source ends.
    pub ends: Vec<usize>,
}

impl Decoded {
    /// The file bytes that wrote `start..end` of the text: from where its
    /// first byte was written to where its last byte's character ends.
    /// `None` for an empty or out-of-range span.
    #[must_use]
    pub fn source_span(&self, start: usize, end: usize) -> Option<std::ops::Range<usize>> {
        if start >= end || end > self.text.len() {
            return None;
        }
        Some(*self.starts.get(start)?..*self.ends.get(end - 1)?)
    }

    fn push(&mut self, ch: char, from: usize, to: usize) {
        let mut buffer = [0; 4];
        let bytes = ch.encode_utf8(&mut buffer).len();
        self.text.push(ch);
        for _ in 0..bytes {
            self.starts.push(from);
            self.ends.push(to);
        }
    }
}

/// The string written as `raw` (its delimiters included), which starts at
/// byte `base` of the file. `None` when it is not a well-formed TOML string.
#[must_use]
pub fn decode(raw: &str, base: usize) -> Option<Decoded> {
    let (quote, multi) = if raw.starts_with("\"\"\"") {
        ('"', true)
    } else if raw.starts_with("'''") {
        ('\'', true)
    } else if raw.starts_with('"') {
        ('"', false)
    } else if raw.starts_with('\'') {
        ('\'', false)
    } else {
        return None;
    };
    let width = if multi { 3 } else { 1 };
    let delimiter = raw.get(..width)?;
    if !raw.ends_with(delimiter) {
        return None;
    }
    let body_start = width;
    let body_end = raw.len() - width;
    let mut body = raw.get(body_start..body_end)?;
    let mut offset = base + body_start;
    if multi {
        // The first newline of a multi-line string is not part of it.
        let skip = if body.starts_with("\r\n") {
            2
        } else {
            usize::from(body.starts_with('\n'))
        };
        body = body.get(skip..)?;
        offset += skip;
    }
    let mut out = Decoded {
        text: String::new(),
        starts: Vec::new(),
        ends: Vec::new(),
    };
    let mut chars = body.char_indices().peekable();
    while let Some((at, ch)) = chars.next() {
        let from = offset + at;
        if quote == '\'' || ch != '\\' {
            // The delimiter inside a one-line string would have ended it.
            if !multi && ch == quote {
                return None;
            }
            out.push(ch, from, from + ch.len_utf8());
            continue;
        }
        let (_, escape) = chars.next()?;
        let value = match escape {
            'b' => '\u{8}',
            't' => '\t',
            'n' => '\n',
            'f' => '\u{c}',
            'r' => '\r',
            'e' => '\u{1b}',
            '"' => '"',
            '\\' => '\\',
            'x' | 'u' | 'U' => {
                let digits = match escape {
                    'x' => 2,
                    'u' => 4,
                    _ => 8,
                };
                let mut code = 0u32;
                for _ in 0..digits {
                    let (_, digit) = chars.next()?;
                    code = code.checked_mul(16)? + digit.to_digit(16)?;
                }
                char::from_u32(code)?
            }
            // A line-ending backslash: it and all white space after it,
            // newlines included, are dropped (multi-line strings only).
            ' ' | '\t' | '\r' | '\n' if multi => {
                let mut ended = escape == '\n';
                while let Some(&(_, next)) = chars.peek() {
                    match next {
                        ' ' | '\t' => {}
                        '\n' => ended = true,
                        '\r' => {}
                        _ => break,
                    }
                    chars.next();
                }
                if !ended {
                    return None;
                }
                continue;
            }
            _ => return None,
        };
        let to = chars
            .peek()
            .map_or(offset + body.len(), |&(next, _)| offset + next);
        out.push(value, from, to);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spans(decoded: &Decoded, needle: &str, source: &str) -> String {
        let at = decoded.text.find(needle).unwrap();
        let span = decoded.source_span(at, at + needle.len()).unwrap();
        source.get(span).unwrap().to_owned()
    }

    #[test]
    fn a_literal_string_holds_what_is_written() {
        let raw = r"'a\nb'";
        let decoded = decode(raw, 0).unwrap();
        assert_eq!(decoded.text, r"a\nb");
        assert_eq!(spans(&decoded, "b", raw), "b");
        assert_eq!(decode("'a", 0), None);
        assert_eq!(decode("'a'b'", 0), None);
    }

    #[test]
    fn a_basic_string_decodes_each_escape_to_the_bytes_that_wrote_it() {
        let raw = r#""a\"b\\c\n\u00e9\x41\e!""#;
        let decoded = decode(raw, 10).unwrap();
        assert_eq!(decoded.text, "a\"b\\c\n\u{e9}A\u{1b}!");
        // `b` is after the escaped quote: file offset base + 1 + 1 + 2 + ...
        let at = decoded.text.find('b').unwrap();
        assert_eq!(decoded.source_span(at, at + 1), Some(14..15));
        let quote = decoded.text.find('"').unwrap();
        assert_eq!(decoded.source_span(quote, quote + 1), Some(12..14));
        // Two bytes of text, one place: the escape's (`\u00e9`, bytes 10..16
        // of the string, so 20..26 of the file).
        let accent = decoded.text.find('\u{e9}').unwrap();
        assert_eq!(decoded.source_span(accent, accent + 2), Some(20..26));
        assert_eq!(decoded.source_span(accent, accent + 1), Some(20..26));
        assert_eq!(raw.get(10..16), Some("\\u00e9"));
    }

    #[test]
    fn every_escape_of_a_basic_string_is_decoded() {
        let decoded = decode(r#""\b\t\n\f\r\e\"\\""#, 0).unwrap();
        assert_eq!(decoded.text, "\u{8}\t\n\u{c}\r\u{1b}\"\\");
        // An escape at the end of the text ends where the quote begins.
        let raw = r#""a\n""#;
        let decoded = decode(raw, 7).unwrap();
        assert_eq!(decoded.source_span(1, 2), Some(9..11));
        assert_eq!(decoded.source_span(0, 2), Some(8..11));
        // A string with only a delimiter, or none closed, is none.
        assert_eq!(decode("\"", 0), None);
        assert_eq!(decode("\"\"\"", 0), None);
        assert_eq!(decode("'''", 0), None);
    }

    #[test]
    fn a_line_ending_backslash_takes_the_white_space_and_newlines_after_it() {
        // A backslash, blank lines and indentation: nothing between the words.
        assert_eq!(decode("\"\"\"a\\\n\n\n  b\"\"\"", 0).unwrap().text, "ab");
        // White space before the newline, and carriage returns among them.
        assert_eq!(decode("\"\"\"a\\ \t\nb\"\"\"", 0).unwrap().text, "ab");
        assert_eq!(decode("\"\"\"a\\\r\n\r\n b\"\"\"", 0).unwrap().text, "ab");
        assert_eq!(decode("\"\"\"a\\\n\r\n b\"\"\"", 0).unwrap().text, "ab");
        // Only a multi-line string has one.
        assert_eq!(decode("\"a\\\nb\"", 0), None);
        assert_eq!(decode("\"a\\ \nb\"", 0), None);
    }

    #[test]
    fn a_bad_escape_or_a_bare_quote_is_no_string() {
        assert_eq!(decode(r#""a\qb""#, 0), None);
        assert_eq!(decode(r#""a\u00""#, 0), None);
        assert_eq!(decode(r#""a\uD800""#, 0), None);
        assert_eq!(decode(r#""a"b""#, 0), None);
        assert_eq!(decode("plain", 0), None);
        assert_eq!(decode("\"\"", 0).unwrap().text, "");
    }

    #[test]
    fn a_multi_line_string_drops_its_first_newline_and_line_ending_backslashes() {
        let raw = "\"\"\"\nab \\\n   cd\\t\n\"\"\"";
        let decoded = decode(raw, 0).unwrap();
        assert_eq!(decoded.text, "ab cd\t\n");
        assert_eq!(spans(&decoded, "cd", raw), "cd");
        let literal = "'''\r\nx\\y\n'''";
        let decoded = decode(literal, 0).unwrap();
        assert_eq!(decoded.text, "x\\y\n");
        assert_eq!(decoded.source_span(0, 1), Some(5..6));
        // A quote or two inside a multi-line string is text.
        assert_eq!(decode("\"\"\"a\"\"b\"\"\"", 0).unwrap().text, "a\"\"b");
        // A backslash and white space that ends no line is no escape.
        assert_eq!(decode("\"\"\"a\\ b\"\"\"", 0), None);
    }

    #[test]
    fn a_span_of_the_text_is_empty_or_inside_it() {
        let decoded = decode("'abc'", 0).unwrap();
        assert_eq!(decoded.source_span(1, 3), Some(2..4));
        assert_eq!(decoded.source_span(2, 2), None);
        assert_eq!(decoded.source_span(0, 4), None);
        assert_eq!(decoded.source_span(3, 1), None);
    }
}
