//! What follows a key or a dash on a line, for the highlighter: a trailing
//! comment, and the flow collections (`[a, b]`, `{a: 1}`), coloured item by
//! item as a block list or mapping is (#4397). A collection may go on over
//! the next lines: [`Flow`] is what stays open between two of them.
//!
//! Verus: out of scope (rule 2): a token's colour; the quoted scan is `opentide-parse`'s, proved

use super::{
    ByteSpan, TideFieldRef, highlight_scalar, join_field_path, lookup_field, push_span,
    tide_key_capture_at_or,
};
use opentide_parse::{ByteSet, Escape, QuoteRule, quoted_body};

/// The end of the quoted scalar whose opening `quote` is just before `from`:
/// the offset after its closing quote, or `None` when `text` does not close it.
fn quoted_end(text: &str, from: usize, quote: u8) -> Option<usize> {
    let rule = QuoteRule {
        delim: quote,
        escape: if quote == b'"' {
            Escape::Backslash
        } else {
            Escape::Doubled
        },
        stops: ByteSet::none(),
        unescaped: ByteSet::none(),
    };
    quoted_body(text.as_bytes(), from, rule).ok()
}

fn is_blank(b: u8) -> bool {
    matches!(b, b' ' | b'\t')
}

fn skip_blanks(text: &str, from: usize) -> usize {
    let blanks = text.bytes().skip(from).take_while(|b| is_blank(*b)).count();
    from + blanks
}

/// A `#` at `at` starts a comment: it is first on the line or after a blank.
fn starts_comment(text: &str, at: usize) -> bool {
    let bytes = text.as_bytes();
    bytes.get(at) == Some(&b'#')
        && at
            .checked_sub(1)
            .and_then(|before| bytes.get(before))
            .is_none_or(|b| is_blank(*b))
}

/// Where the comment after the block value at `from` of `line` starts. A `#`
/// in a quoted scalar, or one no blank comes before, is the value's.
fn comment_after(line: &str, from: usize) -> Option<usize> {
    let first = skip_blanks(line, from);
    let after = match line.as_bytes().get(first) {
        Some(&quote @ (b'"' | b'\'')) => quoted_end(line, first + 1, quote)?,
        _ => first,
    };
    (after..line.len()).find(|at| starts_comment(line, *at))
}

/// The longest field path followed into a collection. No field's is near it,
/// and each level copies its own: without a limit, keys nested in keys cost
/// the square of their number.
const LONGEST_PATH: usize = 256;

/// A collection still open. A path is `None` past [`LONGEST_PATH`].
struct Level {
    /// The field its items are.
    path: Option<String>,
    /// The field the value after the last key is; the items' without a key.
    value: Option<String>,
}

impl Level {
    fn new(path: Option<String>) -> Self {
        Self {
            value: path.clone(),
            path,
        }
    }

    fn at_key(&mut self, key: &str) {
        self.value = self
            .path
            .as_deref()
            .filter(|path| path.len() + key.len() < LONGEST_PATH)
            .map(|path| join_field_path(path, key));
    }
}

/// The flow collections open at the end of a line.
#[derive(Default)]
pub(super) struct Flow {
    levels: Vec<Level>,
    /// The quote of a scalar that the line did not close.
    quote: Option<u8>,
    /// The column of the key or dash the outermost collection belongs to.
    indent: usize,
}

/// Where the spans of a line go: `byte` is the line's offset in its document.
pub(super) struct Line<'a> {
    pub(super) spans: &'a mut Vec<(ByteSpan, &'static str)>,
    pub(super) skip: &'a [ByteSpan],
    pub(super) schema: &'a str,
    pub(super) byte: usize,
    /// The line without its break.
    pub(super) text: &'a str,
}

impl Line<'_> {
    fn push(&mut self, start: usize, end: usize, capture: &'static str) {
        push_span(
            self.spans,
            self.skip,
            self.byte + start,
            self.byte + end,
            capture,
        );
    }

    fn field(&self, path: Option<&str>) -> Option<TideFieldRef> {
        path.and_then(|path| lookup_field(self.schema, path))
    }

    pub(super) fn scalar(&mut self, start: usize, end: usize, path: Option<&str>) {
        let value = self.text.get(start..end).unwrap_or_default();
        let field = self.field(path);
        highlight_scalar(
            self.spans,
            self.skip,
            self.byte + start,
            value,
            field.as_deref(),
        );
    }

    /// Colours the comment after the value at `from`, and gives the offset
    /// the value ends before.
    pub(super) fn end_before_comment(&mut self, from: usize) -> usize {
        let end = comment_after(self.text, from).unwrap_or(self.text.len());
        self.push(end, self.text.len(), "comment");
        end
    }
}

impl Flow {
    /// Colours the flow collection that starts the value at `from` of `line`,
    /// the value of the field at `path`, whose key or dash is at column
    /// `indent`. `false`, with nothing coloured, when the value is none.
    pub(super) fn open(
        &mut self,
        line: &mut Line<'_>,
        from: usize,
        path: &str,
        indent: usize,
    ) -> bool {
        let first = skip_blanks(line.text, from);
        if !matches!(line.text.as_bytes().get(first), Some(b'[' | b'{')) {
            return false;
        }
        self.indent = indent;
        self.read(line, first, path);
        true
    }

    /// Colours `line` as the rest of the open collection. `false` when none
    /// is open, or when the line is a new entry of the block around it: an
    /// unclosed bracket, as while it is typed, ends there.
    pub(super) fn resume(&mut self, line: &mut Line<'_>) -> bool {
        if self.levels.is_empty() {
            return false;
        }
        let first = skip_blanks(line.text, 0);
        let outside = match line.text.as_bytes().get(first) {
            None | Some(b']' | b'}' | b'#') => false,
            Some(_) => first <= self.indent,
        };
        if outside {
            *self = Self::default();
            return false;
        }
        let mut from = 0;
        if let Some(quote) = self.quote.take() {
            let end = quoted_end(line.text, 0, quote);
            if end.is_none() {
                self.quote = Some(quote);
            }
            from = end.unwrap_or(line.text.len());
            line.push(first, from, "string");
        }
        self.read(line, from, "");
        true
    }

    /// Reads `line` from `from` until the outermost collection closes; `path`
    /// is the field of a collection that opens with none around it.
    fn read(&mut self, line: &mut Line<'_>, from: usize, path: &str) {
        let mut at = from;
        while let Some(&b) = line.text.as_bytes().get(at) {
            match b {
                _ if starts_comment(line.text, at) => {
                    line.push(at, line.text.len(), "comment");
                    return;
                }
                _ if is_blank(b) => at += 1,
                b'[' | b'{' => {
                    let path = match self.levels.last() {
                        Some(level) => level.value.clone(),
                        None => Some(path.to_owned()).filter(|p| p.len() < LONGEST_PATH),
                    };
                    self.levels.push(Level::new(path));
                    line.push(at, at + 1, "punctuation.bracket");
                    at += 1;
                }
                b']' | b'}' => {
                    self.levels.pop();
                    line.push(at, at + 1, "punctuation.bracket");
                    at += 1;
                    if self.levels.is_empty() {
                        line.end_before_comment(at);
                        return;
                    }
                }
                b',' => {
                    if let Some(level) = self.levels.last_mut() {
                        level.value.clone_from(&level.path);
                    }
                    line.push(at, at + 1, "punctuation.delimiter");
                    at += 1;
                }
                _ => at = self.scalar(line, at),
            }
        }
    }

    /// Colours the scalar at `at`, a key when a `:` follows it, and gives the
    /// offset after it.
    fn scalar(&mut self, line: &mut Line<'_>, at: usize) -> usize {
        let quote = line
            .text
            .as_bytes()
            .get(at)
            .copied()
            .filter(|b| matches!(b, b'"' | b'\''));
        let end = match quote {
            Some(quote) => {
                let Some(end) = quoted_end(line.text, at + 1, quote) else {
                    self.quote = Some(quote);
                    line.push(at, line.text.len(), "string");
                    return line.text.len();
                };
                end
            }
            None => plain_end(line.text, at),
        };
        let Some(level) = self.levels.last_mut() else {
            return line.text.len();
        };
        let colon = skip_blanks(line.text, end);
        if line.text.as_bytes().get(colon) == Some(&b':')
            && (quote.is_some() || ends_key(line.text, colon))
        {
            let key = line.text.get(at..end).unwrap_or_default().trim_end();
            level.at_key(key.trim_matches(['"', '\'']));
            let field = line.field(level.value.as_deref());
            line.push(at, at + key.len(), tide_key_capture_at_or(field.as_deref()));
            line.push(colon, colon + 1, "punctuation.delimiter");
            return colon + 1;
        }
        line.scalar(at, end, level.value.as_deref());
        end
    }
}

/// The `:` at `at` ends a plain key: a blank, a flow indicator or the end of
/// the line follows it.
fn ends_key(text: &str, at: usize) -> bool {
    text.as_bytes()
        .get(at + 1)
        .is_none_or(|b| is_blank(*b) || matches!(b, b',' | b'[' | b']' | b'{' | b'}'))
}

/// The end of the plain scalar at `from`: the next flow indicator, comment
/// or `:` that ends a key, or the end of the line.
fn plain_end(text: &str, from: usize) -> usize {
    let bytes = text.as_bytes();
    (from..bytes.len())
        .find(|&at| match bytes[at] {
            b',' | b'[' | b']' | b'{' | b'}' => true,
            b':' => ends_key(text, at),
            _ => starts_comment(text, at),
        })
        .unwrap_or(bytes.len())
}

#[cfg(test)]
mod tests {
    use super::super::highlight_tide;
    use opentide_highlight::HighlightSpec;

    /// The tokens of `source`, as (capture, text).
    fn tokens(source: &str) -> Vec<(String, &str)> {
        highlight_tide(HighlightSpec::shared().unwrap(), source, &[])
            .into_iter()
            .map(|t| {
                let text = source.get(t.span.start..t.span.end).unwrap();
                (t.capture, text)
            })
            .collect()
    }

    fn with(source: &str, capture: &str) -> Vec<String> {
        tokens(source)
            .into_iter()
            .filter(|(c, _)| c == capture)
            .map(|(_, text)| text.to_owned())
            .collect()
    }

    fn pairs<'a>(want: &[(&str, &'a str)]) -> Vec<(String, &'a str)> {
        want.iter().map(|(c, t)| ((*c).to_owned(), *t)).collect()
    }

    /// #4397: the lines of the issue, token by token.
    #[test]
    fn a_flow_list_is_its_items_and_the_comment_after_it_a_comment() {
        assert_eq!(
            tokens("x: [a, b] # note"),
            pairs(&[
                ("property", "x"),
                ("punctuation.delimiter", ":"),
                ("punctuation.bracket", "["),
                ("string", "a"),
                ("punctuation.delimiter", ","),
                ("string", "b"),
                ("punctuation.bracket", "]"),
                ("comment", "# note"),
            ])
        );
        assert_eq!(
            tokens("x: [T1003.001]"),
            pairs(&[
                ("property", "x"),
                ("punctuation.delimiter", ":"),
                ("punctuation.bracket", "["),
                ("constant", "T1003.001"),
                ("punctuation.bracket", "]"),
            ])
        );
        assert_eq!(
            tokens("x: {b: 1} # c"),
            pairs(&[
                ("property", "x"),
                ("punctuation.delimiter", ":"),
                ("punctuation.bracket", "{"),
                ("property", "b"),
                ("punctuation.delimiter", ":"),
                ("number", "1"),
                ("punctuation.bracket", "}"),
                ("comment", "# c"),
            ])
        );
    }

    /// An item, a key and its value are coloured as in the block form.
    #[test]
    fn flow_items_are_coloured_as_block_items() {
        let head = "metadata:\n  schema: rule::1.0\n";
        let kinds = |source: &str| -> Vec<(String, String)> {
            tokens(source)
                .into_iter()
                .filter(|(c, _)| !c.starts_with("punctuation"))
                .map(|(c, t)| (c, t.to_owned()))
                .collect()
        };
        for (flow, block) in [
            (
                "metadata: {schema: rule::1.0, tlp: clear}\n",
                "metadata:\n  schema: rule::1.0\n  tlp: clear\n",
            ),
            (
                "x: [T1003, 'a, b', true, 12, 00000000-0000-4000-8003-000000000001]\n",
                "x:\n  - T1003\n  - 'a, b'\n  - true\n  - 12\n  - 00000000-0000-4000-8003-000000000001\n",
            ),
            (
                "response: {alert_severity: High, procedure: {analysis: x}}\n",
                "response:\n  alert_severity: High\n  procedure:\n    analysis: x\n",
            ),
            (
                "x:\n  - {a: 1, b: [T1003]}\n  - [c]\n",
                "x:\n  - a: 1\n    b:\n      - T1003\n  - c\n",
            ),
        ] {
            assert_eq!(
                kinds(&format!("{head}{flow}")),
                kinds(&format!("{head}{block}")),
                "{flow}"
            );
        }
        // `High` is of its field's enum, and of that field's alone.
        let source = format!("{head}response: {{alert_severity: High, other: High}}\n");
        assert_eq!(with(&source, "constant"), ["High"]);
        assert_eq!(with(&source, "string"), ["High"]);
    }

    #[test]
    fn a_comment_after_any_value_is_a_comment() {
        for (source, value, comment) in [
            ("x: a b # c", "a b", "# c"),
            ("x: a\t#c", "a", "#c"),
            ("- a # c", "a", "# c"),
            ("- k: a # c", "a", "# c"),
            ("x: 'it''s # in' # c", "'it''s # in'", "# c"),
            ("x: \"a \\\" # in\" # c", "\"a \\\" # in\"", "# c"),
            ("x: it's # c", "it's", "# c"),
            ("x: ['a # in'] # c", "'a # in'", "# c"),
            (
                "x: \u{e9}\u{4e2d}\u{1f600} # \u{1f600}",
                "\u{e9}\u{4e2d}\u{1f600}",
                "# \u{1f600}",
            ),
        ] {
            assert_eq!(with(source, "string"), [value], "{source}");
            assert_eq!(with(source, "comment"), [comment], "{source}");
        }
        for source in ["x: a#b", "x: 'a # b'", "x: \"a # b", "x: [a#b]"] {
            assert!(with(source, "comment").is_empty(), "{source}");
        }
    }

    /// A comment after a key alone, or after a block scalar's header, leaves
    /// what is under it as it was.
    #[test]
    fn a_comment_after_a_key_keeps_the_fields_under_it() {
        let source = "metadata: # c\n  schema: rule::1.0\n  tlp: clear\n";
        assert_eq!(with(source, "constant"), ["clear"]);
        assert_eq!(with(source, "comment"), ["# c"]);
        let source = "x: | # c\n  a: b # d\ny: 1\n";
        assert_eq!(with(source, "comment"), ["# c"]);
        assert_eq!(with(source, "string"), ["a: b # d"]);
        assert_eq!(with(source, "property"), ["x", "y"]);
    }

    #[test]
    fn colons_and_quotes_in_a_flow_collection() {
        assert_eq!(
            with("x: [http://a/b:1, a:b]", "string"),
            ["http://a/b:1", "a:b"]
        );
        let source = "x: {\"a\":1, 'b' : 2, c:, d: e, f}";
        assert_eq!(with(source, "property"), ["x", "\"a\"", "'b'", "c", "d"]);
        assert_eq!(with(source, "number"), ["1", "2"]);
        assert_eq!(with(source, "string"), ["e", "f"]);
        assert_eq!(with("x: [:, : a]", "string"), ["a"]);
    }

    #[test]
    fn a_flow_collection_goes_on_over_lines() {
        let source =
            "x: [ # one\n  T1003, # two\n\n# three\n  \"a ]\n  b\", c: d\n] # four\ny: T1004\n";
        assert_eq!(
            with(source, "comment"),
            ["# one", "# two", "# three", "# four"]
        );
        assert_eq!(with(source, "constant"), ["T1003", "T1004"]);
        assert_eq!(with(source, "string"), ["\"a ]", "b\"", "d"]);
        assert_eq!(with(source, "property"), ["x", "c", "y"]);
        assert_eq!(with(source, "punctuation.bracket"), ["[", "]"]);
    }

    /// While a bracket is typed, the entries after it keep their colours.
    #[test]
    fn an_unclosed_collection_ends_at_the_next_entry() {
        for (source, keys) in [
            ("x: [a,\ny: T1003\n", &["x", "y"][..]),
            ("x: {a: 'b\ny: T1003\n", &["x", "a", "y"]),
            ("o:\n  x: [a\n  y: T1003\n", &["o", "x", "y"]),
            ("o:\n  - x: [a\n    y: T1003\n", &["o", "x", "y"]),
            ("o:\n  - [a\n  - y: T1003\n", &["o", "y"]),
        ] {
            assert_eq!(with(source, "property"), keys, "{source}");
            assert_eq!(with(source, "constant"), ["T1003"], "{source}");
        }
        // An entry after a list that did close is read at any indentation.
        let source = "o:\n  x: [a]\n  y: T1003\n";
        assert_eq!(with(source, "property"), ["o", "x", "y"]);
    }

    /// Nested keys cost no more than their number: the path stops growing.
    #[test]
    fn deep_collections_are_read_to_the_end() {
        let n = 50_000;
        let source = format!("x: {}T1003{} # c", "{a: ".repeat(n), "}".repeat(n));
        assert_eq!(with(&source, "constant"), ["T1003"]);
        assert_eq!(with(&source, "comment"), ["# c"]);
        assert_eq!(with(&source, "property").len(), n + 1);
    }
}
