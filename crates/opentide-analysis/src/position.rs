//! Positions as the `opentide` CLI writes them: lines and columns 1-based,
//! columns in Unicode code points, `end_column` exclusive. The engine reports
//! LSP positions (0-based, UTF-16 code units); a host converts each against
//! the text it points into (the Python binding, `opentide-cli`'s queries
//! check).

use crate::Range;

/// Where each line starts and where its content ends, in bytes. Lines end at
/// `\n`, `\r\n` or a lone `\r`, as LSP 3.17 reads them and every converter
/// of the engine does (`opentide_core::text::line_bounds`, proved to be the
/// lines of `next_line_in`, #2849); a line's content holds neither break, so
/// a CRLF line ends before its `\r`.
#[derive(Debug, Clone)]
pub struct LineStarts(Vec<(usize, usize)>);

impl LineStarts {
    /// The lines of `text`.
    pub fn new(text: &str) -> Self {
        Self(opentide_core::text::line_bounds(text))
    }

    /// An LSP range as 1-based `(line, column, end_line, end_column)` in code
    /// points. A position past the end of its line or the text is clamped;
    /// an empty or reversed range still marks one character
    /// (`opentide_core::nonempty_range`, proved with Verus, #2604).
    pub fn convert(&self, text: &str, range: Range) -> (usize, usize, usize, usize) {
        let (line, column) = self.position(text, range.start.line, range.start.character);
        let (end_line, end_column) = self.position(text, range.end.line, range.end.character);
        opentide_core::nonempty_range(line, column, end_line, end_column)
    }

    /// The byte offset of 1-based `line` and code-point `column`, clamped to
    /// the line's end (where its line break starts) and to the text: a char
    /// boundary at most the text's length (`opentide_core::text::line_offset`,
    /// proved, for the text the starts were read from).
    pub fn offset(&self, text: &str, line: usize, column: usize) -> usize {
        match self.0.last() {
            // A line past the last is the end of the text.
            _ if line > self.0.len() => text.len(),
            // Starts read from another text: the end of this one, not a panic.
            Some(&(_, end)) if end <= text.len() => opentide_core::text::line_offset(
                text,
                &self.0,
                line.saturating_sub(1),
                column.saturating_sub(1),
            )
            .min(text.len()),
            _ => text.len(),
        }
    }

    /// Where 0-based line `index` (clamped to the last line) starts, and its
    /// text without its line break. A `text` other than the one the starts
    /// were read from can cut a line off a char boundary: that line reads as
    /// empty, at the text's end.
    fn line<'t>(&self, text: &'t str, index: usize) -> (usize, &'t str) {
        let (start, end) = self.0[index.min(self.0.len() - 1)];
        // Each bound is a char boundary of the text the starts were read from.
        let content = text.get(start..end);
        debug_assert!(content.is_some(), "line {index} of another text");
        match content {
            Some(content) => (start, content),
            None => (text.len(), ""),
        }
    }

    /// 1-based line and code-point column of an LSP position: the chars
    /// before its UTF-16 column (`opentide_core::utf16_to_points`, proved
    /// exact with Verus, #2604).
    fn position(&self, text: &str, line: u32, utf16: u32) -> (usize, usize) {
        let index = (line as usize).min(self.0.len() - 1);
        let (_, content) = self.line(text, index);
        (
            index + 1,
            opentide_core::utf16_to_points(content, utf16) + 1,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Position;

    fn range(line: u32, start: u32, end_line: u32, end: u32) -> Range {
        Range::new(Position::new(line, start), Position::new(end_line, end))
    }

    #[test]
    fn utf16_columns_become_one_based_code_points() {
        // "🔥" is two UTF-16 units and one code point; "é" is one of each.
        let text = "a: 🔥é x\nnext\n";
        let lines = LineStarts::new(text);
        // `x` starts at UTF-16 unit 7 (a, :, space, 🔥 = 2, é, space).
        assert_eq!(lines.convert(text, range(0, 7, 0, 8)), (1, 7, 1, 8));
        assert_eq!(lines.convert(text, range(1, 0, 1, 4)), (2, 1, 2, 5));
    }

    #[test]
    fn one_based_code_point_positions_become_byte_offsets() {
        let text = "a: 🔥é x\nnext\n";
        let lines = LineStarts::new(text);
        assert_eq!(text.get(lines.offset(text, 1, 7)..), Some("x\nnext\n"));
        assert_eq!(text.get(lines.offset(text, 2, 2)..), Some("ext\n"));
        // Past the line: its end; past the text: the last line.
        assert_eq!(lines.offset(text, 1, 99), text.find('\n').unwrap());
        assert_eq!(lines.offset(text, 99, 1), text.len());
        assert_eq!(lines.offset(text, 0, 0), 0);
    }

    #[test]
    fn positions_past_the_text_are_clamped_and_empty_ranges_mark_one_character() {
        let text = "only\r\n";
        let lines = LineStarts::new(text);
        assert_eq!(lines.convert(text, range(0, 2, 0, 2)), (1, 3, 1, 4));
        // The line ends before its `\r\n`, as a client reads it (#2849).
        assert_eq!(lines.convert(text, range(0, 0, 0, 99)), (1, 1, 1, 5));
        assert_eq!(lines.convert(text, range(9, 0, 9, 1)), (2, 1, 2, 2));
    }

    #[test]
    fn a_lone_cr_ends_a_line_and_crlf_is_one_break() {
        // Three lines for a client that follows LSP 3.17: "a", "b" and "c".
        let text = "a\rb\r\nc";
        let lines = LineStarts::new(text);
        assert_eq!(lines.convert(text, range(1, 0, 1, 1)), (2, 1, 2, 2));
        assert_eq!(lines.convert(text, range(2, 0, 2, 1)), (3, 1, 3, 2));
        // A column past a line is the line's end, before its break.
        assert_eq!(lines.offset(text, 1, 99), 1);
        assert_eq!(lines.offset(text, 2, 99), 3);
        assert_eq!(lines.offset(text, 3, 2), 6);
        assert_eq!(lines.offset(text, 99, 1), text.len());
        // The last line is a line: its start is no more than the text's end.
        assert_eq!(lines.offset(text, 3, 1), 5);
        assert_eq!(lines.line(text, 99), (5, "c"));
        assert_eq!(lines.line(text, 1), (2, "b"));
    }

    #[test]
    fn starts_read_from_another_text_answer_with_that_text_s_end() {
        let lines = LineStarts::new("abc\ndef");
        assert_eq!(lines.offset("ab", 2, 1), 2);
        // A column past the start would read a byte the shorter text does not
        // have: the guard on the last line's end keeps `line_offset` off it.
        assert_eq!(lines.offset("ab", 2, 3), 2);
        assert_eq!(lines.offset("ab", 1, 9), 2);
        assert_eq!(lines.offset("abc\ndef", 2, 1), 4);
    }

    #[test]
    fn every_offset_is_a_char_boundary_at_most_the_length() {
        for text in [
            "",
            "\r",
            "\n",
            "\r\n",
            "é\r\n🔥\r\r\n\nz\r",
            "a\u{2028}b\rc",
        ] {
            let lines = LineStarts::new(text);
            for line in 0..6 {
                for column in 0..6 {
                    let at = lines.offset(text, line, column);
                    assert!(
                        at <= text.len() && text.is_char_boundary(at),
                        "{text:?} {line} {column}"
                    );
                }
            }
        }
    }
}
