//! Positions in the source text: the byte range of a token, an item or a
//! clause.

#![expect(
    clippy::string_slice,
    reason = "every range is a span of the parsed source, which starts and ends on a char boundary"
)]

use proc_macro2::{LineColumn, Span, TokenStream, TokenTree};
use quote::ToTokens;
use std::ops::Range;

/// A source file's text and where its lines start.
pub struct Source<'a> {
    text: &'a str,
    line_starts: Vec<usize>,
}

impl<'a> Source<'a> {
    /// The text `text`, indexed by line.
    pub fn new(text: &'a str) -> Self {
        let mut line_starts = vec![0];
        line_starts.extend(text.match_indices('\n').map(|(at, _)| at + 1));
        Self { text, line_starts }
    }

    /// The byte offset of a line and column (`proc-macro2`'s: lines from 1,
    /// columns in characters from 0); `None` for a span that names no source,
    /// as a synthesized token's does.
    fn offset(&self, at: LineColumn) -> Option<usize> {
        if at.line == 0 {
            return None;
        }
        let start = *self.line_starts.get(at.line - 1)?;
        let end = self
            .line_starts
            .get(at.line)
            .map_or(self.text.len(), |next| next - 1);
        let line = self.text.get(start..end)?;
        let inside = match line.char_indices().nth(at.column) {
            Some((byte, _)) => byte,
            None if line.chars().count() == at.column => line.len(),
            None => return None,
        };
        Some(start + inside)
    }

    /// The byte range of one span.
    pub fn span(&self, span: Span) -> Option<Range<usize>> {
        let start = self.offset(span.start())?;
        let end = self.offset(span.end())?;
        (start <= end).then_some(start..end)
    }

    /// The byte range from the first to the last token of `node`.
    pub fn range(&self, node: &impl ToTokens) -> Option<Range<usize>> {
        self.tokens(&node.to_token_stream())
    }

    /// The byte range from the first to the last token of `tokens`.
    pub fn tokens(&self, tokens: &TokenStream) -> Option<Range<usize>> {
        let mut found: Option<Range<usize>> = None;
        self.walk(tokens.clone(), &mut found);
        found
    }

    fn walk(&self, tokens: TokenStream, found: &mut Option<Range<usize>>) {
        for tree in tokens {
            match tree {
                TokenTree::Group(group) => {
                    self.note(group.span_open(), found);
                    self.walk(group.stream(), found);
                    self.note(group.span_close(), found);
                }
                other => self.note(other.span(), found),
            }
        }
    }

    fn note(&self, span: Span, found: &mut Option<Range<usize>>) {
        // A synthesized token's span is empty at the start of the file.
        if let Some(range) = self.span(span)
            && !range.is_empty()
        {
            *found = Some(match found.take() {
                Some(old) => old.start.min(range.start)..old.end.max(range.end),
                None => range,
            });
        }
    }

    /// The text of a byte range.
    pub fn slice(&self, range: &Range<usize>) -> &'a str {
        &self.text[range.clone()]
    }

    /// The 1-based line of a byte offset.
    pub fn line_of(&self, offset: usize) -> usize {
        self.line_starts.partition_point(|&start| start <= offset)
    }

    /// The offset where the line holding `offset` starts.
    pub fn line_start(&self, offset: usize) -> usize {
        self.line_starts[self.line_of(offset) - 1]
    }

    /// The leading blanks of the line holding `offset`.
    pub fn indent_of(&self, offset: usize) -> &'a str {
        let start = self.line_start(offset);
        let line = &self.text[start..];
        let blanks = line
            .find(|c: char| c != ' ' && c != '\t')
            .unwrap_or(line.len());
        &line[..blanks]
    }
}

#[cfg(test)]
mod tests {
    use super::Source;
    use proc_macro2::LineColumn;

    /// The offset of line `line`, column `column`.
    fn offset(text: &str, line: usize, column: usize) -> Option<usize> {
        Source::new(text).offset(LineColumn { line, column })
    }

    #[test]
    fn a_position_is_a_byte_offset_up_to_the_end_of_its_line() {
        let text = "aé b\ncd\n";
        assert_eq!(offset(text, 1, 0), Some(0));
        assert_eq!(offset(text, 1, 2), Some(3), "columns count characters");
        assert_eq!(offset(text, 1, 4), Some(5), "the end of the line");
        assert_eq!(offset(text, 1, 5), None, "past it, on no other line");
        assert_eq!(offset(text, 2, 0), Some(6));
        assert_eq!(offset(text, 2, 2), Some(8));
        assert_eq!(offset(text, 3, 0), Some(9), "the empty last line");
        assert_eq!(offset(text, 3, 1), None);
        assert_eq!(offset(text, 4, 0), None);
        assert_eq!(offset(text, 0, 0), None, "a span that names no source");
    }
}
