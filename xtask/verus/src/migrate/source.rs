//! Positions in the source text: the byte range of a token, an item or a
//! clause, and the edits made to them.
//!
//! The migration rewrites text by spans, never by printing a syntax tree back
//! (a printer drops comments and re-flows every line), so each rewrite is a
//! byte range of the original and what replaces it.

#![expect(
    clippy::string_slice,
    reason = "every range is a span of the parsed source, which starts and ends on a char boundary"
)]

use proc_macro2::{LineColumn, Span, TokenStream, TokenTree};
use quote::ToTokens;
use std::ops::Range;

/// A source file's text and where its lines start.
pub struct Source<'a> {
    /// The text.
    pub text: &'a str,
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

    /// Whether only blanks lie between the start of the line and `offset`.
    pub fn starts_line(&self, offset: usize) -> bool {
        self.text[self.line_start(offset)..offset]
            .chars()
            .all(|c| c == ' ' || c == '\t')
    }
}

/// Whether `text` holds the start of a comment, which a rewrite that drops the
/// text would lose.
pub fn has_comment(text: &str) -> bool {
    text.contains("//") || text.contains("/*")
}

/// The edits that take some items out of a comma-separated list (the
/// parameters of a signature, the arguments of a call, the fields of a
/// literal): `items` are the ranges of all the list's items, `remove` says
/// which go, `open_end` and `close_start` bound the list's interior. `None`
/// when a comment would go with them.
pub fn remove_list_items(
    src: &Source<'_>,
    items: &[Range<usize>],
    remove: &[bool],
    open_end: usize,
    close_start: usize,
) -> Option<Vec<Edit>> {
    let count = items.len();
    let keep_from = (0..count)
        .rev()
        .find(|&at| !remove[at])
        .map_or(0, |at| at + 1);
    let mut edits = Vec::new();
    let mut gone: Vec<Range<usize>> = Vec::new();
    for at in 0..keep_from {
        if remove[at] {
            gone.push(items[at].start..items[at + 1].start);
        }
    }
    if let Some(last) = items[keep_from..].last() {
        gone.push(match keep_from.checked_sub(1) {
            None => open_end..close_start,
            Some(kept) => items[kept].end..last.end,
        });
    }
    for range in gone {
        if has_comment(src.slice(&range)) {
            return None;
        }
        edits.push(Edit::replace(range, ""));
    }
    Some(edits)
}

/// One rewrite: the bytes of `range` become `text`.
#[derive(Debug, Clone)]
pub struct Edit {
    /// What is replaced (empty for an insertion).
    pub range: Range<usize>,
    /// What replaces it.
    pub text: String,
}

impl Edit {
    /// Replaces `range` by `text`.
    pub fn replace(range: Range<usize>, text: impl Into<String>) -> Self {
        Self {
            range,
            text: text.into(),
        }
    }

    /// Inserts `text` at `at`.
    pub fn insert(at: usize, text: impl Into<String>) -> Self {
        Self::replace(at..at, text)
    }
}

/// `source[range]` with `edits` applied, each given in the coordinates of the
/// whole source. Edits may not overlap; insertions at one offset keep their
/// order. `None` when two edits overlap or one lies outside `range`.
pub fn apply(source: &str, range: &Range<usize>, edits: &[Edit]) -> Option<String> {
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by_key(|&at| (edits[at].range.start, at));
    let mut out = String::new();
    let mut at = range.start;
    for index in order {
        let edit = &edits[index];
        if edit.range.start < at || edit.range.end > range.end || edit.range.start > edit.range.end
        {
            return None;
        }
        out.push_str(&source[at..edit.range.start]);
        out.push_str(&edit.text);
        at = edit.range.end;
    }
    out.push_str(&source[at..range.end]);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::{Edit, apply};

    /// Edits apply in the whole source's coordinates, in order; one that overlaps an earlier
    /// edit, reaches past the range or runs backwards makes it `None`, each on its own.
    #[test]
    fn apply_refuses_an_overlap_an_edit_past_the_range_and_a_reversed_edit() {
        let source = "abcdefgh";
        let range = 1..7;
        assert_eq!(
            apply(
                source,
                &range,
                &[Edit::replace(4..5, "Y"), Edit::replace(2..3, "X")]
            )
            .as_deref(),
            Some("bXdYfg")
        );
        // Overlapping, but inside the range and forwards.
        assert_eq!(
            apply(
                source,
                &range,
                &[Edit::replace(2..4, ""), Edit::replace(3..5, "")]
            ),
            None
        );
        // Past the range's end, but alone and forwards.
        assert_eq!(apply(source, &range, &[Edit::replace(6..8, "")]), None);
        // Before the range's start.
        assert_eq!(apply(source, &range, &[Edit::replace(0..2, "")]), None);
        // Backwards, but alone and inside the range.
        #[expect(
            clippy::reversed_empty_ranges,
            reason = "the reversed edit is the case"
        )]
        let reversed = Edit::replace(4..3, "");
        assert_eq!(apply(source, &range, &[reversed]), None);
    }
}
