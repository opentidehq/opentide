//! The hidden spans of a text (its comments, macros and quoted strings), read once per analysis
//! and looked up by every lint that has to step over them (#2866).
//!
//! Each lint walks the text for its own purpose (the wildcard, the CIM, the declared-dataset and
//! the search-operator checks, the parenthesis note) and steps over a comment, a macro or a
//! quoted string with the proved scans of `scan` (`skip_hidden`, `skip_comment`, `macro_end`,
//! `end_quoted`). Read separately by each of them, a macro was scanned about eight times a query
//! (and since #2860 each read tests the name by the lexer's rule). [`scope`] scans the text once,
//! from its start, with those same proved scans, into a table of spans; the `*_at` functions
//! here answer what the scans would, by a lookup, and run the scan itself for the few cases
//! where a lookup could differ:
//!
//! - A start inside another span (a quote inside a comment): the table has no entry there.
//! - A span that reaches past the `end` the caller bounds the scan by (a stage's end cuts a
//!   comment's closing run, or an unclosed string runs to the end of the text).
//!
//! At every other position the table gives the scan's answer: a position outside every span was
//! found to open none by the pass over the whole text, and a scan bounded by an `end` finds a
//! comment or a macro only where the whole text's scan does (each needs a closing byte, and the
//! bytes before `end` are the text's own); a quoted string a scan reads to its closing quote
//! has the same end under any bound past it. `tests::the_lookups_answer_what_the_scans_answer`
//! holds every lookup to its scan over every short text and every start and end.
//!
//! No proof reads this module: the scans it calls are proved, and the equivalence is tested.

use crate::scan::{end_quoted, macro_end, skip_comment, skip_hidden};
use std::cell::RefCell;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Comment,
    Macro,
    Quote,
}

#[derive(Clone, Copy, Debug)]
struct Span {
    start: usize,
    end: usize,
    kind: Kind,
}

/// The spans of one text, by its address and length (as [`crate::scan::plan_scope`]'s plan is).
struct Table {
    at: usize,
    len: usize,
    spans: Vec<Span>,
}

/// What the table knows of a start.
enum Found {
    Start(Span),
    Inside,
    Outside,
}

impl Table {
    /// The table of `source`, built in `spans`, a buffer an earlier table left (empty or not).
    fn new(source: &str, mut spans: Vec<Span>) -> Self {
        spans.clear();
        let bytes = source.as_bytes();
        let len = bytes.len();
        let mut i = 0;
        while i < len {
            // One proved scan from every byte that can open hidden text; what it found is a
            // comment when three backticks stand there (a macro's name follows its backtick, and
            // `skip_hidden` reads the comment first), else a macro or a quoted string.
            let next = match bytes[i] {
                b'`' | b'"' | b'\'' => skip_hidden(source, i, len),
                _ => None,
            };
            if let Some(end) = next {
                let kind = match bytes[i] {
                    b'`' if bytes.get(i + 1) == Some(&b'`') && bytes.get(i + 2) == Some(&b'`') => {
                        Kind::Comment
                    }
                    b'`' => Kind::Macro,
                    _ => Kind::Quote,
                };
                spans.push(Span {
                    start: i,
                    end,
                    kind,
                });
                i = end;
            } else {
                i += 1;
            }
        }
        Self {
            at: source.as_ptr() as usize,
            len,
            spans,
        }
    }

    fn find(&self, i: usize) -> Found {
        let after = self.spans.partition_point(|span| span.start <= i);
        match after.checked_sub(1).and_then(|n| self.spans.get(n)) {
            Some(span) if span.start == i => Found::Start(*span),
            Some(span) if i < span.end => Found::Inside,
            _ => Found::Outside,
        }
    }
}

thread_local! {
    static SPANS: RefCell<Option<Table>> = const { RefCell::new(None) };
    /// The buffer of the last table this thread dropped, for the next analysis to fill: the table
    /// costs no allocation once a thread has analysed a text of its size.
    static SPARE: RefCell<Vec<Span>> = const { RefCell::new(Vec::new()) };
}

/// The most spans a thread keeps a buffer for between analyses (24 bytes each): a text with more
/// gives its memory back.
const KEPT: usize = 4096;

/// What the installed table says of the start `i` of `source`, if it is the installed text's.
fn lookup(source: &str, i: usize) -> Option<Found> {
    SPANS.with(|s| {
        s.borrow()
            .as_ref()
            .filter(|table| table.at == source.as_ptr() as usize && table.len == source.len())
            .map(|table| table.find(i))
    })
}

/// The hidden spans of `source` installed for the lints of one analysis, and the table before it
/// put back on drop. The scope borrows `source`: the table is keyed by its address.
#[must_use = "the spans are installed while the scope lives"]
pub(crate) struct Scope<'a>(Option<Table>, std::marker::PhantomData<&'a str>);

pub(crate) fn scope(source: &str) -> Scope<'_> {
    let buffer = SPARE.with(|spare| std::mem::take(&mut *spare.borrow_mut()));
    let table = Table::new(source, buffer);
    Scope(
        SPANS.with(|s| s.replace(Some(table))),
        std::marker::PhantomData,
    )
}

impl Drop for Scope<'_> {
    fn drop(&mut self) {
        let before = self.0.take();
        let ours = SPANS.with(|s| s.replace(before));
        if let Some(mut table) = ours {
            table.spans.clear();
            if table.spans.capacity() <= KEPT {
                SPARE.with(|spare| {
                    let mut spare = spare.borrow_mut();
                    if table.spans.capacity() > spare.capacity() {
                        *spare = table.spans;
                    }
                });
            }
        }
    }
}

/// `skip_hidden(source, i, end)`. The lints ask at every byte, and most open nothing: that answer
/// is given in the caller.
#[inline]
pub(crate) fn skip_hidden_at(source: &str, i: usize, end: usize) -> Option<usize> {
    let stop = end.min(source.len());
    // Nothing starts hidden text outside the bound, or at a byte that is no backtick or quote.
    if i >= stop || !matches!(source.as_bytes()[i], b'`' | b'"' | b'\'') {
        return None;
    }
    hidden_from(source, i, end, stop)
}

/// [`skip_hidden_at`] at a backtick or a quote before `stop`.
#[inline(never)]
fn hidden_from(source: &str, i: usize, end: usize, stop: usize) -> Option<usize> {
    match lookup(source, i) {
        Some(Found::Start(span)) if span.end <= stop => Some(span.end),
        Some(Found::Outside) => None,
        _ => skip_hidden(source, i, end),
    }
}

/// `skip_comment(source, i, end)`.
pub(crate) fn comment_end_at(source: &str, i: usize, end: usize) -> Option<usize> {
    let stop = end.min(source.len());
    if i >= stop || source.as_bytes()[i] != b'`' {
        return None;
    }
    match lookup(source, i) {
        Some(Found::Start(span)) if span.end <= stop => {
            (span.kind == Kind::Comment).then_some(span.end)
        }
        Some(Found::Outside) => None,
        _ => skip_comment(source, i, end),
    }
}

/// `macro_end(source.as_bytes(), i, end)`.
pub(crate) fn macro_end_at(source: &str, i: usize, end: usize) -> Option<usize> {
    let stop = end.min(source.len());
    if i >= stop || source.as_bytes()[i] != b'`' {
        return None;
    }
    match lookup(source, i) {
        Some(Found::Start(span)) if span.end <= stop => {
            (span.kind == Kind::Macro).then_some(span.end)
        }
        Some(Found::Outside) => None,
        _ => macro_end(source.as_bytes(), i, end),
    }
}

/// `end_quoted(source.as_bytes(), i, end)`, at a quote.
pub(crate) fn quote_end_at(source: &str, i: usize, end: usize) -> usize {
    let stop = end.min(source.len());
    if i < stop
        && let Some(Found::Start(span)) = lookup(source, i)
        && span.kind == Kind::Quote
        && span.end <= stop
    {
        return span.end;
    }
    end_quoted(source.as_bytes(), i, end)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every lookup answers what its scan answers, at every start and every end of every text of
    /// up to six characters of an alphabet with all the shapes (backticks, a name, parentheses,
    /// both quotes, a backslash, a blank).
    #[test]
    fn the_lookups_answer_what_the_scans_answer() {
        let alphabet = ['`', 'a', '(', '"', '\'', '\\', ' '];
        let mut texts: Vec<String> = vec![String::new()];
        let mut start = 0;
        let mut compared = 0usize;
        for _ in 1..=6 {
            let end = texts.len();
            for i in start..end {
                for c in alphabet {
                    let mut text = texts[i].clone();
                    text.push(c);
                    texts.push(text);
                }
            }
            start = end;
            for text in &texts[start..] {
                let _scope = scope(text);
                for i in 0..=text.len() {
                    for end in i..=text.len() {
                        assert_eq!(
                            skip_hidden_at(text, i, end),
                            skip_hidden(text, i, end),
                            "skip_hidden {text:?} {i} {end}"
                        );
                        assert_eq!(
                            comment_end_at(text, i, end),
                            skip_comment(text, i, end),
                            "skip_comment {text:?} {i} {end}"
                        );
                        assert_eq!(
                            macro_end_at(text, i, end),
                            macro_end(text.as_bytes(), i, end),
                            "macro_end {text:?} {i} {end}"
                        );
                        if i < end && matches!(text.as_bytes()[i], b'"' | b'\'') {
                            assert_eq!(
                                quote_end_at(text, i, end),
                                end_quoted(text.as_bytes(), i, end),
                                "end_quoted {text:?} {i} {end}"
                            );
                        }
                        compared += 1;
                    }
                }
            }
        }
        assert!(compared > 1_000_000, "{compared} lookups compared");
    }

    /// Outside a scope, and for a text that is not the installed one, the lookups are the scans.
    #[test]
    fn without_a_scope_the_lookups_are_the_scans() {
        let text = "a `m` ``` c ``` \"q\"";
        assert_eq!(skip_hidden_at(text, 2, text.len()), Some(5));
        let _scope = scope("`x`");
        assert_eq!(skip_hidden_at(text, 2, text.len()), Some(5));
        assert_eq!(skip_hidden_at("`x`", 0, 3), Some(3));
    }

    /// Installs `spans` as the table of `text` for the closure, whatever the text really holds, so
    /// that an answer from the table can be told from the scan's.
    fn with_fake_table<R>(text: &str, spans: Vec<Span>, f: impl FnOnce() -> R) -> R {
        let table = Table {
            at: text.as_ptr() as usize,
            len: text.len(),
            spans,
        };
        let before = SPANS.with(|s| s.replace(Some(table)));
        let out = f();
        SPANS.with(|s| *s.borrow_mut() = before);
        out
    }

    fn span(start: usize, end: usize, kind: Kind) -> Span {
        Span { start, end, kind }
    }

    #[test]
    fn a_span_starting_at_the_start_answers_with_its_own_end() {
        // Real text: a macro at 0..3 and a comment at 4..; the table says otherwise.
        let text = "`a` ```c``` \"q\" `b`";
        let n = text.len();
        let fake = vec![
            span(0, 2, Kind::Macro),
            span(4, 6, Kind::Comment),
            span(12, 14, Kind::Quote),
        ];
        with_fake_table(text, fake, || {
            assert_eq!(skip_hidden_at(text, 0, n), Some(2));
            assert_eq!(macro_end_at(text, 0, n), Some(2));
            assert_eq!(comment_end_at(text, 4, n), Some(6));
            assert_eq!(quote_end_at(text, 12, n), 14);
            // A span of another kind is no answer for the other lookups (the table is trusted).
            assert_eq!(comment_end_at(text, 0, n), None);
            assert_eq!(macro_end_at(text, 4, n), None);
            assert_eq!(quote_end_at(text, 0, n), skip_end_quoted(text, 0, n));
        });
    }

    fn skip_end_quoted(text: &str, i: usize, end: usize) -> usize {
        end_quoted(text.as_bytes(), i, end)
    }

    #[test]
    fn a_span_reaching_past_the_bound_is_scanned_not_looked_up() {
        let text = "`a` ```c``` x";
        let fake = vec![span(0, 3, Kind::Macro), span(4, 11, Kind::Comment)];
        with_fake_table(text, fake, || {
            // bound 2 cuts the macro at 0..3: the scan answers (no closing backtick before 2).
            assert_eq!(skip_hidden_at(text, 0, 2), skip_hidden(text, 0, 2));
            assert_eq!(macro_end_at(text, 0, 2), macro_end(text.as_bytes(), 0, 2));
            assert_eq!(comment_end_at(text, 4, 8), skip_comment(text, 4, 8));
            // The bound equal to the span's end is within it.
            assert_eq!(skip_hidden_at(text, 0, 3), Some(3));
            assert_eq!(macro_end_at(text, 0, 3), Some(3));
            assert_eq!(comment_end_at(text, 4, 11), Some(11));
        });
    }

    #[test]
    fn a_start_outside_every_span_opens_nothing() {
        let text = "`a` ```c``` \"q\"";
        let n = text.len();
        // The table holds no span: nothing opens, though the text has three.
        with_fake_table(text, Vec::new(), || {
            assert_eq!(skip_hidden_at(text, 0, n), None);
            assert_eq!(macro_end_at(text, 0, n), None);
            assert_eq!(comment_end_at(text, 4, n), None);
            assert_eq!(skip_hidden_at(text, 12, n), None);
        });
        // The table ends at 3: the position 3 (a backtick) is past the span, not inside it.
        with_fake_table(text, vec![span(0, 3, Kind::Macro)], || {
            assert_eq!(skip_hidden_at(text, 4, n), None);
            assert_eq!(comment_end_at(text, 4, n), None);
            assert_eq!(macro_end_at(text, 4, n), None);
        });
    }

    #[test]
    fn a_start_where_a_span_ends_is_outside_it() {
        let text = "`a``b`";
        with_fake_table(text, vec![span(0, 3, Kind::Macro)], || {
            assert_eq!(skip_hidden_at(text, 3, 6), None);
            assert_eq!(macro_end_at(text, 3, 6), None);
        });
    }

    #[test]
    fn a_start_inside_a_span_is_scanned() {
        let text = "``` `m` ``` \"q\"";
        let n = text.len();
        // The table has one span over the whole comment; the macro inside it is found by the scan.
        with_fake_table(text, vec![span(0, 11, Kind::Comment)], || {
            assert_eq!(skip_hidden_at(text, 4, n), skip_hidden(text, 4, n));
            assert_eq!(macro_end_at(text, 4, n), macro_end(text.as_bytes(), 4, n));
            assert_eq!(skip_hidden_at(text, 4, n), Some(7));
            assert_eq!(macro_end_at(text, 4, n), Some(7));
        });
    }

    #[test]
    fn the_table_is_read_only_for_its_own_text() {
        let text = "`a` `b`";
        let n = text.len();
        let fake = vec![span(0, 2, Kind::Macro)];
        with_fake_table(text, fake, || {
            assert_eq!(skip_hidden_at(text, 0, n), Some(2));
            // A text of the same length at another address.
            let other = String::from(text);
            assert_eq!(skip_hidden_at(&other, 0, n), Some(3));
            // The same address, a shorter text.
            assert_eq!(
                skip_hidden_at(text.get(..6).unwrap_or_default(), 0, 6),
                Some(3)
            );
        });
    }

    #[test]
    fn a_quote_span_ending_inside_the_bound_is_looked_up() {
        let text = "\"ab\" cd";
        with_fake_table(text, vec![span(0, 2, Kind::Quote)], || {
            assert_eq!(quote_end_at(text, 0, 8), 2);
            // A quote at the bound is not looked up, nor one past it.
            assert_eq!(quote_end_at(text, 0, 0), end_quoted(text.as_bytes(), 0, 0));
        });
        // No real span ends before it starts, but the table's answer at the bound itself must not
        // be read: a start at the bound is outside the text it scans.
        with_fake_table(text, vec![span(3, 1, Kind::Quote)], || {
            assert_eq!(quote_end_at(text, 3, 3), end_quoted(text.as_bytes(), 3, 3));
        });
        with_fake_table(text, vec![span(4, 5, Kind::Quote)], || {
            assert_eq!(quote_end_at(text, 4, 3), end_quoted(text.as_bytes(), 4, 3));
        });
    }

    fn spare_buffer() -> (usize, *const Span) {
        SPARE.with(|s| {
            let s = s.borrow();
            (s.capacity(), s.as_ptr())
        })
    }

    #[test]
    fn a_dropped_scope_puts_the_table_before_it_back() {
        let outer = "`a`";
        let inner = "`b` `c`";
        assert!(SPANS.with(|s| s.borrow().is_none()));
        let first = scope(outer);
        assert!(matches!(lookup(outer, 0), Some(Found::Start(_))));
        {
            let _second = scope(inner);
            assert!(matches!(lookup(inner, 4), Some(Found::Start(_))));
            assert!(lookup(outer, 0).is_none());
        }
        assert!(matches!(lookup(outer, 0), Some(Found::Start(_))));
        assert!(lookup(inner, 4).is_none());
        drop(first);
        assert!(SPANS.with(|s| s.borrow().is_none()));
    }

    #[test]
    fn a_dropped_scope_leaves_its_buffer_for_the_next_analysis() {
        SPARE.with(|s| *s.borrow_mut() = Vec::new());
        let text = "\"a\" \"b\" \"c\"";
        let table_ptr;
        {
            let _scope = scope(text);
            table_ptr = SPANS.with(|s| s.borrow().as_ref().map(|t| t.spans.as_ptr()));
        }
        let (capacity, ptr) = spare_buffer();
        assert!(capacity >= 3, "{capacity}");
        assert_eq!(Some(ptr), table_ptr);
        // The next scope fills that buffer.
        let _next = scope(text);
        assert_eq!(
            SPANS.with(|s| s.borrow().as_ref().map(|t| t.spans.as_ptr())),
            table_ptr
        );
    }

    #[test]
    fn a_buffer_past_the_limit_is_given_back() {
        SPARE.with(|s| *s.borrow_mut() = Vec::new());
        let text = "'a'".repeat(KEPT + 1);
        {
            let _scope = scope(&text);
        }
        assert_eq!(spare_buffer().0, 0);
        let text = "'a'".repeat(KEPT);
        {
            let _scope = scope(&text);
        }
        assert!(spare_buffer().0 >= KEPT);
    }

    #[test]
    fn a_smaller_buffer_does_not_replace_a_larger_or_equal_one() {
        // Two scopes at once, each with its own buffer of capacity 4.
        SPARE.with(|s| *s.borrow_mut() = Vec::with_capacity(4));
        let text = "\"a\"";
        let first = scope(text);
        let second = scope(text);
        let second_ptr = SPANS.with(|s| s.borrow().as_ref().map(|t| t.spans.as_ptr()));
        drop(second);
        let kept = spare_buffer();
        assert_eq!(Some(kept.1), second_ptr);
        assert_eq!(kept.0, 4);
        // Dropping the first (also capacity 4, a different buffer) keeps the one in the spare.
        drop(first);
        assert_eq!(Some(spare_buffer().1), second_ptr);
        // A larger buffer replaces a smaller one.
        SPARE.with(|s| *s.borrow_mut() = Vec::new());
        let big = "\"a\" \"b\" \"c\" \"d\" \"e\"";
        let small = "\"a\"";
        let outer = scope(big);
        let inner = scope(small);
        drop(inner);
        let small_cap = spare_buffer().0;
        drop(outer);
        assert!(spare_buffer().0 > small_cap);
    }
}
