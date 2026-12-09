//! A query `opentide new` left as a placeholder is not checked.
//!
//! `opentide new rule` writes each query it cannot know as the stand-in `...`
//! and marks its key with the comment `# opentide:placeholder`:
//!
//! ```yaml
//!     query: |  # opentide:placeholder
//!       ...
//! ```
//!
//! `opentide validate` skips such a query (it is `opentide lint`'s
//! `placeholders` finding, and a draft must still validate), so the engine
//! reports nothing in it either. The rule is opentide's
//! (`opentide.validation.queries.is_placeholder_query`), for every query
//! language: the marker ends the query's first line (`query: ...  #
//! opentide:placeholder`) or the line above it (`query: |  #
//! opentide:placeholder`), and the query's first line, from where the query
//! starts, is still `...`. A query written under a marker someone forgot to
//! delete is checked.

use crate::tide::InjectedQuery;

/// The comment `opentide new` writes after a value it invented, without its `#`.
const MARKER: &str = "opentide:placeholder";

/// The free-text stand-in `opentide new` writes, a query included.
const STAND_IN: &str = "...";

/// Whether `query`, injected into `source`, is still the stand-in `opentide
/// new` wrote under its marker. `source` is the text the query's offsets are
/// in (after a byte-order mark).
pub fn is_placeholder_query(source: &str, query: &InjectedQuery) -> bool {
    let Some((before, from_query)) = source.split_at_checked(query.host_span.start) else {
        return false;
    };
    // Lines end at `\n`, `\r\n` or a lone `\r` (LSP 3.17, the YAML marks'):
    // `head` is the query's line up to it, `above` the line before.
    let breaks = ['\n', '\r'];
    let line_start = before.rfind(breaks).map_or(0, |i| i + 1);
    let (earlier, head) = before.split_at(line_start);
    let value = from_query
        .find(breaks)
        .map_or(from_query, |end| from_query.split_at(end).0);
    let line = format!("{head}{value}");
    // The line above: `earlier` less its last break, from the break before.
    let above = (!earlier.is_empty()).then(|| {
        let earlier = earlier.strip_suffix('\n').unwrap_or(earlier);
        let earlier = earlier.strip_suffix('\r').unwrap_or(earlier);
        earlier
            .split_at(earlier.rfind(breaks).map_or(0, |i| i + 1))
            .1
    });
    let marked = marker_start(&line).is_some() || above.is_some_and(|l| marker_start(l).is_some());
    marked && is_stand_in(value)
}

/// Whether `value`, a line from where a value starts, is the stand-in, with or
/// without the marker after it.
fn is_stand_in(value: &str) -> bool {
    before_marker(value).unwrap_or(value).trim() == STAND_IN
}

/// Where the marker that ends `line` starts: opentide's
/// `\s#\s*opentide:placeholder\s*$`, from the blank before the `#`.
fn marker_start(line: &str) -> Option<usize> {
    before_marker(line).map(str::len)
}

/// `line` before the marker that ends it ([`marker_start`]).
fn before_marker(line: &str) -> Option<&str> {
    let rest = line.trim_end().strip_suffix(MARKER)?;
    let rest = rest.trim_end().strip_suffix('#')?;
    let mut chars = rest.chars();
    chars.next_back().filter(|c| c.is_whitespace())?;
    Some(chars.as_str())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_marker_ends_the_line_after_a_blank() {
        assert_eq!(marker_start("query: |  # opentide:placeholder"), Some(9));
        assert_eq!(marker_start("query: |\t#opentide:placeholder \r"), Some(8));
        assert_eq!(
            marker_start("x\u{a0}#\u{2003}opentide:placeholder"),
            Some(1)
        );
        // Not at the end, no blank before the `#`, or another word.
        assert_eq!(marker_start("query: |  # opentide:placeholder x"), None);
        assert_eq!(marker_start("query: |# opentide:placeholder"), None);
        assert_eq!(marker_start("#opentide:placeholder"), None);
        assert_eq!(marker_start("query: |  # opentide:placeholders"), None);
        assert_eq!(marker_start("query: |  # OpenTide:placeholder"), None);
    }

    #[test]
    fn the_stand_in_is_three_dots_and_nothing_else() {
        assert!(is_stand_in("..."));
        assert!(is_stand_in("  ...\r"));
        assert!(is_stand_in("...  # opentide:placeholder"));
        assert!(!is_stand_in("...."));
        assert!(!is_stand_in("'...'"));
        assert!(!is_stand_in("… # opentide:placeholder"));
        assert!(!is_stand_in("SecurityEvent  # opentide:placeholder"));
    }

    #[test]
    fn a_file_with_windows_line_endings_keeps_its_placeholder() {
        let source = "configurations:\r\n  sentinel:\r\n    query: |  # opentide:placeholder\r\n      ...\r\n  splunk:\r\n    query: ...  # opentide:placeholder\r\n";
        let queries = crate::tide::extract_injections(source);
        assert_eq!(queries.len(), 2);
        assert!(queries.iter().all(|q| is_placeholder_query(source, q)));
    }

    /// #3359: a lone `\r` ends a line, so a placeholder is found with the
    /// marker on its own line or the line above, and a query written under a
    /// forgotten marker is still checked.
    #[test]
    fn a_file_with_lone_cr_line_endings_keeps_its_placeholder() {
        // The queries come from the `\n` text, whose bytes are the `\r` text's.
        let lf = "configurations:\n  sentinel:\n    query: |  # opentide:placeholder\n      ...\n  splunk:\n    query: ...  # opentide:placeholder\n";
        let cr = lf.replace('\n', "\r");
        let queries = crate::tide::extract_injections(lf);
        assert_eq!(queries.len(), 2);
        assert!(queries.iter().all(|q| is_placeholder_query(&cr, q)));
        let lf = lf.replace("      ...\n", "      SecurityEvent\n");
        let cr = lf.replace('\n', "\r");
        let queries = crate::tide::extract_injections(&lf);
        assert!(!is_placeholder_query(&cr, &queries[0]));
        assert!(is_placeholder_query(&cr, &queries[1]));
    }

    /// A comment line above that is not a value's trailing marker (it has no
    /// blank before its `#`: the break before it is not one) marks nothing.
    #[test]
    fn a_marker_at_the_start_of_the_line_above_is_not_a_marker() {
        let lf = "configurations:\n  sentinel:\n#opentide:placeholder\n    query: ...\n";
        let queries = crate::tide::extract_injections(lf);
        assert_eq!(queries.len(), 1);
        for break_ in ["\n", "\r"] {
            let source = lf.replace('\n', break_);
            assert!(!is_placeholder_query(&source, &queries[0]), "{break_:?}");
        }
        let marked = lf.replace("#opentide", "  # opentide");
        let queries = crate::tide::extract_injections(&marked);
        assert!(is_placeholder_query(&marked, &queries[0]));
        assert!(is_placeholder_query(
            &marked.replace('\n', "\r"),
            &queries[0]
        ));
    }

    /// #1946: the stand-in and its marker among multi-byte text.
    #[test]
    fn the_stand_in_among_multi_byte_text() {
        assert!(is_stand_in("... \u{a0}# opentide:placeholder"));
        assert!(!is_stand_in("é... # opentide:placeholder"));
        assert_eq!(
            before_marker("é😀\u{2003}#opentide:placeholder"),
            Some("é😀")
        );
        assert_eq!(before_marker("é😀#opentide:placeholder"), None);
    }
}
