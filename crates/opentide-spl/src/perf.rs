//! Warnings for public slow or silently truncated SPL shapes.
//!
//! Wildcard guidance: <https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Search>
//! Leading NOT: <https://docs.splunk.com/Documentation/Splunk/latest/Search/Booleanexpressions>
//! Subsearch limits (50,000 events / 60 seconds, silent truncation):
//! <https://docs.splunk.com/Documentation/Splunk/latest/Search/Aboutsubsearches>
//!
//! `spl_wildcard` and `spl_leading_not` describe the cost of reading the
//! index, which only a base search pays: the first stage of the query or of a
//! subsearch. A later `| search` filters results already in the pipeline.
//! Stages are found by splitting on top-level `|` (outside quotes, comments,
//! macros and subsearch brackets), not from grammar rule names. Parentheses do
//! not hide a `|`: Splunk splits `index=a TERM("x" | stats count` into two
//! stages, so an unclosed `(` must not pull later stages into the base search.
//!
//! The query text is not rewritten.

use super::Catalog;
use super::scan::{
    HiddenRule, NoClose, Order, base_search, closing_bracket, command_word, count_nested_scan,
    quote_closes, read_word, runs_a_command, skip_ws_and_comments, walk_pipelines,
};
use opentide_core::text::cut;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Range, codes};
use std::collections::HashSet;

const WILDCARD_CITE: &str =
    "https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Search";
const NOT_CITE: &str =
    "https://docs.splunk.com/Documentation/Splunk/latest/Search/Booleanexpressions";
const SUBSEARCH_CITE: &str =
    "https://docs.splunk.com/Documentation/Splunk/latest/Search/Aboutsubsearches";
const TRANSACTION_CITE: &str =
    "https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Transaction";

/// Where the lints' findings go: the analysis's line index (one per
/// analysis, not a scan from the start per finding) and the findings
/// already made, by code and range (a finding is reported once).
struct Sink<'o, 'l> {
    out: &'o mut Vec<Diagnostic>,
    lines: &'l LineIndex<'l>,
    seen: HashSet<(String, Range)>,
}

pub(crate) fn collect(
    source: &str,
    catalog: &Catalog,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    if source.is_empty() {
        return;
    }
    let seen = out.iter().map(|d| (d.code.clone(), d.range)).collect();
    let mut sink = Sink { out, lines, seen };
    walk_pipeline(source, 0, source.len(), catalog, &mut sink);
}

fn walk_pipeline(
    source: &str,
    start: usize,
    end: usize,
    catalog: &Catalog,
    out: &mut Sink<'_, '_>,
) {
    walk_pipelines(
        source,
        (start, end),
        HiddenRule::Scan,
        Order::StageFirst,
        |segments| base_search(source, segments, catalog),
        |base, index, (seg_start, seg_end)| {
            // The base search first, before the first stage's own checks.
            if index == 0
                && let Some((base_start, base_end)) = *base
            {
                scan_search(source, base_start, base_end, out);
            }
            if seg_start >= seg_end || !runs_a_command(seg_start) {
                return;
            }
            let (word, word_span) = command_word(source, seg_start, seg_end);
            if let Some((cmd_start, cmd_end)) = word_span
                && let Some(message) = truncation_message(&word)
            {
                push(
                    out,
                    source,
                    codes::SPL_SUBSEARCH_TRUNCATION,
                    message,
                    cmd_start,
                    cmd_end,
                );
            }
        },
    );
}

fn truncation_message(word: &str) -> Option<String> {
    match word.to_ascii_lowercase().as_str() {
        "join" | "append" => Some(format!(
            "`{word}` silently truncates at 50,000 events or 60 seconds without an error ({SUBSEARCH_CITE})"
        )),
        // `transaction` is not a subsearch. Its limit is open transactions, not
        // the 50,000-event / 60-second subsearch cap.
        "transaction" => Some(format!(
            "`transaction` holds events in memory until the group closes and drops events past maxopentxn ({TRANSACTION_CITE})"
        )),
        _ => None,
    }
}

fn scan_search(source: &str, start: usize, end: usize, out: &mut Sink<'_, '_>) {
    if let Some((not_start, not_end)) = leading_not_span(source, start, end) {
        push(
            out,
            source,
            codes::SPL_LEADING_NOT,
            format!(
                "leading `NOT` used as the search filter scans events before excluding them ({NOT_CITE})"
            ),
            not_start,
            not_end,
        );
    }
    let terms = search_terms(source, start, end);
    // `index=`, `sourcetype=`, `TERM()` or a macro already narrow the read,
    // so a wildcard on another term costs little (`src_user!="*$"`).
    if has_indexed_constraint(source, &terms) {
        return;
    }
    for term in &terms {
        for (wild_start, wild_end) in wildcard_spans(source, term) {
            let value = cut(source, wild_start, wild_end);
            push(
                out,
                source,
                codes::SPL_WILDCARD,
                wildcard_message(value),
                wild_start,
                wild_end,
            );
        }
    }
}

fn wildcard_message(value: &str) -> String {
    if value.chars().all(|c| c == '*') {
        format!("bare `*` matches every event and forces a full scan ({WILDCARD_CITE})")
    } else if value.starts_with('*') {
        format!(
            "leading wildcard `{value}` cannot use the term index; a trailing `fail*` is fine ({WILDCARD_CITE})"
        )
    } else {
        format!(
            "mid-token wildcard `{value}` cannot use the term index; a trailing `fail*` is fine ({WILDCARD_CITE})"
        )
    }
}

fn leading_not_span(source: &str, start: usize, end: usize) -> Option<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut i = skip_ws_and_comments(source, start, end);
    while i < end && bytes[i] == b'(' {
        i += 1;
        i = skip_ws_and_comments(source, i, end);
    }
    let (word_start, word_end) = read_word(source, i, end)?;
    let mut i = word_end;
    if cut(source, word_start, word_end).eq_ignore_ascii_case("search") {
        i = skip_ws_and_comments(source, i, end);
        while i < end && bytes[i] == b'(' {
            i += 1;
            i = skip_ws_and_comments(source, i, end);
        }
        let (word_start, word_end) = read_word(source, i, end)?;
        if cut(source, word_start, word_end).eq_ignore_ascii_case("not") {
            return Some((word_start, word_end));
        }
        return None;
    }
    if cut(source, word_start, word_end).eq_ignore_ascii_case("not") {
        Some((word_start, word_end))
    } else {
        None
    }
}

/// A search term outside subsearches: a word (`field=value`, with a quoted
/// value when one follows `=`), a quoted phrase, or a macro call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Term {
    start: usize,
    end: usize,
    kind: TermKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TermKind {
    Word,
    Quoted,
    Macro,
}

fn search_terms(source: &str, start: usize, end: usize) -> Vec<Term> {
    let bytes = source.as_bytes();
    let mut i = start;
    let mut brackets = 0i32;
    let mut out = Vec::new();
    // The quote scans' memo, over this stage's window (`scan::quote_closes`, proved).
    let mut no_close = NoClose::new(bytes, end);
    while i < end {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = crate::hidden::comment_end_at(source, i, end) {
            i = next;
            continue;
        }
        if bytes[i] == b'`' {
            // A backtick that opens no macro is a stray character to the lexer: no term.
            let Some(next) = crate::hidden::macro_end_at(source, i, end) else {
                i += 1;
                continue;
            };
            if brackets == 0 {
                out.push(Term {
                    start: i,
                    end: next,
                    kind: TermKind::Macro,
                });
            }
            i = next;
            continue;
        }
        if bytes[i] == b'[' {
            // A subsearch is its own query, walked on its own: jump over it.
            if brackets == 0
                && let Some(close) = closing_bracket(source, i).filter(|&c| c < end)
            {
                i = close + 1;
                continue;
            }
            count_nested_scan();
            brackets += 1;
            i += 1;
            continue;
        }
        if bytes[i] == b']' {
            if brackets > 0 {
                brackets -= 1;
            }
            i += 1;
            continue;
        }
        if brackets > 0 {
            if bytes[i] == b'"' || bytes[i] == b'\'' {
                i = crate::hidden::quote_end_at(source, i, end);
            } else {
                i += 1;
            }
            continue;
        }
        if (bytes[i] == b'"' || bytes[i] == b'\'') && quote_closes(bytes, i, &mut no_close) {
            let next = crate::hidden::quote_end_at(source, i, end);
            out.push(Term {
                start: i,
                end: next,
                kind: TermKind::Quoted,
            });
            i = next;
            continue;
        }
        if matches!(bytes[i], b'(' | b')' | b',' | b'|') {
            i += 1;
            continue;
        }
        let term_start = i;
        // A quote that never closes is no string (the lexer reads it as a character of a
        // word): it does not run to the end of the text, over the comments after it (#2803).
        if matches!(bytes[i], b'"' | b'\'') {
            i += 1;
        }
        while i < end {
            let c = bytes[i];
            if c.is_ascii_whitespace()
                || matches!(
                    c,
                    b'(' | b')' | b'[' | b']' | b',' | b'|' | b'"' | b'\'' | b'`'
                )
            {
                break;
            }
            i += 1;
        }
        // `field="value"` is one term.
        if i < end
            && bytes[i - 1] == b'='
            && (bytes[i] == b'"' || bytes[i] == b'\'')
            && quote_closes(bytes, i, &mut no_close)
        {
            i = crate::hidden::quote_end_at(source, i, end);
        }
        out.push(Term {
            start: term_start,
            end: i,
            kind: TermKind::Word,
        });
    }
    out
}

/// Fields Splunk indexes for every event, so a value narrows the read.
const INDEXED_FIELDS: &[&str] = &["index", "sourcetype", "source", "host"];

/// `index=a`, `sourcetype IN (...)`, `TERM(...)`, `PREFIX(...)` or a macro,
/// which usually expands to an index and sourcetype. `index=*` and a value
/// with a leading wildcard narrow nothing.
fn has_indexed_constraint(source: &str, terms: &[Term]) -> bool {
    terms.iter().enumerate().any(|(n, term)| {
        let text = cut(source, term.start, term.end);
        match term.kind {
            TermKind::Macro => true,
            TermKind::Quoted => false,
            TermKind::Word => {
                let indexed =
                    |name: &str| INDEXED_FIELDS.iter().any(|f| f.eq_ignore_ascii_case(name));
                if let Some((field, value)) = text.split_once('=') {
                    let value = strip_quotes(value).0;
                    return indexed(field) && !value.is_empty() && !value.starts_with('*');
                }
                if (text.eq_ignore_ascii_case("TERM") || text.eq_ignore_ascii_case("PREFIX"))
                    && source.as_bytes().get(term.end) == Some(&b'(')
                {
                    return true;
                }
                indexed(text)
                    && terms.get(n + 1).is_some_and(|next| {
                        next.kind == TermKind::Word
                            && cut(source, next.start, next.end).eq_ignore_ascii_case("IN")
                    })
            }
        }
    })
}

/// Wildcards in a term that cannot use the term index. `field=*` and
/// `field="*"` are the existence check, not a scan of every event.
fn wildcard_spans(source: &str, term: &Term) -> Vec<(usize, usize)> {
    let text = cut(source, term.start, term.end);
    let pieces: Vec<(&str, usize)> = match term.kind {
        TermKind::Macro => Vec::new(),
        TermKind::Quoted => {
            let (inner, rel) = strip_quotes(text);
            vec![(inner, rel)]
        }
        TermKind::Word => match text.split_once('=') {
            // `process=*fail` is a leading wildcard on the value, not a
            // mid-token wildcard on the whole field=value token.
            Some((field, value)) => {
                let (value, rel) = strip_quotes(value);
                let value_piece =
                    (!value.chars().all(|c| c == '*')).then_some((value, field.len() + 1 + rel));
                std::iter::once((field, 0)).chain(value_piece).collect()
            }
            None => vec![(text, 0)],
        },
    };
    pieces
        .into_iter()
        .filter(|(value, _)| !value.is_empty() && is_inefficient_wildcard(value))
        .map(|(value, rel)| (term.start + rel, term.start + rel + value.len()))
        .collect()
}

fn strip_quotes(term: &str) -> (&str, usize) {
    let mut chars = term.chars();
    match (chars.next(), chars.next_back()) {
        (Some(quote @ ('"' | '\'')), Some(last)) if last == quote => (chars.as_str(), 1),
        _ => (term, 0),
    }
}

fn is_inefficient_wildcard(value: &str) -> bool {
    if !value.contains('*') {
        return false;
    }
    if value.chars().all(|c| c == '*') || value.starts_with('*') {
        return true;
    }
    match value.split_once('*') {
        Some((_, rest)) if rest.chars().all(|c| c == '*') => false,
        Some(_) => true,
        None => false,
    }
}

fn push(
    out: &mut Sink<'_, '_>,
    source: &str,
    code: &str,
    message: String,
    start: usize,
    end: usize,
) {
    let start = start.min(source.len());
    let end = end.min(source.len()).max(start);
    if start >= end {
        return;
    }
    let range = out.lines.range(ByteSpan::new(start, end));
    if out.seen.insert((code.to_string(), range)) {
        out.out.push(Diagnostic::warning(code, message, range));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze;
    use opentide_core::{Severity, codes};

    fn warnings(src: &str) -> Vec<Diagnostic> {
        analyze(src)
            .diagnostics
            .into_iter()
            .filter(|d| d.severity == Severity::Warning)
            .collect()
    }

    fn has(src: &str, code: &str) -> bool {
        warnings(src).iter().any(|d| d.code == code)
    }

    fn count(src: &str, code: &str) -> usize {
        warnings(src).iter().filter(|d| d.code == code).count()
    }

    #[test]
    fn wildcards_warn_in_an_unconstrained_base_search() {
        for src in [
            "*fail",
            "f*il",
            "*",
            "search *fail",
            "| search *fail",
            "index=* *foo*",
            "index=\"*\" *foo*",
            "sourcetype=*sysmon user=x",
            "eventtype=x \"*fail\"",
        ] {
            let found = warnings(src)
                .into_iter()
                .find(|d| d.code == codes::SPL_WILDCARD)
                .unwrap_or_else(|| panic!("missing wildcard warning for {src}"));
            assert_eq!(found.severity, Severity::Warning);
            assert!(found.message.contains(WILDCARD_CITE), "{}", found.message);
            assert!(
                found.range.end.character > found.range.start.character
                    || found.range.end.line > found.range.start.line
            );
        }
        assert!(!has("process=fail*", codes::SPL_WILDCARD));
        assert!(!has("host=webserver*", codes::SPL_WILDCARD));
        let leading_value = warnings("process=*fail");
        let wild = leading_value
            .iter()
            .filter(|d| d.code == codes::SPL_WILDCARD)
            .collect::<Vec<_>>();
        assert_eq!(wild.len(), 1, "{leading_value:?}");
        assert!(
            wild[0].message.contains("leading wildcard"),
            "{}",
            wild[0].message
        );
        let clean = analyze("index=main process=fail* | stats count by host");
        assert!(
            !clean
                .diagnostics
                .iter()
                .any(|d| d.code == codes::SPL_PARSE_ERROR || d.code == codes::SPL_WILDCARD),
            "{:?}",
            clean.diagnostics
        );
    }

    #[test]
    fn field_star_is_the_existence_check() {
        for src in [
            "api_key_name=*",
            "description.acknowledged=\"*\"",
            "user=* src!=*",
            "index=a api_key_name=*",
        ] {
            assert_eq!(
                count(src, codes::SPL_WILDCARD),
                0,
                "{src}: {:?}",
                warnings(src)
            );
        }
        // A bare `*` term is still every event.
        assert_eq!(count("user=* *", codes::SPL_WILDCARD), 1);
    }

    #[test]
    fn an_indexed_constraint_covers_wildcards_on_other_terms() {
        for src in [
            "index=a sourcetype=b TERM(EventID=4688) src_user!=\"*$\"",
            "index=a *foo*",
            "INDEX=a *foo*",
            "sourcetype=b user=*adm*",
            "source=\"/var/log/x\" *foo*",
            "host=web* *foo*",
            "`m` description=\"*x\"",
            "TERM(10.0.0.1) *foo*",
            "PREFIX(user=) *foo*",
            "index IN (a, b) *foo*",
            "(index=a OR index=b) *foo*",
            "search index=a *foo*",
            "index=a *",
        ] {
            assert_eq!(
                count(src, codes::SPL_WILDCARD),
                0,
                "{src}: {:?}",
                warnings(src)
            );
        }
        // A constraint in a subsearch does not narrow the outer search.
        assert_eq!(
            count(
                "*foo* [ search index=a | fields user ]",
                codes::SPL_WILDCARD
            ),
            1
        );
    }

    #[test]
    fn later_stages_are_not_scanned() {
        for src in [
            "index=a | spath | search valueExtracted=\"*@*.*\"",
            "index=a sourcetype=b | stats count by user, outcome | search NOT outcome=\"Failure\"",
            "| tstats count where index=a by user | search user=*adm*",
            "| inputlookup t.csv | search NOT user=x",
            "* | search *foo*",
            "index=a | where NOT status=200",
        ] {
            let found: Vec<_> = warnings(src)
                .into_iter()
                .filter(|d| d.code == codes::SPL_WILDCARD || d.code == codes::SPL_LEADING_NOT)
                .collect();
            let expected = usize::from(src.starts_with("* "));
            assert_eq!(found.len(), expected, "{src}: {found:?}");
        }
    }

    #[test]
    fn an_unclosed_paren_does_not_swallow_later_stages() {
        // Splunk 10.6 splits on `|` regardless of parentheses.
        let src = r#"index=a TERM("x" | search NOT x=1 | search y=*z"#;
        assert!(warnings(src).is_empty(), "{:?}", warnings(src));
        // Not covered by a constraint: the later `y=*z` must still be skipped.
        let src = "index=* (x=1 | search NOT x=1 | search y=*z";
        assert!(warnings(src).is_empty(), "{:?}", warnings(src));
        let src = "| search (x=1 | search NOT x=1 | search y=*z";
        assert!(warnings(src).is_empty(), "{:?}", warnings(src));
        // The base search before the `|` is still scanned.
        assert_eq!(count("index=* (*foo | search y=*z", codes::SPL_WILDCARD), 1);
        // And a later `join` is still found.
        assert!(has(
            "index=a (x=1 | join d [search index=b]",
            codes::SPL_SUBSEARCH_TRUNCATION
        ));
        // In a subsearch, the bracket still bounds the stages.
        let src = "index=a [search index=* (c=1 | search NOT x=1 | search e=*f] | stats count";
        assert!(warnings(src).is_empty(), "{:?}", warnings(src));
    }

    #[test]
    fn a_subsearch_has_its_own_base_search() {
        assert_eq!(
            count("index=a | join k [ search *foo* ]", codes::SPL_WILDCARD),
            1
        );
        assert_eq!(
            count(
                "index=a | join k [ search index=b *foo* ]",
                codes::SPL_WILDCARD
            ),
            0
        );
        assert_eq!(
            count(
                "index=a | join k [ search NOT x=1 ]",
                codes::SPL_LEADING_NOT
            ),
            1
        );
        assert_eq!(
            count(
                "index=a [ | inputlookup t.csv | search NOT x=1 | fields user ]",
                codes::SPL_LEADING_NOT
            ),
            0
        );
    }

    #[test]
    fn leading_not_is_the_search_filter() {
        for src in [
            "search NOT status=200",
            "NOT status=200",
            "| search NOT status=200",
        ] {
            let found = warnings(src)
                .into_iter()
                .find(|d| d.code == codes::SPL_LEADING_NOT)
                .unwrap_or_else(|| panic!("leading not in {src}"));
            assert!(found.message.contains(NOT_CITE));
            assert_eq!(found.severity, Severity::Warning);
        }
        assert!(!has("index=main NOT status=200", codes::SPL_LEADING_NOT));
        assert!(!has(
            "index=main | where NOT status=200",
            codes::SPL_LEADING_NOT
        ));
    }

    #[test]
    fn a_field_named_like_a_command_starts_a_search() {
        // Without a leading `|`, `stats=1` is a field, not the stats command.
        assert_eq!(count("stats=1 *foo*", codes::SPL_WILDCARD), 1);
    }

    /// The lints of a search read a first stage with no leading `|` as search terms too,
    /// so parentheses round the query change nothing (#5592).
    #[test]
    fn a_first_word_that_names_a_command_hides_no_search_lint() {
        for src in [
            "append *fail",
            "(append *fail\n)",
            "join *fail",
            "transaction\u{1c}a=*x",
            "tstats *fail",
        ] {
            assert_eq!(count(src, codes::SPL_WILDCARD), 1, "{src}");
        }
        for src in ["NOT append", "search NOT transaction"] {
            assert_eq!(count(src, codes::SPL_LEADING_NOT), 1, "{src}");
        }
        let operator = analyze("append a==1")
            .diagnostics
            .iter()
            .any(|d| d.code == codes::SPL_SEARCH_OPERATOR);
        assert!(operator);
        assert_eq!(count("| append *fail", codes::SPL_WILDCARD), 0);
    }

    #[test]
    fn join_append_transaction_mention_silent_truncation() {
        for src in [
            "index=main | join host [ search index=other ]",
            "index=main | append [ search index=other ]",
        ] {
            let found = warnings(src)
                .into_iter()
                .find(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
                .unwrap_or_else(|| panic!("missing truncation warning for {src}"));
            assert!(found.message.contains("50,000"));
            assert!(found.message.contains("60 seconds"));
            assert!(found.message.contains("silently truncat"));
            assert!(found.message.contains(SUBSEARCH_CITE));
            assert!(
                !found.message.contains("| stats"),
                "{src} must not rewrite the query"
            );
        }
        let txn = warnings("index=main | transaction user")
            .into_iter()
            .find(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
            .expect("transaction warning");
        assert!(txn.message.contains("maxopentxn"), "{}", txn.message);
        assert!(txn.message.contains(TRANSACTION_CITE));
        assert!(!txn.message.contains("50,000"));
        assert!(!has(
            "index=main | appendcols [ search index=other ]",
            codes::SPL_SUBSEARCH_TRUNCATION
        ));
    }

    /// With no leading `|` the first stage is search terms (`parser::first_stage`), so
    /// a word there names no command: a field `transaction=a`, the word `join` (nightly
    /// fuzz finding #5592, where the warning went away with parentheses round the query).
    #[test]
    fn the_first_stage_runs_no_command_without_a_leading_pipe() {
        for src in [
            "transaction=a",
            "(transaction=a\n)",
            "transaction user",
            "join=1 index=main",
            "append index=main",
            "```c``` transaction=a",
        ] {
            assert!(!has(src, codes::SPL_SUBSEARCH_TRUNCATION), "{src}");
        }
        for src in [
            "| transaction user",
            "index=a | append [ search b=1 ]",
            "index=a [ join b [ search c=1 ] ]",
        ] {
            assert!(has(src, codes::SPL_SUBSEARCH_TRUNCATION), "{src}");
        }
    }

    #[test]
    fn quoted_wildcards_macros_and_parenthesized_not() {
        let quoted = warnings("process=\"*fail\"");
        let wild = quoted
            .iter()
            .filter(|d| d.code == codes::SPL_WILDCARD)
            .collect::<Vec<_>>();
        assert_eq!(wild.len(), 1, "{quoted:?}");
        assert!(
            wild[0].message.contains("leading wildcard") && wild[0].message.contains("*fail"),
            "{}",
            wild[0].message
        );
        assert!(!has("process=\"fail*\"", codes::SPL_WILDCARD));
        assert!(!has("index=main `my_search(*fail)`", codes::SPL_WILDCARD));
        let both = warnings("*fail OR f*il");
        assert_eq!(
            both.iter()
                .filter(|d| d.code == codes::SPL_WILDCARD)
                .count(),
            2,
            "{both:?}"
        );

        for src in [
            "search (NOT status=200)",
            "search ((NOT status=200))",
            "search ( ```hint``` NOT status=200 )",
            "(NOT status=200)",
        ] {
            assert!(
                has(src, codes::SPL_LEADING_NOT),
                "parenthesized leading NOT should warn: {src}"
            );
        }
    }

    #[test]
    fn quoted_pipe_does_not_invent_a_command_and_join_case_is_kept() {
        let quoted = warnings("\"foo|*fail\" | head 1");
        assert_eq!(
            quoted
                .iter()
                .filter(|d| d.code == codes::SPL_WILDCARD)
                .count(),
            1,
            "{quoted:?}"
        );
        assert!(
            quoted.iter().any(|d| d.code == codes::SPL_WILDCARD
                && d.message.contains("mid-token wildcard")
                && d.message.contains("foo|*fail")),
            "{quoted:?}"
        );
        assert!(
            !quoted
                .iter()
                .any(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION),
            "a pipe inside quotes must not become a command: {quoted:?}"
        );

        let join = warnings("index=main | JOIN host [ search index=other ]");
        let found = join
            .iter()
            .find(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
            .expect("JOIN warning");
        assert!(found.message.contains("`JOIN`"), "{}", found.message);
        assert!(found.message.contains("50,000"));
        assert_eq!(
            join.iter()
                .filter(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
                .count(),
            1,
            "{join:?}"
        );

        let txn = warnings("index=main | TRANSACTION user");
        let found = txn
            .iter()
            .find(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION)
            .expect("TRANSACTION warning");
        assert!(found.message.contains("maxopentxn"), "{}", found.message);
        assert!(
            found.message.contains(TRANSACTION_CITE),
            "{}",
            found.message
        );
        assert!(!found.message.contains("50,000"), "{}", found.message);

        let inner = warnings("index=main | join host [ search *fail ]");
        assert!(
            inner
                .iter()
                .any(|d| d.code == codes::SPL_SUBSEARCH_TRUNCATION),
            "{inner:?}"
        );
        assert_eq!(
            inner
                .iter()
                .filter(|d| d.code == codes::SPL_WILDCARD)
                .count(),
            1,
            "inner wildcard must be reported once: {inner:?}"
        );
    }

    #[test]
    fn ordinary_search_has_no_perf_warning() {
        let src = "index=main | stats count by host | head 1";
        assert!(warnings(src).is_empty(), "{:?}", warnings(src));
        let eval = analyze("index=main | eval x = 1 * 2");
        assert!(
            !eval
                .diagnostics
                .iter()
                .any(|d| d.code == codes::SPL_PARSE_ERROR || d.code == codes::SPL_WILDCARD),
            "multiplication must stay an operator: {:?}",
            eval.diagnostics
        );
    }

    #[test]
    fn quotes_and_wildcards_in_multi_byte_text() {
        assert_eq!(strip_quotes("\"é😀\""), ("é😀", 1));
        assert_eq!(strip_quotes("'😀'"), ("😀", 1));
        assert_eq!(strip_quotes("\""), ("\"", 0));
        assert_eq!(strip_quotes("'é\""), ("'é\"", 0));
        assert!(!is_inefficient_wildcard("é😀*"));
        assert!(!is_inefficient_wildcard("é**"));
        assert!(is_inefficient_wildcard("*é"));
        assert!(is_inefficient_wildcard("é*😀"));
        let wildcards = |query: &str| {
            analyze(query)
                .diagnostics
                .into_iter()
                .filter(|d| d.code == codes::SPL_WILDCARD)
                .count()
        };
        assert_eq!(wildcards("é😀=*é process=\"*😀\""), 2);
        assert_eq!(wildcards("é😀=* process=\"*\" x=é*"), 0);
        assert_eq!(wildcards("index=é é*😀"), 0);
    }

    fn terms(src: &str) -> Vec<(&str, TermKind)> {
        search_terms(src, 0, src.len())
            .into_iter()
            .map(|t| (cut(src, t.start, t.end), t.kind))
            .collect()
    }

    #[test]
    fn search_terms_reads_quoted_phrases_and_quoted_values() {
        assert_eq!(terms("\"a b\""), [("\"a b\"", TermKind::Quoted)]);
        assert_eq!(terms("'a b'"), [("'a b'", TermKind::Quoted)]);
        assert_eq!(
            terms("f=\"a b\" x"),
            [("f=\"a b\"", TermKind::Word), ("x", TermKind::Word)]
        );
        assert_eq!(
            terms("f='a b' x"),
            [("f='a b'", TermKind::Word), ("x", TermKind::Word)]
        );
    }

    /// `quote_closes` from `start` with a fresh memo over `..end`.
    fn closes(text: &[u8], start: usize, end: usize) -> bool {
        quote_closes(text, start, &mut NoClose::new(text, end))
    }

    #[test]
    fn quote_closes_finds_the_closing_quote_before_end() {
        assert!(closes(b"\"ab\"", 0, 4));
        // The closing quote lies past `end`.
        assert!(!closes(b"\"ab\"", 0, 3));
        // An escaped quote does not close; the escape skips exactly one byte.
        assert!(!closes(b"\"ab\\\"", 0, 5));
        assert!(closes(b"\"ab\\x\"", 0, 6));
        // A backslash takes a line feed too, as the lexer and Splunk read it (#5018).
        assert!(closes(b"\"a\\\n\" | x", 0, 9));
        // Single quotes are their own kind.
        assert!(closes(b"'ab'", 0, 4));
        assert!(!closes(b"'ab\"", 0, 4));
        // A start at or past the window's end has no close.
        assert!(!closes(b"\"ab\"", 3, 3));
    }

    #[test]
    fn search_terms_splits_words_phrases_macros_and_subsearches() {
        use TermKind::{Macro, Quoted, Word};
        type Case = (&'static str, usize, &'static [(&'static str, TermKind)]);
        let cases: &[Case] = &[
            ("a  b", 4, &[("a", Word), ("b", Word)]),
            ("[x y] z", 7, &[("z", Word)]),
            ("[xy] z", 6, &[("z", Word)]),
            ("] [a b] c", 9, &[("c", Word)]),
            ("[x y", 4, &[]),
            ("x [a \"b c\" d", 12, &[("x", Word)]),
            ("[a [b] c", 8, &[]),
            ("[a [b] c] d", 11, &[("d", Word)]),
            ("[a b] c [d e] f", 15, &[("c", Word), ("f", Word)]),
            ("[a \"x]\" b] c", 12, &[("c", Word)]),
            ("[a ' b", 6, &[]),
            ("[a `m` b] c", 11, &[("c", Word)]),
            ("] x", 3, &[("x", Word)]),
            ("(a,b|c)", 7, &[("a", Word), ("b", Word), ("c", Word)]),
            ("\"abc def", 8, &[("\"abc", Word), ("def", Word)]),
            ("x'y z", 5, &[("x", Word), ("'y", Word), ("z", Word)]),
            ("f=", 2, &[("f=", Word)]),
            ("f=\"a b", 6, &[("f=", Word), ("\"a", Word), ("b", Word)]),
            ("f=\"a\" b", 7, &[("f=\"a\"", Word), ("b", Word)]),
            ("f=\"a b\"", 5, &[("f=", Word), ("\"a", Word)]),
            ("a\"b c\"", 6, &[("a", Word), ("\"b c\"", Quoted)]),
            ("\"a\" \"b\"", 7, &[("\"a\"", Quoted), ("\"b\"", Quoted)]),
            ("\"a b\" c", 4, &[("\"a", Word), ("b", Word)]),
            ("`m` x", 5, &[("`m`", Macro), ("x", Word)]),
            ("a `m` b", 7, &[("a", Word), ("`m`", Macro), ("b", Word)]),
            ("`m", 2, &[("m", Word)]),
            ("abcdef", 3, &[("abc", Word)]),
            ("x [a] y", 5, &[("x", Word)]),
        ];
        for (src, end, want) in cases {
            let got: Vec<_> = search_terms(src, 0, *end)
                .into_iter()
                .map(|t| (cut(src, t.start, t.end), t.kind))
                .collect();
            assert_eq!(&got, want, "{src:?} up to {end}");
        }
    }

    #[test]
    fn quote_closes_remembers_the_unclosed_quotes_of_each_kind() {
        // An unclosed quote is remembered under its own kind: the starts its scan stepped over.
        let mut seen = NoClose::new(b"\"ab", 3);
        assert!(!quote_closes(b"\"ab", 0, &mut seen));
        assert_eq!(seen.misses(), [(0, 3), (0, 0)]);
        let mut seen = NoClose::new(b"'ab", 3);
        assert!(!quote_closes(b"'ab", 0, &mut seen));
        assert_eq!(seen.misses(), [(0, 0), (0, 3)]);
        // A string cut by a backslash that ends the text is remembered up to the backslash.
        let text = b"\"a\\";
        let mut seen = NoClose::new(text, text.len());
        assert!(!quote_closes(text, 0, &mut seen));
        assert_eq!(seen.misses()[0], (0, 2));
        // A quote of the kind in a remembered miss is answered from the memo (here a memo that
        // says so of a quote that closes: the answer is the memo's, so the scan was not run); the
        // other kind is not affected.
        let text = b"\"a \"b\" 'c'";
        let mut lying = NoClose::with_misses(text, text.len(), (0, 10), (0, 0));
        assert!(!quote_closes(text, 3, &mut lying));
        assert!(quote_closes(text, 7, &mut lying));
        // A quote at or past where it stopped, or before where it started, is scanned again.
        assert!(quote_closes(
            text,
            3,
            &mut NoClose::with_misses(text, text.len(), (0, 3), (0, 0))
        ));
        assert!(!quote_closes(
            text,
            3,
            &mut NoClose::with_misses(text, text.len(), (3, 4), (0, 0))
        ));
        assert!(quote_closes(
            text,
            3,
            &mut NoClose::with_misses(text, text.len(), (4, 10), (0, 0))
        ));
    }

    /// Runs `f` on the whole of `src` as a stage of a walk, which is where a closed subsearch's
    /// end is known (`closing_bracket`); outside a walk every `[` is scanned through.
    #[cfg(debug_assertions)]
    fn in_walk<T>(src: &str, f: impl Fn(usize, usize) -> T) -> T {
        let mut out = None;
        walk_pipelines(
            src,
            (0, src.len()),
            HiddenRule::Scan,
            Order::SubsearchesFirst,
            |_| (),
            |(), _, (start, end)| {
                if (start, end) == (0, src.len()) {
                    out = Some(f(start, end));
                }
            },
        );
        out.expect("the whole text is a stage")
    }

    /// A closed subsearch is jumped over, not scanned byte by byte; one that is not closed
    /// before `end` is scanned (debug builds count the scans).
    #[cfg(debug_assertions)]
    #[test]
    fn search_terms_jumps_over_a_closed_subsearch() {
        let run = |src: &str, cut_at: Option<usize>| {
            in_walk(src, |start, end| {
                let before = crate::scan::nested_scans();
                let terms: Vec<_> = search_terms(src, start, cut_at.unwrap_or(end))
                    .into_iter()
                    .map(|t| cut(src, t.start, t.end))
                    .collect();
                (terms.join(" "), crate::scan::nested_scans() - before)
            })
        };
        assert_eq!(run("a [xy] z", None), ("a z".to_string(), 0));
        assert_eq!(run("a [x y] z", None), ("a z".to_string(), 0));
        assert_eq!(run("a [x [y] z] b", None), ("a b".to_string(), 0));
        assert_eq!(run("] [a b] c", None), ("c".to_string(), 0));
        // The `]` lies at the cut: the subsearch is not closed before it.
        assert_eq!(run("a [xy] z", Some(5)), ("a".to_string(), 1));
        assert_eq!(run("a [xy] z", Some(6)), ("a".to_string(), 0));
    }
}
