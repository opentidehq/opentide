//! Sourcetypes a search reads, checked against the ones the workspace
//! declares as the `name` of its `system = "splunk"` log sources in
//! `visibility.toml` (#115, tiers 2 and 3 of #110; `visibility::1.0`).
//!
//! - `sourcetype=`, `sourcetype::` and `sourcetype IN (...)` in the base
//!   search (the text before the first pipe, or a `search` command that
//!   starts the query, and the same in each subsearch) and in a `tstats`
//!   `where` clause. A negated term (`NOT sourcetype=x`, `sourcetype!=x`) is
//!   not checked: excluding a dataset reads nothing from it.
//! - `index=`, `source=` and macros are not checked: `visibility.toml`
//!   declares sourcetypes only.
//!
//! A sourcetype is checked only when the workspace has at least one Splunk
//! log source; an undeclared one is `spl_dataset_not_declared`, a warning.
//! Fields of raw sourcetypes are never checked: the columns a log source
//! lists are offered in hover and completion ([`declared_fields`]) only.

use super::Catalog;
use super::scan::{
    HiddenRule, Order, base_search, command_word, end_of_brackets, skip_ws_and_comments,
    walk_pipelines,
};
use opentide_core::datasets::{DatasetKind, DeclaredColumn, DeclaredDatasets, current};
use opentide_core::platform::PlatformId;
use opentide_core::text::cut;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes};

const PLATFORM: &str = PlatformId::Splunk.as_str();

/// A sourcetype value a search reads, by its byte span.
struct Read {
    start: usize,
    end: usize,
}

impl Read {
    fn name<'s>(&self, source: &'s str) -> &'s str {
        cut(source, self.start, self.end)
    }

    fn covered_by(&self, source: &str, declared: &str) -> bool {
        DatasetKind::Sourcetypes.covers(declared, self.name(source))
    }
}

pub(crate) fn collect(
    source: &str,
    catalog: &Catalog,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let datasets = current();
    if source.is_empty() || !datasets.declares(PLATFORM) {
        return;
    }
    check(source, catalog, &datasets, lines, out);
}

fn check(
    source: &str,
    catalog: &Catalog,
    datasets: &DeclaredDatasets,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let declared = datasets.names(PLATFORM);
    if declared.is_empty() {
        return;
    }
    let mut reads = Vec::new();
    walk(source, 0, source.len(), catalog, &mut reads);
    for read in reads {
        if declared.iter().any(|d| read.covered_by(source, d)) {
            continue;
        }
        let name = read.name(source);
        out.push(
            Diagnostic::warning(
                codes::SPL_DATASET_NOT_DECLARED,
                format!(
                    "sourcetype `{name}` is not declared: no Splunk log source in visibility.toml names it"
                ),
                lines.range(ByteSpan::new(read.start, read.end.max(read.start + 1))),
            )
            .with_undeclared(PlatformId::Splunk, name),
        );
    }
}

/// The columns `visibility.toml` lists for the sourcetypes `source` reads,
/// with the log source each comes from; every declared Splunk column when
/// the search names no sourcetype. The first declaration of a name
/// (ignoring case) wins.
pub(crate) fn declared_fields(source: &str, catalog: &Catalog) -> Vec<(String, DeclaredColumn)> {
    let datasets = current();
    let mut sources = datasets.sources_with_columns(PLATFORM).peekable();
    if sources.peek().is_none() {
        return Vec::new();
    }
    let mut reads = Vec::new();
    walk(source, 0, source.len(), catalog, &mut reads);
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    // An exact sourcetype's columns win over a pattern's.
    let mut sources: Vec<_> = sources.collect();
    sources.sort_by_key(|s| s.name.contains('*'));
    for declared in sources {
        if !reads.is_empty() && !reads.iter().any(|r| r.covered_by(source, &declared.name)) {
            continue;
        }
        for column in &declared.columns {
            if seen.insert(column.name.to_ascii_lowercase()) {
                out.push((declared.name.clone(), column.clone()));
            }
        }
    }
    out
}

/// Whether any Splunk log source of `visibility.toml` declares a column
/// `name` (a declared field always wins over a near-miss check).
pub(crate) fn declares_column(name: &str) -> bool {
    current()
        .sources_with_columns(PLATFORM)
        .any(|s| s.columns.iter().any(|c| c.name.eq_ignore_ascii_case(name)))
}

fn walk(source: &str, start: usize, end: usize, catalog: &Catalog, out: &mut Vec<Read>) {
    walk_pipelines(
        source,
        (start, end),
        HiddenRule::Scan,
        Order::SubsearchesFirst,
        // The stage that reads the index, as the wildcard lints see it (perf.rs).
        |segments| base_search(source, segments, catalog),
        |base, _, (seg_start, seg_end)| {
            // The base search, and a `tstats` `where` clause.
            if *base == Some((seg_start, seg_end))
                || command_word(source, seg_start, seg_end)
                    .0
                    .eq_ignore_ascii_case("tstats")
            {
                scan_terms(source, seg_start, seg_end, out);
            }
        },
    );
}

/// Walks search terms, tracking `NOT`, and collects sourcetype values.
fn scan_terms(source: &str, start: usize, end: usize, out: &mut Vec<Read>) {
    let bytes = source.as_bytes();
    let mut i = start;
    let mut negate_next = false;
    let mut groups: Vec<bool> = Vec::new();
    while i < end {
        let negated = negate_next || groups.last().copied().unwrap_or(false);
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = crate::hidden::comment_end_at(source, i, end) {
            i = next;
            continue;
        }
        match b {
            b'[' => {
                i = end_of_brackets(source, i, end);
                negate_next = false;
                continue;
            }
            b'(' => {
                groups.push(negated);
                negate_next = false;
                i += 1;
                continue;
            }
            b')' => {
                groups.pop();
                negate_next = false;
                i += 1;
                continue;
            }
            b'`' => {
                // A macro, or a stray backtick (the lexer reads no macro there): skipped.
                i = crate::hidden::macro_end_at(source, i, end).unwrap_or(i + 1);
                negate_next = false;
                continue;
            }
            b'"' | b'\'' => {
                i = crate::hidden::quote_end_at(source, i, end);
                negate_next = false;
                continue;
            }
            _ => {}
        }
        let word_start = i;
        while i < end && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        if word_start == i {
            // Punctuation or a term that does not start with a name.
            i = end_of_term(source, i + 1, end);
            negate_next = false;
            continue;
        }
        let word = cut(source, word_start, i);
        if word.eq_ignore_ascii_case("not") && i < end && !is_term_char(bytes[i]) {
            negate_next = true;
            continue;
        }
        if !word.eq_ignore_ascii_case("sourcetype") {
            i = end_of_term(source, i, end);
            negate_next = false;
            continue;
        }
        let (values, next) = term_values(source, i, end);
        i = next;
        if let Some((values, operator_negates)) = values
            && !negated
            && !operator_negates
        {
            for (value_start, value_end) in values {
                read_name(source, value_start, value_end, out);
            }
        }
        negate_next = false;
    }
}

fn is_term_char(b: u8) -> bool {
    !(b.is_ascii_whitespace() || matches!(b, b'(' | b')'))
}

fn end_of_term(source: &str, mut i: usize, end: usize) -> usize {
    let bytes = source.as_bytes();
    while i < end {
        match bytes[i] {
            b'"' | b'\'' => i = crate::hidden::quote_end_at(source, i, end),
            b if b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b'[' | b'`') => break,
            _ => i += 1,
        }
    }
    i
}

/// The values after `index`: `=v`, `::v`, `!=v` (negated), ` IN (a, b)`.
#[expect(
    clippy::type_complexity,
    reason = "a private parse result: the value spans and whether they are negated, then the index after them"
)]
fn term_values(source: &str, i: usize, end: usize) -> (Option<(Vec<(usize, usize)>, bool)>, usize) {
    let bytes = source.as_bytes();
    // Blanks (any white space, a line break included: Splunk reads `sourcetype\n=x` as
    // `sourcetype=x`) and comments (trivia) between the field and its operator.
    let mut j = i;
    loop {
        while j < end && bytes[j].is_ascii_whitespace() {
            j += 1;
        }
        match crate::hidden::comment_end_at(source, j, end) {
            Some(next) => j = next,
            None => break,
        }
    }
    if j + 1 < end && bytes[j] == b'!' && bytes[j + 1] == b'=' {
        let (_, next) = value(source, skip_ws_and_comments(source, j + 2, end), end);
        return (Some((Vec::new(), true)), next);
    }
    if j + 1 < end && bytes[j] == b':' && bytes[j + 1] == b':' {
        let (v, next) = value(source, j + 2, end);
        return (Some((v.into_iter().collect(), false)), next);
    }
    if j < end && bytes[j] == b'=' {
        if bytes.get(j + 1) == Some(&b'=') {
            return (None, j + 2);
        }
        let (v, next) = value(source, skip_ws_and_comments(source, j + 1, end), end);
        return (Some((v.into_iter().collect(), false)), next);
    }
    if j + 2 <= end && bytes[j..j + 2].eq_ignore_ascii_case(b"in") {
        let mut k = skip_ws_and_comments(source, j + 2, end);
        if k < end && bytes[k] == b'(' {
            k += 1;
            let mut values = Vec::new();
            while k < end && bytes[k] != b')' {
                k = skip_ws_and_comments(source, k, end);
                if k < end && bytes[k] == b',' {
                    k += 1;
                    continue;
                }
                let (v, next) = value(source, k, end);
                values.extend(v);
                if next == k {
                    k += 1;
                } else {
                    k = next;
                }
            }
            return (Some((values, false)), (k + 1).min(end));
        }
    }
    (None, end_of_term(source, i, end))
}

/// One value: quoted (the span inside the quotes) or bare.
fn value(source: &str, i: usize, end: usize) -> (Option<(usize, usize)>, usize) {
    let bytes = source.as_bytes();
    if i >= end {
        return (None, i);
    }
    if bytes[i] == b'"' || bytes[i] == b'\'' {
        let close = crate::hidden::quote_end_at(source, i, end);
        let inner_end = if close > i + 1 && bytes[close - 1] == bytes[i] {
            close - 1
        } else {
            close
        };
        return (Some((i + 1, inner_end)), close);
    }
    let mut j = i;
    while j < end && !(bytes[j].is_ascii_whitespace() || matches!(bytes[j], b'(' | b')' | b',')) {
        j += 1;
    }
    if j == i { (None, i) } else { (Some((i, j)), j) }
}

fn read_name(source: &str, start: usize, end: usize, out: &mut Vec<Read>) {
    let name = cut(source, start, end);
    // Dashboard tokens (`$st$`) and empty values are not names.
    if name.trim().is_empty() || name.contains('$') {
        return;
    }
    out.push(Read { start, end });
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::Severity;

    fn declared() -> DeclaredDatasets {
        DeclaredDatasets::from_names([(
            "splunk",
            &["WinEventLog:Security", "XmlWinEventLog:*"][..],
        )])
    }

    /// The names warned about, in order.
    fn undeclared(src: &str, datasets: &DeclaredDatasets) -> Vec<String> {
        let mut out = Vec::new();
        check(
            src,
            Catalog::cached(),
            datasets,
            &opentide_core::LineIndex::new(src),
            &mut out,
        );
        for d in &out {
            assert_eq!(d.code, codes::SPL_DATASET_NOT_DECLARED);
            assert_eq!(d.severity, Severity::Warning);
        }
        out.iter()
            .map(|d| {
                let r = d.range;
                assert_eq!(r.start.line, r.end.line);
                let line = src.lines().nth(r.start.line as usize).unwrap();
                line.get(r.start.character as usize..r.end.character as usize)
                    .unwrap()
                    .to_string()
            })
            .collect()
    }

    /// The finding carries the name itself, also one that holds the backtick
    /// its message puts around names.
    #[test]
    fn the_finding_carries_the_dataset_to_declare() {
        let src = "index=main sourcetype=\"odd`name\"";
        let mut out = Vec::new();
        check(
            src,
            Catalog::cached(),
            &declared(),
            &opentide_core::LineIndex::new(src),
            &mut out,
        );
        let carried: Vec<_> = out.iter().map(|d| d.undeclared.clone()).collect();
        assert_eq!(
            carried,
            [Some(opentide_core::datasets::UndeclaredDataset {
                platform: opentide_core::platform::PlatformId::Splunk,
                name: "odd`name".to_string(),
            })]
        );
    }

    #[test]
    fn declared_sourcetypes_pass_and_undeclared_ones_warn() {
        let d = declared();
        assert!(undeclared("sourcetype=wineventlog:security EventCode=4688", &d).is_empty());
        assert!(undeclared("sourcetype=\"XmlWinEventLog:Security\"", &d).is_empty());
        assert!(undeclared("sourcetype=WinEventLog:* | stats count", &d).is_empty());
        assert_eq!(
            undeclared("index=main sourcetype=syslog | stats count", &d),
            ["syslog"]
        );
        assert_eq!(undeclared("search sourcetype::syslog", &d), ["syslog"]);
        assert_eq!(
            undeclared(
                "sourcetype IN (WinEventLog:Security, \"syslog\", pan:traffic)",
                &d
            ),
            ["syslog", "pan:traffic"]
        );
        // tstats reads sourcetypes in its where clause.
        assert_eq!(
            undeclared("| tstats count where sourcetype=syslog by host", &d),
            ["syslog"]
        );
        // A leading `| search` is the base search.
        assert_eq!(undeclared("| search sourcetype=syslog", &d), ["syslog"]);
        // Each subsearch has its own base search.
        assert_eq!(
            undeclared(
                "sourcetype=WinEventLog:Security [search sourcetype=other | fields user] | stats count",
                &d
            ),
            ["other"]
        );
    }

    #[test]
    fn negated_later_and_other_terms_are_not_checked() {
        let d = declared();
        for src in [
            "sourcetype=WinEventLog:Security NOT sourcetype=syslog",
            "sourcetype=WinEventLog:Security sourcetype!=syslog",
            "sourcetype=WinEventLog:Security NOT (sourcetype=syslog OR index=x)",
            "sourcetype=WinEventLog:Security | search sourcetype=syslog",
            "sourcetype=WinEventLog:Security | where sourcetype=\"syslog\"",
            "sourcetype=$st$",
            // Indexes, sources and macros are not declarable.
            "index=main source=WinEventLog:Security `sysmon` | `drop_dm_object_name(P)`",
            "`wineventlog_security` ```a `sourcetype=x` comment```",
            // A three-byte character right after `sourcetype` is not `IN`.
            "sourcetype=WinEventLog:Security sourcetype€",
        ] {
            assert!(
                undeclared(src, &d).is_empty(),
                "{src}: {:?}",
                undeclared(src, &d)
            );
        }
    }

    #[test]
    fn opt_in_per_platform() {
        let other_platform = DeclaredDatasets::from_names([("sentinel", &["SigninLogs"][..])]);
        assert!(undeclared("sourcetype=syslog", &other_platform).is_empty());
    }

    /// The spans `scan_terms` reads as sourcetype values in `src`.
    fn scanned(src: &str) -> Vec<&str> {
        let mut out = Vec::new();
        scan_terms(src, 0, src.len(), &mut out);
        out.iter().map(|r| cut(src, r.start, r.end)).collect()
    }

    #[test]
    fn a_stray_backtick_is_skipped_not_looped_on() {
        assert_eq!(scanned("` sourcetype=a"), ["a"]);
        assert_eq!(scanned("`"), Vec::<&str>::new());
    }

    #[test]
    fn a_macro_hides_the_sourcetype_inside_it() {
        assert_eq!(scanned("`m(sourcetype=bad)` sourcetype=good"), ["good"]);
    }

    #[test]
    fn a_quoted_term_hides_the_sourcetype_inside_it() {
        assert_eq!(scanned("\"x sourcetype=bad\" sourcetype=good"), ["good"]);
        assert_eq!(scanned("'x sourcetype=bad' sourcetype=good"), ["good"]);
    }

    #[test]
    fn a_quoted_value_of_another_field_hides_the_sourcetype_inside_it() {
        assert_eq!(scanned("f=\"x sourcetype=bad\" sourcetype=good"), ["good"]);
        assert_eq!(scanned("f='x sourcetype=bad' sourcetype=good"), ["good"]);
    }

    #[test]
    fn term_values_reads_each_operator_exactly() {
        let tv = |s: &str| term_values(s, 10, s.len());
        assert_eq!(tv("sourcetype!=a"), (Some((vec![], true)), 13));
        assert_eq!(tv("sourcetype::a"), (Some((vec![(12, 13)], false)), 13));
        assert_eq!(tv("sourcetype=abc"), (Some((vec![(11, 14)], false)), 14));
        assert_eq!(tv("sourcetype==abc"), (None, 12));
        assert_eq!(tv("sourcetype IN x"), (None, 10));
        assert_eq!(
            tv("sourcetype in (a, b)"),
            (Some((vec![(15, 16), (18, 19)], false)), 20)
        );
        assert_eq!(tv("sourcetype IN (a)"), (Some((vec![(15, 16)], false)), 17));
    }

    #[test]
    fn term_values_never_reads_past_the_end() {
        // The text ends in the middle of every operator; indexing past it would panic.
        for s in [
            "sourcetype!",
            "sourcetype:",
            "sourcetype=",
            "sourcetype IN",
            "sourcetype IN ",
            "sourcetype IN (",
            "sourcetype IN (a",
            "sourcetype IN (a,",
            "sourcetype IN (a, ",
        ] {
            let _ = term_values(s, 10, s.len());
        }
        // A segment that ends inside the operator does not see the rest of the text.
        assert_eq!(term_values("sourcetype!=a", 10, 11), (None, 11));
        assert_eq!(term_values("sourcetype::a", 10, 11), (None, 11));
        assert_eq!(
            term_values("sourcetype IN (a,b,c)", 10, 17),
            (Some((vec![(15, 16)], false)), 17)
        );
    }

    #[test]
    fn negation_follows_groups_and_the_not_keyword() {
        assert_eq!(
            scanned("NOT (sourcetype=a OR sourcetype=b) sourcetype=c"),
            ["c"]
        );
        assert_eq!(scanned("NOT (x=1) sourcetype=b"), ["b"]);
        assert_eq!(scanned("(sourcetype=a) sourcetype=b"), ["a", "b"]);
        assert_eq!(scanned("NOT sourcetype=a sourcetype=b"), ["b"]);
        // `NOT` at the end of the text, with nothing after it, reads nothing past it.
        assert_eq!(scanned("sourcetype=a NOT"), ["a"]);
        assert_eq!(scanned("not"), Vec::<&str>::new());
    }

    #[test]
    fn a_term_that_starts_with_punctuation_is_skipped_whole() {
        assert_eq!(scanned("=x sourcetype=a"), ["a"]);
        assert_eq!(scanned("a -b sourcetype=a"), ["a"]);
        assert_eq!(scanned("-\"x sourcetype=bad\" sourcetype=good"), ["good"]);
    }

    #[test]
    fn term_values_edges() {
        let tv = |s: &str| term_values(s, 10, s.len());
        assert_eq!(tv("sourcetype!= a"), (Some((vec![], true)), 14));
        assert_eq!(tv("sourcetype!x"), (None, 12));
        assert_eq!(tv("sourcetype:abc"), (None, 14));
        assert_eq!(tv("sourcetype IN(a)"), (Some((vec![(14, 15)], false)), 16));
        assert_eq!(
            tv("sourcetype IN ((a))"),
            (Some((vec![(16, 17)], false)), 18)
        );
        for s in ["sourcetype", "sourcetype ", "sourcetype  \n"] {
            assert_eq!(tv(s), (None, 10), "{s:?}");
        }
    }
}
