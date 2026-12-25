//! What the KQL backtesters share (Sentinel's Log Analytics queries and
//! Microsoft Defender's advanced hunting): how a rule's text is wrapped to read
//! its rows or count its bins over a span, how a span is cut into chunks, and
//! how an answer's first table is read.
//!
//! # What a query is
//!
//! The rule's text, then the clock and the span:
//!
//! ```text
//! <rule text>
//! | extend opentide_at = <clock>
//! | where opentide_at >= datetime(<from>) and opentide_at < datetime(<to>)
//! | project opentide_at, ['<column>'], ...      // the alert model's columns
//! ```
//!
//! and, for bins, `| summarize opentide_count = count() by opentide_bin =
//! bin(opentide_at, <every>), ['<column>'], ...` in place of the `project`.
//! Names are always bracket-quoted ([`ident`]).
//!
//! **Ingest clock.** The column and the filter go right after the rule's source,
//! before its operators, because `ingestion_time()` is the record's own and an
//! operator that rebuilds the row (`project`, `summarize`) does not keep it:
//! after one, every row would be dropped with no error. The place is read off
//! the syntax tree (`opentide_kql::inspect::syntax_tree`), never found by
//! scanning the text: a text that does not parse, or holds no query, has no
//! place, and nothing is sent.
//!
//! # What an answer is
//!
//! A [`Table`]: columns by name, rows by position. Rows are read by the
//! column's name, never by its position, and a count is read from its count
//! column ([`count_of`]), never summed over every integer cell.

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::Clock;

use super::{Bin, BinsRequest, Observation, RowsRequest};
use crate::connector::TimeWindow;
use crate::sentinel::serialize_iso;

/// The column the row's time is read into.
pub const AT: &str = "opentide_at";
/// The column a bin's start is read into.
pub const BIN: &str = "opentide_bin";
/// The column a bin's count is read into.
pub const COUNT: &str = "opentide_count";
/// The columns a count query may name its count: ours, then KQL's own
/// (`summarize count()` and `| count`).
const COUNT_COLUMNS: [&str; 3] = [COUNT, "count_", "Count"];

/// How far before a span an event's own time may lie for it to have been
/// ingested inside it: a platform's time filter is on the event's own time, so
/// an ingest-time span is read that much earlier. An event ingested later than
/// this after its own time is missing: a lower bound the planner notes.
pub const INGEST_LAG: Duration = Duration::from_hours(24);

/// A name as KQL reads it: always `['...']` with `\` and `'` escaped, so that
/// a keyword (`by`, `on`, `type`) or a name in any script is as safe as any
/// other. The column in the answer is named by the plain name.
pub fn ident(name: &str) -> String {
    let escaped = name.replace('\\', "\\\\").replace('\'', "\\'");
    format!("['{escaped}']")
}

/// A duration as a KQL timespan: whole seconds as `<n>s`, else milliseconds.
pub fn timespan(length: Duration) -> String {
    if length.subsec_millis() == 0 && length.subsec_nanos() == 0 {
        format!("{}s", length.as_secs())
    } else {
        format!("{}ms", length.as_millis())
    }
}

/// The rule's `text` without its trailing space and semicolons, ready for a
/// pipe.
pub fn open(text: &str) -> &str {
    text.trim().trim_end_matches(';').trim_end()
}

/// The clock's expression: `event` (the table's own time column) or the
/// record's ingestion time.
fn clock_expr(clock: Clock, event: &str) -> String {
    match clock {
        Clock::Event => event.to_owned(),
        Clock::Ingest => "ingestion_time()".to_owned(),
    }
}

/// Where the source of the rule's query ends, read off the syntax tree of
/// `text` (`opentide_kql::inspect::syntax_tree`): the end of the source of the
/// last query statement, so the first top-level `|` of that statement follows
/// it. `None` when the text does not parse or holds no query: no insertion
/// point is guessed.
pub fn source_end(text: &str) -> Option<usize> {
    let root = opentide_kql::inspect::syntax_tree(text)?;
    let query = root
        .children()
        .filter(|node| node.kind() == opentide_kql::SyntaxKind::QUERY)
        .last()?;
    let expression = query
        .children()
        .find(|node| node.kind() == opentide_kql::SyntaxKind::TABULAR_EXPRESSION)?;
    let source = expression
        .children()
        .find(|node| node.kind() == opentide_kql::SyntaxKind::TABULAR_SOURCE)?;
    Some(usize::from(source.text_range().end()))
}

/// `text` read on `clock` over `span`: every record whose time is in
/// `[span.start, span.end)`, as `opentide_at`. `event` is the table's own time
/// column (the event clock).
///
/// On the event clock the column is added after the rule's own operators. On
/// the ingest clock it is added right after the rule's source, before any of
/// them (see the module docs). A rule that then projects `opentide_at` away is
/// refused by the tenant, loudly. `None` when the ingest clock cannot be placed
/// in a text that does not parse.
pub fn read(text: &str, event: &str, clock: Clock, span: TimeWindow) -> Option<String> {
    let text = open(text);
    let filter = format!(
        "| extend {AT} = {}\n| where {AT} >= datetime({}) and {AT} < datetime({})",
        clock_expr(clock, event),
        serialize_iso(span.start),
        serialize_iso(span.end),
    );
    match clock {
        Clock::Event => Some(format!("{text}\n{filter}")),
        Clock::Ingest => {
            let (head, tail) = text.split_at_checked(source_end(text)?)?;
            let (head, tail) = (head.trim_end(), tail.trim());
            Some(if tail.is_empty() {
                format!("{head}\n{filter}")
            } else {
                format!("{head}\n{filter}\n{tail}")
            })
        }
    }
}

/// The row query for `request`'s text on `clock` over `span`, the event clock
/// being the column `event`; `None` when the ingest clock cannot be placed in
/// the text.
pub fn rows_text(
    request: &RowsRequest,
    event: &str,
    clock: Clock,
    span: TimeWindow,
) -> Option<String> {
    let mut text = read(&request.text, event, clock, span)?;
    text.push_str(&format!("\n| project {AT}"));
    for column in &request.columns {
        text.push_str(", ");
        text.push_str(&ident(column));
    }
    Some(text)
}

/// The count query for `request`'s text on `clock` over `span`; `None` as
/// [`rows_text`].
pub fn bins_text(
    request: &BinsRequest,
    event: &str,
    clock: Clock,
    span: TimeWindow,
) -> Option<String> {
    let mut text = read(&request.text, event, clock, span)?;
    text.push_str(&format!(
        "\n| summarize {COUNT} = count() by {BIN} = bin({AT}, {})",
        timespan(request.bin)
    ));
    for column in &request.columns {
        text.push_str(", ");
        text.push_str(&ident(column));
    }
    Some(text)
}

/// The span a query for `span` on `clock` sends as the API's own time filter:
/// the span, and for an ingest clock [`INGEST_LAG`] before it.
pub fn api_span(clock: Clock, span: TimeWindow) -> TimeWindow {
    match clock {
        Clock::Event => span,
        Clock::Ingest => TimeWindow {
            start: span
                .start
                .checked_sub(jiff::SignedDuration::try_from(INGEST_LAG).unwrap_or_default())
                .unwrap_or(span.start),
            end: span.end,
        },
    }
}

/// `span` cut at the multiples of `length` since the epoch: the parts, in
/// order, each inside it. A `length` of zero is one part; a span that is empty
/// is one part too (the query answers nothing).
pub fn chunks(span: TimeWindow, length: Duration) -> Vec<TimeWindow> {
    let step = i128::from(i64::try_from(length.as_secs()).unwrap_or(i64::MAX)) * 1_000_000_000;
    let start = span.start.as_nanosecond();
    let end = span.end.as_nanosecond();
    if step == 0 || end <= start {
        return vec![span];
    }
    let mut parts = Vec::new();
    let mut from = start;
    while from < end {
        let next = (from.div_euclid(step) + 1) * step;
        let to = next.min(end);
        let (Ok(a), Ok(b)) = (
            Timestamp::from_nanosecond(from),
            Timestamp::from_nanosecond(to),
        ) else {
            break;
        };
        parts.push(TimeWindow { start: a, end: b });
        from = to;
    }
    parts
}

/// The length of one chunk of a request: its hint, else `longest`, rounded
/// down to a multiple of `unit` (one bin; zero for none) and never below it.
pub fn chunk_length(hint: Option<Duration>, unit: Duration, longest: Duration) -> Duration {
    let length = hint.unwrap_or(longest).min(longest);
    let unit_secs = unit.as_secs();
    if unit_secs == 0 {
        return length;
    }
    let whole = length.as_secs() / unit_secs * unit_secs;
    Duration::from_secs(whole.max(unit_secs))
}

/// An answer's cell that is not what the request needs: the caller says it in
/// its own platform's words (fixed text).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unreadable;

/// The first table of an answer: its columns and rows.
#[derive(Debug, Default)]
pub struct Table {
    /// The columns' names.
    pub columns: Vec<String>,
    /// The rows, a cell for each column.
    pub rows: Vec<Vec<Json>>,
}

impl Table {
    /// The position of the column `name`.
    pub fn column(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|column| column == name)
    }

    /// The rows as observations: the time of `opentide_at` and the cells of
    /// `columns`, each by its name.
    ///
    /// # Errors
    ///
    /// [`Unreadable`] for a row with no readable time.
    pub fn observations(&self, columns: &[String]) -> Result<Vec<Observation>, Unreadable> {
        let at = self.column(AT);
        let group: Vec<Option<usize>> = columns.iter().map(|name| self.column(name)).collect();
        self.rows
            .iter()
            .map(|row| {
                let when = cell_time(at.and_then(|index| row.get(index))).ok_or(Unreadable)?;
                Ok(Observation::new(when).with_group(
                    group
                        .iter()
                        .map(|index| cell_text(index.and_then(|index| row.get(index)))),
                ))
            })
            .collect()
    }

    /// The rows as bins: the start of `opentide_bin`, the count of
    /// `opentide_count` and the cells of `columns`, each by its name.
    ///
    /// # Errors
    ///
    /// [`Unreadable`] for a row with no readable start, or whose count is not
    /// a whole number of at least zero.
    pub fn bins(&self, columns: &[String]) -> Result<Vec<Bin>, Unreadable> {
        let start = self.column(BIN);
        let count = self.column(COUNT);
        let group: Vec<Option<usize>> = columns.iter().map(|name| self.column(name)).collect();
        self.rows
            .iter()
            .map(|row| {
                let at = cell_time(start.and_then(|index| row.get(index))).ok_or(Unreadable)?;
                let count = count
                    .and_then(|index| row.get(index))
                    .and_then(Json::as_u64)
                    .ok_or(Unreadable)?;
                Ok(Bin {
                    start: at,
                    count,
                    group: group
                        .iter()
                        .map(|index| cell_text(index.and_then(|index| row.get(index))))
                        .collect(),
                })
            })
            .collect()
    }
}

/// A cell as text: a string as it is, `null` as nothing, any other value as
/// JSON.
pub fn cell_text(cell: Option<&Json>) -> String {
    match cell {
        None | Some(Json::Null) => String::new(),
        Some(Json::Str(text)) => text.clone(),
        Some(other) => Json::to_text(other),
    }
}

/// A cell as an instant.
pub fn cell_time(cell: Option<&Json>) -> Option<Timestamp> {
    cell?.as_str()?.parse().ok()
}

/// The events of a count answer: the sum of its count column, one number or
/// one per source. The column is [`COUNT`], else KQL's own (`count_`,
/// `Count`), else the only column there is; a group column of integers is
/// never added in.
///
/// # Errors
///
/// [`Unreadable`] for an answer with no such column, or a cell that is not a
/// count.
pub fn count_of(table: &Table) -> Result<u64, Unreadable> {
    let column = COUNT_COLUMNS
        .iter()
        .find_map(|name| table.column(name))
        .or_else(|| (table.columns.len() == 1).then_some(0))
        .ok_or(Unreadable)?;
    table.rows.iter().try_fold(0_u64, |sum, row| {
        let count = row.get(column).and_then(Json::as_u64).ok_or(Unreadable)?;
        Ok(sum.saturating_add(count))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn window(from: &str, to: &str) -> TimeWindow {
        TimeWindow {
            start: at(from),
            end: at(to),
        }
    }

    #[test]
    fn a_name_is_always_bracket_quoted() {
        assert_eq!(ident("Account"), "['Account']");
        assert_eq!(ident("by"), "['by']");
        assert_eq!(ident("type"), "['type']");
        assert_eq!(ident("on"), "['on']");
        assert_eq!(ident(""), "['']");
        assert_eq!(ident("Événements"), "['Événements']");
        assert_eq!(ident("it's"), "['it\\'s']");
        assert_eq!(ident("a\\b"), "['a\\\\b']");
    }

    #[test]
    fn a_timespan_is_whole_seconds_or_milliseconds() {
        assert_eq!(timespan(Duration::from_secs(300)), "300s");
        assert_eq!(timespan(Duration::from_secs(1)), "1s");
        assert_eq!(timespan(Duration::from_millis(1500)), "1500ms");
        assert_eq!(timespan(Duration::from_nanos(1_000_000_001)), "1000ms");
    }

    #[test]
    fn a_span_is_cut_at_multiples_of_the_chunk() {
        let day = Duration::from_hours(24);
        let parts = chunks(window("2026-12-01T10:00:00Z", "2026-12-03T10:00:00Z"), day);
        assert_eq!(
            parts,
            [
                window("2026-12-01T10:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-03T00:00:00Z"),
                window("2026-12-03T00:00:00Z", "2026-12-03T10:00:00Z"),
            ]
        );
    }

    #[test]
    fn a_span_that_ends_on_an_edge_has_no_empty_part() {
        let day = Duration::from_hours(24);
        assert_eq!(
            chunks(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"), day),
            [window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")]
        );
        // one second over an edge is a part of one second
        assert_eq!(
            chunks(window("2026-12-01T00:00:00Z", "2026-12-02T00:00:01Z"), day),
            [
                window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-02T00:00:01Z"),
            ]
        );
    }

    #[test]
    fn a_zero_chunk_or_an_empty_span_is_one_part() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T11:00:00Z");
        assert_eq!(chunks(span, Duration::ZERO), [span]);
        let empty = window("2026-12-01T10:00:00Z", "2026-12-01T10:00:00Z");
        assert_eq!(chunks(empty, Duration::from_hours(1)), [empty]);
        let backwards = window("2026-12-01T11:00:00Z", "2026-12-01T10:00:00Z");
        assert_eq!(chunks(backwards, Duration::from_hours(1)), [backwards]);
    }

    #[test]
    fn a_chunk_is_a_whole_number_of_bins_and_at_least_one() {
        let bin = Duration::from_mins(5);
        let month = Duration::from_hours(24 * 30);
        assert_eq!(
            chunk_length(Some(Duration::from_mins(7)), bin, month),
            Duration::from_mins(5)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(10)), bin, month),
            Duration::from_mins(10)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(4)), bin, month),
            Duration::from_mins(5)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(7)), Duration::ZERO, month),
            Duration::from_mins(7)
        );
        assert_eq!(chunk_length(None, Duration::ZERO, month), month);
        assert_eq!(
            chunk_length(Some(Duration::from_hours(24 * 90)), Duration::ZERO, month),
            month
        );
        assert_eq!(
            chunk_length(None, Duration::from_hours(7), month),
            Duration::from_hours(24 * 30 / 7 * 7)
        );
        // the platform's own longest wins over a longer hint
        assert_eq!(
            chunk_length(
                Some(Duration::from_hours(48)),
                Duration::ZERO,
                Duration::from_hours(24)
            ),
            Duration::from_hours(24)
        );
    }

    #[test]
    fn an_ingest_clock_reads_a_day_earlier_and_an_event_clock_the_span() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(api_span(Clock::Event, span), span);
        assert_eq!(
            api_span(Clock::Ingest, span),
            window("2026-11-30T10:00:00Z", "2026-12-01T10:01:00Z")
        );
    }

    fn counted(columns: &[&str], rows: Vec<Vec<Json>>) -> Table {
        Table {
            columns: columns.iter().map(|name| (*name).to_owned()).collect(),
            rows,
        }
    }

    #[test]
    fn a_count_is_the_count_column_by_name_never_an_integer_group_column() {
        // `EventID` is an integer too: only `count_` is summed
        let t = counted(
            &["EventID", "count_"],
            vec![
                vec![Json::Int(4625), Json::Int(7)],
                vec![Json::Int(4624), Json::Int(3)],
            ],
        );
        assert_eq!(count_of(&t), Ok(10));
        // our alias wins over KQL's
        let both = counted(
            &["count_", "opentide_count"],
            vec![vec![Json::Int(100), Json::Int(2)]],
        );
        assert_eq!(count_of(&both), Ok(2));
        let capital = counted(&["Count"], vec![vec![Json::Int(5)]]);
        assert_eq!(count_of(&capital), Ok(5));
    }

    #[test]
    fn the_only_column_is_the_count_whatever_it_is_called() {
        let t = counted(&["Events"], vec![vec![Json::Int(2)], vec![Json::UInt(3)]]);
        assert_eq!(count_of(&t), Ok(5));
        assert_eq!(count_of(&counted(&["Events"], Vec::new())), Ok(0));
    }

    #[test]
    fn a_count_that_cannot_be_read_is_refused_not_guessed() {
        // two columns, none of them a count column
        let two = counted(&["a", "b"], vec![vec![Json::Int(1), Json::Int(2)]]);
        assert_eq!(count_of(&two), Err(Unreadable));
        // no column at all
        assert_eq!(count_of(&counted(&[], Vec::new())), Err(Unreadable));
        // a count that is a string, a float, negative or missing
        for cell in [
            Json::Str("7".into()),
            Json::Float(9.5),
            Json::Int(-4),
            Json::Null,
        ] {
            let t = counted(&["count_"], vec![vec![cell.clone()]]);
            assert_eq!(count_of(&t), Err(Unreadable), "{cell:?}");
        }
        let short = counted(&["a", "count_"], vec![vec![Json::Int(1)]]);
        assert_eq!(count_of(&short), Err(Unreadable));
    }

    #[test]
    fn a_count_saturates_instead_of_wrapping() {
        let t = counted(
            &["count_"],
            vec![vec![Json::UInt(u64::MAX)], vec![Json::Int(1)]],
        );
        assert_eq!(count_of(&t), Ok(u64::MAX));
    }

    #[test]
    fn a_cell_is_text_null_is_empty_and_a_number_is_json() {
        assert_eq!(cell_text(None), "");
        assert_eq!(cell_text(Some(&Json::Null)), "");
        assert_eq!(cell_text(Some(&Json::Str("é".into()))), "é");
        assert_eq!(cell_text(Some(&Json::Int(42))), "42");
        assert_eq!(cell_text(Some(&Json::Bool(true))), "true");
    }

    #[test]
    fn a_time_cell_is_an_instant_or_nothing() {
        assert_eq!(
            cell_time(Some(&Json::Str("2026-12-01T10:00:00Z".into()))),
            Some(at("2026-12-01T10:00:00Z"))
        );
        assert_eq!(cell_time(Some(&Json::Str("yesterday".into()))), None);
        assert_eq!(cell_time(Some(&Json::Int(5))), None);
        assert_eq!(cell_time(None), None);
    }

    #[test]
    fn observations_and_bins_read_by_column_name_not_position() {
        let t = Table {
            columns: vec!["b".into(), AT.into(), "a".into(), BIN.into(), COUNT.into()],
            rows: vec![vec![
                Json::Str("B".into()),
                Json::Str("2026-12-01T10:00:00Z".into()),
                Json::Str("A".into()),
                Json::Str("2026-12-01T10:05:00Z".into()),
                Json::Int(3),
            ]],
        };
        let group = ["a".to_owned(), "b".to_owned(), "missing".to_owned()];
        let observed = t.observations(&group).unwrap();
        assert_eq!(observed.len(), 1);
        assert_eq!(observed[0].at, at("2026-12-01T10:00:00Z"));
        assert_eq!(observed[0].group, ["A", "B", ""]);
        let binned = t.bins(&group).unwrap();
        assert_eq!(binned[0].start, at("2026-12-01T10:05:00Z"));
        assert_eq!(binned[0].count, 3);
        assert_eq!(binned[0].group, ["A", "B", ""]);
    }

    #[test]
    fn a_row_without_a_time_and_a_bin_without_a_count_are_refused() {
        let t = Table {
            columns: vec![BIN.into(), COUNT.into()],
            rows: vec![vec![
                Json::Str("2026-12-01T10:05:00Z".into()),
                Json::Str("3".into()),
            ]],
        };
        assert_eq!(t.bins(&[]), Err(Unreadable));
        let no_time = Table {
            columns: vec![AT.into()],
            rows: vec![vec![Json::Str("soon".into())]],
        };
        assert_eq!(
            no_time.observations(&[]).map(|rows| rows.len()),
            Err(Unreadable)
        );
    }

    /// The text of `text` up to the end of its source, or `None`.
    fn source_of(text: &str) -> Option<String> {
        source_end(text).map(|end| text.split_at(end).0.to_owned())
    }

    #[test]
    fn the_source_ends_where_the_tree_says_it_does() {
        assert_eq!(source_of("T | where x").as_deref(), Some("T"));
        assert_eq!(source_of("T").as_deref(), Some("T"));
        assert_eq!(
            source_of("union A, B | where x").as_deref(),
            Some("union A, B")
        );
        // multi-byte text before the pipe is cut on a boundary
        assert_eq!(
            source_of("['Événements'] | where x").as_deref(),
            Some("['Événements']")
        );
    }

    #[test]
    fn what_a_hand_written_scanner_could_misread_the_tree_reads_right() {
        // a pipe in a verbatim string, with a doubled quote
        assert_eq!(
            source_of("print @'a|b' | take 1").as_deref(),
            Some("print @'a|b'")
        );
        assert_eq!(
            source_of("print @'a''|b' | take 1").as_deref(),
            Some("print @'a''|b'")
        );
        // a `//` inside a string is not a comment
        assert_eq!(
            source_of("print 'http://x|y' | take 1").as_deref(),
            Some("print 'http://x|y'")
        );
        // a `let` with a pipe before the last statement
        assert_eq!(
            source_of("let x = A | take 1;\nlet y = B | take 2;\nT | where x").as_deref(),
            Some("let x = A | take 1;\nlet y = B | take 2;\nT")
        );
        // a union with a parenthesised leg that has its own pipe
        assert_eq!(
            source_of("union A, (B | where x) | take 1").as_deref(),
            Some("union A, (B | where x)")
        );
        // a materialize
        assert_eq!(
            source_of("let m = materialize(T | where x);\nm | take 1").as_deref(),
            Some("let m = materialize(T | where x);\nm")
        );
        // a comment with a pipe, before the pipe of the operators
        assert!(
            source_of("T // a | b\n| where x")
                .is_some_and(|source| source.starts_with('T') && !source.contains("where"))
        );
        // a pipe inside brackets, in an operator's string
        assert_eq!(
            source_of("T | where Bag[\"a|b\"] == 1").as_deref(),
            Some("T")
        );
    }

    #[test]
    fn a_text_that_does_not_parse_or_holds_no_query_has_no_source() {
        for text in [
            "",
            "   ",
            "// only a comment",
            "let x = 1;",
            "T | where (",
            "T | | where x",
            "| where x",
        ] {
            assert_eq!(source_end(text), None, "{text:?}");
        }
    }

    #[test]
    fn the_ingest_clock_is_not_placed_in_a_text_it_cannot_read() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(read("T | where (", "Timestamp", Clock::Ingest, span), None);
        assert_eq!(read("", "Timestamp", Clock::Ingest, span), None);
        // the event clock appends and needs no tree: it is the tenant's to refuse
        assert!(read("T | where (", "Timestamp", Clock::Event, span).is_some());
    }

    #[test]
    fn an_ingest_clock_filters_right_after_the_source_before_a_projection() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:01:00Z");
        assert_eq!(
            read(
                "T | project A, B | where A == 1;",
                "Timestamp",
                Clock::Ingest,
                span
            )
            .unwrap(),
            "T\n| extend opentide_at = ingestion_time()\n\
             | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)\n\
             | project A, B | where A == 1"
        );
        // no operator at all: the filter ends the query
        assert_eq!(
            read("T", "Timestamp", Clock::Ingest, span).unwrap(),
            "T\n| extend opentide_at = ingestion_time()\n\
             | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)"
        );
        // the event clock is the platform's own column, added after the rule's operators
        assert_eq!(
            read("T | project A", "Timestamp", Clock::Event, span).unwrap(),
            "T | project A\n| extend opentide_at = Timestamp\n\
             | where opentide_at >= datetime(2026-12-01T10:00:00.000Z) and opentide_at < datetime(2026-12-01T10:01:00.000Z)"
        );
        assert!(
            read("T", "TimeGenerated", Clock::Event, span)
                .unwrap()
                .contains("opentide_at = TimeGenerated")
        );
    }
}
