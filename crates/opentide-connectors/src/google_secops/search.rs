//! `opentide query --platform google_secops`: a YARA-L search through the
//! Chronicle API v1 `udmSearch` with `queryDialect=YL2`, a read-only search
//! that saves nothing.
//!
//! A filter search returns UDM events; a search with `match` or `outcome`
//! returns statistics, one column per grouped or computed value.
//! `moreDataAvailable` or `stats.tooManyResults` marks the result truncated.
//! `--rule` is not supported: a rule runs in the detection engine, whose
//! results differ from a search's, and a retrohunt writes detections.

use opentide_compile::Json;
use opentide_compile::json::Object;

use serde::Deserialize;

use crate::connector::{
    Completeness, QueryColumn, QueryOutcome, QueryRequest, Row, TimeWindow, columns_of, flatten,
};
use crate::reply::{Lenient, Member, Obj, lenient, object_or_none, says_more};

/// `udmSearch` returns at most this many events; Google coerces a larger
/// limit to it.
pub const MAX_UDM_LIMIT: usize = 10_000;

/// The warning of a truncated result.
pub const TRUNCATED: &str =
    "the search matched more than it returned: narrow the window or the query";

/// The search's query parameters, in order.
pub fn params(request: &QueryRequest) -> Vec<(&'static str, String)> {
    vec![
        ("query", request.text.trim().to_owned()),
        ("queryDialect", "YL2".to_owned()),
        (
            "timeRange.startTime",
            TimeWindow::utc_z(request.window.start),
        ),
        ("timeRange.endTime", TimeWindow::utc_z(request.window.end)),
        (
            "limit",
            request
                .limit
                .saturating_add(1)
                .min(MAX_UDM_LIMIT)
                .to_string(),
        ),
    ]
}

/// A stats cell (`{"value": {"int64Val": "5"}}`, `{"list": {...}}`) as a
/// plain value.
fn cell_value(cell: &Json) -> Json {
    let Json::Object(object) = cell else {
        return cell.clone();
    };
    if let Some(Json::Object(inner)) = object.get("value") {
        return inner.values().next().cloned().unwrap_or(Json::Null);
    }
    if let Some(list @ Json::Object(_)) = object.get("list") {
        return Json::Array(match list.get("values") {
            Some(Json::Array(values)) => values.iter().map(cell_value).collect(),
            _ => Vec::new(),
        });
    }
    if object.len() == 1 {
        return object.values().next().cloned().unwrap_or(Json::Null);
    }
    cell.clone()
}

/// What `udmSearch` answers.
#[derive(Default, Deserialize)]
pub struct UdmSearch {
    #[serde(default, deserialize_with = "object_or_none")]
    stats: Option<Stats>,
    #[serde(default)]
    events: Events,
    /// Whether the result is cut ([`says_more`]).
    #[serde(default, rename = "moreDataAvailable")]
    more_data_available: Member,
}

/// An answer's `stats`.
#[derive(Default, Deserialize)]
struct Stats {
    #[serde(default)]
    results: StatResults,
    #[serde(default, rename = "tooManyResults")]
    too_many_results: Member,
}

/// The `results` of the statistics: a list, or what else Google wrote.
#[derive(Default, Deserialize)]
#[serde(untagged)]
enum StatResults {
    /// A list; each item an object, or not a column.
    Items(Vec<Lenient<Option<Obj<StatColumn>>>>),
    /// Anything else, which is a result if it holds something.
    Other(Json),
    /// No such member.
    #[default]
    Absent,
}

impl StatResults {
    /// Whether the member holds something, as `Json::is_filled` says.
    fn is_filled(&self) -> bool {
        match self {
            Self::Items(items) => !items.is_empty(),
            Self::Other(other) => other.is_filled(),
            Self::Absent => false,
        }
    }
}

/// One column of the statistics.
#[derive(Default, Deserialize)]
struct StatColumn {
    #[serde(default)]
    column: Member,
    #[serde(default, deserialize_with = "lenient")]
    values: Vec<Json>,
}

/// An answer's `events`: the list, or an object holding it.
#[derive(Default, Deserialize)]
#[serde(untagged)]
enum Events {
    /// The events.
    List(Vec<Json>),
    /// An object whose own `events` are the list.
    Nested(Obj<NestedEvents>),
    /// Anything else: no events.
    Other(serde::de::IgnoredAny),
    /// No such member.
    #[default]
    Absent,
}

/// The object an answer's `events` may be.
#[derive(Default, Deserialize)]
struct NestedEvents {
    #[serde(default, deserialize_with = "lenient")]
    events: Vec<Json>,
}

impl Stats {
    fn rows(self) -> (Vec<QueryColumn>, Vec<Row>) {
        let StatResults::Items(items) = self.results else {
            return (Vec::new(), Vec::new());
        };
        let results: Vec<StatColumn> = items
            .into_iter()
            .filter_map(|item| item.0)
            .map(|Obj(column)| column)
            .collect();
        let columns: Vec<QueryColumn> = results
            .iter()
            .enumerate()
            .map(|(index, item)| {
                QueryColumn::named(
                    item.column
                        .get()
                        .filter(|value| value.is_filled())
                        .map_or_else(|| format!("column_{index}"), Json::to_text),
                )
            })
            .collect();
        let count = results
            .iter()
            .map(|item| item.values.len())
            .max()
            .unwrap_or(0);
        let rows = (0..count)
            .map(|index| {
                let mut row = Object::new();
                for (column, item) in columns.iter().zip(&results) {
                    row.insert(
                        column.name.clone(),
                        item.values.get(index).map_or(Json::Null, cell_value),
                    );
                }
                row
            })
            .collect();
        (columns, rows)
    }
}

impl UdmSearch {
    /// The answer as rows: its events, or its statistics.
    pub fn into_outcome(self, limit: usize) -> QueryOutcome {
        let (columns, rows, truncated) = match self.stats {
            Some(stats) if stats.results.is_filled() => {
                let too_many = says_more(stats.too_many_results.get());
                let (columns, rows) = stats.rows();
                let truncated = too_many || rows.len() > limit;
                (columns, rows, truncated)
            }
            _ => {
                let events = match self.events {
                    Events::List(items) => items,
                    Events::Nested(Obj(nested)) => nested.events,
                    Events::Other(_) | Events::Absent => Vec::new(),
                };
                let rows: Vec<Row> = events
                    .iter()
                    .filter_map(|item| {
                        let event = match item.get("udm") {
                            Some(udm @ Json::Object(_)) => udm,
                            _ => item,
                        };
                        event.as_object().map(flatten)
                    })
                    .collect();
                let columns = columns_of(&rows[..rows.len().min(limit)]);
                let truncated = says_more(self.more_data_available.get()) || rows.len() > limit;
                (columns, rows, truncated)
            }
        };
        QueryOutcome {
            columns,
            rows: rows.into_iter().take(limit).collect(),
            truncated,
            warnings: if truncated {
                vec![TRUNCATED.to_owned()]
            } else {
                Vec::new()
            },
            language: Some("yaral".to_owned()),
            // `moreDataAvailable` and `tooManyResults` say rows were cut,
            // which `truncated` says; no other signal is known.
            completeness: Completeness::Complete,
            vendor_query_id: None,
            sent: None,
        }
    }

    /// The answer a `Json` holds; empty for JSON of another shape.
    pub(crate) fn from_json(answer: &Json) -> Self {
        crate::reply::read_json(answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap_or_else(|error| panic!("{error}"))
    }

    #[test]
    fn events_are_flattened_udm() {
        let answer = json(
            r#"{"events": {"events": [
                {"name": "e1", "udm": {"metadata": {"eventType": "USER_LOGIN"}, "principal": {"ip": ["10.0.0.1"]}}},
                {"name": "e2", "udm": {"metadata": {"eventType": "PROCESS_LAUNCH"}}}]},
               "moreDataAvailable": false}"#,
        );
        let outcome = UdmSearch::from_json(&answer).into_outcome(1);
        assert_eq!(outcome.rows.len(), 1);
        assert!(outcome.truncated);
        assert_eq!(outcome.warnings, [TRUNCATED]);
        let names: Vec<&str> = outcome
            .columns
            .iter()
            .map(|column| column.name.as_str())
            .collect();
        assert_eq!(names, ["metadata.eventType", "principal.ip"]);
        let all = UdmSearch::from_json(&answer).into_outcome(5);
        assert!(!all.truncated);
        // As many events as the limit is the whole answer, not a cut one.
        let exact = UdmSearch::from_json(&answer).into_outcome(2);
        assert!(!exact.truncated);
        assert_eq!(exact.warnings, Vec::<String>::new());
        assert_eq!(all.language.as_deref(), Some("yaral"));
    }

    #[test]
    fn statistics_are_one_column_per_value() {
        let answer = json(
            r#"{"stats": {"results": [
                {"column": "user", "values": [{"value": {"stringVal": "alice"}}, {"value": {}}]},
                {"column": "attempts", "values": [{"value": {"int64Val": "12"}}]},
                {"values": [{"list": {"values": [{"value": {"stringVal": "a"}}, {"stringVal": "b"}]}}]}]}}"#,
        );
        let outcome = UdmSearch::from_json(&answer).into_outcome(10);
        let names: Vec<&str> = outcome
            .columns
            .iter()
            .map(|column| column.name.as_str())
            .collect();
        assert_eq!(names, ["user", "attempts", "column_2"]);
        assert_eq!(outcome.rows.len(), 2);
        assert_eq!(
            Json::Object(outcome.rows[0].clone()).to_compact(),
            r#"{"user":"alice","attempts":"12","column_2":["a","b"]}"#
        );
        assert_eq!(
            Json::Object(outcome.rows[1].clone()).to_compact(),
            r#"{"user":null,"attempts":null,"column_2":null}"#
        );
        assert!(!outcome.truncated);
        let many = json(
            r#"{"stats": {"results": [{"column": "c", "values": []}], "tooManyResults": true}}"#,
        );
        assert!(UdmSearch::from_json(&many).into_outcome(10).truncated);
        assert!(
            UdmSearch::from_json(&json("{}"))
                .into_outcome(10)
                .rows
                .is_empty()
        );
    }

    #[test]
    fn the_parameters_ask_for_one_row_more() {
        let start =
            jiff::Timestamp::from_second(1_800_000_000).unwrap_or_else(|error| panic!("{error}"));
        let end =
            jiff::Timestamp::from_second(1_800_003_600).unwrap_or_else(|error| panic!("{error}"));
        let mut request = QueryRequest::new(
            " $e.metadata.event_type = \"X\"\n",
            "yaral",
            TimeWindow { start, end },
        );
        assert_eq!(
            params(&request),
            [
                ("query", "$e.metadata.event_type = \"X\"".to_owned()),
                ("queryDialect", "YL2".to_owned()),
                ("timeRange.startTime", "2027-01-15T08:00:00.000Z".to_owned()),
                ("timeRange.endTime", "2027-01-15T09:00:00.000Z".to_owned()),
                ("limit", "101".to_owned()),
            ]
        );
        request.limit = 50_000;
        assert_eq!(params(&request)[4].1, "10000");
    }

    /// An answer as rows: the columns' names, each row's compact JSON, and
    /// whether it is cut.
    fn found(text: &str, limit: usize) -> (Vec<String>, Vec<String>, bool) {
        let outcome = UdmSearch::from_json(&json(text)).into_outcome(limit);
        (
            outcome
                .columns
                .into_iter()
                .map(|column| column.name)
                .collect(),
            outcome
                .rows
                .into_iter()
                .map(|row| Json::Object(row).to_compact())
                .collect(),
            outcome.truncated,
        )
    }

    #[test]
    fn a_search_answer_reads_odd_shapes_as_it_always_did() {
        for body in [
            "[]",
            "null",
            "7",
            r#""x""#,
            "{}",
            r#"{"events":5,"stats":5}"#,
        ] {
            assert_eq!(found(body, 10), (vec![], vec![], false), "{body}");
        }
        // Events: a list, or an object holding one; udm or the item itself;
        // what is no object is skipped.
        let (columns, rows, cut) = found(
            r#"{"events":[{"udm":{"a":1}},{"b":{"c":2}},{"udm":5},{"udm":[1]},7,null,"x",[],{"udm":{"a":3}}],
                "moreDataAvailable":true}"#,
            10,
        );
        assert_eq!(columns, ["a", "b.c", "udm"]);
        assert_eq!(rows.len(), 5);
        assert!(cut);
        assert_eq!(
            found(r#"{"events":{"events":[{"a":1},{"a":2}]}}"#, 1),
            (vec!["a".into()], vec![r#"{"a":1}"#.into()], true)
        );
        assert_eq!(
            found(r#"{"events":{"events":{"a":1}}}"#, 5),
            (vec![], vec![], false)
        );
        assert_eq!(
            found(r#"{"events":{"other":[{"a":1}]}}"#, 5),
            (vec![], vec![], false)
        );
        // A `moreDataAvailable` that can't be read is no proof of a whole result.
        assert!(found(r#"{"events":[{"a":1}],"moreDataAvailable":"true"}"#, 5).2);
        assert!(!found(r#"{"events":[{"a":1}],"moreDataAvailable":null}"#, 5).2);
        // Statistics win when their results hold something.
        let stats =
            |results: &str| format!(r#"{{"events":[{{"a":1}}],"stats":{{"results":{results}}}}}"#);
        assert_eq!(found(&stats("[]"), 5).1, [r#"{"a":1}"#]);
        assert_eq!(found(&stats("null"), 5).1, [r#"{"a":1}"#]);
        assert_eq!(found(&stats("5"), 5), (vec![], vec![], false));
        assert_eq!(found(&stats(r#""x""#), 5), (vec![], vec![], false));
        assert_eq!(found(&stats("[1,null]"), 5), (vec![], vec![], false));
        let (columns, rows, cut) = found(
            r#"{"stats":{"results":[{"column":"a","values":[1,{"value":{"x":2}},{"list":{"values":[3]}},{"p":1,"q":2}]},
                {"column":7,"values":"no"},{"column":"","values":[null]},"skip",{"values":[]}],"tooManyResults":true}}"#,
            10,
        );
        assert_eq!(columns, ["a", "7", "column_2", "column_3"]);
        assert_eq!(
            rows,
            [
                r#"{"a":1,"7":null,"column_2":null,"column_3":null}"#,
                r#"{"a":2,"7":null,"column_2":null,"column_3":null}"#,
                r#"{"a":[3],"7":null,"column_2":null,"column_3":null}"#,
                r#"{"a":{"p":1,"q":2},"7":null,"column_2":null,"column_3":null}"#,
            ]
        );
        assert!(cut);
        assert!(
            found(
                r#"{"stats":{"results":[{"column":"a","values":[1]}],"tooManyResults":"true"}}"#,
                5
            )
            .2
        );
        assert!(
            found(
                r#"{"stats":{"results":[{"column":"a","values":[1,2]}]}}"#,
                1
            )
            .2
        );
    }
}
