//! Whether a vendor's answer holds every row it should: one reader per
//! vendor, which the query runners, the live checks and the backtest call, so
//! that "0 rows" is never shown for "could not tell" (#4683).
//!
//! A vendor with no reader here has no signal of its own that opentide knows
//! (SentinelOne, HarfangLab and Google SecOps, whose flags say the rows were cut): its
//! runner says so where it builds its outcome.
//!
//! Verus: out of scope (rule 3): a fixed set of flags and counts per vendor, each with its rows in
//! `tests/query_completeness.rs`.

use opentide_compile::json::Json;
use serde_json::Value;

use crate::ConnectorError;
use crate::connector::Completeness;

/// The answer's JSON, when it holds *member* as a list of rows that are each
/// *row*, the vendor's shape of one: the member a vendor's search answers even
/// when nothing matched. `None` for any other `200` (`{}`, a `{"message":
/// ..}`, rows of another shape), which is an error, never 0 rows.
pub(crate) fn listing(body: &[u8], member: &str, row: fn(&Value) -> bool) -> Option<Value> {
    let body: Value = serde_json::from_slice(body).ok()?;
    body.pointer(member)
        .and_then(Value::as_array)
        .is_some_and(|rows| rows.iter().all(row))
        .then_some(body)
}

/// Whether the answer holds *member* as a string.
pub(crate) fn answered(body: &[u8], member: &str) -> bool {
    serde_json::from_slice::<Value>(body)
        .is_ok_and(|body| body.pointer(member).is_some_and(Value::is_string))
}

/// A `200` that is not the search's answer: it says nothing about the query,
/// so it is neither a refusal of it nor proof that it runs.
pub(crate) fn unanswered(platform: &str, tenant: &str, name: &str) -> ConnectorError {
    not_understood(
        platform,
        tenant,
        format!("{name} did not answer the search on {tenant} with its results"),
        None,
    )
}

/// [`unanswered`], in the caller's words.
pub(crate) fn not_understood(
    platform: &str,
    tenant: &str,
    message: impl Into<String>,
    detail: Option<String>,
) -> ConnectorError {
    ConnectorError::Inconclusive {
        platform: platform.to_owned(),
        tenant: tenant.to_owned(),
        message: message.into(),
        status: 200,
        detail,
    }
}

fn partial(why: impl Into<String>) -> Completeness {
    Completeness::Partial(format!("partial result: {}", why.into()))
}

fn when(incomplete: bool, why: &str) -> Completeness {
    if incomplete {
        partial(why)
    } else {
        Completeness::Complete
    }
}

/// Elasticsearch and Kibana: a timeout, a search still running, a shard that
/// failed, or a remote cluster skipped, failed or partial.
/// <https://www.elastic.co/docs/api/doc/elasticsearch/operation/operation-search>
/// (`timed_out`, `_shards.failed`, the `_clusters` counts) and
/// <https://www.elastic.co/docs/api/doc/elasticsearch/operation/operation-esql-query>
/// (`is_partial`). `is_running` is assumed.
pub(crate) fn elastic(body: &Value) -> Completeness {
    let flagged = ["timed_out", "is_partial", "is_running"]
        .iter()
        .any(|key| body.get(key).and_then(Value::as_bool) == Some(true));
    let counted = |pointer: &str| {
        body.pointer(pointer)
            .and_then(Value::as_u64)
            .is_some_and(|count| count > 0)
    };
    // A remote cluster that was skipped (`skip_unavailable`) or failed took
    // its documents out of the answer, with no failed shard to say so.
    when(
        flagged
            || counted("/_shards/failed")
            || counted("/_clusters/skipped")
            || counted("/_clusters/failed")
            || counted("/_clusters/partial"),
        "the search timed out or did not read every shard or cluster",
    )
}

/// Datadog: `meta.status` `timeout`, or `meta.warnings`. The schema does not
/// require `meta.status`.
/// <https://docs.datadoghq.com/api/latest/logs/search-logs-post.md>
pub(crate) fn datadog(body: &Value) -> Completeness {
    let timed_out = body.pointer("/meta/status").and_then(Value::as_str) == Some("timeout");
    let warned = body
        .pointer("/meta/warnings")
        .and_then(Value::as_array)
        .is_some_and(|warnings| !warnings.is_empty());
    when(
        timed_out || warned,
        "Datadog did not finish the search or warned about it",
    )
}

/// The `meta.page.after` of a Datadog answer: `Some(None)` on the last page,
/// where a member on the way is absent or `null`, or the cursor is empty.
/// `None` when one has another shape: a cursor that can't be read is no last
/// page (#4803).
#[expect(
    clippy::option_option,
    reason = "unreadable and no next page are different answers"
)]
pub(crate) fn datadog_cursor(body: &Value) -> Option<Option<String>> {
    let mut held = body;
    for member in ["meta", "page", "after"] {
        held = match held.as_object()?.get(member) {
            None | Some(Value::Null) => return Some(None),
            Some(member) => member,
        };
    }
    let cursor = held.as_str()?;
    Some((!cursor.is_empty()).then(|| cursor.to_owned()))
}

/// Log Analytics and Graph's advanced hunting: an `error` beside the rows.
/// <https://learn.microsoft.com/en-us/azure/azure-monitor/logs/api/response-format>
/// Graph's `runHuntingQuery` documents no such member (assumed, as the
/// backtest reads it).
pub(crate) fn error_beside_rows(error: Option<&Json>) -> Completeness {
    when(
        error.is_some_and(|error| !error.is_null()),
        "the answer holds an error beside its rows",
    )
}

/// Exabeam and Graylog: a non-empty `errors` on a `200` (assumed).
pub(crate) fn listed_errors<T>(errors: Option<&Vec<T>>) -> Completeness {
    let listed = errors.is_some_and(|errors| !errors.is_empty());
    when(listed, "the search answered with errors")
}

/// Splunk: a `messages` entry of level warn, error or fatal, as the backtest
/// reads it (docs/internal/backtest.md). Splunk's manual does not say which
/// levels mean missing rows (assumed).
pub(crate) fn splunk(messages: Option<&Json>) -> Completeness {
    const LEVELS: [&str; 3] = ["warn", "error", "fatal"];
    let warned = match messages {
        Some(Json::Array(messages)) => messages.iter().any(|message| {
            message
                .get("type")
                .and_then(Json::as_str)
                .is_some_and(|kind| LEVELS.contains(&kind.to_ascii_lowercase().as_str()))
        }),
        Some(messages @ Json::Object(_)) => LEVELS.iter().any(|level| {
            messages
                .get(level)
                .or_else(|| messages.get(&level.to_ascii_uppercase()))
                .is_some_and(|held| match held {
                    Json::Array(held) => !held.is_empty(),
                    Json::Null => false,
                    _ => true,
                })
        }),
        _ => false,
    };
    when(warned, "Splunk reported warnings on the search")
}

/// CrowdStrike Next-Gen SIEM: a cancelled job, or one that carries `warnings`
/// (or `messages`, assumed: the page does not document it).
/// <https://library.humio.com/logscale-api/api-search-query-poll.html>
pub(crate) fn crowdstrike(cancelled: bool, warned: bool) -> Completeness {
    when(
        cancelled || warned,
        "Next-Gen SIEM cancelled the search or reported messages on it",
    )
}

/// How far a Carbon Black Cloud search job is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Job {
    /// Every sensor contacted has answered.
    Finished,
    /// Nothing was contacted and the vendor says it holds no data.
    Empty,
    /// Not finished.
    Running,
}

/// Carbon Black Cloud: the job's `contacted` and `completed`, and its "No data
/// available", which finishes only a job that contacted nothing.
pub(crate) fn carbon_black_job(contacted: u64, completed: u64, no_data: bool) -> Job {
    if contacted != 0 && completed >= contacted {
        Job::Finished
    } else if contacted == 0 && completed == 0 && no_data {
        Job::Empty
    } else {
        Job::Running
    }
}

/// Carbon Black Cloud's results: without `num_found` and `num_available`
/// nothing says every row was read.
pub(crate) fn carbon_black(found: Option<u64>, available: Option<u64>) -> Completeness {
    when(
        found.is_none() || available.is_none(),
        "Carbon Black Cloud did not count the search's results",
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_datadog_cursor_of_another_shape_is_never_the_last_page() {
        let cursor = |body: &str| datadog_cursor(&serde_json::from_str(body).unwrap());
        assert_eq!(
            cursor(r#"{"meta":{"page":{"after":"c"}}}"#),
            Some(Some("c".to_owned()))
        );
        for last in [
            "{}",
            r#"{"meta":null}"#,
            r#"{"meta":{}}"#,
            r#"{"meta":{"page":null}}"#,
            r#"{"meta":{"page":{}}}"#,
            r#"{"meta":{"page":{"after":null}}}"#,
            r#"{"meta":{"page":{"after":""}}}"#,
        ] {
            assert_eq!(cursor(last), Some(None), "{last}");
        }
        for odd in [
            "[]",
            r#"{"meta":[1]}"#,
            r#"{"meta":{"page":"x"}}"#,
            r#"{"meta":{"page":[{"after":"c"}]}}"#,
            r#"{"meta":{"page":{"after":7}}}"#,
            r#"{"meta":{"page":{"after":["c"]}}}"#,
        ] {
            assert_eq!(cursor(odd), None, "{odd}");
        }
    }
}
