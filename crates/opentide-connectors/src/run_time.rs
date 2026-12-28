//! How long the platform says a query ran, which `query_slow_measured`
//! compares with the team's `max_runtime`: one reader per vendor's member. The
//! time an answer took to arrive is never one (it holds the network and the
//! pacing), so a vendor that reports no time gives none.
//!
//! The vendors that report one, and where: the lint's page,
//! `lints/pages/query_slow_measured.toml` in opentidehq/specifications.
//!
//! Verus: out of scope (rule 1): a number of an answer read as a duration by
//! the standard library.

use std::time::Duration;

use opentide_compile::json::Json;
use serde_json::Value;

/// `value` seconds; `None` for what is no duration.
fn of_seconds(value: f64) -> Option<Duration> {
    Duration::try_from_secs_f64(value).ok()
}

/// A number of `value`, or one that Splunk writes as text.
// unproved(pending #5281)
fn number(value: &Json) -> Option<f64> {
    match value {
        Json::Float(float) => Some(*float),
        Json::Str(text) => text.trim().parse().ok(),
        other => serde_json::to_value(other).ok()?.as_f64(),
    }
}

/// Log Analytics' `statistics.query.executionTime` (seconds), which it answers
/// only to `Prefer: include-statistics=true`.
pub(crate) fn sentinel(statistics: Option<&Json>) -> Option<Duration> {
    of_seconds(number(statistics?.get("query")?.get("executionTime")?)?)
}

/// A search job's `runDuration` (seconds) in its `content`.
pub(crate) fn splunk(content: &Json) -> Option<Duration> {
    of_seconds(number(content.get("runDuration")?)?)
}

/// `value` as whole milliseconds.
pub(crate) fn millis(value: &Json) -> Option<Duration> {
    value.as_u64().map(Duration::from_millis)
}

/// A query job's `metaData.timeMillis`.
pub(crate) fn crowdstrike(meta: Option<&Json>) -> Option<Duration> {
    millis(meta?.get("timeMillis")?)
}

/// The `took` of a search, an EQL search or an ES|QL query (milliseconds).
pub(crate) fn elastic(answer: &Value) -> Option<Duration> {
    Some(Duration::from_millis(answer.get("took")?.as_u64()?))
}

/// The `duration` of one entry of a rule preview's `logs`: the time of one run
/// of the rule.
pub(crate) fn elastic_preview(log: &Value) -> Option<Duration> {
    Some(Duration::from_millis(log.get("duration")?.as_u64()?))
}

/// Logs Search's and Logs Aggregate's `meta.elapsed` (milliseconds).
// unproved(pending #5281)
pub(crate) fn datadog(answer: &Value) -> Option<Duration> {
    let elapsed = answer.pointer("/meta/elapsed")?.as_u64()?;
    Some(Duration::from_millis(elapsed))
}

/// The time of one run that was read in parts (chunks of its span, pages),
/// one query each: their sum, or none when a part gave no time.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Total(Option<Duration>);

impl Total {
    /// No part read yet.
    pub(crate) const fn new() -> Self {
        Self(Some(Duration::ZERO))
    }

    /// One query, which ran for `time`.
    pub(crate) const fn of(time: Option<Duration>) -> Self {
        Self(time)
    }

    /// A part read, which ran for `time`.
    // unproved(pending #5281)
    pub(crate) fn add(&mut self, time: Option<Duration>) {
        self.0 = self
            .0
            .zip(time)
            .map(|(total, time)| total.saturating_add(time));
    }

    /// The time of the whole run.
    pub(crate) const fn get(self) -> Option<Duration> {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    const fn ms(count: u64) -> Option<Duration> {
        Some(Duration::from_millis(count))
    }

    #[test]
    fn log_analytics_gives_seconds_in_its_statistics() {
        for (text, expected) in [
            (r#"{"query": {"executionTime": 1.5}}"#, ms(1500)),
            (r#"{"query": {"executionTime": 2}}"#, ms(2000)),
            (r#"{"query": {"executionTime": 0.0}}"#, ms(0)),
            (r#"{"query": {"executionTime": -1.0}}"#, None),
            (r#"{"query": {"executionTime": null}}"#, None),
            (r#"{"query": {}}"#, None),
            ("{}", None),
            ("null", None),
        ] {
            assert_eq!(sentinel(Some(&json(text))), expected, "{text}");
        }
        assert_eq!(sentinel(None), None);
    }

    #[test]
    fn a_splunk_job_gives_seconds_as_a_number_or_a_text() {
        for (text, expected) in [
            (r#"{"runDuration": 2.75}"#, ms(2750)),
            (r#"{"runDuration": 3}"#, ms(3000)),
            (r#"{"runDuration": " 0.5 "}"#, ms(500)),
            (r#"{"runDuration": "soon"}"#, None),
            (r#"{"runDuration": "NaN"}"#, None),
            ("{}", None),
        ] {
            assert_eq!(splunk(&json(text)), expected, "{text}");
        }
    }

    #[test]
    fn the_others_give_whole_milliseconds() {
        assert_eq!(millis(&json("340")), ms(340));
        assert_eq!(millis(&json("-1")), None);
        assert_eq!(crowdstrike(Some(&json(r#"{"timeMillis": 340}"#))), ms(340));
        assert_eq!(crowdstrike(Some(&json("{}"))), None);
        assert_eq!(crowdstrike(None), None);
        for (read, text) in [
            (elastic as fn(&Value) -> _, r#"{"took": 12}"#),
            (elastic_preview, r#"{"duration": 12}"#),
            (datadog, r#"{"meta": {"elapsed": 12}}"#),
        ] {
            assert_eq!(read(&serde_json::from_str(text).unwrap()), ms(12), "{text}");
            let wrong = text.replace("12", "\"12\"");
            assert_eq!(read(&serde_json::from_str(&wrong).unwrap()), None);
            assert_eq!(read(&serde_json::json!({})), None);
        }
    }

    #[test]
    fn a_total_is_the_sum_of_its_parts_and_nothing_once_one_is_unknown() {
        let mut total = Total::new();
        assert_eq!(total.get(), ms(0));
        total.add(ms(2));
        total.add(ms(3));
        assert_eq!(total.get(), ms(5));
        total.add(Some(Duration::MAX));
        assert_eq!(total.get(), Some(Duration::MAX));
        total.add(None);
        total.add(ms(1));
        assert_eq!(total.get(), None);
        assert_eq!(Total::of(ms(4)).get(), ms(4));
        assert_eq!(Total::of(None).get(), None);
    }
}
