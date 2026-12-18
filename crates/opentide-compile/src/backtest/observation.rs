//! What a backtester returns per matching row, and what the simulator returns
//! per alert: counts, never row data (`specs/backtest.md`, Output: "data stays
//! out of reports").

use jiff::Timestamp;

use crate::json::{Json, Object};

/// One row a query matched: its time, and the columns the alert model needs.
///
/// The `group` values are what `--samples` reports as the noisiest entities;
/// they never reach Markdown or SARIF.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Observation {
    /// The row's time on the rule's clock.
    pub at: Timestamp,
    /// The values of the model's columns, by position: `group[i]` is
    /// [`AlertModel::columns`](super::AlertModel::columns)`[i]`.
    pub group: Vec<String>,
    /// The document's identity, where the platform has one (deduplication by
    /// document).
    pub id: Option<String>,
    /// The sub-query that matched it, for a correlation (issue 05b).
    pub label: Option<String>,
}

impl Observation {
    /// A row at `at` with no group, id or label.
    pub fn new(at: Timestamp) -> Self {
        Self {
            at,
            group: Vec::new(),
            id: None,
            label: None,
        }
    }

    /// The same row with `group` as its grouping values.
    pub fn with_group<I, S>(mut self, group: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.group = group.into_iter().map(Into::into).collect();
        self
    }

    /// The same row with `id` as its document identity.
    pub fn with_id(mut self, id: impl Into<String>) -> Self {
        self.id = Some(id.into());
        self
    }

    /// The same row with `label` as its sub-query.
    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }
}

/// An alert the simulator says the platform would have raised.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Alert {
    /// When it was raised.
    pub at: Timestamp,
    /// What names it: the group's values, empty for an alert of the whole rule.
    pub key: Vec<String>,
}

impl Alert {
    /// An alert of the whole rule at `at`.
    pub fn new(at: Timestamp) -> Self {
        Self {
            at,
            key: Vec::new(),
        }
    }
}

/// Alerts per whole UTC day of the window, from its first day.
#[derive(Debug, Clone, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub struct Daily(pub Vec<u32>);

impl Daily {
    /// The counts of each day, first day first.
    pub fn new(days: Vec<u32>) -> Self {
        Self(days)
    }

    /// The counts, first day first.
    pub fn as_slice(&self) -> &[u32] {
        &self.0
    }

    /// How many days it holds.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds no day.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The alerts over every day.
    pub fn total(&self) -> u64 {
        self.0.iter().copied().map(u64::from).sum()
    }
}

/// The busiest whole UTC day: `{"date": "2026-11-26", "alerts": 97}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Peak {
    /// The day.
    pub date: jiff::civil::Date,
    /// The alerts it holds.
    pub alerts: u32,
}

impl Peak {
    /// `{"date", "alerts"}`.
    pub fn to_json(&self) -> Json {
        let mut object = Object::new();
        object.insert("date".into(), Json::Str(self.date.to_string()));
        object.insert("alerts".into(), Json::Int(i64::from(self.alerts)));
        Json::Object(object)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    #[test]
    fn a_new_observation_has_only_a_time() {
        let at = ts("2026-12-01T10:00:00Z");
        let row = Observation::new(at);
        assert_eq!(row.at, at);
        assert!(row.group.is_empty());
        assert_eq!(row.id, None);
        assert_eq!(row.label, None);
    }

    #[test]
    fn the_builders_set_one_part_each() {
        let at = ts("2026-12-01T10:00:00Z");
        let row = Observation::new(at).with_group(["host-1", "alice"]);
        assert_eq!(row.group, ["host-1", "alice"]);
        assert_eq!((row.id.as_deref(), row.label.as_deref()), (None, None));

        let row = Observation::new(at).with_id("doc-7");
        assert_eq!(row.id.as_deref(), Some("doc-7"));
        assert!(row.group.is_empty());
        assert_eq!(row.label, None);

        let row = Observation::new(at).with_label("step-2");
        assert_eq!(row.label.as_deref(), Some("step-2"));
        assert_eq!(row.id, None);
    }

    #[test]
    fn an_alert_of_the_whole_rule_has_an_empty_key() {
        let alert = Alert::new(ts("2026-12-01T10:00:00Z"));
        assert_eq!(alert.at, ts("2026-12-01T10:00:00Z"));
        assert!(alert.key.is_empty());
    }

    #[test]
    fn a_day_series_totals_its_days() {
        let daily = Daily::new(vec![38, 41, 29, 44, 40, 39, 97, 42, 35, 37, 31, 36, 33, 35]);
        assert_eq!(daily.len(), 14);
        assert!(!daily.is_empty());
        assert_eq!(daily.total(), 577);
        assert_eq!(daily.as_slice().first(), Some(&38));
    }

    #[test]
    fn an_empty_series_totals_zero() {
        let daily = Daily::default();
        assert!(daily.is_empty());
        assert_eq!(daily.len(), 0);
        assert_eq!(daily.total(), 0);
    }

    #[test]
    fn a_total_does_not_overflow_a_day_count() {
        assert_eq!(
            Daily::new(vec![u32::MAX, u32::MAX]).total(),
            2 * u64::from(u32::MAX)
        );
    }

    #[test]
    fn a_peak_prints_its_day_and_its_alerts() {
        let peak = Peak {
            date: jiff::civil::date(2026, 11, 26),
            alerts: 97,
        };
        assert_eq!(
            peak.to_json().to_compact(),
            r#"{"date":"2026-11-26","alerts":97}"#
        );
        let text = serde_json::to_string(&peak).unwrap();
        assert_eq!(text, r#"{"date":"2026-11-26","alerts":97}"#);
        assert_eq!(serde_json::from_str::<Peak>(&text).unwrap(), peak);
    }
}
