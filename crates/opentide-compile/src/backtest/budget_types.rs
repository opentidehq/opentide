//! A budget as resolved for one rule on one tenant, and where each key came
//! from (`specs/backtest.md`, Which budget applies).
//!
//! The types only. The resolution is issue 02 ([`super::budget`]).

use std::collections::BTreeMap;

use opentide_schema::configuration::backtest::{DEFAULT_DAILY_MEAN, DEFAULT_DAILY_PEAK, Level};
use opentide_schema::platforms::PlatformId;

use super::result::Note;
use crate::json::{Json, Object};

string_enum! {
    /// A budget key, in the order a result prints them.
    pub enum Key {
        /// `daily_mean`.
        DailyMean => "daily_mean",
        /// `daily_peak`.
        DailyPeak => "daily_peak",
        /// `max_increase`.
        MaxIncrease => "max_increase",
        /// `breach`.
        Breach => "breach",
        /// `unmeasured`.
        Unmeasured => "unmeasured",
        /// `estimated_breach`.
        EstimatedBreach => "estimated_breach",
        /// `grandfather`.
        Grandfather => "grandfather",
    }
}

/// Where a key's value came from (`budget.from` in a result).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    /// The `[budget]` table (the bundled one, or the file's).
    Budget,
    /// The `[[overrides]]` entry of this name.
    Override(String),
    /// The `[[exceptions]]` entry of this name.
    Exception(String),
    /// The key follows `breach` ("as breach"): no table set it, or a value
    /// above `breach` was lowered to it.
    AsBreach,
}

impl Source {
    /// How a report names it: `[budget]`, `override <name>`,
    /// `exception <name>`, `as breach`.
    pub fn text(&self) -> String {
        match self {
            Self::Budget => "[budget]".to_owned(),
            Self::Override(name) => format!("override {name}"),
            Self::Exception(name) => format!("exception {name}"),
            Self::AsBreach => "as breach".to_owned(),
        }
    }
}

/// The budget of one rule on one tenant: every key resolved, and its source.
#[derive(Debug, Clone, PartialEq)]
pub struct ResolvedBudget {
    /// Mean alerts a day over the effective window.
    pub daily_mean: f64,
    /// Alerts on the busiest whole UTC day.
    pub daily_peak: u64,
    /// Alerts a day a change may add to the base's mean; `None` is not
    /// checked.
    pub max_increase: Option<f64>,
    /// The level of a result over this budget.
    pub breach: Level,
    /// The level of an `incomplete` or `unreachable` result.
    pub unmeasured: Level,
    /// The level of an over-budget `estimated` result, never above `breach`.
    pub estimated_breach: Level,
    /// Whether a rule already over budget on the base is held to "no worse".
    pub grandfather: bool,
    /// Where each key came from.
    pub from: BTreeMap<Key, Source>,
    /// The budget the rule would have without its exception, which the
    /// `excepted` status needs (issue 03); `None` when no exception applies.
    pub without_exception: Option<Box<ResolvedBudget>>,
    /// What resolving noted: `exception_expired`.
    pub notes: Vec<Note>,
}

impl ResolvedBudget {
    /// The bundled budget as resolved: a mean of 5 and a peak of 25, every
    /// level `warning`, grandfathering on, `max_increase` not checked;
    /// `unmeasured` and `estimated_breach` are "as breach", the rest `[budget]`.
    pub fn bundled() -> Self {
        let from = BTreeMap::from([
            (Key::DailyMean, Source::Budget),
            (Key::DailyPeak, Source::Budget),
            (Key::MaxIncrease, Source::Budget),
            (Key::Breach, Source::Budget),
            (Key::Unmeasured, Source::AsBreach),
            (Key::EstimatedBreach, Source::AsBreach),
            (Key::Grandfather, Source::Budget),
        ]);
        Self {
            daily_mean: DEFAULT_DAILY_MEAN,
            daily_peak: DEFAULT_DAILY_PEAK,
            max_increase: None,
            breach: Level::default(),
            unmeasured: Level::default(),
            estimated_breach: Level::default(),
            grandfather: true,
            from,
            without_exception: None,
            notes: Vec::new(),
        }
    }

    /// The `budget` of a result: the keys, then `from` naming each key's
    /// source (the keys it holds, in [`Key`] order).
    pub fn to_json(&self) -> Json {
        let mut from = Object::new();
        for (key, source) in &self.from {
            from.insert(key.name().into(), Json::Str(source.text()));
        }
        let mut object = Object::new();
        object.insert("daily_mean".into(), number(self.daily_mean));
        object.insert("daily_peak".into(), uint(self.daily_peak));
        object.insert(
            "max_increase".into(),
            self.max_increase.map_or(Json::Null, number),
        );
        object.insert("breach".into(), Json::Str(self.breach.name().into()));
        object.insert(
            "unmeasured".into(),
            Json::Str(self.unmeasured.name().into()),
        );
        object.insert(
            "estimated_breach".into(),
            Json::Str(self.estimated_breach.name().into()),
        );
        object.insert("grandfather".into(), Json::Bool(self.grandfather));
        object.insert("from".into(), Json::Object(from));
        Json::Object(object)
    }
}

serialize_as_json!(ResolvedBudget);

/// A number as the spec's sample prints it: `5` for a whole value, `41.2` for
/// one with a fraction. NaN and the infinities are `null`.
pub(crate) fn number(value: f64) -> Json {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "guarded: the value is whole and within i64's exact range"
    )]
    if value.is_finite() && value.fract() == 0.0 && value.abs() < 9.0e15 {
        Json::Int(value as i64)
    } else if value.is_finite() {
        Json::Float(value)
    } else {
        Json::Null
    }
}

/// An unsigned count as JSON: an integer up to `i64::MAX`, a `UInt` above.
pub(crate) fn uint(value: u64) -> Json {
    i64::try_from(value).map_or(Json::UInt(value), Json::Int)
}

/// What a rule is, for the conditions an override matches
/// (`specs/backtest.md`, `conditions`): read from the block at the head.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleFacts {
    /// The rule's UUID, lower-case canonical.
    pub uuid: String,
    /// `Informational`, `Low`, `Medium`, `High` or `Critical`; empty when the
    /// rule has none.
    pub severity: String,
    /// The block's own status (`DEVELOPMENT`, `PRODUCTION`, ...), not the
    /// strategy it is measured under.
    pub status: String,
    /// The flags on the block.
    pub flags: Vec<String>,
    /// The result's platform.
    pub platform: PlatformId,
    /// The result's tenant.
    pub tenant: String,
}

impl RuleFacts {
    /// A rule `uuid` on `tenant` of `platform`, with no severity, status or
    /// flag.
    pub fn new(uuid: impl Into<String>, platform: PlatformId, tenant: impl Into<String>) -> Self {
        Self {
            uuid: uuid.into(),
            severity: String::new(),
            status: String::new(),
            flags: Vec::new(),
            platform,
            tenant: tenant.into(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_schema::configuration::backtest::Budget;

    #[test]
    fn keys_are_in_the_order_a_result_prints_them() {
        let names: Vec<_> = Key::ALL.iter().map(|key| key.name()).collect();
        assert_eq!(
            names,
            [
                "daily_mean",
                "daily_peak",
                "max_increase",
                "breach",
                "unmeasured",
                "estimated_breach",
                "grandfather"
            ]
        );
        let mut shuffled = [
            Key::Grandfather,
            Key::DailyMean,
            Key::Breach,
            Key::DailyPeak,
        ];
        shuffled.sort();
        assert_eq!(
            shuffled,
            [
                Key::DailyMean,
                Key::DailyPeak,
                Key::Breach,
                Key::Grandfather
            ]
        );
    }

    #[test]
    fn a_source_is_named_as_a_report_names_it() {
        assert_eq!(Source::Budget.text(), "[budget]");
        assert_eq!(
            Source::Override("emea-splunk".into()).text(),
            "override emea-splunk"
        );
        assert_eq!(
            Source::Exception("DET-1432".into()).text(),
            "exception DET-1432"
        );
        assert_eq!(Source::AsBreach.text(), "as breach");
    }

    #[test]
    fn the_bundled_budget_resolves_as_the_spec_says() {
        let budget = ResolvedBudget::bundled();
        assert_eq!(budget.daily_mean, 5.0);
        assert_eq!(budget.daily_peak, 25);
        assert_eq!(budget.max_increase, None);
        assert_eq!(
            (budget.breach, budget.unmeasured, budget.estimated_breach),
            (Level::Warning, Level::Warning, Level::Warning)
        );
        assert!(budget.grandfather);
        assert_eq!(budget.from.len(), 7);
        assert_eq!(budget.from[&Key::Unmeasured], Source::AsBreach);
        assert_eq!(budget.from[&Key::EstimatedBreach], Source::AsBreach);
        assert_eq!(budget.from[&Key::Breach], Source::Budget);
        assert_eq!(budget.without_exception, None);
        assert!(budget.notes.is_empty());
    }

    #[test]
    fn a_budget_prints_the_spec_sample_in_its_key_order() {
        let budget = ResolvedBudget {
            breach: Level::Error,
            unmeasured: Level::Error,
            estimated_breach: Level::Error,
            ..ResolvedBudget::bundled()
        };
        let expected = r#"{"daily_mean":5,"daily_peak":25,"max_increase":null,"breach":"error","unmeasured":"error","estimated_breach":"error","grandfather":true,"from":{"daily_mean":"[budget]","daily_peak":"[budget]","max_increase":"[budget]","breach":"[budget]","unmeasured":"as breach","estimated_breach":"as breach","grandfather":"[budget]"}}"#;
        assert_eq!(budget.to_json().to_compact(), expected);
        assert_eq!(serde_json::to_string(&budget).unwrap(), expected);
    }

    #[test]
    fn a_budget_with_an_increase_and_an_override_prints_both() {
        let mut budget = ResolvedBudget::bundled();
        budget.daily_mean = 10.5;
        budget.max_increase = Some(2.0);
        budget
            .from
            .insert(Key::DailyMean, Source::Override("emea-splunk".into()));
        let json = budget.to_json();
        assert_eq!(json.get("daily_mean"), Some(&Json::Float(10.5)));
        assert_eq!(json.get("max_increase"), Some(&Json::Int(2)));
        let from = json.get("from").unwrap();
        assert_eq!(
            from.get("daily_mean"),
            Some(&Json::Str("override emea-splunk".into()))
        );
    }

    #[test]
    fn numbers_print_whole_when_they_are_whole() {
        assert_eq!(number(5.0), Json::Int(5));
        assert_eq!(number(0.0), Json::Int(0));
        assert_eq!(number(-3.0), Json::Int(-3));
        assert_eq!(number(41.2), Json::Float(41.2));
        assert_eq!(number(0.5), Json::Float(0.5));
        assert_eq!(number(f64::NAN), Json::Null);
        assert_eq!(number(f64::INFINITY), Json::Null);
        assert_eq!(number(1.0e16), Json::Float(1.0e16));
    }

    #[test]
    fn counts_print_as_integers_up_to_the_largest_and_beyond() {
        assert_eq!(uint(0), Json::Int(0));
        assert_eq!(uint(97), Json::Int(97));
        assert_eq!(uint(i64::MAX as u64), Json::Int(i64::MAX));
        assert_eq!(uint(i64::MAX as u64 + 1), Json::UInt(i64::MAX as u64 + 1));
    }

    #[test]
    fn rule_facts_start_with_no_severity_status_or_flag() {
        let facts = RuleFacts::new(
            "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40",
            PlatformId::Sentinel,
            "sentinel-prod",
        );
        assert_eq!(facts.uuid, "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40");
        assert_eq!(facts.platform, PlatformId::Sentinel);
        assert_eq!(facts.tenant, "sentinel-prod");
        assert_eq!(facts.severity, "");
        assert_eq!(facts.status, "");
        assert!(facts.flags.is_empty());
    }

    /// The resolved bundled budget is the schema's bundled `[budget]`, key by
    /// key: they share their defaults, and this holds them to it.
    #[test]
    fn the_resolved_bundled_budget_agrees_with_the_schemas() {
        let schema = Budget::bundled();
        let resolved = ResolvedBudget::bundled();
        assert_eq!(Some(resolved.daily_mean), schema.daily_mean);
        assert_eq!(Some(resolved.daily_peak), schema.daily_peak);
        assert_eq!(resolved.max_increase, schema.max_increase);
        assert_eq!(Some(resolved.breach), schema.breach);
        assert_eq!(Some(resolved.grandfather), schema.grandfather);
        // The two keys the schema leaves unset follow `breach`.
        assert_eq!(schema.unmeasured, None);
        assert_eq!(schema.estimated_breach, None);
        assert_eq!(resolved.unmeasured, resolved.breach);
        assert_eq!(resolved.estimated_breach, resolved.breach);
    }
}
