//! `backtest.toml` (`backtest.policy::1.0`, `specs/backtest.md`, The budget
//! file) as data: [`BacktestConfig`] and the tables it is made of.
//!
//! This module holds the shapes and the spec's defaults, nothing else.
//! Reading the file (the node conversion, the layering by `name`, the JSON
//! Schema, the `validate` codes) is issue 01 of the backtest epic (#3632); the
//! resolution of a budget for one rule on one tenant is issue 02, in
//! `opentide_compile::backtest::budget`.
//!
//! Keys with no default are `Option`s. A key that follows another when it is
//! not set (`unmeasured`, `estimated_breach`: "as `breach`") is `None` here and
//! resolved later, so a layer or an override that did not set it can be told
//! apart from one that set it to the same value.

use std::time::Duration;

/// The bundled `[budget]`'s `daily_mean`: mean alerts a day.
pub const DEFAULT_DAILY_MEAN: f64 = 5.0;
/// The bundled `[budget]`'s `daily_peak`: alerts on the busiest day.
pub const DEFAULT_DAILY_PEAK: u64 = 25;

/// What a result does to the check, as `validate`'s severities, ordered
/// `off` < `info` < `warning` < `error` (`specs/backtest.md`, Terminology).
///
/// The derived order is the declaration order: `Level::Off < Level::Error`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Level {
    /// Listed only in `--format json`.
    Off,
    /// Reported.
    Info,
    /// Reported; the bundled default's `breach`.
    #[default]
    Warning,
    /// Fails the check (exit 1).
    Error,
}

impl Level {
    /// Every level, lowest first.
    pub const ALL: [Self; 4] = [Self::Off, Self::Info, Self::Warning, Self::Error];

    /// Its name as the file and `--json` spell it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Info => "info",
            Self::Warning => "warning",
            Self::Error => "error",
        }
    }

    /// The level named `name` (exact lower case); `None` for any other text.
    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|level| level.name() == name)
    }
}

impl std::fmt::Display for Level {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

impl<'de> serde::Deserialize<'de> for Level {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        Self::parse(&text).ok_or_else(|| {
            serde::de::Error::unknown_variant(&text, &["off", "info", "warning", "error"])
        })
    }
}

impl serde::Serialize for Level {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.name())
    }
}

/// The whole file: `[backtest]`, `[budget]`, `[[overrides]]`, `[[exceptions]]`.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct BacktestConfig {
    /// `[backtest]`: how much to measure.
    pub backtest: Settings,
    /// `[budget]`: every rule on every tenant, unless an override says
    /// otherwise. [`Budget::bundled`] by default.
    pub budget: Budget,
    /// `[[overrides]]`, in file order: later entries win.
    pub overrides: Vec<Override>,
    /// `[[exceptions]]`, in file order.
    pub exceptions: Vec<Exception>,
}

/// `[backtest]`: the window and the cost bounds. [`Default`] is the bundled
/// default of `specs/backtest.md`, Keys.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Settings {
    /// `window`: whole days, 1 to 90.
    pub window_days: u32,
    /// `max_queries_per_rule`: at least 1; per tenant, then runs are sampled.
    pub max_queries_per_rule: u32,
    /// `timeout`: wall-clock bound for the whole command.
    pub timeout: Duration,
    /// `max_exception_days`: 1 to 365; the furthest an exception's `expires`
    /// may be.
    pub max_exception_days: u32,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            window_days: 14,
            max_queries_per_rule: 200,
            timeout: Duration::from_mins(30),
            max_exception_days: 90,
        }
    }
}

/// The budget keys, which `[budget]`, `[[overrides]]` and `[[exceptions]]` all
/// carry. Every key is optional: a table sets only the keys it names
/// (`specs/backtest.md`, Which budget applies).
///
/// [`Default`] sets none. [`Budget::bundled`] is the bundled `[budget]`.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct Budget {
    /// `daily_mean`: mean alerts a day over the effective window, at least 0.
    pub daily_mean: Option<f64>,
    /// `daily_peak`: alerts on the busiest whole UTC day.
    pub daily_peak: Option<u64>,
    /// `max_increase`: alerts a day a change may add to `daily_mean` over the
    /// base. Not checked when no table sets it.
    pub max_increase: Option<f64>,
    /// `breach`: the level of a result over this budget.
    pub breach: Option<Level>,
    /// `unmeasured`: the level of an `incomplete` or `unreachable` result;
    /// as `breach` when no table sets it.
    pub unmeasured: Option<Level>,
    /// `estimated_breach`: the level of an over-budget `estimated` result,
    /// never above `breach`; as `breach` when no table sets it.
    pub estimated_breach: Option<Level>,
    /// `grandfather`: hold a rule already over budget on the base to "no
    /// worse".
    pub grandfather: Option<bool>,
}

impl Budget {
    /// The bundled `[budget]`: a mean of 5 and a peak of 25, `breach =
    /// "warning"` (the first release reports and fails nothing), grandfathering
    /// on, `max_increase`, `unmeasured` and `estimated_breach` unset.
    pub const fn bundled() -> Self {
        Self {
            daily_mean: Some(DEFAULT_DAILY_MEAN),
            daily_peak: Some(DEFAULT_DAILY_PEAK),
            max_increase: None,
            breach: Some(Level::Warning),
            unmeasured: None,
            estimated_breach: None,
            grandfather: Some(true),
        }
    }

    /// Whether no key is set.
    pub fn is_empty(&self) -> bool {
        *self == Self::default()
    }
}

/// Which results an override applies to. A condition matches when every key
/// it sets matches, and a key matches when any of its values does; `None` is a
/// key not set (`specs/backtest.md`, `conditions`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Conditions {
    /// `platforms`: platform ids.
    pub platforms: Option<Vec<String>>,
    /// `tenants`: tenant names, on any platform unless `platforms` narrows it.
    pub tenants: Option<Vec<String>>,
    /// `severity`: `Informational`, `Low`, `Medium`, `High` or `Critical`
    /// (exact case).
    pub severity: Option<Vec<String>>,
    /// `status`: the block's own status names.
    pub status: Option<Vec<String>>,
    /// `flags`: any one of them on the block.
    pub flags: Option<Vec<String>>,
}

/// One `[[overrides]]` entry.
#[derive(Debug, Clone, PartialEq)]
pub struct Override {
    /// `name`: unique in the file; merges the entry across layers, whole.
    pub name: String,
    /// `conditions`: which results it applies to.
    pub conditions: Conditions,
    /// The budget keys it sets: at least one.
    pub budget: Budget,
}

impl Override {
    /// An override named `name` for `conditions`, setting no key yet.
    pub fn new(name: impl Into<String>, conditions: Conditions) -> Self {
        Self {
            name: name.into(),
            conditions,
            budget: Budget::default(),
        }
    }
}

/// One `[[exceptions]]` entry: a reviewed, expiring budget for one rule.
#[derive(Debug, Clone, PartialEq)]
pub struct Exception {
    /// `name`: unique in the file; a ticket id works well.
    pub name: String,
    /// `rule`: one rule's UUID, lower-case canonical.
    pub rule: String,
    /// `tenants`: narrows it to these tenants; every tenant when `None`.
    pub tenants: Option<Vec<String>>,
    /// The budget while the exception lasts: at least one key.
    pub budget: Budget,
    /// `reason`: why the volume is acceptable.
    pub reason: String,
    /// `owner`: who answers for it.
    pub owner: String,
    /// `expires`: the last day it applies.
    pub expires: jiff::civil::Date,
}

impl Exception {
    /// An exception `name` for `rule`, on every tenant, setting no key yet.
    pub fn new(
        name: impl Into<String>,
        rule: impl Into<String>,
        reason: impl Into<String>,
        owner: impl Into<String>,
        expires: jiff::civil::Date,
    ) -> Self {
        Self {
            name: name.into(),
            rule: rule.into(),
            tenants: None,
            budget: Budget::default(),
            reason: reason.into(),
            owner: owner.into(),
            expires,
        }
    }
}

impl BacktestConfig {
    /// The bundled default: `[backtest]` and `[budget]` with the defaults of
    /// `specs/backtest.md`, Keys, and no overrides or exceptions.
    pub fn bundled() -> Self {
        Self {
            backtest: Settings::default(),
            budget: Budget::bundled(),
            overrides: Vec::new(),
            exceptions: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn levels_are_ordered_off_info_warning_error() {
        assert!(Level::Off < Level::Info);
        assert!(Level::Info < Level::Warning);
        assert!(Level::Warning < Level::Error);
        assert!(Level::Error > Level::Off);
        assert_eq!(Level::ALL.iter().copied().max(), Some(Level::Error));
        assert_eq!(Level::ALL.iter().copied().min(), Some(Level::Off));
        let mut shuffled = [Level::Error, Level::Off, Level::Warning, Level::Info];
        shuffled.sort();
        assert_eq!(shuffled, Level::ALL);
    }

    #[test]
    fn a_level_names_itself_and_parses_back() {
        for (level, name) in Level::ALL
            .into_iter()
            .zip(["off", "info", "warning", "error"])
        {
            assert_eq!(level.name(), name);
            assert_eq!(level.to_string(), name);
            assert_eq!(Level::parse(name), Some(level));
            assert_eq!(
                serde_json::to_string(&level).unwrap(),
                format!("\"{name}\"")
            );
        }
    }

    #[test]
    fn only_the_exact_lower_case_names_parse() {
        for bad in [
            "", "Error", "ERROR", " error", "error ", "fail", "warn", "errors",
        ] {
            assert_eq!(Level::parse(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn the_default_level_is_the_bundled_breach() {
        assert_eq!(Level::default(), Level::Warning);
    }

    #[test]
    fn the_settings_default_is_the_bundled_one() {
        let settings = Settings::default();
        assert_eq!(settings.window_days, 14);
        assert_eq!(settings.max_queries_per_rule, 200);
        assert_eq!(settings.timeout, Duration::from_mins(30));
        assert_eq!(settings.max_exception_days, 90);
    }

    #[test]
    fn the_bundled_budget_reports_and_fails_nothing() {
        let budget = Budget::bundled();
        assert_eq!(budget.daily_mean, Some(5.0));
        assert_eq!(budget.daily_peak, Some(25));
        assert_eq!(budget.max_increase, None);
        assert_eq!(budget.breach, Some(Level::Warning));
        assert_eq!(budget.unmeasured, None);
        assert_eq!(budget.estimated_breach, None);
        assert_eq!(budget.grandfather, Some(true));
    }

    #[test]
    fn a_default_budget_sets_no_key_and_the_bundled_one_sets_some() {
        assert!(Budget::default().is_empty());
        assert!(!Budget::bundled().is_empty());
        let one = Budget {
            max_increase: Some(2.0),
            ..Budget::default()
        };
        assert!(!one.is_empty());
    }

    #[test]
    fn the_bundled_config_has_no_override_and_no_exception() {
        let config = BacktestConfig::bundled();
        assert_eq!(config.budget, Budget::bundled());
        assert_eq!(config.backtest, Settings::default());
        assert!(config.overrides.is_empty());
        assert!(config.exceptions.is_empty());
        assert_eq!(config, BacktestConfig::bundled());
    }

    #[test]
    fn the_default_config_sets_no_budget_key() {
        assert!(BacktestConfig::default().budget.is_empty());
    }

    #[test]
    fn constructors_keep_what_they_are_given_and_set_no_key() {
        let conditions = Conditions {
            severity: Some(vec!["High".into()]),
            ..Conditions::default()
        };
        let entry = Override::new("precise-high", conditions.clone());
        assert_eq!(entry.name, "precise-high");
        assert_eq!(entry.conditions, conditions);
        assert!(entry.budget.is_empty());

        let day = jiff::civil::date(2027, 1, 15);
        let exception = Exception::new(
            "DET-1432",
            "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40",
            "why",
            "soc",
            day,
        );
        assert_eq!(exception.name, "DET-1432");
        assert_eq!(exception.rule, "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40");
        assert_eq!(exception.tenants, None);
        assert_eq!(exception.reason, "why");
        assert_eq!(exception.owner, "soc");
        assert_eq!(exception.expires, day);
        assert!(exception.budget.is_empty());
    }

    #[test]
    fn a_level_deserializes_from_its_name_and_from_nothing_else() {
        for level in Level::ALL {
            let text = format!("\"{}\"", level.name());
            assert_eq!(serde_json::from_str::<Level>(&text).unwrap(), level);
        }
        for bad in ["\"Error\"", "\"fail\"", "1", "null"] {
            assert!(serde_json::from_str::<Level>(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn the_resolved_defaults_are_the_bundled_budgets() {
        assert_eq!(Budget::bundled().daily_mean, Some(DEFAULT_DAILY_MEAN));
        assert_eq!(Budget::bundled().daily_peak, Some(DEFAULT_DAILY_PEAK));
        assert_eq!(Budget::bundled().breach, Some(Level::default()));
    }
}
