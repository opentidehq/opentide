//! `backtest.toml` (`backtest.policy::1.0`, `specs/backtest.md`, The budget
//! file) as data and as a configuration file.
//!
//! - [`BacktestConfig`] and the tables it is made of: the shapes and the
//!   spec's defaults.
//! - [`BacktestConfiguration`] and its tables: the model of one file, read
//!   with `#[derive(FromNode)]` so every error of a file is reported at once,
//!   and the source of the file's JSON Schema (`generate::configuration`).
//! - [`read_layers`]: the files of the layers (the bundled default, the
//!   workspace's, a parent instance's) read, checked with every code that
//!   can be decided from the files alone, and folded into one
//!   [`BacktestConfig`]. Tables merge key by key; `[[overrides]]` and
//!   `[[exceptions]]` merge by `name` but whole, unlike `sharing.toml`'s
//!   blocks: an entry whose name an earlier layer has replaces it in place,
//!   a new name is appended. The check takes today's date as an argument.
//!
//! The codes that need the catalogue or the configuration's tenants
//! (`backtest_unknown_selector`, `backtest_peak_below_mean`,
//! `backtest_exception_overlap`, `backtest_exception_stale`) are decided by
//! `opentide_compile::backtest::catalogue` once a file reads without an error,
//! and reported by `validate` through the host's compile check; the
//! resolution of a budget for one rule on one tenant is
//! `opentide_compile::backtest::budget`.
//!
//! Keys with no default are `Option`s. A key that follows another when it is
//! not set (`unmeasured`, `estimated_breach`: "as `breach`") is `None` here and
//! resolved later, so a layer or an override that did not set it can be told
//! apart from one that set it to the same value.

use std::borrow::Cow;
use std::sync::OnceLock;
use std::time::Duration;

use regex::Regex;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::Serialize;

use super::conditions::merge_by_name;
use super::errors::{ModelError, describe_error, model_errors};
use super::types::NonNegativeInt;
use super::{Severity, codes, repr};
use crate::FromNode;
use crate::error::{ErrorKind, ExpectedType, ValueRule};
use crate::from_node::{Context, Shape};
use crate::tree::{Node, Value};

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

impl Conditions {
    /// The same conditions as the matcher that `lint.toml` shares reads them
    /// ([`conditions::applies`](super::conditions::applies)).
    // unproved(pending #5281)
    pub fn shared(&self) -> super::conditions::Conditions {
        let list = |values: &Option<Vec<String>>| {
            values.as_ref().map(|values| {
                values
                    .iter()
                    .map(|value| super::conditions::text(value))
                    .collect()
            })
        };
        super::conditions::Conditions {
            platforms: list(&self.platforms),
            tenants: list(&self.tenants),
            severity: list(&self.severity),
            status: list(&self.status),
            flags: list(&self.flags),
            ..super::conditions::Conditions::default()
        }
    }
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

impl JsonSchema for Level {
    fn schema_name() -> Cow<'static, str> {
        "BacktestLevel".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({
            "type": "string",
            "enum": ["off", "info", "warning", "error"],
            "description": "off < info < warning < error: what a result does to the check."
        })
    }
}

impl FromNode for Level {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let text = String::from_node(node, cx)?;
        let level = Self::parse(&text);
        if level.is_none() {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::NotLiteral),
                "expected one of \"error\", \"warning\", \"info\" or \"off\"",
                node,
            );
        }
        level
    }

    fn shape() -> Shape {
        Shape::String
    }
}

// --- the file's value types ----------------------------------------------------------------

/// The most days a `window` may span.
pub const MAX_WINDOW_DAYS: u32 = 90;

/// A duration as `backtest.toml` writes it: a positive whole number and a
/// unit, `m`, `h` or `d` (`"30m"`, `"1h"`, `"14d"`); `None` for any other
/// text (no sign, no zero, no blanks, one unit, no ISO 8601).
pub fn parse_duration(text: &str) -> Option<Duration> {
    let unit = text.chars().next_back()?;
    let digits = text.get(..text.len() - unit.len_utf8())?;
    if !digits.starts_with(|digit: char| ('1'..='9').contains(&digit))
        || !digits.bytes().all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    let amount: u64 = digits.parse().ok()?;
    let seconds = match unit {
        'm' => 60,
        'h' => 3600,
        'd' => 86_400,
        _ => return None,
    };
    amount.checked_mul(seconds).map(Duration::from_secs)
}

/// `window`: whole days, 1 to [`MAX_WINDOW_DAYS`] (`"14d"`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Window(pub u32);

impl Window {
    /// The days `text` names (`"14d"`): hours and minutes are not whole days
    /// here, and a window outside 1 to 90 days is not one.
    pub fn parse(text: &str) -> Option<Self> {
        let days = text.strip_suffix('d')?;
        // The duration grammar first: `"+7d"`, `"07d"` and `"0d"` are not one.
        parse_duration(text)?;
        let days: u32 = days.parse().ok()?;
        (1..=MAX_WINDOW_DAYS).contains(&days).then_some(Self(days))
    }
}

impl Serialize for Window {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(&format_args!("{}d", self.0))
    }
}

impl FromNode for Window {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let text = String::from_node(node, cx)?;
        let window = Self::parse(&text);
        if window.is_none() {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::Invalid),
                "expected whole days from \"1d\" to \"90d\"",
                node,
            );
        }
        window
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for Window {
    fn schema_name() -> Cow<'static, str> {
        "BacktestWindow".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "string", "pattern": "^([1-9]|[1-8][0-9]|90)d$"})
    }
}

/// `timeout`: a positive whole number and `m`, `h` or `d` (`"30m"`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Timeout(pub Duration);

impl Serialize for Timeout {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let seconds = self.0.as_secs();
        let (amount, unit) = if seconds.is_multiple_of(86_400) {
            (seconds / 86_400, 'd')
        } else if seconds.is_multiple_of(3600) {
            (seconds / 3600, 'h')
        } else {
            (seconds / 60, 'm')
        };
        serializer.collect_str(&format_args!("{amount}{unit}"))
    }
}

impl FromNode for Timeout {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let text = String::from_node(node, cx)?;
        let timeout = parse_duration(&text).map(Self);
        if timeout.is_none() {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::Invalid),
                "expected a positive whole number and m, h or d, such as \"30m\"",
                node,
            );
        }
        timeout
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for Timeout {
    fn schema_name() -> Cow<'static, str> {
        "BacktestTimeout".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "string", "pattern": "^[1-9][0-9]*[mhd]$"})
    }
}

/// A whole number from `MIN` to `MAX`: `expected_integer`, then
/// `below_minimum` or `invalid_value`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct Bounded<const MIN: u32, const MAX: u32>(pub u32);

impl<const MIN: u32, const MAX: u32> FromNode for Bounded<MIN, MAX> {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let number = i64::from_node(node, cx)?;
        match u32::try_from(number) {
            Ok(number) if (MIN..=MAX).contains(&number) => Some(Self(number)),
            _ => {
                // A number from `MIN` up that is not taken is over `MAX` (or past `u32`).
                cx.error(
                    if (i64::from(MIN)..).contains(&number) {
                        ErrorKind::InvalidValue(ValueRule::Invalid)
                    } else {
                        ErrorKind::InvalidValue(ValueRule::BelowMinimum)
                    },
                    format!("must be a whole number from {MIN} to {MAX}"),
                    node,
                );
                None
            }
        }
    }

    fn shape() -> Shape {
        Shape::Integer
    }
}

impl<const MIN: u32, const MAX: u32> JsonSchema for Bounded<MIN, MAX> {
    fn schema_name() -> Cow<'static, str> {
        format!("BacktestInteger_{MIN}_{MAX}").into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "integer", "minimum": MIN, "maximum": MAX})
    }
}

/// `max_queries_per_rule`: at least 1.
pub type MaxQueries = Bounded<1, { u32::MAX }>;
/// `max_exception_days`: 1 to 365.
pub type ExceptionDays = Bounded<1, 365>;

/// A number from 0 (`daily_mean`, `max_increase`): an integer or a float,
/// finite (never `nan` or `inf`) and never below 0.
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
#[serde(transparent)]
pub struct NonNegativeNumber(pub f64);

impl FromNode for NonNegativeNumber {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let number = f64::from_node(node, cx)?;
        // `specs/backtest.md` 1.3: a limit is a finite number. `nan` is below
        // nothing and above nothing, `inf` never breaches and has no JSON
        // Schema form: both are `backtest_invalid_value`.
        if number.is_finite() && number >= 0.0 {
            return Some(Self(number));
        }
        cx.error(
            ErrorKind::InvalidValue(ValueRule::BelowMinimum),
            "must be a finite number from 0",
            node,
        );
        None
    }

    fn shape() -> Shape {
        Shape::Number
    }
}

impl JsonSchema for NonNegativeNumber {
    fn schema_name() -> Cow<'static, str> {
        "NonNegativeNumber".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "number", "minimum": 0})
    }
}

/// `name`, `reason` or `owner`: a string with something in it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct NonBlank(pub String);

impl FromNode for NonBlank {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let text = String::from_node(node, cx)?;
        if text.trim().is_empty() {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::TextTooShort),
                "must not be empty or blank",
                node,
            );
            return None;
        }
        Some(Self(text))
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for NonBlank {
    fn schema_name() -> Cow<'static, str> {
        "NonBlankString".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "string", "pattern": "\\S"})
    }
}

fn rule_uuid_pattern() -> &'static Regex {
    static REGEX: OnceLock<Regex> = OnceLock::new();
    super::types::compiled(
        &REGEX,
        "^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$",
    )
}

/// `rule`: one rule's UUID, lower-case and hyphenated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct RuleUuid(pub String);

impl FromNode for RuleUuid {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let text = String::from_node(node, cx)?;
        if !rule_uuid_pattern().is_match(&text) {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::PatternMismatch),
                "expected a lower-case UUID (8-4-4-4-12 hexadecimal digits)",
                node,
            );
            return None;
        }
        Some(Self(text))
    }

    fn shape() -> Shape {
        Shape::String
    }
}

impl JsonSchema for RuleUuid {
    fn schema_name() -> Cow<'static, str> {
        "RuleUuid".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({
            "type": "string",
            "pattern": "^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$"
        })
    }
}

/// `expires`: a TOML date (`2027-01-15`), without a time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpiryDate(pub jiff::civil::Date);

impl Serialize for ExpiryDate {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(&self.0)
    }
}

impl FromNode for ExpiryDate {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        // A TOML local date is ten characters; a date with a time or an
        // offset is a datetime, which `expires` does not take.
        if let Value::Datetime(text) = node.value()
            && text.len() == 10
            && let Ok(date) = text.parse::<jiff::civil::Date>()
        {
            return Some(Self(date));
        }
        cx.error(
            ErrorKind::InvalidType(ExpectedType::String),
            "expected a date, such as 2027-01-15",
            node,
        );
        None
    }

    fn shape() -> Shape {
        Shape::Any
    }
}

impl JsonSchema for ExpiryDate {
    fn schema_name() -> Cow<'static, str> {
        "BacktestDate".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "string", "format": "date"})
    }
}

/// A condition's values: at least one (an empty list matches nothing).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct ConditionList(pub Vec<String>);

impl FromNode for ConditionList {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let items = Vec::<String>::from_node(node, cx)?;
        if items.is_empty() {
            cx.error(
                ErrorKind::InvalidValue(ValueRule::TooFewItems),
                "an empty list matches nothing: name at least one value",
                node,
            );
            return None;
        }
        Some(Self(items))
    }

    fn shape() -> Shape {
        Vec::<String>::shape()
    }
}

impl JsonSchema for ConditionList {
    fn schema_name() -> Cow<'static, str> {
        "BacktestConditionList".into()
    }

    fn inline_schema() -> bool {
        true
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        json_schema!({"type": "array", "items": {"type": "string"}, "minItems": 1})
    }
}

// --- the file's model ------------------------------------------------------------------------

/// `[backtest]`: how much to measure.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct BacktestTable {
    /// Length of the window: whole days, `"1d"` to `"90d"`. Default `"14d"`.
    #[serde(default)]
    pub window: Option<Window>,
    /// Queries per rule per tenant before runs are sampled; at least 1.
    /// Default 200.
    #[serde(default)]
    pub max_queries_per_rule: Option<MaxQueries>,
    /// Wall-clock bound for the whole command: a positive whole number and
    /// `m`, `h` or `d`. Default `"30m"`.
    #[serde(default)]
    pub timeout: Option<Timeout>,
    /// The furthest an exception's `expires` may be from today, 1 to 365.
    /// Default 90.
    #[serde(default)]
    pub max_exception_days: Option<ExceptionDays>,
}

/// `[budget]`: the limits of every rule on every tenant, unless an override
/// or an exception says otherwise.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct BudgetTable {
    /// Mean alerts a day over the window, from 0. Default 5.
    #[serde(default)]
    pub daily_mean: Option<NonNegativeNumber>,
    /// Alerts on the busiest whole UTC day, a whole number from 0. Default 25.
    #[serde(default)]
    pub daily_peak: Option<NonNegativeInt>,
    /// Alerts a day a change may add to `daily_mean` over its base, from 0.
    /// Not checked when no table sets it.
    #[serde(default)]
    pub max_increase: Option<NonNegativeNumber>,
    /// The level of a result over this budget. Default `"warning"`.
    #[serde(default)]
    pub breach: Option<Level>,
    /// The level of a result that could not be counted reliably. Default: as
    /// `breach`.
    #[serde(default)]
    pub unmeasured: Option<Level>,
    /// The level of an over-budget estimate, never above `breach`. Default:
    /// as `breach`.
    #[serde(default)]
    pub estimated_breach: Option<Level>,
    /// Hold a rule already over budget on the base to "no worse". Default
    /// `true`.
    #[serde(default)]
    pub grandfather: Option<bool>,
}

/// An override's `conditions`: a result matches when every key set matches,
/// and a key matches when any of its values does. At least one key, each
/// with at least one value.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[schemars(extend("minProperties" = 1))]
pub struct ConditionsTable {
    /// Platform ids.
    #[serde(default)]
    pub platforms: Option<ConditionList>,
    /// Tenant names, on any platform unless `platforms` narrows it.
    #[serde(default)]
    pub tenants: Option<ConditionList>,
    /// `Informational`, `Low`, `Medium`, `High` or `Critical` (exact case).
    #[serde(default)]
    pub severity: Option<ConditionList>,
    /// The block's own status names (`DEVELOPMENT`, `PRODUCTION`, ...).
    #[serde(default)]
    pub status: Option<ConditionList>,
    /// Any one of these flags on the block.
    #[serde(default)]
    pub flags: Option<ConditionList>,
}

/// One `[[overrides]]` entry: budget keys for the results its conditions
/// match, applied in file order.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[schemars(extend("anyOf" = [
    {"required": ["daily_mean"]},
    {"required": ["daily_peak"]},
    {"required": ["max_increase"]},
    {"required": ["breach"]},
    {"required": ["unmeasured"]},
    {"required": ["estimated_breach"]},
    {"required": ["grandfather"]}
]))]
pub struct OverrideEntry {
    /// Unique in the file; names the override in reports and replaces the
    /// entry of the same name in an earlier layer, whole.
    pub name: NonBlank,
    /// Which results it applies to.
    pub conditions: ConditionsTable,
    /// Mean alerts a day, from 0.
    #[serde(default)]
    pub daily_mean: Option<NonNegativeNumber>,
    /// Alerts on the busiest whole UTC day, from 0.
    #[serde(default)]
    pub daily_peak: Option<NonNegativeInt>,
    /// Alerts a day a change may add to `daily_mean`, from 0.
    #[serde(default)]
    pub max_increase: Option<NonNegativeNumber>,
    /// The level of a result over this budget.
    #[serde(default)]
    pub breach: Option<Level>,
    /// The level of a result that could not be counted reliably.
    #[serde(default)]
    pub unmeasured: Option<Level>,
    /// The level of an over-budget estimate, never above `breach`.
    #[serde(default)]
    pub estimated_breach: Option<Level>,
    /// Hold a rule already over budget on the base to "no worse".
    #[serde(default)]
    pub grandfather: Option<bool>,
}

/// One `[[exceptions]]` entry: a reviewed, expiring budget for one rule.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[schemars(extend("anyOf" = [
    {"required": ["daily_mean"]},
    {"required": ["daily_peak"]},
    {"required": ["max_increase"]},
    {"required": ["breach"]},
    {"required": ["unmeasured"]},
    {"required": ["estimated_breach"]},
    {"required": ["grandfather"]}
]))]
pub struct ExceptionEntry {
    /// Unique in the file; a ticket id works well. Replaces the entry of the
    /// same name in an earlier layer, whole.
    pub name: NonBlank,
    /// One rule's UUID, lower-case.
    pub rule: RuleUuid,
    /// Narrows the exception to these tenants; every tenant when absent.
    #[serde(default)]
    pub tenants: Option<Vec<String>>,
    /// Mean alerts a day while the exception lasts, from 0.
    #[serde(default)]
    pub daily_mean: Option<NonNegativeNumber>,
    /// Alerts on the busiest whole UTC day while the exception lasts, from 0.
    #[serde(default)]
    pub daily_peak: Option<NonNegativeInt>,
    /// Alerts a day a change may add to `daily_mean`, from 0.
    #[serde(default)]
    pub max_increase: Option<NonNegativeNumber>,
    /// The level of a result over this budget; `"off"` lifts every limit.
    #[serde(default)]
    pub breach: Option<Level>,
    /// The level of a result that could not be counted reliably.
    #[serde(default)]
    pub unmeasured: Option<Level>,
    /// The level of an over-budget estimate, never above `breach`.
    #[serde(default)]
    pub estimated_breach: Option<Level>,
    /// Hold a rule already over budget on the base to "no worse".
    #[serde(default)]
    pub grandfather: Option<bool>,
    /// Why the volume is acceptable.
    pub reason: NonBlank,
    /// Who answers for it.
    pub owner: NonBlank,
    /// The last day it applies, at most `max_exception_days` from today.
    pub expires: ExpiryDate,
}

/// One `backtest.toml` file (`backtest.policy::1.0`).
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct BacktestConfiguration {
    /// How much to measure.
    #[serde(default)]
    pub backtest: BacktestTable,
    /// The default budget.
    #[serde(default)]
    pub budget: BudgetTable,
    /// Budgets for the results their conditions match, applied top to bottom.
    #[serde(default)]
    pub overrides: Vec<OverrideEntry>,
    /// Reviewed, expiring budgets for single rules.
    #[serde(default)]
    pub exceptions: Vec<ExceptionEntry>,
}

/// The budget keys the three tables carry, in the spec's order.
pub const BUDGET_KEYS: [&str; 7] = [
    "daily_mean",
    "daily_peak",
    "max_increase",
    "breach",
    "unmeasured",
    "estimated_breach",
    "grandfather",
];

macro_rules! budget_of {
    ($table:expr) => {
        Budget {
            daily_mean: $table.daily_mean.map(|number| number.0),
            daily_peak: $table
                .daily_peak
                .and_then(|number| u64::try_from(number.0).ok()),
            max_increase: $table.max_increase.map(|number| number.0),
            breach: $table.breach,
            unmeasured: $table.unmeasured,
            estimated_breach: $table.estimated_breach,
            grandfather: $table.grandfather,
        }
    };
}

impl BudgetTable {
    /// The keys the table sets.
    pub fn budget(&self) -> Budget {
        budget_of!(self)
    }
}

impl OverrideEntry {
    /// The entry as data.
    pub fn to_override(&self) -> Override {
        let list = |list: &Option<ConditionList>| list.as_ref().map(|list| list.0.clone());
        Override {
            name: self.name.0.clone(),
            conditions: Conditions {
                platforms: list(&self.conditions.platforms),
                tenants: list(&self.conditions.tenants),
                severity: list(&self.conditions.severity),
                status: list(&self.conditions.status),
                flags: list(&self.conditions.flags),
            },
            budget: budget_of!(self),
        }
    }
}

impl ExceptionEntry {
    /// The entry as data.
    pub fn to_exception(&self) -> Exception {
        Exception {
            name: self.name.0.clone(),
            rule: self.rule.0.clone(),
            tenants: self.tenants.clone(),
            budget: budget_of!(self),
            reason: self.reason.0.clone(),
            owner: self.owner.0.clone(),
            expires: self.expires.0,
        }
    }
}

impl BacktestTable {
    /// `settings` with the keys this table sets replaced.
    #[must_use]
    pub fn over(&self, mut settings: Settings) -> Settings {
        if let Some(window) = self.window {
            settings.window_days = window.0;
        }
        if let Some(queries) = self.max_queries_per_rule {
            settings.max_queries_per_rule = queries.0;
        }
        if let Some(timeout) = self.timeout {
            settings.timeout = timeout.0;
        }
        if let Some(days) = self.max_exception_days {
            settings.max_exception_days = days.0;
        }
        settings
    }
}

impl Budget {
    /// This budget with every key `top` sets replaced: the tables of a later
    /// layer merge onto an earlier one key by key.
    #[must_use]
    pub fn over(self, top: Self) -> Self {
        Self {
            daily_mean: top.daily_mean.or(self.daily_mean),
            daily_peak: top.daily_peak.or(self.daily_peak),
            max_increase: top.max_increase.or(self.max_increase),
            breach: top.breach.or(self.breach),
            unmeasured: top.unmeasured.or(self.unmeasured),
            estimated_breach: top.estimated_breach.or(self.estimated_breach),
            grandfather: top.grandfather.or(self.grandfather),
        }
    }
}

// --- reading layers --------------------------------------------------------------------------

/// Today's date in UTC. A host calls it at its edge (the command line, the
/// language server) and passes the date on: [`read_layers`] never reads the
/// clock, so a test pins the day.
pub fn today_utc() -> jiff::civil::Date {
    jiff::tz::Offset::UTC
        .to_datetime(jiff::Timestamp::now())
        .date()
}

/// One finding of [`read_layers`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BacktestIssue {
    /// The code (`backtest_*`).
    pub code: &'static str,
    /// `error`, or `warning` for `backtest_exception_expired`.
    pub severity: Severity,
    /// What is wrong.
    pub message: String,
    /// The layer whose file holds it: its position in the layers handed to
    /// [`read_layers`]. For an entry that replaced an earlier one, the layer
    /// of the entry that stands.
    pub layer: usize,
    /// The key path in that layer's file, list indexes as decimal strings;
    /// empty for the whole file.
    pub field_path: Vec<String>,
}

/// The layers read: the folded configuration, and every finding.
#[derive(Debug, Clone, PartialEq)]
pub struct Read {
    /// The layers folded into one file; `None` when a finding is an error.
    pub config: Option<BacktestConfig>,
    /// The findings, layer by layer: each layer's, then its date findings.
    pub issues: Vec<BacktestIssue>,
}

impl Read {
    /// Whether a finding is an error.
    pub fn failed(&self) -> bool {
        self.issues
            .iter()
            .any(|issue| issue.severity == Severity::Error)
    }
}

fn issue(
    code: &'static str,
    severity: Severity,
    layer: usize,
    path: &[&str],
    message: String,
) -> BacktestIssue {
    BacktestIssue {
        code,
        severity,
        message,
        layer,
        field_path: path.iter().map(|part| (*part).to_owned()).collect(),
    }
}

/// `[[overrides]] #2`, `[budget]` or the like: where a path is, for a message.
fn place(path: &[String]) -> String {
    match path {
        [] => "the file".to_owned(),
        [array, index, ..] if matches!(array.as_str(), "overrides" | "exceptions") => {
            match index.parse::<usize>() {
                Ok(index) => format!("[[{array}]] #{}", index + 1),
                Err(_) => format!("[[{array}]]"),
            }
        }
        [table, ..] => format!("[{table}]"),
    }
}

/// The part of `path` inside its table or entry, as TOML names it:
/// `breach`, `conditions.severity[0]`; empty for the table or entry itself.
fn key_path(path: &[String]) -> String {
    let inside = match path {
        [array, index, rest @ ..]
            if matches!(array.as_str(), "overrides" | "exceptions")
                && index.parse::<usize>().is_ok() =>
        {
            rest
        }
        [_, rest @ ..] => rest,
        [] => &[],
    };
    let mut text = String::new();
    for part in inside {
        if part.parse::<usize>().is_ok() {
            text.push_str(&format!("[{part}]"));
        } else {
            if !text.is_empty() {
                text.push('.');
            }
            text.push_str(part);
        }
    }
    text
}

/// The node at `path` (keys, and list indexes as decimal strings).
fn node_at<'n>(document: Node<'n>, path: &[String]) -> Option<Node<'n>> {
    let mut node = document;
    for part in path {
        node = match (part.parse::<usize>(), node.value()) {
            (Ok(index), Value::Seq(items)) => items.get(index)?,
            _ => node.get(part)?,
        };
    }
    Some(node)
}

/// The value at `path` as a message shows it, cut at 60 characters: nothing
/// in `backtest.toml` is a secret, so a message may repeat what is wrong.
fn shown_value(document: Node<'_>, path: &[String]) -> Option<String> {
    let node = node_at(document, path)?;
    let text = match node.value() {
        // TOML's spelling, not YAML's `.inf`: Rust writes an infinity as
        // `inf` and `-inf` already, but a NaN as `NaN`.
        Value::Float(number) if number.is_nan() => "nan".to_owned(),
        Value::Float(number) if number.is_infinite() => number.to_string(),
        _ => repr::node(node),
    };
    Some(if text.chars().count() > 60 {
        let cut: String = text.chars().take(57).collect();
        format!("{cut}...")
    } else {
        text
    })
}

/// What a model error says, naming the key and the value it is about:
/// `[budget] breach = "fail": expected one of ...`.
fn model_message(document: Node<'_>, error: &ModelError) -> String {
    let place = place(&error.path);
    let Some(key) = error.path.last() else {
        return format!("{place}: {}.", describe_error(error.kind, &error.message));
    };
    match error.kind {
        ErrorKind::UnknownKey => format!("{place}: unknown key {}.", repr::quote(key)),
        ErrorKind::Missing => format!("{place}: missing {key}."),
        _ => {
            let at = key_path(&error.path);
            let at = if at.is_empty() {
                place
            } else {
                format!("{place} {at}")
            };
            let detail = describe_error(error.kind, &error.message);
            match shown_value(document, &error.path) {
                Some(value) => format!("{at} = {value}: {detail}."),
                None => format!("{at}: {detail}."),
            }
        }
    }
}

/// The code of a model error of `backtest.toml`.
fn code_of(error: &ModelError) -> &'static str {
    let path: Vec<&str> = error.path.iter().map(String::as_str).collect();
    match (error.kind, path.as_slice()) {
        (ErrorKind::UnknownKey, _) => codes::BACKTEST_UNKNOWN_KEY,
        (ErrorKind::Missing, ["overrides", _, _]) => codes::BACKTEST_MISSING_KEY,
        (ErrorKind::Missing, ["exceptions", _, "name" | "rule"]) => codes::BACKTEST_MISSING_KEY,
        (ErrorKind::Missing, ["exceptions", _, _]) => codes::BACKTEST_EXCEPTION_INCOMPLETE,
        (ErrorKind::InvalidValue(ValueRule::TooFewItems), ["overrides", _, "conditions", _]) => {
            codes::BACKTEST_EMPTY_CONDITIONS
        }
        _ => codes::BACKTEST_INVALID_VALUE,
    }
}

/// The findings of one layer that its model cannot state, from the nodes:
/// a name used twice, an override with no condition or no budget key, an
/// exception with no budget key. They are read whether or not the model
/// converted, so one run reports every fault.
fn node_issues(document: Node<'_>, layer: usize, out: &mut Vec<BacktestIssue>) {
    for array in ["overrides", "exceptions"] {
        let Some(entries) = document.get(array).and_then(Node::items) else {
            continue;
        };
        let mut names: Vec<&str> = Vec::new();
        for (index, entry) in entries.iter().enumerate() {
            let at = index.to_string();
            let place = format!("[[{array}]] #{}", index + 1);
            if let Some(name) = entry.get("name").and_then(Node::as_str) {
                if names.contains(&name) {
                    out.push(issue(
                        codes::BACKTEST_DUPLICATE_NAME,
                        Severity::Error,
                        layer,
                        &[array, &at, "name"],
                        format!(
                            "{place}: name {} is used by an earlier [[{array}]] entry of the \
                             same file.",
                            repr::quote(name)
                        ),
                    ));
                }
                names.push(name);
            }
            let Value::Map(keys) = entry.value() else {
                continue;
            };
            let sets_a_budget_key = keys.iter().any(|key| {
                key.key
                    .as_str()
                    .is_some_and(|key| BUDGET_KEYS.contains(&key))
            });
            if array == "overrides" {
                if let Some(conditions) = entry.get("conditions")
                    && matches!(conditions.value(), Value::Map(set) if set.is_empty())
                {
                    out.push(issue(
                        codes::BACKTEST_EMPTY_CONDITIONS,
                        Severity::Error,
                        layer,
                        &[array, &at, "conditions"],
                        format!(
                            "{place}: conditions is empty, which matches nothing. Name a \
                             platform, tenant, severity, status or flag; [budget] is the \
                             match-all."
                        ),
                    ));
                }
                if !sets_a_budget_key {
                    out.push(issue(
                        codes::BACKTEST_EMPTY_CONDITIONS,
                        Severity::Error,
                        layer,
                        &[array, &at],
                        format!("{place}: sets no budget key, so it changes nothing."),
                    ));
                }
            } else if !sets_a_budget_key {
                out.push(issue(
                    codes::BACKTEST_EXCEPTION_INCOMPLETE,
                    Severity::Error,
                    layer,
                    &[array, &at],
                    format!(
                        "{place}: sets no budget key (daily_mean, daily_peak, max_increase, \
                         breach, unmeasured, estimated_breach or grandfather)."
                    ),
                ));
            }
        }
    }
}

/// One layer: the model's errors and the node checks as findings, and the
/// model when there are none.
fn read_layer(
    document: Node<'_>,
    layer: usize,
    out: &mut Vec<BacktestIssue>,
) -> Option<BacktestConfiguration> {
    let before = out.len();
    let mut cx = Context::new();
    let model = BacktestConfiguration::from_node(document, &mut cx);
    let errors = cx.into_errors();
    if !errors.is_empty() {
        for error in model_errors(&errors) {
            out.push(BacktestIssue {
                code: code_of(&error),
                severity: Severity::Error,
                message: model_message(document, &error),
                layer,
                field_path: error.path,
            });
        }
    }
    node_issues(document, layer, out);
    let clean = !out[before..]
        .iter()
        .any(|found| found.severity == Severity::Error);
    model.filter(|_| clean)
}

/// Reads `layers`, the parsed `backtest.toml` documents in order (the
/// bundled default first, then the workspace's, then a parent instance's),
/// checks each with every code a file decides on its own, and folds the ones
/// that hold no error. A layer's own faults never hide another's, nor its
/// own date findings: those are read from its nodes, against `today` (UTC)
/// and the layers' last valid `max_exception_days`.
// unproved(pending #5281)
pub fn read_layers(layers: &[Node<'_>], today: jiff::civil::Date) -> Read {
    let mut issues = Vec::new();
    let mut settings = Settings::default();
    let mut budget = Budget::default();
    let mut overrides: Vec<Override> = Vec::new();
    let mut exceptions: Vec<Exception> = Vec::new();
    let max_days = max_exception_days(layers);
    for (layer, document) in layers.iter().enumerate() {
        let model = read_layer(*document, layer, &mut issues);
        date_issues(layers, layer, max_days, today, &mut issues);
        let Some(model) = model else {
            continue;
        };
        settings = model.backtest.over(settings);
        budget = budget.over(model.budget.budget());
        // An entry replaces the one of its name in place, or is appended
        // (`specs/backtest.md`, Layers and trust).
        let own = model.overrides.iter().map(OverrideEntry::to_override);
        overrides = merge_by_name(overrides, own.collect(), |entry| &entry.name);
        let own = model.exceptions.iter().map(ExceptionEntry::to_exception);
        exceptions = merge_by_name(exceptions, own.collect(), |entry| &entry.name);
    }
    let failed = issues.iter().any(|found| found.severity == Severity::Error);
    Read {
        config: (!failed).then_some(BacktestConfig {
            backtest: settings,
            budget,
            overrides,
            exceptions,
        }),
        issues,
    }
}

/// The `max_exception_days` the layers leave, read from their nodes: the last
/// value that is a whole number from 1 to 365 (a layer with another fault
/// still sets it), else the bundled 90.
fn max_exception_days(layers: &[Node<'_>]) -> u32 {
    layers
        .iter()
        .filter_map(|layer| {
            let Value::Int(days) = layer.get("backtest")?.get("max_exception_days")?.value() else {
                return None;
            };
            u32::try_from(days)
                .ok()
                .filter(|days| (1..=365).contains(days))
        })
        .next_back()
        .unwrap_or_else(|| Settings::default().max_exception_days)
}

/// Whether a layer after `layer` has an exception named `name`: it replaces
/// that of `layer`, which then applies to nothing.
fn replaced_later(layers: &[Node<'_>], layer: usize, name: &str) -> bool {
    layers.get(layer + 1..).is_some_and(|later| {
        later.iter().any(|document| {
            document
                .get("exceptions")
                .and_then(Node::items)
                .is_some_and(|items| {
                    items
                        .iter()
                        .any(|item| item.get("name").and_then(Node::as_str) == Some(name))
                })
        })
    })
}

/// The findings about `expires` of the exceptions of `layers[layer]` that
/// stand (no later layer replaces them): at most one each. `expires` is the
/// last day an exception applies, so the day it names is neither expired nor
/// too far, and `max_days` days from `today` is allowed. An `expires` that is
/// not a date is the model's finding, not this check's.
fn date_issues(
    layers: &[Node<'_>],
    layer: usize,
    max_days: u32,
    today: jiff::civil::Date,
    out: &mut Vec<BacktestIssue>,
) {
    let Some(entries) = layers
        .get(layer)
        .and_then(|document| document.get("exceptions"))
        .and_then(Node::items)
    else {
        return;
    };
    for (index, entry) in entries.iter().enumerate() {
        let name = entry.get("name").and_then(Node::as_str);
        if name.is_some_and(|name| replaced_later(layers, layer, name)) {
            continue;
        }
        let Some(Value::Datetime(text)) = entry.get("expires").map(Node::value) else {
            continue;
        };
        let Ok(expires) = text.parse::<jiff::civil::Date>() else {
            continue;
        };
        if text.len() != 10 {
            continue;
        }
        let at = index.to_string();
        let path = ["exceptions", at.as_str(), "expires"];
        let place = format!("[[exceptions]] #{}", index + 1);
        let which = name.map_or_else(
            || "exception".to_owned(),
            |name| format!("exception {}", repr::quote(name)),
        );
        if expires < today {
            out.push(issue(
                codes::BACKTEST_EXCEPTION_EXPIRED,
                Severity::Warning,
                layer,
                &path,
                format!("{place}: {which} expired on {expires}, so it no longer applies."),
            ));
        } else if expires
            .since(today)
            .is_ok_and(|away| i64::from(away.get_days()) > i64::from(max_days))
        {
            out.push(issue(
                codes::BACKTEST_EXCEPTION_TOO_LONG,
                Severity::Error,
                layer,
                &path,
                format!(
                    "{place}: {which} expires on {expires}, more than max_exception_days \
                     ({max_days}) after today ({today})."
                ),
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each condition of an entry reaches the matcher that `lint.toml` shares,
    /// under its own key.
    #[test]
    fn the_shared_matcher_gets_every_condition() {
        use crate::configuration::conditions::{Conditions as Shared, text};
        let own = |value: &str| Some(vec![value.to_owned()]);
        let conditions = Conditions {
            platforms: own("sentinel"),
            tenants: own("emea"),
            severity: own("High"),
            status: own("PRODUCTION"),
            flags: own("noisy"),
        };
        let list = |value: &str| Some(vec![text(value)]);
        assert_eq!(
            conditions.shared(),
            Shared {
                platforms: list("sentinel"),
                tenants: list("emea"),
                severity: list("High"),
                status: list("PRODUCTION"),
                flags: list("noisy"),
                ..Shared::default()
            }
        );
    }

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

    #[test]
    fn today_is_the_clocks_utc_date() {
        let utc = |at: jiff::Timestamp| jiff::tz::Offset::UTC.to_datetime(at).date();
        let before = utc(jiff::Timestamp::now());
        let today = today_utc();
        let after = utc(jiff::Timestamp::now());
        assert!(
            before <= today && today <= after,
            "{before} <= {today} <= {after}"
        );
        assert!(today > jiff::civil::date(2026, 1, 1), "{today}");
    }

    fn path(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|part| (*part).to_owned()).collect()
    }

    #[test]
    fn a_key_path_is_what_lies_inside_the_table_or_entry() {
        assert_eq!(key_path(&path(&[])), "");
        assert_eq!(key_path(&path(&["budget"])), "");
        assert_eq!(key_path(&path(&["budget", "breach"])), "breach");
        assert_eq!(
            key_path(&path(&["overrides", "2", "conditions", "severity", "0"])),
            "conditions.severity[0]"
        );
        assert_eq!(key_path(&path(&["exceptions", "0"])), "");
        assert_eq!(key_path(&path(&["exceptions", "1", "until"])), "until");
    }

    /// Only a list's own index is skipped: for another table, or for a list
    /// whose second part is not an index, the second part is a key.
    #[test]
    fn a_key_path_skips_an_index_only_after_overrides_or_exceptions() {
        assert_eq!(key_path(&path(&["budget", "0", "a"])), "[0].a");
        assert_eq!(key_path(&path(&["overrides", "x", "a"])), "x.a");
        assert_eq!(key_path(&path(&["exceptions", "x"])), "x");
    }
}
