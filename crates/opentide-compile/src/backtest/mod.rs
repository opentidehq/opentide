//! The offline core of `opentide backtest` (`specs/backtest.md` 1.0; RFC 0023;
//! epic #3632): what a rule's block says about when it runs and what it raises
//! as an alert, a simulator from the rows a query returned to the alerts the
//! platform would have raised, the budget a result is held to and the gate
//! that grades it.
//!
//! **Everything here is I/O-free.** Nothing reads a tenant, a clock or a file:
//! the connectors fetch (`opentide_connectors::backtest`), the planner and the
//! executor live there too (decision D1), and the command line reports.
//!
//! This is the scaffold (issue 00): the shared types, the final signatures,
//! and empty modules the later issues fill, one file each. A function a later
//! issue fills returns [`NotModelled`], never `todo!`, never a panic.
//!
//! | Module | Holds | Filled by |
//! |---|---|---|
//! | [`window`] | [`Window`] (whole UTC days) | 00 |
//! | [`schedule`] | [`Schedule`], [`Run`], [`Runs`] | 04 (the runs) |
//! | [`alert_model`] | [`AlertModel`] and its parts | 00 |
//! | [`observation`] | [`Observation`], [`Alert`], [`Daily`], [`Peak`] | 00 |
//! | [`result`] | [`Status`], [`LowerBound`], [`Note`], [`PlanKind`], [`Measurement`], [`BacktestResult`] | 00 |
//! | [`budget_types`] | [`ResolvedBudget`], [`Source`], [`RuleFacts`] | 00 |
//! | [`extract`] | a block's schedule and alert model, one file per platform | 04a to 04c |
//! | [`simulate`] | rows to alerts; `signal` and `correlate` | 05a, 05b |
//! | [`sample`] | a sample of runs extrapolated to the window, with its 90% interval | 08 |
//! | [`exclusions`] | what each exclusion of a rule removed | #4467 |
//! | [`budget`] | `resolve` | 02 |
//! | [`catalogue`] | `validate`'s catalogue checks of `backtest.toml` | 02 |
//! | [`gate`] | `grade`, `exit_code` | 03 |

/// An enum of names: the variants, [`name`](#method.name) (the spelling
/// `--json` and `backtest.toml` use), `parse` (its inverse, exact), `ALL` (in
/// declaration order), `Display`, `Serialize` and `Deserialize`.
macro_rules! string_enum {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $($(#[$vmeta:meta])* $variant:ident => $text:literal),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        $vis enum $name {
            $($(#[$vmeta])* $variant),+
        }

        impl $name {
            /// Every variant, in declaration order.
            pub const ALL: &'static [Self] = &[$(Self::$variant),+];

            /// Its name, as the report spells it.
            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $text),+
                }
            }

            /// The variant named `name` (exact); `None` for any other text.
            pub fn parse(name: &str) -> Option<Self> {
                Self::ALL.iter().copied().find(|variant| variant.name() == name)
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(self.name())
            }
        }

        impl serde::Serialize for $name {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.serialize_str(self.name())
            }
        }

        impl<'de> serde::Deserialize<'de> for $name {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let text = String::deserialize(deserializer)?;
                Self::parse(&text).ok_or_else(|| {
                    serde::de::Error::unknown_variant(&text, &[$($text),+])
                })
            }
        }
    };
}

/// A type that prints as the JSON of `to_json` (the one value type, never a
/// `serde_json::Value`): its `Serialize` is that report document. A type the
/// on-disk cache keeps derives `Serialize` and `Deserialize` instead, which are
/// the lossless form; `to_json` is only what a report prints.
macro_rules! serialize_as_json {
    ($($type:ty),+ $(,)?) => {
        $(impl serde::Serialize for $type {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                self.to_json().serialize(serializer)
            }
        })+
    };
}

pub mod alert_model;
pub mod budget;
pub mod budget_types;
pub mod catalogue;
pub mod exclusions;
pub mod extract;
pub mod gate;
pub mod grid;
pub mod keys;
pub mod level;
pub mod observation;
pub mod result;
pub mod sample;
pub mod schedule;
pub mod simulate;
pub mod window;

pub use alert_model::{
    AlertModel, Cap, Comparator, Correlation, Dedup, Guardrail, Past, Suppression, Trigger, Unit,
};
pub use budget_types::{Key, ResolvedBudget, RuleFacts, Source};
pub use extract::{Extracted, Unsupported};
pub use gate::{GateContext, Graded};
pub use observation::{Alert, Daily, Observation, Peak};
pub use opentide_schema::configuration::backtest::Level;
pub use opentide_schema::platforms::{BacktestSupport, Fidelity};
pub use result::{
    BacktestResult, Base, Breach, ExceptionRef, LowerBound, Measurement, Note, PlanKind, Range,
    RuleRef, Sample, SampleInterval, SkipReason, Status,
};
pub use schedule::{Active, Clock, Mask, Run, Runs, Schedule, ScheduleSummary};
pub use simulate::{SimError, Simulated};
pub use window::{Window, WindowError, WindowSpec};

/// What a function that a later issue fills answers until it is filled: a
/// typed "not modelled yet", never a panic.
///
/// `what` names the function (`extract::sentinel`, `gate::grade`), so a caller
/// and a test can tell which stub spoke.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{what} is not modelled yet (backtest epic #3632)")]
pub struct NotModelled {
    /// The function that is not filled in.
    pub what: std::borrow::Cow<'static, str>,
    /// A refusal, not a part that is not filled in: a schedule the backtest
    /// will not place (backtest 1.7), which a host reports as `unsupported`
    /// with `what` as its text.
    refused: bool,
}

impl NotModelled {
    /// The answer of the function named `what`.
    pub const fn new(what: &'static str) -> Self {
        Self {
            what: std::borrow::Cow::Borrowed(what),
            refused: false,
        }
    }

    /// The refusal of a case the backtest does not model, named in `what` (a
    /// zone, a date): it is `unsupported` for the rule, never a part to fill in
    /// (see [`NotModelled::is_refusal`]).
    pub const fn refusal(what: String) -> Self {
        Self {
            what: std::borrow::Cow::Owned(what),
            refused: true,
        }
    }

    /// Whether this is a refusal of a case, reported as `unsupported`, and not a
    /// part that is not filled in yet.
    pub const fn is_refusal(&self) -> bool {
        self.refused
    }
}

#[cfg(test)]
mod tests {
    use super::NotModelled;

    string_enum! {
        /// A sample for the macro.
        enum Sample {
            /// One.
            First => "first",
            /// Two, spelled with an underscore.
            Second => "the_second",
        }
    }

    #[test]
    fn the_macro_names_parses_and_prints_each_variant() {
        assert_eq!(Sample::ALL, &[Sample::First, Sample::Second]);
        assert_eq!(Sample::First.name(), "first");
        assert_eq!(Sample::Second.name(), "the_second");
        assert_eq!(Sample::parse("first"), Some(Sample::First));
        assert_eq!(Sample::parse("the_second"), Some(Sample::Second));
        assert_eq!(Sample::Second.to_string(), "the_second");
        assert_eq!(
            serde_json::to_string(&Sample::Second).unwrap(),
            "\"the_second\""
        );
        assert!(Sample::First < Sample::Second);
        assert_eq!(
            serde_json::from_str::<Sample>("\"the_second\"").unwrap(),
            Sample::Second
        );
    }

    #[test]
    fn the_macro_parses_nothing_but_the_exact_name() {
        for bad in ["", "First", "second", "the_second ", " first", "FIRST"] {
            assert_eq!(Sample::parse(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn the_macro_deserializes_nothing_but_the_exact_name() {
        for bad in ["\"First\"", "\"second\"", "\"\"", "1", "null"] {
            assert!(serde_json::from_str::<Sample>(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn not_modelled_names_the_function_and_says_so() {
        let error = NotModelled::new("gate::grade");
        assert_eq!(error.what, "gate::grade");
        assert_eq!(
            error.to_string(),
            "gate::grade is not modelled yet (backtest epic #3632)"
        );
    }
}
