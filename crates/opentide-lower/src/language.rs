//! A query by the name of its language: which lowering reads it, and how.
//!
//! Verus: out of scope (rule 1): it names functions

use std::fmt;

use crate::session::{Lowered, Refused};
use crate::{cql, datadog, exabeam, falco, kql, s1ql, sigma, spl, yaral};

/// Where a query runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Runs {
    /// As a rule.
    Rule,
    /// As a search: a hunt, or one an analyst types.
    #[default]
    Search,
}

/// What a lowering has to know of a query beside its text.
#[derive(Clone, Default)]
pub struct Given<'a> {
    /// The platform, by the key of its block: `microsoft_defender`.
    pub platform: &'a str,
    /// Where it runs.
    pub runs: Runs,
    /// The columns of its result that the rule around it reads
    /// ([`crate::alert::Alert::columns`]).
    pub reads: Vec<&'a str>,
    /// What a Falco condition's names are.
    pub falco: falco::Definitions,
    /// The saved searches that a CQL query can call.
    pub cql: cql::Definitions,
    /// What is known of the Splunk tenant.
    pub splunk: spl::Context<'a>,
}

/// Why a query has no module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// No lowering reads its language.
    Language(String),
    /// The lowering refuses it.
    Refused(Refused),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Language(name) => write!(f, "opentide has no module for {name} queries"),
            Self::Refused(refused) => refused.fmt(f),
        }
    }
}
impl std::error::Error for Error {}

/// The languages with a lowering, by the names the platform table has for them.
pub const LANGUAGES: &[&str] = &[
    "kql",
    "cql",
    "s1ql",
    "powerquery",
    "exabeam",
    "datadog",
    "yaral",
    "falco",
    "spl",
    "sigma",
];

/// The module of a query in a language of [`LANGUAGES`].
///
/// # Errors
///
/// [`Error::Language`] for another language, and else what its lowering refuses.
pub fn lower(language: &str, query: &str, given: &Given<'_>) -> Result<Lowered, Error> {
    let rule = given.runs == Runs::Rule;
    match language {
        "kql" => {
            let dialect = if given.platform == "microsoft_defender" {
                opentide_kql::Dialect::Defender
            } else {
                opentide_kql::Dialect::Sentinel
            };
            kql::lower_for(query, dialect, &given.reads)
        }
        "cql" => cql::lower(query, &given.cql),
        "s1ql" => s1ql::lower(query),
        "powerquery" => s1ql::lower_search(query),
        "exabeam" => exabeam::lower(
            query,
            if rule {
                opentide_exabeam::Profile::Rule
            } else {
                opentide_exabeam::Profile::Search
            },
        ),
        "datadog" => datadog::lower(
            query,
            if rule {
                opentide_datadog::Profile::Rule
            } else {
                opentide_datadog::Profile::Search
            },
        ),
        "yaral" => yaral::lower(query),
        "falco" => falco::lower(query, &given.falco),
        "spl" => spl::lower(query, &given.splunk),
        "sigma" => sigma::lower(
            query,
            &sigma::Context {
                dialect: opentide_sigma::Dialect::for_platform(given.platform),
                ..sigma::Context::default()
            },
        ),
        other => return Err(Error::Language(other.to_owned())),
    }
    .map_err(Error::Refused)
}

#[cfg(test)]
mod tests {
    use super::{Error, Given, LANGUAGES, Runs, lower};
    use crate::alert::{Alert, Schedule, Unit, When};

    /// One small query for each language, so that a name in the list has a
    /// lowering and the language of its module is its own.
    #[test]
    fn each_language_has_its_lowering() {
        let mut tried = Vec::new();
        for (language, query) in [
            ("kql", "SigninLogs | where AppDisplayName == 'x'"),
            ("cql", "a=1"),
            ("s1ql", "src.process.name = 'a'"),
            ("powerquery", "src.process.name = 'a' | limit 5"),
            ("exabeam", "user:\"a\""),
            ("datadog", "@a:b"),
            (
                "yaral",
                "rule r { meta: a = \"b\" events: $e.metadata.event_type = \"USER_LOGIN\" condition: $e }",
            ),
            ("falco", "proc.name = cat"),
            ("spl", "index=main a=b"),
            (
                "sigma",
                "title: a\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: b\n  condition: s\n",
            ),
        ] {
            tried.push(language);
            for runs in [Runs::Rule, Runs::Search] {
                let given = Given {
                    runs,
                    ..Given::default()
                };
                let lowered =
                    lower(language, query, &given).unwrap_or_else(|e| panic!("{language}: {e}"));
                assert_eq!(lowered.gave_up, None, "{language}");
                assert!(
                    lowered
                        .module
                        .write()
                        .contains(&format!("\"language\":\"{language}\""))
                        || lowered
                            .module
                            .write()
                            .contains(&format!("\"language\": \"{language}\"")),
                    "{language}"
                );
            }
        }
        assert_eq!(tried, LANGUAGES);
        let other = lower("yara", "rule r { condition: true }", &Given::default());
        assert!(matches!(other, Err(Error::Language(name)) if name == "yara"));
    }

    #[test]
    fn an_alert_level_is_put_around_a_query() {
        let given = Given {
            reads: vec!["UserPrincipalName"],
            ..Given::default()
        };
        let lowered = lower("kql", "SigninLogs | where AppDisplayName == 'x'", &given)
            .unwrap_or_else(|e| panic!("{e}"));
        assert!(
            lowered.module.write().contains("UserPrincipalName"),
            "the alert reads it"
        );
        let alone = lower(
            "kql",
            "SigninLogs | where AppDisplayName == 'x'",
            &Given::default(),
        );
        assert!(alone.is_ok_and(|of| !of.module.write().contains("UserPrincipalName")));
        let module = lowered
            .with_alert(Alert::new(Schedule::new(When::Stream, None), Unit::Event))
            .unwrap_or_else(|e| panic!("{e}"));
        assert!(module.write().contains("\"unit\""));
    }
}
