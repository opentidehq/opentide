//! A query by the name of its language: which lowering reads it, and how.
//!
//! Verus: out of scope (rule 1): it names functions

use std::fmt;

use crate::session::{Lowered, Refused};
use crate::{cql, datadog, eql, esql, exabeam, falco, kql, kuery, lucene, s1ql, sigma, spl, yaral};

/// Where a query runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Runs {
    /// As a rule.
    Rule,
    /// As a search: a hunt, or one an analyst types.
    #[default]
    Search,
}

/// What a rule of Elastic Security says beside its query. An index is read by the
/// Lucene of any platform.
#[derive(Debug, Clone, Default)]
pub struct Elastic {
    /// The index patterns it reads; none when nobody says.
    pub indices: Vec<String>,
    /// The field of an EQL event's category, where it is not `event.category`.
    pub category: Option<String>,
    /// The field that orders EQL events, where it is not `@timestamp`.
    pub timestamp: Option<String>,
    /// The field that orders EQL events of one time.
    pub tiebreaker: Option<String>,
    /// The `LIMIT` that Kibana puts after a rule's ES|QL ([`esql::Context::limit`]).
    pub limit: Option<u32>,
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
    /// What an Elastic rule says of its query.
    pub elastic: Elastic,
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
    "esql",
    "eql",
    "kuery",
    "lucene",
];

/// The module of a query in a language of [`LANGUAGES`].
///
/// # Errors
///
/// [`Error::Language`] for another language, and else what its lowering refuses.
pub fn lower(language: &str, query: &str, given: &Given<'_>) -> Result<Lowered, Error> {
    let rule = given.runs == Runs::Rule;
    // An index without a name is one that nobody names.
    let named = given.elastic.indices.iter().filter(|name| !name.is_empty());
    let indices: Vec<&str> = named.map(String::as_str).collect();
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
        "esql" => esql::lower(
            query,
            esql::Context {
                limit: given.elastic.limit,
            },
        ),
        "eql" => eql::lower(
            query,
            eql::Context {
                indices: &indices,
                category: given.elastic.category.as_deref(),
                timestamp: given.elastic.timestamp.as_deref(),
                tiebreaker: given.elastic.tiebreaker.as_deref(),
            },
        ),
        "kuery" => kuery::lower(
            query,
            kuery::Context {
                indices: &indices,
                reader: kuery::Reader::Kibana,
            },
        ),
        "lucene" => lucene::lower(
            query,
            lucene::Context {
                indices: &indices,
                dialect: opentide_lucene::Dialect::for_platform(given.platform),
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

    #[test]
    fn an_index_without_a_name_is_as_none() {
        for language in ["kuery", "lucene", "eql"] {
            let query = if language == "eql" {
                "any where true"
            } else {
                "a:1"
            };
            let module = |indices: &[&str]| {
                let mut given = Given::default();
                given.elastic.indices = indices.iter().map(|&n| n.to_owned()).collect();
                let lowered = lower(language, query, &given).unwrap();
                assert_eq!(lowered.gave_up, None, "{language}");
                assert!(lowered.mended.is_empty(), "{language}");
                lowered.module.write()
            };
            assert_eq!(module(&[""]), module(&[]), "{language}");
            assert_eq!(module(&["", "logs-*"]), module(&["logs-*"]), "{language}");
        }
    }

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
            ("esql", "FROM logs | WHERE a == 1"),
            ("eql", "process where process.name == \"a\""),
            ("kuery", "process.name: a"),
            ("lucene", "process.name:a"),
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

    /// A pattern that no module reads is a box where it stands, in every
    /// language whose queries hold one, and the rest of the query stays.
    #[test]
    fn an_unread_pattern_is_a_box() {
        const UNREAD: &str = r"\p{Greek}+";
        for (language, query, name) in [
            (
                "kql",
                "T | where a == 'k' and b matches regex @'PATTERN'",
                "regex",
            ),
            (
                "kql",
                "T | where a == 'k' | extend c = extract(@'PATTERN', 0, b)",
                "capture",
            ),
            (
                "kql",
                "T | where a == 'k' | extend c = replace_regex(b, @'PATTERN', 'x')",
                "replace",
            ),
            ("cql", "a=k b=/PATTERN/", "regex"),
            (
                "s1ql",
                "a = 'k' and src.process.name matches '\\\\p{Greek}+'",
                "regex",
            ),
            ("powerquery", "a = 'k' b matches '\\\\p{Greek}+'", "regex"),
            ("exabeam", "a:\"k\" AND user:RGX(\"PATTERN\")", "regex"),
            (
                "yaral",
                "rule r { meta: a = \"b\" events: $e.metadata.event_type = \"k\" $e.target.hostname = /PATTERN/ condition: $e }",
                "regex",
            ),
            ("spl", "index=main a=k | regex b=\"PATTERN\"", "regex"),
            (
                "sigma",
                "title: a\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: k\n    b|re: 'PATTERN'\n  condition: s\n",
                "regex",
            ),
            (
                "esql",
                "FROM logs | WHERE a == \"k\" | EVAL c = REPLACE(b, \"\"\"PATTERN\"\"\", \"x\")",
                "replace",
            ),
            (
                "esql",
                "FROM logs | WHERE a == \"k\" AND b RLIKE \"x{2000}y*\"",
                "regex",
            ),
            (
                "eql",
                "any where a == \"k\" and b regex \"x{2000}y*\"",
                "regex",
            ),
            ("lucene", "a:k AND b:/x{2000}y*/", "regex"),
        ] {
            let query = query.replace("PATTERN", UNREAD);
            let lowered = lower(language, &query, &Given::default())
                .unwrap_or_else(|e| panic!("{language}: {e}"));
            let module = lowered.module.write();
            assert_eq!(lowered.gave_up, None, "{language}");
            // Sigma does not say whether a regular expression matches the whole of a field or a
            // part of it: a test of each, two parts that hold the pattern, so it is there twice.
            // EQL asks before it drafts, and writes the box itself.
            let parts = match language {
                "sigma" => 2,
                "eql" => 0,
                _ => 1,
            };
            assert_eq!(lowered.unread.len(), parts, "{language}: {module}");
            let own = format!("{{\"box\":\"{name}\",\"args\":[");
            assert!(module.contains(&own), "{language}: {module}");
            // A word of Lucene's asks whether its value's tokens are a module's words, by a
            // pattern of `pcre` that is read; the pattern of the query is not.
            // So does KQL of a list's JSON, by one of `re2`.
            let read = match language {
                "lucene" => !module.contains("\"dialect\":\"lucene\""),
                "kql" => !module.contains("\"dialect\":\"kusto\""),
                _ => !module.contains("\"dialect\":"),
            };
            assert!(read, "{language}: {module}");
            assert!(module.contains("{\"const\":\"k\""), "{language}: {module}");
        }
        let read = lower("kql", "T | where b matches regex 'a+'", &Given::default());
        assert!(read.is_ok_and(|of| of.unread.is_empty() && of.module.write().contains("kusto")));
        // Two groups of one pattern are two questions.
        let two = lower(
            "spl",
            r#"index=main | rex "(?<a>\p{Greek}+) (?<b>\d+)""#,
            &Given::default(),
        );
        let two = two.map(|of| of.module.write()).unwrap_or_default();
        for group in ["a", "b"] {
            let own = format!("[\"group\",{{\"const\":\"{group}\"}}]");
            assert!(two.contains(&own), "{group}: {two}");
        }
        // A constant that looks like a part of a module is a constant.
        let part = r#"{"call":"capture","pattern":"\\p{Greek}","dialect":"re2","case":"exact"}"#;
        let value = lower(
            "kql",
            &format!("print x = dynamic({part})"),
            &Given::default(),
        );
        assert!(value.is_ok_and(|of| of.unread.is_empty()
            && of.gave_up.is_none()
            && of.module.write().contains("\"call\":\"capture\"")));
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

    /// What it is given of where a query runs reaches its lowering.
    #[test]
    fn the_platform_and_the_run_are_read() {
        let module = |language: &str, query: &str, platform, runs| {
            let given = Given {
                platform,
                runs,
                ..Given::default()
            };
            lower(language, query, &given).map(|of| of.module.write())
        };
        let sigma = "title: t\nlogsource:\n  product: t\ndetection:\n  s:\n    f|re: 'a.b'\n  condition: s\n";
        for (platform, dialect) in [("harfanglab", "\"rust\""), ("splunk", "\"pcre\"")] {
            let made = module("sigma", sigma, platform, Runs::Rule);
            assert!(made.is_ok_and(|m| m.contains(dialect)), "{platform}");
        }
        // A correlation rule's query is a filter; only a search has stages.
        for (runs, boxed) in [(Runs::Rule, true), (Runs::Search, false)] {
            let made = module("exabeam", "SELECT user LIMIT 1", "exabeam", runs);
            assert_eq!(
                made.map(|m| m.contains("advanced search")),
                Ok(boxed),
                "{runs:?}"
            );
        }
    }

    #[test]
    fn an_error_says_why_there_is_no_module() {
        let said = |language| {
            let made = lower(language, " ", &Given::default());
            made.err().map(|error| error.to_string())
        };
        assert_eq!(
            said("sql").as_deref(),
            Some("opentide has no module for sql queries")
        );
        assert_eq!(said("kql").as_deref(), Some("the text has no query"));
    }
}
