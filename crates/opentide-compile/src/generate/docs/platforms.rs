//! What the pages know about each platform:
//! the name a page shows, and the language of each block setting that holds
//! code, so a query is fenced and captioned in its own language (KQL, SPL,
//! ES|QL, YARA) rather than as text.
//!
//! The labels are the platform registry's ([`opentide_schema::platforms::PLATFORMS`]);
//! `every_platform_has_a_profile` fails when the rule model gains a platform
//! this table does not name.

use opentide_schema::platforms::PlatformId;

use crate::json::Json;

/// A query or rule language: its name and its code-fence info string.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CodeLanguage {
    /// The name a caption shows.
    pub name: &'static str,
    /// The fence's info string.
    pub fence: &'static str,
}

const fn language(name: &'static str, fence: &'static str) -> CodeLanguage {
    CodeLanguage { name, fence }
}

/// The Kusto Query Language (Sentinel, Defender).
pub const KQL: CodeLanguage = language("KQL", "kql");
/// Splunk's Search Processing Language.
pub const SPL: CodeLanguage = language("SPL", "spl");
/// `SentinelOne`'s S1QL.
pub const S1QL: CodeLanguage = language("S1QL", "sql");
/// `CrowdStrike`'s CQL.
pub const CQL: CodeLanguage = language("CQL", "cql");
/// The Lucene query syntax.
pub const LUCENE: CodeLanguage = language("Lucene", "lucene");
/// Kibana's KQL.
pub const KUERY: CodeLanguage = language("Kibana KQL", "kql");
/// Elastic's Event Query Language.
pub const EQL: CodeLanguage = language("EQL", "eql");
/// ES|QL.
pub const ESQL: CodeLanguage = language("ES|QL", "esql");
/// A YARA rule.
pub const YARA: CodeLanguage = language("YARA", "yara");
/// A Falco condition.
pub const FALCO: CodeLanguage = language("Falco condition", "text");
/// A Graylog search.
pub const GRAYLOG: CodeLanguage = language("Graylog search", "lucene");
/// The Exabeam Query Language.
pub const EXABEAM: CodeLanguage = language("Exabeam Query Language", "text");
/// The Datadog search syntax.
pub const DATADOG: CodeLanguage = language("Datadog search syntax", "text");
/// Rapid7's Log Entry Query Language.
pub const LEQL: CodeLanguage = language("LEQL", "text");
/// YARA-L.
pub const YARAL: CodeLanguage = language("YARA-L", "yaral");
/// Markdown text: an Elastic `guide.` field, Datadog's `message`.
pub const MARKDOWN: CodeLanguage = language("Markdown", "markdown");
/// Anything else.
pub const TEXT: CodeLanguage = language("Text", "text");

/// The code languages of a built-in platform's settings, by path (list
/// indices removed: `exclusions.query`). An exhaustive match: a platform the
/// registry gains fails to compile here until it names its code settings.
///
/// The languages are the pages' own ([`CodeLanguage`]: a caption and a fence,
/// which `LanguageId` has no room for: S1QL, Graylog's search, Markdown), so
/// they stay with the one generator that reads them.
const fn languages(platform: PlatformId) -> &'static [(&'static str, CodeLanguage)] {
    match platform {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender => &[
            ("query", KQL),
            ("exclusions.raw", KQL),
            ("exclusions.query", KQL),
        ],
        PlatformId::Splunk => &[("query", SPL), ("actions.notable.drilldown.search", SPL)],
        PlatformId::SentinelOne => &[
            ("condition.single_event.query", S1QL),
            ("condition.correlation.sub_queries.query", S1QL),
        ],
        PlatformId::Crowdstrike => &[("query", CQL)],
        PlatformId::Harfanglab | PlatformId::Bitdefender => &[("yara.signature", YARA)],
        PlatformId::CarbonBlackCloud => &[("query", LUCENE)],
        PlatformId::Sysdig => &[("condition", FALCO), ("macros.condition", FALCO)],
        PlatformId::Graylog => &[("query", GRAYLOG)],
        PlatformId::Exabeam => &[("sequences.query", EXABEAM)],
        PlatformId::Datadog => &[("queries.query", DATADOG), ("message", MARKDOWN)],
        PlatformId::GoogleSecops => &[
            ("setup", YARAL),
            ("events", YARAL),
            ("outcome", YARAL),
            ("condition", YARAL),
            ("export", YARAL),
        ],
        PlatformId::Rapid7 => &[("query", LEQL)],
        // Its languages depend on the rule: [`elastic_language`].
        PlatformId::Elastic => &[],
    }
}

/// The language of Elastic's settings, which depends on the rule's `type`
/// and `language`.
fn elastic_language(path: &str, block: &Json) -> Option<CodeLanguage> {
    match path {
        "query" => Some(match block.get("type").and_then(Json::as_str) {
            Some("eql") => EQL,
            Some("esql") => ESQL,
            _ if block.get("language").and_then(Json::as_str) == Some("lucene") => LUCENE,
            _ => KUERY,
        }),
        "filters.query" | "threat.query" => Some(KUERY),
        _ if path.starts_with("guide.") => Some(MARKDOWN),
        _ => None,
    }
}

/// The language of the setting at `path` of `platform`'s `block`, if it
/// holds code.
pub fn code_language(platform: &str, path: &str, block: &Json) -> Option<CodeLanguage> {
    // A platform plugin's settings hold no code the pages know.
    let platform = PlatformId::parse(platform)?;
    if platform == PlatformId::Elastic
        && let Some(found) = elastic_language(path, block)
    {
        return Some(found);
    }
    languages(platform)
        .iter()
        .find(|(pattern, _)| *pattern == path)
        .map(|(_, language)| *language)
}

/// The language of `platform`'s `query` setting, when the platform has one
/// whatever the block says (not Elastic's, which depends on the rule type).
pub fn query_language(platform: &str) -> Option<CodeLanguage> {
    languages(PlatformId::parse(platform)?)
        .iter()
        .find(|(pattern, _)| *pattern == "query")
        .map(|(_, language)| *language)
}

/// The labels of the platforms the workspace does not list yet (the train's
/// platforms arrive with their ports).
const LABELS: [(&str, &str); 4] = [
    ("bitdefender", "Bitdefender GravityZone"),
    ("graylog", "Graylog"),
    ("exabeam", "Exabeam New-Scale SIEM"),
    ("google_secops", "Google Security Operations"),
];

/// `sentinel` as `Microsoft Sentinel`; a platform no table names, title-cased.
pub fn platform_label(platform: &str) -> String {
    if let Some(found) = opentide_schema::platforms::get(platform) {
        return found.label.to_owned();
    }
    if let Some((_, label)) = LABELS.iter().find(|(key, _)| *key == platform) {
        return (*label).to_owned();
    }
    super::text::title_case(&platform.replace('_', " "))
}

/// A response search's language: the one an Elastic search names (`language`), else the one of
/// the system it names, a platform's key or label, or the start of one.
pub fn search_language(system: &str, language: Option<&str>) -> CodeLanguage {
    if system == PlatformId::Elastic.as_str() {
        return match language {
            Some("kuery") => KUERY,
            Some("lucene") => LUCENE,
            Some("eql") => EQL,
            Some("esql") => ESQL,
            _ => TEXT,
        };
    }
    let wanted = system.trim().to_lowercase().replace(' ', "_");
    let keys = opentide_schema::objects::RuleConfigurations::PLATFORMS
        .iter()
        .copied()
        .chain(LABELS.iter().map(|(key, _)| *key));
    for key in keys {
        let names = [
            key.to_owned(),
            platform_label(key).to_lowercase().replace(' ', "_"),
        ];
        if names
            .iter()
            .any(|name| *name == wanted || name.starts_with(&wanted))
            && let Some(found) = query_language(key)
        {
            return found;
        }
    }
    TEXT
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    #[test]
    fn every_platform_has_a_profile() {
        for &platform in opentide_schema::objects::RuleConfigurations::PLATFORMS {
            assert!(
                opentide_schema::platforms::get(platform).is_some(),
                "{platform} has no label"
            );
        }
        for platform in PlatformId::ALL {
            assert_eq!(
                languages(platform).is_empty(),
                platform == PlatformId::Elastic,
                "{platform} names no code setting (only Elastic's depend on the rule)"
            );
        }
    }

    #[test]
    fn a_plugin_platform_has_no_code_settings() {
        assert_eq!(code_language("my_plugin", "query", &json("{}")), None);
        assert_eq!(query_language("my_plugin"), None);
    }

    #[test]
    fn labels() {
        assert_eq!(platform_label("sentinel"), "Microsoft Sentinel");
        assert_eq!(platform_label("graylog"), "Graylog");
        assert_eq!(platform_label("my_plugin"), "My Plugin");
    }

    #[test]
    fn elastic_languages_follow_the_rule_type() {
        let eql = json(r#"{"type": "eql"}"#);
        assert_eq!(code_language("elastic", "query", &eql), Some(EQL));
        let as_esql = json(r#"{"type": "esql"}"#);
        assert_eq!(code_language("elastic", "query", &as_esql), Some(ESQL));
        let lucene = json(r#"{"type": "query", "language": "lucene"}"#);
        assert_eq!(code_language("elastic", "query", &lucene), Some(LUCENE));
        assert_eq!(code_language("elastic", "query", &json("{}")), Some(KUERY));
        assert_eq!(
            code_language("elastic", "guide.note", &json("{}")),
            Some(MARKDOWN)
        );
        assert_eq!(code_language("elastic", "name", &json("{}")), None);
        assert_eq!(
            code_language("sentinel", "exclusions.query", &json("{}")),
            Some(KQL)
        );
        assert_eq!(
            code_language("sentinel", "exclusions.raw", &json("{}")),
            Some(KQL)
        );
        assert_eq!(code_language("sentinel", "name", &json("{}")), None);
    }

    #[test]
    fn search_languages_from_the_system() {
        assert_eq!(search_language("Microsoft Sentinel", None), KQL);
        assert_eq!(search_language("splunk", None), SPL);
        assert_eq!(search_language("Elastic", None), TEXT);
        assert_eq!(search_language("Graylog", None), GRAYLOG);
        assert_eq!(search_language("SIEM", None), TEXT);
        assert_eq!(search_language("elastic", None), TEXT);
        for (language, shown) in [
            ("kuery", KUERY),
            ("lucene", LUCENE),
            ("eql", EQL),
            ("esql", ESQL),
            ("kql", TEXT),
        ] {
            assert_eq!(search_language("elastic", Some(language)), shown);
        }
        // `language` is Elastic's alone.
        assert_eq!(search_language("splunk", Some("esql")), SPL);
    }
}
