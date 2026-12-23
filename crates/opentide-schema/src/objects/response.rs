//! Detection rule response block models.

use garde::Validate;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::{Deserialize, Serialize};

use crate::FromNode;
use crate::error::ErrorKind;
use crate::from_node::Context;
use crate::pins::Pins;
use crate::platforms::PlatformId;
use crate::tree::Node;

/// `response.procedure.searches[].language` is set for a `system` whose name alone gives the
/// language, or names a language the system does not have.
pub const SEARCH_LANGUAGE: &str = "search_language";

/// The codes a rule's `response` reports as its own, which fail `validate`'s `schema` check
/// ([`super::platform::constraint_codes`]).
pub const CONSTRAINT_CODES: [&str; 1] = [SEARCH_LANGUAGE];

/// The languages `searches[].language` names with `system: elastic`, the one system with more
/// than one (`rule::1.1`, "`searches[]`").
pub const ELASTIC_SEARCH_LANGUAGES: [&str; 4] = ["kuery", "lucene", "eql", "esql"];

/// The schema of `searches[].language`: one of [`ELASTIC_SEARCH_LANGUAGES`], or `null`. The
/// values are documented, so the template leaves the field blank (`generate::template`): a
/// first value offered there would be refused on every other `system`.
fn search_language_schema(_: &mut SchemaGenerator) -> Schema {
    json_schema!({
        "anyOf": [
            {
                "type": "string",
                "enum": ELASTIC_SEARCH_LANGUAGES,
                "markdownEnumDescriptions": [
                    "Kibana KQL.",
                    "The Lucene query string syntax.",
                    "Event Query Language.",
                    "ES|QL.",
                ],
            },
            {"type": "null"},
        ]
    })
}

/// One supplemental hunt search (`ResponseSearch`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[garde(custom(garde_search_language))]
#[schemars(rename = "ResponseSearch", description = "")]
#[from_node(model = "ResponseSearch", after = "search_language")]
pub struct ResponseSearch {
    /// Why this search is run.
    #[garde(skip)]
    pub purpose: String,
    /// Target platform or system.
    #[garde(skip)]
    pub system: String,
    /// Query language, for a `system` with more than one. Omitted with `system: elastic`: unknown.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(schema_with = "search_language_schema")]
    #[garde(skip)]
    pub language: Option<String>,
    /// Query text.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub query: String,
}

impl ResponseSearch {
    /// Why `language` is refused, if it is: only `system: elastic` takes one, and only one of
    /// [`ELASTIC_SEARCH_LANGUAGES`].
    fn language_problem(&self) -> Option<String> {
        let language = self.language.as_deref()?;
        if self.system != PlatformId::Elastic.as_str() {
            return Some(format!(
                "`language` is set with `system: elastic` only, and this search's `system` is {:?}",
                self.system
            ));
        }
        (!ELASTIC_SEARCH_LANGUAGES.contains(&language)).then(|| {
            format!(
                "{language:?} is not a language of an Elastic search: write `kuery`, `lucene`, \
                 `eql` or `esql`"
            )
        })
    }
}

/// The `language` of a search read from a document, reported at its key.
fn search_language(search: &ResponseSearch, node: Node<'_>, cx: &mut Context) -> bool {
    let Some(problem) = search.language_problem() else {
        return true;
    };
    let value = node.get("language").unwrap_or(node);
    cx.at_key("language", |cx| {
        cx.error(ErrorKind::Constraint(SEARCH_LANGUAGE), problem, value);
    });
    false
}

/// garde: the `language` of a search built in memory.
fn garde_search_language(search: &ResponseSearch, _pins: &Pins) -> garde::Result {
    search
        .language_problem()
        .map_or(Ok(()), |problem| Err(garde::Error::new(problem)))
}

/// The analysis and containment procedure (`ResponseProcedure`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "ResponseProcedure", description = "")]
#[from_node(model = "ResponseProcedure")]
pub struct ResponseProcedure {
    /// Analysis steps narrative.
    #[schemars(extend("tide.template.multiline" = true))]
    #[garde(skip)]
    pub analysis: String,
    /// Supplemental hunt searches.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub searches: Option<Vec<ResponseSearch>>,
    /// Containment guidance.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub containment: Option<String>,
}

/// A rule's alert and response configuration (`RuleResponse`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, JsonSchema, Validate, FromNode)]
#[serde(deny_unknown_fields)]
#[garde(context(Pins))]
#[schemars(rename = "RuleResponse", description = "")]
#[from_node(model = "RuleResponse")]
pub struct RuleResponse {
    /// Alert severity vocabulary.
    #[serde(default = "default_alert_severity")]
    #[garde(skip)]
    pub alert_severity: String,
    /// Playbook identifier or URL.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(skip)]
    pub playbook: Option<String>,
    // `responders` is a configuration enum, not a vocabulary: the alert
    // handling team is per organisation, so the allowed values come from
    // `[[responders]]` in deployment.toml (#507).
    /// Alert-handling team. Free text, not a vocabulary: teams are configured per organisation in
    /// `deployment.toml`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.config.responders" = true))]
    #[garde(skip)]
    pub responders: Option<String>,
    /// Analysis and containment procedure.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[garde(dive)]
    pub procedure: Option<ResponseProcedure>,
}

/// `alert_severity`'s default.
pub const DEFAULT_ALERT_SEVERITY: &str = "Informational";

fn default_alert_severity() -> String {
    DEFAULT_ALERT_SEVERITY.to_owned()
}

impl Default for RuleResponse {
    fn default() -> Self {
        Self {
            alert_severity: default_alert_severity(),
            playbook: None,
            responders: None,
            procedure: None,
        }
    }
}
