//! The data model of the Datadog attribute catalogue (#1743).
//!
//! Shared by the crate (`catalog.rs` reads the model) and by its build script (`#[path]`), which
//! parses the catalogue once and stores it pre-parsed: this file depends on `serde` and on
//! nothing else of the crate.

use serde::{Deserialize, Serialize};

/// One reserved or standard attribute, as Datadog's "Default Standard Attributes" table lists
/// it: facts only, no description (`data/catalogs/datadog/NOTICE`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Attribute {
    /// The path, without `@`: `network.client.ip`; a reserved attribute's bare name: `host`.
    pub name: String,
    /// `string`, `number`, `integer`, `boolean` or `object`.
    #[serde(rename = "type")]
    pub ty: String,
    /// The table's grouping: `Reserved`, `Network communications`, `Events`, ...
    pub domain: String,
    /// The products that set it: `logs`, `apm`, `rum`.
    pub products: Vec<String>,
}

/// One integration pipeline of DataDog/integrations-core (`*/assets/logs/<id>.yaml`): the
/// `source:` values its filter selects and the attribute paths it sets (#1919). Facts only.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Source {
    /// The integration's directory: `nginx`.
    pub integration: String,
    /// The `source:` values the pipeline's filter selects: usually one, sometimes several.
    pub names: Vec<String>,
    /// The attribute paths the pipeline sets, without `@`, sorted.
    pub attributes: Vec<String>,
}

/// One row of the "Variables" page of the security notifications (#1919): a template or
/// conditional variable, or a helper. Facts only: no description.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TemplateVariable {
    /// As written between the braces, without them: `severity`, `#is_match`, `eval`.
    pub name: String,
    /// `variable`, `conditional` or `helper`.
    pub kind: String,
    /// `query` for a variable that ends in a query name (`events_matched_per_query.<name>`),
    /// else empty.
    #[serde(default)]
    pub parameter: String,
    /// The notification pages that document it: `security` (a Cloud SIEM rule's message),
    /// `monitors` (a monitor's, the same template language with more conditionals).
    #[serde(default)]
    pub pages: Vec<String>,
}
