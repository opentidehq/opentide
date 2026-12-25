//! One model per configuration file: names, order, defaults, closure (a
//! model with `deny_unknown_fields` refuses unknown keys (`unknown_key`);
//! one without it takes them), unions
//! and constraints ([`super::types`]).
//!
//! The configuration models are strict: a value takes its
//! declared type (TOML types every value already). `visibility.toml`'s are
//! Tide models (lax), which reads the same for every value TOML can hold.

use std::collections::BTreeMap;

use schemars::JsonSchema;
use serde::Serialize;

use super::sharing::REDACTION_MARKER;
use super::types::{
    ElasticVersionPattern, EnvPlaceholder, GravityZoneIdPattern, GraylogIdPattern,
    GraylogNamePattern, HttpUrlPattern, HttpsUrlPattern, Matching, MispNamePattern, NonEmptyList,
    NonEmptyString, NonNegativeInt, OrganisationUuidPattern, PositiveFloat, RunStrategyName,
    SslWordPattern, StatusStrategyName, TargetAliasPattern,
};
use crate::FromNode;
use crate::error::{ErrorKind, ExpectedType, PathSegment, ValueRule};
use crate::from_node::{Context, Fields, Missing, Shape, model_entries};
use crate::platforms::PlatformId;
use crate::tree::{Node, NodeRef, Value};

fn yes() -> bool {
    true
}

/// The object families a configuration can scope (`ObjectFamily`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, FromNode, JsonSchema)]
#[serde(rename_all = "lowercase")]
#[from_node(literal)]
pub enum ObjectFamily {
    /// `threat`.
    Threat,
    /// `objective`.
    Objective,
    /// `rule`.
    Rule,
}

// --- deployment.toml -------------------------------------------------------------------

/// One `[[statuses]]` entry.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DeploymentStatusEntry {
    /// Status name a rule's status field takes.
    pub name: NonEmptyString,
    /// What a rule in this status is.
    pub description: String,
    /// What `opentide deploy` does with a rule in this status.
    pub strategy: StatusStrategyName,
}

/// One `[[responders]]` entry.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DeploymentResponder {
    /// Team name a rule's `response.responders` takes.
    pub name: NonEmptyString,
    /// What the team does.
    #[serde(default)]
    pub description: String,
}

fn production() -> NonEmptyString {
    NonEmptyString("PRODUCTION".to_owned())
}

/// `[promotion]`: on a release deploy from the default branch, changed rules
/// whose status maps to `INERT`, `PREVIEW` or `UNIVERSAL` are rewritten to
/// `promotion_target`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct PromotionSettings {
    /// Whether status promotion is allowed.
    #[serde(default = "yes")]
    pub enabled: bool,
    /// Status a promotable rule is rewritten to.
    #[serde(default = "production")]
    pub promotion_target: NonEmptyString,
}

impl Default for PromotionSettings {
    fn default() -> Self {
        Self {
            enabled: true,
            promotion_target: production(),
        }
    }
}

/// The most rules a deploy changes on one tenant without being asked
/// (`--allow-bulk`).
pub const DEFAULT_MAX_CHANGED_RULES: i64 = 50;

fn max_changed_rules() -> NonNegativeInt {
    NonNegativeInt(DEFAULT_MAX_CHANGED_RULES)
}

/// `[deployment]`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DeploymentSettings {
    /// The most rules a deploy may create, update, disable or delete on one
    /// tenant unless `--allow-bulk` (or `OPENTIDE_ALLOW_BULK=1`) is given: a
    /// migration or reformat that touches every rule file stops before it
    /// reaches a tenant. `0` turns the guard off. A run with `--all` is
    /// exempt.
    #[serde(default = "max_changed_rules")]
    pub max_changed_rules: NonNegativeInt,
}

impl Default for DeploymentSettings {
    fn default() -> Self {
        Self {
            max_changed_rules: max_changed_rules(),
        }
    }
}

/// `[debug]`: no key. `mdr_test_uuids` and `ssl_enabled` were retired, as
/// `proxy_enabled` was before them: nothing read them, so each is an unknown
/// key.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DebugSettings {}

/// Merged `deployment.toml`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DeploymentConfiguration {
    /// Team applied when a rule sets no `response.responders`.
    #[serde(default)]
    pub default_responders: String,
    /// The statuses a rule may carry.
    pub statuses: NonEmptyList<DeploymentStatusEntry>,
    /// Status promotion on deploy.
    #[serde(default)]
    pub promotion: PromotionSettings,
    /// What a deploy does on its own.
    #[serde(default)]
    pub deployment: DeploymentSettings,
    /// Settings read in debug mode.
    #[serde(default)]
    pub debug: DebugSettings,
    /// Alert-handling teams.
    #[serde(default)]
    pub responders: Vec<DeploymentResponder>,
}

impl DeploymentConfiguration {
    /// The `[[statuses]]` names.
    pub fn status_names(&self) -> Vec<&str> {
        self.statuses
            .0
            .iter()
            .map(|status| status.name.0.as_str())
            .collect()
    }
}

// --- documentation.toml ----------------------------------------------------------------

/// A markdown flavor (`DocumentFlavor`), read by value; `azure-devops` is read
/// as `azure_devops`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub enum Flavor {
    /// `github`.
    Github,
    /// `gitlab`.
    Gitlab,
    /// `azure_devops`.
    AzureDevops,
    /// `generic`.
    Generic,
}

impl FromNode for Flavor {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if let Value::Str(text) = node.value() {
            match text.replace('-', "_").as_str() {
                "github" => return Some(Self::Github),
                "gitlab" => return Some(Self::Gitlab),
                "azure_devops" => return Some(Self::AzureDevops),
                "generic" => return Some(Self::Generic),
                _ => {}
            }
        }
        let expected = "\"github\", \"gitlab\", \"azure_devops\" or \"generic\"";
        cx.error_with(
            ErrorKind::InvalidValue(ValueRule::NotMember),
            crate::from_node::messages::expected_value(expected),
            node,
            &[("expected", expected.to_owned())],
        );
        None
    }

    fn shape() -> Shape {
        Shape::String
    }
}

fn generic_flavor() -> Flavor {
    Flavor::Generic
}

/// `[flavor]`: the Markdown flavor of the generated documentation.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct FlavorSettings {
    /// Flavor used when `opentide generate docs` gets no `--flavor`.
    #[serde(default = "generic_flavor")]
    pub default: Flavor,
}

/// `flavor`: a `[flavor]` table, or the flavor name itself.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum FlavorChoice {
    /// The name.
    Name(Flavor),
    /// The table.
    Settings(FlavorSettings),
}

fn flavor_settings() -> FlavorChoice {
    FlavorChoice::Settings(FlavorSettings {
        default: Flavor::Generic,
    })
}

/// `[gitlab]`: settings for the pages of the `gitlab` flavor.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct GitlabSettings {
    /// Link object pages by UUID instead of by name.
    #[serde(default)]
    pub uuid_permalinks: bool,
}

/// Which relations an object page diagram draws.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, FromNode, JsonSchema)]
#[serde(rename_all = "lowercase")]
#[from_node(literal)]
pub enum RelationsDirection {
    /// `upstream`.
    Upstream,
    /// `downstream`.
    Downstream,
    /// `both`.
    Both,
}

fn both() -> RelationsDirection {
    RelationsDirection::Both
}

/// `[diagrams]`: the relation diagram on each object page.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DiagramSettings {
    /// Which relations an object page diagram draws.
    #[serde(default = "both")]
    pub relations_direction: RelationsDirection,
}

/// `[index]`: what the generated index pages show.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct IndexSettings {
    /// Show how many objects each object relates to.
    #[serde(default = "yes")]
    pub relation_counts: bool,
    /// Prefix index entries with the family icon.
    #[serde(default)]
    pub icons: bool,
}

fn circl() -> String {
    "https://vulnerability.circl.lu".to_owned()
}

fn fifteen() -> PositiveFloat {
    PositiveFloat(15.0)
}

/// `[cve]`: how generated pages look up the CVEs a threat names, in
/// Vulnerability-Lookup.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct CveSettings {
    /// Base URL of the Vulnerability-Lookup API.
    #[serde(default = "circl")]
    pub base_url: String,
    /// Prefix of the page a CVE reference links to.
    #[serde(default)]
    pub default_db_link: String,
    /// Fetch CVE details while generating documentation.
    #[serde(default = "yes")]
    pub retrieve_details: bool,
    /// Lookup timeout in seconds.
    #[serde(default = "fifteen")]
    pub timeout: PositiveFloat,
}

/// `[object_names]`: the display name of each object family in the objects
/// export, the editor's snippets and the object vocabularies.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ObjectNames {
    /// Display name of threat vectors.
    #[serde(default)]
    pub threat: Option<String>,
    /// Display name of detection objectives.
    #[serde(default)]
    pub objective: Option<String>,
    /// Display name of detection objective signals.
    #[serde(default)]
    pub signal: Option<String>,
    /// Display name of detection rules.
    #[serde(default)]
    pub rule: Option<String>,
}

fn all_families() -> Vec<ObjectFamily> {
    vec![
        ObjectFamily::Threat,
        ObjectFamily::Objective,
        ObjectFamily::Rule,
    ]
}

fn diagram_settings() -> DiagramSettings {
    DiagramSettings {
        relations_direction: RelationsDirection::Both,
    }
}

fn index_settings() -> IndexSettings {
    IndexSettings {
        relation_counts: true,
        icons: false,
    }
}

fn cve_settings() -> CveSettings {
    CveSettings {
        base_url: circl(),
        default_db_link: String::new(),
        retrieve_details: true,
        timeout: fifteen(),
    }
}

/// Merged `documentation.toml`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DocumentationConfiguration {
    /// Object families that get documentation pages.
    #[serde(default = "all_families")]
    pub scope: Vec<ObjectFamily>,
    /// Object keys left out of the rendered pages.
    #[serde(default)]
    pub skip_model_keys: Vec<String>,
    /// Write an index page in every documentation folder.
    #[serde(default = "yes")]
    pub folder_index_pages: bool,
    /// Output folder, relative to the repository.
    #[serde(default)]
    pub output: Option<String>,
    /// Markdown flavor.
    #[serde(default = "flavor_settings")]
    pub flavor: FlavorChoice,
    /// Settings for the gitlab flavor.
    #[serde(default)]
    pub gitlab: GitlabSettings,
    /// Relation diagrams.
    #[serde(default = "diagram_settings")]
    pub diagrams: DiagramSettings,
    /// Index pages.
    #[serde(default = "index_settings")]
    pub index: IndexSettings,
    /// CVE lookups.
    #[serde(default = "cve_settings")]
    pub cve: CveSettings,
    /// Display names of each object family.
    #[serde(default)]
    pub object_names: ObjectNames,
    /// Icon shown for each object family.
    #[serde(default)]
    pub icons: BTreeMap<String, String>,
}

// --- paths.toml ------------------------------------------------------------------------

/// `[paths.opentide]`: where opentide keeps its own files, the generated schemas
/// and templates.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct OpentidePaths {
    /// The `.opentide` folder.
    #[serde(default)]
    pub root: Option<String>,
    /// Generated JSON Schemas.
    #[serde(default)]
    pub schemas: Option<String>,
    /// Generated templates.
    #[serde(default)]
    pub templates: Option<String>,
}

/// `[paths.objects]`: the folder of each object family's YAML files, and the
/// generated VS Code snippet file.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ObjectPaths {
    /// Threat vector folder.
    #[serde(default)]
    pub threat: Option<String>,
    /// Detection objective folder.
    #[serde(default)]
    pub objective: Option<String>,
    /// Detection rule folder.
    #[serde(default)]
    pub rule: Option<String>,
    /// Generated VS Code snippet file.
    #[serde(default)]
    pub snippet_file: Option<String>,
}

/// `[paths.exports]`: the folder the exports are written to.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ExportPaths {
    /// Exports folder.
    #[serde(default)]
    pub root: Option<String>,
}

/// `[paths.docs]`: the folders `opentide generate docs` writes pages to.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct DocsPaths {
    /// Documentation root.
    #[serde(default)]
    pub root: Option<String>,
    /// Rule pages.
    #[serde(default)]
    pub rules: Option<String>,
    /// Objective pages.
    #[serde(default)]
    pub objectives: Option<String>,
    /// Threat pages.
    #[serde(default)]
    pub threats: Option<String>,
}

/// `[paths]`: the folders opentide reads objects from and writes files to.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct WorkspacePaths {
    /// The `.opentide` folder.
    #[serde(default)]
    pub opentide: Option<OpentidePaths>,
    /// Object folders.
    #[serde(default)]
    pub objects: Option<ObjectPaths>,
    /// Exports folder.
    #[serde(default)]
    pub exports: Option<ExportPaths>,
    /// Documentation folders.
    #[serde(default)]
    pub docs: Option<DocsPaths>,
}

/// `[artifacts.schemas]`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct SchemaArtifacts {
    /// Threat vector schema file name.
    #[serde(default)]
    pub threat: Option<String>,
    /// Detection objective schema file name.
    #[serde(default)]
    pub objective: Option<String>,
    /// Detection rule schema file name.
    #[serde(default)]
    pub rule: Option<String>,
    /// `visibility.toml` schema file name.
    #[serde(default)]
    pub visibility: Option<String>,
    /// Object router schema file name.
    #[serde(default)]
    pub router: Option<String>,
}

/// `[artifacts.templates]`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct TemplateArtifacts {
    /// Threat vector template file name.
    #[serde(default)]
    pub threat: Option<String>,
    /// Detection objective template file name.
    #[serde(default)]
    pub objective: Option<String>,
    /// Detection rule template file name.
    #[serde(default)]
    pub rule: Option<String>,
}

/// `[artifacts.exports]`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ExportArtifacts {
    /// Revisions export file name.
    #[serde(default)]
    pub revisions: Option<String>,
    /// Objects export file name.
    #[serde(default)]
    pub objects: Option<String>,
    /// ATT&CK Navigator layer file name.
    #[serde(default)]
    pub attack_layer: Option<String>,
}

/// `[artifacts]`: the names of the files opentide generates.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Artifacts {
    /// JSON Schema files.
    #[serde(default)]
    pub schemas: Option<SchemaArtifacts>,
    /// Template files.
    #[serde(default)]
    pub templates: Option<TemplateArtifacts>,
    /// Export files.
    #[serde(default)]
    pub exports: Option<ExportArtifacts>,
}

/// Merged `paths.toml`.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct PathsConfiguration {
    /// Object families the workspace holds.
    #[serde(default)]
    pub objects: Option<Vec<ObjectFamily>>,
    /// Workspace directories.
    #[serde(default)]
    pub paths: Option<WorkspacePaths>,
    /// Generated file names.
    #[serde(default)]
    pub artifacts: Option<Artifacts>,
    /// Model family of each object family.
    #[serde(default)]
    pub metaschemas: Option<BTreeMap<String, String>>,
}

// --- platforms/<id>.toml ---------------------------------------------------------------

/// `[platform]`: whether the platform is loaded and deployed to, and what it is
/// called.
#[derive(Debug, Clone, Default, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct PlatformIdentity {
    /// Load and deploy to this platform.
    #[serde(default)]
    pub enabled: bool,
    /// Display name of the platform.
    #[serde(default)]
    pub name: Option<String>,
    /// What the platform is.
    #[serde(default)]
    pub description: String,
}

/// `[modifiers.conditions]`: every condition set must hold. The checks the
/// model cannot state (an empty list, `default` beside another condition, a
/// status or tenant that does not exist) are
/// [`super::modifiers::read`]'s.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ModifierConditions {
    /// Statuses it applies to: the `status` of the rule's platform block is one of them.
    #[serde(default)]
    pub status: Option<Vec<String>>,
    /// Flags it applies to: the rule's platform block has one of them in its `flags`.
    #[serde(default)]
    pub flags: Option<Vec<String>>,
    /// Names of the tenants it applies to.
    #[serde(default)]
    pub tenants: Option<Vec<String>>,
    /// `true` alone: apply to every rule.
    #[serde(default)]
    pub default: Option<bool>,
}

/// `[[modifiers]]`: edits of a rule's platform block, made as the rule is
/// sent to a tenant, when the conditions hold. Each operation is a table of
/// the block's fields, nested as the block nests them
/// ([`super::modifiers`]).
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Modifier {
    /// Modifier name.
    #[serde(default)]
    pub name: Option<String>,
    /// What the modifier is for.
    #[serde(default)]
    pub description: Option<String>,
    /// When the modifier applies.
    pub conditions: ModifierConditions,
    /// Fields to set to these values.
    #[serde(default, skip_serializing)]
    #[schemars(with = "Option<BTreeMap<String, serde_json::Value>>")]
    pub set: Option<BTreeMap<String, NodeRef>>,
    /// Fields to set to these values where the rule leaves them unset.
    #[serde(default, skip_serializing)]
    #[schemars(with = "Option<BTreeMap<String, serde_json::Value>>")]
    pub fill: Option<BTreeMap<String, NodeRef>>,
    /// Text fields to write this text before.
    #[serde(default, skip_serializing)]
    #[schemars(with = "Option<BTreeMap<String, serde_json::Value>>")]
    pub prefix: Option<BTreeMap<String, NodeRef>>,
    /// Text fields to write this text after.
    #[serde(default, skip_serializing)]
    #[schemars(with = "Option<BTreeMap<String, serde_json::Value>>")]
    pub suffix: Option<BTreeMap<String, NodeRef>>,
    /// Fields to remove: `<field> = true`.
    #[serde(default, skip_serializing)]
    #[schemars(with = "Option<BTreeMap<String, serde_json::Value>>")]
    pub unset: Option<BTreeMap<String, NodeRef>>,
}

/// A tenant `ssl`: a boolean, a `$NAME` placeholder, or a boolean word.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum SslValue {
    /// A boolean.
    Bool(bool),
    /// A placeholder.
    Placeholder(EnvPlaceholder),
    /// A word.
    Word(Matching<SslWordPattern>),
}

/// A boolean, or a `$NAME` placeholder.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum BoolOrPlaceholder {
    /// A boolean.
    Bool(bool),
    /// A placeholder.
    Placeholder(EnvPlaceholder),
}

/// An integer or a string.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum IntOrString {
    /// An integer.
    Int(i64),
    /// A string.
    Str(String),
}

/// Splunk `allow_skew`: a string, an integer or a number.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum Skew {
    /// A string.
    Str(String),
    /// An integer.
    Int(i64),
    /// A number.
    Float(f64),
}

/// A tenant's `strategies`: a list of at least one, or one strategy.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum Strategies {
    /// A list.
    List(NonEmptyList<RunStrategyName>),
    /// One strategy.
    One(RunStrategyName),
}

fn ssl_true() -> SslValue {
    SslValue::Bool(true)
}

/// A credential in a `Debug` output: [`REDACTION_MARKER`], whatever it holds.
pub(crate) struct Redacted;

impl std::fmt::Debug for Redacted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(REDACTION_MARKER)
    }
}

/// One field of [`debug_redacting!`]: the field, or [`Redacted`] for a
/// credential.
macro_rules! debug_field {
    ($field:ident) => {
        $field
    };
    ($field:ident, redacted) => {{
        let _ = $field;
        &Redacted
    }};
}

/// `Debug` for a model that holds credentials: every field as `derive`
/// writes it, a field marked `: redacted` as [`Redacted`] (#1933). Every
/// field is listed, so a field added to the model does not compile until it
/// is listed here too.
macro_rules! debug_redacting {
    ($name:ident { $($field:ident $(: $redacted:ident)?),+ $(,)? }) => {
        impl std::fmt::Debug for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let Self { $($field),+ } = self;
                f.debug_struct(stringify!($name))
                    $(.field(stringify!($field), debug_field!($field $(, $redacted)?)))+
                    .finish()
            }
        }
    };
}

/// The fields every tenant has (`TenantBase`), then its own `setup` (and,
/// for Defender, `parameters`).
macro_rules! tenant {
    ($(#[$meta:meta])* $name:ident, $model:literal, $setup:ty, $backtest:ty $(, $extra:ident : $extra_ty:ty)?) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
        #[serde(deny_unknown_fields)]
        #[from_node(model = $model)]
        pub struct $name {
            /// Tenant name a rule's platform block may list.
            pub name: NonEmptyString,
            /// What the tenant is.
            #[serde(default)]
            pub description: String,
            /// Status strategies the tenant accepts; `None` for both.
            #[serde(default)]
            pub strategies: Option<Strategies>,
            /// Only rules whose platform block lists this tenant reach it.
            #[serde(default)]
            pub manual: bool,
            /// Connection settings.
            pub setup: $setup,
            /// `[tenants.backtest]`: the credentials a backtest reads in place of
            /// `setup`'s, and, for Datadog, `native_jobs`.
            #[serde(default)]
            pub backtest: Option<$backtest>,
            $(
                /// Values rules can select from.
                #[serde(default)]
                pub $extra: $extra_ty,
            )?
        }
    };
}

/// A platform file: `[platform]`, `[[modifiers]]`, then its `[[tenants]]`.
macro_rules! platform {
    ($(#[$meta:meta])* $name:ident, $model:literal, $tenant:ty) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
        #[serde(deny_unknown_fields)]
        #[from_node(model = $model)]
        pub struct $name {
            /// Platform identity.
            #[serde(default)]
            pub platform: PlatformIdentity,
            /// Deploy-time rule modifiers.
            #[serde(default)]
            pub modifiers: Vec<Modifier>,
            /// The platform's `[[tenants]]`: one per tenant a rule can be deployed to.
            #[serde(default)]
            pub tenants: Vec<$tenant>,
        }
    };
}

/// `[tenants.backtest]`: a table of a tenant's own, read by `opentide backtest`
/// alone (specifications `backtest` 1.0, "Safety and cost"). Its credential keys
/// are the tenant's `setup` credential keys, each a `$NAME` placeholder. The table
/// supplies the credential a backtest signs in with, in place of the `setup`'s (all of
/// it, where a credential is several keys: `opentide-connectors`' `backtest_setup`
/// says which); a setting of the tenant stays the `setup`'s. A deploy, a query and a
/// drift run never read it.
macro_rules! backtest_table {
    ($(#[$meta:meta])* $name:ident, $model:literal, { $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? }) => {
        $(#[$meta])*
        #[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
        #[serde(deny_unknown_fields)]
        #[from_node(model = $model)]
        pub struct $name {
            $(
                $(#[$fmeta])*
                pub $field: $ty,
            )+
        }
    };
}

backtest_table!(
    /// `[tenants.backtest]` for Microsoft Sentinel.
    SentinelBacktest, "SentinelBacktest", {
        /// The sign-in mode of the backtest credential: `client_secret` or `oidc`. Left out,
        /// the tenant's `setup` mode. A table that sets a credential supplies all of it for
        /// its mode: nothing of `setup`'s secret or token is used.
        #[serde(default)]
        auth: Option<EntraAuth>,
        /// For `auth = "oidc"` with GitHub: the audience asked of GitHub.
        #[serde(default)]
        azure_oidc_audience: Option<NonEmptyString>,
        /// Replaces `setup`'s `azure_tenant_id` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_tenant_id: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `azure_client_id` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_client_id: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `azure_client_secret` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_client_secret: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `azure_federated_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_federated_token: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `azure_federated_token_file` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_federated_token_file: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `azure_oidc_request_url` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_oidc_request_url: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `azure_oidc_request_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        azure_oidc_request_token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Splunk.
    SplunkBacktest, "SplunkBacktest", {
        /// Replaces `setup`'s `token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Carbon Black Cloud.
    CarbonBlackCloudBacktest, "CarbonBlackCloudBacktest", {
        /// Replaces `setup`'s `token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for SentinelOne.
    SentinelOneBacktest, "SentinelOneBacktest", {
        /// Replaces `setup`'s `api_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Microsoft Defender.
    MicrosoftDefenderBacktest, "MicrosoftDefenderBacktest", {
        /// The sign-in mode of the backtest credential: `client_secret` or `oidc`. Left out,
        /// the tenant's `setup` mode. A table that sets a credential supplies all of it for
        /// its mode: nothing of `setup`'s secret or token is used.
        #[serde(default)]
        auth: Option<EntraAuth>,
        /// For `auth = "oidc"` with GitHub: the audience asked of GitHub.
        #[serde(default)]
        oidc_audience: Option<NonEmptyString>,
        /// Replaces `setup`'s `tenant_id` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        tenant_id: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `client_id` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        client_id: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `client_secret` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        client_secret: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `federated_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        federated_token: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `federated_token_file` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        federated_token_file: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `oidc_request_url` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        oidc_request_url: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `oidc_request_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        oidc_request_token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for CrowdStrike Falcon.
    CrowdstrikeBacktest, "CrowdstrikeBacktest", {
        /// Replaces `setup`'s `client_id` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        client_id: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `client_secret` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        client_secret: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for HarfangLab.
    HarfangLabBacktest, "HarfangLabBacktest", {
        /// Replaces `setup`'s `api_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Elastic Security.
    ElasticBacktest, "ElasticBacktest", {
        /// Replaces `setup`'s `api_key` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_key: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Sysdig Secure.
    SysdigBacktest, "SysdigBacktest", {
        /// Replaces `setup`'s `api_token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_token: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Bitdefender GravityZone.
    BitdefenderBacktest, "BitdefenderBacktest", {
        /// Replaces `setup`'s `api_key` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_key: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Exabeam New-Scale SIEM.
    ExabeamBacktest, "ExabeamBacktest", {
        /// Replaces `setup`'s `client_id` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        client_id: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `client_secret` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        client_secret: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Google Security Operations.
    GoogleSecopsBacktest, "GoogleSecopsBacktest", {
        /// Replaces `setup`'s `credentials` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        credentials: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Rapid7 SIEM. Rapid7 takes no backtest yet.
    Rapid7Backtest, "Rapid7Backtest", {
        /// Replaces `setup`'s `api_key` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_key: Option<EnvPlaceholder>
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Datadog Cloud SIEM.
    DatadogBacktest, "DatadogBacktest", {
        /// Replaces `setup`'s `api_key` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        api_key: Option<EnvPlaceholder>,
        /// Replaces `setup`'s `app_key` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        app_key: Option<EnvPlaceholder>,
        /// Let a backtest run a Datadog historical job (beta): the one write a backtest
        /// makes. It creates a job object, notifies no one, and needs
        /// `security_monitoring_rules_write`. With a read-only backtest credential the
        /// backtest estimates instead.
        #[serde(default)]
        native_jobs: bool
    }
);

backtest_table!(
    /// `[tenants.backtest]` for Graylog.
    GraylogBacktest, "GraylogBacktest", {
        /// Replaces `setup`'s `token` for a backtest: a `$NAME` placeholder.
        #[serde(default, skip_serializing)]
        token: Option<EnvPlaceholder>
    }
);

/// The key of `[tenants.backtest]` that is not a credential: Datadog's opt-in
/// to a historical job.
pub const NATIVE_JOBS_KEY: &str = "native_jobs";

/// The credential keys `[tenants.backtest]` of *platform* takes, in the table's
/// order: the `setup` keys a backtest may replace (never a URL, a workspace id
/// or any other setting, which stay the `setup`'s). Empty for a platform with
/// no model.
#[must_use]
pub fn backtest_credential_keys(platform: PlatformId) -> Vec<&'static str> {
    fn keys<T: crate::from_node::Model>() -> Vec<&'static str> {
        T::FIELDS
            .iter()
            .map(|(_, serialised)| *serialised)
            .filter(|key| *key != NATIVE_JOBS_KEY)
            .collect()
    }
    match platform {
        PlatformId::Sentinel => keys::<SentinelBacktest>(),
        PlatformId::Splunk => keys::<SplunkBacktest>(),
        PlatformId::CarbonBlackCloud => keys::<CarbonBlackCloudBacktest>(),
        PlatformId::SentinelOne => keys::<SentinelOneBacktest>(),
        PlatformId::MicrosoftDefender => keys::<MicrosoftDefenderBacktest>(),
        PlatformId::Crowdstrike => keys::<CrowdstrikeBacktest>(),
        PlatformId::Harfanglab => keys::<HarfangLabBacktest>(),
        PlatformId::Elastic => keys::<ElasticBacktest>(),
        PlatformId::Sysdig => keys::<SysdigBacktest>(),
        PlatformId::Bitdefender => keys::<BitdefenderBacktest>(),
        PlatformId::Exabeam => keys::<ExabeamBacktest>(),
        PlatformId::GoogleSecops => keys::<GoogleSecopsBacktest>(),
        PlatformId::Datadog => keys::<DatadogBacktest>(),
        PlatformId::Graylog => keys::<GraylogBacktest>(),
        PlatformId::Rapid7 => keys::<Rapid7Backtest>(),
    }
}

/// `[tenants.setup]` for Microsoft Sentinel.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SentinelSetup", after = "sentinel_credential")]
pub struct SentinelSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Azure resource group of the workspace.
    pub resource_group: String,
    /// Log Analytics workspace name.
    pub workspace_name: String,
    /// Log Analytics workspace ID.
    pub workspace_id: String,
    /// Entra ID tenant ID.
    pub azure_tenant_id: String,
    /// Azure subscription ID.
    pub azure_subscription_id: String,
    /// App registration client ID.
    pub azure_client_id: String,
    /// App registration client secret, for `auth = "client_secret"` (required there).
    #[serde(default, skip_serializing)]
    pub azure_client_secret: Option<String>,
    /// Sign in with the client secret (`client_secret`, the default) or with an
    /// OpenID Connect token (`oidc`), which stores no secret. `oidc` takes exactly one of
    /// `azure_federated_token`, `azure_federated_token_file`, or
    /// `azure_oidc_request_url` with `azure_oidc_request_token`.
    #[serde(default = "client_secret_auth")]
    pub auth: EntraAuth,
    /// For `auth = "oidc"`: an OpenID Connect token (a JWT) the app registration trusts,
    /// from a variable (GitLab's `id_tokens`).
    #[serde(default, skip_serializing)]
    pub azure_federated_token: Option<NonEmptyString>,
    /// For `auth = "oidc"`: a file that holds an OpenID Connect token, read at every
    /// sign-in (Kubernetes workload identity's `$AZURE_FEDERATED_TOKEN_FILE`).
    #[serde(default)]
    pub azure_federated_token_file: Option<NonEmptyString>,
    /// For `auth = "oidc"`: GitHub Actions' `$ACTIONS_ID_TOKEN_REQUEST_URL` (the job needs
    /// `id-token: write`). opentide requests an OpenID Connect token from it at every
    /// sign-in. Set with `azure_oidc_request_token`.
    #[serde(default)]
    pub azure_oidc_request_url: Option<NonEmptyString>,
    /// For `auth = "oidc"`: GitHub Actions' `$ACTIONS_ID_TOKEN_REQUEST_TOKEN`. Set with
    /// `azure_oidc_request_url`.
    #[serde(default, skip_serializing)]
    pub azure_oidc_request_token: Option<NonEmptyString>,
    /// For `auth = "oidc"` with GitHub: the audience asked of GitHub;
    /// `api://AzureADTokenExchange` when left out.
    #[serde(default)]
    pub azure_oidc_audience: Option<NonEmptyString>,
}
debug_redacting!(SentinelSetup {
    ssl,
    resource_group,
    workspace_name,
    workspace_id,
    azure_tenant_id,
    azure_subscription_id,
    azure_client_id,
    azure_client_secret: redacted,
    auth,
    azure_federated_token: redacted,
    azure_federated_token_file,
    azure_oidc_request_url,
    azure_oidc_request_token: redacted,
    azure_oidc_audience
});

crate::objects::platform::literal_enum! {
    /// How a tenant signs in to Entra ID: `client_secret` (the app registration's
    /// secret) or `oidc` (an OpenID Connect token, workload identity federation).
    EntraAuth { ClientSecret = "client_secret", Oidc = "oidc", }
}

fn client_secret_auth() -> EntraAuth {
    EntraAuth::ClientSecret
}

/// The keys of an Entra ID credential a tenant sets (`SentinelSetup`,
/// `MicrosoftDefenderSetup`): each key's name and whether the setup has it.
struct CredentialKeys {
    auth: (&'static str, EntraAuth),
    secret: (&'static str, bool),
    token: (&'static str, bool),
    token_file: (&'static str, bool),
    request_url: (&'static str, bool),
    request_token: (&'static str, bool),
    audience: (&'static str, bool),
}

impl CredentialKeys {
    /// What is wrong with the credential, or `None`. `client_secret` takes
    /// the secret and none of the OpenID Connect keys; `oidc` takes none
    /// of the secret and exactly one token: the token, the token file, or
    /// GitHub's URL with its request token (both, with an optional audience).
    fn problem(&self) -> Option<String> {
        let (auth, kind) = self.auth;
        let federated = [
            self.token,
            self.token_file,
            self.request_url,
            self.request_token,
            self.audience,
        ];
        if kind == EntraAuth::ClientSecret {
            if let Some((key, _)) = federated.into_iter().find(|key| key.1) {
                return Some(format!(
                    "{key} is an OpenID Connect setting: set {auth} = \"oidc\" to use it, \
                     or remove it"
                ));
            }
            return (!self.secret.1).then(|| {
                format!(
                    "{} is missing: set it, or set {auth} = \"oidc\" to sign in with an \
                     OpenID Connect token",
                    self.secret.0
                )
            });
        }
        if self.secret.1 {
            return Some(format!(
                "{} is set with {auth} = \"oidc\": remove it, or use \"client_secret\"",
                self.secret.0
            ));
        }
        if self.request_url.1 != self.request_token.1 {
            let (set, missing) = if self.request_url.1 {
                (self.request_url.0, self.request_token.0)
            } else {
                (self.request_token.0, self.request_url.0)
            };
            return Some(format!(
                "{set} is set without {missing}: GitHub Actions' OpenID Connect token needs both"
            ));
        }
        if self.audience.1 && !self.request_url.1 {
            return Some(format!(
                "{} is the audience of GitHub Actions' OpenID Connect token: set it with {} \
                 and {}",
                self.audience.0, self.request_url.0, self.request_token.0
            ));
        }
        let set: Vec<&str> = [self.token, self.token_file, self.request_url]
            .into_iter()
            .filter_map(|(key, set)| set.then_some(key))
            .collect();
        match set.len() {
            1 => None,
            0 => Some(format!(
                "{auth} = \"oidc\" needs a token: set {}, {}, or {} with {}",
                self.token.0, self.token_file.0, self.request_url.0, self.request_token.0
            )),
            _ => Some(format!(
                "{auth} = \"oidc\" sets more than one token ({}): keep one",
                set.join(", ")
            )),
        }
    }
}

/// Reports a credential's problem on the setup table (`after`).
fn credential_problem(problem: Option<String>, node: Node<'_>, cx: &mut Context) -> bool {
    let Some(message) = problem else { return true };
    value_error(cx, message, node);
    false
}

/// `[tenants.setup]` of Sentinel: one credential (after the fields).
fn sentinel_credential(setup: &SentinelSetup, node: Node<'_>, cx: &mut Context) -> bool {
    credential_problem(
        CredentialKeys {
            auth: ("auth", setup.auth),
            secret: ("azure_client_secret", setup.azure_client_secret.is_some()),
            token: (
                "azure_federated_token",
                setup.azure_federated_token.is_some(),
            ),
            token_file: (
                "azure_federated_token_file",
                setup.azure_federated_token_file.is_some(),
            ),
            request_url: (
                "azure_oidc_request_url",
                setup.azure_oidc_request_url.is_some(),
            ),
            request_token: (
                "azure_oidc_request_token",
                setup.azure_oidc_request_token.is_some(),
            ),
            audience: ("azure_oidc_audience", setup.azure_oidc_audience.is_some()),
        }
        .problem(),
        node,
        cx,
    )
}
tenant!(
    /// `[[tenants]]` for Microsoft Sentinel.
    SentinelTenant, "SentinelTenant", SentinelSetup, SentinelBacktest
);
platform!(
    /// Merged `platforms/sentinel.toml`.
    SentinelConfiguration, "SentinelConfiguration", SentinelTenant
);

fn random() -> String {
    "random".to_owned()
}

fn bool_true() -> BoolOrPlaceholder {
    BoolOrPlaceholder::Bool(true)
}

/// `[tenants.setup]` for Splunk.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SplunkSetup")]
pub struct SplunkSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Splunk management URL.
    pub url: String,
    /// Splunk management port.
    pub port: IntOrString,
    /// Splunk app the searches are saved in.
    pub app: String,
    /// Splunk authentication token.
    #[serde(default, skip_serializing)]
    pub token: String,
    /// Save rules as Enterprise Security correlation searches.
    #[serde(default = "bool_true")]
    pub correlation_searches: BoolOrPlaceholder,
    /// Splunk `allow_skew`.
    #[serde(default)]
    pub allow_skew: Option<Skew>,
    /// Minutes added to the computed schedule: an integer, not a `$NAME`
    /// placeholder, which `deploy` does not resolve for it.
    #[serde(default)]
    pub schedule_offset: i64,
    /// How a search's cron minute is chosen.
    #[serde(default = "random")]
    pub frequency_scheduling: String,
    /// Alert actions a rule may enable.
    #[serde(default)]
    pub actions_enabled: Option<Vec<String>>,
    /// Alert actions enabled when a rule names none.
    #[serde(default)]
    pub default_actions: Option<Vec<String>>,
    /// The instance runs Splunk Enterprise Security: `true` or `false`, not
    /// a `$NAME` placeholder, which `deploy` does not resolve for it.
    #[serde(default)]
    pub enterprise_security: bool,
}
debug_redacting!(SplunkSetup {
    ssl,
    url,
    port,
    app,
    token: redacted,
    correlation_searches,
    allow_skew,
    schedule_offset,
    frequency_scheduling,
    actions_enabled,
    default_actions,
    enterprise_security
});
tenant!(
    /// `[[tenants]]` for Splunk.
    SplunkTenant, "SplunkTenant", SplunkSetup, SplunkBacktest
);
/// A `[[macros]]` entry of `platforms/splunk.toml` (splunk-macros-1.0,
/// `splunk.macros::1.0`, #3554): an organisation's Splunk search macro,
/// defined on the Splunk tenants it names. `opentide_workspace::splunk_macros`
/// reads and checks it, under the `splunk_macro_*` codes; this model is its
/// shape for the editor's schema.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SplunkMacro")]
pub struct SplunkMacro {
    /// The macro's name, without its argument count (`^[A-Za-z0-9_-]+$`).
    pub name: String,
    /// The argument names, in call order: their number is the arity.
    #[serde(default)]
    pub args: Vec<String>,
    /// What a call expands to; `$arg$` stands for an argument.
    pub definition: String,
    /// The definition is an eval expression.
    #[serde(default)]
    pub iseval: bool,
    /// An eval expression over the arguments that refuses a call.
    #[serde(default)]
    pub validation: String,
    /// The message of a `validation` that fails.
    #[serde(default)]
    pub errormsg: String,
    /// Why it exists; sent, and shown in Splunk Web.
    #[serde(default)]
    pub description: String,
    /// The app it is written to; the tenant's `setup.app` when absent.
    #[serde(default)]
    pub app: Option<String>,
    /// `app` (visible in its app) or `global` (in every app).
    #[serde(default)]
    pub sharing: Option<String>,
    /// The names of the `[[tenants]]` it is defined on.
    pub tenants: NonEmptyList<String>,
    /// `false` reads the entry as absent.
    #[serde(default = "falco_entry_enabled")]
    pub enabled: bool,
}

/// Merged `platforms/splunk.toml`: `[platform]`, `[[modifiers]]`, its
/// `[[tenants]]`, and the organisation's search `[[macros]]` for those
/// tenants (splunk-macros-1.0, #3554).
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SplunkConfiguration")]
pub struct SplunkConfiguration {
    /// Platform identity.
    #[serde(default)]
    pub platform: PlatformIdentity,
    /// Deploy-time rule modifiers.
    #[serde(default)]
    pub modifiers: Vec<Modifier>,
    /// The platform's `[[tenants]]`: one per tenant a rule can be deployed to.
    #[serde(default)]
    pub tenants: Vec<SplunkTenant>,
    /// The organisation's search macros, each on the tenants it names.
    #[serde(default)]
    pub macros: Vec<SplunkMacro>,
}

/// `[tenants.setup]` for Carbon Black Cloud.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "CarbonBlackCloudSetup")]
pub struct CarbonBlackCloudSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Carbon Black Cloud API URL.
    pub url: String,
    /// Organisation key.
    pub org_key: String,
    /// API token.
    #[serde(skip_serializing)]
    pub token: String,
    /// Watchlist the rules are added to.
    #[serde(default)]
    pub watchlist: Option<String>,
    /// Organisations the watchlist applies to.
    #[serde(default)]
    pub organizations: Option<Vec<String>>,
}
debug_redacting!(CarbonBlackCloudSetup {
    ssl,
    url,
    org_key,
    token: redacted,
    watchlist,
    organizations
});
tenant!(
    /// `[[tenants]]` for Carbon Black Cloud.
    CarbonBlackCloudTenant, "CarbonBlackCloudTenant", CarbonBlackCloudSetup, CarbonBlackCloudBacktest
);
platform!(
    /// Merged `platforms/carbon_black_cloud.toml`.
    CarbonBlackCloudConfiguration, "CarbonBlackCloudConfiguration", CarbonBlackCloudTenant
);

/// `[tenants.setup]` for SentinelOne.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SentinelOneSetup")]
pub struct SentinelOneSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// SentinelOne console URL.
    pub url: String,
    /// Account ID the rules belong to.
    pub account_id: IntOrString,
    /// API token.
    #[serde(skip_serializing)]
    pub api_token: String,
    /// Site ID.
    #[serde(default)]
    pub site_id: Option<IntOrString>,
}
debug_redacting!(SentinelOneSetup {
    ssl,
    url,
    account_id,
    api_token: redacted,
    site_id
});
tenant!(
    /// `[[tenants]]` for SentinelOne.
    SentinelOneTenant, "SentinelOneTenant", SentinelOneSetup, SentinelOneBacktest
);
platform!(
    /// Merged `platforms/sentinel_one.toml`.
    SentinelOneConfiguration, "SentinelOneConfiguration", SentinelOneTenant
);

/// `[tenants.setup]` for Microsoft Defender.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "MicrosoftDefenderSetup", after = "defender_credential")]
pub struct MicrosoftDefenderSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Entra ID tenant ID.
    pub tenant_id: String,
    /// App registration client ID.
    pub client_id: String,
    /// App registration client secret, for `auth = "client_secret"` (required there).
    #[serde(default, skip_serializing)]
    pub client_secret: Option<String>,
    /// Sign in with the client secret (`client_secret`, the default) or with an
    /// OpenID Connect token (`oidc`), which stores no secret. `oidc` takes exactly one of
    /// `federated_token`, `federated_token_file`, or `oidc_request_url` with
    /// `oidc_request_token`.
    #[serde(default = "client_secret_auth")]
    pub auth: EntraAuth,
    /// For `auth = "oidc"`: an OpenID Connect token (a JWT) the app registration trusts,
    /// from a variable (GitLab's `id_tokens`).
    #[serde(default, skip_serializing)]
    pub federated_token: Option<NonEmptyString>,
    /// For `auth = "oidc"`: a file that holds an OpenID Connect token, read at every
    /// sign-in (Kubernetes workload identity's `$AZURE_FEDERATED_TOKEN_FILE`).
    #[serde(default)]
    pub federated_token_file: Option<NonEmptyString>,
    /// For `auth = "oidc"`: GitHub Actions' `$ACTIONS_ID_TOKEN_REQUEST_URL` (the job needs
    /// `id-token: write`). opentide requests an OpenID Connect token from it at every
    /// sign-in. Set with `oidc_request_token`.
    #[serde(default)]
    pub oidc_request_url: Option<NonEmptyString>,
    /// For `auth = "oidc"`: GitHub Actions' `$ACTIONS_ID_TOKEN_REQUEST_TOKEN`. Set with
    /// `oidc_request_url`.
    #[serde(default, skip_serializing)]
    pub oidc_request_token: Option<NonEmptyString>,
    /// For `auth = "oidc"` with GitHub: the audience asked of GitHub;
    /// `api://AzureADTokenExchange` when left out.
    #[serde(default)]
    pub oidc_audience: Option<NonEmptyString>,
}
debug_redacting!(MicrosoftDefenderSetup {
    ssl,
    tenant_id,
    client_id,
    client_secret: redacted,
    auth,
    federated_token: redacted,
    federated_token_file,
    oidc_request_url,
    oidc_request_token: redacted,
    oidc_audience
});

/// `[tenants.setup]` of Microsoft Defender: one credential (after the fields).
fn defender_credential(setup: &MicrosoftDefenderSetup, node: Node<'_>, cx: &mut Context) -> bool {
    credential_problem(
        CredentialKeys {
            auth: ("auth", setup.auth),
            secret: ("client_secret", setup.client_secret.is_some()),
            token: ("federated_token", setup.federated_token.is_some()),
            token_file: ("federated_token_file", setup.federated_token_file.is_some()),
            request_url: ("oidc_request_url", setup.oidc_request_url.is_some()),
            request_token: ("oidc_request_token", setup.oidc_request_token.is_some()),
            audience: ("oidc_audience", setup.oidc_audience.is_some()),
        }
        .problem(),
        node,
        cx,
    )
}

/// `[tenants.parameters]` for Microsoft Defender.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "MicrosoftDefenderParameters")]
pub struct MicrosoftDefenderParameters {
    /// Device groups a rule's scope may name.
    #[serde(default)]
    pub device_groups: Option<Vec<String>>,
}
tenant!(
    /// `[[tenants]]` for Microsoft Defender.
    MicrosoftDefenderTenant, "MicrosoftDefenderTenant", MicrosoftDefenderSetup, MicrosoftDefenderBacktest,
    parameters: Option<MicrosoftDefenderParameters>
);
platform!(
    /// Merged `platforms/microsoft_defender.toml`.
    MicrosoftDefenderConfiguration,
    "MicrosoftDefenderConfiguration",
    MicrosoftDefenderTenant
);

/// `[tenants.setup]` for CrowdStrike Falcon.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "CrowdstrikeSetup")]
pub struct CrowdstrikeSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Falcon API base URL.
    pub api: String,
    /// API client ID.
    pub client_id: String,
    /// API client secret.
    #[serde(skip_serializing)]
    pub client_secret: String,
    /// Customer ID (CID).
    pub customer_id: String,
}
debug_redacting!(CrowdstrikeSetup {
    ssl,
    api,
    client_id,
    client_secret: redacted,
    customer_id
});
tenant!(
    /// `[[tenants]]` for CrowdStrike Falcon.
    CrowdstrikeTenant, "CrowdstrikeTenant", CrowdstrikeSetup, CrowdstrikeBacktest
);
platform!(
    /// Merged `platforms/crowdstrike.toml`.
    CrowdstrikeConfiguration, "CrowdstrikeConfiguration", CrowdstrikeTenant
);

/// The keys a HarfangLab tenant's setup no longer takes, each with the
/// error it fails with: `type` was removed in platform-harfanglab 1.6, as
/// every tenant takes both Sigma rules and YARA files.
pub const REMOVED_HARFANGLAB_KEYS: [(&str, &str); 1] = [(
    "type",
    "`type` is removed: a HarfangLab tenant takes both Sigma and YARA rules, and each \
     rule's own `sigma` or `yara` block picks its kind; delete this key",
)];

/// The names of [`REMOVED_HARFANGLAB_KEYS`], which the closed model leaves
/// to [`no_removed_harfanglab_keys`].
const REMOVED_HARFANGLAB_NAMES: &[&str] = &["type"];

/// Each removed key of a HarfangLab setup fails on its key, with why it went
/// and what to do; the other keys are still checked.
fn no_removed_harfanglab_keys(node: Node<'_>, cx: &mut Context) -> bool {
    if let Value::Map(entries) = node.value() {
        for entry in entries {
            let Some(key) = entry.key.as_str() else {
                continue;
            };
            if let Some((_, message)) = REMOVED_HARFANGLAB_KEYS
                .iter()
                .find(|(name, _)| *name == key)
            {
                cx.at_key(key, |cx| value_error(cx, *message, entry.value));
            }
        }
    }
    true
}

/// `[tenants.setup]` for HarfangLab.
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(
    model = "HarfangLabSetup",
    before = "no_removed_harfanglab_keys",
    tolerate = "REMOVED_HARFANGLAB_NAMES"
)]
pub struct HarfangLabSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// HarfangLab manager URL.
    pub url: String,
    /// API token.
    #[serde(skip_serializing)]
    pub api_token: String,
    /// The source Sigma rules are written to. HarfangLab answers 404 for the
    /// id of a YARA source here.
    #[serde(default)]
    pub sigma_source_id: Option<String>,
    /// The source YARA files are written to. HarfangLab answers 404 for the
    /// id of a Sigma source here.
    #[serde(default)]
    pub yara_source_id: Option<String>,
    /// Deprecated: the source both kinds are written to, as the fallback for
    /// whichever of `sigma_source_id` and `yara_source_id` is not set. A
    /// source serves one kind, so set the two keys instead
    /// (`harfanglab_source_id_deprecated`).
    #[serde(default)]
    pub source_id: Option<String>,
}
debug_redacting!(HarfangLabSetup {
    ssl,
    url,
    api_token: redacted,
    sigma_source_id,
    yara_source_id,
    source_id
});

/// The id of a HarfangLab source that takes Sigma rules.
///
/// A source takes one kind: HarfangLab answers 404 for a Sigma rule sent to a
/// YARA source's id. A distinct type from [`YaraSourceId`], with no
/// conversion between them, so a Sigma write cannot be given a YARA source's
/// id: the mix-up does not compile.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SigmaSourceId(String);

/// The id of a HarfangLab source that takes YARA files (see [`SigmaSourceId`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct YaraSourceId(String);

macro_rules! source_id {
    ($name:ident) => {
        impl $name {
            /// The id as the tenant's setup holds it.
            #[must_use]
            pub fn new(id: impl Into<String>) -> Self {
                Self(id.into())
            }

            /// The id's text.
            #[must_use]
            pub fn as_str(&self) -> &str {
                &self.0
            }
        }
    };
}
source_id!(SigmaSourceId);
source_id!(YaraSourceId);
tenant!(
    /// `[[tenants]]` for HarfangLab.
    HarfangLabTenant, "HarfangLabTenant", HarfangLabSetup, HarfangLabBacktest
);
platform!(
    /// Merged `platforms/harfanglab.toml`.
    HarfangLabConfiguration, "HarfangLabConfiguration", HarfangLabTenant
);

fn default_space() -> String {
    "default".to_owned()
}

/// `[tenants.setup]` for Elastic Security.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "ElasticSetup")]
pub struct ElasticSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Kibana URL.
    pub url: String,
    /// Elasticsearch URL.
    pub elasticsearch_url: String,
    /// API key: a `$NAME` placeholder.
    pub api_key: EnvPlaceholder,
    /// Kibana space the rules are saved in.
    #[serde(default = "default_space")]
    pub space: String,
    /// Index patterns rules search.
    #[serde(default)]
    pub index: Option<Vec<String>>,
    /// Tags added to every rule.
    #[serde(default)]
    pub tags: Option<Vec<String>>,
    /// Apply alert suppression settings.
    #[serde(default = "bool_true")]
    pub suppression: BoolOrPlaceholder,
    /// Stack version the tenant runs.
    #[serde(default)]
    pub version: Option<Matching<ElasticVersionPattern>>,
}
tenant!(
    /// `[[tenants]]` for Elastic Security.
    ElasticTenant, "ElasticTenant", ElasticSetup, ElasticBacktest
);
platform!(
    /// Merged `platforms/elastic.toml`.
    ElasticConfiguration, "ElasticConfiguration", ElasticTenant
);

/// `[tenants.setup]` for Sysdig Secure.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SysdigSetup")]
pub struct SysdigSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Sysdig Secure base URL.
    pub url: String,
    /// API token: a `$NAME` placeholder.
    pub api_token: EnvPlaceholder,
    /// Runtime policies of the tenant, a flat list: a rule whose block
    /// names no `policies` joins those whose type is the one its source
    /// joins, the type being the tenant's (sysdig-1.1, Tenant setup).
    #[serde(default)]
    #[from_node(with = "sysdig_tenant_policies")]
    pub policies: SysdigTenantPolicies,
    /// Tags added to every rule.
    #[serde(default)]
    pub tags: Option<Vec<String>>,
}

/// One policy of `[[tenants.setup.policies]]`: its Sysdig id and, for readers
/// of the file, a name and a description. Deploy addresses the policy by `id`
/// alone.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct SysdigTenantPolicy {
    /// The Sysdig policy id, a positive integer.
    #[schemars(range(min = 1))]
    pub id: i64,
    /// A label: the policy's name on the tenant, as the file's reader knows it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// A label: what the policy is for. Never compared with the tenant.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
}

/// The tenant's policies a custom rule may join, in file order.
pub type SysdigTenantPolicies = Vec<SysdigTenantPolicy>;

/// What `[tenants.setup.policies]` is: a list of policies, one
/// `[[tenants.setup.policies]]` table each.
const TENANT_POLICIES_SHAPE: &str = "policies is a list of { id, name, description } tables, \
    written [[tenants.setup.policies]]";

/// `[tenants.setup.policies]` (sysdig-1.1, Tenant setup): a list of tables,
/// each with an integer `id` of at least 1, distinct within the tenant, and
/// optional string `name` and `description`. Anything else is
/// `sysdig_tenant_policies`, at the value it concerns: the table keyed by
/// policy type of earlier releases above all, which the list replaced.
pub fn sysdig_tenant_policies(node: Node<'_>, cx: &mut Context) -> Option<SysdigTenantPolicies> {
    let Value::Seq(items) = node.value() else {
        let message = if matches!(node.value(), Value::Map(_)) {
            format!(
                "policies is no longer a table keyed by policy type: a flat list replaced it. \
                 {TENANT_POLICIES_SHAPE}, with the policy type left out"
            )
        } else {
            TENANT_POLICIES_SHAPE.to_owned()
        };
        tenant_policies_error(cx, message, node);
        return None;
    };
    let mut listed: SysdigTenantPolicies = Vec::new();
    let mut valid = true;
    for (index, item) in items.iter().enumerate() {
        let read = cx
            .child(PathSegment::Index(index), item, |item, cx| {
                let policy = tenant_policy(item, cx)?;
                if listed.iter().any(|held| held.id == policy.id) {
                    tenant_policies_error(
                        cx,
                        format!("policies names policy {} twice", policy.id),
                        item,
                    );
                    return None;
                }
                Some(policy)
            })
            .flatten();
        match read {
            Some(policy) => listed.push(policy),
            None => valid = false,
        }
    }
    valid.then_some(listed)
}

/// A `sysdig_tenant_policies` error at `node`.
fn tenant_policies_error(cx: &mut Context, message: impl Into<String>, node: Node<'_>) {
    cx.error(
        ErrorKind::Constraint("sysdig_tenant_policies"),
        message,
        node,
    );
}

/// One `{ id, name, description }` of [`sysdig_tenant_policies`].
fn tenant_policy(node: Node<'_>, cx: &mut Context) -> Option<SysdigTenantPolicy> {
    let Value::Map(entries) = node.value() else {
        tenant_policies_error(cx, "each policy is a table { id, name, description }", node);
        return None;
    };
    let mut id = None;
    let mut name = None;
    let mut description = None;
    let mut valid = true;
    for entry in entries {
        let key = entry.key.as_str().unwrap_or_default().to_owned();
        let read = cx.child(PathSegment::Key(key.clone()), entry.value, |value, cx| {
            let message = match (key.as_str(), value.value()) {
                ("id", Value::Int(read)) if read >= 1 => {
                    id = Some(read);
                    return true;
                }
                ("name", Value::Str(text)) => {
                    name = Some(text.to_owned());
                    return true;
                }
                ("description", Value::Str(text)) => {
                    description = Some(text.to_owned());
                    return true;
                }
                ("id", _) => "id is a Sysdig policy id, an integer of at least 1".to_owned(),
                ("name", _) => "name is a string, the policy's label".to_owned(),
                ("description", _) => "description is a string, the policy's label".to_owned(),
                (other, _) => format!(
                    "{} is not a key of a policy; a policy is {{ id, name, description }}",
                    super::repr::quote(other)
                ),
            };
            tenant_policies_error(cx, message, value);
            false
        });
        valid &= read == Some(true);
    }
    if !valid {
        return None;
    }
    if id.is_none() {
        tenant_policies_error(cx, "a policy has no id", node);
    }
    Some(SysdigTenantPolicy {
        id: id?,
        name,
        description,
    })
}

tenant!(
    /// `[[tenants]]` for Sysdig Secure.
    SysdigTenant, "SysdigTenant", SysdigSetup, SysdigBacktest
);
/// A list item of a `[[lists]]` entry of `platforms/sysdig.toml`: a string,
/// or a number kept as the file writes it.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum SysdigFalcoItem {
    /// A string.
    Str(String),
    /// An integer.
    Int(i64),
    /// A number.
    Float(f64),
}

fn falco_entry_enabled() -> bool {
    true
}

/// A `[[macros]]` entry of `platforms/sysdig.toml` (sysdig-falco-1.0 rev. 3,
/// #3560): an organisation's Falco macro, defined on the Sysdig tenants it
/// names. `opentide_workspace::sysdig_falco` reads and checks it, under the
/// `sysdig_falco_*` codes; this model is its shape for the editor's schema.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SysdigFalcoMacro")]
pub struct SysdigFalcoMacro {
    /// The macro's name, a Falco identifier.
    pub name: String,
    /// The names of the `[[tenants]]` it is defined on.
    pub tenants: NonEmptyList<String>,
    /// Its condition; an appending one starts with `and` or `or`.
    pub condition: String,
    /// Why it exists; never sent.
    #[serde(default)]
    pub description: Option<String>,
    /// Append the condition to the macro of that name on the tenant.
    #[serde(default)]
    pub append: bool,
    /// `false` reads the entry as absent: deploy keeps no copy of it.
    #[serde(default = "falco_entry_enabled")]
    pub enabled: bool,
}

/// A `[[lists]]` entry of `platforms/sysdig.toml` (sysdig-falco-1.0 rev. 3,
/// #3560): an organisation's Falco list, defined on the Sysdig tenants it
/// names. `opentide_workspace::sysdig_falco` reads and checks it, under the
/// `sysdig_falco_*` codes; this model is its shape for the editor's schema.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SysdigFalcoList")]
pub struct SysdigFalcoList {
    /// The list's name, a Falco identifier.
    pub name: String,
    /// The names of the `[[tenants]]` it is defined on.
    pub tenants: NonEmptyList<String>,
    /// Its items, strings or numbers; an appending list has at least one.
    pub items: Vec<SysdigFalcoItem>,
    /// Why it exists; never sent.
    #[serde(default)]
    pub description: Option<String>,
    /// Append the items to the list of that name on the tenant.
    #[serde(default)]
    pub append: bool,
    /// `false` reads the entry as absent: deploy keeps no copy of it.
    #[serde(default = "falco_entry_enabled")]
    pub enabled: bool,
}

/// Merged `platforms/sysdig.toml`: `[platform]`, `[[modifiers]]`, its
/// `[[tenants]]`, and the organisation's Falco `[[macros]]` and `[[lists]]`
/// for those tenants (#3560).
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "SysdigConfiguration")]
pub struct SysdigConfiguration {
    /// Platform identity.
    #[serde(default)]
    pub platform: PlatformIdentity,
    /// Deploy-time rule modifiers.
    #[serde(default)]
    pub modifiers: Vec<Modifier>,
    /// The platform's `[[tenants]]`: one per tenant a rule can be deployed to.
    #[serde(default)]
    pub tenants: Vec<SysdigTenant>,
    /// The organisation's Falco macros, each on the tenants it names.
    #[serde(default)]
    pub macros: Vec<SysdigFalcoMacro>,
    /// The organisation's Falco lists, each on the tenants it names.
    #[serde(default)]
    pub lists: Vec<SysdigFalcoList>,
}

/// A GravityZone id, 24 lower-case hex digits (`GravityZoneId`).
pub type GravityZoneId = Matching<GravityZoneIdPattern>;

/// An `endpoint_tags` entry: the GravityZone tag and the company that owns
/// it (`BitdefenderEndpointTag`).
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "BitdefenderEndpointTag")]
pub struct BitdefenderEndpointTag {
    /// GravityZone tag id, 24 hex.
    pub tag_id: GravityZoneId,
    /// Company id of the tag, 24 hex.
    pub company_id: GravityZoneId,
}

/// `[tenants.setup.targets]`: default targets for blocks that set none
/// (`BitdefenderTenantTargets`). The same shape as a block's `targets`
/// (`bitdefender_targets_shape`): exactly one of the two lists, non-empty. A
/// default never means "no targets": a tenant that applies rules to the
/// whole company leaves `targets` out.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "BitdefenderTenantTargets")]
pub struct BitdefenderTenantTargets {
    /// Aliases from the tenant's endpoint_tags table.
    #[serde(default)]
    pub endpoint_tags: Option<NonEmptyList<Matching<TargetAliasPattern>>>,
    /// Aliases from the tenant's companies table.
    #[serde(default)]
    pub companies: Option<NonEmptyList<Matching<TargetAliasPattern>>>,
}

/// `targets`: a [`BitdefenderTenantTargets`] that sets exactly one list
/// (after the fields).
pub fn tenant_targets(
    node: Node<'_>,
    cx: &mut Context,
) -> Option<Option<BitdefenderTenantTargets>> {
    let targets = Option::<BitdefenderTenantTargets>::from_node(node, cx)?;
    if let Some(set) = &targets
        && set.endpoint_tags.is_none() == set.companies.is_none()
    {
        value_error(
            cx,
            "targets sets exactly one of endpoint_tags and companies \
             (bitdefender_targets_shape); leave targets out for the whole company",
            node,
        );
        return None;
    }
    Some(targets)
}

crate::objects::platform::literal_enum! {
    /// `personal` or `service`.
    BitdefenderKeyType { Personal = "personal", Service = "service", }
}

fn personal() -> BitdefenderKeyType {
    BitdefenderKeyType::Personal
}

/// `[tenants.setup]` for Bitdefender GravityZone.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "BitdefenderSetup")]
pub struct BitdefenderSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Control Center API Access URL, ending in /api. Calls go to
    /// `<url>/v1.0/jsonrpc/incidents`.
    pub url: String,
    /// GravityZone API key with the Incidents API. Must be a $NAME placeholder.
    pub api_key: EnvPlaceholder,
    /// personal: HTTP Basic with the key as user name; service: X-API-Key header.
    #[serde(default = "personal")]
    pub key_type: BitdefenderKeyType,
    /// Partner tenants: the company that owns created rules.
    #[serde(default)]
    pub company_id: Option<GravityZoneId>,
    /// false for subscriptions without automatic actions.
    #[serde(default = "yes")]
    pub automatic_actions: bool,
    /// Default targets for blocks that set none.
    #[serde(default)]
    #[from_node(with = "tenant_targets")]
    pub targets: Option<BitdefenderTenantTargets>,
    /// Alias to {tag_id, company_id}.
    #[serde(default)]
    pub endpoint_tags: indexmap::IndexMap<String, BitdefenderEndpointTag>,
    /// Alias to company id.
    #[serde(default)]
    pub companies: indexmap::IndexMap<String, GravityZoneId>,
    /// Tags added to every rule.
    #[serde(default)]
    pub tags: Vec<String>,
}
tenant!(
    /// `[[tenants]]` for Bitdefender GravityZone.
    BitdefenderTenant, "BitdefenderTenant", BitdefenderSetup, BitdefenderBacktest
);
platform!(
    /// Merged `platforms/bitdefender.toml`.
    BitdefenderConfiguration, "BitdefenderConfiguration", BitdefenderTenant
);

/// Exabeam's API regions (`ExabeamSetup.region`); each is served at
/// `https://api.<region>.exabeam.cloud`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, FromNode, JsonSchema)]
#[from_node(literal)]
pub enum ExabeamRegion {
    /// `us-west`.
    #[serde(rename = "us-west")]
    UsWest,
    /// `us-east`.
    #[serde(rename = "us-east")]
    UsEast,
    /// `ca`.
    #[serde(rename = "ca")]
    Ca,
    /// `eu`.
    #[serde(rename = "eu")]
    Eu,
    /// `sa`.
    #[serde(rename = "sa")]
    Sa,
    /// `sg`.
    #[serde(rename = "sg")]
    Sg,
    /// `ch`.
    #[serde(rename = "ch")]
    Ch,
    /// `jp`.
    #[serde(rename = "jp")]
    Jp,
    /// `au`.
    #[serde(rename = "au")]
    Au,
    /// `uk`.
    #[serde(rename = "uk")]
    Uk,
}

/// `[tenants.setup]` for Exabeam New-Scale SIEM.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "ExabeamSetup")]
pub struct ExabeamSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// Exabeam API region. Calls go to `https://api.<region>.exabeam.cloud`; it is not
    /// derived from the console URL (use1 is us-east, euw6 is ch).
    #[schemars(
        description = "Exabeam API region. Calls go to https://api.<region>.exabeam.cloud; it is \
                       not derived from the console URL (use1 is us-east, euw6 is ch)."
    )]
    pub region: ExabeamRegion,
    /// API key with Correlation Rules at Read Write Delete. Must be a $NAME placeholder.
    pub client_id: EnvPlaceholder,
    /// API key secret. Must be a $NAME placeholder.
    #[serde(skip_serializing)]
    pub client_secret: EnvPlaceholder,
    /// An HTTPS base URL that replaces the region's.
    #[serde(default)]
    pub api_url: Option<Matching<HttpsUrlPattern>>,
    /// Default test_mode for blocks that do not set it.
    #[serde(default)]
    pub test_mode: bool,
}
impl ExabeamRegion {
    /// Every region, in declaration order.
    pub const ALL: [Self; 10] = [
        Self::UsWest,
        Self::UsEast,
        Self::Ca,
        Self::Eu,
        Self::Sa,
        Self::Sg,
        Self::Ch,
        Self::Jp,
        Self::Au,
        Self::Uk,
    ];

    /// The region as written (`us-east`).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UsWest => "us-west",
            Self::UsEast => "us-east",
            Self::Ca => "ca",
            Self::Eu => "eu",
            Self::Sa => "sa",
            Self::Sg => "sg",
            Self::Ch => "ch",
            Self::Jp => "jp",
            Self::Au => "au",
            Self::Uk => "uk",
        }
    }

    /// The region written `text`.
    pub fn parse(text: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|region| region.as_str() == text)
    }
}

/// The API base URL of an Exabeam tenant: `api_url` without a trailing
/// slash, else `https://api.<region>.exabeam.cloud`.
pub fn exabeam_base_url(region: &str, api_url: Option<&str>) -> String {
    match api_url.filter(|url| !url.is_empty()) {
        Some(url) => url.trim_end_matches('/').to_owned(),
        None => format!("https://api.{region}.exabeam.cloud"),
    }
}

impl ExabeamSetup {
    /// The API base URL ([`exabeam_base_url`]).
    pub fn url(&self) -> String {
        exabeam_base_url(
            self.region.as_str(),
            self.api_url.as_ref().map(Matching::as_str),
        )
    }
}
tenant!(
    /// `[[tenants]]` for Exabeam New-Scale SIEM.
    ExabeamTenant, "ExabeamTenant", ExabeamSetup, ExabeamBacktest
);
platform!(
    /// Merged `platforms/exabeam.toml`.
    ExabeamConfiguration, "ExabeamConfiguration", ExabeamTenant
);

/// `deletion`: what DELETION does to a Google SecOps rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, FromNode, JsonSchema)]
#[serde(rename_all = "lowercase")]
#[from_node(literal)]
pub enum GoogleSecopsDeletion {
    /// `archive`.
    Archive,
    /// `delete`.
    Delete,
}

fn archive() -> GoogleSecopsDeletion {
    GoogleSecopsDeletion::Archive
}

/// `[tenants.setup]` for Google Security Operations.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "GoogleSecopsSetup")]
pub struct GoogleSecopsSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// The Google Cloud project bound to the SecOps instance, id or number.
    pub project: NonEmptyString,
    /// The instance's region: us, eu, europe, or a Google Cloud region such as europe-west2.
    pub location: NonEmptyString,
    /// The SecOps customer id (a UUID).
    pub instance: NonEmptyString,
    /// The regional service endpoint. Default: `https://<location>-chronicle.googleapis.com`.
    #[serde(default)]
    #[schemars(
        description = "The regional service endpoint. Default: https://<location>-chronicle.googleapis.com."
    )]
    pub endpoint: Option<String>,
    /// A $NAME placeholder for a service-account key, as a JSON document or a path to one.
    /// Without it, Application Default Credentials (workload identity, gcloud auth).
    #[serde(default)]
    pub credentials: Option<EnvPlaceholder>,
    /// A data access scope id, sent as scope on create and update.
    #[serde(default)]
    pub data_access_scope: Option<String>,
    /// DELETION: archive the rule (keeps its detections and the binding), or delete it without
    /// force.
    #[serde(default = "archive")]
    pub deletion: GoogleSecopsDeletion,
}
tenant!(
    /// `[[tenants]]` for Google Security Operations.
    GoogleSecopsTenant, "GoogleSecopsTenant", GoogleSecopsSetup, GoogleSecopsBacktest
);
platform!(
    /// Merged `platforms/google_secops.toml`.
    GoogleSecopsConfiguration, "GoogleSecopsConfiguration", GoogleSecopsTenant
);

/// The Datadog sites a tenant's `site` names (RFC `rfc-datadog-cloud-siem.md`
/// §8.1); each is served at `https://api.<site>`.
pub const DATADOG_SITES: [&str; 9] = [
    "datadoghq.com",
    "us3.datadoghq.com",
    "us5.datadoghq.com",
    "datadoghq.eu",
    "ap1.datadoghq.com",
    "ap2.datadoghq.com",
    "uk1.datadoghq.com",
    "ddog-gov.com",
    "us2.ddog-gov.com",
];

/// `[tenants.setup]` for Datadog Cloud SIEM.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "DatadogSetup")]
pub struct DatadogSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// The Datadog site: datadoghq.com, us3.datadoghq.com, us5.datadoghq.com, datadoghq.eu,
    /// ap1.datadoghq.com, ap2.datadoghq.com, uk1.datadoghq.com, ddog-gov.com or us2.ddog-gov.com.
    /// Calls go to `https://api.<site>`.
    #[serde(default)]
    #[schemars(
        description = "The Datadog site: datadoghq.com, us3.datadoghq.com, us5.datadoghq.com, \
                       datadoghq.eu, ap1.datadoghq.com, ap2.datadoghq.com, uk1.datadoghq.com, \
                       ddog-gov.com or us2.ddog-gov.com. Calls go to https://api.<site>."
    )]
    pub site: Option<String>,
    /// An HTTPS base URL that replaces the site's (a new site, a proxy).
    #[serde(default)]
    pub api_url: Option<Matching<HttpsUrlPattern>>,
    /// The API key, sent as DD-API-KEY. Must be a $NAME placeholder.
    #[serde(skip_serializing)]
    pub api_key: EnvPlaceholder,
    /// The application key, sent as DD-APPLICATION-KEY: security_monitoring_rules_read and
    /// security_monitoring_rules_write, and logs_read_data for queries. Must be a $NAME
    /// placeholder.
    #[serde(skip_serializing)]
    pub app_key: EnvPlaceholder,
    /// Tags added to every rule on this tenant.
    #[serde(default)]
    pub tags: Vec<String>,
    /// Notification alias to Datadog handle (`soc = "@slack-soc-alerts"`), for `cases[].notify`.
    #[serde(default)]
    pub notifications: indexmap::IndexMap<String, String>,
}

/// The API base URL of a Datadog tenant: `api_url` without a trailing slash,
/// else `https://api.<site>`; `None` when neither is usable (a `site`
/// outside [`DATADOG_SITES`] with no `api_url`, `datadog_site`).
pub fn datadog_base_url(site: Option<&str>, api_url: Option<&str>) -> Option<String> {
    if let Some(url) = api_url.filter(|url| !url.is_empty()) {
        return Some(url.trim_end_matches('/').to_owned());
    }
    let site = site.filter(|site| DATADOG_SITES.contains(site))?;
    Some(format!("https://api.{site}"))
}

impl DatadogSetup {
    /// The API base URL ([`datadog_base_url`]).
    pub fn url(&self) -> Option<String> {
        datadog_base_url(
            self.site.as_deref(),
            self.api_url.as_ref().map(Matching::as_str),
        )
    }
}
tenant!(
    /// `[[tenants]]` for Datadog Cloud SIEM.
    DatadogTenant, "DatadogTenant", DatadogSetup, DatadogBacktest
);
platform!(
    /// Merged `platforms/datadog.toml`.
    DatadogConfiguration, "DatadogConfiguration", DatadogTenant
);

/// The regions a Rapid7 tenant's `region` names (rapid7-1.0): the Insight
/// Platform's OpenAPI names the first seven, its Terraform provider the last two.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, FromNode, JsonSchema)]
#[serde(rename_all = "lowercase")]
#[from_node(literal)]
pub enum Rapid7Region {
    /// `us`.
    Us,
    /// `us2`.
    Us2,
    /// `us3`.
    Us3,
    /// `eu`.
    Eu,
    /// `ca`.
    Ca,
    /// `au`.
    Au,
    /// `ap`.
    Ap,
    /// `aps2`: no Log Search host.
    Aps2,
    /// `me1`: no Log Search host.
    Me1,
}

impl Rapid7Region {
    /// The name in the host and the file.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Us => "us",
            Self::Us2 => "us2",
            Self::Us3 => "us3",
            Self::Eu => "eu",
            Self::Ca => "ca",
            Self::Au => "au",
            Self::Ap => "ap",
            Self::Aps2 => "aps2",
            Self::Me1 => "me1",
        }
    }
}

/// `[tenants.setup]` for Rapid7 SIEM.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "Rapid7Setup")]
pub struct Rapid7Setup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// The organisation's region: us, us2, us3, eu, ca, au, ap, aps2 or me1.
    pub region: Rapid7Region,
    /// An organisation API key with rule write rights. Must be a $NAME placeholder.
    #[serde(skip_serializing)]
    pub api_key: EnvPlaceholder,
}
tenant!(
    /// `[[tenants]]` for Rapid7 SIEM.
    Rapid7Tenant, "Rapid7Tenant", Rapid7Setup, Rapid7Backtest
);
platform!(
    /// Merged `platforms/rapid7.toml`.
    Rapid7Configuration, "Rapid7Configuration", Rapid7Tenant
);

/// A Graylog alias or tag: one, or a list (`GraylogName | list[GraylogName]`).
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum GraylogNames {
    /// One.
    One(Matching<GraylogNamePattern>),
    /// Several.
    Many(Vec<Matching<GraylogNamePattern>>),
}

impl Default for GraylogNames {
    fn default() -> Self {
        Self::Many(Vec::new())
    }
}

impl GraylogNames {
    /// The names: one is a one-item list.
    pub fn items(&self) -> Vec<&str> {
        match self {
            Self::One(one) => vec![one.as_str()],
            Self::Many(many) => many.iter().map(Matching::as_str).collect(),
        }
    }
}

/// `[tenants.setup]` for Graylog.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "GraylogSetup")]
pub struct GraylogSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
    /// The Graylog web interface's base URL. Calls go to `<url>/api/...`.
    #[schemars(description = "The Graylog web interface's base URL. Calls go to <url>/api/....")]
    pub url: String,
    /// A Graylog access token, sent as HTTP Basic `<token>:token`. Must be a $NAME placeholder.
    #[schemars(
        description = "A Graylog access token, sent as HTTP Basic <token>:token. Must be a $NAME placeholder."
    )]
    pub token: EnvPlaceholder,
    /// Mirrors the server's allow_leading_wildcard_searches.
    #[serde(default)]
    pub allow_leading_wildcard: bool,
    /// Default stream aliases for blocks that set no streams.
    #[serde(default)]
    pub streams: GraylogNames,
    /// Alias to stream id, 24 hex.
    #[serde(default)]
    pub stream_ids: indexmap::IndexMap<String, Matching<GraylogIdPattern>>,
    /// Alias to notification id, 24 hex.
    #[serde(default)]
    pub notification_ids: indexmap::IndexMap<String, Matching<GraylogIdPattern>>,
    /// Tags added to every definition on this tenant (7.2+).
    #[serde(default)]
    pub tags: GraylogNames,
}
tenant!(
    /// `[[tenants]]` for Graylog.
    GraylogTenant, "GraylogTenant", GraylogSetup, GraylogBacktest
);
platform!(
    /// Merged `platforms/graylog.toml`.
    GraylogConfiguration, "GraylogConfiguration", GraylogTenant
);

/// `[tenants.setup]` of a platform opentide has no model for: open.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[from_node(model = "GenericTenantSetup")]
pub struct GenericTenantSetup {
    /// Verify the tenant's TLS certificate.
    #[serde(default = "ssl_true")]
    pub ssl: SslValue,
}

fn generic_setup() -> GenericTenantSetup {
    GenericTenantSetup { ssl: ssl_true() }
}

/// `[[tenants]]` of a platform opentide has no model for: the keys every
/// platform's tenant has. A plugin is handed the `setup` table and the name, so
/// only `setup` is open.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "GenericTenant")]
pub struct GenericTenant {
    /// Tenant name.
    pub name: NonEmptyString,
    /// What the tenant is.
    #[serde(default)]
    pub description: String,
    /// Status strategies the tenant accepts.
    #[serde(default)]
    pub strategies: Option<Strategies>,
    /// Only rules whose platform block lists this tenant reach it.
    #[serde(default)]
    pub manual: bool,
    /// Connection settings.
    #[serde(default = "generic_setup")]
    pub setup: GenericTenantSetup,
    /// Values rules can select from.
    #[serde(default, skip_serializing)]
    #[schemars(with = "Option<BTreeMap<String, serde_json::Value>>")]
    pub parameters: Option<BTreeMap<String, NodeRef>>,
}

/// Merged `platforms/<id>.toml` of a platform opentide has no model for (a
/// plugin's), open in `[tenants.setup]` only.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "PlatformConfiguration")]
pub struct PlatformConfiguration {
    /// Platform identity.
    #[serde(default)]
    pub platform: PlatformIdentity,
    /// Deploy-time rule modifiers.
    #[serde(default)]
    pub modifiers: Vec<Modifier>,
    /// The platform's `[[tenants]]`: one per tenant a rule can be deployed to.
    #[serde(default)]
    pub tenants: Vec<GenericTenant>,
}

/// The platform identifiers with a model of their own, in the table's order
/// ([`crate::platforms::IDS`]).
pub const PLATFORMS: [&str; crate::platforms::COUNT] = crate::platforms::IDS;

// --- visibility.toml -------------------------------------------------------------------

/// The opentide 0.20.0 dataset keys `visibility::1.0` refuses, each with what
/// to do instead.
pub const LEGACY_DATASET_KEYS: [(&str, &str); 7] = [
    (
        "tables",
        "`tables` was removed in 0.20.1: declare each table as its own [[logsources]] entry \
         whose `name` is the table",
    ),
    (
        "sourcetypes",
        "`sourcetypes` was removed in 0.20.1: declare each sourcetype as its own \
         [[logsources]] entry whose `name` is the sourcetype",
    ),
    (
        "indices",
        "`indices` was removed in 0.20.1: declare each index pattern as its own \
         [[logsources]] entry whose `name` is the index pattern",
    ),
    (
        "indexes",
        "`indexes` is no longer supported (Splunk indexes are not declared); remove it",
    ),
    (
        "macros",
        "`macros` is no longer supported (Splunk macros are not declared); remove it",
    ),
    (
        "data_views",
        "`data_views` is no longer supported (Elastic data views are not declared); remove it",
    ),
    ("ecs", "`ecs` is no longer supported; remove it"),
];

const KQL_TYPES: &[&str] = &[
    "bool", "datetime", "decimal", "dynamic", "guid", "int", "long", "real", "string", "timespan",
];

/// The column types each system takes in a log source's `columns`, in the
/// order a `columns` error lists the systems.
pub const COLUMN_TYPES: &[(&str, &[&str])] = &[
    ("sentinel", KQL_TYPES),
    ("splunk", &["string", "number", "boolean"]),
    (
        "elastic",
        &[
            "binary",
            "boolean",
            "byte",
            "constant_keyword",
            "date",
            "date_nanos",
            "double",
            "flattened",
            "float",
            "geo_point",
            "half_float",
            "integer",
            "ip",
            "keyword",
            "long",
            "match_only_text",
            "nested",
            "object",
            "scaled_float",
            "short",
            "text",
            "unsigned_long",
            "version",
            "wildcard",
        ],
    ),
    ("microsoft_defender", KQL_TYPES),
    // The field types of Graylog's OpenSearch index mapping and of the
    // Graylog Schema's catalogue (#4143).
    (
        "graylog",
        &[
            "boolean",
            "byte",
            "date",
            "double",
            "float",
            "geo_point",
            "integer",
            "ip",
            "keyword",
            "long",
            "short",
            "text",
        ],
    ),
];

/// A `custom_details` value.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(untagged)]
#[from_node(union)]
pub enum DetailValue {
    /// A string.
    Str(String),
    /// A boolean.
    Bool(bool),
    /// An integer.
    Int(i64),
    /// A number.
    Float(f64),
}

/// One `[[assets]]` entry.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct VisibilityAsset {
    /// Asset name.
    pub name: String,
    /// What the asset is.
    pub description: String,
    /// Criticality vocabulary value.
    pub criticality: String,
    /// Free-form keys.
    #[serde(default)]
    pub custom_details: Option<BTreeMap<String, DetailValue>>,
    /// Threat surface vocabulary values.
    #[serde(default)]
    pub surface: Option<Vec<String>>,
}

/// One column of a log source's dataset.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct VisibilityColumn {
    /// Column type, from the system's type set.
    pub r#type: String,
    /// What the column holds.
    #[serde(default)]
    pub description: Option<String>,
}

/// One `[[logsources]]` entry: one dataset.
#[derive(Debug, Clone, PartialEq, Serialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct VisibilityLogSource {
    /// The dataset, unique per `system`.
    pub name: String,
    /// What the log source records.
    pub description: String,
    /// Platform identifier of the system that holds the logs.
    pub system: String,
    /// Tenants of `system` that hold the logs.
    pub tenants: Option<Vec<String>>,
    /// Names of the `[[assets]]` that produce the logs.
    pub assets: Option<Vec<String>>,
    /// Reference links.
    pub references: Option<Vec<String>>,
    /// The dataset's columns, keyed by column name, in the file's order.
    #[schemars(with = "Option<BTreeMap<String, VisibilityColumn>>")]
    pub columns: Option<Vec<(String, VisibilityColumn)>>,
}

fn value_error(cx: &mut Context, message: impl Into<String>, node: Node<'_>) {
    cx.error(ErrorKind::InvalidValue(ValueRule::Invalid), message, node);
}

/// Every 0.20.0 dataset key fails on its key; `false`
/// stops the entry there.
fn no_legacy_keys(node: Node<'_>, cx: &mut Context) -> bool {
    let Value::Map(entries) = node.value() else {
        return true;
    };
    let mut clean = true;
    for entry in entries {
        let Some(key) = entry.key.as_str() else {
            continue;
        };
        if let Some((_, message)) = LEGACY_DATASET_KEYS.iter().find(|(name, _)| *name == key) {
            let message = legacy_key_message(key, message, entry.value, node);
            cx.at_key(key, |cx| value_error(cx, message, entry.value));
            clean = false;
        }
    }
    clean
}

/// The refusal of a 0.20.0 dataset list. For `tables`, `sourcetypes` and
/// `indices` that list names, it spells out the fix with the names the file
/// lists: one `[[logsources]]` entry per name (at most two shown).
fn legacy_key_message(key: &str, message: &str, value: Node<'_>, source: Node<'_>) -> String {
    let (Value::Seq(items), true) = (
        value.value(),
        matches!(key, "tables" | "sourcetypes" | "indices"),
    ) else {
        return message.to_string();
    };
    let names: Vec<String> = items
        .iter()
        .filter_map(|item| item.as_str().map(str::to_string))
        .filter(|name| !name.trim().is_empty())
        .collect();
    if names.is_empty() {
        return message.to_string();
    }
    let field = |name: &str| -> String {
        let Value::Map(entries) = source.value() else {
            return String::new();
        };
        entries
            .iter()
            .find(|entry| entry.key.as_str() == Some(name))
            .and_then(|entry| entry.value.as_str().map(str::to_string))
            .unwrap_or_default()
    };
    let system = match field("system") {
        system if system.is_empty() => "<system>".to_string(),
        system => system,
    };
    let description = match field("description") {
        description if description.is_empty() => "<description>".to_string(),
        description => description,
    };
    let entries: Vec<String> = names
        .iter()
        .take(2)
        .map(|name| {
            format!(
                "[[logsources]]\nname = {}\ndescription = {}\nsystem = {}",
                toml_string(name),
                toml_string(&description),
                toml_string(&system)
            )
        })
        .collect();
    let more = match names.len().saturating_sub(2) {
        0 => String::new(),
        1 => "\n# ... and one more entry for the last name".to_string(),
        n => format!("\n# ... and one more entry for each of the other {n} names"),
    };
    format!(
        "{message}. For {}, replace this entry with one entry per name, copying its \
         `tenants`, `assets` and `references` into each:\n{}{more}\n\
         A signal's `data.logsources` then names each of them",
        names.join(", "),
        entries.join("\n\n")
    )
}

/// `text` as a TOML basic string: quotes, backslashes and control characters
/// escaped, so a value from the file cannot end the string early.
fn toml_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{:04X}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn source_name(node: Node<'_>, cx: &mut Context) -> Option<String> {
    let name = String::from_node(node, cx)?;
    if name.trim().is_empty() {
        value_error(cx, "`name` cannot be empty", node);
        return None;
    }
    Some(name)
}

/// `dict[str, VisibilityColumn]`, in the file's order.
fn columns(node: Node<'_>, cx: &mut Context) -> Option<Vec<(String, VisibilityColumn)>> {
    let Value::Map(entries) = node.value() else {
        cx.error(
            ErrorKind::InvalidType(ExpectedType::Mapping),
            crate::from_node::messages::DICT_TYPE,
            node,
        );
        return None;
    };
    let mut out = Vec::with_capacity(entries.len());
    let mut ok = true;
    for entry in entries {
        let key = entry.key.to_string();
        // A child, read through the budget as every conversion reads one (#2625).
        let column = cx
            .child(
                PathSegment::Key(key.clone()),
                entry.value,
                VisibilityColumn::from_node,
            )
            .flatten();
        match column {
            Some(column) => out.push((key, column)),
            None => ok = false,
        }
    }
    ok.then_some(out)
}

/// Columns take the type set of the log source's
/// system; other systems take none.
fn columns_fit_system(
    columns: &[(String, VisibilityColumn)],
    system: &str,
    node: Node<'_>,
    cx: &mut Context,
) -> bool {
    let Some((_, types)) = COLUMN_TYPES.iter().find(|(name, _)| *name == system) else {
        let systems: Vec<&str> = COLUMN_TYPES.iter().map(|(name, _)| *name).collect();
        value_error(
            cx,
            format!(
                "`columns` does not apply to system {}; it applies to a log source of {}",
                super::repr::quote(system),
                systems.join(", ")
            ),
            node,
        );
        return false;
    };
    let mut ok = true;
    for (name, _) in columns {
        if name.is_empty() {
            cx.at_key(name, |cx| {
                value_error(cx, "a column name cannot be empty", node);
            });
            ok = false;
        }
    }
    for (name, column) in columns {
        if !types.contains(&column.r#type.as_str()) {
            cx.at_key(name, |cx| {
                cx.at_key("type", |cx| {
                    value_error(
                        cx,
                        format!(
                            "column type {} is not a {system} type; use one of {}",
                            super::repr::quote(&column.r#type),
                            types.join(", ")
                        ),
                        node,
                    );
                });
            });
            ok = false;
        }
    }
    ok
}

impl FromNode for VisibilityLogSource {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        if !no_legacy_keys(node, cx) {
            return None;
        }
        let entries = model_entries(node, cx, "VisibilityLogSource")?;
        let mut fields = Fields::new(node, entries);
        let name = fields.field(cx, &["name"], Missing::Required, None, source_name);
        let description = fields.field(cx, &["description"], Missing::Required, None, |n, cx| {
            String::from_node(n, cx)
        });
        let system = fields.field(cx, &["system"], Missing::Required, None, |n, cx| {
            String::from_node(n, cx)
        });
        let optional_list = |n: Node<'_>, cx: &mut Context| Option::<Vec<String>>::from_node(n, cx);
        let tenants = fields.field(
            cx,
            &["tenants"],
            Missing::Default(|| None),
            None,
            optional_list,
        );
        let assets = fields.field(
            cx,
            &["assets"],
            Missing::Default(|| None),
            None,
            optional_list,
        );
        let references = fields.field(
            cx,
            &["references"],
            Missing::Default(|| None),
            None,
            optional_list,
        );
        let system_name = system.clone();
        let columns = fields.field(
            cx,
            &["columns"],
            Missing::Default(|| None),
            None,
            |n: Node<'_>, cx: &mut Context| {
                if matches!(n.value(), Value::Null) {
                    return Some(None);
                }
                let columns = columns(n, cx)?;
                if let Some(system) = &system_name
                    && !columns_fit_system(&columns, system, n, cx)
                {
                    return None;
                }
                Some(Some(columns))
            },
        );
        fields.finish(cx, true, &[]);
        Some(Self {
            name: name?,
            description: description?,
            system: system?,
            tenants: tenants?,
            assets: assets?,
            references: references?,
            columns: columns?,
        })
    }
}

/// One `[[detectors]]` entry.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct VisibilityDetector {
    /// Detector name.
    pub name: String,
    /// What the detector covers.
    pub description: String,
    /// Reference links.
    #[serde(default)]
    pub references: Option<Vec<String>>,
    /// Names of the assets the detector monitors.
    #[serde(default)]
    pub assets: Option<Vec<String>>,
}

/// Merged `visibility.toml` (`visibility::1.0`).
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
#[from_node(model = "VisibilityConfig")]
pub struct VisibilityFields {
    /// Assets that generate logs.
    #[serde(default)]
    pub assets: Option<Vec<VisibilityAsset>>,
    /// Log sources, one dataset each.
    pub logsources: Vec<VisibilityLogSource>,
    /// External detectors.
    #[serde(default)]
    pub detectors: Option<Vec<VisibilityDetector>>,
}

/// Merged `visibility.toml`, with `name` unique per `system`.
#[derive(Debug, Clone, PartialEq, Serialize, JsonSchema)]
#[serde(transparent)]
pub struct VisibilityConfig(pub VisibilityFields);

impl FromNode for VisibilityConfig {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let fields = VisibilityFields::from_node(node, cx)?;
        let mut seen: Vec<((&str, &str), usize)> = Vec::new();
        let mut ok = true;
        for (position, source) in fields.logsources.iter().enumerate() {
            let key = (source.system.as_str(), source.name.as_str());
            match seen.iter().find(|(seen_key, _)| *seen_key == key) {
                Some((_, first)) => {
                    let first = *first;
                    cx.at_key("logsources", |cx| {
                        cx.at(PathSegment::Index(position), |cx| {
                            cx.at_key("name", |cx| {
                                value_error(
                                    cx,
                                    format!(
                                        "log source {} is already declared for {} by log \
                                         source {}; names are unique per system",
                                        super::repr::quote(&source.name),
                                        source.system,
                                        first + 1
                                    ),
                                    node,
                                );
                            });
                        });
                    });
                    ok = false;
                }
                None => seen.push((key, position)),
            }
        }
        ok.then_some(Self(fields))
    }
}

impl VisibilityConfig {
    /// Asset names a log source or detector uses that `[[assets]]` does not
    /// declare: `(table, index, entry name, position, asset)`.
    pub fn unknown_assets(&self) -> Vec<(&'static str, usize, String, usize, String)> {
        let known: Vec<&str> = self
            .0
            .assets
            .iter()
            .flatten()
            .map(|asset| asset.name.as_str())
            .collect();
        let mut found = Vec::new();
        for (index, source) in self.0.logsources.iter().enumerate() {
            for (position, asset) in source.assets.iter().flatten().enumerate() {
                if !known.contains(&asset.as_str()) {
                    found.push((
                        "logsources",
                        index,
                        source.name.clone(),
                        position,
                        asset.clone(),
                    ));
                }
            }
        }
        for (index, detector) in self.0.detectors.iter().flatten().enumerate() {
            for (position, asset) in detector.assets.iter().flatten().enumerate() {
                if !known.contains(&asset.as_str()) {
                    found.push((
                        "detectors",
                        index,
                        detector.name.clone(),
                        position,
                        asset.clone(),
                    ));
                }
            }
        }
        found
    }
}

// --- sharing.toml ----------------------------------------------------------------------

/// `tlp` vocabulary names, in ceiling order (`TlpName`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, FromNode, JsonSchema)]
#[from_node(literal)]
pub enum TlpName {
    /// `clear`.
    #[serde(rename = "clear")]
    Clear,
    /// `green`.
    #[serde(rename = "green")]
    Green,
    /// `amber`.
    #[serde(rename = "amber")]
    Amber,
    /// `amber+strict`.
    #[serde(rename = "amber+strict")]
    AmberStrict,
    /// `red`.
    #[serde(rename = "red")]
    Red,
}

impl TlpName {
    /// The name as the configuration writes it (`clear`, `amber+strict`).
    pub const fn name(self) -> &'static str {
        match self {
            Self::Clear => "clear",
            Self::Green => "green",
            Self::Amber => "amber",
            Self::AmberStrict => "amber+strict",
            Self::Red => "red",
        }
    }
}

/// The `TlpName` values, in ceiling order.
pub const TLP_ORDER: [&str; 5] = ["clear", "green", "amber", "amber+strict", "red"];

fn production_statuses() -> Vec<NonEmptyString> {
    vec![production()]
}

/// One `[[misp]]` block (`sharing::misp::1.0`).
#[derive(Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct MispIntegration {
    /// Block name.
    pub name: Matching<MispNamePattern>,
    /// Share to this instance.
    #[serde(default)]
    pub enabled: bool,
    /// Base URL of the MISP instance.
    pub url: Matching<HttpUrlPattern>,
    /// MISP automation key: a `${NAME}` reference.
    #[serde(skip_serializing)]
    pub api_key: NonEmptyString,
    /// Highest tlp an object may carry and still be shared here.
    pub max_tlp: TlpName,
    /// Object families shared to this instance.
    #[serde(default = "all_families")]
    pub object_types: Vec<ObjectFamily>,
    /// Deployment statuses a rule must have to be shared.
    #[serde(default = "production_statuses")]
    pub rule_statuses: Vec<NonEmptyString>,
    /// UUID of the MISP organisation the events are created for.
    #[serde(default)]
    pub organisation_uuid: Option<Matching<OrganisationUuidPattern>>,
    /// Publish events after writing them.
    #[serde(default)]
    pub publish: bool,
    /// Verify the instance's TLS certificate.
    #[serde(default = "yes")]
    pub verify_ssl: bool,
}
debug_redacting!(MispIntegration {
    name,
    enabled,
    url,
    api_key: redacted,
    max_tlp,
    object_types,
    rule_statuses,
    organisation_uuid,
    publish,
    verify_ssl
});

/// Merged `sharing.toml`: connector arrays; `[[misp]]` is the only one.
#[derive(Debug, Clone, PartialEq, Serialize, FromNode, JsonSchema)]
#[from_node(before = "only_connector_arrays")]
pub struct SharingConfiguration {
    /// MISP instances.
    #[serde(default)]
    pub misp: Vec<MispIntegration>,
}

/// A TOML array of tables (an empty array is one).
pub fn is_table_array(node: Node<'_>) -> bool {
    match node.value() {
        Value::Seq(items) => items
            .iter()
            .all(|item| matches!(item.value(), Value::Map(_))),
        _ => false,
    }
}

fn only_connector_arrays(node: Node<'_>, cx: &mut Context) -> bool {
    if let Value::Map(entries) = node.value() {
        for entry in entries {
            let key = entry.key.to_string();
            if key != "misp" && !is_table_array(entry.value) {
                value_error(
                    cx,
                    format!(
                        "{} is not a connector array; the top level holds \
                         [[misp]] blocks",
                        super::repr::quote(&key)
                    ),
                    node,
                );
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::configuration::toml::parse;

    /// #2625: a log source's columns are children of the conversion, each
    /// read through the budget.
    #[test]
    fn each_column_is_read_through_the_budget() {
        let doc = parse(
            "TimeGenerated = { type = \"datetime\" }\nActor_s = { type = \"string\" }\n\
             ResultCode_d = { type = \"real\" }\n",
        )
        .unwrap();
        let mut cx = Context::new();
        let read = columns(doc.node(), &mut cx).unwrap();
        assert_eq!(read.len(), 3);
        // Each column, then its `type` field.
        assert_eq!(cx.children(), 6);
    }
}
