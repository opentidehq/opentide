//! What `opentide generate` writes into a workspace from its resolved
//! configuration: the object and platform templates, the VS Code snippets
//! and the router schema. Paths are relative to the
//! workspace, `/`-separated; the host writes the files.

use crate::configuration::lint::parse_lint_config;
use crate::objects::objective::{ObjectiveV1_0, ObjectiveV1_1};
use crate::objects::platform::{
    BitdefenderConfig, CarbonBlackConfig, CrowdstrikeConfig, DatadogConfig, ElasticConfig,
    ExabeamConfig, GoogleSecopsConfig, GraylogConfig, HarfangLabConfig, PLATFORM_CONFIG_MODELS,
    SentinelConfig, SentinelOneConfig, SplunkConfig, SysdigConfig,
};
use crate::objects::rule::{RuleV1_0, RuleV1_1};
use crate::objects::threat::{ThreatVectorV1_0, ThreatVectorV1_1};
use crate::platforms::PlatformId;
use crate::revisions::{Kind, REVISIONS, SchemaId};
use crate::tree::{Node, Value};

use super::json::{Json, Object};
use super::router::{router, schema_artifact_name, template_artifact_name};
use super::snippets::{core_snippet, platform_snippet};
use super::template::{Options, TemplateError, render};

/// The Tide object families (`CORE_OBJECT_TYPES`).
pub const CORE_OBJECT_TYPES: [&str; 3] = ["threat", "objective", "rule"];

/// Folder under the templates directory that holds the platform templates.
pub const PLATFORM_TEMPLATES_DIR: &str = "platforms";

/// A file to write: its path relative to the workspace, and its text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Artifact {
    /// `/`-separated, relative to the workspace.
    pub path: String,
    /// The file's text.
    pub text: String,
}

/// Why the artifacts could not be generated.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum GenerateError {
    /// A template could not be rendered (a bug in a model or the renderer).
    #[error(transparent)]
    Template(#[from] TemplateError),
    /// `lint.toml` cannot be used.
    #[error("{0}")]
    Lint(String),
}

/// The template of a registered object revision, or `None` for an
/// identifier that names none.
pub fn object_template(
    identifier: &str,
    options: &Options,
) -> Result<Option<String>, TemplateError> {
    Ok(Some(match identifier {
        "rule::1.0" => render::<RuleV1_0>(options)?,
        "rule::1.1" => render::<RuleV1_1>(options)?,
        "threat::1.0" => render::<ThreatVectorV1_0>(options)?,
        "threat::1.1" => render::<ThreatVectorV1_1>(options)?,
        "objective::1.0" => render::<ObjectiveV1_0>(options)?,
        "objective::1.1" => render::<ObjectiveV1_1>(options)?,
        _ => return Ok(None),
    }))
}

/// A platform block's template, at indent 2, or `None` for a key that is
/// not a platform.
pub fn platform_template(platform: &str) -> Result<Option<String>, TemplateError> {
    let options = Options {
        indent: 2,
        ..Options::default()
    };
    let Some(platform) = PlatformId::parse(platform) else {
        return Ok(None);
    };
    Ok(Some(match platform {
        PlatformId::Sentinel => render::<SentinelConfig>(&options)?,
        PlatformId::MicrosoftDefender => crate::objects::platform::microsoft_defender::template(),
        PlatformId::Splunk => render::<SplunkConfig>(&options)?,
        PlatformId::SentinelOne => render::<SentinelOneConfig>(&options)?,
        PlatformId::Crowdstrike => render::<CrowdstrikeConfig>(&options)?,
        PlatformId::Harfanglab => render::<HarfangLabConfig>(&options)?,
        PlatformId::CarbonBlackCloud => render::<CarbonBlackConfig>(&options)?,
        PlatformId::Elastic => render::<ElasticConfig>(&options)?,
        PlatformId::Sysdig => render::<SysdigConfig>(&options)?,
        PlatformId::Bitdefender => render::<BitdefenderConfig>(&options)?,
        PlatformId::Exabeam => render::<ExabeamConfig>(&options)?,
        PlatformId::GoogleSecops => render::<GoogleSecopsConfig>(&options)?,
        PlatformId::Graylog => render::<GraylogConfig>(&options)?,
        PlatformId::Datadog => render::<DatadogConfig>(&options)?,
    }))
}

/// The file a platform's template is written to: `<platform>.template.yaml`.
pub fn platform_template_name(platform: &str) -> String {
    format!("{platform}.template.yaml")
}

/// The object revisions of `families`, sorted by their identifier
/// (`identifiers_for_families`).
pub fn identifiers_for_families(families: &[&str]) -> Vec<SchemaId> {
    let mut identifiers: Vec<&'static str> = REVISIONS
        .iter()
        .filter(|revision| revision.in_object_registry())
        .filter(|revision| families.contains(&revision.id().family()))
        .map(|revision| revision.identifier)
        .collect();
    identifiers.sort_unstable();
    identifiers
        .into_iter()
        .filter_map(|identifier| SchemaId::parse(identifier).ok())
        .collect()
}

fn table<'n>(node: Option<Node<'n>>, key: &str) -> Option<Node<'n>> {
    node.and_then(|node| node.get(key))
}

fn string<'n>(node: Option<Node<'n>>, key: &str) -> Option<&'n str> {
    table(node, key).and_then(|node| node.as_str())
}

/// A table's string values in order (`[metaschemas]`, `[artifacts.templates]`).
fn entries(node: Option<Node<'_>>) -> Vec<(String, Option<String>)> {
    match node.map(Node::value) {
        Some(Value::Map(entries)) => entries
            .iter()
            .filter_map(|entry| {
                let key = entry.key.as_str()?.to_owned();
                Some((key, entry.value.as_str().map(str::to_owned)))
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// `dir` joined with `name`, `/`-separated.
fn join(dir: &str, name: &str) -> String {
    let dir = dir.trim_end_matches('/');
    if dir.is_empty() || dir == "." {
        name.to_owned()
    } else {
        format!("{dir}/{name}")
    }
}

/// `a/./b/` as `a/b`: how two configured paths are compared.
fn normal(path: &str) -> String {
    path.split('/')
        .filter(|part| !part.is_empty() && *part != ".")
        .collect::<Vec<_>>()
        .join("/")
}

/// The resolved configuration's settings `generate` reads.
struct Settings {
    templates_dir: String,
    snippet_file: String,
    schemas_dir: String,
    metaschemas: Vec<String>,
    templates: Vec<(String, Option<String>)>,
    schema_map: Vec<(String, Option<String>)>,
    object_names: Vec<(String, Option<String>)>,
}

impl Settings {
    fn of(config: Node<'_>) -> Self {
        let paths = table(Some(config), "paths");
        let section = table(paths, "paths");
        let opentide = table(section, "opentide");
        let objects = table(section, "objects");
        let artifacts = table(paths, "artifacts");
        Self {
            templates_dir: string(opentide, "templates")
                .filter(|value| !value.is_empty())
                .unwrap_or(".opentide/templates/")
                .to_owned(),
            schemas_dir: string(opentide, "schemas")
                .filter(|value| !value.is_empty())
                .unwrap_or(".opentide/schemas/")
                .to_owned(),
            snippet_file: string(objects, "snippet_file")
                .filter(|value| !value.is_empty())
                .unwrap_or(".vscode/model-templates.code-snippets")
                .to_owned(),
            metaschemas: entries(table(paths, "metaschemas"))
                .into_iter()
                .map(|(key, _)| key)
                .collect(),
            templates: entries(table(artifacts, "templates")),
            schema_map: entries(table(artifacts, "schemas")),
            object_names: entries(table(table(Some(config), "documentation"), "object_names")),
        }
    }

    fn template_for(&self, family: &str) -> Option<&str> {
        self.templates
            .iter()
            .find(|(key, _)| key == family)
            .and_then(|(_, value)| value.as_deref())
    }
}

/// The templates folder (`[paths.opentide] templates`, `.opentide/templates/`
/// by default), relative to the workspace.
pub fn templates_dir(config: Node<'_>) -> String {
    Settings::of(config).templates_dir
}

/// The schemas folder (`[paths.opentide] schemas`, `.opentide/schemas/` by
/// default), relative to the workspace.
pub fn schemas_dir(config: Node<'_>) -> String {
    Settings::of(config).schemas_dir
}

/// `dir` joined with `name`, `/`-separated (`a/` and `b` are `a/b`; `.` and
/// an empty `dir` are dropped).
pub fn join_path(dir: &str, name: &str) -> String {
    join(dir, name)
}

/// Platforms with a rule block whose merged `[platform] enabled` is `true`,
/// in the configuration's order, each with its display name.
pub fn enabled_platforms(config: Node<'_>) -> Vec<(String, String)> {
    let Some(config_platforms) = table(Some(config), "platforms") else {
        return Vec::new();
    };
    let Value::Map(platforms) = config_platforms.value() else {
        return Vec::new();
    };
    let mut enabled = Vec::new();
    for entry in platforms {
        let Some(identifier) = entry.key.as_str() else {
            continue;
        };
        if !PLATFORM_CONFIG_MODELS
            .iter()
            .any(|registered| registered.key == identifier)
        {
            continue;
        }
        let section = table(Some(entry.value), "platform");
        if crate::configuration::resolve::platform_enabled(Some(config_platforms), identifier) {
            let name = string(section, "name")
                .filter(|name| !name.is_empty())
                .unwrap_or(identifier);
            enabled.push((identifier.to_owned(), name.to_owned()));
        }
    }
    enabled
}

/// The `generate templates` phase: every registered revision of each
/// configured family, the family's configured template when it is another
/// file, and every enabled platform's block.
pub fn templates(config: Node<'_>) -> Result<Vec<Artifact>, GenerateError> {
    let settings = Settings::of(config);
    let lint =
        parse_lint_config(config.get("lint")).map_err(|error| GenerateError::Lint(error.0))?;
    let options = Options {
        required_metadata: lint.required_metadata,
        indent: 0,
    };
    let mut artifacts: Vec<Artifact> = Vec::new();
    for family in &settings.metaschemas {
        if !CORE_OBJECT_TYPES.contains(&family.as_str()) {
            continue;
        }
        let Some(configured) = settings.template_for(family) else {
            continue;
        };
        let mut written = Vec::new();
        let ids = identifiers_for_families(&[family.as_str()]);
        for id in &ids {
            let path = join(&settings.templates_dir, &template_artifact_name(id));
            if let Some(text) = object_template(&id.to_string(), &options)? {
                written.push(normal(&path));
                push(&mut artifacts, path, text);
            }
        }
        let configured_path = join(&settings.templates_dir, configured);
        if written.contains(&normal(&configured_path)) {
            continue;
        }
        let pinned = schema_id_from_template_filename(configured)
            .filter(|id| crate::revisions::lookup(id).is_some_and(|r| r.kind == Kind::Object));
        let identifier = match pinned {
            Some(id) => id,
            None => match ids.last() {
                Some(newest) => newest.to_string(),
                None => continue,
            },
        };
        if let Some(text) = object_template(&identifier, &options)? {
            push(&mut artifacts, configured_path, text);
        }
    }
    for (platform, _) in enabled_platforms(config) {
        if let Some(text) = platform_template(&platform)? {
            let dir = join(&settings.templates_dir, PLATFORM_TEMPLATES_DIR);
            push(
                &mut artifacts,
                join(&dir, &platform_template_name(&platform)),
                text,
            );
        }
    }
    Ok(artifacts)
}

/// A later write of the same file replaces the earlier one.
fn push(artifacts: &mut Vec<Artifact>, path: String, text: String) {
    let key = normal(&path);
    artifacts.retain(|artifact| normal(&artifact.path) != key);
    artifacts.push(Artifact { path, text });
}

/// `rule.1.0.template.yaml` as `rule::1.0`; `None` for another name.
pub fn schema_id_from_template_filename(filename: &str) -> Option<String> {
    let stem = filename.strip_suffix(".template.yaml")?;
    let parts: Vec<&str> = stem.split('.').collect();
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit());
    if parts.len() < 3 || !digits(parts[1]) || !digits(parts[2]) {
        return None;
    }
    let major: u64 = parts[1].parse().ok()?;
    let minor: u64 = parts[2].parse().ok()?;
    Some(format!("{}::{major}.{minor}", parts[0]))
}

/// A template the `generate snippets` phase needs and `templates` lacks.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum SnippetsError {
    /// A core object family's template.
    #[error("Missing core {family} template for snippets: {path}")]
    CoreTemplate {
        /// The object family (`rule`).
        family: String,
        /// Where its template is expected.
        path: String,
    },
    /// An enabled platform's template.
    #[error("Missing platform {platform} template for snippets: {path}")]
    PlatformTemplate {
        /// The platform (`splunk`).
        platform: String,
        /// Where its template is expected.
        path: String,
    },
}

/// The `generate snippets` phase, from the templates as `templates` wrote
/// them (`templates`: path and text of each template file there is).
/// `Ok(None)` names the template a snippet needs that is missing.
///
/// # Errors
///
/// [`SnippetsError`] names the first template that is missing.
pub fn snippets(config: Node<'_>, templates: &[Artifact]) -> Result<Artifact, SnippetsError> {
    let settings = Settings::of(config);
    let find = |path: &str| {
        let key = normal(path);
        templates
            .iter()
            .find(|artifact| normal(&artifact.path) == key)
            .map(|artifact| artifact.text.as_str())
    };
    let mut document = Object::new();
    for family in &settings.metaschemas {
        let Some(file) = settings.template_for(family) else {
            continue;
        };
        let full_name = settings
            .object_names
            .iter()
            .find(|(key, _)| key == family)
            .and_then(|(_, value)| value.clone())
            .unwrap_or_else(|| family.clone());
        let path = join(&settings.templates_dir, file);
        let Some(text) = find(&path) else {
            return Err(SnippetsError::CoreTemplate {
                family: family.clone(),
                path,
            });
        };
        let (title, entry) = core_snippet(family, &full_name, text);
        document.insert(title, entry);
    }
    for (platform, name) in enabled_platforms(config) {
        let dir = join(&settings.templates_dir, PLATFORM_TEMPLATES_DIR);
        let path = join(&dir, &platform_template_name(&platform));
        let Some(text) = find(&path) else {
            return Err(SnippetsError::PlatformTemplate { platform, path });
        };
        let (title, entry) = platform_snippet(&platform, &name, text);
        document.insert(title, entry);
    }
    Ok(Artifact {
        path: settings.snippet_file,
        text: super::json::to_text(&Json::Object(document)),
    })
}

/// The router schema, at its configured name in the schemas folder.
pub fn router_artifact(config: Node<'_>) -> Artifact {
    let settings = Settings::of(config);
    let name = settings
        .schema_map
        .iter()
        .find(|(key, _)| key == "router")
        .and_then(|(_, value)| value.clone())
        .unwrap_or_else(|| "opentide.schema.json".to_owned());
    let ids = identifiers_for_families(&CORE_OBJECT_TYPES);
    Artifact {
        path: join(&settings.schemas_dir, &name),
        text: super::json::to_text(&router(&ids)),
    }
}

/// The schema file of each registered object revision, by its identifier
/// (`schema_artifact_name`): where `generate schemas` writes them.
pub fn schema_paths(config: Node<'_>) -> Vec<(SchemaId, String)> {
    let settings = Settings::of(config);
    identifiers_for_families(&CORE_OBJECT_TYPES)
        .into_iter()
        .map(|id| {
            let name = settings
                .schema_map
                .iter()
                .find(|(key, _)| *key == id.to_string())
                .and_then(|(_, value)| value.clone())
                .unwrap_or_else(|| schema_artifact_name(&id));
            let path = join(&settings.schemas_dir, &name);
            (id, path)
        })
        .collect()
}

/// Where `generate schemas` writes `visibility.toml`'s schema: the
/// `[artifacts.schemas] visibility` name, `visibility.1.0.schema.json` by
/// default, in the schemas folder.
pub fn visibility_schema_path(config: Node<'_>) -> String {
    let settings = Settings::of(config);
    let name = settings
        .schema_map
        .iter()
        .find(|(key, _)| key == "visibility")
        .and_then(|(_, value)| value.clone())
        .unwrap_or_else(|| "visibility.1.0.schema.json".to_owned());
    join(&settings.schemas_dir, &name)
}

/// The JSON Schemas of the `generate schemas` phase but the router
/// ([`router_artifact`]): each registered object revision's editor schema
/// ([`super::schema::revision_schema`]) and `visibility.toml`'s, from the
/// workspace's resolved configuration and vocabularies (UC-1.8b, #900).
pub fn schema_artifacts(sources: &super::schema::Sources) -> Vec<Artifact> {
    let mut artifacts = Vec::new();
    for (id, path) in schema_paths(sources.config.node()) {
        if let Some(schema) = super::schema::revision_schema(&id.to_string(), sources) {
            push(&mut artifacts, path, super::schema::editor_text(&schema));
        }
    }
    push(
        &mut artifacts,
        visibility_schema_path(sources.config.node()),
        super::schema::editor_text(&super::schema::visibility_schema()),
    );
    artifacts
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::configuration::lint::LintConfig;
    use crate::configuration::toml::parse;
    use crate::tree::NodeRef;

    fn config(text: &str) -> NodeRef {
        parse(text).unwrap()
    }

    fn rendered(identifier: &str) -> String {
        let options = Options {
            required_metadata: LintConfig::default().required_metadata,
            indent: 0,
        };
        object_template(identifier, &options).unwrap().unwrap()
    }

    fn paths(artifacts: &[Artifact]) -> Vec<&str> {
        artifacts
            .iter()
            .map(|artifact| artifact.path.as_str())
            .collect()
    }

    const PLATFORMS: &str = r#"
[platforms.sentinel.platform]
enabled = true
name = "Microsoft Sentinel"
[platforms.splunk.platform]
enabled = false
name = "Splunk"
[platforms.elastic.platform]
name = "Elastic"
[platforms.crowdstrike.platform]
enabled = "true"
[platforms.plugin.platform]
enabled = true
[platforms.carbon_black_cloud.platform]
enabled = true
"#;

    #[test]
    fn only_platforms_enabled_with_true_are_generated() {
        let tree = config(PLATFORMS);
        assert_eq!(
            enabled_platforms(tree.node()),
            [
                ("sentinel".to_owned(), "Microsoft Sentinel".to_owned()),
                (
                    "carbon_black_cloud".to_owned(),
                    "carbon_black_cloud".to_owned()
                ),
            ]
        );
        let artifacts = templates(tree.node()).unwrap();
        assert_eq!(
            paths(&artifacts),
            [
                ".opentide/templates/platforms/sentinel.template.yaml",
                ".opentide/templates/platforms/carbon_black_cloud.template.yaml",
            ]
        );
        assert_eq!(
            artifacts[0].text,
            platform_template("sentinel").unwrap().unwrap()
        );
        let snippet = snippets(tree.node(), &artifacts).unwrap();
        assert_eq!(snippet.path, ".vscode/model-templates.code-snippets");
        assert!(
            snippet
                .text
                .contains("Platform configuration : Microsoft Sentinel Template"),
            "{}",
            snippet.text
        );
        assert!(
            snippet
                .text
                .contains("Platform configuration : carbon_black_cloud Template")
        );
        for absent in ["Splunk", "Elastic", "crowdstrike", "plugin"] {
            assert!(!snippet.text.contains(absent), "{absent}: {}", snippet.text);
        }
    }

    #[test]
    fn a_snippet_without_its_template_is_an_error() {
        let tree = config(PLATFORMS);
        let missing = snippets(tree.node(), &[]).unwrap_err();
        assert_eq!(
            missing,
            SnippetsError::PlatformTemplate {
                platform: "sentinel".into(),
                path: ".opentide/templates/platforms/sentinel.template.yaml".into(),
            }
        );
        assert_eq!(
            missing.to_string(),
            "Missing platform sentinel template for snippets: \
             .opentide/templates/platforms/sentinel.template.yaml"
        );
        let tree = config(
            "[paths.metaschemas]\nrule = \"rule\"\n\
             [paths.artifacts.templates]\nrule = \"rule.template.yaml\"\n",
        );
        let missing = snippets(tree.node(), &[]).unwrap_err();
        assert_eq!(
            missing,
            SnippetsError::CoreTemplate {
                family: "rule".into(),
                path: ".opentide/templates/rule.template.yaml".into(),
            }
        );
        assert_eq!(
            missing.to_string(),
            "Missing core rule template for snippets: .opentide/templates/rule.template.yaml"
        );
    }

    fn rule_configured(file: &str) -> NodeRef {
        config(&format!(
            "[paths.metaschemas]\nrule = \"rule\"\n\
             [paths.artifacts.templates]\nrule = \"{file}\"\n"
        ))
    }

    #[test]
    fn a_configured_revision_template_is_not_written_twice() {
        let artifacts = templates((rule_configured("rule.1.0.template.yaml")).node()).unwrap();
        assert_eq!(
            paths(&artifacts),
            [
                ".opentide/templates/rule.1.0.template.yaml",
                ".opentide/templates/rule.1.1.template.yaml",
            ]
        );
        assert_eq!(artifacts[0].text, rendered("rule::1.0"));
        assert_eq!(artifacts[1].text, rendered("rule::1.1"));
    }

    #[test]
    fn a_configured_template_of_no_revision_is_the_newest_revision() {
        let tree = rule_configured("rule.template.yaml");
        let artifacts = templates(tree.node()).unwrap();
        assert_eq!(
            paths(&artifacts),
            [
                ".opentide/templates/rule.1.0.template.yaml",
                ".opentide/templates/rule.1.1.template.yaml",
                ".opentide/templates/rule.template.yaml",
            ]
        );
        assert_eq!(artifacts[2].text, rendered("rule::1.1"));
        let snippet = snippets(tree.node(), &artifacts).unwrap();
        assert!(
            snippet.text.contains("\"rule Template\""),
            "{}",
            snippet.text
        );
    }

    #[test]
    fn a_configured_template_named_for_a_revision_renders_that_revision() {
        // threat's template configured as a rule revision's file name.
        let tree = config(
            "[paths.metaschemas]\nthreat = \"threat\"\n\
             [paths.artifacts.templates]\nthreat = \"rule.1.0.template.yaml\"\n",
        );
        let artifacts = templates(tree.node()).unwrap();
        assert_eq!(
            paths(&artifacts),
            [
                ".opentide/templates/threat.1.0.template.yaml",
                ".opentide/templates/threat.1.1.template.yaml",
                ".opentide/templates/rule.1.0.template.yaml",
            ]
        );
        assert_eq!(artifacts[2].text, rendered("rule::1.0"));
    }

    #[test]
    fn each_objective_revision_has_its_own_template() {
        let (old, new) = (rendered("objective::1.0"), rendered("objective::1.1"));
        assert!(old.contains("objective::1.0"), "{old}");
        assert!(new.contains("objective::1.1"), "{new}");
        assert_ne!(old, new);
        let options = Options::default();
        assert_eq!(object_template("objective::1.2", &options).unwrap(), None);
    }

    #[test]
    fn a_family_without_a_configured_template_writes_none() {
        let tree = config("[paths.metaschemas]\nrule = \"rule\"\nvisibility = \"v\"\n");
        assert!(templates(tree.node()).unwrap().is_empty());
    }

    #[test]
    fn template_filenames_name_their_revision() {
        assert_eq!(
            schema_id_from_template_filename("rule.1.0.template.yaml").as_deref(),
            Some("rule::1.0")
        );
        assert_eq!(
            schema_id_from_template_filename("rule.01.10.template.yaml").as_deref(),
            Some("rule::1.10")
        );
        assert_eq!(schema_id_from_template_filename("rule.template.yaml"), None);
        assert_eq!(
            schema_id_from_template_filename("rule.x.0.template.yaml"),
            None
        );
        assert_eq!(schema_id_from_template_filename("rule.1.0.yaml"), None);
    }

    #[test]
    fn identifiers_are_the_object_revisions_sorted() {
        let ids: Vec<String> = identifiers_for_families(&CORE_OBJECT_TYPES)
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(
            ids,
            [
                "objective::1.0",
                "objective::1.1",
                "rule::1.0",
                "rule::1.1",
                "threat::1.0",
                "threat::1.1"
            ]
        );
    }

    #[test]
    fn the_configured_folders_win_and_an_empty_one_is_the_default() {
        // #1614: each folder is the configured one, and an empty value is
        // the default, never the empty folder.
        let tree = config(
            "[paths.paths.opentide]\ntemplates = \"tpl/\"\nschemas = \"sch/\"\n\
             [paths.paths.objects]\nsnippet_file = \"snip.code-snippets\"\n",
        );
        assert_eq!(templates_dir(tree.node()), "tpl/");
        assert_eq!(schemas_dir(tree.node()), "sch/");
        assert_eq!(
            snippets(tree.node(), &[]).unwrap().path,
            "snip.code-snippets"
        );
        let tree = config(
            "[paths.paths.opentide]\ntemplates = \"\"\nschemas = \"\"\n\
             [paths.paths.objects]\nsnippet_file = \"\"\n",
        );
        assert_eq!(templates_dir(tree.node()), ".opentide/templates/");
        assert_eq!(schemas_dir(tree.node()), ".opentide/schemas/");
        assert_eq!(
            snippets(tree.node(), &[]).unwrap().path,
            ".vscode/model-templates.code-snippets"
        );
        assert_eq!(join_path("tpl/", "a.yaml"), "tpl/a.yaml");
        assert_eq!(join_path(".", "a.yaml"), "a.yaml");
    }

    #[test]
    fn template_filenames_need_two_numbers_of_digits() {
        // #1614: a sign is not a digit, though `u64::from_str` reads it, and
        // a name of two parts has no minor number.
        for name in [
            "rule.+1.0.template.yaml",
            "rule.1.+0.template.yaml",
            "rule..0.template.yaml",
            "rule.1..template.yaml",
            "rule.1.template.yaml",
        ] {
            assert_eq!(schema_id_from_template_filename(name), None, "{name}");
        }
    }

    #[test]
    fn a_snippet_reads_its_own_template_and_full_name() {
        // #1614: the snippet reads the template at its path, and the name
        // configured for its own family.
        let tree = config(
            "[paths.metaschemas]\nrule = \"rule\"\n\
             [paths.artifacts.templates]\nrule = \"rule.template.yaml\"\n\
             [documentation.object_names]\nthreat = \"Threat Vector\"\nrule = \"Detection Rule\"\n",
        );
        let template = Artifact {
            path: "./.opentide//templates/rule.template.yaml".to_owned(),
            text: "name: \n".to_owned(),
        };
        let snippet = snippets(tree.node(), std::slice::from_ref(&template)).unwrap();
        assert!(
            snippet.text.contains("\"Detection Rule Template\""),
            "{}",
            snippet.text
        );
        assert!(!snippet.text.contains("Threat Vector"), "{}", snippet.text);
    }

    const SCHEMA_NAMES: &str = "[paths.paths.opentide]\nschemas = \"sch\"\n\
        [paths.artifacts.schemas]\nthreat = \"t.json\"\nrouter = \"r.json\"\n\
        visibility = \"v.json\"\n\"rule::1.0\" = \"r10.json\"\n\"threat::1.0\" = \"t10.json\"\n";

    #[test]
    fn schema_files_have_their_configured_names_or_their_revisions() {
        // #1614: each file is found by its own key, and a revision with none
        // is named for itself.
        let named = |paths: Vec<(SchemaId, String)>| -> Vec<(String, String)> {
            paths
                .into_iter()
                .map(|(id, path)| (id.to_string(), path))
                .collect()
        };
        let pairs = |items: [(&str, &str); 6]| -> Vec<(String, String)> {
            items
                .iter()
                .map(|(id, path)| ((*id).to_owned(), (*path).to_owned()))
                .collect()
        };
        let tree = config(SCHEMA_NAMES);
        assert_eq!(
            named(schema_paths(tree.node())),
            pairs([
                ("objective::1.0", "sch/objective.1.0.schema.json"),
                ("objective::1.1", "sch/objective.1.1.schema.json"),
                ("rule::1.0", "sch/r10.json"),
                ("rule::1.1", "sch/rule.1.1.schema.json"),
                ("threat::1.0", "sch/t10.json"),
                ("threat::1.1", "sch/threat.1.1.schema.json"),
            ])
        );
        assert_eq!(router_artifact(tree.node()).path, "sch/r.json");
        assert_eq!(visibility_schema_path(tree.node()), "sch/v.json");

        let tree = config("");
        assert_eq!(
            named(schema_paths(tree.node())),
            pairs([
                (
                    "objective::1.0",
                    ".opentide/schemas/objective.1.0.schema.json"
                ),
                (
                    "objective::1.1",
                    ".opentide/schemas/objective.1.1.schema.json"
                ),
                ("rule::1.0", ".opentide/schemas/rule.1.0.schema.json"),
                ("rule::1.1", ".opentide/schemas/rule.1.1.schema.json"),
                ("threat::1.0", ".opentide/schemas/threat.1.0.schema.json"),
                ("threat::1.1", ".opentide/schemas/threat.1.1.schema.json"),
            ])
        );
        let written = router_artifact(tree.node());
        assert_eq!(written.path, ".opentide/schemas/opentide.schema.json");
        assert_eq!(
            written.text,
            super::super::json::to_text(&router(&identifiers_for_families(&CORE_OBJECT_TYPES)))
        );
        assert_eq!(
            visibility_schema_path(tree.node()),
            ".opentide/schemas/visibility.1.0.schema.json"
        );
    }

    #[test]
    fn the_schema_phase_writes_each_revision_and_the_visibility_schema() {
        // #1614: one file per revision at its path, then visibility.toml's.
        let sources = super::super::schema::Sources {
            config: config(SCHEMA_NAMES),
            vocabularies: std::sync::Arc::new(crate::vocab::Vocabularies::bundled()),
        };
        let artifacts = schema_artifacts(&sources);
        assert_eq!(
            paths(&artifacts),
            [
                "sch/objective.1.0.schema.json",
                "sch/objective.1.1.schema.json",
                "sch/r10.json",
                "sch/rule.1.1.schema.json",
                "sch/t10.json",
                "sch/threat.1.1.schema.json",
                "sch/v.json",
            ]
        );
        assert_eq!(
            artifacts[6].text,
            super::super::schema::editor_text(&super::super::schema::visibility_schema())
        );
        assert_eq!(
            artifacts[2].text,
            super::super::schema::editor_text(
                &super::super::schema::revision_schema("rule::1.0", &sources).unwrap()
            )
        );
        assert_eq!(
            artifacts[1].text,
            super::super::schema::editor_text(
                &super::super::schema::revision_schema("objective::1.1", &sources).unwrap()
            )
        );
    }

    #[test]
    fn paths_join_and_compare_without_dot_segments() {
        assert_eq!(
            join(".opentide/templates/", "a.yaml"),
            ".opentide/templates/a.yaml"
        );
        assert_eq!(join("", "a.yaml"), "a.yaml");
        assert_eq!(
            normal("./.opentide//templates/a.yaml"),
            ".opentide/templates/a.yaml"
        );
    }
}
