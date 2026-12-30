//! `opentide info`: the counts, the platforms with their tenants, and the
//! vocabularies. The tenants are the VS Code extension's contract
//! (`docs/CONTRACTS.md`): name, description,
//! strategies, manual, and the variables each tenant's `setup` names with
//! whether they are set, never a value.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use opentide_schema::configuration::resolve::platform_enabled;
use opentide_schema::objects::fields::{model_schema, newest_model_schema, property};
use opentide_schema::pins::PinTable;
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{Version, Vocabularies, Vocabulary};
use regex::Regex;
use serde::Serialize;

use crate::fields::get;

/// Every platform, in the table's order ([`opentide_schema::platforms`]).
fn all_platforms() -> Vec<&'static opentide_schema::platforms::Platform> {
    opentide_schema::platforms::select(|_| true)
}

/// The strategies a run deploys, in order.
pub const DEPLOYABLE_STRATEGIES: [&str; 2] = ["PREVIEW", "RELEASE"];

/// A variable a tenant's `setup` names.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Variable {
    /// Its name.
    pub name: String,
    /// Whether the environment sets it to something.
    pub set: bool,
}

/// A tenant as written.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct Tenant {
    /// Its name, else `tenant <n>`.
    pub name: String,
    /// Its description.
    pub description: String,
    /// The strategies it accepts.
    pub strategies: Vec<String>,
    /// Whether it is deployed by hand.
    pub manual: bool,
    /// The variables its `setup` names.
    pub variables: Vec<Variable>,
}

/// Where a platform's `backtest` capability stands (`specs/backtest.md`,
/// Platforms). The set of states may grow.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
#[non_exhaustive]
pub enum BacktestState {
    /// No backtest exists for the platform; its rules are `unsupported`.
    #[default]
    Unsupported,
    /// A backtest targets the platform's `fidelity` and none has shipped: the
    /// capability still reads `no`.
    Pending,
    /// A backtester has shipped at the platform's `fidelity`.
    Available,
}

/// How a backtest obtains its count (`specs/backtest.md`, Fidelity). The set
/// of fidelities may grow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
#[non_exhaustive]
pub enum BacktestFidelity {
    /// The platform's own engine replays the rule.
    Native,
    /// opentide replays every run and applies the platform's alert model.
    Replayed,
    /// Anything less: a sample, an approximation, a span past retention.
    Estimated,
}

impl From<opentide_schema::platforms::Fidelity> for BacktestFidelity {
    fn from(fidelity: opentide_schema::platforms::Fidelity) -> Self {
        use opentide_schema::platforms::Fidelity;
        match fidelity {
            Fidelity::Native => Self::Native,
            Fidelity::Replayed => Self::Replayed,
            Fidelity::Estimated => Self::Estimated,
        }
    }
}

/// A platform's `backtest` capability (`specs/backtest.md`, Fidelity), as the
/// registry has it.
///
/// The values change as platforms qualify: eleven platforms are `available`
/// and three `unsupported`; a platform whose backtester has not shipped reads
/// `pending`. The shape does not change.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct BacktestInfo {
    /// Where the capability stands.
    pub state: BacktestState,
    /// The fidelity it targets (`pending`) or ships (`available`); `None`
    /// exactly where the state is `unsupported`.
    pub fidelity: Option<BacktestFidelity>,
}

impl BacktestInfo {
    /// The capability `support` says.
    pub fn of(support: opentide_schema::platforms::BacktestSupport) -> Self {
        use opentide_schema::platforms::BacktestSupport;
        let state = match support {
            BacktestSupport::Unsupported => BacktestState::Unsupported,
            BacktestSupport::Pending(_) => BacktestState::Pending,
            BacktestSupport::Available(_) => BacktestState::Available,
        };
        Self {
            state,
            fidelity: support.fidelity().map(BacktestFidelity::from),
        }
    }
}

/// Where a platform's `exclusions` capability stands.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
#[non_exhaustive]
pub enum ExclusionState {
    /// The platform cannot take an exclusion.
    #[default]
    Unsupported,
    /// The platform has a `mode` this opentide does not compile yet.
    Pending,
    /// Compiled.
    Available,
}

/// How a platform realises an exclusion (`specs/exclusions.md`, Modes per
/// platform).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
#[non_exhaustive]
pub enum ExclusionModeName {
    /// It takes none.
    #[default]
    Unsupported,
    /// Compiled into the query or the rule's filters.
    Inline,
    /// The vendor's per-rule exception.
    Native,
}

/// A platform's `exclusions` capability, as the registry has it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct ExclusionInfo {
    /// The mode the specification gives it.
    pub mode: ExclusionModeName,
    /// Whether this opentide compiles it.
    pub state: ExclusionState,
}

impl ExclusionInfo {
    /// The capability `support` says.
    pub fn of(support: opentide_schema::platforms::ExclusionSupport) -> Self {
        use opentide_schema::platforms::{ExclusionMode, ExclusionSupport};
        Self {
            mode: match support.mode() {
                Some(ExclusionMode::Inline) => ExclusionModeName::Inline,
                Some(ExclusionMode::Native) => ExclusionModeName::Native,
                None => ExclusionModeName::Unsupported,
            },
            state: match support {
                ExclusionSupport::Unsupported => ExclusionState::Unsupported,
                ExclusionSupport::Pending(_) => ExclusionState::Pending,
                ExclusionSupport::Available(_) => ExclusionState::Available,
            },
        }
    }
}

/// One platform's row.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the document's four flags (vscode-extension docs/CONTRACTS.md)"
)]
#[non_exhaustive]
pub struct PlatformInfo {
    /// Its key.
    pub name: String,
    /// Whether `[platform] enabled = true`.
    pub enabled: bool,
    /// Whether rules deploy to it.
    pub can_deploy: bool,
    /// Whether `validate --live` checks its queries.
    pub can_validate: bool,
    /// Whether `opentide query` runs on it.
    pub can_query: bool,
    /// Its `backtest` capability: the fidelity it targets and whether a
    /// backtester has shipped.
    pub backtest: BacktestInfo,
    /// Its `exclusions` capability: the mode and whether this opentide
    /// compiles it.
    pub exclusions: ExclusionInfo,
    /// Its maturity: `stable`, or `beta` for a platform never checked on a
    /// tenant.
    pub maturity: String,
    /// What was never checked on a tenant; only a beta platform has one.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// The tenants its configuration declares.
    pub tenants: Vec<Tenant>,
}

#[expect(clippy::expect_used, reason = "a regex literal")]
fn env_reference_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r"^\$(?:([A-Za-z_][A-Za-z0-9_]*)|\{([A-Za-z_][A-Za-z0-9_]*)\})$")
            .expect("a valid pattern")
    })
}

/// The variable a value names when it is `$NAME` or `${NAME}` as a whole.
pub fn env_reference(value: &str) -> Option<&str> {
    let found = env_reference_pattern().captures(value)?;
    found.get(1).or_else(|| found.get(2)).map(|m| m.as_str())
}

/// The strategies a tenant's `strategies` names: those it lists in
/// deployable order, or every one when absent; as written when one is not
/// a deployable strategy (`validate` reports it).
fn strategies(raw: Option<Node<'_>>) -> Vec<String> {
    let values: Vec<Node<'_>> = match raw.map(|node| (node, node.value())) {
        None => {
            return DEPLOYABLE_STRATEGIES
                .iter()
                .map(|s| (*s).to_owned())
                .collect();
        }
        Some((node, Value::Str(_))) => vec![node],
        Some((_, Value::Seq(items))) => items.iter().collect(),
        Some(_) => Vec::new(),
    };
    let mut chosen = Vec::new();
    for value in &values {
        for part in value.to_string().split(',') {
            let name = part.trim().to_uppercase();
            if name.is_empty() {
                continue;
            }
            if !DEPLOYABLE_STRATEGIES.contains(&name.as_str()) {
                return values.iter().map(ToString::to_string).collect();
            }
            chosen.push(name);
        }
    }
    DEPLOYABLE_STRATEGIES
        .iter()
        .filter(|strategy| chosen.iter().any(|c| c == *strategy))
        .map(|s| (*s).to_owned())
        .collect()
}

/// The text of `node` when it holds a name.
fn name_text(node: Option<Node<'_>>) -> Option<String> {
    node.filter(|node| crate::index::holds_name(*node))
        .map(|node| node.to_string())
}

/// Each `[[tenants]]` entry as written. `is_set` says whether the
/// environment sets a variable to something; its value is never read here.
pub fn tenants(configured: Option<Node<'_>>, is_set: &dyn Fn(&str) -> bool) -> Vec<Tenant> {
    let Some(Value::Seq(items)) = configured.map(Node::value) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (position, tenant) in items.iter().enumerate() {
        if !matches!(tenant.value(), Value::Map(_)) {
            continue;
        }
        let mut variables: Vec<Variable> = Vec::new();
        if let Some(Value::Map(entries)) = get(tenant, "setup").map(Node::value) {
            for entry in entries {
                if let Value::Str(value) = entry.value.value()
                    && let Some(name) = env_reference(value)
                    && !variables.iter().any(|v| v.name == name)
                {
                    variables.push(Variable {
                        name: name.to_owned(),
                        set: is_set(name),
                    });
                }
            }
        }
        out.push(Tenant {
            name: name_text(get(tenant, "name"))
                .unwrap_or_else(|| format!("tenant {}", position + 1)),
            description: name_text(get(tenant, "description")).unwrap_or_default(),
            strategies: strategies(get(tenant, "strategies")),
            manual: matches!(
                get(tenant, "manual").map(Node::value),
                Some(Value::Bool(true))
            ),
            variables,
        });
    }
    out
}

/// The platforms, all or the one `only` names, with their tenants, from the
/// resolved `platforms` table.
pub fn platforms(
    platforms: Option<Node<'_>>,
    only: Option<&str>,
    is_set: &dyn Fn(&str) -> bool,
) -> Vec<PlatformInfo> {
    all_platforms()
        .into_iter()
        .filter(|platform| only.is_none_or(|only| only == platform.id))
        .map(|platform| {
            let config = platforms.and_then(|platforms| get(platforms, platform.id));
            let enabled = platform_enabled(platforms, platform.id);
            PlatformInfo {
                name: platform.id.to_owned(),
                enabled,
                can_deploy: platform.deploys,
                can_validate: platform.live_check,
                can_query: platform.query_runner,
                backtest: BacktestInfo::of(platform.backtest),
                exclusions: ExclusionInfo::of(platform.exclusions),
                maturity: platform.maturity.name().to_owned(),
                reason: platform.maturity.reason().map(str::to_owned),
                tenants: tenants(config.and_then(|c| get(c, "tenants")), is_set),
            }
        })
        .collect()
}

/// Logs one `platform_beta` line for each beta platform among `touched`, the
/// keys under `configurations` a run works on. A run (`validate`, a deploy
/// plan) calls it once. A log line at warning level, so a default run shows
/// it; it is no finding, so it changes neither `--strict` nor the exit code.
pub fn log_beta_platforms<'a>(touched: impl IntoIterator<Item = &'a str>) {
    for (platform, reason) in beta_among(opentide_schema::platforms::PLATFORMS, touched) {
        tracing::warn!(platform, reason, "platform_beta");
    }
}

/// The beta platforms of `rows` that `touched` names, each once, in the rows'
/// order, with what was never checked on a tenant.
fn beta_among<'a>(
    rows: &[opentide_schema::platforms::Platform],
    touched: impl IntoIterator<Item = &'a str>,
) -> Vec<(&'static str, &'static str)> {
    let touched: std::collections::BTreeSet<&str> = touched.into_iter().collect();
    rows.iter()
        .filter(|platform| touched.contains(platform.id))
        .filter_map(|platform| Some((platform.id, platform.maturity.reason()?)))
        .collect()
}

/// The label of a platform key, or the key.
pub fn label(name: &str) -> &str {
    opentide_schema::platforms::get(name).map_or(name, |platform| platform.label)
}

/// One row of `info vocab`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VocabOverview {
    /// Its field name.
    pub name: String,
    /// Its title.
    pub title: String,
    /// How many entries.
    pub entries: usize,
    /// How many of them are removed.
    pub removed: usize,
    /// The newest revision its keys define.
    pub latest_revision: Option<String>,
    /// Whether it has stages.
    pub staged: bool,
}

/// A revision a vocabulary's key lifecycle defines.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Revision {
    /// `M.m`.
    pub revision: String,
    /// Keys it introduces.
    pub introduced: usize,
    /// Keys it retires.
    pub removed: usize,
    /// Keys a pin to it admits.
    pub admitted: usize,
}

/// An object schema's pin of a vocabulary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Pin {
    /// The schema revision.
    pub schema: String,
    /// The field of that schema the vocabulary fills.
    pub field: String,
    /// The pinned revision.
    pub revision: String,
    /// Whether the vocabulary defines that revision.
    pub defined: bool,
    /// Keys the pin admits.
    pub admitted: usize,
    /// Whether the model declares the field scoped; `None` when no model
    /// has the field.
    pub scoped: Option<bool>,
}

/// `info vocab <name>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VocabDetail {
    /// The overview's fields.
    #[serde(flatten)]
    pub overview: VocabOverview,
    /// What entries are keyed by.
    pub key: &'static str,
    /// The stages, by id, else name.
    pub stages: Vec<String>,
    /// Each revision, oldest first.
    pub revisions: Vec<Revision>,
    /// Each pin.
    pub pins: Vec<Pin>,
}

fn admitted(vocabulary: &Vocabulary, revision: Version) -> usize {
    vocabulary
        .entries
        .values()
        .filter(|entry| entry.active_at(revision))
        .count()
}

fn revisions(vocabulary: &Vocabulary) -> Vec<Revision> {
    let mut counts: BTreeMap<Version, (usize, usize)> = BTreeMap::new();
    for entry in vocabulary.entries.values() {
        counts.entry(entry.version).or_default().0 += 1;
        if let Some(removed) = entry.removed {
            counts.entry(removed).or_default().1 += 1;
        }
    }
    counts
        .into_iter()
        .map(|(revision, (introduced, removed))| Revision {
            revision: revision.to_string(),
            introduced,
            removed,
            admitted: admitted(vocabulary, revision),
        })
        .collect()
}

fn stages(vocabulary: &Vocabulary) -> Vec<String> {
    vocabulary
        .metadata
        .stages
        .iter()
        .map(|stage| {
            stage
                .id
                .clone()
                .filter(|id| !id.is_empty())
                .or_else(|| stage.name.clone())
                .unwrap_or_default()
        })
        .collect()
}

/// The overview of one vocabulary.
pub fn overview(vocabulary: &Vocabulary) -> VocabOverview {
    VocabOverview {
        name: vocabulary.field().to_owned(),
        title: vocabulary.metadata.name.clone(),
        entries: vocabulary.entries.len(),
        removed: vocabulary
            .entries
            .values()
            .filter(|entry| entry.removed.is_some())
            .count(),
        latest_revision: revisions(vocabulary).last().map(|r| r.revision.clone()),
        staged: !vocabulary.metadata.stages.is_empty(),
    }
}

/// Whether the model of `schema` (or its family's newest) declares the
/// field at `path` scoped.
fn scoped(schema: &str, path: &str) -> Option<bool> {
    let model = model_schema(schema).or_else(|| {
        let family = schema.split_once("::").map_or(schema, |(family, _)| family);
        newest_model_schema(family)
    })?;
    let parts: Vec<&str> = path.split('.').collect();
    let field = property(model, &parts)?;
    Some(
        field
            .get("tide.vocab.scoped")
            .is_some_and(|value| value.as_bool() == Some(true)),
    )
}

/// Everything `info vocab <name>` reports.
pub fn detail(vocabulary: &Vocabulary) -> VocabDetail {
    let revisions = revisions(vocabulary);
    let mut pins = Vec::new();
    type Fields<'a> = Vec<(&'a str, String, Version)>;
    let mut table: Vec<(&str, Fields<'_>)> = PinTable::bundled()
        .iter()
        .map(|(schema, pins)| {
            let mut fields: Vec<(&str, String, Version)> = pins
                .contracts()
                .map(|(path, contract)| (path, contract.field.clone(), contract.version))
                .collect();
            fields.sort_by(|a, b| a.0.cmp(b.0));
            (schema, fields)
        })
        .collect();
    table.sort_by(|a, b| a.0.cmp(b.0));
    for (schema, fields) in table {
        for (path, field, version) in fields {
            if field != vocabulary.field() {
                continue;
            }
            let revision = version.to_string();
            pins.push(Pin {
                schema: schema.to_owned(),
                field: path.to_owned(),
                defined: revisions.iter().any(|r| r.revision == revision),
                revision,
                admitted: admitted(vocabulary, version),
                scoped: scoped(schema, path),
            });
        }
    }
    VocabDetail {
        overview: overview(vocabulary),
        key: match vocabulary.metadata.key {
            opentide_schema::vocab::KeyKind::Name => "name",
            opentide_schema::vocab::KeyKind::Id => "id",
        },
        stages: stages(vocabulary),
        revisions,
        pins,
    }
}

/// The vocabularies loaded from `*.vocab.toml` files, sorted by name,
/// without the object families' own (`families`).
pub fn file_vocabularies(
    vocabularies: &Vocabularies,
    families: &[String],
) -> Vec<std::sync::Arc<Vocabulary>> {
    vocabularies
        .fields()
        .into_iter()
        .filter(|name| !families.iter().any(|family| family == name))
        .filter_map(|name| vocabularies.get(name))
        .collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn only_the_beta_platforms_a_run_touches_are_logged_each_once() {
        use opentide_schema::platforms::{Maturity, PLATFORMS};
        let mut rows = PLATFORMS[..3].to_vec();
        rows[1].maturity = Maturity::Beta {
            reason: "never tried",
        };
        let id = |i: usize| rows[i].id;
        assert_eq!(
            super::beta_among(&rows, [id(0), id(1), id(1), "acme"]),
            [(id(1), "never tried")]
        );
        assert_eq!(super::beta_among(&rows, [id(0), id(2)]), []);
        assert_eq!(super::beta_among(&rows, []), []);
    }

    use super::*;
    use opentide_schema::node;
    use opentide_schema::platforms::{BacktestSupport, Fidelity};

    /// The capability a platform's registry row says, state and fidelity: a
    /// pending or an available backtest keeps the fidelity it targets or ships,
    /// whichever it is; an unsupported one has none.
    #[test]
    fn a_backtest_capability_reads_the_registry_rows_state_and_fidelity() {
        let cases = [
            (
                BacktestSupport::Unsupported,
                BacktestState::Unsupported,
                None,
            ),
            (
                BacktestSupport::Pending(Fidelity::Native),
                BacktestState::Pending,
                Some(BacktestFidelity::Native),
            ),
            (
                BacktestSupport::Pending(Fidelity::Replayed),
                BacktestState::Pending,
                Some(BacktestFidelity::Replayed),
            ),
            (
                BacktestSupport::Available(Fidelity::Estimated),
                BacktestState::Available,
                Some(BacktestFidelity::Estimated),
            ),
            (
                BacktestSupport::Available(Fidelity::Native),
                BacktestState::Available,
                Some(BacktestFidelity::Native),
            ),
        ];
        for (support, state, fidelity) in cases {
            assert_eq!(
                BacktestInfo::of(support),
                BacktestInfo { state, fidelity },
                "{support:?}"
            );
        }
    }

    fn root(text: &str) -> node::Document {
        node::load(text).unwrap()
    }

    #[test]
    fn tenants_name_their_variables_never_a_value() {
        let systems = root(
            "elastic:\n  platform: {enabled: true}\n  tenants:\n    - name: prod\n      strategies: release\n      manual: true\n      setup: {key: $API_KEY, url: '${URL}', secret: '$uP3r-S3cret!', again: $API_KEY}\n    - strategies: [preview, STAGING]\n      description: two\n    - 5\n    - {}\n",
        );
        let systems = systems.root_node().unwrap();
        let set = |name: &str| name == "API_KEY";
        let all = platforms(Some(systems), None, &set);
        assert_eq!(all.len(), opentide_schema::platforms::COUNT);
        let elastic = platforms(Some(systems), Some("elastic"), &set).remove(0);
        assert!(elastic.enabled);
        let tenants = elastic.tenants;
        assert_eq!(tenants.len(), 3);
        assert_eq!(tenants[0].name, "prod");
        assert_eq!(tenants[0].strategies, ["RELEASE"]);
        assert!(tenants[0].manual);
        assert_eq!(
            tenants[0].variables,
            [
                Variable {
                    name: "API_KEY".into(),
                    set: true
                },
                Variable {
                    name: "URL".into(),
                    set: false
                }
            ]
        );
        assert_eq!(tenants[1].name, "tenant 2");
        assert_eq!(tenants[1].description, "two");
        assert_eq!(tenants[1].strategies, ["preview", "STAGING"]);
        assert_eq!(tenants[2].name, "tenant 4");
        assert_eq!(tenants[2].strategies, ["PREVIEW", "RELEASE"]);
        assert!(!platforms(None, Some("sentinel"), &set)[0].enabled);
    }

    #[test]
    fn strategies_come_in_deployable_order_once_each() {
        let strategies_of = |text: &str| -> Vec<String> {
            let document = root(text);
            strategies(get(document.root_node().unwrap(), "strategies"))
        };
        // Out of order, repeated, in any case: each once, in deployable order.
        assert_eq!(
            strategies_of("strategies: 'release, preview, PREVIEW'\n"),
            ["PREVIEW", "RELEASE"]
        );
        assert_eq!(
            strategies_of("strategies: [Release, ' preview', release]\n"),
            ["PREVIEW", "RELEASE"]
        );
        assert_eq!(strategies_of("strategies: 'release,,'\n"), ["RELEASE"]);
        // Absent: every one; not a list or text: none.
        assert_eq!(strategies_of("other: 1\n"), ["PREVIEW", "RELEASE"]);
        assert!(strategies_of("strategies: {a: 1}\n").is_empty());
        // One that is not deployable: every value as written.
        assert_eq!(
            strategies_of("strategies: [release, true]\n"),
            ["release", "true"]
        );
    }

    #[test]
    fn references_are_whole_values() {
        assert_eq!(env_reference("$A_1"), Some("A_1"));
        assert_eq!(env_reference("${B}"), Some("B"));
        assert_eq!(env_reference("$1A"), None);
        assert_eq!(env_reference("x$A"), None);
        assert_eq!(label("sysdig"), "Sysdig Secure");
        assert_eq!(label("other"), "other");
    }

    #[test]
    fn the_surface_vocabulary() {
        let vocabularies = Vocabularies::bundled();
        let surface = vocabularies.get("surface").unwrap();
        let detail = detail(&surface);
        assert_eq!(detail.overview.entries, 895);
        assert_eq!(detail.key, "name");
        // Both revisions of `threat` pin it.
        assert_eq!(detail.pins.len(), 2);
        assert_eq!(detail.pins[0].schema, "threat::1.0");
        assert_eq!(detail.pins[1].schema, "threat::1.1");
        assert!(detail.pins.iter().all(|pin| pin.scoped == Some(true)));
        let names: Vec<String> = file_vocabularies(&vocabularies, &["threat".into()])
            .iter()
            .map(|v| v.field().to_owned())
            .collect();
        assert_eq!(names.len(), 33);
        assert!(names.windows(2).all(|pair| pair[0] < pair[1]));
    }

    /// #1614: a `tlp` vocabulary with entries brought in and removed at
    /// several revisions, and stages of each form.
    const TLP: &str = r#"
name = "Traffic Light Protocol"
field = "tlp"
key = "name"
[[stages]]
id = "S1"
name = "First"
[[stages]]
id = ""
name = "Second"
[[stages]]
name = "Third"
[[stages]]
id = ""
[[keys]]
name = "clear"
version = "1.0"
[[keys]]
name = "green"
version = "1.0"
removed = "2.0"
[[keys]]
name = "amber"
version = "1.0"
removed = "2.0"
[[keys]]
name = "red"
version = "1.1"
[[keys]]
name = "white"
version = "2.0"
"#;

    #[test]
    fn revisions_count_what_each_brings_in_removes_and_admits() {
        let tlp = Vocabulary::from_file("tlp.vocab.toml", TLP).unwrap();
        let counted: Vec<(String, usize, usize, usize)> = revisions(&tlp)
            .into_iter()
            .map(|r| (r.revision, r.introduced, r.removed, r.admitted))
            .collect();
        assert_eq!(
            counted,
            [
                ("1.0".to_owned(), 3, 0, 3),
                ("1.1".to_owned(), 1, 0, 4),
                ("2.0".to_owned(), 1, 2, 3),
            ]
        );
        let summary = overview(&tlp);
        assert_eq!(summary.entries, 5);
        assert_eq!(summary.removed, 2);
        assert_eq!(summary.latest_revision.as_deref(), Some("2.0"));
        assert!(summary.staged);
        // #1614: a stage by its id, else its name, else empty.
        assert_eq!(stages(&tlp), ["S1", "Second", "Third", ""]);
        let unstaged = Vocabulary::from_file(
            "tlp.vocab.toml",
            "name = \"T\"\nfield = \"tlp\"\nkey = \"name\"\n",
        )
        .unwrap();
        assert!(!overview(&unstaged).staged);
        assert!(stages(&unstaged).is_empty());
    }

    #[test]
    fn pins_say_whether_their_revision_is_defined_and_scoped() {
        let tlp = Vocabulary::from_file("tlp.vocab.toml", TLP).unwrap();
        let pins = detail(&tlp).pins;
        assert!(!pins.is_empty());
        for pin in &pins {
            // #1614: defined exactly when a revision of the vocabulary is
            // the pinned one, and `tlp` is not a scoped field.
            let defined = ["1.0", "1.1", "2.0"].contains(&pin.revision.as_str());
            assert_eq!(pin.defined, defined, "{pin:?}");
            assert_eq!(pin.scoped, Some(false), "{pin:?}");
        }
        // #1614: every bundled pin of `tlp` is 1.0, which a vocabulary
        // starting at 1.1 does not define.
        let later = Vocabulary::from_file(
            "tlp.vocab.toml",
            "name = \"T\"\nfield = \"tlp\"\nkey = \"name\"\n[[keys]]\nname = \"red\"\nversion = \"1.1\"\n",
        )
        .unwrap();
        let pins = detail(&later).pins;
        assert!(!pins.is_empty());
        for pin in &pins {
            assert_eq!(pin.revision, "1.0");
            assert!(!pin.defined, "{pin:?}");
            assert_eq!(pin.admitted, 0, "{pin:?}");
        }
    }
}
