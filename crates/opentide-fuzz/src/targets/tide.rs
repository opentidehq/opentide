//! Tide: object files and the workspaces around them: the editor requests on
//! a Tide YAML file, the YAML node tree and its models (UC-1.2), the
//! configuration TOML, and the semantic layer a rule file goes through (#1946).

pub mod state_rewriters;

use arbitrary::Unstructured;
use opentide_analysis::LanguageId;

pub mod objects;
pub mod workspace;

use super::lang::exercise;
use crate::Target;
use crate::input::{rest, text};
use crate::oracles;

/// The Tide targets of the older kind; [`objects::TARGETS`] are the rest.
/// `tide`, `from_node` and `semantic` read a mode byte first
/// ([`objects::mode`]): format 2.
pub const TARGETS: &[Target] = &[
    Target {
        name: "tide",
        format: 2,
        run: tide,
    },
    Target {
        name: "from_node",
        format: 2,
        run: from_node_target,
    },
    Target {
        name: "config",
        format: 1,
        run: config,
    },
    Target {
        name: "semantic",
        format: 2,
        run: semantic_target,
    },
];

fn tide(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    // Raw: the text up to the first invalid byte. Generated: an object.
    match objects::mode(u) {
        objects::Mode::Raw => exercise(LanguageId::TideYaml, text(u)),
        objects::Mode::Generated => {
            let object = objects::objects_from(u);
            exercise(LanguageId::TideYaml, &object.text);
        }
    }
    Ok(())
}

fn from_node_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let (bytes, _) = objects::object_input(u);
    from_node(&bytes);
    Ok(())
}

fn config(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    configuration(rest(u));
    Ok(())
}

fn semantic_target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match objects::mode(u) {
        objects::Mode::Raw => semantic(rest(u)),
        objects::Mode::Generated => objects::semantic_generated(u),
    }
    Ok(())
}

/// The configuration files the schemas in `crates/testdata/config/schemas`
/// name (their router), one of which each input is.
pub const CONFIGURATION_FILES: &[&str] = &[
    "paths.toml",
    "global.toml",
    "deployment.toml",
    "schema.toml",
    "visibility.toml",
    "documentation.toml",
    "sharing.toml",
    "platforms/sentinel.toml",
    "platforms/splunk.toml",
    "platforms/carbon_black_cloud.toml",
    "platforms/sentinel_one.toml",
    "platforms/microsoft_defender.toml",
    "platforms/crowdstrike.toml",
    "platforms/harfanglab.toml",
    "platforms/elastic.toml",
    "platforms/other.toml",
];

macro_rules! schema {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("../../../testdata/config/schemas/", $name)),
        )
    };
}

/// opentide's configuration schemas, as the language server builds them
/// ([`opentide_analysis::ConfigurationSchemas`]): the copies the engine's
/// tests use.
pub const SCHEMAS: &[(&str, &str)] = &[
    schema!("deployment.schema.json"),
    schema!("documentation.schema.json"),
    schema!("paths.schema.json"),
    schema!("platforms.carbon_black_cloud.schema.json"),
    schema!("platforms.crowdstrike.schema.json"),
    schema!("platforms.microsoft_defender.schema.json"),
    schema!("platforms.elastic.schema.json"),
    schema!("platforms.harfanglab.schema.json"),
    schema!("platforms.schema.json"),
    schema!("platforms.sentinel.schema.json"),
    schema!("platforms.sentinel_one.schema.json"),
    schema!("platforms.splunk.schema.json"),
    schema!("schema.schema.json"),
    schema!("sharing.schema.json"),
    schema!("visibility.schema.json"),
];

const ROUTER: &str = include_str!("../../../testdata/config/schemas/configurations.router.json");

/// The schemas, read once per process: hover and completion walk them.
pub fn schemas() -> &'static opentide_analysis::ConfigurationSchemas {
    static SCHEMAS_READ: std::sync::OnceLock<opentide_analysis::ConfigurationSchemas> =
        std::sync::OnceLock::new();
    SCHEMAS_READ.get_or_init(|| {
        let schemas: Vec<(String, String)> = SCHEMAS
            .iter()
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect();
        match opentide_analysis::ConfigurationSchemas::parse(ROUTER, &schemas) {
            Ok(schemas) => schemas,
            Err(err) => panic!("the test schemas do not parse: {err}"),
        }
    })
}

/// Configuration TOML as the engine sees it in an editor
/// (`opentide_analysis::config`): the host's checks report findings by
/// `field_path`, and the engine places each in the buffer; hover and
/// completion walk the schemas.
///
/// The input is `<file byte><text>\0<field path>\0<field path>…`: the first
/// byte picks the file from [`CONFIGURATION_FILES`], the text is the buffer,
/// and each field path (`.`-separated, list items by index) is a finding to
/// place, with a severity from its length. A path `!` is skipped (it made a
/// host's checker fail, before the checks were native).
pub fn configuration(data: &[u8]) {
    use opentide_analysis::{ConfigIssue, Severity};

    let Some((&pick, rest)) = data.split_first() else {
        return;
    };
    let mut parts = rest.split(|b| *b == 0);
    let Some(Ok(text)) = parts.next().map(std::str::from_utf8) else {
        return;
    };
    let mut issues = Vec::new();
    for part in parts {
        let Ok(path) = std::str::from_utf8(part) else {
            continue;
        };
        // `!` made a host's checker fail; the checks are native now and
        // cannot (UC-2.6): the saved inputs that hold it place nothing for it.
        if path == "!" {
            continue;
        }
        let severity = match path.len() % 4 {
            0 => Severity::Error,
            1 => Severity::Warning,
            2 => Severity::Information,
            _ => Severity::Hint,
        };
        issues.push(ConfigIssue {
            code: "fuzz_finding".to_string(),
            field_path: if path.is_empty() {
                Vec::new()
            } else {
                path.split('.').map(str::to_string).collect()
            },
            severity,
            message: path.to_string(),
        });
    }
    let schemas = schemas();
    let file = CONFIGURATION_FILES[usize::from(pick) % CONFIGURATION_FILES.len()];
    let path = format!("/w/{}{file}", opentide_analysis::CONFIGURATIONS_DIRECTORY);
    let diagnostics = opentide_analysis::place_configuration_issues(text, issues);
    let lines = u32::try_from(text.split('\n').count()).unwrap_or(u32::MAX);
    for d in &diagnostics {
        assert!(d.range.start.line < lines.max(1), "{d:?}");
        assert!(d.range.end.line < lines.max(1), "{d:?}");
        assert!(
            (d.range.start.line, d.range.start.character)
                <= (d.range.end.line, d.range.end.character),
            "{d:?}"
        );
    }
    for offset in [0, text.len() / 3, text.len() / 2, text.len()] {
        let offset = text.floor_char_boundary(offset);
        let _ = opentide_analysis::configuration_hover(schemas, &path, text, offset);
        let _ = opentide_analysis::configuration_completions(schemas, &path, text, offset);
    }
}

/// A Tide object from arbitrary bytes (`from_node`, UC-1.2): read them as the
/// oracle reads an object file, convert the tree into every model (the
/// samples, and the object models of UC-1.3: both rule revisions with their
/// platform blocks (UC-1.4), the threat vector and the detection objective), and check what comes out. An error's span lies in the document; a value that
/// converts is written back ([`opentide_schema::node::to_yaml`]) and reads
/// back equal.
pub fn from_node(data: &[u8]) {
    use opentide_schema::node;
    use opentide_schema::objects::{ObjectiveV1_0, RuleV1_0, RuleV1_1, ThreatVectorV1_0};
    use opentide_schema::sample::{SampleV1_0, SampleV1_1};
    let Ok(document) = node::load_bytes(data) else {
        return;
    };
    convert::<SampleV1_0>(&document);
    convert::<SampleV1_1>(&document);
    convert::<RuleV1_0>(&document);
    convert::<RuleV1_1>(&document);
    convert::<ThreatVectorV1_0>(&document);
    convert::<ObjectiveV1_0>(&document);
}

fn convert<T>(document: &opentide_schema::node::Document)
where
    T: opentide_schema::FromNode + serde::Serialize + PartialEq + std::fmt::Debug,
{
    use opentide_schema::from_node::from_document;
    use opentide_schema::node;
    match from_document::<T>(document) {
        Ok(value) => {
            // A converted model writes, and what it writes reads back as it was.
            oracles::round_trip(
                |yaml: &String| {
                    let again = node::load(yaml).map_err(|e| format!("reads back: {e:?}"))?;
                    from_document::<T>(&again).map_err(|e| format!("converts: {e:?}"))
                },
                |value: &T| node::to_yaml(value).map_err(|e| format!("does not write: {e:?}")),
                &value,
            );
        }
        Err(errors) => {
            assert!(!errors.is_empty());
            // An upper bound on the CLI's lines (`\r\n` counts twice here).
            let lines = document.source().split(['\r', '\n']).count();
            for error in &errors {
                assert!(!error.message.is_empty(), "{error:?}");
                if let Some(span) = &error.span {
                    assert!(span.line >= 1 && span.line <= lines + 1, "{error:?}");
                    assert!(
                        span.column >= 1 && span.end_column >= span.column,
                        "{error:?}"
                    );
                }
            }
        }
    }
}

/// The largest input [`semantic`] reads: a rule file of a few kilobytes is
/// what an author writes, and a bigger one only slows each run.
pub const SEMANTIC_MAX_INPUT: usize = 16 * 1024;

/// The rule file [`semantic`] writes its input to.
pub const SEMANTIC_RULE: &str = "/ws/objects/rules/fuzz.yaml";

/// The built-in platforms (`opentide_schema::platforms::PLATFORMS`), each
/// enabled without a tenant in the template workspace: the dry run compiles
/// every block a rule has for them.
pub fn semantic_platforms() -> impl Iterator<Item = &'static str> {
    opentide_schema::platforms::PLATFORMS
        .iter()
        .map(|platform| platform.id)
}

/// The template workspace in memory, `rule` its one rule file.
pub fn semantic_workspace(rule: &[u8]) -> Option<opentide_workspace::Workspace> {
    semantic_workspace_in(rule, None)
}

/// The workspace of [`semantic_workspace`] with `config`'s files written
/// under `.opentide/configurations/` (a platform it has no file for stays
/// enabled without a tenant).
pub fn semantic_workspace_in(
    rule: &[u8],
    config: Option<&crate::generate::config::Config>,
) -> Option<opentide_workspace::Workspace> {
    use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
    use std::path::PathBuf;
    use std::sync::Arc;
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    for platform in semantic_platforms() {
        let own = format!("platforms/{platform}.toml");
        if config.is_some_and(|config| config.text(&own).is_some()) {
            continue;
        }
        fs.write(
            format!("/ws/.opentide/configurations/platforms/{platform}.toml"),
            "[platform]\nenabled = true\n",
        );
    }
    for file in config.iter().flat_map(|config| &config.files) {
        fs.write(
            format!("/ws/.opentide/configurations/{}", file.path),
            file.text.as_str(),
        );
    }
    fs.write(SEMANTIC_RULE, rule);
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .ok()
}

/// What [`semantic_run`] found: the workspace's validation and the dry run.
pub struct SemanticRun {
    /// `opentide validate`: every default check, the compile and the queries.
    pub validation: opentide_workspace::validate::Validation,
    /// `opentide deploy --dry-run --all --strategy PREVIEW,RELEASE`.
    pub dry_run: opentide_compile::dry_run::Outcome,
}

/// Runs `opentide validate` (the default checks, with the compile check and
/// the query engines, as the command line does) and the dry run of every
/// rule for both run strategies, over the template workspace whose rule file
/// is `data`; `None` for an input over [`SEMANTIC_MAX_INPUT`] or a
/// workspace that does not open.
#[expect(
    clippy::expect_used,
    reason = "the template's configuration is fixed: a failure to read it is the harness's bug"
)]
pub fn semantic_run(data: &[u8]) -> Option<SemanticRun> {
    let (validation, dry_run) = semantic_run_in(data, None)?;
    // The template's configuration is fixed, not fuzzed: a failure to read it
    // is the harness's bug, so it panics rather than skip every input.
    Some(SemanticRun {
        validation,
        dry_run: dry_run.expect("the template workspace's configuration reads"),
    })
}

/// [`semantic_run`] over the workspace `config` writes (`None`: the
/// template's own). A generated configuration can be one the dry run cannot
/// read (one field of it is wrong): the validation still ran, and the dry
/// run is `None`.
pub fn semantic_run_in(
    data: &[u8],
    config: Option<&crate::generate::config::Config>,
) -> Option<(
    opentide_workspace::validate::Validation,
    Option<opentide_compile::dry_run::Outcome>,
)> {
    use opentide_compile::dry_run::{self, Request};
    use opentide_compile::plan::Scope;
    use opentide_compile::validate::Compilers;
    use opentide_schema::vocab::Vocabularies;
    use opentide_workspace::validate::Options as ValidateOptions;
    use std::path::PathBuf;

    static VOCABULARIES: std::sync::OnceLock<Vocabularies> = std::sync::OnceLock::new();
    if data.len() > SEMANTIC_MAX_INPUT {
        return None;
    }
    // The values the dry run copies out of a rule (#1927).
    if let Ok(document) = opentide_schema::node::load_bytes(data)
        && let Some(root) = document.root_node()
    {
        let _ = opentide_core::json::Json::from_node(root).to_compact();
    }
    let workspace = semantic_workspace_in(data, config)?;
    let validation = workspace.validate(&ValidateOptions {
        query_check: Some(&opentide_analysis::queries::EngineQueries),
        compile_check: Some(&Compilers),
        ..ValidateOptions::default()
    });
    let Ok(owned) = opentide_compile::Owned::new(
        VOCABULARIES.get_or_init(Vocabularies::bundled),
        &workspace.configuration().resolved,
    ) else {
        return Some((validation, None));
    };
    let request = Request {
        strategies: vec!["PREVIEW".to_owned(), "RELEASE".to_owned()],
        all: true,
        cwd: PathBuf::from("/ws"),
        ..Request::default()
    };
    let changed =
        |_: &std::path::Path, _: &str| -> Result<(Scope, Option<String>), dry_run::ScopeError> {
            Err("no git here".to_owned().into())
        };
    // Every variable a tenant names is set: nothing stops before the compile.
    let dry_run = dry_run::run(&workspace, &owned, &request, &changed, &|_| true);
    Some((validation, Some(dry_run)))
}

/// The semantic layer (#1946): a rule file from arbitrary bytes in a template
/// workspace that enables every built-in platform, through `validate` (the
/// models, the platform checks, the compile check, the queries) and the dry
/// run's compile of each platform block, `Json::from_node` on the way. A
/// panic is the failure, and so is a dry run that ends in an exit code the
/// command does not have or a validation issue without a code.
pub fn semantic(data: &[u8]) {
    let Some((validation, dry_run)) = semantic_run_in(data, None) else {
        return;
    };
    semantic_check(data, &validation, dry_run.as_ref(), true);
}

/// What a `validate` and a dry run of the rule file `data` must hold (#2774):
/// every issue has a code and a line inside the file, the dry run ends in an
/// exit code the command has, its payload is JSON that reads back, and the
/// values of a Splunk lookback are right (`semantic_values`; `exact` when the
/// workspace's settings are the template's, which a drawn configuration may not be).
pub fn semantic_check(
    data: &[u8],
    validation: &opentide_workspace::validate::Validation,
    dry_run: Option<&opentide_compile::dry_run::Outcome>,
    exact: bool,
) {
    use opentide_core::json::Json;
    // An upper bound on the file's lines (`\r\n` counts twice here).
    let lines = data.split(|b| matches!(b, b'\r' | b'\n')).count() + 1;
    let rule = std::path::Path::new(SEMANTIC_RULE);
    for issue in validation
        .report
        .issues
        .iter()
        .chain(&validation.report.warnings)
    {
        assert!(!issue.code.is_empty(), "{issue:?}");
        if issue.file_path.as_deref() == Some(rule) {
            assert!(
                issue.line.is_none_or(|line| line >= 1 && line <= lines)
                    && issue.yaml_line.is_none_or(|line| line < lines),
                "{issue:?}: outside the {lines} lines of the rule"
            );
        }
    }
    let Some(outcome) = dry_run else {
        return;
    };
    assert!(
        matches!(outcome.exit_code, 0..=2),
        "exit {}",
        outcome.exit_code
    );
    let payload = Json::Object(outcome.payload.clone()).to_compact();
    assert!(
        Json::parse(&payload).is_ok(),
        "the dry run's payload is not JSON: {payload}"
    );
    semantic_values(data, validation, outcome, exact);
}

/// The value oracle (#2991) on the dry run's Splunk payload: a rule's
/// `lookback` becomes `dispatch.earliest_time` `-<N>m@m`, and a wrong `N`
/// is no crash (#1928 wrapped one into `--4046744073709553152m@m` in a
/// release build). So, for a rule whose Splunk block has a `lookback` and
/// no `earliest` of its own:
/// - the time is never negative: no `--`, and an `N` that reads as an `i64`
///   of at least 0;
/// - with `exact` (the template's settings: no skew, no offset), a lookback
///   `validate` accepts compiles to the minutes it names, computed here in
///   `u128` from the digits and the unit, and one past `i64` is refused.
///
/// An `earliest` the rule writes is copied as it is (`-24h@h` is Splunk's own
/// syntax), so it is not held to this.
fn semantic_values(
    data: &[u8],
    validation: &opentide_workspace::validate::Validation,
    outcome: &opentide_compile::dry_run::Outcome,
    exact: bool,
) {
    use opentide_core::json::Json;
    let Ok(document) = opentide_schema::node::load_bytes(data) else {
        return;
    };
    let Some(root) = document.root_node() else {
        return;
    };
    let rule = Json::from_node(root);
    let Some(timerange) = ["configurations", "splunk", "scheduling", "timerange"]
        .iter()
        .try_fold(&rule, |at, key| at.get(key))
    else {
        return;
    };
    let Some(lookback) = timerange.get("lookback").and_then(Json::as_str) else {
        return;
    };
    if timerange.get("earliest").is_some_and(Json::is_filled) {
        return;
    }
    let mut times = Vec::new();
    if let Some(Json::Object(payloads)) = outcome.payload.get("payloads")
        && let Some(splunk) = payloads.get("splunk")
    {
        earliest_times(splunk, &mut times);
    }
    for time in &times {
        assert!(
            !time.starts_with("--"),
            "the lookback {lookback:?} wrote the earliest time {time:?}"
        );
        if let Some(minutes) = time.strip_prefix('-').and_then(|t| t.strip_suffix("m@m")) {
            assert!(
                minutes.parse::<i64>().is_ok_and(|minutes| minutes >= 0),
                "the lookback {lookback:?} wrote the earliest time {time:?}"
            );
        }
    }
    if !exact {
        return;
    }
    let rejected = validation.report.issues.iter().any(|issue| {
        issue.file_path.as_deref() == Some(std::path::Path::new(SEMANTIC_RULE))
            && issue.field_path.last().is_some_and(|key| key == "lookback")
            && issue.field_path.iter().any(|key| key == "splunk")
    });
    let Some(expected) = lookback_minutes(lookback) else {
        return;
    };
    if rejected {
        return;
    }
    // Accepted: it is at most `i64::MAX` minutes, and the time says so.
    assert!(
        i64::try_from(expected).is_ok(),
        "validate accepted the lookback {lookback:?}, whose {expected} minutes are past i64"
    );
    let want = format!("-{expected}m@m");
    for time in &times {
        assert_eq!(
            time, &want,
            "the lookback {lookback:?} is {expected} minutes"
        );
    }
}

/// Every `dispatch.earliest_time` string under `json`.
fn earliest_times(json: &opentide_core::json::Json, into: &mut Vec<String>) {
    use opentide_core::json::Json;
    match json {
        Json::Object(object) => {
            for (key, value) in object {
                match (key.as_str(), value.as_str()) {
                    ("dispatch.earliest_time", Some(time)) => into.push(time.to_owned()),
                    _ => earliest_times(value, into),
                }
            }
        }
        Json::Array(items) => items.iter().for_each(|item| earliest_times(item, into)),
        _ => {}
    }
}

/// The minutes of a Splunk lookback written as digits and one unit (`m`,
/// `h`, `d`), by the oracle's own arithmetic; `None` for any other shape.
fn lookback_minutes(lookback: &str) -> Option<u128> {
    let text = lookback.trim();
    let (digits, unit) = text.split_at(text.len().checked_sub(1)?);
    let per: u128 = match unit {
        "m" => 1,
        "h" => 60,
        "d" => 1440,
        _ => return None,
    };
    if digits.is_empty() || digits.len() > 30 || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    digits.parse::<u128>().ok()?.checked_mul(per)
}
