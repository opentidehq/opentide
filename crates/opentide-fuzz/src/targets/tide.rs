//! Tide: object files and the workspaces around them: the editor requests on
//! a Tide YAML file, the YAML node tree and its models (UC-1.2), the
//! configuration TOML, and the semantic layer a rule file goes through (#1946).

pub mod state_rewriters;

use arbitrary::Unstructured;
use opentide_analysis::LanguageId;

pub mod inflight;
pub mod objects;
pub mod splunk_macros;
pub mod sysdig_falco;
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
    Target {
        name: "sysdig_falco",
        format: 1,
        run: sysdig_falco::run,
    },
    Target {
        name: "splunk_macros",
        format: 1,
        run: splunk_macros::run,
    },
    Target {
        name: "inflight",
        format: 1,
        run: inflight::run,
    },
];

fn tide(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    exercise(LanguageId::TideYaml, &document_from(u));
    Ok(())
}

/// The object file `tide` asks about: raw, the text up to the first invalid
/// byte; generated, an object drawn from the rest.
fn document_from(u: &mut Unstructured<'_>) -> String {
    match objects::mode(u) {
        objects::Mode::Raw => text(u).to_owned(),
        objects::Mode::Generated => objects::objects_from(u).text,
    }
}

/// The object file a saved input of `tide` is, read as the target reads it:
/// what a known seed of `tide` is answered for (`crate::expected`).
#[must_use]
pub fn document(bytes: &[u8]) -> String {
    document_from(&mut Unstructured::new(bytes))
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
        objects::Mode::Raw => {
            semantic(rest(u));
        }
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
///
/// Returns how many findings the engine placed in the buffer (`0` for an input it
/// does not read).
pub fn configuration(data: &[u8]) -> usize {
    use opentide_analysis::ConfigIssue;

    let Some((&pick, rest)) = data.split_first() else {
        return 0;
    };
    let mut parts = rest.split(|b| *b == 0);
    let Some(Ok(text)) = parts.next().map(std::str::from_utf8) else {
        return 0;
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
        let severity = severity_of(path);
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
    let file = configuration_file(pick);
    let path = format!("/w/{}{file}", opentide_analysis::CONFIGURATIONS_DIRECTORY);
    let diagnostics = opentide_analysis::place_configuration_issues(text, issues);
    let lines = u32::try_from(crate::oracles::lsp_lines(text).len()).unwrap_or(u32::MAX);
    for d in &diagnostics {
        assert!(d.range.start.line < lines.max(1), "{d:?}");
        assert!(d.range.end.line < lines.max(1), "{d:?}");
        assert!(
            (d.range.start.line, d.range.start.character)
                <= (d.range.end.line, d.range.end.character),
            "{d:?}"
        );
    }
    for offset in probe_offsets(text) {
        let _ = opentide_analysis::configuration_hover(schemas, &path, text, offset);
        let _ = opentide_analysis::configuration_completions(schemas, &path, text, offset);
    }
    diagnostics.len()
}

/// Where hover and completion are asked: the start, a third, a half and the end of the buffer,
/// each moved back onto a character.
fn probe_offsets(text: &str) -> [usize; 4] {
    [0, text.len() / 3, text.len() / 2, text.len()].map(|at| text.floor_char_boundary(at))
}

/// The severity a finding's field path gives it: by its length, around the four.
fn severity_of(path: &str) -> opentide_analysis::Severity {
    use opentide_analysis::Severity;
    match path.len() % 4 {
        0 => Severity::Error,
        1 => Severity::Warning,
        2 => Severity::Information,
        _ => Severity::Hint,
    }
}

/// The configuration file the byte picks, wrapping round the files there are.
fn configuration_file(pick: u8) -> &'static str {
    CONFIGURATION_FILES[usize::from(pick) % CONFIGURATION_FILES.len()]
}

/// A Tide object from arbitrary bytes (`from_node`, UC-1.2): read them as the
/// oracle reads an object file, convert the tree into every model (the
/// samples, and the object models of UC-1.3: both rule revisions with their
/// platform blocks (UC-1.4), the threat vector and the detection objective), and check what comes out. An error's span lies in the document; a value that
/// converts is written back ([`opentide_schema::node::to_yaml`]) and reads
/// back equal. Returns how many of the seven models the document converted into (`0` for bytes
/// that are no document).
pub fn from_node(data: &[u8]) -> usize {
    use opentide_schema::node;
    use opentide_schema::objects::{
        ObjectiveV1_0, ObjectiveV1_1, RuleV1_0, RuleV1_1, ThreatVectorV1_0,
    };
    use opentide_schema::sample::{SampleV1_0, SampleV1_1};
    let Ok(document) = node::load_bytes(data) else {
        return 0;
    };
    [
        convert::<SampleV1_0>(&document),
        convert::<SampleV1_1>(&document),
        convert::<RuleV1_0>(&document),
        convert::<RuleV1_1>(&document),
        convert::<ThreatVectorV1_0>(&document),
        convert::<ObjectiveV1_0>(&document),
        convert::<ObjectiveV1_1>(&document),
    ]
    .into_iter()
    .filter(|converted| *converted)
    .count()
}

/// Converts `document` into a `T` and checks the answer; whether it converted.
fn convert<T>(document: &opentide_schema::node::Document) -> bool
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
            true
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
            false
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
        drift_policy: None,
        ..ValidateOptions::default()
    });
    // Past a key no model names, or most mutated configurations would plan nothing.
    let Ok(owned) = opentide_compile::Owned::lenient(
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
///
/// Returns whether it ran: `false` for an input over [`SEMANTIC_MAX_INPUT`] or a workspace
/// that does not open.
pub fn semantic(data: &[u8]) -> bool {
    let Some((validation, dry_run)) = semantic_run_in(data, None) else {
        return false;
    };
    semantic_check(data, &validation, dry_run.as_ref(), true);
    true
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
///   of a rule `validate` accepts (no issue at all) compiles to the minutes it names, computed here in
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
    // Only a rule `validate` accepted as a whole: one it refuses for another reason
    // (a mangled uuid) never reaches the Splunk block, so no issue names the lookback.
    let rejected = !validation.report.issues.is_empty();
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
/// `h`, `d`), by this check's own arithmetic; `None` for any other shape.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::Draw;
    use crate::generate::objects::{self as drawn, ObjectKind};
    use opentide_schema::node;
    use opentide_schema::objects::{RuleV1_0, RuleV1_1};

    /// Deterministic bytes, as the generator tests draw them.
    fn bytes(seed: u64, len: usize) -> Vec<u8> {
        let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        (0..len)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                u8::try_from((state >> 24) & 0xff).unwrap_or(0)
            })
            .collect()
    }

    /// A generated rule of `kind`, valid by construction.
    fn valid_rule(kind: ObjectKind, seed: u64) -> String {
        let data = bytes(seed, 600);
        let mut u = Unstructured::new(&data);
        let mut draw = Draw::new(&mut u);
        let value = drawn::valid(&mut draw, kind);
        drawn::finish_without_fault(&mut draw, kind, value).text
    }

    fn target(name: &str) -> &'static Target {
        TARGETS
            .iter()
            .find(|target| target.name == name)
            .unwrap_or_else(|| panic!("no target {name}"))
    }

    /// How many of `data`'s bytes the target `name` read.
    fn read_by(name: &str, data: &[u8]) -> usize {
        let mut u = Unstructured::new(data);
        assert!(target(name).call(&mut u).is_ok(), "{name}");
        data.len() - u.len()
    }

    #[test]
    fn each_target_reads_its_input_and_the_raw_ones_read_it_all() {
        let data = bytes(7, 64);
        // `tide`, `from_node` and `semantic` take the mode byte first; `config` takes all.
        assert!(read_by("tide", &data) >= 1);
        assert!(read_by("from_node", &data) >= 1);
        assert!(read_by("semantic", &data) >= 1);
        assert_eq!(read_by("config", &data), 64);
        // The raw mode reads the rest of the input as the text.
        let mut raw = vec![0u8];
        raw.extend_from_slice(b"name: a\n");
        for name in ["tide", "from_node", "semantic"] {
            assert!(read_by(name, &raw) >= 1, "{name}");
        }
    }

    #[test]
    fn a_configuration_input_places_its_findings() {
        // The file byte, the buffer, then one field path a finding each.
        let input = b"\0name = 1\n\0a.b\0c";
        assert_eq!(configuration(input), 2);
        // A path `!` is skipped, an empty buffer's findings are still placed.
        assert_eq!(configuration(b"\0\0!\0a"), 1);
        // Nothing to read: no file byte, a buffer that is not text.
        assert_eq!(configuration(b""), 0);
        assert_eq!(configuration(b"\0\xff\xfe\0a"), 0);
        assert_eq!(configuration(b"\0name = 1\n"), 0);
    }

    #[test]
    fn a_rule_converts_and_a_document_that_lacks_its_fields_does_not() {
        let rule = valid_rule(ObjectKind::RuleV1_1, 11);
        let document = node::load(&rule).expect("a generated rule is YAML");
        assert!(convert::<RuleV1_1>(&document), "{rule}");
        assert!(convert::<RuleV1_0>(&document), "{rule}");
        // A rule that lacks its fields, and a document that is no mapping, do not convert: the
        // errors are checked and none is a conversion.
        let bare = node::load("name: a\n").expect("YAML");
        assert!(!convert::<RuleV1_1>(&bare));
        let list = node::load("- a\n- b\n").expect("YAML");
        assert!(!convert::<RuleV1_1>(&list));
    }

    #[test]
    fn the_semantic_workspace_holds_the_rule_and_a_workspace_that_does_not_open_is_none() {
        let workspace = semantic_workspace(b"name: a\n").expect("the template opens");
        let _ = workspace;
        assert!(semantic_workspace_in(b"name: a\n", None).is_some());
    }

    #[test]
    fn semantic_says_whether_it_ran() {
        assert!(semantic(valid_rule(ObjectKind::RuleV1_1, 5).as_bytes()));
        assert!(semantic(b"not a rule"));
        assert!(!semantic(&vec![b'a'; SEMANTIC_MAX_INPUT + 1]));
        assert!(semantic(&vec![b'a'; SEMANTIC_MAX_INPUT]));
    }

    /// A rule file `validate` refuses, its validation and its dry run, for a test to bend.
    fn refused() -> (Vec<u8>, SemanticRun) {
        let data = b"a: 1\n".to_vec();
        let run = semantic_run(&data).expect("a small file runs");
        assert!(!run.validation.report.issues.is_empty());
        (data, run)
    }

    fn rule_issue(run: &SemanticRun) -> opentide_workspace::diagnostic::Diagnostic {
        let mut issue = run.validation.report.issues[0].clone();
        issue.file_path = Some(std::path::PathBuf::from(SEMANTIC_RULE));
        issue.line = None;
        issue.yaml_line = None;
        issue
    }

    fn checked(data: &[u8], run: &SemanticRun, issue: opentide_workspace::diagnostic::Diagnostic) {
        let mut validation = run.validation.clone();
        validation.report.issues = vec![issue];
        validation.report.warnings.clear();
        semantic_check(data, &validation, None, false);
    }

    #[test]
    fn a_finding_inside_the_rule_passes_the_check() {
        let (data, run) = refused();
        semantic_check(&data, &run.validation, Some(&run.dry_run), true);
        // `a: 1\n` is two lines by the check's upper bound, plus one: a finding on line 3
        // (1-based) and a yaml line 2 (from 0) are the last it allows.
        let mut last = rule_issue(&run);
        last.line = Some(3);
        last.yaml_line = Some(2);
        checked(&data, &run, last);
        let mut first = rule_issue(&run);
        first.line = Some(1);
        first.yaml_line = Some(0);
        checked(&data, &run, first);
        // A finding in another file is not held to the rule's lines.
        let mut elsewhere = rule_issue(&run);
        elsewhere.file_path = Some(std::path::PathBuf::from("/ws/elsewhere.yaml"));
        elsewhere.line = Some(99);
        checked(&data, &run, elsewhere);
        // A warning is held to its code too, as an error is.
        let mut validation = run.validation.clone();
        validation.report.warnings = vec![rule_issue(&run)];
        semantic_check(&data, &validation, None, false);
    }

    #[test]
    #[should_panic(expected = "outside the 3 lines of the rule")]
    fn a_finding_past_the_last_line_fails_the_check() {
        let (data, run) = refused();
        let mut issue = rule_issue(&run);
        issue.line = Some(4);
        checked(&data, &run, issue);
    }

    #[test]
    #[should_panic(expected = "outside the 3 lines of the rule")]
    fn a_finding_on_line_zero_fails_the_check() {
        let (data, run) = refused();
        let mut issue = rule_issue(&run);
        issue.line = Some(0);
        checked(&data, &run, issue);
    }

    #[test]
    #[should_panic(expected = "outside the 3 lines of the rule")]
    fn a_yaml_line_past_the_file_fails_the_check() {
        let (data, run) = refused();
        let mut issue = rule_issue(&run);
        issue.yaml_line = Some(3);
        checked(&data, &run, issue);
    }

    #[test]
    #[should_panic(expected = "code: \"\"")]
    fn a_finding_without_a_code_fails_the_check() {
        let (data, run) = refused();
        let mut issue = rule_issue(&run);
        issue.code = String::new();
        checked(&data, &run, issue);
    }

    #[test]
    #[should_panic(expected = "exit 3")]
    fn a_dry_run_with_an_exit_code_the_command_lacks_fails_the_check() {
        let (data, run) = refused();
        let mut outcome = run.dry_run.clone();
        outcome.exit_code = 3;
        semantic_check(&data, &run.validation, Some(&outcome), true);
    }

    #[test]
    fn the_schemas_are_the_engines_own_and_answer_hover_and_completion() {
        let path = format!(
            "/w/{}global.toml",
            opentide_analysis::CONFIGURATIONS_DIRECTORY
        );
        let schemas = schemas();
        let completions = opentide_analysis::configuration_completions(schemas, &path, "", 0);
        assert!(
            !completions.is_empty(),
            "no key is offered in an empty global.toml"
        );
        // The same read once: the schemas are parsed one time.
        assert!(std::ptr::eq(schemas, super::schemas()));
    }

    #[test]
    fn a_finding_gets_a_severity_by_the_length_of_its_path() {
        use opentide_analysis::Severity;
        let by_length: Vec<Severity> = ["", "a", "ab", "abc", "abcd", "abcde", "abcdef", "abcdefg"]
            .into_iter()
            .map(severity_of)
            .collect();
        let cycle = [
            Severity::Error,
            Severity::Warning,
            Severity::Information,
            Severity::Hint,
        ];
        let want: Vec<Severity> = (0..8).map(|n| cycle[n % 4]).collect();
        assert_eq!(by_length, want);
    }

    #[test]
    fn a_byte_picks_a_configuration_file_and_wraps_round_the_files() {
        let n = CONFIGURATION_FILES.len();
        assert_eq!(configuration_file(0), CONFIGURATION_FILES[0]);
        assert_eq!(configuration_file(3), CONFIGURATION_FILES[3]);
        assert_eq!(
            configuration_file(u8::try_from(n).unwrap()),
            CONFIGURATION_FILES[0]
        );
        assert_eq!(
            configuration_file(u8::try_from(n + 2).unwrap()),
            CONFIGURATION_FILES[2]
        );
        assert_eq!(configuration_file(255), CONFIGURATION_FILES[255 % n]);
    }

    /// The rule of the seed with its first `query:` made `query`.
    fn with_query(seed: u64, query: &str) -> Vec<u8> {
        let rule = valid_rule(ObjectKind::RuleV1_1, seed);
        let (head, tail) = rule
            .split_once("      query: ")
            .expect("the rule has a query");
        let after = tail.split_once('\n').map_or("", |(_, after)| after);
        format!("{head}      query: {query}\n{after}").into_bytes()
    }

    #[test]
    fn the_validation_runs_the_query_engines_and_the_compile_check() {
        // Seed 4's rule has a KQL block, 454's a block that compiles to nothing.
        let kql = semantic_run(&with_query(4, "\"T | where (\"")).expect("runs");
        let codes: Vec<&str> = kql
            .validation
            .report
            .issues
            .iter()
            .map(|i| i.code.as_str())
            .collect();
        assert!(codes.contains(&"kql_parse_error"), "{codes:?}");
        let empty = semantic_run(&with_query(454, "\"T | where (\"")).expect("runs");
        let codes: Vec<&str> = empty
            .validation
            .report
            .issues
            .iter()
            .map(|i| i.code.as_str())
            .collect();
        assert!(codes.contains(&"compile_empty_block"), "{codes:?}");
    }

    #[test]
    fn the_workspace_holds_the_rule_and_the_dry_run_compiles_it_for_both_strategies() {
        let rule = valid_rule(ObjectKind::RuleV1_1, 5);
        let workspace = semantic_workspace(rule.as_bytes()).expect("the template opens");
        assert_eq!(
            workspace
                .index()
                .objects
                .get("rule")
                .map(|rules| rules.len()),
            Some(1)
        );
        let run = semantic_run(rule.as_bytes()).expect("runs");
        assert_eq!(run.dry_run.exit_code, 0);
        let strategies = run
            .dry_run
            .payload
            .get("strategies")
            .expect("the payload names its strategies");
        assert_eq!(
            format!("{strategies:?}"),
            r#"Array([Str("PREVIEW"), Str("RELEASE")])"#
        );
        // Paths are shown from the working directory, which is the workspace.
        let unreadable = semantic_run(b"\xff\xfe: x").expect("runs");
        assert_eq!(
            unreadable
                .dry_run
                .payload
                .get("message")
                .and_then(|m| m.as_str()),
            Some(
                "objects/rules/fuzz.yaml: the file is not UTF-8 text (byte 0xff at offset 0); save it as UTF-8"
            )
        );
        let nameless = semantic_run(b"name: x\n").expect("runs");
        assert_eq!(
            nameless
                .dry_run
                .payload
                .get("message")
                .and_then(|m| m.as_str())
                .map(crate::slashes)
                .as_deref(),
            Some("/ws/objects/rules/fuzz.yaml: rule has no uuid")
        );
        // The files the dry run could not read are named from the working directory too.
        assert_eq!(
            nameless.dry_run.payload.get("warnings").map(|w| format!("{w:?}")),
            Some(
                r#"Array([Str("1 object file could not be read: objects/rules/fuzz.yaml; opentide validate shows where")])"#
                    .to_owned()
            )
        );
        let payloads = run.dry_run.payload.get("payloads").expect("payloads");
        assert!(format!("{payloads:?}").len() > 40, "{payloads:?}");
    }

    #[test]
    fn hover_and_completion_are_asked_at_the_start_a_third_a_half_and_the_end() {
        assert_eq!(probe_offsets(""), [0, 0, 0, 0]);
        assert_eq!(probe_offsets("abcdefghijkl"), [0, 4, 6, 12]);
        assert_eq!(probe_offsets("abcdefg"), [0, 2, 3, 7]);
        // Never inside a character: a third of 8 bytes is 2 and a half is 4, both in the middle
        // of an `é`, so each moves back to the start of it.
        assert_eq!(probe_offsets("aéééa"), [0, 1, 3, 8]);
        assert_eq!(probe_offsets("日日日"), [0, 3, 3, 9]);
    }

    #[test]
    fn a_document_is_converted_into_the_models_it_fits() {
        // Seed 11's rule converts into both rule revisions and nothing else.
        let rule = valid_rule(ObjectKind::RuleV1_1, 11);
        assert_eq!(from_node(rule.as_bytes()), 2);
        assert_eq!(from_node(b"\xff\xfe"), 0);
        assert_eq!(from_node(b"- a\n- b\n"), 0);
    }

    /// The Splunk rule with a `lookback`.
    const LOOKBACK: &[u8] =
        b"configurations:\n  splunk:\n    scheduling:\n      timerange:\n        lookback: 5m\n";

    /// The checks of `LOOKBACK` against a dry run whose Splunk payload holds `time`: whether
    /// they hold, with `exact` and with the validation clean.
    fn lookback_holds(time: &str, exact: bool) -> bool {
        let run = semantic_run(LOOKBACK).expect("runs");
        let mut validation = run.validation.clone();
        validation.report.issues.clear();
        let mut outcome = run.dry_run.clone();
        let payload = opentide_core::json::Json::parse(&format!(
            r#"{{"payloads":{{"splunk":{{"dispatch.earliest_time":"{time}"}}}}}}"#
        ))
        .expect("JSON");
        let opentide_core::json::Json::Object(payload) = payload else {
            panic!("an object");
        };
        outcome.payload = payload;
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            semantic_values(LOOKBACK, &validation, &outcome, exact);
        }))
        .is_ok()
    }

    #[test]
    fn a_splunk_lookback_must_become_the_minutes_it_names() {
        assert!(lookback_holds("-5m@m", true));
        // Wrong minutes and a doubled minus are refused when the settings are the template's...
        assert!(!lookback_holds("-6m@m", true));
        assert!(!lookback_holds("--5m@m", true));
        assert!(!lookback_holds("-9223372036854775808m@m", true));
        // ...and with settings of their own only the sign and the width are held.
        assert!(lookback_holds("-6m@m", false));
        assert!(!lookback_holds("--5m@m", false));
        assert!(!lookback_holds("-9223372036854775808m@m", false));
        // A time that is not a lookback's (`-24h@h` is Splunk's own syntax) is left alone.
        assert!(lookback_holds("-24h@h", false));
    }

    #[test]
    fn a_lookback_is_digits_and_one_unit_of_minutes_hours_or_days() {
        assert_eq!(lookback_minutes("5m"), Some(5));
        assert_eq!(lookback_minutes("2h"), Some(120));
        assert_eq!(lookback_minutes("3d"), Some(4320));
        assert_eq!(lookback_minutes("0m"), Some(0));
        assert_eq!(lookback_minutes("  7m \n"), Some(7));
        // Up to 30 digits, in `u128`: a 30-digit number of days still fits.
        let thirty = "9".repeat(30);
        assert_eq!(
            lookback_minutes(&format!("{thirty}d")),
            Some(999_999_999_999_999_999_999_999_999_999 * 1440)
        );
        assert_eq!(lookback_minutes(&format!("{}m", "1".repeat(31))), None);
        // No digits, no unit, another unit, a sign, a space or a letter among the digits.
        for bad in [
            "", "m", "5", "5x", "5s", "-5m", "+5m", "5 m", "1a2m", "1.5h", "٣m",
        ] {
            assert_eq!(lookback_minutes(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn the_earliest_times_are_found_at_any_depth_in_objects_and_lists() {
        use opentide_core::json::Json;
        let json = Json::parse(
            r#"{"dispatch.earliest_time":"-1m@m","a":{"b":[{"dispatch.earliest_time":"-2m@m"},
            [{"c":{"dispatch.earliest_time":"-3m@m"}}],"-9m@m",7],
            "dispatch.earliest_time":{"dispatch.earliest_time":"-4m@m"}}}"#,
        )
        .expect("JSON");
        let mut found = Vec::new();
        earliest_times(&json, &mut found);
        found.sort();
        assert_eq!(found, ["-1m@m", "-2m@m", "-3m@m", "-4m@m"]);
        let mut none = Vec::new();
        earliest_times(&Json::parse("5").expect("JSON"), &mut none);
        assert!(none.is_empty());
    }
}
