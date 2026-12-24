//! The drift policy: `.opentide/configurations/drift.toml`, contract
//! `drift.policy::1.0` (specifications `specs/drift.md`, *Directions*, *The
//! drift policy*): the direction in which a difference is resolved, set ahead
//! of the run by object kind, platform, tenant or field.
//!
//! - [`Policy::parse`] and [`Policy::load`] read and validate the file; every
//!   fault is `drift_policy_invalid` ([`CODE`]), decided on the file alone and
//!   placed at its line and column ([`Issue::span`]). A missing file is the
//!   default policy: `default = "report"`, no rules, `inflight_max_age` 14.
//! - [`Policy::load`] layers the file as the configuration folders are layered
//!   (the workspace's, then its parent instance's, which wins): a table merges
//!   key by key and an array (`policy`) replaces what was there; a layer without
//!   `policy` keeps the earlier array. Every check runs on each layer's file on
//!   its own, and a fault is reported at the file it is in ([`Issue::file`]).
//! - [`Policy::direction`] is the matcher: a pure function of a kind, a
//!   platform, a tenant and the difference's path. The most specific rule that
//!   matches wins: `fields`, then `tenant`, then `platform`, then `kind`
//!   alone, then `default`. `report` is no direction, so it is `None`.
//! - [`Policy::inflight_max_age`] is the days after which an inflight shard
//!   is stale.
//!
//! Paths and path patterns are [`super::path`]'s: a policy's `fields` are
//! patterns, and a rule's `fields` match a difference when one of them
//! *covers* its path. Nothing here reads a tenant or executes a fix.

use opentide_schema::platforms::PlatformId;
use std::fmt;
use std::io;
use std::ops::Range;
use std::path::{Path, PathBuf};

use opentide_schema::platforms;
use opentide_workspace::fs::FileSystem;
use toml::Spanned;
use toml::de::{DeTable, DeValue};

use super::path::{self, PatSeg, Segment};
use crate::splunk::kinds as splunk;
use crate::sysdig::kinds as sysdig;

/// The code of every fault in the policy.
pub const CODE: &str = "drift_policy_invalid";
/// The file's name, in each configuration folder.
pub const FILE_NAME: &str = "drift.toml";
/// The file, relative to the workspace.
pub const FILE: &str = ".opentide/configurations/drift.toml";
/// The kind of a deployed rule.
pub const RULE: &str = "rule";
/// The object kinds a policy can name: every kind drift compares (specifications
/// `specs/drift.md`, *The starting kinds*).
pub const KINDS: [&str; 5] = [
    RULE,
    sysdig::FALCO_DEFINITION,
    sysdig::POLICY_MEMBERSHIP,
    sysdig::POLICY_NAME,
    splunk::SEARCH_MACRO,
];

/// The one platform a kind other than `rule` has objects on: Sysdig's three,
/// Splunk's search macros. `None` for `rule`, on every platform.
#[must_use]
pub fn platform_of(kind: &str) -> Option<&'static str> {
    if sysdig::KINDS.contains(&kind) {
        Some(PlatformId::Sysdig.as_str())
    } else if splunk::KINDS.contains(&kind) {
        Some(PlatformId::Splunk.as_str())
    } else {
        None
    }
}
/// `inflight_max_age` when the file does not set it.
pub const DEFAULT_INFLIGHT_MAX_AGE: u64 = 14;

/// The values a `direction` or `default` takes.
const WORDS: &str = "report, tenant or repository";
/// The keys of the file's top level.
const TOP_KEYS: [&str; 3] = ["default", "inflight_max_age", "policy"];
/// The keys of a `[[policy]]` table.
const RULE_KEYS: [&str; 5] = ["kind", "platform", "tenant", "fields", "direction"];

/// How a finding is resolved: the truth is the repository (`tenant`: the
/// tenant is realigned with it) or the tenant (`repository`: the workspace is
/// updated to hold what the tenant holds). `report` is no direction and has
/// no value here: a matcher returns `None` for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
    /// The repository is right: deploy.
    Tenant,
    /// The tenant is right: write back.
    Repository,
}

impl Direction {
    /// The word the file, `--to` and `--json` use.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tenant => "tenant",
            Self::Repository => "repository",
        }
    }

    /// The direction `text` names: `tenant` or `repository`.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "tenant" => Some(Self::Tenant),
            "repository" => Some(Self::Repository),
            _ => None,
        }
    }

    /// Whether `kind` can be resolved in this direction (`sysdig_policy_name`
    /// only toward the repository: opentide never renames a policy).
    #[must_use]
    pub fn supported_by(self, kind: &str) -> bool {
        !(self == Self::Tenant && kind == sysdig::POLICY_NAME)
    }
}

/// What the file says a difference resolves to, `report` included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Choice {
    Report,
    Resolve(Direction),
}

impl Choice {
    fn parse(word: &str) -> Option<Self> {
        match word {
            "report" => Some(Self::Report),
            other => Direction::parse(other).map(Self::Resolve),
        }
    }

    fn direction(self) -> Option<Direction> {
        match self {
            Self::Report => None,
            Self::Resolve(direction) => Some(direction),
        }
    }
}

/// How narrow a rule is, lowest first; `default` is below all of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Specificity {
    Kind,
    Platform,
    Tenant,
    Fields,
}

/// One path pattern of a rule's `fields`, as segments.
type Pattern = Vec<PatSeg>;

/// One `[[policy]]` table.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rule {
    kind: String,
    platform: Option<String>,
    tenant: Option<String>,
    fields: Option<Vec<Pattern>>,
    direction: Choice,
}

impl Rule {
    /// The highest of the narrowing keys the rule sets.
    fn specificity(&self) -> Specificity {
        if self.fields.is_some() {
            Specificity::Fields
        } else if self.tenant.is_some() {
            Specificity::Tenant
        } else if self.platform.is_some() {
            Specificity::Platform
        } else {
            Specificity::Kind
        }
    }

    /// Whether the rule matches a difference. A rule with `fields` matches
    /// only a difference that has a path, one of the patterns covers.
    fn matches(&self, kind: &str, platform: &str, tenant: &str, path: Option<&[Segment]>) -> bool {
        self.kind == kind
            && self.platform.as_deref().is_none_or(|own| own == platform)
            && self.tenant.as_deref().is_none_or(|own| own == tenant)
            && self.fields.as_ref().is_none_or(|patterns| {
                path.is_some_and(|path| patterns.iter().any(|pattern| path::covers(pattern, path)))
            })
    }

    /// Whether the two rules have the same specificity and could match one
    /// difference (the specification's definition of an overlap).
    fn overlaps(&self, other: &Self) -> bool {
        self.kind == other.kind
            && self.specificity() == other.specificity()
            && unset_or_equal(self.platform.as_deref(), other.platform.as_deref())
            && unset_or_equal(self.tenant.as_deref(), other.tenant.as_deref())
            && match (&self.fields, &other.fields) {
                (Some(left), Some(right)) => left
                    .iter()
                    .any(|left| right.iter().any(|right| patterns_overlap(left, right))),
                _ => true,
            }
    }
}

/// Whether one of two optional names is unset, or they are equal.
fn unset_or_equal(left: Option<&str>, right: Option<&str>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => left == right,
        _ => true,
    }
}

/// Whether two pattern segments could match one segment of a path: a key
/// is compatible with an equal key or `*`, an index with an equal index or
/// `[]`, and a key never with an index.
fn segments_compatible(left: &PatSeg, right: &PatSeg) -> bool {
    match (left, right) {
        (PatSeg::Key(left), PatSeg::Key(right)) => left == right,
        (PatSeg::Key(_) | PatSeg::AnyKey, PatSeg::AnyKey) | (PatSeg::AnyKey, PatSeg::Key(_)) => {
            true
        }
        (PatSeg::Index(left), PatSeg::Index(right)) => left == right,
        (PatSeg::Index(_) | PatSeg::AnyIndex, PatSeg::AnyIndex)
        | (PatSeg::AnyIndex, PatSeg::Index(_)) => true,
        _ => false,
    }
}

/// Whether two patterns both cover some path: the shorter is, segment by
/// segment, compatible with a prefix of the longer (`items[]` and `items[0]`,
/// `a.*` and `a.b`, `queries` and `queries[0].query`).
fn patterns_overlap(left: &[PatSeg], right: &[PatSeg]) -> bool {
    left.iter()
        .zip(right)
        .all(|(left, right)| segments_compatible(left, right))
}

/// One fault of the file, as `drift_policy_invalid` reports it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Issue {
    /// What is wrong and where in the file, one sentence.
    pub message: String,
    /// The bytes of the file it points at: the key or the value at fault;
    /// `None` for a fault of the file as a whole (it cannot be read).
    pub span: Option<Range<usize>>,
    /// The file it is in, as [`Policy::load`] read it; `None` from
    /// [`Policy::parse`], which reads text.
    pub file: Option<PathBuf>,
}

impl Issue {
    fn new(message: impl Into<String>, span: Option<Range<usize>>) -> Self {
        Self {
            message: message.into(),
            span,
            file: None,
        }
    }
}

/// The policy does not read, or is ambiguous (`drift_policy_invalid`): every
/// fault found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invalid {
    /// The faults, in the order of the file; never empty.
    pub issues: Vec<Issue>,
}

impl Invalid {
    /// The code: [`CODE`].
    #[must_use]
    pub const fn code(&self) -> &'static str {
        CODE
    }
}

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let messages: Vec<&str> = self
            .issues
            .iter()
            .map(|issue| issue.message.as_str())
            .collect();
        write!(f, "{}", messages.join("; "))
    }
}

impl std::error::Error for Invalid {}

/// The drift policy: `default`, `inflight_max_age` and the `[[policy]]`
/// rules, validated. A value of this type is never ambiguous: no two of its
/// rules overlap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Policy {
    default: Choice,
    inflight_max_age: u64,
    rules: Vec<Rule>,
}

impl Default for Policy {
    /// What a workspace without a `drift.toml` has: `default = "report"`,
    /// no rules, `inflight_max_age = 14`.
    fn default() -> Self {
        Self {
            default: Choice::Report,
            inflight_max_age: DEFAULT_INFLIGHT_MAX_AGE,
            rules: Vec::new(),
        }
    }
}

/// What one file sets: each key it has, validated.
#[derive(Debug, Default)]
struct Layer {
    default: Option<Choice>,
    inflight_max_age: Option<u64>,
    rules: Option<Vec<Rule>>,
}

impl Policy {
    /// Reads the policy of the configuration `folders`, the workspace's first
    /// and its parent instance's after it (`Configuration::folders`): each
    /// folder's [`FILE_NAME`], layered as the configuration is, the later
    /// layer winning. Every check runs on each file on its own; the layers
    /// then merge. The default policy when no folder has the file.
    ///
    /// `plugins` are the identifiers of the plugin platforms, which a rule's
    /// `platform` may name beside the built-in ones.
    ///
    /// # Errors
    ///
    /// [`Invalid`] when a file cannot be read (a read error other than not
    /// found, text that is not UTF-8) or does not hold a valid policy; every
    /// fault of every file, each with its file.
    pub fn load(
        fs: &dyn FileSystem,
        folders: &[PathBuf],
        plugins: &[String],
    ) -> Result<Self, Invalid> {
        let mut issues = Vec::new();
        let mut layers = Vec::new();
        for folder in folders {
            let file = folder.join(FILE_NAME);
            let in_file = |mut issue: Issue| {
                issue.file = Some(file.clone());
                issue
            };
            let bytes = match fs.read(&file) {
                Ok(bytes) => bytes,
                Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
                Err(error) => {
                    issues.push(in_file(Issue::new(
                        format!("{FILE_NAME} cannot be read: {error}"),
                        None,
                    )));
                    continue;
                }
            };
            let Ok(text) = String::from_utf8(bytes) else {
                issues.push(in_file(Issue::new(
                    format!("{FILE_NAME} cannot be read: it is not UTF-8 text"),
                    None,
                )));
                continue;
            };
            match layer(&text, plugins) {
                Ok(layer) => layers.push(layer),
                Err(found) => issues.extend(found.into_iter().map(in_file)),
            }
        }
        if issues.is_empty() {
            Ok(Self::merged(&layers))
        } else {
            Err(Invalid { issues })
        }
    }

    /// [`Policy::load`] for the workspace at `root`: its own configuration
    /// folder alone ([`FILE`]).
    ///
    /// # Errors
    ///
    /// As [`Policy::load`].
    pub fn load_workspace(
        fs: &dyn FileSystem,
        root: &Path,
        plugins: &[String],
    ) -> Result<Self, Invalid> {
        let folder = root.join(FILE).parent().map(Path::to_path_buf);
        Self::load(fs, &folder.into_iter().collect::<Vec<_>>(), plugins)
    }

    /// Reads and validates the policy in `text`.
    ///
    /// # Errors
    ///
    /// [`Invalid`], with every fault found: TOML that does not parse, an
    /// unknown key, a value of the wrong type, a `direction` or `default`
    /// that is not `report`, `tenant` or `repository`, an `inflight_max_age`
    /// below 1, a rule without `kind` or `direction`, an unknown kind, a
    /// `platform` that is no platform, a kind on a platform that does not have
    /// it, a `fields` entry that is not a path pattern, a direction the kind
    /// does not support, and two rules that overlap.
    pub fn parse(text: &str, plugins: &[String]) -> Result<Self, Invalid> {
        match layer(text, plugins) {
            Ok(layer) => Ok(Self::merged(&[layer])),
            Err(issues) => Err(Invalid { issues }),
        }
    }

    /// The layers, earliest first: each key from the last layer that sets it,
    /// so a later layer replaces an earlier one, and a layer that sets no
    /// `policy` keeps the earlier array.
    fn merged(layers: &[Layer]) -> Self {
        Self {
            default: layers
                .iter()
                .rev()
                .find_map(|layer| layer.default)
                .unwrap_or(Choice::Report),
            inflight_max_age: layers
                .iter()
                .rev()
                .find_map(|layer| layer.inflight_max_age)
                .unwrap_or(DEFAULT_INFLIGHT_MAX_AGE),
            rules: layers
                .iter()
                .rev()
                .find_map(|layer| layer.rules.clone())
                .unwrap_or_default(),
        }
    }

    /// Days after which an inflight shard is stale (`inflight_max_age`): at
    /// least 1, 14 unless the file sets it. Up to `i64::MAX`: a caller that
    /// narrows it saturates.
    #[must_use]
    pub const fn inflight_max_age(&self) -> u64 {
        self.inflight_max_age
    }

    /// The direction a difference is resolved in, or `None` when it is only
    /// reported.
    ///
    /// *kind*, *platform* and *tenant* name the object; *path* is the
    /// difference's path, split ([`path::split`]), and `None` for a finding
    /// that carries no field (`missing`, `lingering`, `not_deployed`, a
    /// drifted object with no difference identified), which a rule with
    /// `fields` never matches. The most specific matching rule wins: `fields`,
    /// then `tenant`, then `platform`, then `kind` alone, then `default`. A
    /// rule of `report` wins as any other and yields `None`. A direction the
    /// kind does not support (a `default` of `tenant` for
    /// `sysdig_policy_name`) is `None` too: that kind's findings have no
    /// direction.
    #[must_use]
    pub fn direction(
        &self,
        kind: &str,
        platform: &str,
        tenant: &str,
        path: Option<&[Segment]>,
    ) -> Option<Direction> {
        let chosen = self
            .rules
            .iter()
            .filter(|rule| rule.matches(kind, platform, tenant, path))
            .max_by_key(|rule| rule.specificity())
            .map_or(self.default, |rule| rule.direction);
        chosen
            .direction()
            .filter(|direction| direction.supported_by(kind))
    }

    /// [`Policy::direction`] for a path as a finding prints it (`queries[0].query`,
    /// [`path::join`]'s text): `None` for no field. Text that is not a path
    /// is a path of no member the policy names, so only a rule without
    /// `fields` can match it.
    #[must_use]
    pub fn direction_of(
        &self,
        kind: &str,
        platform: &str,
        tenant: &str,
        path: Option<&str>,
    ) -> Option<Direction> {
        let segments = path.and_then(path::split);
        self.direction(kind, platform, tenant, segments.as_deref())
    }
}

// ---------------------------------------------------------------- reading

/// `names` as ``a, b or c``.
fn list(names: &[&str]) -> String {
    let quoted: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
    match quoted.split_last() {
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
        None => String::new(),
    }
}

/// What a TOML value is, for a message.
fn type_name(value: &DeValue<'_>) -> &'static str {
    match value {
        DeValue::String(_) => "string",
        DeValue::Integer(_) => "integer",
        DeValue::Float(_) => "float",
        DeValue::Boolean(_) => "boolean",
        DeValue::Datetime(_) => "datetime",
        DeValue::Array(_) => "array",
        DeValue::Table(_) => "table",
    }
}

/// The faults being found in one file.
#[derive(Default)]
struct Found(Vec<Issue>);

impl Found {
    fn at(&mut self, span: &Range<usize>, message: impl Into<String>) {
        self.0.push(Issue::new(message, Some(span.clone())));
    }
}

/// The word of `default` or `direction`, in a message named *what*.
fn choice(value: &Spanned<DeValue<'_>>, what: &str, found: &mut Found) -> Option<Choice> {
    match value.get_ref() {
        DeValue::String(word) => {
            let choice = Choice::parse(word);
            if choice.is_none() {
                found.at(
                    &value.span(),
                    format!("{what} must be {WORDS}, not \"{word}\""),
                );
            }
            choice
        }
        other => {
            found.at(
                &value.span(),
                format!("{what} must be {WORDS}, not {}", type_name(other)),
            );
            None
        }
    }
}

/// A non-empty string value of a rule's key.
fn text<'v>(
    number: usize,
    key: &str,
    value: &'v Spanned<DeValue<'_>>,
    found: &mut Found,
) -> Option<&'v str> {
    match value.get_ref() {
        DeValue::String(text) if !text.is_empty() => Some(text),
        DeValue::String(_) => {
            found.at(
                &value.span(),
                format!("policy {number}: `{key}` must not be empty"),
            );
            None
        }
        other => {
            found.at(
                &value.span(),
                format!(
                    "policy {number}: `{key}` must be a string, not {}",
                    type_name(other)
                ),
            );
            None
        }
    }
}

/// The whole number of days of `inflight_max_age`.
fn days(value: &Spanned<DeValue<'_>>, found: &mut Found) -> Option<u64> {
    match value.get_ref() {
        DeValue::Integer(number) => {
            let digits: String = number.as_str().chars().filter(|c| *c != '_').collect();
            match i64::from_str_radix(&digits, number.radix()) {
                Ok(days) if days >= 1 => Some(days.unsigned_abs()),
                Ok(days) => {
                    found.at(
                        &value.span(),
                        format!("`inflight_max_age` must be at least 1 day, not {days}"),
                    );
                    None
                }
                Err(_) => {
                    found.at(
                        &value.span(),
                        "`inflight_max_age` is out of range: a whole number of days up to \
                         9223372036854775807",
                    );
                    None
                }
            }
        }
        other => {
            found.at(
                &value.span(),
                format!(
                    "`inflight_max_age` must be a whole number of days, not {}",
                    type_name(other)
                ),
            );
            None
        }
    }
}

/// One file: what it sets, or every fault in it.
fn layer(text: &str, plugins: &[String]) -> Result<Layer, Vec<Issue>> {
    let document = DeTable::parse(text).map_err(|error| {
        vec![Issue::new(
            format!("{FILE_NAME} is not valid TOML: {}", error.message()),
            error.span(),
        )]
    })?;
    let mut found = Found::default();
    let mut layer = Layer::default();
    for (key, value) in document.get_ref() {
        match key.get_ref().as_ref() {
            "default" => layer.default = choice(value, "default", &mut found),
            "inflight_max_age" => layer.inflight_max_age = days(value, &mut found),
            "policy" => layer.rules = rules(value, text, plugins, &mut found),
            other => found.at(
                &key.span(),
                format!("unknown key `{other}`: expected {}", list(&TOP_KEYS)),
            ),
        }
    }
    if found.0.is_empty() {
        Ok(layer)
    } else {
        // In the order of the file: the table is read by key.
        found
            .0
            .sort_by_key(|issue| issue.span.as_ref().map(|span| span.start));
        Err(found.0)
    }
}

/// The `[[policy]]` tables: the rules, each checked and then each against the
/// others for overlap. `None` when a rule has a fault (it is in `found`).
fn rules(
    value: &Spanned<DeValue<'_>>,
    source: &str,
    plugins: &[String],
    found: &mut Found,
) -> Option<Vec<Rule>> {
    let DeValue::Array(tables) = value.get_ref() else {
        found.at(
            &value.span(),
            format!(
                "`policy` must be an array of tables (`[[policy]]`), not {}",
                type_name(value.get_ref())
            ),
        );
        return None;
    };
    let mut read: Vec<Option<(Rule, Range<usize>)>> = Vec::new();
    let mut starts: Vec<usize> = Vec::new();
    let line = |at: usize| {
        source
            .bytes()
            .take(at)
            .filter(|byte| *byte == b'\n')
            .count()
            + 1
    };
    for (index, table) in tables.iter().enumerate() {
        read.push(rule(index + 1, table, plugins, found).map(|rule| (rule, table.span())));
        starts.push(table.span().start);
    }
    for (left, first) in read.iter().enumerate() {
        for (right, second) in read.iter().enumerate().skip(left + 1) {
            if let (Some((first, _)), Some((second, span))) = (first, second)
                && first.overlaps(second)
            {
                found.at(
                    span,
                    format!(
                        "policy {} (line {}) and policy {} (line {}) overlap: both can match one \
                         difference of kind `{}` at the same specificity, so the direction is \
                         ambiguous",
                        left + 1,
                        line(starts[left]),
                        right + 1,
                        line(starts[right]),
                        first.kind
                    ),
                );
            }
        }
    }
    read.into_iter()
        .map(|rule| rule.map(|(rule, _)| rule))
        .collect()
}

/// One `[[policy]]` table: the rule, or `None` with its faults in `found`.
fn rule(
    number: usize,
    value: &Spanned<DeValue<'_>>,
    plugins: &[String],
    found: &mut Found,
) -> Option<Rule> {
    let DeValue::Table(table) = value.get_ref() else {
        found.at(
            &value.span(),
            format!(
                "policy {number} must be a table, not {}",
                type_name(value.get_ref())
            ),
        );
        return None;
    };
    let before = found.0.len();
    for (key, _) in table {
        if !RULE_KEYS.contains(&key.get_ref().as_ref()) {
            found.at(
                &key.span(),
                format!(
                    "policy {number}: unknown key `{}`: expected {}",
                    key.get_ref(),
                    list(&RULE_KEYS)
                ),
            );
        }
    }
    let member = |name: &str| table.iter().find(|(key, _)| key.get_ref() == name);
    let kind = match member("kind") {
        None => {
            found.at(
                &value.span(),
                format!("policy {number}: `kind` is required"),
            );
            None
        }
        Some((_, kind)) => text(number, "kind", kind, found).and_then(|name| {
            if KINDS.contains(&name) {
                Some(name.to_owned())
            } else {
                found.at(
                    &kind.span(),
                    format!(
                        "policy {number}: unknown kind `{name}`: expected {}",
                        list(&KINDS)
                    ),
                );
                None
            }
        }),
    };
    let platform = member("platform")
        .and_then(|(_, platform)| platform_name(number, platform, plugins, found));
    let tenant = member("tenant")
        .and_then(|(_, tenant)| text(number, "tenant", tenant, found))
        .map(str::to_owned);
    let fields = member("fields").and_then(|(_, fields)| patterns(number, fields, found));
    let direction = match member("direction") {
        None => {
            found.at(
                &value.span(),
                format!("policy {number}: `direction` is required"),
            );
            None
        }
        Some((_, direction)) => choice(direction, &format!("policy {number}: `direction`"), found),
    };
    if let Some(kind) = &kind {
        let own = |key: &str| member(key).map_or_else(|| value.span(), |(_, own)| own.span());
        kind_checks(
            number,
            kind,
            platform
                .as_deref()
                .map(|platform| (platform, own("platform"))),
            direction.map(|direction| (direction, own("direction"))),
            found,
        );
    }
    match (kind, direction) {
        (Some(kind), Some(direction)) if found.0.len() == before => Some(Rule {
            kind,
            platform,
            tenant,
            fields,
            direction,
        }),
        _ => None,
    }
}

/// The platform a rule names: a built-in one or one of `plugins`, in its own
/// case.
fn platform_name(
    number: usize,
    platform: &Spanned<DeValue<'_>>,
    plugins: &[String],
    found: &mut Found,
) -> Option<String> {
    let name = text(number, "platform", platform, found)?;
    if platforms::is_builtin(name) || plugins.iter().any(|plugin| plugin == name) {
        return Some(name.to_owned());
    }
    let mut known: Vec<&str> = platforms::ids();
    known.extend(plugins.iter().map(String::as_str));
    found.at(
        &platform.span(),
        format!(
            "policy {number}: unknown platform `{name}`: expected one of {}",
            list(&known)
        ),
    );
    None
}

/// What a kind allows of a rule: a Sysdig kind only on `sysdig`, a Splunk kind
/// only on `splunk`, and only the
/// directions it supports. *platform* and *direction* come with the span of
/// their value.
fn kind_checks(
    number: usize,
    kind: &str,
    platform: Option<(&str, Range<usize>)>,
    direction: Option<(Choice, Range<usize>)>,
    found: &mut Found,
) {
    if let Some((platform, span)) = platform
        && let Some(home) = platform_of(kind)
        && platform != home
    {
        let owner = if home == "sysdig" { "Sysdig" } else { "Splunk" };
        found.at(
            &span,
            format!(
                "policy {number}: kind `{kind}` is a {owner} kind: it has no objects on \
                 platform `{platform}`"
            ),
        );
    }
    if let Some((Choice::Resolve(direction), span)) = direction
        && !direction.supported_by(kind)
    {
        found.at(
            &span,
            format!(
                "policy {number}: kind `{kind}` supports only the direction `repository`, \
                 not `{}`",
                direction.as_str()
            ),
        );
    }
}

/// A rule's `fields`: path patterns.
fn patterns(
    number: usize,
    value: &Spanned<DeValue<'_>>,
    found: &mut Found,
) -> Option<Vec<Pattern>> {
    let DeValue::Array(entries) = value.get_ref() else {
        found.at(
            &value.span(),
            format!(
                "policy {number}: `fields` must be an array of path patterns, not {}",
                type_name(value.get_ref())
            ),
        );
        return None;
    };
    if entries.is_empty() {
        found.at(
            &value.span(),
            format!("policy {number}: `fields` must name at least one path pattern"),
        );
        return None;
    }
    let before = found.0.len();
    let mut read = Vec::new();
    for entry in entries {
        let DeValue::String(pattern) = entry.get_ref() else {
            found.at(
                &entry.span(),
                format!(
                    "policy {number}: `fields` holds {}, not a path pattern",
                    type_name(entry.get_ref())
                ),
            );
            continue;
        };
        if pattern.is_empty() {
            found.at(
                &entry.span(),
                format!(
                    "policy {number}: `fields` holds an empty pattern, which covers every \
                     path: name the path"
                ),
            );
            continue;
        }
        match path::parse_pattern(pattern) {
            Some(segments) => read.push(segments),
            None => found.at(
                &entry.span(),
                format!(
                    "policy {number}: `fields` holds \"{pattern}\", which is not a path pattern"
                ),
            ),
        }
    }
    (found.0.len() == before).then_some(read)
}

/// `validate`'s drift policy check ([`opentide_workspace::validate::DriftPolicyCheck`]):
/// [`Policy::load`], each of its faults as `drift_policy_invalid`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Check;

impl opentide_workspace::validate::DriftPolicyCheck for Check {
    fn check(
        &self,
        fs: &dyn FileSystem,
        folders: &[PathBuf],
        plugins: &[String],
    ) -> Vec<opentide_workspace::validate::DriftPolicyFault> {
        match Policy::load(fs, folders, plugins) {
            Ok(_) => Vec::new(),
            Err(invalid) => faults(invalid),
        }
    }

    fn check_text(
        &self,
        text: &str,
        plugins: &[String],
    ) -> Vec<opentide_workspace::validate::DriftPolicyFault> {
        match Policy::parse(text, plugins) {
            Ok(_) => Vec::new(),
            Err(invalid) => faults(invalid),
        }
    }
}

/// Each fault of *invalid* as `validate`'s fault.
fn faults(invalid: Invalid) -> Vec<opentide_workspace::validate::DriftPolicyFault> {
    invalid
        .issues
        .into_iter()
        .map(|issue| {
            let mut fault = opentide_workspace::validate::DriftPolicyFault::new(issue.message);
            if let Some(span) = issue.span {
                fault = fault.at(span);
            }
            if let Some(file) = issue.file {
                fault = fault.in_file(file);
            }
            fault
        })
        .collect()
}
