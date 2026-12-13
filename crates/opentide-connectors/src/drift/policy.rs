//! The drift policy: `.opentide/configurations/drift.toml`, contract
//! `drift.policy::1.0` (specifications `specs/drift.md`, *Directions*, *The
//! drift policy*): the direction in which a difference is resolved, set ahead
//! of the run by object kind, platform, tenant or field.
//!
//! - [`Policy::parse`] and [`Policy::load`] read and validate the file; every
//!   fault is `drift_policy_invalid` ([`CODE`]), decided on the file alone.
//!   A missing file is the default policy: `default = "report"`, no rules,
//!   `inflight_max_age` 14.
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

use std::fmt;
use std::io;
use std::ops::Range;
use std::path::Path;

use opentide_workspace::fs::FileSystem;

use super::path::{self, PatSeg, Segment};
use crate::sysdig::kinds as sysdig;

/// The code of every fault in the policy.
pub const CODE: &str = "drift_policy_invalid";
/// The file's contract.
pub const CONTRACT: &str = "drift.policy::1.0";
/// The file, relative to the workspace.
pub const FILE: &str = ".opentide/configurations/drift.toml";
/// The kind of a deployed rule.
pub const RULE: &str = "rule";
/// The object kinds a policy can name: every kind drift compares (specifications
/// `specs/drift.md`, *The starting kinds*).
pub const KINDS: [&str; 4] = [
    RULE,
    sysdig::FALCO_DEFINITION,
    sysdig::POLICY_MEMBERSHIP,
    sysdig::POLICY_NAME,
];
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
    /// The word the file and `--json` use.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Tenant => "tenant",
            Self::Repository => "repository",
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
            "tenant" => Some(Self::Resolve(Direction::Tenant)),
            "repository" => Some(Self::Resolve(Direction::Repository)),
            _ => None,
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
    /// What is wrong and where, one sentence.
    pub message: String,
    /// The bytes of the file it points at, when the fault is a TOML syntax
    /// error: the position TOML names.
    pub span: Option<Range<usize>>,
}

impl Issue {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            span: None,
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

    fn one(issue: Issue) -> Self {
        Self {
            issues: vec![issue],
        }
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

impl Policy {
    /// Reads the policy of the workspace at `root` ([`FILE`]): the default
    /// policy when the file does not exist.
    ///
    /// # Errors
    ///
    /// [`Invalid`] when the file cannot be read (a read error other than not
    /// found, text that is not UTF-8) or does not hold a valid policy.
    pub fn load(fs: &dyn FileSystem, root: &Path) -> Result<Self, Invalid> {
        let bytes = match fs.read(&root.join(FILE)) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(Self::default()),
            Err(error) => {
                return Err(Invalid::one(Issue::new(format!(
                    "{FILE} cannot be read: {error}"
                ))));
            }
        };
        let text = String::from_utf8(bytes).map_err(|_| {
            Invalid::one(Issue::new(format!(
                "{FILE} cannot be read: it is not UTF-8 text"
            )))
        })?;
        Self::parse(&text)
    }

    /// Reads and validates the policy in `text`.
    ///
    /// # Errors
    ///
    /// [`Invalid`], with every fault found: TOML that does not parse, an
    /// unknown key, a value of the wrong type, a `direction` or `default`
    /// that is not `report`, `tenant` or `repository`, an `inflight_max_age`
    /// below 1, a rule without `kind` or `direction`, an unknown kind, a
    /// `fields` entry that is not a path pattern, a direction the kind does
    /// not support, and two rules that overlap.
    pub fn parse(text: &str) -> Result<Self, Invalid> {
        let table: toml::Table = text.parse().map_err(|error: toml::de::Error| {
            Invalid::one(Issue {
                message: format!("{FILE} is not valid TOML: {}", error.message()),
                span: error.span(),
            })
        })?;
        let mut issues = Vec::new();
        for key in table.keys() {
            if !TOP_KEYS.contains(&key.as_str()) {
                issues.push(Issue::new(format!(
                    "unknown key `{key}`: expected {}",
                    list(&TOP_KEYS)
                )));
            }
        }
        let default = match table.get("default") {
            None => Choice::Report,
            Some(value) => choice(value, "default").unwrap_or_else(|issue| {
                issues.push(issue);
                Choice::Report
            }),
        };
        let inflight_max_age = match table.get("inflight_max_age") {
            None => DEFAULT_INFLIGHT_MAX_AGE,
            Some(toml::Value::Integer(days)) if *days >= 1 => days.unsigned_abs(),
            Some(toml::Value::Integer(days)) => {
                issues.push(Issue::new(format!(
                    "`inflight_max_age` must be at least 1 day, not {days}"
                )));
                DEFAULT_INFLIGHT_MAX_AGE
            }
            Some(other) => {
                issues.push(Issue::new(format!(
                    "`inflight_max_age` must be a whole number of days, not {}",
                    other.type_str()
                )));
                DEFAULT_INFLIGHT_MAX_AGE
            }
        };
        let mut rules = Vec::new();
        match table.get("policy") {
            None => {}
            Some(toml::Value::Array(tables)) => {
                for (index, value) in tables.iter().enumerate() {
                    match rule(index + 1, value) {
                        Ok(rule) => rules.push(Some(rule)),
                        Err(found) => {
                            issues.extend(found);
                            rules.push(None);
                        }
                    }
                }
            }
            Some(other) => issues.push(Issue::new(format!(
                "`policy` must be an array of tables (`[[policy]]`), not {}",
                other.type_str()
            ))),
        }
        for (left, first) in rules.iter().enumerate() {
            for (right, second) in rules.iter().enumerate().skip(left + 1) {
                if let (Some(first), Some(second)) = (first, second)
                    && first.overlaps(second)
                {
                    issues.push(Issue::new(format!(
                        "policy {} and policy {} overlap: both can match one difference of \
                         kind `{}` at the same specificity, so the direction is ambiguous",
                        left + 1,
                        right + 1,
                        first.kind
                    )));
                }
            }
        }
        if issues.is_empty() {
            Ok(Self {
                default,
                inflight_max_age,
                rules: rules.into_iter().flatten().collect(),
            })
        } else {
            Err(Invalid { issues })
        }
    }

    /// Days after which an inflight shard is stale (`inflight_max_age`): at
    /// least 1, 14 unless the file sets it.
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
        match path {
            None => self.direction(kind, platform, tenant, None),
            Some(text) => match path::split(text) {
                Some(segments) => self.direction(kind, platform, tenant, Some(&segments)),
                None => {
                    // No pattern covers what is no path: match as a finding
                    // with no field.
                    self.direction(kind, platform, tenant, None)
                }
            },
        }
    }
}

/// `names` as ``a, b or c``.
fn list(names: &[&str]) -> String {
    let quoted: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
    match quoted.split_last() {
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
        None => String::new(),
    }
}

/// The value of `default` or `direction` named *what*.
fn choice(value: &toml::Value, what: &str) -> Result<Choice, Issue> {
    match value {
        toml::Value::String(word) => Choice::parse(word)
            .ok_or_else(|| Issue::new(format!("{what} must be {WORDS}, not \"{word}\""))),
        other => Err(Issue::new(format!(
            "{what} must be {WORDS}, not {}",
            other.type_str()
        ))),
    }
}

/// A string value of a rule's key, or the fault.
fn text<'a>(number: usize, key: &str, value: &'a toml::Value) -> Result<&'a str, Issue> {
    match value {
        toml::Value::String(text) if !text.is_empty() => Ok(text),
        toml::Value::String(_) => Err(Issue::new(format!(
            "policy {number}: `{key}` must not be empty"
        ))),
        other => Err(Issue::new(format!(
            "policy {number}: `{key}` must be a string, not {}",
            other.type_str()
        ))),
    }
}

/// One `[[policy]]` table: the rule, or every fault in it.
fn rule(number: usize, value: &toml::Value) -> Result<Rule, Vec<Issue>> {
    let toml::Value::Table(table) = value else {
        return Err(vec![Issue::new(format!(
            "policy {number} must be a table, not {}",
            value.type_str()
        ))]);
    };
    let mut issues = Vec::new();
    for key in table.keys() {
        if !RULE_KEYS.contains(&key.as_str()) {
            issues.push(Issue::new(format!(
                "policy {number}: unknown key `{key}`: expected {}",
                list(&RULE_KEYS)
            )));
        }
    }
    let kind = match table.get("kind") {
        None => {
            issues.push(Issue::new(format!("policy {number}: `kind` is required")));
            None
        }
        Some(value) => match text(number, "kind", value) {
            Ok(kind) if KINDS.contains(&kind) => Some(kind.to_owned()),
            Ok(kind) => {
                issues.push(Issue::new(format!(
                    "policy {number}: unknown kind `{kind}`: expected {}",
                    list(&KINDS)
                )));
                None
            }
            Err(issue) => {
                issues.push(issue);
                None
            }
        },
    };
    let mut name = |key: &str| -> Option<String> {
        match text(number, key, table.get(key)?) {
            Ok(name) => Some(name.to_owned()),
            Err(issue) => {
                issues.push(issue);
                None
            }
        }
    };
    let platform = name("platform");
    let tenant = name("tenant");
    let fields = match table.get("fields") {
        None => None,
        Some(value) => match patterns(number, value) {
            Ok(patterns) => Some(patterns),
            Err(found) => {
                issues.extend(found);
                None
            }
        },
    };
    let direction = match table.get("direction") {
        None => {
            issues.push(Issue::new(format!(
                "policy {number}: `direction` is required"
            )));
            None
        }
        Some(value) => match choice(value, &format!("policy {number}: `direction`")) {
            Ok(choice) => Some(choice),
            Err(issue) => {
                issues.push(issue);
                None
            }
        },
    };
    if let (Some(kind), Some(Choice::Resolve(direction))) = (&kind, direction)
        && !direction.supported_by(kind)
    {
        issues.push(Issue::new(format!(
            "policy {number}: kind `{kind}` supports only the direction `repository`, \
             not `{}`",
            direction.as_str()
        )));
    }
    match (kind, direction, issues.is_empty()) {
        (Some(kind), Some(direction), true) => Ok(Rule {
            kind,
            platform,
            tenant,
            fields,
            direction,
        }),
        _ => Err(issues),
    }
}

/// A rule's `fields`: path patterns.
fn patterns(number: usize, value: &toml::Value) -> Result<Vec<Pattern>, Vec<Issue>> {
    let toml::Value::Array(entries) = value else {
        return Err(vec![Issue::new(format!(
            "policy {number}: `fields` must be an array of path patterns, not {}",
            value.type_str()
        ))]);
    };
    if entries.is_empty() {
        return Err(vec![Issue::new(format!(
            "policy {number}: `fields` must name at least one path pattern"
        ))]);
    }
    let mut issues = Vec::new();
    let mut found = Vec::new();
    for entry in entries {
        let toml::Value::String(pattern) = entry else {
            issues.push(Issue::new(format!(
                "policy {number}: `fields` holds {}, not a path pattern",
                entry.type_str()
            )));
            continue;
        };
        match path::parse_pattern(pattern) {
            Some(segments) => found.push(segments),
            None => issues.push(Issue::new(format!(
                "policy {number}: `fields` holds \"{pattern}\", which is not a path pattern"
            ))),
        }
    }
    if issues.is_empty() {
        Ok(found)
    } else {
        Err(issues)
    }
}

/// `validate`'s drift policy check ([`opentide_workspace::validate::DriftPolicyCheck`]):
/// [`Policy::load`], each of its faults as `drift_policy_invalid`.
#[derive(Clone, Copy, Debug, Default)]
pub struct Check;

impl opentide_workspace::validate::DriftPolicyCheck for Check {
    fn check(
        &self,
        fs: &dyn FileSystem,
        root: &Path,
    ) -> Vec<opentide_workspace::validate::DriftPolicyFault> {
        match Policy::load(fs, root) {
            Ok(_) => Vec::new(),
            Err(invalid) => invalid
                .issues
                .into_iter()
                .map(|issue| {
                    let fault = opentide_workspace::validate::DriftPolicyFault::new(issue.message);
                    match issue.span {
                        Some(span) => fault.at(span),
                        None => fault,
                    }
                })
                .collect(),
        }
    }
}
