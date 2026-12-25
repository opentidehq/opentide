//! A rule's exclusions compiled into its query (RFC 0025, "Compiling an
//! exclusion"): the one compiler, which deploy, the dry run, `opentide
//! query --rule`, `validate` and the language server all call
//! (`opentide_compile::exclusions` re-exports it; it lives here because the
//! language server's browser build cannot hold the compile crate).
//!
//! A rule's entries are its block's and those of `exclusions.toml` that
//! target the block ([`targeting`]). The ones that apply to a tenant on a
//! date, the rule's then the file's, each in name order, are written as the
//! platform's language takes them (`Language`, one module each). The date
//! is an argument: nothing here reads a clock.
//!
//! Verus: out of scope (rule 3): picks the entries of a tenant and hands them to the language's writer

use indexmap::IndexMap;
use opentide_core::codes;
use opentide_core::json::Json;
use opentide_core::stitched::{Piece, Stitched};
use opentide_kql::filters;
use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{self, Condition, Literal};
use opentide_schema::platforms::{self, ExclusionSupport, PlatformId};

use crate::validate::exclusions::{let_faults, let_literal};
pub use reach::{Reach, Row, Unsafe, rule_label};
pub use unknown::Memo as FieldMemo;
pub use unknown::offered_fields;
pub(crate) use unknown::unknown_fields;

pub mod reach;

mod cql;
mod datadog;
mod elastic;
mod esql;
mod exabeam;
mod falco;
mod kql;
mod lucene;
mod s1ql;
mod sigma;
mod spl;
mod unknown;
mod yaral;

/// What is wrong with a block's exclusions for one tenant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// `exclusion_invalid`, `exclusion_field`, `exclusion_duplicate`,
    /// `exclusion_let`, `exclusion_not_a_filter`, `exclusion_query` or
    /// `exclusion_adds_alerts`.
    pub code: &'static str,
    /// The entry at fault, by its index in `exclusions`, when one is.
    pub index: Option<usize>,
    /// The sentence, naming the entry.
    pub message: String,
}

impl std::fmt::Display for Finding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// The findings as one sentence.
pub fn described(findings: &[Finding]) -> String {
    let reasons: Vec<String> = findings.iter().map(ToString::to_string).collect();
    reasons.join("; ")
}

/// Whether this opentide compiles the exclusions of `platform`, as the
/// registry says ([`ExclusionSupport::Available`]).
pub fn compiles(platform: PlatformId) -> bool {
    platforms::Platform::of(platform).exclusions.is_available()
}

/// Why the entries of a `platform` rule whose block is `block` do not
/// compile, or `None` when they do: the platform, or the kind of rule, takes
/// none, or this opentide does not compile them yet. Every `validate`, deploy
/// and query refusal (`exclusion_unsupported`) says it in these words. A
/// plugin platform takes none.
pub fn refusal(platform: &str, block: Option<&Json>) -> Option<String> {
    let Some(row) = platforms::get(platform) else {
        return Some(format!(
            "{platform} is a plugin platform, which cannot take exclusions"
        ));
    };
    let kind = PlatformId::parse(platform).and_then(|platform| takes_none(platform, block));
    match (row.exclusions, kind) {
        (ExclusionSupport::Unsupported, _) => Some(format!("{platform} cannot take exclusions")),
        (_, Some(kind)) => Some(format!("{kind} of {platform} cannot take exclusions")),
        (ExclusionSupport::Pending(_), None) => Some(format!(
            "this opentide does not compile the exclusions of {platform} yet"
        )),
        (ExclusionSupport::Available(_), None) => None,
    }
}

/// The kind of rule `block` is when it takes no exclusion, though rules of the
/// platform do.
fn takes_none(platform: PlatformId, block: Option<&Json>) -> Option<&'static str> {
    let block = block?;
    match platform {
        PlatformId::Harfanglab if block.get("yara").is_some_and(Json::is_filled) => {
            Some("a YARA rule")
        }
        PlatformId::Elastic
            if block.get("type").and_then(Json::as_str) == Some("machine_learning") =>
        {
            Some("a machine_learning rule")
        }
        _ => None,
    }
}

/// Why `raw` is no filter of the language `platform` is written in: a code
/// and what follows "`raw`". `None` for a platform that compiles none.
pub fn raw_fault(target: &Target, raw: &str) -> Option<(&'static str, String)> {
    Language::of(target)?.raw_fault(raw)
}

/// Where the compiled filter acts (exclusions, "What an exclusion reaches").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Lands {
    /// On the rows the query returns.
    Rows,
    /// On each event, before the rule groups or orders them.
    Events,
}

impl Lands {
    /// As `--json` writes it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rows => "rows",
            Self::Events => "events",
        }
    }
}

/// Which entries a rule takes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Takes {
    /// Any entry.
    Every,
    /// Only an entry on these keys: the fields of an Elastic sequence or
    /// `new_terms` rule, or the event variables of a Google SecOps rule.
    Keys(Vec<String>),
    /// No entry, and why.
    None(String),
}

/// Where the filter of the `platform` block `block` lands; `None` for a block
/// that takes no exclusion ([`refusal`]).
pub fn lands(platform: PlatformId, block: Option<&Json>) -> Option<Lands> {
    if refusal(platform.as_str(), block).is_some() {
        return None;
    }
    let esql = || {
        block
            .and_then(|block| block.get("type"))
            .and_then(Json::as_str)
            == Some("esql")
    };
    Some(match platform {
        PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::Crowdstrike => Lands::Rows,
        PlatformId::Elastic if esql() => Lands::Rows,
        PlatformId::Elastic
        | PlatformId::SentinelOne
        | PlatformId::CarbonBlackCloud
        | PlatformId::Harfanglab
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Exabeam
        | PlatformId::Datadog
        | PlatformId::Rapid7
        | PlatformId::GoogleSecops
        | PlatformId::Graylog => Lands::Events,
    })
}

/// Which entries the `platform` block `block` takes.
pub fn takes(platform: PlatformId, block: Option<&Json>) -> Takes {
    match refusal(platform.as_str(), block) {
        Some(why) => Takes::None(why),
        None => Reach::of(platform, block).takes(),
    }
}

/// What a block's entries compile into: its query, or, for an Elastic rule
/// that is not `esql`, its `filters`, or, for a Sysdig rule, its
/// `exceptions`, or, for a HarfangLab rule, its Sigma document; and which
/// entries the rule's form takes ([`Reach`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Target {
    platform: PlatformId,
    part: Part,
    /// What a Sysdig rule's exceptions are read with; empty for the others.
    falco: falco::Rule,
    reach: Reach,
    /// The rule, as a message names it ([`rule_label`]).
    rule: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Part {
    Query,
    /// The query of each sub-query of a SentinelOne correlation, which has a
    /// length limit of its own.
    SubQueries,
    Filters,
    /// The exceptions of a Falco rule.
    Exceptions,
    /// The rule takes no exclusion: it is of this kind ([`takes_none`]).
    Nothing(&'static str),
}

impl Target {
    /// What the `platform` block `block` of the rule `rule` ([`rule_label`])
    /// takes its entries in. A block that cannot be read takes none, where
    /// the platform's rules differ by their form.
    pub fn of(platform: PlatformId, block: Option<&Json>, rule: impl Into<String>) -> Self {
        let kind = block.and_then(|block| {
            let holder = match platform {
                PlatformId::SentinelOne => block.get("condition")?,
                _ => block,
            };
            holder.get("type")?.as_str()
        });
        let part = match (platform, kind) {
            _ if takes_none(platform, block).is_some() => {
                Part::Nothing(takes_none(platform, block).unwrap_or_default())
            }
            (PlatformId::SentinelOne, Some("Correlation")) => Part::SubQueries,
            (PlatformId::Elastic, Some("esql")) => Part::Query,
            (PlatformId::Elastic, _) => Part::Filters,
            (PlatformId::Sysdig, _) => Part::Exceptions,
            _ => Part::Query,
        };
        Self {
            platform,
            part,
            falco: if part == Part::Exceptions {
                falco::Rule::of(block)
            } else {
                falco::Rule::default()
            },
            reach: Reach::of(platform, block),
            rule: rule.into(),
        }
    }

    /// The same, with the event source a tuning's rule has on each Sysdig
    /// tenant, as the tenants' snapshots give it (`sources`).
    #[must_use]
    pub fn with_rule_sources(mut self, sources: &opentide_core::sysdig::RuleSources) -> Self {
        self.falco.learn(sources);
        self
    }

    /// The event source a Sysdig block's entries compile by on `tenant`;
    /// `None` where it is not known, and for the other platforms.
    #[must_use]
    pub fn rule_source(&self, tenant: &str) -> Option<&str> {
        self.falco.source_on(tenant)
    }

    /// What `tenant` takes the entries in: the target, with the source the
    /// tenant's snapshot gives the rule a Sysdig block tunes.
    fn on(&self, tenant: &str) -> std::borrow::Cow<'_, Self> {
        match self.falco.on(tenant) {
            Some(falco) => std::borrow::Cow::Owned(Self {
                falco,
                ..self.clone()
            }),
            None => std::borrow::Cow::Borrowed(self),
        }
    }

    /// The code and the message of what the platform cannot compile of
    /// `entry` on this block for `tenant`; `None` when it compiles.
    pub(crate) fn cannot_compile(
        &self,
        entry: &Exclusion,
        tenant: &str,
    ) -> Option<(&'static str, String)> {
        let target = self.on(tenant);
        let (_, refused) = Language::of(&target)?.term(entry).err()?;
        Some((refused.code, refused.message(self.platform, entry)))
    }

    /// The platform.
    pub const fn platform(&self) -> PlatformId {
        self.platform
    }

    /// Whether the entries go into the rule's `filters`, not its query.
    pub fn is_filters(&self) -> bool {
        self.part == Part::Filters
    }

    /// Why `entry` could add alerts to the rule, as the message of
    /// `exclusion_adds_alerts`; `None` when the rule takes it. `file` says the
    /// entry is one of `exclusions.toml`.
    pub fn adds_alerts(&self, entry: &Exclusion, file: bool) -> Option<String> {
        let why = self.reach.judge(entry)?;
        Some(why.message(&entry.name, &self.rule, file))
    }
}

/// What an entry does for a tenant on a date.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// Compiled into the rule.
    Applied,
    /// Past its `expires`.
    Expired,
    /// `enabled: false`.
    Disabled,
}

impl Status {
    /// As the plan writes it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Applied => "applied",
            Self::Expired => "expired",
            Self::Disabled => "disabled",
        }
    }
}

/// What `entry` does for `tenant` on `date`: `None` when it does not reach the
/// tenant. With no tenant, an entry that names `tenants` reaches none. The
/// `expires` day is the last it applies; an `expires` that is no date (which
/// `validate` refuses) applies to nothing.
pub fn status(entry: &Exclusion, tenant: Option<&str>, date: jiff::civil::Date) -> Option<Status> {
    let reaches = entry.tenants.as_ref().is_none_or(|tenants| {
        tenant.is_some_and(|tenant| tenants.iter().any(|name| name == tenant))
    });
    if !reaches {
        return None;
    }
    let current = entry
        .expires
        .as_deref()
        .is_none_or(|expires| exclusion::date(expires).is_some_and(|expires| date <= expires));
    Some(match (entry.enabled, current) {
        (false, _) => Status::Disabled,
        (true, false) => Status::Expired,
        (true, true) => Status::Applied,
    })
}

/// Whether `entry` applies to `tenant` on `date` ([`status`]).
pub fn applies(entry: &Exclusion, tenant: &str, date: jiff::civil::Date) -> bool {
    status(entry, Some(tenant), date) == Some(Status::Applied)
}

/// An entry of `exclusions.toml` that targets one block.
#[derive(Debug, Clone, PartialEq)]
pub struct FileEntry {
    /// The entry as the block's platform reads it.
    pub exclusion: Exclusion,
    /// What its digest covers: the compact, key-sorted JSON of its `match`
    /// for the platform.
    pub content: String,
}

/// The entries of `file` that target the `platform` block of rule `uuid`,
/// whose document is `block`, by name.
///
/// # Errors
///
/// One `exclusion_invalid` when `file` is faulty: which rules it excludes is
/// then not known, so nothing is compiled without it.
pub fn targeting(
    file: &WorkspaceExclusions,
    uuid: &str,
    block: Option<&Json>,
    platform: &str,
) -> Result<Vec<FileEntry>, Vec<Finding>> {
    if let Some(fault) = file.fault() {
        return Err(vec![Finding {
            code: codes::EXCLUSION_INVALID,
            index: None,
            message: fault,
        }]);
    }
    let Some(block) = block else {
        return Ok(Vec::new());
    };
    let status = block
        .get("status")
        .and_then(Json::as_str)
        .unwrap_or_default();
    let flags: Vec<String> = match block.get("flags") {
        Some(Json::Array(items)) => items
            .iter()
            .filter_map(|item| item.as_str().map(str::to_owned))
            .collect(),
        _ => Vec::new(),
    };
    let mut found: Vec<FileEntry> = file
        .entries
        .iter()
        .filter(|entry| entry.targets(uuid, platform, status, &flags))
        .filter_map(|entry| {
            let written = entry.platforms.get(platform)?.written.clone();
            Some(FileEntry {
                exclusion: entry.on(platform)?,
                content: serde_json::json!({ "match": written }).to_string(),
            })
        })
        .collect();
    found.sort_by(|a, b| a.exclusion.name.cmp(&b.exclusion.name));
    Ok(found)
}

/// The entries a block writes at `exclusions`, read by the model's reader.
///
/// # Errors
///
/// One `exclusion_invalid` or `exclusion_field` per fault: nothing is compiled from a list
/// that has one, so an entry is never dropped without a word.
pub fn read(written: Option<&Json>, platform: PlatformId) -> Result<Vec<Exclusion>, Vec<Finding>> {
    let Some(written) = written else {
        return Ok(Vec::new());
    };
    let node = crate::json_node::json_node(written).map_err(|error| {
        vec![Finding {
            code: codes::EXCLUSION_INVALID,
            index: None,
            message: error.to_string(),
        }]
    })?;
    let found = exclusion::read(node.node(), platform.as_str());
    if found.faults.is_empty() {
        return Ok(found
            .entries
            .into_iter()
            .map(|entry| entry.exclusion)
            .collect());
    }
    Err(found
        .faults
        .into_iter()
        .map(|fault| Finding {
            code: fault.code,
            index: None,
            message: fault.message,
        })
        .collect())
}

/// [`compile`] of the list a block writes at `exclusions`.
///
/// # Errors
///
/// [`read`]'s, then [`compile`]'s.
pub fn compile_written(
    base: &str,
    written: Option<&Json>,
    target: &Target,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<String, Vec<Finding>> {
    let entries = read(written, target.platform)?;
    compile(base, &entries, target, tenant, date)
}

/// The query `base` of a `platform` block with the entries of `exclusions` that apply to
/// `tenant` on `date`. With none, `base` as it is.
///
/// # Errors
///
/// Every finding of the applicable entries: an entry that could make the rule
/// alert more (`exclusion_adds_alerts`), a `let` that cannot be written
/// ([`let_faults`]), a `raw` that is no filter, an operator or a value the
/// platform cannot compile, or a compiled query the language check refuses
/// where it passes the query alone.
pub fn compile(
    base: &str,
    exclusions: &[Exclusion],
    target: &Target,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<String, Vec<Finding>> {
    compile_with(base, exclusions, &[], target, tenant, date)
}

/// [`compile`] with the entries of `exclusions.toml` that target the block
/// (`shared`): the rule's applicable entries are written first, then the
/// file's, each in name order.
///
/// # Errors
///
/// [`compile`]'s, and `exclusion_duplicate` for a name both lists hold.
pub fn compile_with(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    target: &Target,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<String, Vec<Finding>> {
    written_with(base, exclusions, shared, target, tenant, date).map(|written| written.query)
}

/// A query with its exclusions, and whose each part of it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Written {
    /// The query, as [`compile_with`] gives it.
    pub query: String,
    /// The pieces of `query` that are the author's, and those each entry adds, by
    /// its place in `entries`. What is in no piece joins them.
    pub pieces: Vec<Piece>,
    /// The entries that apply, each with its home ([`RULE_SOURCE`] or
    /// [`WORKSPACE_SOURCE`]) and its name.
    pub entries: Vec<(&'static str, String)>,
}

impl Written {
    /// `base` with no entry.
    pub fn alone(base: &str) -> Self {
        let (query, pieces) = Stitched::around(base).query(0, base.len()).done();
        Self {
            query,
            pieces,
            entries: Vec::new(),
        }
    }
}

/// [`compile_with`], with whose each part of the query is.
///
/// # Errors
///
/// [`compile_with`]'s.
pub fn written_with(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    target: &Target,
    tenant: &str,
    date: jiff::civil::Date,
) -> Result<Written, Vec<Finding>> {
    let twice = in_both(exclusions, shared);
    if !twice.is_empty() {
        return Err(twice);
    }
    let assembled = assembled(base, exclusions, shared, target, tenant, date);
    if assembled.faults.is_empty() {
        Ok(assembled.written)
    } else {
        Err(assembled
            .faults
            .into_iter()
            .map(|fault| fault.finding)
            .collect())
    }
}

/// The entries that apply to one tenant, by name: the rule's (each with its
/// index), then the file's.
type Applicable<'e> = (Vec<(usize, &'e Exclusion)>, Vec<&'e Exclusion>);

fn applicable<'e>(
    exclusions: &'e [Exclusion],
    shared: &'e [Exclusion],
    tenant: &str,
    date: jiff::civil::Date,
) -> Applicable<'e> {
    let mut own: Vec<(usize, &Exclusion)> = exclusions
        .iter()
        .enumerate()
        .filter(|(_, entry)| applies(entry, tenant, date))
        .collect();
    own.sort_by(|(_, a), (_, b)| a.name.cmp(&b.name));
    let mut file: Vec<&Exclusion> = shared
        .iter()
        .filter(|entry| applies(entry, tenant, date))
        .collect();
    file.sort_by(|a, b| a.name.cmp(&b.name));
    (own, file)
}

/// The text one tenant's entries compile to, faulty or not; empty when the
/// platform cannot write one of them, so nothing is sent.
struct Assembled {
    written: Written,
    faults: Vec<Fault>,
}

/// What [`assembled`] says of a block no language writes exclusions for.
fn uncompiled(target: &Target) -> Assembled {
    let platform = target.platform.as_str();
    let why = if let Part::Nothing(kind) = target.part {
        format!("{kind} of {platform} cannot take exclusions")
    } else {
        refusal(platform, None).unwrap_or_default()
    };
    Assembled {
        written: Written::alone(""),
        faults: vec![Fault {
            finding: Finding {
                code: codes::EXCLUSION_UNSUPPORTED,
                index: None,
                message: why,
            },
            culprit: Culprit::Together,
            condition: None,
        }],
    }
}

/// [`compile_with`]'s text, kept when something is wrong with it: an editor
/// shows it beside its findings.
fn assembled(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    target: &Target,
    tenant: &str,
    date: jiff::civil::Date,
) -> Assembled {
    let (own, file) = applicable(exclusions, shared, tenant, date);
    if own.is_empty() && file.is_empty() {
        return Assembled {
            written: Written::alone(base),
            faults: Vec::new(),
        };
    }
    let target = &*target.on(tenant);
    let platform = target.platform;
    let Some(language) = Language::of(target) else {
        return uncompiled(target);
    };
    let mut findings = duplicate_names(&own);
    findings.extend(let_findings(&own));
    findings.extend(shadowed_lets(base, &own));
    findings.extend(raw_faults(language, &own));
    findings.extend(language.reserved(base).map(|message| Finding {
        code: codes::EXCLUSION_DUPLICATE,
        index: None,
        message,
    }));
    let lets = lets(&own);
    let mut faults: Vec<Fault> = findings
        .into_iter()
        .map(|finding| Fault {
            culprit: finding.index.map_or(Culprit::Together, Culprit::Rule),
            finding,
            condition: None,
        })
        .collect();
    let applicable = own
        .into_iter()
        .map(|(index, entry)| (Some(index), entry))
        .chain(file.into_iter().map(|entry| (None, entry)));
    let applicable: Vec<(Option<usize>, &Exclusion)> = applicable.collect();
    faults.extend(adds_alerts_faults(target, &applicable));
    let mut terms = Vec::new();
    let mut unwritten = false;
    for (index, entry) in applicable {
        match language.term(entry) {
            Ok(Some(term)) => {
                if let Some((code, condition, why)) = language.misplaced(base, entry, &term) {
                    unwritten = true;
                    faults.push(Fault {
                        finding: Finding {
                            code,
                            index,
                            message: format!("exclusion `{}`: {why}", entry.name),
                        },
                        culprit: culprit(index, entry),
                        condition,
                    });
                }
                terms.push((index, entry, term));
            }
            Ok(None) => {}
            Err((condition, refused)) => {
                unwritten = true;
                faults.push(Fault {
                    finding: Finding {
                        code: refused.code,
                        index,
                        message: refused.message(platform, entry),
                    },
                    culprit: culprit(index, entry),
                    condition: Some(condition),
                });
            }
        }
    }
    if unwritten {
        return Assembled {
            written: Written::alone(""),
            faults,
        };
    }
    let all: Vec<Term<'_>> = terms.iter().map(|(_, _, term)| term.clone()).collect();
    let (query, pieces) = language.assemble(base, &lets, &all).done();
    if faults
        .iter()
        .all(|fault| fault.finding.code == codes::EXCLUSION_ADDS_ALERTS)
        && let Some(error) = language_fault(language, base, &query)
    {
        faults.push(attributed(language, base, &lets, &terms, &error));
    }
    let entries = terms
        .iter()
        .map(|(index, entry, _)| {
            let home = index.map_or(WORKSPACE_SOURCE, |_| RULE_SOURCE);
            (home, entry.name.clone())
        })
        .collect();
    Assembled {
        written: Written {
            query,
            pieces,
            entries,
        },
        faults,
    }
}

/// `exclusion_adds_alerts` of each applicable entry, by its index in the
/// rule's list, that could make the rule alert more: it is never deployed.
fn adds_alerts_faults(target: &Target, entries: &[(Option<usize>, &Exclusion)]) -> Vec<Fault> {
    let fault = |&(index, entry): &(Option<usize>, &Exclusion)| {
        let message = target.adds_alerts(entry, index.is_none())?;
        Some(Fault {
            finding: Finding {
                code: codes::EXCLUSION_ADDS_ALERTS,
                index,
                message,
            },
            culprit: culprit(index, entry),
            condition: None,
        })
    };
    entries.iter().filter_map(fault).collect()
}

fn culprit(index: Option<usize>, entry: &Exclusion) -> Culprit {
    index.map_or_else(|| Culprit::Workspace(entry.name.clone()), Culprit::Rule)
}

/// One entry, written for its platform.
#[derive(Debug, Clone)]
enum Term<'e> {
    /// Its `match`, one bracketed conjunction, or one Sigma selection.
    Matched(String),
    /// Its `match`, a stage of its own, without its `|`: a CQL network.
    Stage(String),
    /// Its `raw`, as written.
    Raw(&'e str),
    /// Its `match`, one clause of an Elastic filter or one Falco exception.
    Clause(Json),
}

/// Why a platform cannot write a condition.
struct Refusal {
    code: &'static str,
    /// What follows "cannot compile".
    why: String,
}

impl Refusal {
    fn message(&self, platform: PlatformId, entry: &Exclusion) -> String {
        format!(
            "exclusion `{}`: {} cannot compile {}",
            entry.name,
            platform.as_str(),
            self.why
        )
    }

    fn operator(why: String) -> Self {
        Self {
            code: codes::EXCLUSION_OPERATOR_UNSUPPORTED,
            why,
        }
    }
}

/// The language a platform's exclusions are written in.
#[derive(Debug, Clone, Copy)]
enum Language<'t> {
    Kql(PlatformId),
    Spl,
    Lucene(PlatformId),
    Datadog,
    Esql,
    ElasticFilters,
    Yaral,
    Exabeam,
    Cql,
    S1ql(opentide_s1ql::Context),
    Falco(&'t falco::Rule),
    /// The Sigma document HarfangLab is sent.
    Sigma,
}

impl<'t> Language<'t> {
    /// `None` for a platform this opentide compiles no exclusion of.
    fn of(target: &'t Target) -> Option<Self> {
        let platform = target.platform;
        match platform {
            _ if matches!(target.part, Part::Nothing(_)) => None,
            PlatformId::Elastic if target.part == Part::Filters => Some(Self::ElasticFilters),
            PlatformId::Elastic => Some(Self::Esql),
            PlatformId::Sentinel | PlatformId::MicrosoftDefender => Some(Self::Kql(platform)),
            PlatformId::Splunk => Some(Self::Spl),
            PlatformId::Graylog | PlatformId::CarbonBlackCloud => Some(Self::Lucene(platform)),
            PlatformId::Datadog => Some(Self::Datadog),
            PlatformId::GoogleSecops => Some(Self::Yaral),
            PlatformId::Exabeam => Some(Self::Exabeam),
            PlatformId::Crowdstrike => Some(Self::Cql),
            PlatformId::SentinelOne if target.part == Part::SubQueries => {
                Some(Self::S1ql(opentide_s1ql::Context::SUB_QUERY))
            }
            PlatformId::SentinelOne => Some(Self::S1ql(opentide_s1ql::Context::RULE)),
            PlatformId::Sysdig => Some(Self::Falco(&target.falco)),
            PlatformId::Harfanglab => Some(Self::Sigma),
            PlatformId::Bitdefender | PlatformId::Rapid7 => None,
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Kql(_) => "KQL",
            Self::Spl => "SPL",
            Self::Lucene(_) => "Lucene",
            Self::Datadog => "Datadog search",
            Self::Esql => "ES|QL",
            Self::ElasticFilters => "Elastic filter",
            Self::Yaral => "YARA-L",
            Self::Exabeam => "Exabeam Query Language",
            Self::Cql => "CQL",
            Self::S1ql(_) => "S1QL",
            Self::Falco(_) => "Falco",
            Self::Sigma => "Sigma",
        }
    }

    /// Why a name `base` holds is one that opentide writes for exclusions.
    fn reserved(self, base: &str) -> Option<String> {
        match self {
            Self::Falco(rule) => rule.reserved(),
            Self::Sigma => sigma::reserved(base),
            _ => None,
        }
    }

    /// `entry` as a term of the filter: `None` when it has neither `match`
    /// nor `raw`. The error names the condition that cannot be written.
    fn term(self, entry: &Exclusion) -> Result<Option<Term<'_>>, (usize, Refusal)> {
        if let (Self::ElasticFilters, Some(conditions)) = (self, entry.r#match.as_deref()) {
            let clauses = conditions
                .iter()
                .enumerate()
                .map(|(at, condition)| elastic::clause(condition).map_err(|why| (at, why)))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(Some(Term::Clause(elastic::entry(clauses))));
        }
        if let (Self::Cql, Some(stage)) =
            (self, entry.r#match.as_deref().and_then(cql::network_stage))
        {
            return Ok(Some(Term::Stage(stage)));
        }
        if let (Self::Falco(rule), Some(_)) = (self, &entry.r#match) {
            return rule.exception(entry).map(Term::Clause).map(Some);
        }
        if matches!(self, Self::Sigma) && entry.r#match.is_some() {
            return Ok(sigma::selection(entry)?.map(Term::Matched));
        }
        if let Some(conditions) = entry.r#match.as_deref() {
            let written = conditions
                .iter()
                .enumerate()
                .map(|(at, condition)| self.predicate(condition).map_err(|why| (at, why)))
                .collect::<Result<Vec<_>, _>>()?;
            let and = match self {
                Self::Kql(_) | Self::Yaral | Self::Cql => " and ",
                Self::Spl
                | Self::Lucene(_)
                | Self::Datadog
                | Self::Esql
                | Self::ElasticFilters
                | Self::Exabeam
                | Self::S1ql(_)
                | Self::Falco(_)
                | Self::Sigma => " AND ",
            };
            return Ok(Some(Term::Matched(format!("({})", written.join(and)))));
        }
        Ok(entry.raw.as_deref().map(Term::Raw))
    }

    fn predicate(self, condition: &Condition) -> Result<String, Refusal> {
        match self {
            Self::Kql(_) => Ok(kql::predicate(condition)),
            Self::Spl => spl::predicate(condition),
            Self::Lucene(platform) => lucene::predicate(platform, condition),
            Self::Datadog => datadog::predicate(condition),
            Self::Yaral => yaral::predicate(condition),
            Self::Exabeam => exabeam::predicate(condition),
            Self::Cql => cql::predicate(condition),
            Self::S1ql(_) => s1ql::predicate(condition),
            Self::Esql => esql::predicate(condition),
            // `term` builds theirs itself.
            Self::ElasticFilters | Self::Falco(_) | Self::Sigma => Ok(String::new()),
        }
    }

    /// Why `term`, written for `entry`, cannot stand where the filter lands
    /// in `base`, as a code, the condition at fault and a sentence, or
    /// `None`: a YARA-L entry reads one event variable of `events`, a KQL or
    /// an ES|QL one the columns the query returns, an ES|QL one by their ECS
    /// types.
    fn misplaced(
        self,
        base: &str,
        entry: &Exclusion,
        term: &Term<'_>,
    ) -> Option<(&'static str, Option<usize>, String)> {
        let field = |(at, why)| (codes::EXCLUSION_FIELD, Some(at), why);
        let conditions = || entry.r#match.as_deref();
        match self {
            Self::Yaral => {
                yaral::variable_fault(base, term).map(|why| (codes::EXCLUSION_FIELD, None, why))
            }
            Self::Kql(platform) => kql::removed_column(base, conditions()?, platform).map(field),
            Self::Esql => match conditions() {
                Some(conditions) => {
                    esql::removed_column(base, conditions)
                        .map(field)
                        .or_else(|| {
                            esql::mistyped(base, conditions).map(|(at, why)| {
                                (codes::EXCLUSION_OPERATOR_UNSUPPORTED, Some(at), why)
                            })
                        })
                }
                None => esql::removed_in_raw(base, entry.raw.as_deref()?)
                    .map(|why| (codes::EXCLUSION_FIELD, None, why)),
            },
            _ => None,
        }
    }

    /// `base` with `terms`, of which there is at least one: each writes what it adds
    /// as the entry of its place in `terms`.
    fn assemble<'q>(
        self,
        base: &'q str,
        lets: &IndexMap<String, Bound>,
        terms: &[Term<'_>],
    ) -> Stitched<'q> {
        match self {
            Self::Kql(_) => kql::assemble(base, lets, terms),
            Self::Spl => spl::assemble(base, terms),
            Self::Lucene(_) => lucene::assemble(base, terms),
            Self::Datadog => datadog::assemble(base, terms),
            Self::Yaral => yaral::assemble(base, terms),
            Self::Exabeam => exabeam::assemble(base, terms),
            Self::Cql => cql::assemble(base, terms),
            Self::S1ql(_) => s1ql::assemble(base, terms),
            Self::Esql => esql::assemble(base, terms),
            Self::ElasticFilters => elastic::assemble(base, terms),
            Self::Falco(_) => falco::assemble(base, terms),
            Self::Sigma => sigma::assemble(base, terms),
        }
    }

    /// Why `raw` is no filter of the language: a code and what follows "`raw`".
    fn raw_fault(self, raw: &str) -> Option<(&'static str, String)> {
        match self {
            Self::Kql(_) => {
                filters::filter_fault(raw).map(|fault| (codes::EXCLUSION_NOT_A_FILTER, fault))
            }
            Self::Spl => spl::raw_fault(raw),
            Self::Lucene(platform) => lucene::raw_fault(platform, raw),
            Self::Datadog => datadog::raw_fault(raw),
            Self::Yaral => yaral::raw_fault(raw),
            Self::Exabeam => exabeam::raw_fault(raw),
            Self::Cql => cql::raw_fault(raw),
            Self::S1ql(_) => s1ql::raw_fault(raw),
            Self::Esql => esql::raw_fault(raw),
            Self::ElasticFilters => Some((
                codes::EXCLUSION_OPERATOR_UNSUPPORTED,
                "is taken only by an `esql` rule: the `filters` of any other are a structure"
                    .to_owned(),
            )),
            Self::Falco(_) => Some((
                codes::EXCLUSION_OPERATOR_UNSUPPORTED,
                "is not taken by sysdig, whose exceptions are a structure: write `match`"
                    .to_owned(),
            )),
            Self::Sigma => Some(sigma::raw_fault()),
        }
    }

    /// The errors the language check finds in `query`, by code and message.
    fn errors(self, query: &str) -> Vec<(String, String)> {
        match self {
            Self::Kql(platform) => kql::errors(query, platform),
            Self::Spl => spl::errors(query),
            Self::Lucene(platform) => lucene::errors(query, platform),
            Self::Datadog => datadog::errors(query),
            Self::Yaral => yaral::errors(query),
            Self::Exabeam => exabeam::errors(query),
            Self::Cql => cql::errors(query),
            Self::S1ql(context) => s1ql::errors(query, context),
            Self::Esql => esql::errors(query),
            Self::Sigma => sigma::errors(query),
            // Built as a structure, which has no query text to check; Falco's
            // reading of an exception is `term`'s.
            Self::ElasticFilters | Self::Falco(_) => Vec::new(),
        }
    }
}

/// The stages of a pipeline language: `base`, then one `head` of the `match`
/// terms joined by `or`, closed by `tail`, then each `raw` text.
fn stages<'q>(
    mut query: Stitched<'q>,
    base: &'q str,
    [head, or, tail]: [&str; 3],
    terms: &[Term<'_>],
) -> Stitched<'q> {
    query = query.query(0, base.trim_end().len());
    let matched = terms
        .iter()
        .enumerate()
        .filter_map(|(at, term)| match term {
            Term::Matched(text) => Some((at, text)),
            Term::Stage(_) | Term::Raw(_) | Term::Clause(_) => None,
        });
    let mut joined = false;
    for (at, text) in matched {
        query = query.glue(if joined { or } else { "\n" });
        if !joined {
            query = query.glue(head);
        }
        query = query.entry(at, text);
        joined = true;
    }
    if joined {
        query = query.glue(tail);
    }
    for (at, term) in terms.iter().enumerate() {
        if let Term::Raw(raw) = term {
            query = query.glue("\n").entry(at, raw.trim());
        }
    }
    query
}

/// The query of an expression language: `(<base>) {negation}(E1) OR (E2))`,
/// a `raw` one more bracketed term.
fn expression<'q>(base: &'q str, negation: &str, terms: &[Term<'_>]) -> Stitched<'q> {
    let from = base.len() - base.trim_start().len();
    let mut query = Stitched::around(base)
        .glue("(")
        .query(from, from + base.trim().len())
        .glue(") ")
        .glue(negation);
    for (at, term) in terms.iter().enumerate() {
        if at > 0 {
            query = query.glue(" OR ");
        }
        query = match term {
            Term::Matched(text) | Term::Stage(text) => query.entry(at, text),
            Term::Raw(raw) => query.entry(at, &format!("({})", raw.trim())),
            Term::Clause(clause) => query.entry(at, &clause.to_compact()),
        };
    }
    query.glue(")")
}

/// Why `raw` is no filter of an expression language: it is one expression
/// that `parses`, with no pipeline.
fn expression_fault(
    raw: &str,
    language: &str,
    parses: impl Fn(&str) -> bool,
) -> Option<(&'static str, String)> {
    if raw.trim_start().starts_with('|') {
        return Some((
            codes::EXCLUSION_NOT_A_FILTER,
            "starts with `|`: an expression has no pipeline".to_owned(),
        ));
    }
    (!parses(raw.trim())).then(|| {
        (
            codes::EXCLUSION_QUERY,
            format!("does not parse as {language}"),
        )
    })
}

/// `parts` as one predicate that holds when any does.
fn any_of(parts: &[String], or: &str) -> String {
    match parts {
        [one] => one.clone(),
        many => format!("({})", many.join(or)),
    }
}

/// A number or a boolean as the languages with one spelling for them write it.
fn scalar(value: &Literal) -> String {
    match value {
        Literal::Bool(flag) => flag.to_string(),
        Literal::Int(integer) => integer.to_string(),
        Literal::Float(float) => format!("{float:?}"),
        Literal::Str(text) => text.clone(),
    }
}

/// `value` as a regular expression that matches it alone: `escaped` says how
/// the language writes the characters its own quoting reads.
fn regex_literal(value: &str, escaped: &[(char, &str)]) -> String {
    let mut out = String::with_capacity(value.len());
    for c in value.chars() {
        if let Some((_, written)) = escaped.iter().find(|(own, _)| *own == c) {
            out.push_str(written);
            continue;
        }
        if "\\.+*?()|[]{}^$".contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// `range` with its prefix length: an address alone is the network of itself.
fn network(range: &str) -> String {
    match (range.contains('/'), range.contains(':')) {
        (true, _) => range.to_owned(),
        (false, true) => format!("{range}/128"),
        (false, false) => format!("{range}/32"),
    }
}

/// Refuses an IPv6 network.
fn ipv4_only(ranges: &[String]) -> Result<(), Refusal> {
    if ranges.iter().any(|range| range.contains(':')) {
        return Err(Refusal::operator("an IPv6 range".to_owned()));
    }
    Ok(())
}

/// Which entry a [`Fault`] is of.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Culprit {
    /// An entry of the rule's block, by its index in `exclusions`.
    Rule(usize),
    /// An entry of `exclusions.toml`, by name.
    Workspace(String),
    /// No one entry: the query fails only with them together.
    Together,
}

/// A finding and the entry it is of.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fault {
    /// What is wrong.
    pub finding: Finding,
    /// Whose entry it is.
    pub culprit: Culprit,
    /// The condition of its `match` the platform cannot write, by index.
    pub condition: Option<usize>,
}

/// One query a block is deployed as, and the tenants it is deployed to.
#[derive(Debug, Clone, PartialEq)]
pub struct Variant {
    /// The tenants whose set of applicable entries this is; empty for the
    /// query of a block no configured tenant takes.
    pub tenants: Vec<String>,
    /// The entries compiled into it, the rule's then the file's, each in
    /// name order, with where each is written.
    pub entries: Vec<(&'static str, Exclusion)>,
    /// The query as compiled, which the faults are of; empty when the
    /// platform cannot write one of the entries.
    pub compiled: String,
    /// What is wrong with it.
    pub faults: Vec<Fault>,
}

/// What the tenants of one variant share: the rule's entries by index, the
/// file's by name, and the source of the rule a Sysdig block tunes.
type Shared<'s> = (Vec<usize>, Vec<String>, Option<&'s str>);

/// The queries of a block for `tenants`, one for each distinct set of entries
/// that apply on `date` (exclusions 1.0, "The language server"): tenants with
/// one set, and one source of the rule a Sysdig block tunes, share one compile. With no tenant, the query of the entries that
/// name none.
pub fn variants(
    base: &str,
    exclusions: &[Exclusion],
    shared: &[Exclusion],
    target: &Target,
    tenants: &[String],
    date: jiff::civil::Date,
) -> Vec<Variant> {
    let none = [String::new()];
    let tenants = if tenants.is_empty() {
        &none[..]
    } else {
        tenants
    };
    let mut sets: IndexMap<Shared<'_>, Vec<&String>> = IndexMap::new();
    for tenant in tenants {
        let (own, file) = applicable(exclusions, shared, tenant, date);
        let key = (
            own.iter().map(|(index, _)| *index).collect(),
            file.iter().map(|entry| entry.name.clone()).collect(),
            target.falco.source_on(tenant),
        );
        sets.entry(key).or_default().push(tenant);
    }
    sets.into_values()
        .map(|members| {
            let tenant = members.first().map_or("", |tenant| tenant.as_str());
            let (own, file) = applicable(exclusions, shared, tenant, date);
            let entries = own
                .iter()
                .map(|(_, entry)| (RULE_SOURCE, (*entry).clone()))
                .chain(
                    file.iter()
                        .map(|entry| (WORKSPACE_SOURCE, (*entry).clone())),
                )
                .collect();
            let assembled = assembled(base, exclusions, shared, target, tenant, date);
            Variant {
                tenants: members
                    .into_iter()
                    .filter(|tenant| !tenant.is_empty())
                    .cloned()
                    .collect(),
                entries,
                compiled: assembled.written.query,
                faults: assembled.faults,
            }
        })
        .collect()
}

/// The `source` of an entry written in a rule.
pub const RULE_SOURCE: &str = "rule";

/// The `source` of an entry of `exclusions.toml`.
pub const WORKSPACE_SOURCE: &str = "workspace";

/// Names a rule's list and the file's entries that target its block share.
fn in_both(exclusions: &[Exclusion], shared: &[Exclusion]) -> Vec<Finding> {
    exclusions
        .iter()
        .enumerate()
        .filter(|(_, entry)| shared.iter().any(|other| other.name == entry.name))
        .map(|(index, entry)| Finding {
            code: codes::EXCLUSION_DUPLICATE,
            index: Some(index),
            message: format!(
                "exclusion `{}`: the name is also an entry of exclusions.toml that targets \
                 this rule",
                entry.name
            ),
        })
        .collect()
}

/// Entries that apply together under one name (`exclusion_duplicate`): the
/// record of applied exclusions tells them apart by name alone. `applicable`
/// is in name order.
fn duplicate_names(applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    applicable
        .windows(2)
        .filter_map(|pair| match pair {
            [(_, first), (index, second)] if first.name == second.name => Some(Finding {
                code: codes::EXCLUSION_DUPLICATE,
                index: Some(*index),
                message: format!("exclusion `{}`: the name is used twice", second.name),
            }),
            _ => None,
        })
        .collect()
}

/// The `let` faults of entries that apply together
/// ([`crate::validate::exclusions::let_faults`]).
fn let_findings(applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    let_faults(applicable)
        .into_iter()
        .map(|(index, message)| Finding {
            code: codes::EXCLUSION_LET,
            index: Some(index),
            message,
        })
        .collect()
}

/// The `let`s of the entries the query already declares.
fn shadowed_lets(base: &str, applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    if applicable.iter().all(|(_, entry)| entry.r#let.is_none()) {
        return Vec::new();
    }
    let declared = filters::declared_lets(base);
    applicable
        .iter()
        .flat_map(|&(index, entry)| {
            entry
                .r#let
                .iter()
                .flatten()
                .filter(|(name, _)| declared.contains(name))
                .map(move |(name, _)| Finding {
                    code: codes::EXCLUSION_LET,
                    index: Some(index),
                    message: format!(
                        "exclusion `{}`: the query already declares `let` {name}",
                        entry.name
                    ),
                })
        })
        .collect()
}

fn raw_faults(language: Language<'_>, applicable: &[(usize, &Exclusion)]) -> Vec<Finding> {
    applicable
        .iter()
        .filter_map(|&(index, entry)| {
            let (code, fault) = language.raw_fault(entry.raw.as_deref()?)?;
            Some(Finding {
                code,
                index: Some(index),
                message: format!("exclusion `{}`: `raw` {fault}", entry.name),
            })
        })
        .collect()
}

/// What a `let` binds, and the first entry that has it, by its place among those
/// that apply.
struct Bound {
    literal: String,
    entry: usize,
}

fn lets(applicable: &[(usize, &Exclusion)]) -> IndexMap<String, Bound> {
    let mut lets: IndexMap<String, Bound> = IndexMap::new();
    for (at, (_, entry)) in applicable.iter().enumerate() {
        for (name, value) in entry.r#let.iter().flatten() {
            if let Some(literal) = let_literal(value.node().value()) {
                // Two entries may bind one name to one value (`let_faults`).
                lets.entry(name.clone())
                    .and_modify(|bound| bound.literal.clone_from(&literal))
                    .or_insert(Bound { literal, entry: at });
            }
        }
    }
    lets
}

/// The first error of `compiled` that `base` does not have.
fn language_fault(language: Language<'_>, base: &str, compiled: &str) -> Option<String> {
    let found = language.errors(compiled);
    if found.is_empty() {
        return None;
    }
    let alone = language.errors(base);
    found
        .into_iter()
        .find(|error| !alone.contains(error))
        .map(|(_, message)| message)
}

/// The `exclusion_query` finding, of the first entry that alone (with every
/// `let`) breaks the query, else of none.
fn attributed(
    language: Language<'_>,
    base: &str,
    lets: &IndexMap<String, Bound>,
    terms: &[(Option<usize>, &Exclusion, Term<'_>)],
    error: &str,
) -> Fault {
    let at_fault = terms.iter().find(|(_, _, term)| {
        let (query, _) = language
            .assemble(base, lets, std::slice::from_ref(term))
            .done();
        language_fault(language, base, &query).is_some()
    });
    let (named, culprit, index) = match at_fault {
        Some((index, entry, _)) => (
            format!("exclusion `{}`", entry.name),
            culprit(*index, entry),
            *index,
        ),
        None => (
            "the exclusions together".to_owned(),
            Culprit::Together,
            None,
        ),
    };
    Fault {
        finding: Finding {
            code: codes::EXCLUSION_QUERY,
            index,
            message: format!(
                "{named}: the compiled query fails the {} check: {error}",
                language.name()
            ),
        },
        culprit,
        condition: None,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    proptest! {
        /// [`regex_literal`](super::regex_literal) matches the value and
        /// nothing else, whatever regular expression characters it holds.
        #[test]
        fn a_regex_literal_matches_its_value_alone(
            value in r#"[ab.\\+*?()|\[\]{}^$/"' 1-]{1,8}"#,
            other in r#"[ab.\\+*?()|\[\]{}^$/"' 1-]{1,8}"#,
        ) {
            for escaped in [
                &[('\\', "\\x5c"), ('"', "\\x22")][..],
                &[('/', "\\/")][..],
            ] {
                let pattern = format!("^{}$", super::regex_literal(&value, escaped));
                let regex = regex::Regex::new(&pattern).map_err(|error| {
                    TestCaseError::fail(format!("{pattern}: {error}"))
                })?;
                prop_assert!(regex.is_match(&value), "{pattern}");
                prop_assert_eq!(regex.is_match(&other), value == other, "{}", pattern);
            }
        }
    }

    /// "What an exclusion reaches": rows after the query, else events; any
    /// entry, only one on a key, or none with why.
    #[test]
    fn a_block_says_where_its_filter_lands_and_what_it_takes() {
        use super::{Lands, Takes, lands, takes};
        use opentide_core::json::Json;
        use opentide_schema::platforms::PlatformId;
        let block = |text: &str| Json::parse(text).expect("json");
        let keys = |fields: &[&str]| Takes::Keys(fields.iter().map(|f| (*f).to_owned()).collect());
        let at = |platform, text: &str| {
            let block = block(text);
            (lands(platform, Some(&block)), takes(platform, Some(&block)))
        };
        let (rows, events) = (Some(Lands::Rows), Some(Lands::Events));
        assert_eq!(at(PlatformId::Sentinel, "{}"), (rows, Takes::Every));
        assert_eq!(
            at(PlatformId::CarbonBlackCloud, "{}"),
            (events, Takes::Every)
        );
        let esql = r#"{"type":"esql"}"#;
        assert_eq!(at(PlatformId::Elastic, esql), (rows, Takes::Every));
        let (lands_, takes_) = at(
            PlatformId::Sentinel,
            r#"{"trigger":{"operator":"LessThan"}}"#,
        );
        assert_eq!(lands_, rows);
        assert!(
            matches!(&takes_, Takes::None(why) if why.contains("`trigger.operator: LessThan`")),
            "{takes_:?}"
        );
        let new_terms = r#"{"type":"new_terms","new_terms":{"fields":["user.name","x.y"]}}"#;
        assert_eq!(
            at(PlatformId::Elastic, new_terms),
            (events, keys(&["user.name"]))
        );
        let no_key = r#"{"type":"new_terms","new_terms":{"fields":["x.y"]}}"#;
        assert!(matches!(at(PlatformId::Elastic, no_key).1, Takes::None(_)));
        let secops = |condition: &str| {
            format!(r#"{{"events":"$a.x = 1\n$b.y = 2","condition":"{condition}"}}"#)
        };
        assert_eq!(
            at(PlatformId::GoogleSecops, &secops("$a and $b")),
            (events, Takes::Every)
        );
        assert_eq!(
            at(PlatformId::GoogleSecops, &secops("$a and !$b")).1,
            keys(&["$a"])
        );
        assert!(matches!(
            at(PlatformId::GoogleSecops, &secops("!$a and !$b")).1,
            Takes::None(_)
        ));
        let ml = r#"{"type":"machine_learning"}"#;
        assert!(matches!(
            at(PlatformId::Elastic, ml),
            (None, Takes::None(why)) if why.contains("cannot take exclusions")
        ));
    }
}
