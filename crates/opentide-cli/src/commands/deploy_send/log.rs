//! The record phase of a run: each rule's result, the counts and summary
//! the result carries, and the log printed on stderr as rules finish.

use super::verdict::RowStatus;
use std::collections::HashMap;
use std::time::Instant;

use anstyle::{AnsiColor, Style};
use indexmap::IndexMap;
use opentide_compile::plan::Change;

use super::{
    DONE, Lines, MAX_ERROR_LENGTH, MAX_ERROR_LINES, MIN_ERROR_WIDTH, NAME_WIDTH, NOT_ATTEMPTED,
    VERBS, reached,
};
use crate::json::{Json, Object};
use crate::render::progress::{plural, seconds_text};
use crate::render::text::Text;
use crate::render::{code, glyphs};

// ------------------------------------------------------------------ results

/// One rule on one tenant: what was sent and how it went (`RuleResult`).
#[derive(Clone, Debug)]
pub(super) struct RuleResult {
    pub(super) platform: String,
    pub(super) tenant: Option<String>,
    pub(super) id: String,
    pub(super) name: String,
    pub(super) status: RowStatus,
    pub(super) action: Option<String>,
    pub(super) seconds: Option<f64>,
    pub(super) error: Option<String>,
    reason: Option<String>,
    /// Old copies the platform deleted beside the rule (a renamed Splunk
    /// rule's saved searches).
    pub(super) removed: Vec<String>,
    /// Why `--prune` retired the rule, when it did.
    pub(super) retired: Option<Retired>,
    /// The properties an update changed, where the platform says (Datadog's
    /// drift comparison, #3415).
    pub(super) changed: Vec<String>,
    /// The vendor id the deploy recorded in deployment state: a create's, or
    /// a lost rule's created again (#3455). On the row, so a CI log keeps it
    /// whatever happens to the job.
    pub(super) external_id: Option<String>,
    /// Whether the rule had no recorded id and was found on the tenant by
    /// its opentide marker, then adopted (#4228): `adopted: true` on the row.
    pub(super) adopted: bool,
    /// The id a HarfangLab request addressed the rule's YARA file by, where
    /// the tenant took it: verification reads it there, state or not.
    pub(super) addressed: Option<String>,
    /// The earlier names of a Splunk rule the run kept on purpose
    /// ([`SAVED_SEARCH_KEPT`](opentide_connectors::splunk::SAVED_SEARCH_KEPT)):
    /// a delete's read-back does not hold the rule to their absence (#4594).
    pub(super) kept_copies: Vec<String>,
    /// The stop bound the run left on a CrowdStrike rule whose block no longer
    /// sets one: its read-back holds the rule to it (#4839).
    pub(super) kept_stop: Option<String>,
    /// Whether row 3c kept the rule, so that nothing was written for a
    /// disable: the row is `skipped`, and `changes` names no replacement.
    pub(super) kept: bool,
    /// What a `[[macros]]` or `[[lists]]` entry's row adds (#3457): `macro` or `list`,
    /// whether it appends, and the names a retirable base still has.
    pub(super) definition: Option<Definition>,
    /// What a Splunk search macro's row adds (#3554): its app and arity, and
    /// the callers a retirable macro still has.
    pub(super) splunk_macro: Option<MacroRow>,
    /// What reading the rule back from its tenant found, when the run
    /// verified it (RFC 0034).
    pub(super) verification: Option<super::verify::Verdict>,
    started: Instant,
}

/// Why `--prune` retired a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Retired {
    /// Its file is gone (#1713).
    Gone,
    /// Its file no longer selects the tenant (#4719).
    Deselected,
}

impl Retired {
    /// Why *retirement* retires its rule.
    pub(super) fn of(retirement: &crate::commands::deploy_retire::Retirement) -> Self {
        if retirement.deselected {
            Self::Deselected
        } else {
            Self::Gone
        }
    }
}

/// The keys a Splunk search macro's row carries beside a rule's
/// (splunk-macros-1.0, "Plan, dry run, and `--json`"): `kind`
/// (`splunk_macro`), `app`, `arity`, and a retirable macro's `callers`.
#[derive(Clone, Debug)]
pub(super) struct MacroRow {
    pub(super) app: String,
    pub(super) arity: usize,
    pub(super) callers: Option<Vec<String>>,
}

/// The keys a definition's row carries beside a rule's (falco-1.0, "Plan,
/// dry run, and `--json`").
#[derive(Clone, Debug)]
pub(super) struct Definition {
    pub(super) kind: &'static str,
    pub(super) append: bool,
    pub(super) referrers: Option<Vec<String>>,
}

impl RuleResult {
    pub(super) fn new(platform: &str, tenant: Option<&str>, id: &str, name: &str) -> Self {
        Self {
            platform: platform.to_owned(),
            tenant: tenant.map(str::to_owned),
            id: id.to_owned(),
            name: name.to_owned(),
            status: RowStatus::Deployed,
            action: None,
            seconds: None,
            error: None,
            reason: None,
            removed: Vec::new(),
            retired: None,
            changed: Vec::new(),
            external_id: None,
            adopted: false,
            addressed: None,
            kept_copies: Vec::new(),
            kept_stop: None,
            kept: false,
            definition: None,
            splunk_macro: None,
            verification: None,
            started: Instant::now(),
        }
    }

    /// Records a failure the deployer reports without raising (`fail`).
    pub(super) fn fail(&mut self, error: &str) {
        if self.status != RowStatus::Failed {
            self.status = RowStatus::Failed;
            self.error = Some(bounded(error));
        }
    }

    /// Says why a deployed rule reads as it does (a lost rule created
    /// again, #3455), its status left as it is.
    pub(super) fn note(&mut self, reason: &str) {
        self.reason = Some(reason.to_owned());
    }

    /// Records that the engine chose not to send it (`skip`).
    pub(super) fn skip(&mut self, reason: &str) {
        if self.status != RowStatus::Failed {
            self.status = RowStatus::Skipped;
            self.reason = Some(reason.to_owned());
        }
    }

    /// The row `results` carries.
    pub(super) fn to_json(&self) -> Json {
        let text = |value: &Option<String>| value.as_ref().map_or(Json::Null, Json::str);
        let mut members = vec![
            ("platform", Json::str(&self.platform)),
            ("tenant", text(&self.tenant)),
            ("id", Json::str(&self.id)),
            ("name", Json::str(&self.name)),
            ("status", Json::str(self.status.as_str())),
            ("action", text(&self.action)),
            (
                "seconds",
                self.seconds.map_or(Json::Null, |seconds| {
                    Json::Float((seconds * 1000.0).round() / 1000.0)
                }),
            ),
            ("error", text(&self.error)),
            ("reason", text(&self.reason)),
        ];
        // `verified` on every rule row, and what verification found.
        members.extend(self.verification_members());
        // Only a rule that deleted an old copy says so (#1657).
        if !self.removed.is_empty() {
            members.push((
                "removed",
                Json::Array(self.removed.iter().map(Json::str).collect()),
            ));
        }
        // Only a rule whose file is gone says so (#1713).
        if self.retired.is_some() {
            members.push(("retired", Json::Bool(true)));
        }
        if self.retired == Some(Retired::Deselected) {
            members.push(("deselected", Json::Bool(true)));
        }
        // Only an update that names what it changed says so (#3415).
        if !self.changed.is_empty() {
            members.push((
                "changed",
                Json::Array(self.changed.iter().map(Json::str).collect()),
            ));
        }
        // Only a rule whose vendor id the deploy recorded says it (#3455).
        if let Some(id) = &self.external_id {
            members.push(("external_id", Json::str(id)));
        }
        // Only a rule found by its marker and adopted says so (#4228).
        if self.adopted {
            members.push(("adopted", Json::Bool(true)));
        }
        // Only a definition says what it is (#3457).
        if let Some(definition) = &self.definition {
            members.push(("kind", Json::str(definition.kind)));
            members.push(("append", Json::Bool(definition.append)));
            if let Some(referrers) = &definition.referrers {
                members.push((
                    "referrers",
                    Json::Array(referrers.iter().map(Json::str).collect()),
                ));
            }
        }
        // Only a Splunk search macro says its identity (#3554).
        if let Some(found) = &self.splunk_macro {
            members.push(("kind", Json::str(crate::commands::deploy_macros::KIND)));
            members.push(("app", Json::str(&found.app)));
            members.push(("arity", Json::from(found.arity)));
            if let Some(callers) = &found.callers {
                members.push((
                    "callers",
                    Json::Array(callers.iter().map(Json::str).collect()),
                ));
            }
        }
        Json::object(members)
    }
}

/// *text* on one line, cut at [`MAX_ERROR_LENGTH`].
pub(super) fn bounded(text: &str) -> String {
    let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if text.chars().count() > MAX_ERROR_LENGTH {
        let cut: String = text.chars().take(MAX_ERROR_LENGTH - 1).collect();
        return format!("{}…", cut.trim_end());
    }
    text
}

/// `2 deployed, 1 failed, 88 not attempted` (`counts_text`).
pub(super) fn counts_text(results: &[&RuleResult]) -> String {
    let count = |status: RowStatus| {
        results
            .iter()
            .filter(|result| result.status == status)
            .count()
    };
    let mut parts = vec![
        format!("{} deployed", count(RowStatus::Deployed)),
        format!("{} failed", count(RowStatus::Failed)),
    ];
    if count(RowStatus::Skipped) > 0 {
        parts.push(format!("{} skipped", count(RowStatus::Skipped)));
    }
    parts.push(format!("{} not attempted", count(RowStatus::NotAttempted)));
    parts.join(", ")
}

/// What a real run did, rule by rule (`run_counts`).
fn run_counts(results: &[RuleResult]) -> IndexMap<&'static str, usize> {
    let mut counts: IndexMap<&'static str, usize> =
        DONE.iter().map(|(action, _)| (*action, 0)).collect();
    for key in ["failed", "skipped", "not_attempted"] {
        counts.insert(key, 0);
    }
    for result in results {
        let key = if result.status == RowStatus::Deployed {
            let action = result.action.as_deref().unwrap_or("upsert");
            DONE.iter()
                .find(|(name, _)| *name == action)
                .map_or("upsert", |(name, _)| *name)
        } else {
            result.status.as_str()
        };
        *counts.entry(key).or_default() += 1;
    }
    counts
}

/// The `summary` of a real run (`run_summary`).
pub(super) fn run_summary(
    results: &[RuleResult],
    platforms: usize,
    tenants: usize,
    seconds: f64,
) -> Object {
    let counts = run_counts(results);
    let mut members: Object = counts
        .iter()
        .map(|(key, count)| ((*key).to_owned(), Json::from(*count)))
        .collect();
    members.insert(
        "seconds".into(),
        Json::Float((seconds * 1000.0).round() / 1000.0),
    );
    members.insert("platforms".into(), Json::from(platforms));
    members.insert("tenants".into(), Json::from(tenants));
    members
}

/// What a passing run applied, each kind counted once whatever the number of
/// tenants it went to: `2 rules`, `1 rule and 2 macros`, `3 Falco
/// definitions`. A Splunk search macro and a Sysdig Falco macro or list are
/// not rules, so they are counted apart from them; a kind the run sent none
/// of is left out, and `0 rules` stands for a run that sent nothing.
fn applied_text(sent: &[&RuleResult]) -> String {
    let distinct = |pick: &dyn Fn(&RuleResult) -> bool| {
        let mut ids: Vec<&str> = sent
            .iter()
            .filter(|result| pick(result))
            .map(|result| result.id.as_str())
            .collect();
        ids.sort_unstable();
        ids.dedup();
        ids.len()
    };
    let rules = distinct(&|result| result.splunk_macro.is_none() && result.definition.is_none());
    let macros = distinct(&|result| result.splunk_macro.is_some());
    let definitions = distinct(&|result| result.definition.is_some());
    let mut kinds: Vec<String> = Vec::new();
    if rules > 0 || (macros == 0 && definitions == 0) {
        kinds.push(plural(rules, "rule", None));
    }
    if macros > 0 {
        kinds.push(plural(macros, "macro", None));
    }
    if definitions > 0 {
        kinds.push(plural(definitions, "Falco definition", None));
    }
    match kinds.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => kinds.concat(),
    }
}

/// The run's last line, for a pass and for a failure alike (`outcome_message`).
pub(super) fn outcome_message(results: &[RuleResult], seconds: f64, failed: bool) -> String {
    let counts = run_counts(results);
    let mut done: Vec<String> = DONE
        .iter()
        .filter(|(action, _)| counts[action] > 0)
        .map(|(action, word)| format!("{} {word}", counts[action]))
        .collect();
    if counts["skipped"] > 0 {
        done.push(format!("{} skipped", counts["skipped"]));
    }
    let sent: Vec<&RuleResult> = results
        .iter()
        .filter(|r| r.status == RowStatus::Deployed)
        .collect();
    let mut tenants: Vec<(&str, &str)> = sent
        .iter()
        .filter_map(|r| {
            r.tenant
                .as_deref()
                .map(|tenant| (r.platform.as_str(), tenant))
        })
        .collect();
    tenants.sort_unstable();
    tenants.dedup();
    let tail = format!(
        "{} failed, {} not attempted",
        counts["failed"], counts["not_attempted"]
    );
    let mut parts: Vec<String> = Vec::new();
    if failed {
        parts.push("Deployment failed".into());
        done.push(tail);
        parts.push(done.join(", "));
    } else {
        parts.push(format!(
            "Applied {} to {}",
            applied_text(&sent),
            plural(tenants.len(), "tenant", None)
        ));
        if !done.is_empty() {
            parts.push(done.join(", "));
        }
        parts.push(tail);
    }
    parts.push(seconds_text(seconds));
    parts.join(&format!(" {} ", glyphs::SEPARATOR))
}

// ---------------------------------------------------------------- the log

type Key = (String, Option<String>);

/// The plan a [`DeployLog`] follows: each tenant's planned changes and each
/// rule's planned action, shared by the log of every tenant.
pub(super) struct LogPlan {
    pub(super) planned: IndexMap<Key, Vec<Change>>,
    actions: HashMap<(String, Option<String>, String), String>,
}

impl LogPlan {
    pub(super) fn new(changes: &[Change]) -> Self {
        let mut planned: IndexMap<Key, Vec<Change>> = IndexMap::new();
        let mut actions = HashMap::new();
        for change in changes {
            planned
                .entry((change.platform.clone(), change.tenant.clone()))
                .or_default()
                .push(change.clone());
            actions.insert(
                (
                    change.platform.clone(),
                    change.tenant.clone(),
                    change.uuid.clone(),
                ),
                change.action.to_owned(),
            );
        }
        Self { planned, actions }
    }
}

/// Follows a deploy: one line per finished rule (`DeployLog`).
pub(super) struct DeployLog<'l> {
    lines: &'l Lines,
    pub(super) results: Vec<RuleResult>,
    pub(super) planned: &'l IndexMap<Key, Vec<Change>>,
    actions: &'l HashMap<(String, Option<String>, String), String>,
    printed: HashMap<Key, usize>,
    /// While tenants deploy at once: the header the last row was printed
    /// under, which every log of the run shares, so a row of another tenant
    /// prints its own header again first. `None` one tenant after another:
    /// each header prints once.
    interleaved: Option<std::sync::Arc<std::sync::Mutex<Option<Key>>>>,
}

impl<'l> DeployLog<'l> {
    pub(super) fn new(lines: &'l Lines, plan: &'l LogPlan) -> Self {
        Self {
            lines,
            results: Vec::new(),
            planned: &plan.planned,
            actions: &plan.actions,
            printed: HashMap::new(),
            interleaved: None,
        }
    }

    /// An empty log of the same plan, for one tenant's deploy: its results
    /// and the lines it printed are its own until [`merge`](Self::merge)
    /// adds them here.
    pub(super) fn fork(&self) -> Self {
        Self {
            lines: self.lines,
            results: Vec::new(),
            planned: self.planned,
            actions: self.actions,
            printed: HashMap::new(),
            interleaved: self.interleaved.clone(),
        }
    }

    /// From now on, rows may interleave with other tenants': each row whose
    /// header is not the last printed prints it again first.
    pub(super) fn interleave(&mut self) {
        self.interleaved
            .get_or_insert_with(|| std::sync::Arc::new(std::sync::Mutex::new(None)));
    }

    /// Adds a tenant's log ([`fork`](Self::fork)) after the results here:
    /// its results in the order they ended, and the lines it printed.
    pub(super) fn merge(&mut self, tenant: Self) {
        self.results.extend(tenant.results);
        for (key, printed) in tenant.printed {
            *self.printed.entry(key).or_default() += printed;
        }
    }

    /// A rule ended.
    pub(super) fn finished(&mut self, mut result: RuleResult) {
        if result.seconds.is_none() {
            result.seconds = Some(result.started.elapsed().as_secs_f64());
        }
        if result.action.is_none() {
            for tenant in [result.tenant.clone(), None] {
                if let Some(action) =
                    self.actions
                        .get(&(result.platform.clone(), tenant, result.id.clone()))
                {
                    result.action = Some(action.clone());
                    break;
                }
            }
        }
        if reached(&result) {
            // Kept promoted from now on, whatever ends the run (#1653).
            super::super::deploy_promote::received(&opentide_compile::rule::canonical_uuid(
                &result.id,
            ));
        }
        self.event(&result);
        self.print(&result);
        // A rule sent at once with one that failed its tenant (#3415) was
        // reported not attempted when the tenant failed; what the tenant
        // did with it takes that row's place.
        let unreached = self.results.iter().position(|kept| {
            kept.status == RowStatus::NotAttempted
                && kept.platform == result.platform
                && kept.tenant == result.tenant
                && kept.id == result.id
        });
        match unreached {
            Some(at) => self.results[at] = result,
            None => self.results.push(result),
        }
    }

    /// A rule's `rule` event under `OPENTIDE_PROGRESS=json`, in every mode,
    /// for every row the run reports (sent, skipped, not attempted, or
    /// deployed by a platform's engine as a whole): the line a `--json` run
    /// writes as each rule finishes, so a CI log keeps the vendor id
    /// recorded even when the job is killed before its document (#3455).
    fn event(&self, result: &RuleResult) {
        if !self.lines.progress {
            return;
        }
        let text = |value: &Option<String>| value.as_ref().map_or(Json::Null, Json::str);
        let mut members = vec![
            ("event", Json::str("rule")),
            ("platform", Json::str(&result.platform)),
            ("tenant", text(&result.tenant)),
            ("id", Json::str(&result.id)),
            ("status", Json::str(result.status.as_str())),
            ("action", text(&result.action)),
            ("reason", text(&result.reason)),
            ("error", text(&result.error)),
        ];
        if let Some(id) = &result.external_id {
            members.push(("external_id", Json::str(id)));
        }
        self.lines
            .write(&crate::render::progress::event_line(&Json::object(members)));
    }

    /// The plan's action for a rule on a tenant (else on its platform).
    pub(super) fn planned_action(
        &self,
        platform: &str,
        tenant: Option<&str>,
        id: &str,
    ) -> Option<&str> {
        [tenant.map(str::to_owned), None]
            .into_iter()
            .find_map(|tenant| {
                self.actions
                    .get(&(platform.to_owned(), tenant, id.to_owned()))
            })
            .map(String::as_str)
    }

    /// A rule planning refused before anything was sent (`refused`).
    pub(super) fn refused(
        &mut self,
        platform: &str,
        tenant: &str,
        id: &str,
        name: &str,
        error: &str,
    ) {
        let mut result = RuleResult::new(platform, Some(tenant), id, name);
        result.status = RowStatus::Failed;
        result.error = Some(bounded(error));
        result.seconds = Some(0.0);
        self.finished(result);
    }

    /// A rule the engine decided not to send (`skipped`).
    pub(super) fn skipped(
        &mut self,
        platform: &str,
        tenant: &str,
        id: &str,
        name: &str,
        reason: &str,
    ) {
        let mut result = RuleResult::new(platform, Some(tenant), id, name);
        result.status = RowStatus::Skipped;
        result.reason = Some(reason.to_owned());
        result.seconds = Some(0.0);
        self.finished(result);
    }

    /// Whether a rule of *tenant* on *platform* was deployed.
    pub(super) fn deployed_on(&self, platform: &str, tenant: &str) -> bool {
        self.results.iter().any(|result| {
            result.platform == platform
                && result.tenant.as_deref() == Some(tenant)
                && result.status == RowStatus::Deployed
        })
    }

    /// A rule no tenant of `platform` takes: skipped before anything is
    /// sent, with no tenant.
    pub(super) fn unrouted(&mut self, platform: &str, id: &str, name: &str, reason: &str) {
        let mut result = RuleResult::new(platform, None, id, name);
        result.status = RowStatus::Skipped;
        result.reason = Some(reason.to_owned());
        result.seconds = Some(0.0);
        self.finished(result);
    }

    pub(super) fn platform_results(&self, platform: &str) -> Vec<&RuleResult> {
        self.results
            .iter()
            .filter(|result| result.platform == platform)
            .collect()
    }

    /// A platform returned without raising (`settle`).
    pub(super) fn settle(&mut self, platform: &str) {
        let mine = self.platform_results(platform);
        if mine.is_empty() {
            let mut added = Vec::new();
            for ((name, tenant), changes) in self.planned {
                if name != platform {
                    continue;
                }
                for change in changes {
                    let mut result =
                        RuleResult::new(name, tenant.as_deref(), &change.uuid, &change.name);
                    result.action = Some(change.action.to_owned());
                    added.push(result);
                }
            }
            for result in &added {
                self.event(result);
            }
            self.results.extend(added);
            return;
        }
        if mine.iter().any(|result| result.status == RowStatus::Failed) {
            self.unreached(Some(platform), RowStatus::NotAttempted, NOT_ATTEMPTED);
        } else {
            self.unreached(
                Some(platform),
                RowStatus::Skipped,
                "not reported by the engine",
            );
        }
    }

    /// Reports each planned rule that has no result (`unreached`).
    pub(super) fn unreached(&mut self, platform: Option<&str>, status: RowStatus, reason: &str) {
        self.unreached_where(platform, None, status, reason);
    }

    /// Reports each rule planned on one tenant that has no result.
    pub(super) fn unreached_on(
        &mut self,
        platform: &str,
        tenant: &str,
        status: RowStatus,
        reason: &str,
    ) {
        self.unreached_where(Some(platform), Some(tenant), status, reason);
    }

    /// Reports each planned rule of `platform` (every one when `None`) and of
    /// `tenant` (every tenant when `None`) that has no result.
    fn unreached_where(
        &mut self,
        platform: Option<&str>,
        tenant: Option<&str>,
        status: RowStatus,
        reason: &str,
    ) {
        let done: Vec<(String, String)> = self
            .results
            .iter()
            .map(|result| (result.platform.clone(), result.id.clone()))
            .collect();
        let tenanted: Vec<(String, Option<String>, String)> = self
            .results
            .iter()
            .map(|result| {
                (
                    result.platform.clone(),
                    result.tenant.clone(),
                    result.id.clone(),
                )
            })
            .collect();
        let mut missing = Vec::new();
        for ((name, planned_on), changes) in self.planned {
            if platform.is_some_and(|platform| platform != name)
                || tenant.is_some_and(|tenant| planned_on.as_deref() != Some(tenant))
            {
                continue;
            }
            let tenant = planned_on;
            for change in changes {
                if tenanted.contains(&(name.clone(), tenant.clone(), change.uuid.clone()))
                    || (tenant.is_none() && done.contains(&(name.clone(), change.uuid.clone())))
                {
                    continue;
                }
                let mut result =
                    RuleResult::new(name, tenant.as_deref(), &change.uuid, &change.name);
                result.status = status;
                result.action = Some(change.action.to_owned());
                result.seconds = Some(0.0);
                result.reason = Some(reason.to_owned());
                missing.push(result);
            }
        }
        for result in missing {
            self.event(&result);
            self.print(&result);
            self.results.push(result);
        }
    }

    fn key(&self, result: &RuleResult) -> Key {
        for key in [
            (result.platform.clone(), result.tenant.clone()),
            (result.platform.clone(), None),
        ] {
            if self.planned.contains_key(&key) {
                return key;
            }
        }
        (result.platform.clone(), result.tenant.clone())
    }

    fn print(&mut self, result: &RuleResult) {
        let key = self.key(result);
        let planned = self
            .planned
            .get(&key)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let total_planned = planned.len();
        let name_width = planned
            .iter()
            .map(|change| change.name.chars().count())
            .max()
            .unwrap_or(0)
            .min(NAME_WIDTH);
        // Held until the row is printed: no other tenant's row comes
        // between the header and it.
        let mut last = self.interleaved.as_ref().map(|last| {
            last.lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        });
        let other_tenant = last
            .as_deref()
            .is_some_and(|last| last.as_ref() != Some(&key));
        if !self.printed.contains_key(&key) || other_tenant {
            self.lines.line(&Text::default(), false);
            self.lines.line(
                &header_line(
                    &key.0,
                    key.1.as_deref(),
                    (total_planned > 0).then_some(total_planned),
                ),
                false,
            );
            self.printed.entry(key.clone()).or_insert(0);
        }
        if let Some(last) = last.as_deref_mut() {
            *last = Some(key.clone());
        }
        let printed = self.printed.entry(key).or_default();
        *printed += 1;
        let index = *printed;
        let total = total_planned.max(index);
        let width = if self.lines.terminal {
            self.lines.console.width
        } else {
            None
        };
        self.lines.line(
            &result_line(result, index, total, name_width, width),
            result.status == RowStatus::Failed,
        );
    }
}

/// `Deploying to sentinel / contoso · 91 rules` (`header_line`).
pub(super) fn header_line(platform: &str, tenant: Option<&str>, rules: Option<usize>) -> Text {
    let place = match tenant {
        Some(tenant) if !tenant.is_empty() => format!("{platform} / {tenant}"),
        _ => platform.to_owned(),
    };
    let bold = Style::new().bold();
    let mut line = Text::styled("Deploying to ", &bold);
    line.append(&place, &bold);
    if let Some(rules) = rules {
        line.append(
            &format!(" {} {}", glyphs::SEPARATOR, plural(rules, "rule", None)),
            &Style::new().bold().dimmed(),
        );
    }
    line
}

/// What a finished rule is called (`verb`).
pub(super) fn verb(result: &RuleResult) -> &'static str {
    match result.status {
        RowStatus::Deployed => VERBS
            .iter()
            .find(|(action, _)| Some(*action) == result.action.as_deref())
            .map_or("deployed", |(_, verb)| verb),
        RowStatus::Skipped | RowStatus::NotAttempted => "skipped",
        RowStatus::Failed => "failed",
    }
}

/// `  [ 2/91] ✓ updated   <name>   0.9s` for one finished rule (`result_line`).
pub(super) fn result_line(
    result: &RuleResult,
    index: usize,
    total: usize,
    name_width: usize,
    width: Option<usize>,
) -> Text {
    let digits = total.to_string().len();
    let failed = result.status == RowStatus::Failed;
    let skipped = matches!(result.status, RowStatus::Skipped | RowStatus::NotAttempted);
    let mark = if failed {
        glyphs::FAILED
    } else if skipped {
        glyphs::SEPARATOR
    } else {
        glyphs::OK
    };
    let style = if failed {
        AnsiColor::Red.on_default().bold()
    } else if skipped {
        Style::new().dimmed()
    } else {
        AnsiColor::Green.on_default()
    };
    let mut line = Text::plain("  ");
    line.append(
        &format!("[{index:>digits$}/{total}]"),
        &Style::new().dimmed(),
    );
    line.push_str(" ");
    line.append(&format!("{mark} {:<9} ", verb(result)), &style);
    let pad = name_width.saturating_sub(result.name.chars().count());
    let name = format!("{}{}", result.name, " ".repeat(pad));
    if failed {
        line.append(&name, &Style::new().bold());
    } else {
        line.push_str(&name);
    }
    line.push_str("  ");
    if failed {
        let mut detail = result.error.clone().unwrap_or_else(|| "failed".to_owned());
        // A rule created before a later step failed keeps its recorded id:
        // the row says it, as a CI log must keep it (#3455).
        if let Some(id) = &result.external_id {
            detail = format!("id {id} {} {detail}", glyphs::SEPARATOR);
        }
        if let Some(width) = width {
            let lead = line.as_plain().chars().count();
            let mut pieces: Vec<String> =
                textwrap::wrap(&detail, width.saturating_sub(lead).max(MIN_ERROR_WIDTH))
                    .into_iter()
                    .map(|piece| piece.into_owned())
                    .collect();
            if pieces.is_empty() {
                pieces.push(detail.clone());
            }
            if pieces.len() > MAX_ERROR_LINES {
                pieces.truncate(MAX_ERROR_LINES);
                if let Some(last) = pieces.last_mut() {
                    *last = format!("{}…", last.trim_end());
                }
            }
            detail = pieces.join(&format!("\n{}", " ".repeat(lead)));
        }
        code::append_message(&mut line, &detail, &AnsiColor::Red.on_default(), None);
    } else if skipped {
        let reason = result.reason.as_deref().unwrap_or_default();
        code::append_message(&mut line, reason, &Style::new().dimmed(), None);
    } else {
        // The id recorded and why the row reads as it does, then the time:
        // `id 4321 · recreated: missing on tenant · 0.4s` (#3455).
        let mut detail: Vec<String> = Vec::new();
        if let Some(id) = &result.external_id {
            detail.push(format!("id {id}"));
        }
        detail.extend(result.reason.clone());
        detail.push(seconds_text(result.seconds.unwrap_or(0.0)));
        line.append(
            &detail.join(&format!(" {} ", glyphs::SEPARATOR)),
            &Style::new().dimmed(),
        );
    }
    line
}

#[cfg(test)]
mod settle_tests {
    use super::*;
    use std::sync::{Arc, Mutex};

    #[derive(Clone, Default)]
    struct Sink(Arc<Mutex<Vec<u8>>>);

    impl std::io::Write for Sink {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    fn change(uuid: &str, action: &'static str) -> Change {
        Change {
            platform: "splunk".into(),
            tenant: Some("lab".into()),
            uuid: uuid.into(),
            name: format!("Rule {uuid}"),
            status: "STAGING".into(),
            action,
            fails: false,
            retired: false,
            deselected: false,
        }
    }

    fn lines(sink: &Sink) -> Lines {
        Lines {
            sink: Arc::new(Mutex::new(sink.clone())),
            console: crate::render::outcome::Console {
                colour: crate::render::text::Colour::None,
                width: None,
            },
            silent: true,
            quiet: false,
            progress: true,
            terminal: false,
            live: None,
        }
    }

    fn events(sink: &Sink) -> Vec<Json> {
        String::from_utf8(sink.0.lock().unwrap().clone())
            .unwrap()
            .lines()
            .map(|line| Json::parse(line).unwrap())
            .collect()
    }

    /// A platform deployed as a whole reports no rule: each planned rule is
    /// a deployed row, with its `rule` event (#3455).
    #[test]
    fn a_platform_that_reports_no_rule_has_a_deployed_row_and_event_per_rule() {
        let sink = Sink::default();
        let lines = lines(&sink);
        let plan = LogPlan::new(&[change("a", "upsert"), change("b", "delete")]);
        let mut log = DeployLog::new(&lines, &plan);
        log.settle("splunk");
        let rows: Vec<(RowStatus, Option<&str>)> = log
            .results
            .iter()
            .map(|result| (result.status, result.action.as_deref()))
            .collect();
        assert_eq!(
            rows,
            [
                (RowStatus::Deployed, Some("upsert")),
                (RowStatus::Deployed, Some("delete"))
            ]
        );
        let events = events(&sink);
        assert_eq!(events.len(), 2);
        assert_eq!(events[0].get("id").and_then(Json::as_str), Some("a"));
        assert_eq!(
            events[1].get("action").and_then(Json::as_str),
            Some("delete")
        );
        assert_eq!(events[1].get("tenant").and_then(Json::as_str), Some("lab"));
    }

    /// Settling a platform that reports no rule adds that platform's planned
    /// rules alone: another platform's are its own to report.
    #[test]
    fn settling_a_platform_adds_no_row_of_another() {
        let sink = Sink::default();
        let lines = lines(&sink);
        let other = Change {
            platform: "sentinel".into(),
            ..change("b", "upsert")
        };
        let plan = LogPlan::new(&[change("a", "upsert"), other]);
        let mut log = DeployLog::new(&lines, &plan);
        log.settle("splunk");
        let rows: Vec<(&str, &str)> = log
            .results
            .iter()
            .map(|result| (result.platform.as_str(), result.id.as_str()))
            .collect();
        assert_eq!(rows, [("splunk", "a")]);
    }

    /// At a terminal a long error wraps under itself and is cut after its
    /// last shown line; piped, it stays on one line.
    #[test]
    fn a_long_error_wraps_at_a_terminal_and_is_cut() {
        let error: Vec<String> = (0..30).map(|n| format!("word{n}")).collect();
        let shown = |terminal: bool| {
            let sink = Sink::default();
            let mut lines = lines(&sink);
            lines.silent = false;
            lines.progress = false;
            lines.terminal = terminal;
            lines.console.width = Some(60);
            let plan = LogPlan::new(&[change("a", "upsert")]);
            let mut log = DeployLog::new(&lines, &plan);
            let mut result = RuleResult::new("splunk", Some("lab"), "a", "Rule a");
            result.fail(&error.join(" "));
            log.finished(result);
            String::from_utf8(sink.0.lock().unwrap().clone()).unwrap()
        };
        let row = |text: &str| -> Vec<String> {
            text.lines()
                .skip_while(|line| !line.contains("word0"))
                .map(str::to_owned)
                .collect()
        };
        let wrapped = row(&shown(true));
        assert_eq!(wrapped.len(), MAX_ERROR_LINES, "{wrapped:?}");
        assert!(wrapped[MAX_ERROR_LINES - 1].ends_with('…'), "{wrapped:?}");
        assert!(!wrapped.concat().contains("word29"), "{wrapped:?}");
        let piped = row(&shown(false));
        assert_eq!(piped.len(), 1, "{piped:?}");
        assert!(piped[0].contains("word29"), "{piped:?}");
    }

    /// A rule sent at once with one that failed its tenant (#3415): its row
    /// takes the place of the not-attempted row the failure wrote, in place.
    /// A row of the same rule on another platform or tenant, or of another
    /// rule, is a row of its own, and so is a second row of a rule that was
    /// not reported not attempted.
    #[test]
    fn a_row_takes_the_place_of_its_own_not_attempted_row_only() {
        let sink = Sink::default();
        let lines = lines(&sink);
        let plan = LogPlan::new(&[change("a", "create")]);
        let mut log = DeployLog::new(&lines, &plan);
        let mut unreached = RuleResult::new("splunk", Some("lab"), "a", "Rule a");
        unreached.status = RowStatus::NotAttempted;
        log.finished(unreached);
        log.finished(RuleResult::new("sentinel", Some("lab"), "a", "Rule a"));
        log.finished(RuleResult::new("splunk", Some("prod"), "a", "Rule a"));
        log.finished(RuleResult::new("splunk", Some("lab"), "b", "Rule b"));
        assert_eq!(log.results.len(), 4);
        log.finished(RuleResult::new("splunk", Some("lab"), "a", "Rule a"));
        let rows: Vec<(&str, Option<&str>, &str, RowStatus)> = log
            .results
            .iter()
            .map(|result| {
                (
                    result.platform.as_str(),
                    result.tenant.as_deref(),
                    result.id.as_str(),
                    result.status,
                )
            })
            .collect();
        assert_eq!(
            rows,
            [
                ("splunk", Some("lab"), "a", RowStatus::Deployed),
                ("sentinel", Some("lab"), "a", RowStatus::Deployed),
                ("splunk", Some("prod"), "a", RowStatus::Deployed),
                ("splunk", Some("lab"), "b", RowStatus::Deployed),
            ]
        );
        // The sentinel row was never not attempted: a second one is its own.
        log.finished(RuleResult::new("sentinel", Some("lab"), "a", "Rule a"));
        assert_eq!(log.results.len(), 5);
    }

    /// After a failed rule, the rules the platform did not report are not
    /// attempted; without one, they are skipped: each with its event.
    #[test]
    fn the_rules_a_platform_did_not_report_are_unreached_with_their_events() {
        for (status, unreached) in [
            (RowStatus::Failed, RowStatus::NotAttempted),
            (RowStatus::Deployed, RowStatus::Skipped),
        ] {
            let sink = Sink::default();
            let lines = lines(&sink);
            let plan = LogPlan::new(&[change("a", "create"), change("b", "create")]);
            let mut log = DeployLog::new(&lines, &plan);
            let mut first = RuleResult::new("splunk", Some("lab"), "a", "Rule a");
            if status == RowStatus::Failed {
                first.fail("refused");
            }
            log.finished(first);
            log.settle("splunk");
            assert_eq!(log.results.len(), 2);
            assert_eq!(log.results[1].status, unreached);
            let events = events(&sink);
            assert_eq!(events.len(), 2, "{status:?}");
            assert_eq!(
                events[1].get("status").and_then(Json::as_str),
                Some(unreached.as_str())
            );
            assert!(events[1].get("reason").and_then(Json::as_str).is_some());
        }
    }
}
