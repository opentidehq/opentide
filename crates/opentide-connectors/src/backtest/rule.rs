//! A rule on a platform, planned: the one place that turns a rule document
//! into what [`plan::plan`] takes, so that `opentide backtest --plan`, the
//! facade's `backtest::plan` and a measurement all plan alike.
//!
//! The steps, in order:
//!
//! 1. the platform's [`Backtester`](super::Backtester) (and its [`Limits`](super::Limits)): a
//!    platform without one is [`PlanRuleError::Unsupported`];
//! 2. the rule as a deploy sends it to the tenant
//!    ([`modifiers::rule_for_tenant`]);
//! 3. its schedule and alert model ([`extract::extract`]);
//! 4. its query texts ([`rule_queries`]), with the tenant's
//!    exclusions, and their language;
//! 5. the planner.
//!
//! Nothing here reads a tenant or sends: the caller supplies what the tenant
//! knows (its `setup`, the compiled rule for a native plan, how long it keeps
//! its data).

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::extract::{self, Extracted, Unsupported};
use opentide_compile::backtest::{NotModelled, PlanKind, Window};
use opentide_compile::modifiers::{self, Modifiers};
use opentide_compile::{CompileError, Json, Rule, RuleQueryError, rule_queries};
use opentide_core::LanguageId;
use opentide_schema::platforms::{PlatformId, PlatformKey};

use super::Backtester;
use super::plan::{self, LabeledText, Plan, PlanInput, shape_of};

/// What [`plan_rule`] needs besides the rule.
#[derive(Clone, Copy)]
pub struct RuleInput<'a> {
    /// The rule document.
    pub rule: &'a Rule,
    /// The platform's backtester, whose [`Limits`](super::Limits) the plan
    /// keeps within: the registry's own, the same the executor runs
    /// ([`backtester_of`]).
    pub backtester: &'a dyn Backtester,
    /// The uuid the sample's seed is taken from: the head's, for a rule and
    /// its base alike, so both sample the same runs past the cost bound even
    /// when a change edits `metadata.uuid`.
    pub rule_uuid: &'a str,
    /// The platform (`sentinel`, `elastic`).
    pub platform: &'a str,
    /// The tenant's name, which the modifiers and the exclusions are keyed on.
    pub tenant: &'a str,
    /// The tenant's `setup` table (`Json::Null` for none): what an extraction
    /// reads of the tenant (Splunk's skew).
    pub setup: &'a Json,
    /// The platform's `[[modifiers]]`.
    pub modifiers: &'a Modifiers,
    /// `exclusions.toml`: its entries that target the rule are compiled into
    /// the queries, as a deploy compiles them.
    pub exclusions: &'a opentide_schema::configuration::exclusions::WorkspaceExclusions,
    /// The status the rule is measured under when it is not its own (a
    /// `PREVIEW` rule measured as released): the entries of `exclusions.toml`
    /// that name a `status` are matched on it, as in `compiled`.
    pub status: Option<&'a str>,
    /// The compiled rule as a deploy sends it to this tenant, for a native
    /// plan; `Json::Null` where the caller has none (the plan then never
    /// reaches a native call that needs it).
    pub compiled: &'a Json,
    /// The window to measure.
    pub window: &'a Window,
    /// Now, which the retention is counted back from.
    pub now: Timestamp,
    /// `[backtest] max_queries_per_rule`.
    pub max_queries_per_rule: u32,
    /// `--phases N`; 1 by default.
    pub phases: u32,
    /// How long the tenant keeps its data, where known.
    pub retention: Option<Duration>,
    /// Whether the credential can run the vendor's own replay.
    pub native_allowed: bool,
}

/// A rule, planned.
#[derive(Debug, Clone, PartialEq)]
pub struct RulePlan {
    /// The rule's schedule and alert model on this tenant.
    pub extracted: Extracted,
    /// What would be sent.
    pub plan: Plan,
    /// The query texts the plan replays, with their labels.
    pub queries: Vec<LabeledText>,
    /// Their language.
    pub language: LanguageId,
}

/// Why a rule has no plan.
#[derive(Debug, thiserror::Error)]
pub enum PlanRuleError {
    /// The platform has no backtester, or the rule's type has none there: the
    /// result is `unsupported`. The text says which.
    #[error("{0}")]
    Unsupported(String),
    /// The platform is not one of the built-in platforms.
    #[error("{0} is not a platform with a backtest")]
    UnknownPlatform(String),
    /// The rule has no block for the platform, or none a search can run.
    #[error(transparent)]
    Query(#[from] RuleQueryError),
    /// The tenant's modifiers cannot apply to the rule.
    #[error("{}", .0.reason)]
    Modifiers(CompileError),
    /// A part of the backtest that is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
}

/// What a planning failure is: a refusal of the schedule (backtest 1.7) is the
/// rule being `unsupported`, in its own words; anything else is a part not
/// filled in yet.
fn planning_error(error: NotModelled) -> PlanRuleError {
    if error.is_refusal() {
        PlanRuleError::Unsupported(error.what.into_owned())
    } else {
        PlanRuleError::NotModelled(error)
    }
}

/// Whether the platform's own engine may replay the rule with the credential a
/// backtest connection holds (`held`, what
/// [`backtest_connection`](crate::backtest_connection) returns): Elastic's
/// preview is tried with whichever credential that is, and a tenant that
/// refuses it for privilege (`403`) is replayed instead, where the rule has a
/// replay (`specs/backtest.md` 1.9); Datadog's historical job creates an
/// object, so it also needs `native_jobs`; Google SecOps' test rule writes
/// nothing; every other platform has no native plan.
pub fn native_allowed(platform: &str, held: &crate::tenant::Backtest) -> bool {
    use crate::tenant::{Native, NativeWrite};
    match platform {
        "elastic" => held.native(NativeWrite::Preview) == Native::Allowed,
        "datadog" => held.native(NativeWrite::Job) == Native::Allowed,
        "google_secops" => true,
        _ => false,
    }
}

/// The language a platform's queries are in: Elastic's follows the rule's own
/// (`language`), the others' is fixed. `None` for a platform whose rules hold
/// no query a backtest replays (HarfangLab, Sysdig, Bitdefender), and for an
/// Elastic language the engine has no parser for.
///
/// SentinelOne's PowerQuery has no backtest analysis in the engine, and its
/// backtester reads none: a streaming rule is an estimate whatever the shape
/// of its query, and `Kql` stands for it.
#[must_use]
pub fn language_of(platform: PlatformId, language: Option<&str>) -> Option<LanguageId> {
    match platform {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender | PlatformId::SentinelOne => {
            Some(LanguageId::Kql)
        }
        PlatformId::Splunk => Some(LanguageId::Spl),
        PlatformId::Crowdstrike => Some(LanguageId::Cql),
        PlatformId::CarbonBlackCloud | PlatformId::Graylog => Some(LanguageId::Lucene),
        PlatformId::Exabeam => Some(LanguageId::Exabeam),
        PlatformId::GoogleSecops => Some(LanguageId::Yaral),
        PlatformId::Datadog => Some(LanguageId::Datadog),
        PlatformId::Elastic => match language {
            Some("esql") => Some(LanguageId::Esql),
            Some("eql") => Some(LanguageId::Eql),
            Some("lucene") => Some(LanguageId::Lucene),
            Some("kuery" | "kql") | None => Some(LanguageId::Kuery),
            Some(_) => None,
        },
        PlatformId::Harfanglab | PlatformId::Sysdig | PlatformId::Bitdefender => None,
    }
}

/// The schedule and alert model of `sent`'s block for `platform` (the rule as a
/// deploy sends it to the tenant); a rule with no block extracts from
/// `null`, which the extraction refuses in its own words.
///
/// # Errors
///
/// [`Unsupported`]: the rule is not one a backtest models.
pub fn extract_sent(
    platform: PlatformId,
    sent: &Rule,
    setup: &Json,
) -> Result<Extracted, Unsupported> {
    let block = sent.block(platform.as_str()).cloned().unwrap_or(Json::Null);
    extract::extract(platform, &sent.uuid, &block, setup)
}

/// The schedule and alert model of `rule` on `tenant`, after the platform's
/// `[[modifiers]]`: the outer error is a modifier that cannot apply, the inner
/// one a rule the backtest does not model. What the command's routing and
/// [`plan_rule`] both start from.
///
/// # Errors
///
/// [`CompileError`]: a modifier of the tenant cannot apply to the rule.
pub fn extract_for_tenant(
    platform: PlatformId,
    modifiers: &Modifiers,
    rule: &Rule,
    tenant: &str,
    setup: &Json,
) -> Result<Result<Extracted, Unsupported>, CompileError> {
    let key = PlatformKey::from(platform);
    let sent = modifiers::rule_for_tenant(modifiers, &key, rule, tenant)?;
    Ok(extract_sent(platform, &sent, setup))
}

/// The backtester of `platform` in `registry`: a platform without one is
/// [`PlanRuleError::Unsupported`].
///
/// # Errors
///
/// [`PlanRuleError`]: the platform is not built in or has no backtest.
pub fn backtester_of<'r>(
    registry: &'r crate::Registry,
    platform: &str,
) -> Result<&'r dyn Backtester, PlanRuleError> {
    let id = PlatformId::parse(platform)
        .ok_or_else(|| PlanRuleError::UnknownPlatform(platform.to_owned()))?;
    registry
        .get(platform)
        .and_then(|found| found.backtester())
        .ok_or_else(|| PlanRuleError::Unsupported(format!("{id} has no backtest")))
}

/// Plans `input.rule` on `input.platform`.
///
/// # Errors
///
/// [`PlanRuleError`]: the platform or the rule type has no backtest, the rule
/// holds nothing to search, the modifiers cannot apply, or the schedule's runs
/// are not modelled yet.
pub fn plan_rule(input: &RuleInput<'_>) -> Result<RulePlan, PlanRuleError> {
    let platform = PlatformId::parse(input.platform)
        .ok_or_else(|| PlanRuleError::UnknownPlatform(input.platform.to_owned()))?;
    let key = PlatformKey::from(platform);
    let sent = modifiers::rule_for_tenant(input.modifiers, &key, input.rule, input.tenant)
        .map_err(PlanRuleError::Modifiers)?;
    if sent.block(input.platform).is_none() {
        return Err(RuleQueryError::NoBlock {
            rule: input.rule.name.clone(),
            platform: input.platform.to_owned(),
        }
        .into());
    }
    let extracted = extract_sent(platform, &sent, input.setup).map_err(|error| match error {
        Unsupported::NotModelled(not_modelled) => PlanRuleError::NotModelled(not_modelled),
        other => PlanRuleError::Unsupported(other.to_string()),
    })?;

    // A rule the platform's own engine replays (Google SecOps' YARA-L) holds
    // no search: its plan is native, from the compiled rule.
    let no_language = || {
        PlanRuleError::Unsupported(format!(
            "{platform} has no query language a backtest replays yet"
        ))
    };
    let mut detection = false;
    let mut left_out = None;
    let (queries, language) = match rule_queries(&sent, input.platform) {
        Ok(found) => {
            let language = found
                .first()
                .and_then(|query| language_of(platform, query.language.as_deref()))
                .ok_or_else(no_language)?;
            let today = opentide_compile::exclusions::day(input.now);
            let released = input
                .status
                .map(|status| modifiers::with_status(&sent, &key, status));
            let targeted = released.as_ref().unwrap_or(&*sent);
            let refused = |findings: Vec<opentide_compile::exclusions::Finding>| {
                PlanRuleError::Unsupported(opentide_compile::exclusions::described(&findings))
            };
            let texts = found
                .iter()
                .map(|query| {
                    let mut query = query.clone();
                    query.share(input.exclusions, targeted, input.platform);
                    let text = query.text_for(input.tenant, today).map_err(refused)?;
                    left_out = left_out.or(query.left_out(input.tenant, today).map_err(refused)?);
                    Ok(LabeledText {
                        label: query.label,
                        text,
                    })
                })
                .collect::<Result<_, PlanRuleError>>()?;
            (texts, language)
        }
        Err(RuleQueryError::DetectionRule { .. }) => {
            detection = true;
            (
                Vec::new(),
                language_of(platform, None).ok_or_else(no_language)?,
            )
        }
        Err(error) => return Err(error.into()),
    };

    let texts: Vec<String> = queries.iter().map(|query| query.text.clone()).collect();
    let shape = shape_of(language, &texts);
    let mut planned = plan::plan(&PlanInput {
        extracted: &extracted,
        queries: &queries,
        language,
        shape,
        compiled: input.compiled,
        rule_uuid: input.rule_uuid,
        window: input.window,
        now: input.now,
        limits: input.backtester.limits(),
        max_queries_per_rule: input.max_queries_per_rule,
        phases: input.phases,
        retention: input.retention,
        native_allowed: input.native_allowed,
    })
    .map_err(planning_error)?;
    // A rule that holds no search is measured by the platform's own engine or
    // not at all: any other plan has nothing to replay, and would grade
    // `within` with no alert and nothing sent.
    if detection && planned.kind != PlanKind::Native {
        return Err(PlanRuleError::Unsupported(format!(
            "a {platform} detection rule is replayed by the platform's own engine, which \
             needs the compiled rule and a credential that may run it"
        )));
    }
    // A replay searches the query alone. Where deploy sends more of the rule
    // beside it, the replay would count what the rule does not alert on.
    if let Some(left_out) = left_out {
        if planned.kind != PlanKind::Native {
            return Err(PlanRuleError::Unsupported(format!(
                "a replay cannot apply the rule's {left_out}, which only the platform's own \
                 engine does: it needs the compiled rule and a credential that may run it"
            )));
        }
        planned.fallback = None;
    }
    Ok(RulePlan {
        extracted,
        plan: planned,
        queries,
        language,
    })
}

impl RulePlan {
    /// The plan as a document: what `--plan` prints of the planner's part and
    /// what the SDKs return. Counts, spans and fixed words, never a row; a
    /// query's text is the rule's own. The key order is the one here.
    pub fn to_json(&self) -> Json {
        use opentide_compile::json::Object;
        let plan = &self.plan;
        let mut object = Object::new();
        let seconds =
            |duration: Duration| Json::Int(i64::try_from(duration.as_secs()).unwrap_or(i64::MAX));
        let span = |window: &crate::connector::TimeWindow| {
            let mut span = Object::new();
            span.insert("from".into(), Json::str(window.start.to_string()));
            span.insert("to".into(), Json::str(window.end.to_string()));
            Json::Object(span)
        };
        object.insert("plan".into(), Json::str(plan.kind.name()));
        object.insert("fidelity".into(), Json::str(plan.fidelity.name()));
        object.insert("language".into(), Json::str(self.language.as_str()));
        object.insert("window".into(), plan.effective.to_json());
        object.insert(
            "runs".into(),
            Json::Int(i64::try_from(plan.runs).unwrap_or(i64::MAX)),
        );
        object.insert(
            "phases".into(),
            Json::Int(i64::try_from(plan.phases.len()).unwrap_or(i64::MAX)),
        );
        object.insert("required".into(), span(&plan.required));
        object.insert("retention_needed".into(), seconds(plan.retention_needed));
        object.insert(
            "chunks".into(),
            Json::Int(i64::try_from(plan.chunks.len()).unwrap_or(i64::MAX)),
        );
        let queries = plan.queries.iter().map(|query| {
            let mut one = Object::new();
            let (kind, text, window) = match &query.request {
                plan::PlannedRequest::Rows(request) => {
                    ("rows", Some(&request.text), Some(request.span))
                }
                plan::PlannedRequest::Bins(request) => {
                    ("bins", Some(&request.text), Some(request.span))
                }
                plan::PlannedRequest::Source(request) => (
                    "source",
                    Some(&request.filter.count_query),
                    Some(request.span),
                ),
                plan::PlannedRequest::Native(request) => ("native", None, Some(request.window)),
            };
            one.insert("kind".into(), Json::str(kind));
            one.insert(
                "label".into(),
                query.label.as_deref().map_or(Json::Null, Json::str),
            );
            one.insert("text".into(), text.map_or(Json::Null, Json::str));
            one.insert("span".into(), window.as_ref().map_or(Json::Null, span));
            one.insert(
                "run".into(),
                query.run.map_or(Json::Null, |(phase, run)| {
                    Json::Array(vec![
                        Json::Int(i64::try_from(phase).unwrap_or(i64::MAX)),
                        Json::Int(i64::try_from(run).unwrap_or(i64::MAX)),
                    ])
                }),
            );
            Json::Object(one)
        });
        object.insert("queries".into(), Json::Array(queries.collect()));
        object.insert("sampled".into(), Json::Bool(plan.sample.is_some()));
        object.insert(
            "self_check".into(),
            Json::Int(i64::try_from(plan.self_check.len()).unwrap_or(i64::MAX)),
        );
        object.insert("incomplete".into(), Json::Bool(plan.incomplete));
        object.insert("fallback".into(), Json::Bool(plan.fallback.is_some()));
        object.insert(
            "notes".into(),
            Json::Array(
                plan.notes
                    .iter()
                    .map(|note| Json::str(note.name()))
                    .collect(),
            ),
        );
        object.insert(
            "warnings".into(),
            Json::Array(
                plan.warnings
                    .iter()
                    .map(|warning| Json::str(warning.code()))
                    .collect(),
            ),
        );
        Json::Object(object)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backtest::plan::PlannedRequest;
    use opentide_compile::backtest::Note;

    const HEAD: &str = "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
                        schema: rule::1.1\n";

    fn rule(yaml: &str) -> Rule {
        let document = opentide_schema::node::load(yaml).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    fn window() -> Window {
        Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 14)
    }

    fn plan_on(yaml: &str, platform: &str) -> Result<RulePlan, PlanRuleError> {
        plan_with(yaml, platform, None)
    }

    /// The same, natively where there is a `compiled` rule.
    fn plan_with(
        yaml: &str,
        platform: &str,
        compiled: Option<&Json>,
    ) -> Result<RulePlan, PlanRuleError> {
        let rule = rule(yaml);
        let window = window();
        let registry = crate::builtin();
        let backtester = backtester_of(&registry, platform)?;
        plan_rule(&RuleInput {
            rule: &rule,
            backtester,
            rule_uuid: &rule.uuid,
            platform,
            tenant: "lab",
            setup: &Json::Null,
            modifiers: &Modifiers::default(),
            exclusions: &opentide_schema::configuration::exclusions::WorkspaceExclusions::default(),
            status: None,
            compiled: compiled.unwrap_or(&Json::Null),
            window: &window,
            now: "2026-12-04T01:00:00Z".parse().unwrap(),
            max_queries_per_rule: 200,
            phases: 1,
            retention: None,
            native_allowed: compiled.is_some(),
        })
    }

    const LEFT_OUT: [(&str, &str); 2] = [
        ("filters", "    filters: [{field: host.name, value: lab}]\n"),
        (
            "exclusions",
            "    exclusions:\n      - name: lab\n        reason: r\n        owner: o\n        \
             match: [{field: host.name, is: lab}]\n",
        ),
    ];

    /// Issue 5029: deploy sends an Elastic rule's `filters` and exclusions
    /// beside its query, so a replay of the query alone counts alerts the rule
    /// does not raise. An `esql` rule's exclusions are in its query.
    #[test]
    fn an_elastic_replay_never_leaves_out_filters_or_exclusions() {
        for (kind, query) in [
            ("query", "a:1"),
            ("eql", "process where process.name == \"a\""),
        ] {
            let lucene = if kind == "query" {
                "    language: lucene\n"
            } else {
                ""
            };
            let bare = format!("{}{lucene}", elastic_rule(kind, query));
            plan_on(&bare, "elastic").unwrap();
            for (name, block) in LEFT_OUT {
                let yaml = format!("{bare}{block}");
                let error = plan_on(&yaml, "elastic").unwrap_err();
                let PlanRuleError::Unsupported(text) = &error else {
                    panic!("{kind} {name}: {error:?}");
                };
                assert!(text.contains(&format!("the rule's {name}")), "{text}");
                // Kibana's preview applies them; its refusal has no replay.
                let compiled = Json::Str("the rule".to_owned());
                let native = plan_with(&yaml, "elastic", Some(&compiled)).unwrap();
                assert_eq!(native.plan.kind, PlanKind::Native, "{kind} {name}");
                assert_eq!(native.plan.fallback, None, "{kind} {name}");
            }
            // Without either, the native plan keeps its replay.
            let compiled = Json::Str("the rule".to_owned());
            let native = plan_with(&bare, "elastic", Some(&compiled)).unwrap();
            assert!(native.plan.fallback.is_some(), "{kind}");
        }
        let esql = format!(
            "{HEAD}configurations:\n  elastic:\n    type: esql\n    query: {:?}\n{}",
            "FROM logs-* | WHERE host.name IS NOT NULL", LEFT_OUT[1].1
        );
        let plan = plan_on(&esql, "elastic").unwrap();
        assert!(plan.queries[0].text.contains("lab"), "{:?}", plan.queries);
    }

    /// An exclusion that has expired is no longer in the rule, so nothing is
    /// left out of its replay.
    #[test]
    fn an_expired_elastic_exclusion_does_not_stop_a_replay() {
        let rule = |expires: &str| {
            format!(
                "{}    language: lucene\n{}        expires: {expires}\n",
                elastic_rule("query", "a:1"),
                LEFT_OUT[1].1
            )
        };
        plan_on(&rule("2026-12-01"), "elastic").unwrap();
        plan_on(&rule("2026-12-31"), "elastic").unwrap_err();
    }

    /// An Elastic rule of `kind` with `query`, on the default schedule (every 5 minutes, one
    /// minute of lookback: 4,032 runs in the window).
    fn elastic_rule(kind: &str, query: &str) -> String {
        format!(
            "{HEAD}configurations:\n  elastic:\n    type: {kind}\n    query: {query:?}\n    \
             index: [\"logs-*\"]\n"
        )
    }

    /// The same rule, every 5 minutes with 5 minutes of lookback: a window of whole bins, but
    /// for the end instant.
    fn elastic_rule_on_whole_bins(kind: &str, query: &str) -> String {
        format!(
            "{}    scheduling:\n      interval: 5m\n      lookback: 5m\n",
            elastic_rule(kind, query)
        )
    }

    /// What the plan of an Elastic rule sends for the rule's text: the kinds of its requests
    /// (`rows`, `bins`), leaving out the self-check's per-run reads and the source count.
    fn requests_sent(plan: &RulePlan) -> Vec<&'static str> {
        plan.plan
            .queries
            .iter()
            .filter(|query| query.run.is_none())
            .filter_map(|query| match &query.request {
                PlannedRequest::Rows(_) => Some("rows"),
                PlannedRequest::Bins(_) => Some("bins"),
                _ => None,
            })
            .collect()
    }

    /// Issue 3836: when Kibana's preview is refused the replay folds an EQL event query and a
    /// row-wise ES|QL query like a Lucene one, and does not sample 200 of 4,032 runs.
    #[test]
    fn an_elastic_eql_event_query_and_a_row_wise_esql_query_fold_instead_of_being_sampled() {
        let eql = plan_on(
            &elastic_rule("eql", "process where process.name == \"mimikatz.exe\""),
            "elastic",
        )
        .unwrap();
        assert_eq!(eql.language, LanguageId::Eql);
        assert_eq!(eql.plan.kind, PlanKind::Folded);
        assert!(eql.plan.notes.is_empty(), "{:?}", eql.plan.notes);
        assert_eq!(eql.plan.phases[0].population, 4032);
        // EQL's alerts are deduplicated by document, so it reads rows: a count of its events by
        // bins is not a request the replay has.
        let sent = requests_sent(&eql);
        assert!(!sent.is_empty());
        assert!(sent.iter().all(|kind| *kind == "rows"), "{sent:?}");

        let any = plan_on(&elastic_rule("eql", "any where true"), "elastic").unwrap();
        assert_eq!(any.plan.kind, PlanKind::Folded);

        // With `_id` the alerts are deduplicated by document, which needs the rows.
        let with_id = plan_on(
            &elastic_rule(
                "esql",
                "FROM hunt-main METADATA _id, _version, _index | WHERE event.category == \
                 \"authentication\" AND event.outcome == \"failure\" | KEEP _id, @timestamp, \
                 user.name, host.name",
            ),
            "elastic",
        )
        .unwrap();
        assert_eq!(with_id.language, LanguageId::Esql);
        assert_eq!(with_id.plan.kind, PlanKind::Folded);
        assert!(with_id.plan.notes.is_empty(), "{:?}", with_id.plan.notes);
        let sent = requests_sent(&with_id);
        assert!(!sent.is_empty());
        assert!(sent.iter().all(|kind| *kind == "rows"), "{sent:?}");

        // Without it nothing identifies a document, and the replay still reads rows: a run reads
        // its end instant too (Kibana's `lte`), so its read never ends where a bin does, also on a
        // window of a whole number of them (#5376).
        let query = "FROM logs-* | WHERE event.category == \"process\"";
        let without_id = plan_on(&elastic_rule("esql", query), "elastic").unwrap();
        assert_eq!(without_id.plan.kind, PlanKind::Folded);
        let sent = requests_sent(&without_id);
        assert!(!sent.is_empty());
        assert!(sent.iter().all(|kind| *kind == "rows"), "{sent:?}");
        let whole = plan_on(&elastic_rule_on_whole_bins("esql", query), "elastic").unwrap();
        assert_eq!(whole.plan.kind, PlanKind::Folded);
        let sent = requests_sent(&whole);
        assert!(!sent.is_empty());
        assert!(sent.iter().all(|kind| *kind == "rows"), "{sent:?}");

        // EQL is never counted by bins, whatever its window: the replay has no EQL count.
        let eql = plan_on(
            &elastic_rule_on_whole_bins("eql", "process where true"),
            "elastic",
        )
        .unwrap();
        assert_eq!(eql.plan.kind, PlanKind::Folded);
        assert!(requests_sent(&eql).iter().all(|kind| *kind == "rows"));
    }

    #[test]
    fn an_elastic_query_that_is_not_row_wise_or_reads_the_clock_is_still_replayed_run_by_run() {
        for (kind, query) in [
            ("eql", "sequence [process where true] [network where true]"),
            ("eql", "process where true | head 5"),
            ("esql", "FROM logs-* | STATS c = COUNT(*) BY host.name"),
            ("esql", "FROM logs-* | WHERE a == 1 | LIMIT 10"),
            // The clock is part of what the query selects, so the fold would change it.
            (
                "esql",
                "FROM logs-* | WHERE @timestamp > NOW() - 1 hour AND a == 1",
            ),
            (
                "esql",
                "FROM logs-* | WHERE @timestamp >= ?_tstart AND @timestamp < ?_tend",
            ),
        ] {
            let plan = plan_on(&elastic_rule(kind, query), "elastic").unwrap();
            assert_eq!(plan.plan.kind, PlanKind::RunByRun, "{query}");
            assert!(plan.plan.notes.contains(&Note::Sampled), "{query}");
        }
    }

    #[test]
    fn a_refusal_of_the_schedule_is_unsupported_in_its_words_and_a_stub_is_not_modelled() {
        let refusal = NotModelled::refusal("schedule::runs (a zone and a date)".to_owned());
        assert!(matches!(
            planning_error(refusal),
            PlanRuleError::Unsupported(text) if text == "schedule::runs (a zone and a date)"
        ));
        let stub = NotModelled::new("schedule::runs");
        assert!(matches!(
            planning_error(stub.clone()),
            PlanRuleError::NotModelled(held) if held == stub
        ));
    }

    /// A Datadog rule on a zone's clock with an `INTERVAL` over 1 across a change
    /// of the clock is `unsupported` for the rule, with the refusal's words
    /// (backtest 1.7): never a stub (`not_modelled`) and never a crash.
    #[test]
    fn an_interval_rule_across_a_clock_change_is_unsupported_with_the_zone_and_the_change() {
        let yaml = format!(
            "{HEAD}configurations:\n  datadog:\n    schema: platform::datadog::1.0\n    \
             status: PRODUCTION\n    queries:\n      - query: \"@evt.name:authentication\"\n        \
             group_by: [\"@usr.name\"]\n    detection:\n      window: 1d\n    cases:\n      \
             - condition: \"a > 5\"\n        status: high\n    schedule:\n      \
             rrule: \"FREQ=HOURLY;INTERVAL=2\"\n      timezone: Europe/Paris\n      \
             start: \"2026-10-01T00:00:00\"\n"
        );
        // 2026-10-25 03:00 CEST goes back to 02:00 CET, inside the window
        let rule = rule(&yaml);
        let window = Window::ending_before("2026-11-01T00:00:00Z".parse().unwrap(), 14);
        let registry = crate::builtin();
        let error = plan_rule(&RuleInput {
            rule: &rule,
            backtester: backtester_of(&registry, "datadog").unwrap(),
            rule_uuid: &rule.uuid,
            platform: "datadog",
            tenant: "lab",
            setup: &Json::Null,
            modifiers: &Modifiers::default(),
            exclusions: &opentide_schema::configuration::exclusions::WorkspaceExclusions::default(),
            status: None,
            compiled: &Json::Null,
            window: &window,
            now: "2026-11-01T00:00:00Z".parse().unwrap(),
            max_queries_per_rule: 200,
            phases: 1,
            retention: None,
            native_allowed: false,
        })
        .unwrap_err();
        match error {
            PlanRuleError::Unsupported(text) => assert_eq!(
                text,
                "schedule::runs (an HOURLY recurrence with INTERVAL=2 cannot place its runs \
                 across Europe/Paris's clock change on 2026-10-25 03:00, when the clock goes \
                 back; use INTERVAL=1 or a cron schedule)"
            ),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_platform_that_is_not_built_in_is_unknown_and_never_a_panic() {
        let error = plan_on(HEAD, "nowhere").unwrap_err();
        assert!(matches!(error, PlanRuleError::UnknownPlatform(name) if name == "nowhere"));
    }

    #[test]
    fn a_platform_without_a_backtest_is_unsupported_with_its_name() {
        for platform in ["sysdig", "bitdefender", "harfanglab"] {
            let error = plan_on(HEAD, platform).unwrap_err();
            assert_eq!(
                error.to_string(),
                format!("{platform} has no backtest"),
                "{platform}"
            );
            assert!(matches!(error, PlanRuleError::Unsupported(_)), "{platform}");
        }
    }

    #[test]
    fn a_rule_with_no_block_for_the_platform_says_so_and_is_not_unsupported() {
        for platform in ["sentinel", "splunk", "elastic"] {
            let error = plan_on(HEAD, platform).unwrap_err();
            assert!(
                matches!(error, PlanRuleError::Query(RuleQueryError::NoBlock { .. })),
                "{platform}: {error:?}"
            );
        }
    }

    const SENTINEL_RULE: &str = "configurations:\n  sentinel:\n    status: RELEASE\n    \
        name: Example\n    query: SecurityEvent\n    severity: Medium\n    scheduling:\n      \
        frequency: 1h\n      lookback: 1h\n    grouping:\n      event: AlertPerResult\n";

    fn modifiers_of(text: &str) -> Modifiers {
        use opentide_schema::configuration::modifiers::{Scope, read};
        let value: Json = serde_json::from_str(text).unwrap();
        let (read, findings) = read(
            &value,
            Scope {
                platform: Some(PlatformId::Sentinel),
                ..Scope::default()
            },
        );
        assert!(findings.is_empty(), "{findings:?}");
        Modifiers::new(read)
    }

    fn queries_with(modifiers: &Modifiers, tenant: &str) -> Vec<String> {
        let rule = rule(&format!("{HEAD}{SENTINEL_RULE}"));
        let window = window();
        let registry = crate::builtin();
        plan_rule(&RuleInput {
            rule: &rule,
            backtester: backtester_of(&registry, "sentinel").unwrap(),
            rule_uuid: &rule.uuid,
            platform: "sentinel",
            tenant,
            setup: &Json::Null,
            modifiers,
            exclusions: &opentide_schema::configuration::exclusions::WorkspaceExclusions::default(),
            status: None,
            compiled: &Json::Null,
            window: &window,
            now: "2026-12-04T01:00:00Z".parse().unwrap(),
            max_queries_per_rule: 200,
            phases: 1,
            retention: None,
            native_allowed: false,
        })
        .unwrap()
        .queries
        .into_iter()
        .map(|query| query.text)
        .collect()
    }

    /// The command and the SDK both plan through `plan_rule`, so a modifier of
    /// the workspace changes the query both count, for the tenants it names and
    /// no other.
    #[test]
    fn a_modifier_of_the_workspace_changes_the_query_planned_for_its_tenant_only() {
        let none = Modifiers::default();
        let set = modifiers_of(
            r#"[{"conditions": {"tenants": ["lab"]}, "set": {"query": "SecurityEvent | where Lab == 1"}}]"#,
        );
        assert_eq!(queries_with(&none, "lab"), ["SecurityEvent"]);
        assert_eq!(
            queries_with(&set, "lab"),
            ["SecurityEvent | where Lab == 1"]
        );
        assert_eq!(queries_with(&set, "prod"), ["SecurityEvent"]);
        let suffix = modifiers_of(
            r#"[{"conditions": {"default": true}, "suffix": {"query": " | take 5"}}]"#,
        );
        assert_eq!(queries_with(&suffix, "prod"), ["SecurityEvent | take 5"]);
    }

    #[test]
    fn only_a_datadog_job_is_withheld_from_a_read_only_credential() {
        use crate::credentials::CredentialSource;
        use crate::tenant::Backtest;
        let setup = Backtest::SETUP;
        let read_only = Backtest {
            source: CredentialSource::ReadOnly,
            native_jobs: true,
        };
        let jobs = Backtest {
            source: CredentialSource::Setup,
            native_jobs: true,
        };
        assert!(native_allowed("elastic", &setup));
        // Spec 1.9: the preview is tried with a `[tenants.backtest]` credential,
        // and replayed when the tenant refuses it for privilege.
        assert!(native_allowed("elastic", &read_only));
        assert!(!native_allowed("datadog", &setup), "native_jobs is off");
        assert!(native_allowed("datadog", &jobs));
        assert!(
            !native_allowed("datadog", &read_only),
            "even with native_jobs"
        );
        assert!(
            native_allowed("google_secops", &read_only),
            "the test rule writes nothing"
        );
        assert!(!native_allowed("sentinel", &setup));
    }

    #[test]
    fn each_warning_has_its_own_fixed_word() {
        use plan::Warning;
        let words = [
            Warning::RetentionExceeded {
                needed: Duration::from_secs(2),
                kept: Duration::from_secs(1),
            },
            Warning::EveryOverAnHour,
            Warning::PhasesIgnored,
            Warning::NativeNotAllowed,
            Warning::PhasesLimited,
            Warning::CostBoundTooLow,
            Warning::SpanTooFine,
            Warning::StreamingReadsTheClock,
        ]
        .map(Warning::code);
        let mut sorted = words.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), 8);
        assert_eq!(words[0], "retention_exceeded");
        assert_eq!(words[7], "streaming_reads_the_clock");
    }

    /// Every platform with a backtest has a language a replay reads, Elastic's
    /// by the rule's own; the three with none have not.
    #[test]
    fn each_platform_has_the_language_of_its_queries() {
        let cases = [
            (PlatformId::Sentinel, LanguageId::Kql),
            (PlatformId::MicrosoftDefender, LanguageId::Kql),
            (PlatformId::SentinelOne, LanguageId::Kql),
            (PlatformId::Splunk, LanguageId::Spl),
            (PlatformId::Crowdstrike, LanguageId::Cql),
            (PlatformId::CarbonBlackCloud, LanguageId::Lucene),
            (PlatformId::Graylog, LanguageId::Lucene),
            (PlatformId::Exabeam, LanguageId::Exabeam),
            (PlatformId::GoogleSecops, LanguageId::Yaral),
            (PlatformId::Datadog, LanguageId::Datadog),
        ];
        for (platform, language) in cases {
            assert_eq!(language_of(platform, None), Some(language), "{platform}");
        }
        for platform in [
            PlatformId::Harfanglab,
            PlatformId::Sysdig,
            PlatformId::Bitdefender,
        ] {
            assert_eq!(language_of(platform, None), None, "{platform}");
        }
    }

    #[test]
    fn elastic_follows_the_language_of_the_rule() {
        let elastic = |own| language_of(PlatformId::Elastic, own);
        assert_eq!(elastic(Some("esql")), Some(LanguageId::Esql));
        assert_eq!(elastic(Some("eql")), Some(LanguageId::Eql));
        assert_eq!(elastic(Some("lucene")), Some(LanguageId::Lucene));
        assert_eq!(elastic(Some("kuery")), Some(LanguageId::Kuery));
        assert_eq!(elastic(Some("kql")), Some(LanguageId::Kuery));
        assert_eq!(elastic(None), Some(LanguageId::Kuery));
        assert_eq!(elastic(Some("sql")), None);
    }

    /// A rule that holds no search is replayed by the platform's own engine or
    /// not at all: without the compiled rule or a credential that may run it,
    /// the plan has nothing to replay, and would grade `within` with nothing
    /// sent.
    #[test]
    fn a_detection_rule_is_planned_natively_or_unsupported_never_an_empty_estimate() {
        let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/google_secops/rule-google-secops-process-1.0.yaml");
        let rule = rule(&std::fs::read_to_string(file).unwrap());
        let window = window();
        let registry = crate::builtin();
        let backtester = backtester_of(&registry, "google_secops").unwrap();
        let compiled = Json::Str("rule r {}".to_owned());
        let plan = |compiled: &Json, native_allowed: bool| {
            plan_rule(&RuleInput {
                rule: &rule,
                backtester,
                rule_uuid: &rule.uuid,
                platform: "google_secops",
                tenant: "lab",
                setup: &Json::Null,
                modifiers: &Modifiers::default(),
                exclusions:
                    &opentide_schema::configuration::exclusions::WorkspaceExclusions::default(),
                status: None,
                compiled,
                window: &window,
                now: "2026-12-04T01:00:00Z".parse().unwrap(),
                max_queries_per_rule: 200,
                phases: 1,
                retention: None,
                native_allowed,
            })
        };
        let native = plan(&compiled, true).unwrap();
        assert_eq!(native.plan.kind, PlanKind::Native);
        assert!(native.queries.is_empty());
        for refused in [plan(&Json::Null, true), plan(&compiled, false)] {
            let error = refused.unwrap_err();
            let PlanRuleError::Unsupported(text) = &error else {
                panic!("{error:?}");
            };
            assert!(text.contains("compiled rule"), "{text}");
        }
    }

    /// The sample's seed is the one uuid the caller gives: a base whose change
    /// edits `metadata.uuid` samples the same runs as its head.
    #[test]
    fn the_sample_is_seeded_by_the_callers_uuid_not_the_rules_own() {
        let query = "{HEAD}configurations:\n  sentinel:\n    status: RELEASE\n    name: Example\n    \
                     query: SecurityEvent | summarize count() by Computer\n    severity: Medium\n    \
                     scheduling:\n      frequency: 1h\n      lookback: 1h\n    grouping:\n      \
                     event: AlertPerResult\n";
        let head = rule(&query.replace("{HEAD}", HEAD));
        let edited = rule(&query.replace("{HEAD}", HEAD).replace(
            "11111111-1111-4111-8111-111111111111",
            "22222222-2222-4222-8222-222222222222",
        ));
        assert_ne!(head.uuid, edited.uuid);
        let window = window();
        let registry = crate::builtin();
        let backtester = backtester_of(&registry, "sentinel").unwrap();
        let plan = |rule: &Rule, seed: &str| {
            plan_rule(&RuleInput {
                rule,
                backtester,
                rule_uuid: seed,
                platform: "sentinel",
                tenant: "lab",
                setup: &Json::Null,
                modifiers: &Modifiers::default(),
                exclusions:
                    &opentide_schema::configuration::exclusions::WorkspaceExclusions::default(),
                status: None,
                compiled: &Json::Null,
                window: &window,
                now: "2026-12-04T01:00:00Z".parse().unwrap(),
                max_queries_per_rule: 10,
                phases: 1,
                retention: None,
                native_allowed: false,
            })
            .unwrap()
            .plan
        };
        let seeded_by_head = plan(&head, &head.uuid);
        assert!(seeded_by_head.sample.is_some(), "sampled past the bound");
        // The base, edited to another uuid, seeded with the head's: same runs.
        assert_eq!(plan(&edited, &head.uuid), seeded_by_head);
        // Seeded by its own, another sample.
        assert_ne!(plan(&edited, &edited.uuid), seeded_by_head);
    }
}
