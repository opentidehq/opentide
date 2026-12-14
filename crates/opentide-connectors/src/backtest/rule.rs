//! A rule on a platform, planned: the one place that turns a rule document
//! into what [`plan::plan`] takes, so that `opentide backtest --plan`, the
//! facade's `backtest::plan` and a measurement all plan alike.
//!
//! The steps, in order:
//!
//! 1. the platform's [`Backtester`] (and its [`Limits`](super::Limits)): a
//!    platform without one is [`PlanRuleError::Unsupported`];
//! 2. the rule as a deploy sends it to the tenant
//!    ([`modifiers::rule_for_tenant`]);
//! 3. its schedule and alert model ([`extract::extract`]);
//! 4. its query texts ([`rule_query::rule_queries`]), with the tenant's
//!    exclusions, and their language;
//! 5. the planner.
//!
//! Nothing here reads a tenant or sends: the caller supplies what the tenant
//! knows (its `setup`, the compiled rule for a native plan, how long it keeps
//! its data).

use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::extract::{self, Extracted, Unsupported};
use opentide_compile::backtest::{NotModelled, Window};
use opentide_compile::modifiers::{self, Modifiers};
use opentide_compile::rule_query::{RuleQueryError, rule_queries};
use opentide_compile::{CompileError, Json, Rule};
use opentide_core::LanguageId;
use opentide_schema::platforms::{PlatformId, PlatformKey};

use super::plan::{self, LabeledText, Plan, PlanInput, shape_of};

/// What [`plan_rule`] needs besides the rule.
#[derive(Debug, Clone)]
pub struct RuleInput<'a> {
    /// The rule document.
    pub rule: &'a Rule,
    /// The platform (`sentinel`, `elastic`).
    pub platform: &'a str,
    /// The tenant's name, which the modifiers and the exclusions are keyed on.
    pub tenant: &'a str,
    /// The tenant's `setup` table (`Json::Null` for none): what an extraction
    /// reads of the tenant (Splunk's skew).
    pub setup: &'a Json,
    /// The platform's `[[modifiers]]`.
    pub modifiers: &'a Modifiers,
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

/// The language a platform's queries are in when the rule does not say.
///
/// SentinelOne's PowerQuery has no language of its own here: its rules are
/// streaming, so their shape is never read, and `Kql` stands for it (the
/// command line's choice too). The platforms without a backtest answer
/// `TideYaml`, which no plan reads.
fn default_language(platform: PlatformId) -> LanguageId {
    match platform {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender | PlatformId::SentinelOne => {
            LanguageId::Kql
        }
        PlatformId::Splunk => LanguageId::Spl,
        PlatformId::Crowdstrike => LanguageId::Cql,
        PlatformId::CarbonBlackCloud | PlatformId::Graylog => LanguageId::Lucene,
        PlatformId::Elastic => LanguageId::Esql,
        PlatformId::Exabeam => LanguageId::Exabeam,
        PlatformId::GoogleSecops => LanguageId::Yaral,
        PlatformId::Datadog => LanguageId::Datadog,
        PlatformId::Harfanglab | PlatformId::Sysdig | PlatformId::Bitdefender => {
            LanguageId::TideYaml
        }
    }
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
    let registry = crate::builtin();
    let backtester = registry
        .get(input.platform)
        .and_then(|found| found.backtester())
        .ok_or_else(|| PlanRuleError::Unsupported(format!("{platform} has no backtest")))?;

    let key = PlatformKey::from(platform);
    let sent = modifiers::rule_for_tenant(input.modifiers, &key, input.rule, input.tenant)
        .map_err(PlanRuleError::Modifiers)?;
    let block = sent.block(input.platform).cloned().unwrap_or(Json::Null);
    let extracted =
        extract::extract(platform, &block, input.setup).map_err(|error| match error {
            Unsupported::NotModelled(not_modelled) => PlanRuleError::NotModelled(not_modelled),
            other => PlanRuleError::Unsupported(other.to_string()),
        })?;

    // A rule the platform's own engine replays (Google SecOps' YARA-L) holds
    // no search: its plan is native, from the compiled rule.
    let (queries, language) = match rule_queries(&sent, input.platform) {
        Ok(found) => {
            let language = found
                .iter()
                .find_map(|query| query.language.as_deref().and_then(LanguageId::parse))
                .unwrap_or_else(|| default_language(platform));
            let texts = found
                .iter()
                .map(|query| LabeledText {
                    label: query.label.clone(),
                    text: query.text_for(input.tenant),
                })
                .collect();
            (texts, language)
        }
        Err(RuleQueryError::DetectionRule { .. }) => (Vec::new(), default_language(platform)),
        Err(error) => return Err(error.into()),
    };

    let texts: Vec<String> = queries.iter().map(|query| query.text.clone()).collect();
    let shape = shape_of(language, &texts);
    let rule_uuid = input
        .rule
        .data
        .get("metadata")
        .and_then(|metadata| metadata.get("uuid"))
        .and_then(Json::as_str)
        .unwrap_or_default();
    let planned = plan::plan(&PlanInput {
        extracted: &extracted,
        queries: &queries,
        language,
        shape,
        compiled: input.compiled,
        rule_uuid,
        window: input.window,
        now: input.now,
        limits: backtester.limits(),
        max_queries_per_rule: input.max_queries_per_rule,
        phases: input.phases,
        retention: input.retention,
        native_allowed: input.native_allowed,
    })?;
    Ok(RulePlan {
        extracted,
        plan: planned,
        queries,
        language,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let rule = rule(yaml);
        let window = window();
        plan_rule(&RuleInput {
            rule: &rule,
            platform,
            tenant: "lab",
            setup: &Json::Null,
            modifiers: &Modifiers::default(),
            compiled: &Json::Null,
            window: &window,
            now: "2026-12-04T01:00:00Z".parse().unwrap(),
            max_queries_per_rule: 200,
            phases: 1,
            retention: None,
            native_allowed: false,
        })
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
    fn a_rule_with_no_block_for_the_platform_says_so() {
        let error = plan_on(HEAD, "sentinel").unwrap_err();
        assert!(
            matches!(
                error,
                PlanRuleError::Query(RuleQueryError::NoBlock { .. })
                    | PlanRuleError::Unsupported(_)
                    | PlanRuleError::NotModelled(_)
            ),
            "{error:?}"
        );
    }

    #[test]
    fn the_default_language_of_each_platform_is_its_query_language() {
        let cases = [
            (PlatformId::Sentinel, LanguageId::Kql),
            (PlatformId::MicrosoftDefender, LanguageId::Kql),
            (PlatformId::SentinelOne, LanguageId::Kql),
            (PlatformId::Splunk, LanguageId::Spl),
            (PlatformId::Crowdstrike, LanguageId::Cql),
            (PlatformId::CarbonBlackCloud, LanguageId::Lucene),
            (PlatformId::Graylog, LanguageId::Lucene),
            (PlatformId::Elastic, LanguageId::Esql),
            (PlatformId::Exabeam, LanguageId::Exabeam),
            (PlatformId::GoogleSecops, LanguageId::Yaral),
            (PlatformId::Datadog, LanguageId::Datadog),
        ];
        for (platform, language) in cases {
            assert_eq!(default_language(platform), language, "{platform}");
        }
    }
}
