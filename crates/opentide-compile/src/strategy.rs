//! Status strategies: what a run deploys (`--strategy`), what a status maps to
//! (`deployment.toml` `[[statuses]]`), and which runs act on which rules.

use opentide_schema::FromNode;
use opentide_schema::configuration::checks::is_a_responders;
use opentide_schema::configuration::errors::{describe_error, model_errors};
use opentide_schema::configuration::models::DeploymentConfiguration;
use opentide_schema::configuration::resolve::Resolved;
pub use opentide_schema::configuration::types::StatusStrategy;
use opentide_schema::tree::{Node, Value};
use vstd::prelude::*;

/// The strategies a run deploys, in [`DEPLOYABLE`] order.
pub type RunStrategies = Vec<StatusStrategy>;

/// Whether a run with `run` acts on a rule whose status maps to `rule`
/// (`deploys`): a rule of the run's own strategy, or `UNIVERSAL`, when the
/// run is one that deploys ([`DEPLOYABLE`]); else a `RETIRING` rule, when the
/// run is `RELEASE`.
///
/// Proved (#2618): it is `deploys_spec`, the table of what each run acts on:
/// `PREVIEW` deploys `PREVIEW` and `UNIVERSAL`; `RELEASE` deploys `RELEASE`
/// and `UNIVERSAL` and retires `DISABLEMENT` and `DELETION`; nothing deploys
/// `INERT`.
#[verus_spec(r => ensures r == deploys_spec(rule, run))]
pub fn deploys(rule: StatusStrategy, run: StatusStrategy) -> bool {
    proof! {
        lemma_pair_holds(StatusStrategy::Preview, StatusStrategy::Release, run);
        lemma_pair_holds(StatusStrategy::Disablement, StatusStrategy::Deletion, rule);
    }
    if same(rule, run) || same(rule, StatusStrategy::Universal) {
        return contains(DEPLOYABLE.as_slice(), run);
    }
    same(run, StatusStrategy::Release) && contains(RETIRING.as_slice(), rule)
}

/// Whether `a` and `b` are the same strategy.
#[verus_spec(r => ensures r == (a == b))]
pub fn same(a: StatusStrategy, b: StatusStrategy) -> bool {
    matches!(
        (a, b),
        (StatusStrategy::Inert, StatusStrategy::Inert)
            | (StatusStrategy::Release, StatusStrategy::Release)
            | (StatusStrategy::Preview, StatusStrategy::Preview)
            | (StatusStrategy::Disablement, StatusStrategy::Disablement)
            | (StatusStrategy::Deletion, StatusStrategy::Deletion)
            | (StatusStrategy::Universal, StatusStrategy::Universal)
    )
}

/// Whether `list` holds `strategy` (`holds`).
#[verus_spec(r => ensures r == holds(list@, strategy))]
pub fn contains(list: &[StatusStrategy], strategy: StatusStrategy) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= list.len(),
            forall|j: int| 0 <= j < i ==> list@[j] != strategy,
        decreases list.len() - i,
    ))]
    while i < list.len() {
        if same(list[i], strategy) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a strategy is one a `RELEASE` run retires: `DISABLEMENT` or
/// `DELETION`.
#[verus_spec(r =>
    ensures
        r == (strategy == StatusStrategy::Disablement || strategy == StatusStrategy::Deletion),
)]
pub fn retiring(strategy: StatusStrategy) -> bool {
    matches!(
        strategy,
        StatusStrategy::Disablement | StatusStrategy::Deletion
    )
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// opentide-schema's `StatusStrategy`: a plain enum of six variants, read by
/// its variants. Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExStatusStrategy(StatusStrategy);

/// What a run deploys, and what a tenant accepts: `--strategy` and a tenant's
/// `strategies` take only these, in this order.
pub exec const DEPLOYABLE: [StatusStrategy; 2]
    ensures
        DEPLOYABLE@ == seq![StatusStrategy::Preview, StatusStrategy::Release],
{
    let deployable = [StatusStrategy::Preview, StatusStrategy::Release];
    assert(deployable@ =~= seq![StatusStrategy::Preview, StatusStrategy::Release]);
    deployable
}

/// The strategies a `RELEASE` run retires.
pub exec const RETIRING: [StatusStrategy; 2]
    ensures
        RETIRING@ == seq![StatusStrategy::Disablement, StatusStrategy::Deletion],
{
    let retiring = [StatusStrategy::Disablement, StatusStrategy::Deletion];
    assert(retiring@ =~= seq![StatusStrategy::Disablement, StatusStrategy::Deletion]);
    retiring
}

/// Which runs act on which rules, as `deployment.toml`'s statuses mean them:
/// a `PREVIEW` run deploys `PREVIEW` and `UNIVERSAL` rules; a `RELEASE` run
/// deploys `RELEASE` and `UNIVERSAL` rules and retires `DISABLEMENT` and
/// `DELETION` ones; no other run acts, and no run acts on `INERT`.
pub open spec fn deploys_spec(rule: StatusStrategy, run: StatusStrategy) -> bool {
    match run {
        StatusStrategy::Preview => rule == StatusStrategy::Preview || rule
            == StatusStrategy::Universal,
        StatusStrategy::Release => rule == StatusStrategy::Release || rule
            == StatusStrategy::Universal || rule == StatusStrategy::Disablement || rule
            == StatusStrategy::Deletion,
        _ => false,
    }
}

/// Whether one of two strategies is `strategy`.
proof fn lemma_pair_holds(a: StatusStrategy, b: StatusStrategy, strategy: StatusStrategy)
    ensures
        holds(seq![a, b], strategy) <==> (strategy == a || strategy == b),
{
    let pair = seq![a, b];
    if strategy == a {
        assert(pair[0] == a);
    }
    if strategy == b {
        assert(pair[1] == b);
    }
}

/// Whether `list` holds `strategy`.
pub open spec fn holds(list: Seq<StatusStrategy>, strategy: StatusStrategy) -> bool {
    exists|i: int| 0 <= i < list.len() && list[i] == strategy
}

} // verus!

/// The run strategies that act on a rule whose status maps to `rule`.
pub fn deployed_by(rule: StatusStrategy) -> RunStrategies {
    DEPLOYABLE
        .into_iter()
        .filter(|run| deploys(rule, *run))
        .collect()
}

/// Why a name is not a strategy a run takes, and what to pass instead.
fn not_a_run_strategy(name: &str) -> Option<&'static str> {
    Some(match name {
        "UNIVERSAL" => {
            "UNIVERSAL is a status strategy that both PREVIEW and RELEASE runs deploy; pass \
             PREVIEW or RELEASE"
        }
        "DISABLEMENT" => {
            "a RELEASE run disables the changed rules whose status maps to DISABLEMENT; pass \
             RELEASE"
        }
        "DELETION" => {
            "a RELEASE run deletes the changed rules whose status maps to DELETION; pass RELEASE"
        }
        "INERT" => "rules whose status maps to INERT are never deployed",
        "FULL" => {
            "deployment plans were removed in 0.17.0; pass --strategy PREVIEW --strategy \
             RELEASE --all to deploy every rule"
        }
        "ALWAYS" => {
            "deployment plans were removed in 0.17.0; a tenant lists the strategies it accepts \
             in 'strategies'"
        }
        "MANUAL" => {
            "deployment plans were removed in 0.17.0; a tenant that only takes the rules naming \
             it sets 'manual = true'"
        }
        "DEBUG" => "deployment plans were removed in 0.17.0; pass PREVIEW or RELEASE",
        _ => return None,
    })
}

/// The configured statuses, in `[[statuses]]` order: each name with the
/// strategy it maps to.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Statuses(pub Vec<(String, StatusStrategy)>, pub Option<String>);

/// Why `deployment.toml` does not match its model: every failing key, in
/// the words a configuration check uses ([`describe_error`]), never a value. A
/// `[[responders]]` entry's fault is a warning there and none here.
pub fn deployment_error(deployment: Node<'_>) -> Option<String> {
    let mut cx = opentide_schema::from_node::Context::new();
    let _ = DeploymentConfiguration::from_node(deployment, &mut cx);
    let lines: Vec<String> = model_errors(&cx.into_errors())
        .into_iter()
        .filter(|error| !is_a_responders(&error.path))
        .map(|error| {
            let message = describe_error(error.kind, &error.message);
            let place = if error.path.is_empty() {
                "(document)".to_owned()
            } else {
                error.path.join(".")
            };
            format!("{place}: {message}")
        })
        .collect();
    (!lines.is_empty()).then(|| format!("deployment.toml is invalid: {}", lines.join("; ")))
}

impl Statuses {
    /// The statuses of a resolved configuration (`deployment.statuses`). When
    /// `deployment.toml` does not match its model, every lookup fails with
    /// why (`deployment.toml is invalid: ...`), so no rule is planned under
    /// a configuration that does not read.
    pub fn from_resolved(resolved: &Resolved) -> Self {
        let mut statuses = Vec::new();
        let Some(deployment) = resolved.get("deployment") else {
            return Self(statuses, None);
        };
        let invalid = deployment_error(deployment);
        let Some(Value::Seq(entries)) = deployment.get("statuses").map(Node::value) else {
            return Self(statuses, invalid);
        };
        for entry in entries {
            let name = entry.get("name").and_then(Node::as_str);
            let strategy = entry
                .get("strategy")
                .and_then(Node::as_str)
                .and_then(StatusStrategy::from_name);
            if let (Some(name), Some(strategy)) = (name, strategy) {
                statuses.push((name.to_owned(), strategy));
            }
        }
        Self(statuses, invalid)
    }

    /// The strategy `status` maps to, or the error naming the
    /// statuses there are.
    pub fn strategy(&self, status: &str) -> Result<StatusStrategy, StatusError> {
        if let Some(invalid) = &self.1 {
            return Err(StatusError::Invalid(invalid.clone()));
        }
        self.0
            .iter()
            .find(|(name, _)| name == status)
            .map(|(_, strategy)| *strategy)
            .ok_or_else(|| {
                let available: Vec<&str> = self.0.iter().map(|(name, _)| name.as_str()).collect();
                StatusError::Unknown(format!(
                    "Status {status:?} is not defined in deployment configuration. Available \
                     statuses: {}.",
                    available.join(", ")
                ))
            })
    }

    /// The status names, in order, whose strategy one of `runs` deploys.
    pub fn deployed_by(&self, runs: &[StatusStrategy]) -> Vec<&str> {
        self.0
            .iter()
            .filter(|(_, strategy)| runs.iter().any(|run| deploys(*strategy, *run)))
            .map(|(name, _)| name.as_str())
            .collect()
    }
}

/// Why a status has no strategy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatusError {
    /// `deployment.toml` does not match its model.
    Invalid(String),
    /// The status is not configured.
    Unknown(String),
}

impl std::fmt::Display for StatusError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid(message) | Self::Unknown(message) => f.write_str(message),
        }
    }
}

impl std::error::Error for StatusError {}

/// A `--strategy` value that names no deployable strategy
/// ([`parse_strategies`]). The text says what to pass instead.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{message}")]
#[non_exhaustive]
pub struct StrategyError {
    /// The value, as passed, trimmed.
    pub value: String,
    /// What to pass instead, with what the value was (a removed plan, a
    /// status name).
    pub message: String,
}

/// Whether `--strategy` values name no strategy: there are none, or they are
/// blanks and commas, as an unset variable of a CI job leaves them.
pub fn names_none<S: AsRef<str>>(values: &[S]) -> bool {
    values
        .iter()
        .all(|value| value.as_ref().split(',').all(|part| part.trim().is_empty()))
}

/// Reads `--strategy` values (`parse_strategies`): `PREVIEW` and `RELEASE`, in
/// any case, comma-separated or repeated; anything else is refused with what to
/// pass, a configured status name answered with the strategy it maps to, and so
/// are values that name none (no value at all reads as no strategy).
/// `source` names the option in the message (`--strategy`).
pub fn parse_strategies<S: AsRef<str>>(
    values: &[S],
    statuses: &Statuses,
    source: &str,
) -> Result<RunStrategies, StrategyError> {
    let allowed = || DEPLOYABLE.map(StatusStrategy::name).join(" or ");
    if !values.is_empty() && names_none(values) {
        let typed: Vec<&str> = values.iter().map(|value| value.as_ref().trim()).collect();
        let value = typed.join(",");
        let message = format!("{source} {value:?} names no strategy. Use {}", allowed());
        return Err(StrategyError { value, message });
    }
    let mut chosen = Vec::new();
    for raw in values {
        for part in raw.as_ref().split(',') {
            let trimmed = part.trim();
            let name = trimmed.to_uppercase();
            if name.is_empty() {
                continue;
            }
            if let Some(member) = StatusStrategy::from_name(&name)
                && DEPLOYABLE.contains(&member)
            {
                chosen.push(member);
                continue;
            }
            let mut hints = vec![format!(
                "{source} {trimmed:?} is not a deployable strategy. Use {}",
                allowed()
            )];
            if name == "STAGING" || name == "PRODUCTION" {
                hints.push(format!(
                    "{name} was a deployment plan, removed in 0.17.0: pass {}",
                    if name == "STAGING" {
                        "PREVIEW"
                    } else {
                        "RELEASE"
                    }
                ));
            } else if let Some(hint) = not_a_run_strategy(&name) {
                hints.push(hint.to_owned());
            }
            if let Some((_, mapped)) = statuses
                .0
                .iter()
                .find(|(status, _)| status.to_uppercase() == name)
            {
                let runs = deployed_by(*mapped);
                let mut hint = format!(
                    "{name} is also a configured status name; it maps to {}",
                    mapped.name()
                );
                if runs.is_empty() {
                    hint.push_str(", which no run deploys");
                } else {
                    let names: Vec<&str> = runs.iter().map(|run| run.name()).collect();
                    hint.push_str(&format!(", which a {} run deploys", names.join(" or ")));
                }
                hints.push(hint);
            }
            return Err(StrategyError {
                value: trimmed.to_owned(),
                message: hints.join(". "),
            });
        }
    }
    Ok(DEPLOYABLE
        .into_iter()
        .filter(|strategy| chosen.contains(strategy))
        .collect())
}

/// The variable that named a deployment plan, removed in 0.17.0.
pub const REMOVED_PLAN_ENV: &str = "DEPLOYMENT_PLAN";

/// The error for `--plan` (`option`) or `DEPLOYMENT_PLAN`, naming the
/// replacement (`removed_plan_message`).
pub fn removed_plan_message(value: Option<&str>, option: bool) -> String {
    let place = if option { "--plan" } else { REMOVED_PLAN_ENV };
    let replacement = match value.unwrap_or_default().trim().to_uppercase().as_str() {
        "STAGING" => "--strategy PREVIEW",
        "PRODUCTION" => "--strategy RELEASE",
        "FULL" => "--strategy PREVIEW --strategy RELEASE --all",
        _ => "--strategy PREVIEW or --strategy RELEASE",
    };
    let unset = if option {
        String::new()
    } else {
        format!(" Unset {REMOVED_PLAN_ENV}.")
    };
    format!(
        "{place} was removed in 0.17.0: a run now says which status strategy it deploys. Use \
         {replacement}.{unset} See 'opentide deploy --help'."
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use StatusStrategy::{Deletion, Disablement, Inert, Preview, Release, Universal};

    fn statuses() -> Statuses {
        Statuses(
            vec![
                ("DEVELOPMENT".into(), Preview),
                ("STAGING".into(), Preview),
                ("PRODUCTION".into(), Release),
                ("DISABLED".into(), Disablement),
                ("REMOVED".into(), Deletion),
                ("DESIGN".into(), Inert),
            ],
            None,
        )
    }

    #[test]
    fn each_run_acts_on_its_strategies() {
        assert!(deploys(Preview, Preview));
        assert!(deploys(Universal, Preview));
        assert!(deploys(Universal, Release));
        assert!(deploys(Disablement, Release));
        assert!(!deploys(Disablement, Preview));
        assert!(!deploys(Inert, Release));
        assert!(!deploys(Release, Preview));
        assert_eq!(deployed_by(Universal), vec![Preview, Release]);
        assert!(deployed_by(Inert).is_empty());
    }

    #[test]
    fn strategies_parse_in_deployable_order() {
        let parsed = parse_strategies(&["release", "PREVIEW,"], &statuses(), "--strategy");
        assert_eq!(parsed, Ok(vec![Preview, Release]));
    }

    #[test]
    fn values_that_name_no_strategy_are_refused_and_no_value_is_not() {
        let read = |values: &[&str]| parse_strategies(values, &statuses(), "--strategy");
        assert_eq!(read(&[]), Ok(vec![]));
        assert_eq!(read(&["", "RELEASE"]), Ok(vec![Release]));
        for values in [&[""][..], &[","], &[" ", ", "]] {
            let error = read(values).unwrap_err();
            assert!(
                error
                    .message
                    .ends_with("names no strategy. Use PREVIEW or RELEASE"),
                "{error}"
            );
        }
        assert_eq!(
            read(&["", " , "]).unwrap_err().to_string(),
            "--strategy \",,\" names no strategy. Use PREVIEW or RELEASE"
        );
    }

    #[test]
    fn a_status_name_is_answered_with_its_strategy() {
        let error = parse_strategies(&["STAGING"], &statuses(), "--strategy").unwrap_err();
        assert_eq!(error.value, "STAGING");
        assert_eq!(
            error.to_string(),
            "--strategy \"STAGING\" is not a deployable strategy. Use PREVIEW or RELEASE. STAGING \
             was a deployment plan, removed in 0.17.0: pass PREVIEW. STAGING is also a \
             configured status name; it maps to PREVIEW, which a PREVIEW run deploys"
        );
        let error = parse_strategies(&[" design"], &statuses(), "--strategy").unwrap_err();
        assert_eq!(error.value, "design");
        assert!(error.message.ends_with(
            "DESIGN is also a configured status name; it maps to INERT, which no run deploys"
        ));
        let error = parse_strategies(&["UNIVERSAL"], &statuses(), "--strategy").unwrap_err();
        assert!(
            error
                .message
                .contains("both PREVIEW and RELEASE runs deploy")
        );
    }

    #[test]
    fn a_status_maps_to_its_strategy() {
        assert_eq!(statuses().strategy("PRODUCTION"), Ok(Release));
        assert!(
            statuses()
                .strategy("NOPE")
                .unwrap_err()
                .to_string()
                .starts_with("Status \"NOPE\" is not defined")
        );
        let mut invalid = statuses();
        invalid.1 = Some("deployment.toml is invalid: x: unknown key".into());
        assert_eq!(
            invalid.strategy("PRODUCTION").unwrap_err().to_string(),
            "deployment.toml is invalid: x: unknown key"
        );
        assert_eq!(
            statuses().deployed_by(&[Preview]),
            vec!["DEVELOPMENT", "STAGING"]
        );
    }

    #[test]
    fn the_removed_plan_names_its_replacement() {
        assert_eq!(
            removed_plan_message(Some("full"), true),
            "--plan was removed in 0.17.0: a run now says which status strategy it deploys. Use \
             --strategy PREVIEW --strategy RELEASE --all. See 'opentide deploy --help'."
        );
        assert!(removed_plan_message(None, false).contains(" Unset DEPLOYMENT_PLAN."));
    }

    #[test]
    fn a_retired_name_says_what_to_pass() {
        let hint = |name: &str| {
            parse_strategies(&[name], &statuses(), "--strategy")
                .unwrap_err()
                .to_string()
        };
        for (name, says) in [
            ("universal", "both PREVIEW and RELEASE runs deploy"),
            ("DISABLEMENT", "disables the changed rules"),
            ("deletion", "deletes the changed rules"),
            ("INERT", "never deployed"),
            ("full", "--strategy PREVIEW --strategy RELEASE --all"),
            ("ALWAYS", "lists the strategies it accepts"),
            ("manual", "sets 'manual = true'"),
            ("debug", "pass PREVIEW or RELEASE"),
            (
                "PRODUCTION",
                "PRODUCTION was a deployment plan, removed in 0.17.0: pass RELEASE",
            ),
        ] {
            let error = hint(name);
            assert!(
                error.starts_with(&format!(
                    "--strategy {name:?} is not a deployable strategy. Use PREVIEW or RELEASE. "
                )),
                "{error}"
            );
            assert!(error.contains(says), "{name}: {error}");
        }
        // A status no run deploys says so.
        assert!(hint("design").ends_with("it maps to INERT, which no run deploys"));
        assert!(hint("removed").ends_with("it maps to DELETION, which a RELEASE run deploys"));
        assert_eq!(
            hint("nothing"),
            "--strategy \"nothing\" is not a deployable strategy. Use PREVIEW or RELEASE"
        );
    }

    #[test]
    fn an_invalid_deployment_names_each_key() {
        let document = opentide_schema::node::load(
            "statuses:\n- name: A\n  strategy: PREVIEW\n  colour: red\n- strategy: RELEASE\n",
        )
        .unwrap();
        let error = deployment_error(document.root_node().unwrap()).unwrap();
        assert!(error.starts_with("deployment.toml is invalid: "), "{error}");
        assert!(error.contains("statuses.0.colour: unknown key"), "{error}");
        assert!(
            error.contains("statuses.1.name: required key is missing"),
            "{error}"
        );
        let valid = opentide_schema::node::load(
            "statuses:\n- name: A\n  description: d\n  strategy: PREVIEW\n",
        )
        .unwrap();
        assert_eq!(deployment_error(valid.root_node().unwrap()), None);
        // `validate` warns about a responder, so a run goes on.
        let responders =
            "statuses:\n- name: A\n  description: d\n  strategy: PREVIEW\nresponders:\n- naem: a\n";
        let warned = opentide_schema::node::load(responders).unwrap();
        assert_eq!(deployment_error(warned.root_node().unwrap()), None);
        let both = opentide_schema::node::load(&format!("{responders}colour: red\n")).unwrap();
        assert_eq!(
            deployment_error(both.root_node().unwrap()).unwrap(),
            "deployment.toml is invalid: colour: unknown key"
        );
        let invalid = Statuses(Vec::new(), Some(error.clone()));
        assert_eq!(
            invalid.strategy("A"),
            Err(StatusError::Invalid(error.clone()))
        );
        assert_eq!(StatusError::Invalid(error.clone()).to_string(), error);
    }
}
