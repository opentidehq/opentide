//! sysdig-1.1's preflight (RFC 0028, #3451): what deploy checks before any
//! write for a rule on a tenant, and what `opentide doctor --live` checks of
//! a tenant setup, each from the run's one policy listing.
//!
//! Sysdig has no dry run (`?dryRun=true` still creates the rule), so the
//! checks a deploy can make are made before the first write:
//!
//! 1. each desired policy exists ([`POLICY_MISSING`]);
//! 2. its `type` is the policy type of the rule's source
//!    ([`POLICY_TYPE_MISMATCH`]);
//! 3. it is not Sysdig-managed ([`POLICY_MANAGED`]): `isDefault` is `true`
//!    or `templateId` is not 0;
//! 4. before a create, the rule name is free ([`RULE_NAME_TAKEN`]): no rule
//!    that is not a tuning, and not the one bound in deployment state, holds
//!    it (`GET /api/secure/rules/groups?name=`).
//!
//! A desired policy that is not `enabled` is the warning
//! [`POLICY_DISABLED`]: the rule deploys into it, but raises no event there.
//!
//! Everything here is pure: the requests are the client's.

use std::collections::BTreeSet;

use opentide_compile::Json;
use opentide_compile::json::Object;

use super::{ApiError, PolicyRef};

/// The code of a desired policy the tenant does not have.
pub const POLICY_MISSING: &str = opentide_core::codes::SYSDIG_POLICY_MISSING;

/// The code of a desired policy whose type is not the one the rule's source
/// joins.
pub const POLICY_TYPE_MISMATCH: &str = opentide_core::codes::SYSDIG_POLICY_TYPE_MISMATCH;

/// The code of a desired policy Sysdig manages, which cannot take a custom
/// rule. The editor reports the same code from a snapshot.
pub const POLICY_MANAGED: &str = opentide_core::codes::SYSDIG_POLICY_MANAGED;

/// The code (a warning) of a tenant setup's policy whose name on the tenant
/// is not its label.
pub const POLICY_RENAMED: &str = "sysdig_policy_renamed";

/// The code of a rule name another rule already has on the tenant.
pub const RULE_NAME_TAKEN: &str = "sysdig_rule_name_taken";

/// The code (a warning) of a desired policy that is not enabled: the rule
/// deploys into it but raises no event there. The editor reports the same
/// code from a snapshot.
pub const POLICY_DISABLED: &str = opentide_core::codes::SYSDIG_POLICY_DISABLED;

/// Whether *policy* is switched off on the tenant: its `enabled` is `false`.
/// A policy listed without `enabled` is taken as enabled.
fn switched_off(policy: &Object) -> bool {
    policy.get("enabled") == Some(&Json::Bool(false))
}

/// A [`POLICY_DISABLED`] message for each desired policy of *wanted* that
/// *listed* holds switched off, on *tenant*.
pub(super) fn disabled(listed: &[Object], wanted: &[PolicyRef], tenant: &str) -> Vec<String> {
    wanted
        .iter()
        .filter_map(|wanted| find(listed, wanted))
        .filter(|policy| switched_off(policy))
        .map(|policy| {
            format!(
                "{} is disabled on tenant {tenant}: the rule joins it, but raises no event \
                 there until the policy is enabled",
                shown(policy)
            )
        })
        .collect()
}

/// Whether Sysdig manages *policy*: its `isDefault` is `true`, or its
/// `templateId` is a number other than 0 (sysdig-1.1, Preflight).
pub(super) fn managed(policy: &Object) -> bool {
    policy.get("isDefault").is_some_and(Json::is_true)
        || policy
            .get("templateId")
            .and_then(Json::as_i64)
            .is_some_and(|template| template != 0)
}

/// The listed policy *wanted* names, by id; the last listed wins, as
/// [`super::named`] finds it.
pub(super) fn find<'p>(listed: &'p [Object], wanted: &PolicyRef) -> Option<&'p Object> {
    let PolicyRef::Id(id) = wanted;
    listed
        .iter()
        .rev()
        .find(|held| held.get("id").and_then(Json::as_i64) == Some(*id))
}

/// *wanted*, for a message: `policy 101`.
fn described(wanted: &PolicyRef) -> String {
    let PolicyRef::Id(id) = wanted;
    format!("policy {id}")
}

/// A listed policy, for a message: `policy 101 ('Name')`.
fn shown(policy: &Object) -> String {
    let id = policy.get("id").map(Json::to_text).unwrap_or_default();
    match policy.get("name").and_then(Json::as_str) {
        Some(name) => format!("policy {id} ('{name}')"),
        None => format!("policy {id}"),
    }
}

/// A listed policy's `type`, empty when it has none.
fn kind(policy: &Object) -> &str {
    policy
        .get("type")
        .and_then(Json::as_str)
        .unwrap_or_default()
}

/// One problem of one policy: its code and what it is.
type Problem = (&'static str, String);

/// The first problem of the desired policy *wanted* for a rule of *source*
/// (whose policy type is *expected*, `None` for a source outside the
/// registry), in the preflight's order: missing, type, managed.
fn problem(
    listed: &[Object],
    wanted: &PolicyRef,
    source: &str,
    expected: Option<&str>,
) -> Option<Problem> {
    let Some(policy) = find(listed, wanted) else {
        return Some((
            POLICY_MISSING,
            format!("{} is not on the tenant", described(wanted)),
        ));
    };
    let held = kind(policy);
    if expected != Some(held) {
        let wants = expected.map_or_else(
            || format!("source '{source}' joins no policy type"),
            |expected| format!("a '{source}' rule joins a '{expected}' policy"),
        );
        let has = if held.is_empty() {
            "has no type".to_owned()
        } else {
            format!("is a '{held}' policy")
        };
        return Some((
            POLICY_TYPE_MISMATCH,
            format!("{} {has}, and {wants}", shown(policy)),
        ));
    }
    managed(policy).then(|| {
        (
            POLICY_MANAGED,
            format!(
                "{} is Sysdig-managed (isDefault, or a templateId other than 0), and takes no \
                 custom rule",
                shown(policy)
            ),
        )
    })
}

/// The preflight's policy checks for a rule of *source* that joins
/// *wanted*, on *tenant*'s *listed* policies: `Ok` when each exists, has the
/// policy type of the source, and is not Sysdig-managed. Otherwise the
/// failure carries the code of the first policy's problem, and its message
/// names every problem.
///
/// # Errors
///
/// [`POLICY_MISSING`], [`POLICY_TYPE_MISMATCH`] or [`POLICY_MANAGED`].
pub(super) fn check_policies(
    listed: &[Object],
    wanted: &[PolicyRef],
    source: &str,
    tenant: &str,
) -> Result<(), ApiError> {
    let expected = opentide_core::sysdig::policy_type(source);
    let problems: Vec<Problem> = wanted
        .iter()
        .filter_map(|wanted| problem(listed, wanted, source, expected))
        .collect();
    let Some((code, _)) = problems.first() else {
        return Ok(());
    };
    let listed: Vec<&str> = problems.iter().map(|(_, text)| text.as_str()).collect();
    Err(ApiError {
        code,
        status: None,
        message: format!(
            "preflight on tenant {tenant}: {}; nothing was written. Name a policy of the \
             tenant that has the type the rule's source joins and that Sysdig does not manage, \
             in the block's or the tenant's policies",
            listed.join("; ")
        ),
    })
}

/// The rules of a rule-name answer (`GET /api/secure/rules/groups?name=`):
/// the objects of its list; `None` when it is not a list.
pub(super) fn rules_of(answer: &Json) -> Option<Vec<&Object>> {
    match answer {
        Json::Array(items) => Some(items.iter().filter_map(Json::as_object).collect()),
        _ => None,
    }
}

/// The preflight's name check (sysdig-1.1): `Ok` when none of *rules* is a
/// rule named *name* that is not a tuning (`details.append`) and is not the
/// rule *bound* in deployment state.
///
/// # Errors
///
/// [`RULE_NAME_TAKEN`], naming each rule that holds the name.
pub(super) fn check_name(
    rules: &[&Object],
    name: &str,
    bound: Option<&str>,
    tenant: &str,
) -> Result<(), ApiError> {
    let holders: Vec<String> = rules
        .iter()
        .filter(|rule| rule.get("name").and_then(Json::as_str) == Some(name))
        .filter(|rule| {
            !rule
                .get("details")
                .and_then(|details| details.get("append"))
                .is_some_and(Json::is_true)
        })
        .filter_map(|rule| {
            let id = rule.get("id").map(Json::to_text)?;
            (Some(id.as_str()) != bound).then(|| match rule.get("origin").and_then(Json::as_str) {
                Some("Sysdig") => format!("{id} (Sysdig's own)"),
                Some(origin) if !origin.is_empty() => format!("{id} (origin {origin})"),
                _ => id,
            })
        })
        .collect();
    if holders.is_empty() {
        return Ok(());
    }
    Err(ApiError {
        code: RULE_NAME_TAKEN,
        status: None,
        message: format!(
            "preflight on tenant {tenant}: the rule name '{name}' is taken by rule {}; nothing \
             was written. Rename the block's rule, or, if that rule is this one, record its \
             id in deployment state",
            holders.join(", ")
        ),
    })
}

/// Whether *rule* is a tuning: its `details.append` is `true`.
pub(super) fn appends(rule: &Object) -> bool {
    rule.get("details")
        .and_then(|details| details.get("append"))
        .is_some_and(Json::is_true)
}

/// The rules of a rule-name lookup's answer, strictly: the objects of its
/// list, `None` unless the answer is a list of objects that each have an
/// `id` (an integer, or a string that is not blank) and a `tags` list (a lookup that cannot name and mark every rule is
/// not read as "no match").
pub(super) fn identified_rules(answer: &Json) -> Option<Vec<&Object>> {
    let Json::Array(items) = answer else {
        return None;
    };
    items
        .iter()
        .map(|item| {
            item.as_object().filter(|rule| {
                identifies(rule.get("id")) && matches!(rule.get("tags"), Some(Json::Array(_)))
            })
        })
        .collect()
}

/// The rules of a rule-name lookup's answer as a retire reads them
/// (sysdig-1.25, Retire one rule): each one's id as text, its name when it
/// has one, and the object; `None` unless the answer is a list of objects
/// that each have an `id` ([`identifies`]) and no `name` but a string (a
/// rule that cannot be matched is not read as "no other rule"). No `tags`
/// are asked for.
pub(super) fn named_rules(answer: &Json) -> Option<Vec<(String, Option<&str>, &Object)>> {
    let Json::Array(items) = answer else {
        return None;
    };
    items
        .iter()
        .map(|item| {
            let rule = item.as_object()?;
            let id = rule.get("id").filter(|id| identifies(Some(id)))?;
            let name = match rule.get("name") {
                Some(name) => Some(name.as_str()?),
                None => None,
            };
            Some((id.to_text(), name, rule))
        })
        .collect()
}

/// Whether *id* names a rule: an integer, or a string that is not blank.
fn identifies(id: Option<&Json>) -> bool {
    match id {
        Some(Json::Str(text)) => !text.trim().is_empty(),
        Some(Json::Int(_) | Json::UInt(_)) => true,
        _ => false,
    }
}

/// Whether *rule* carries the marker tag *marker*: a whole element of its
/// `tags`, equal to it once trimmed, in exact case (deploy writes the uuid in
/// lower case; sysdig-1.1, Pull-request staging). A longer or a shorter value,
/// another case, and a marker inside another tag are not it.
pub(super) fn carries(rule: &Object, marker: &str) -> bool {
    matches!(rule.get("tags"), Some(Json::Array(tags))
        if tags.iter().filter_map(Json::as_str).any(|tag| tag.trim() == marker))
}

/// Whether *rule* is a rule of Sysdig's own (`origin` `Sysdig`).
pub(super) fn sysdig_own(rule: &Object) -> bool {
    rule.get("origin").and_then(Json::as_str) == Some("Sysdig")
}

/// The ids of the rules of a rule-name answer that deploy may adopt for the
/// block named *name* whose marker tag is *marker* (sysdig-1.1, Pull-request
/// staging, "What is adopted"), in answer order: named exactly as the block
/// (case and white space included), carrying the marker or in *displaced* (the
/// rule's own ids, by its record), not Sysdig's own (`origin`), not a tuning
/// (`details.append`), and not bound to another rule (*elsewhere*, the ids
/// bound on the tenant in any shard or record).
pub(super) fn candidates(
    rules: &[&Object],
    name: &str,
    marker: &str,
    displaced: &BTreeSet<&str>,
    elsewhere: &BTreeSet<String>,
) -> Vec<String> {
    rules
        .iter()
        .filter(|rule| {
            rule.get("name").and_then(Json::as_str) == Some(name)
                && !sysdig_own(rule)
                && !appends(rule)
        })
        .filter_map(|rule| Some((rule, rule.get("id")?.to_text())))
        .filter(|(rule, id)| carries(rule, marker) || displaced.contains(id.as_str()))
        .map(|(_, id)| id)
        .filter(|id| !elsewhere.contains(id))
        .collect()
}

/// The ids of the custom tunings (`details.append`, `origin` not `Sysdig`)
/// of the rule *name* among *rules*.
pub(super) fn custom_tunings(rules: &[&Object], name: &str) -> Vec<String> {
    rules
        .iter()
        .filter(|rule| {
            rule.get("name").and_then(Json::as_str) == Some(name)
                && appends(rule)
                && !sysdig_own(rule)
        })
        .filter_map(|rule| rule.get("id").map(Json::to_text))
        .collect()
}

/// The preflight of a tuning with no binding (sysdig-1.1, Pull-request
/// staging, "A tuning carries no marker and is never adopted"): `Ok` when no
/// custom tuning (`details.append`, `origin` not `Sysdig`) is named *name*
/// that no binding names (*elsewhere*), since by name alone deploy cannot tell
/// its own earlier tuning from a hand-made one.
///
/// # Errors
///
/// [`RULE_NAME_TAKEN`], naming the ids of those tunings.
pub(super) fn check_tuning_name(
    rules: &[&Object],
    name: &str,
    elsewhere: &BTreeSet<String>,
    tenant: &str,
) -> Result<(), ApiError> {
    let mut holders = custom_tunings(rules, name);
    holders.retain(|id| !elsewhere.contains(id));
    if holders.is_empty() {
        return Ok(());
    }
    Err(ApiError {
        code: RULE_NAME_TAKEN,
        status: None,
        message: format!(
            "preflight on tenant {tenant}: the tuning of rule '{name}' cannot be told from the \
             custom tuning(s) {} of that name, which no deployment state binds as a tuning, and a tuning \
             carries no opentide marker; nothing was written. Record the right id in deployment \
             state, or delete the tuning in Sysdig",
            holders.join(", ")
        ),
    })
}

/// Whether a compiled *body* holds an exception opentide wrote for an
/// exclusion (`opentide_<name>`) that compares with `glob`.
pub(super) fn globs_exclusions(body: &[u8]) -> bool {
    let Ok(body) = serde_json::from_slice::<serde_json::Value>(body) else {
        return false;
    };
    let exceptions = body["details"]["exceptions"].as_array();
    exceptions.into_iter().flatten().any(|exception| {
        let ours = exception["name"]
            .as_str()
            .is_some_and(|name| name.starts_with("opentide_"));
        let mut comps = exception["comps"].as_array().into_iter().flatten();
        ours && comps.any(|comp| comp == "glob")
    })
}

/// `Ok` when none of *rules*, but for the tunings, is a `windows` rule named
/// *name*, which matches no `glob` an exclusion compiles to.
///
/// # Errors
///
/// `exclusion_operator_unsupported`, saying to sync the snapshot.
pub(super) fn check_exclusions(
    rules: &[&Object],
    name: &str,
    tenant: &str,
) -> Result<(), ApiError> {
    let windows = rules.iter().any(|rule| {
        let details = rule.get("details");
        let detail = |key: &str| details.and_then(|details| details.get(key));
        rule.get("name").and_then(Json::as_str) == Some(name)
            && !matches!(detail("append"), Some(Json::Bool(true)))
            && detail("source").and_then(Json::as_str) == Some("windows")
    });
    if !windows {
        return Ok(());
    }
    Err(ApiError {
        code: opentide_core::codes::EXCLUSION_OPERATOR_UNSUPPORTED,
        status: None,
        message: format!(
            "preflight on tenant {tenant}: the rule '{name}' is a windows one, where the \
             exclusions of its tuning would exclude nothing as they are compiled; nothing was \
             written. Run `opentide sync sysdig`, then compare text with `contains`"
        ),
    })
}

/// One policy a tenant setup lists, and its `name` label.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetupPolicy {
    /// The policy.
    pub policy: PolicyRef,
    /// The label the setup gives it (`name`), if any.
    pub label: Option<String>,
}

/// One finding of [`audit`].
pub use crate::connector::SetupFinding as Finding;

/// What `opentide doctor --live` finds of a tenant setup's *policies* on the
/// tenant's *listed* policies (sysdig-1.1, Tenant setup): each exists, is not
/// Sysdig-managed, is enabled (else the warning [`POLICY_DISABLED`]), and
/// carries its `name` label (else the warning [`POLICY_RENAMED`]). A policy
/// of any type passes: a rule joins it only when its source has that type.
/// Empty: every policy passed.
pub fn audit(listed: &[Object], policies: &[SetupPolicy]) -> Vec<Finding> {
    let mut found = Vec::new();
    for entry in policies {
        let error = |code, message| Finding {
            code,
            error: true,
            message,
        };
        let Some(policy) = find(listed, &entry.policy) else {
            found.push(error(
                POLICY_MISSING,
                format!("{} is not on the tenant", described(&entry.policy)),
            ));
            continue;
        };
        if switched_off(policy) {
            found.push(Finding {
                code: POLICY_DISABLED,
                error: false,
                message: format!(
                    "{} is disabled: a rule joins it, but raises no event there until it is \
                     enabled",
                    shown(policy)
                ),
            });
        }
        if managed(policy) {
            found.push(error(
                POLICY_MANAGED,
                format!(
                    "{} is Sysdig-managed (isDefault, or a templateId other than 0), and takes \
                     no custom rule",
                    shown(policy)
                ),
            ));
        }
        let name = policy
            .get("name")
            .and_then(Json::as_str)
            .unwrap_or_default();
        if let Some(label) = entry.label.as_deref()
            && label != name
        {
            found.push(Finding {
                code: POLICY_RENAMED,
                error: false,
                message: format!(
                    "{} is named '{name}' on the tenant, labelled '{label}' in the tenant setup",
                    described(&entry.policy)
                ),
            });
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy(id: i64, name: &str, kind: &str, default: bool, template: i64) -> Object {
        let Json::Object(object) = serde_json::from_value::<Json>(serde_json::json!({
            "id": id, "name": name, "type": kind, "isDefault": default, "templateId": template,
        }))
        .unwrap_or(Json::Null) else {
            return Object::new();
        };
        object
    }

    fn listed() -> Vec<Object> {
        vec![
            policy(101, "runtime", "falco", false, 0),
            policy(102, "cloud", "awscloudtrail", false, 0),
            policy(103, "Sysdig Runtime Threat Detection", "falco", true, 6),
            policy(104, "templated", "falco", false, 3),
            policy(105, "malware", "malware", false, 0),
            policy(106, "defaulted", "falco", true, 0),
        ]
    }

    fn rules(value: serde_json::Value) -> Vec<Object> {
        let Json::Array(items) = serde_json::from_value::<Json>(value).unwrap_or(Json::Null) else {
            return Vec::new();
        };
        items
            .into_iter()
            .filter_map(|item| match item {
                Json::Object(object) => Some(object),
                _ => None,
            })
            .collect()
    }

    const MARK: &str = "opentide_uuid:aaaa";

    /// The candidates for rule `r` (marker [`MARK`]) in *value*, *elsewhere*
    /// bound to other rules.
    fn adoptable(value: serde_json::Value, elsewhere: &[&str]) -> Vec<String> {
        let owned = rules(value);
        let refs: Vec<&Object> = owned.iter().collect();
        let bound = elsewhere.iter().map(|id| (*id).to_owned()).collect();
        candidates(&refs, "r", MARK, &BTreeSet::new(), &bound)
    }

    /// The preflight of a tuning of `r` in *value*: the ids it names, if it
    /// fails.
    fn tuning_taken(value: serde_json::Value, elsewhere: &[&str]) -> Option<String> {
        let owned = rules(value);
        let refs: Vec<&Object> = owned.iter().collect();
        let bound = elsewhere.iter().map(|id| (*id).to_owned()).collect();
        check_tuning_name(&refs, "r", &bound, "eu3")
            .err()
            .map(|error| {
                assert_eq!(error.code, RULE_NAME_TAKEN);
                error.message
            })
    }

    #[test]
    fn a_lookup_finds_none_one_or_several_in_answer_order() {
        assert!(adoptable(serde_json::json!([]), &[]).is_empty());
        let one = serde_json::json!([{"id": 7, "name": "r", "tags": [MARK]}]);
        assert_eq!(adoptable(one, &[]), ["7"]);
        let two = serde_json::json!([
            {"id": 9, "name": "r", "tags": ["x", MARK]},
            {"id": 3, "name": "r", "tags": [MARK]},
        ]);
        assert_eq!(adoptable(two, &[]), ["9", "3"]);
    }

    #[test]
    fn the_marker_is_a_whole_trimmed_tag_in_exact_case() {
        let listed = serde_json::json!([
            {"id": 1, "name": "r", "tags": ["  opentide_uuid:aaaa\t"]},
            {"id": 2, "name": "r", "tags": ["opentide_uuid:aaaa-extra"]},
            {"id": 3, "name": "r", "tags": ["xopentide_uuid:aaaa"]},
            {"id": 4, "name": "r", "tags": ["opentide_uuid:aaa"]},
            {"id": 5, "name": "r", "tags": ["opentide_uuid:aaaa opentide_uuid:bbbb"]},
            {"id": 6, "name": "r", "tags": ["Opentide_UUID:AAAA"]},
            {"id": 7, "name": "r", "tags": ["opentide_uuid:AAAA"]},
            {"id": 8, "name": "r", "tags": ["opentide_uuid:bbbb"]},
            {"id": 9, "name": "r", "tags": []},
        ]);
        assert_eq!(adoptable(listed, &[]), ["1"]);
    }

    #[test]
    fn each_disqualifier_alone_is_no_candidate() {
        // Each rule carries the marker and fails one test.
        let listed = serde_json::json!([
            {"id": 1, "name": "R", "tags": [MARK]},
            {"id": 2, "name": "r ", "tags": [MARK]},
            {"id": 3, "name": " r", "tags": [MARK]},
            {"id": 4, "name": "r2", "tags": [MARK]},
            {"id": 5, "name": "r", "origin": "Sysdig", "tags": [MARK]},
            {"id": 6, "name": "r", "details": {"append": true}, "tags": [MARK]},
            {"id": 7, "name": "r", "origin": "Secure UI", "details": {"append": false}, "tags": [MARK]},
        ]);
        assert_eq!(adoptable(listed, &[]), ["7"]);
    }

    #[test]
    fn ids_bound_to_other_rules_are_no_candidates() {
        let listed = serde_json::json!([
            {"id": 1, "name": "r", "tags": [MARK]},
            {"id": 2, "name": "r", "tags": [MARK]},
        ]);
        assert_eq!(adoptable(listed.clone(), &["1"]), ["2"]);
        assert!(adoptable(listed.clone(), &["1", "2"]).is_empty());
        assert_eq!(adoptable(listed, &["9"]), ["1", "2"]);
    }

    /// A displaced rule needs no marker, and passes every other test.
    #[test]
    fn a_displaced_rule_is_a_candidate_without_its_marker() {
        let owned = rules(serde_json::json!([
            {"id": 1, "name": "r", "tags": []},
            {"id": 2, "name": "r", "tags": []},
            {"id": 3, "name": "r2", "tags": []},
            {"id": 4, "name": "r", "origin": "Sysdig", "tags": []},
            {"id": 5, "name": "r", "details": {"append": true}, "tags": []},
            {"id": 6, "name": "r", "tags": []},
            {"id": 7, "name": "r", "tags": [MARK]},
        ]));
        let refs: Vec<&Object> = owned.iter().collect();
        let displaced = BTreeSet::from(["1", "3", "4", "5", "6"]);
        let elsewhere = BTreeSet::from(["6".to_owned()]);
        let found = candidates(&refs, "r", MARK, &displaced, &elsewhere);
        assert_eq!(found, ["1", "7"]);
    }

    #[test]
    fn a_tuning_is_taken_by_the_custom_tunings_of_its_name_no_binding_names() {
        let listed = serde_json::json!([
            {"id": 1, "name": "r", "tags": [MARK], "details": {"append": false}},
            {"id": 2, "name": "other", "tags": [], "details": {"append": true}},
            {"id": 3, "name": "r", "origin": "Sysdig", "tags": [], "details": {"append": true}},
            {"id": 4, "name": "r", "tags": []},
        ]);
        assert_eq!(
            tuning_taken(listed, &[]),
            None,
            "no custom tuning of the name"
        );
        let listed = serde_json::json!([
            {"id": 5, "name": "r", "tags": [], "details": {"append": true}},
            {"id": 6, "name": "r", "origin": "Secure UI", "tags": [], "details": {"append": true}},
            {"id": 7, "name": "r", "tags": [], "details": {"append": true}},
        ]);
        let message = tuning_taken(listed.clone(), &[]).unwrap_or_default();
        assert!(message.contains("tenant eu3"), "{message}");
        assert!(message.contains("5, 6, 7"), "{message}");
        let message = tuning_taken(listed.clone(), &["6"]).unwrap_or_default();
        assert!(
            message.contains("5, 7") && !message.contains('6'),
            "{message}"
        );
        assert_eq!(tuning_taken(listed, &["5", "6", "7"]), None, "all bound");
    }

    #[test]
    fn a_listed_rules_id_is_an_integer_or_a_string_that_is_not_blank() {
        let read = |id: serde_json::Value| {
            let listed = serde_json::json!([{ "id": id, "tags": [] }]);
            let answer = serde_json::from_value::<Json>(listed).unwrap_or(Json::Null);
            identified_rules(&answer).is_some()
        };
        for id in [
            serde_json::json!(7),
            serde_json::json!(u64::MAX),
            serde_json::json!("7"),
        ] {
            assert!(read(id.clone()), "{id}");
        }
        for id in [
            serde_json::json!(null),
            serde_json::json!(""),
            serde_json::json!("  "),
            serde_json::json!(true),
            serde_json::json!(1.5),
            serde_json::json!([7]),
            serde_json::json!({"id": 7}),
        ] {
            assert!(!read(id.clone()), "{id}");
        }
    }

    #[test]
    fn an_answer_is_read_only_as_a_list_of_objects_with_an_id_and_tags() {
        let read = |value: serde_json::Value| {
            let answer = serde_json::from_value::<Json>(value).unwrap_or(Json::Null);
            identified_rules(&answer).map(|rules| rules.len())
        };
        assert_eq!(read(serde_json::json!([])), Some(0));
        let two = serde_json::json!([{"id": 1, "tags": []}, {"id": "2", "tags": ["a"]}]);
        assert_eq!(read(two), Some(2));
        assert_eq!(
            read(serde_json::json!([{"id": 1, "tags": []}, {"tags": []}])),
            None
        );
        assert_eq!(
            read(serde_json::json!([{"id": 1, "tags": []}, {"id": 2}])),
            None
        );
        assert_eq!(read(serde_json::json!([{"id": 1, "tags": "a"}])), None);
        assert_eq!(read(serde_json::json!([{"id": 1, "tags": null}])), None);
        assert_eq!(read(serde_json::json!([{"id": 1, "tags": []}, 5])), None);
        assert_eq!(read(serde_json::json!({"id": 1, "tags": []})), None);
        assert_eq!(read(serde_json::json!(null)), None);
    }

    fn code(result: Result<(), ApiError>) -> Option<&'static str> {
        result.err().map(|error| error.code)
    }

    #[test]
    fn a_policy_is_managed_when_default_or_templated() {
        let listed = listed();
        let managed: Vec<bool> = listed.iter().map(managed).collect();
        assert_eq!(managed, [false, false, true, true, false, true]);
        let mut bare = Object::new();
        bare.insert("templateId".into(), Json::Str("6".into()));
        assert!(!super::managed(&bare), "a templateId that is no number");
    }

    #[test]
    fn each_desired_policy_must_exist_fit_the_source_and_be_custom() {
        let listed = listed();
        let check = |ids: &[i64], source: &str| {
            let wanted: Vec<PolicyRef> = ids.iter().map(|id| PolicyRef::Id(*id)).collect();
            check_policies(&listed, &wanted, source, "eu3")
        };
        assert_eq!(check(&[101], "syscall"), Ok(()));
        assert_eq!(check(&[102], "awscloudtrail"), Ok(()));
        assert_eq!(check(&[], "syscall"), Ok(()));
        assert_eq!(code(check(&[999], "syscall")), Some(POLICY_MISSING));
        assert_eq!(code(check(&[102], "syscall")), Some(POLICY_TYPE_MISMATCH));
        assert_eq!(code(check(&[101], "k8s_audit")), Some(POLICY_TYPE_MISMATCH));
        assert_eq!(code(check(&[105], "syscall")), Some(POLICY_TYPE_MISMATCH));
        assert_eq!(
            code(check(&[101], "aws_cloudtrail")),
            Some(POLICY_TYPE_MISMATCH)
        );
        assert_eq!(code(check(&[103], "syscall")), Some(POLICY_MANAGED));
        assert_eq!(code(check(&[104], "syscall")), Some(POLICY_MANAGED));
        assert_eq!(code(check(&[106], "syscall")), Some(POLICY_MANAGED));
        // The first policy's problem is the code; every problem is named.
        let both = check(&[101, 103, 999], "syscall").unwrap_err();
        assert_eq!(both.code, POLICY_MANAGED);
        assert_eq!(
            both.message,
            "preflight on tenant eu3: policy 103 ('Sysdig Runtime Threat Detection') is \
             Sysdig-managed (isDefault, or a templateId other than 0), and takes no custom \
             rule; policy 999 is not on the tenant; nothing was written. Name a policy of the \
             tenant that has the type the rule's source joins and that Sysdig does not manage, \
             in the block's or the tenant's policies"
        );
        assert_eq!(both.status, None);
    }

    #[test]
    fn a_type_mismatch_names_both_types() {
        let listed = listed();
        let message = |id, source| {
            check_policies(&listed, &[PolicyRef::Id(id)], source, "eu3")
                .unwrap_err()
                .message
        };
        assert!(
            message(102, "syscall")
                .starts_with("preflight on tenant eu3: policy 102 ('cloud') is a 'awscloudtrail' policy, and a 'syscall' rule joins a 'falco' policy;"),
            "{}",
            message(102, "syscall")
        );
        assert!(
            message(101, "nonsense").contains("source 'nonsense' joins no policy type"),
            "{}",
            message(101, "nonsense")
        );
        let mut untyped = Object::new();
        untyped.insert("id".into(), Json::Int(7));
        let error = check_policies(&[untyped], &[PolicyRef::Id(7)], "syscall", "eu3").unwrap_err();
        assert!(
            error.message.contains("policy 7 has no type"),
            "{}",
            error.message
        );
    }

    #[test]
    fn a_policy_is_found_by_id_the_last_listed_winning() {
        let mut listed = listed();
        listed.push(policy(201, "runtime", "awscloudtrail", false, 0));
        listed.push(policy(201, "runtime again", "awscloudtrail", false, 0));
        let by_id = find(&listed, &PolicyRef::Id(101));
        assert_eq!(
            by_id.and_then(|p| p.get("name")).and_then(Json::as_str),
            Some("runtime")
        );
        let last = find(&listed, &PolicyRef::Id(201));
        assert_eq!(
            last.and_then(|p| p.get("name")).and_then(Json::as_str),
            Some("runtime again")
        );
        assert!(find(&listed, &PolicyRef::Id(999)).is_none());
        assert_eq!(
            code(check_policies(
                &listed,
                &[PolicyRef::Id(999)],
                "syscall",
                "t"
            )),
            Some(POLICY_MISSING)
        );
    }

    fn rule(id: i64, name: &str, append: bool, origin: &str) -> Json {
        serde_json::from_value(serde_json::json!({
            "id": id, "name": name, "origin": origin, "details": {"append": append},
        }))
        .unwrap_or(Json::Null)
    }

    #[test]
    fn a_name_is_taken_by_a_rule_that_is_no_tuning_and_not_the_bound_one() {
        let answer = Json::Array(vec![
            rule(1, "Shell", true, "Secure UI"),
            rule(2, "Shell", false, "Sysdig"),
            rule(3, "Shell", false, "Secure UI"),
            rule(4, "Other", false, "Secure UI"),
            Json::Str("not a rule".into()),
        ]);
        let rules = rules_of(&answer).unwrap_or_default();
        assert_eq!(rules.len(), 4);
        assert_eq!(
            check_name(&rules[..1], "Shell", None, "t"),
            Ok(()),
            "a tuning"
        );
        assert_eq!(
            check_name(&rules[3..], "Shell", None, "t"),
            Ok(()),
            "another name"
        );
        assert_eq!(
            check_name(&rules[2..3], "Shell", Some("3"), "t"),
            Ok(()),
            "the bound rule"
        );
        assert_eq!(check_name(&[], "Shell", None, "t"), Ok(()));
        let taken = check_name(&rules, "Shell", Some("9"), "eu3").unwrap_err();
        assert_eq!(taken.code, RULE_NAME_TAKEN);
        assert_eq!(
            taken.message,
            "preflight on tenant eu3: the rule name 'Shell' is taken by rule 2 (Sysdig's own), \
             3 (origin Secure UI); nothing was written. Rename the block's rule, or, if that \
             rule is this one, record its id in deployment state"
        );
        let unnamed = rule(5, "Shell", false, "");
        let rules = [unnamed.as_object().unwrap_or(&Object::new()).clone()];
        let refs: Vec<&Object> = rules.iter().collect();
        assert!(
            check_name(&refs, "Shell", None, "t")
                .unwrap_err()
                .message
                .contains("taken by rule 5;"),
        );
        assert_eq!(rules_of(&Json::Null), None);
    }

    fn switched(id: i64, enabled: Option<bool>) -> Object {
        let mut held = policy(id, "quiet", "falco", false, 0);
        if let Some(enabled) = enabled {
            held.insert("enabled".into(), Json::Bool(enabled));
        }
        held
    }

    #[test]
    fn a_policy_switched_off_is_warned_and_one_without_enabled_is_not() {
        let listed = vec![
            switched(1, Some(false)),
            switched(2, Some(true)),
            switched(3, None),
        ];
        let wanted =
            |ids: &[i64]| -> Vec<PolicyRef> { ids.iter().map(|id| PolicyRef::Id(*id)).collect() };
        assert_eq!(
            disabled(&listed, &wanted(&[1, 2, 3, 9]), "eu3"),
            [
                "policy 1 ('quiet') is disabled on tenant eu3: the rule joins it, but raises no \
                 event there until the policy is enabled"
            ]
        );
        assert_eq!(
            disabled(&listed, &wanted(&[2, 3]), "eu3"),
            Vec::<String>::new()
        );
        // A warning, never a preflight failure.
        assert_eq!(
            check_policies(&listed, &wanted(&[1]), "syscall", "eu3"),
            Ok(())
        );
        let mut text = Object::new();
        text.insert("enabled".into(), Json::Str("false".into()));
        assert!(!switched_off(&text), "only the boolean false");
        let found = audit(
            &listed,
            &[SetupPolicy {
                policy: PolicyRef::Id(1),
                label: None,
            }],
        );
        assert_eq!(
            found,
            [Finding {
                code: POLICY_DISABLED,
                error: false,
                message: "policy 1 ('quiet') is disabled: a rule joins it, but raises no event \
                          there until it is enabled"
                    .to_owned(),
            }]
        );
        assert_eq!(POLICY_DISABLED, "sysdig_policy_disabled");
    }

    #[test]
    fn a_tenant_setup_is_audited_policy_by_policy() {
        let listed = listed();
        let entry = |id: i64, label: Option<&str>| SetupPolicy {
            policy: PolicyRef::Id(id),
            label: label.map(str::to_owned),
        };
        assert_eq!(audit(&listed, &[entry(101, Some("runtime"))]), []);
        assert_eq!(audit(&listed, &[entry(101, None)]), []);
        let codes = |entries: &[SetupPolicy]| -> Vec<(&str, bool)> {
            audit(&listed, entries)
                .into_iter()
                .map(|finding| (finding.code, finding.error))
                .collect()
        };
        assert_eq!(codes(&[entry(999, None)]), [(POLICY_MISSING, true)]);
        // A listed policy of any type passes: no rule joins it unless its
        // source has that type.
        assert_eq!(codes(&[entry(102, None)]), []);
        assert_eq!(codes(&[entry(105, None)]), []);
        assert_eq!(
            codes(&[entry(103, Some("Sysdig Runtime Threat Detection"))]),
            [(POLICY_MANAGED, true)]
        );
        assert_eq!(
            codes(&[entry(103, Some("x"))]),
            [(POLICY_MANAGED, true), (POLICY_RENAMED, false)]
        );
        let renamed = audit(&listed, &[entry(101, Some("old name"))]);
        assert_eq!(
            renamed[0].message,
            "policy 101 is named 'runtime' on the tenant, labelled 'old name' in the tenant setup"
        );
        let missing = audit(&listed, &[entry(999, None), entry(101, None)]);
        assert_eq!(missing.len(), 1, "every entry is checked");
        assert_eq!(missing[0].message, "policy 999 is not on the tenant");
    }
}
