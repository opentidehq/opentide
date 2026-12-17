//! The object kinds of Sysdig other than rules, in `opentide drift`: the
//! Falco macros and lists of `platforms/sysdig.toml`
//! (`sysdig_falco_definition`), each rule's memberships of the policies
//! (`sysdig_policy_membership`) and the names the tenant setup gives its
//! policies (`sysdig_policy_name`), drift 1.4 *Object kinds*.
//!
//! What each expects is what the deploy would do: the entries of the file
//! are the deploy's own plan ([`deploy_definitions::plan`], on a full run),
//! a rule's policies are the block's own or the tenant's by type, and the
//! record of the policies a rule joined is deployment state's. Everything here
//! reads: the state files, the plan, and the tenant through
//! [`KindAuditor`].

use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::Owned;
use opentide_compile::plan::{self, Tenant};
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{
    AuditError, AuditFailure, KindAuditor, KindFinding, KindRequest, TenantContext,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::sysdig::kinds;
use opentide_connectors::{Environment, Registry};
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::Workspace;
use tokio_util::sync::CancellationToken;

use super::{Context, Expected, Finding, RULE, identifiers, read_with, recorded_of, remote_id};
use crate::commands::deploy_definitions::{self, PLATFORM, Search};
use crate::json::Json;

/// One object of another kind to read: what it is, and the request that
/// reads it; no request for an object whose state records no id.
#[derive(Clone, Debug)]
pub struct Item {
    /// The finding's identity.
    pub expected: Expected,
    /// What to read; `None` for an object never deployed (`not_deployed`).
    pub request: Option<KindRequest>,
}

/// An [`Expected`] of *kind*, named by *key*, on *tenant*.
fn expected(tenant: &str, kind: &'static str, name: &str, key: Json) -> Expected {
    Expected {
        platform: PLATFORM.to_owned(),
        tenant: tenant.to_owned(),
        uuid: String::new(),
        name: name.to_owned(),
        status: String::new(),
        action: String::new(),
        body: Json::Null,
        compiled: None,
        kind,
        key: Some(key),
        policies: None,
    }
}

/// The key a request names its object by, before anything is read.
fn key_of(request: &KindRequest) -> Json {
    let member = |key: &str| request.input.get(key).cloned().unwrap_or(Json::Null);
    match request.kind {
        kinds::FALCO_DEFINITION => Json::object([
            ("kind", member("kind")),
            ("name", member("name")),
            ("append", member("append")),
        ]),
        kinds::POLICY_MEMBERSHIP => Json::object([("rule", member("uuid"))]),
        _ => Json::object([(
            "policy_id",
            Json::str(member("policy").as_i64().unwrap_or_default().to_string()),
        )]),
    }
}

/// Whether *kind* is among those the run compares.
fn wanted(selected: &[String], kind: &str) -> bool {
    selected.is_empty() || selected.iter().any(|name| name == kind)
}

/// The Sysdig tenants the run compares: `--tenant`, and those that accept one
/// of the run's strategies, as a deploy opens them.
fn tenants_in_scope<'a>(
    owned: &'a Owned,
    tenants: &[String],
    strategies: &[StatusStrategy],
) -> Vec<&'a opentide_compile::config::Tenant> {
    plan::tenants(&owned.config, &PlatformKey::new(PLATFORM))
        .iter()
        .filter(|table| tenants.is_empty() || tenants.contains(&table.name))
        .filter(|table| {
            Tenant::from_config(table)
                .strategies
                .iter()
                .any(|held| strategies.contains(held))
        })
        .collect()
}

/// Whether the run reads Sysdig's other kinds: `--platform` names it or names
/// no platform, and the workspace enables it.
fn compares_platform(only_platforms: &[String], enabled: &[String]) -> bool {
    (only_platforms.is_empty() || only_platforms.iter().any(|only| only == PLATFORM))
        && enabled.iter().any(|name| name == PLATFORM)
}

/// The objects of the other kinds the run compares: the Falco entries the
/// file defines, the memberships of each rule the dry run plans for Sysdig,
/// and the policy names of the tenant setups.
#[expect(
    clippy::too_many_arguments,
    reason = "one run's inputs, each its own; a struct would only rename them"
)]
pub fn items(
    selected: &[String],
    only_platforms: &[String],
    tenants: &[String],
    strategies: &[StatusStrategy],
    workspace: &Workspace,
    owned: &Owned,
    root: &Path,
    rules: &[Expected],
) -> Vec<Item> {
    if !compares_platform(only_platforms, &plan::enabled_with(&owned.config, &[])) {
        return Vec::new();
    }
    let in_scope = tenants_in_scope(owned, tenants, strategies);
    let names: Vec<&str> = in_scope.iter().map(|table| table.name.as_str()).collect();
    let mut found = Vec::new();
    if wanted(selected, kinds::FALCO_DEFINITION) {
        found.extend(falco(workspace, owned, &names));
    }
    if wanted(selected, kinds::POLICY_MEMBERSHIP) {
        found.extend(memberships(root, rules, &names));
    }
    if wanted(selected, kinds::POLICY_NAME) {
        found.extend(policy_names(&in_scope));
    }
    found
}

/// The entries of `platforms/sysdig.toml` on each tenant, as the deploy of a
/// full run plans them: an enabled entry is expected as the file says, and an
/// append the file no longer holds, which the state records, is expected
/// gone. A base it no longer holds is retirable, which is not drift, and is
/// not read.
fn falco(workspace: &Workspace, owned: &Owned, in_scope: &[&str]) -> Vec<Item> {
    let runs = [StatusStrategy::Release, StatusStrategy::Preview];
    let none = IndexMap::new();
    let run = deploy_definitions::plan(&Search {
        workspace,
        owned,
        runs: &runs,
        platform: Some(PLATFORM),
        retire: false,
        selecting: false,
        keys: &[],
        rules: &none,
    });
    run.items
        .iter()
        .filter(|item| in_scope.contains(&item.tenant.as_str()))
        .filter_map(|item| {
            let content = item.want.as_ref().map(deploy_definitions::content);
            if content.is_none() && !item.key.append {
                return None;
            }
            let request = kinds::falco_request(
                item.key.kind,
                &item.key.name,
                item.key.append,
                item.recorded.as_ref().map(|recorded| recorded.id.clone()),
                content.as_ref(),
            );
            // An entry to write that the state does not record was never
            // deployed, or its state was lost.
            let deployed = content.is_none() || item.recorded.is_some();
            let key = key_of(&request);
            Some(Item {
                expected: expected(&item.tenant, kinds::FALCO_DEFINITION, &item.key.name, key),
                request: deployed.then_some(request),
            })
        })
        .collect()
}

/// A rule's memberships, for each rule the dry run plans for a Sysdig tenant
/// that deployment state binds: reconcile would join the desired policies and
/// leave those recorded and no longer desired, and a rule to disable leaves
/// them all. A tuning joins none. A rule with no binding is `not_deployed` as
/// a rule, and has no memberships to read.
fn memberships(root: &Path, rules: &[Expected], in_scope: &[&str]) -> Vec<Item> {
    rules
        .iter()
        .filter(|rule| rule.platform == PLATFORM && rule.kind == RULE)
        .filter(|rule| in_scope.contains(&rule.tenant.as_str()))
        .filter(|rule| rule.action != "delete")
        .filter_map(|rule| {
            remote_id(root, rule)?;
            let recorded = recorded_of(root, PLATFORM, &rule.tenant, rule)?;
            let details = rule.body.get("details");
            let tuning = recorded.tuning
                || details.and_then(|details| details.get("append")) == Some(&Json::Bool(true));
            if tuning {
                return None;
            }
            // A rule to disable may have no body: its name is the binding's.
            let name = rule
                .body
                .get("name")
                .and_then(Json::as_str)
                .map_or_else(|| recorded.name.clone(), str::to_owned);
            let source = details
                .and_then(|details| details.get("source"))
                .and_then(Json::as_str)
                .unwrap_or(opentide_core::sysdig::DEFAULT_SOURCE);
            let request = kinds::membership_request(
                &rule.uuid,
                &name,
                source,
                rule.policies.as_deref(),
                &recorded.policies,
                rule.action == "disable",
            );
            let key = key_of(&request);
            let mut expected = expected(&rule.tenant, kinds::POLICY_MEMBERSHIP, &name, key);
            expected.uuid.clone_from(&rule.uuid);
            Some(Item {
                expected,
                request: Some(request),
            })
        })
        .collect()
}

/// The policies of `tenants.setup.policies` that carry a `name` label: the
/// name the tenant has for each must be that label. One without a label has
/// nothing to compare.
fn policy_names(in_scope: &[&opentide_compile::config::Tenant]) -> Vec<Item> {
    let mut found = Vec::new();
    for table in in_scope {
        let Some(policies) = table.setup.get("policies").and_then(Json::as_array) else {
            continue;
        };
        for policy in policies {
            let (Some(id), Some(label)) = (
                policy.get("id").and_then(Json::as_i64),
                policy.get("name").and_then(Json::as_str),
            ) else {
                continue;
            };
            let request = kinds::policy_name_request(id, label);
            let key = key_of(&request);
            found.push(Item {
                expected: expected(&table.name, kinds::POLICY_NAME, label, key),
                request: Some(request),
            });
        }
    }
    found
}

/// One finding of *item*, in *state*.
fn bare(item: &Item, state: &'static str, reason: Option<String>) -> Finding {
    Finding {
        expected: item.expected.clone(),
        remote_id: None,
        state,
        differences: Vec::new(),
        reason,
        info: Vec::new(),
        inflight: None,
        held: None,
    }
}

/// Reads every item on every tenant, tenant by tenant, as the rules are read:
/// a failure of the tenant ends the reads of it, and an item the platform has
/// no read-back for is `unsupported`.
pub fn audit(items: &[Item], owned: &Owned, cx: &Context<'_>, registry: &Registry) -> Vec<Finding> {
    let environment = Environment::from_pairs(cx.env.iter());
    let mut by_tenant: IndexMap<&str, Vec<&Item>> = IndexMap::new();
    for item in items {
        by_tenant
            .entry(item.expected.tenant.as_str())
            .or_default()
            .push(item);
    }
    let kind_auditor = registry
        .get(PLATFORM)
        .and_then(|connector| connector.kind_auditor());
    let mut findings = Vec::new();
    for (tenant, items) in by_tenant {
        let Some(kind_auditor) = kind_auditor else {
            findings.extend(items.iter().map(|item| bare(item, "unsupported", None)));
            continue;
        };
        let setup = plan::tenants(&owned.config, &PlatformKey::new(PLATFORM))
            .iter()
            .find(|table| table.name == tenant)
            .and_then(|table| table.setup.as_object().cloned())
            .unwrap_or_default();
        findings.extend(audit_tenant(
            tenant,
            &setup,
            &items,
            kind_auditor,
            &environment,
            cx,
        ));
    }
    findings
}

/// One tenant: opened as a deploy opens it, then each item read.
fn audit_tenant(
    tenant: &str,
    setup: &opentide_core::json::Object,
    items: &[&Item],
    kind_auditor: &dyn KindAuditor,
    environment: &Environment,
    cx: &Context<'_>,
) -> Vec<Finding> {
    let unchecked = |reason: String| -> Vec<Finding> {
        items
            .iter()
            .map(|item| bare(item, "not_reached", Some(reason.clone())))
            .collect()
    };
    if (cx.interrupted)() {
        return unchecked("interrupted".into());
    }
    let (connected, http) = match opentide_connectors::deploy_connection(
        PLATFORM,
        tenant,
        setup,
        environment,
        Resolve::Required,
        cx.proxy,
    ) {
        Ok(connection) => connection,
        Err(error) => return unchecked(AuditError::of(&error).reason()),
    };
    let cancel = CancellationToken::new();
    let context = TenantContext {
        tenant: &connected,
        http: &http,
        cancel: &cancel,
    };
    let ids = identifiers(&connected);
    let identifiers: Vec<&str> = ids.iter().map(String::as_str).collect();
    let mut findings = Vec::new();
    let mut halted: Option<String> = None;
    for item in items {
        let Some(request) = &item.request else {
            findings.push(bare(item, "not_deployed", None));
            continue;
        };
        if let Some(reason) = &halted {
            findings.push(bare(item, "not_reached", Some(reason.clone())));
            continue;
        }
        match read_with(
            context.http,
            |_| kind_auditor.audit_kind(context, request),
            &cancel,
            cx,
        ) {
            Ok(read) => findings.extend(
                read.into_iter()
                    .map(|found| finding_of(item, found, &identifiers)),
            ),
            Err(error) => {
                let reason = opentide_connectors::drift::mask(&error.reason(), &identifiers);
                let stop = error.class == AuditFailure::Cancelled || error.stops_the_tenant();
                if stop {
                    halted = Some(reason.clone());
                }
                findings.push(bare(
                    item,
                    if stop { "not_reached" } else { "unreadable" },
                    Some(reason),
                ));
            }
        }
    }
    findings
}

/// The finding for what the read of *item* found: the object's own key, and its
/// differences masked as a rule's are.
fn finding_of(item: &Item, found: KindFinding, identifiers: &[&str]) -> Finding {
    let mut expected = item.expected.clone();
    expected.key = Some(found.key);
    Finding {
        expected,
        remote_id: found.remote_id,
        state: found.audit.state.name(),
        differences: found
            .audit
            .differences
            .iter()
            .map(|difference| difference.masked(identifiers))
            .collect(),
        reason: None,
        info: found.notes,
        inflight: None,
        held: found.audit.held,
    }
}

#[cfg(test)]
mod tests {

    use super::*;

    const UUID: &str = "00000000-0000-4000-8099-000000000001";

    /// A workspace root whose deployment state binds `UUID` on `eu3` to the
    /// Sysdig rule 42 named `Recorded name`, holding the policies `policies`
    /// (a tuning when `tuning`).
    fn root(policies: &str, tuning: bool) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let states = dir.path().join(".opentide/states/deployment");
        std::fs::create_dir_all(&states).unwrap();
        let tuning = if tuning { ", \"tuning\": true" } else { "" };
        std::fs::write(
            states.join(format!("{UUID}.json")),
            format!(
                "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sysdig\": {{\"eu3\": \
                 {{\"id\": \"42\", \"name\": \"Recorded name\", \"policies\": {policies}{tuning}}}}}}}, \
                 \"schema\": \"deployment.state::1.0\"}}\n"
            ),
        )
        .unwrap();
        dir
    }

    fn rule(platform: &str, tenant: &str, action: &str) -> Expected {
        Expected {
            platform: platform.to_owned(),
            tenant: tenant.to_owned(),
            uuid: UUID.to_owned(),
            name: "Rule".to_owned(),
            status: "PRODUCTION".to_owned(),
            action: action.to_owned(),
            body: Json::object([("name", Json::str("Rule name"))]),
            compiled: None,
            kind: RULE,
            key: None,
            policies: Some(vec![102, 103]),
        }
    }

    /// `--platform` narrows the kinds to Sysdig's (or leaves them all), and a
    /// workspace that does not enable Sysdig has none to read.
    #[test]
    fn the_kinds_are_read_when_sysdig_is_named_or_no_platform_is_and_it_is_enabled() {
        let names = |names: &[&str]| {
            names
                .iter()
                .map(|name| (*name).to_owned())
                .collect::<Vec<_>>()
        };
        let enabled = names(&["datadog", "sysdig"]);
        assert!(compares_platform(&[], &enabled));
        assert!(compares_platform(&names(&["sysdig"]), &enabled));
        assert!(compares_platform(&names(&["datadog", "sysdig"]), &enabled));
        assert!(!compares_platform(&names(&["datadog"]), &enabled));
        // Not enabled: nothing to read, named or not.
        let datadog = names(&["datadog"]);
        assert!(!compares_platform(&[], &datadog));
        assert!(!compares_platform(&names(&["sysdig"]), &datadog));
        assert!(!compares_platform(&[], &[]));
    }

    /// A Sysdig rule that deployment state binds is read as the membership
    /// reconcile would make: its desired policies, the recorded ones, and the
    /// rule's name.
    #[test]
    fn a_bound_sysdig_rule_is_a_membership_to_read() {
        let dir = root("[7]", false);
        let found = memberships(dir.path(), &[rule("sysdig", "eu3", "update")], &["eu3"]);
        assert_eq!(found.len(), 1);
        let item = &found[0];
        assert_eq!(item.expected.kind, kinds::POLICY_MEMBERSHIP);
        assert_eq!(item.expected.platform, "sysdig");
        assert_eq!(item.expected.tenant, "eu3");
        assert_eq!(item.expected.name, "Rule name");
        assert_eq!(item.expected.uuid, UUID);
        let request = item.request.as_ref().unwrap();
        assert_eq!(request.kind, kinds::POLICY_MEMBERSHIP);
        assert_eq!(
            request.input.get("policies").unwrap().to_compact(),
            "[102,103]"
        );
        assert_eq!(request.input.get("recorded").unwrap().to_compact(), "[7]");
        assert_eq!(request.input.get("disabled"), Some(&Json::Bool(false)));
        assert_eq!(request.input.get("uuid"), Some(&Json::str(UUID)));
        // Before it is read, a membership is named by its rule alone.
        assert_eq!(
            item.expected.key,
            Some(Json::object([("rule", Json::str(UUID))]))
        );
        // A rule to disable leaves them all.
        let found = memberships(dir.path(), &[rule("sysdig", "eu3", "disable")], &["eu3"]);
        let request = found[0].request.as_ref().unwrap();
        assert_eq!(request.input.get("disabled"), Some(&Json::Bool(true)));
    }

    /// What is not a Sysdig rule in scope, or is to be deleted, or is a
    /// tuning, or has no binding, has no membership to read.
    #[test]
    fn only_a_bound_sysdig_rule_in_scope_that_is_not_deleted_or_a_tuning_has_memberships() {
        let dir = root("[7]", false);
        let read = |rule: Expected, scope: &[&str]| memberships(dir.path(), &[rule], scope).len();
        assert_eq!(read(rule("sysdig", "eu3", "create"), &["eu3"]), 1);
        assert_eq!(read(rule("sysdig", "eu3", "delete"), &["eu3"]), 0);
        assert_eq!(read(rule("sysdig", "eu3", "update"), &["us1"]), 0);
        assert_eq!(read(rule("sysdig", "us1", "update"), &["us1"]), 0);
        assert_eq!(read(rule("sentinel", "eu3", "update"), &["eu3"]), 0);
        let mut other_kind = rule("sysdig", "eu3", "update");
        other_kind.kind = kinds::FALCO_DEFINITION;
        assert_eq!(read(other_kind, &["eu3"]), 0);
        let tuning = root("[]", true);
        assert!(
            memberships(tuning.path(), &[rule("sysdig", "eu3", "update")], &["eu3"]).is_empty()
        );
    }

    /// Each kind's request is named, before anything is read, by what names
    /// its object: a Falco entry by its kind, name and append; a membership by
    /// its rule's uuid; a policy name by the policy's id.
    #[test]
    fn each_kind_is_named_by_what_names_its_object() {
        let falco = kinds::falco_request(
            opentide_workspace::sysdig_falco::Kind::Macro,
            "shell_procs",
            true,
            Some("9".to_owned()),
            None,
        );
        assert_eq!(
            key_of(&falco),
            Json::object([
                ("kind", Json::str("macro")),
                ("name", Json::str("shell_procs")),
                ("append", Json::Bool(true)),
            ])
        );
        let membership = kinds::membership_request(UUID, "Rule name", "syscall", None, &[7], false);
        assert_eq!(
            key_of(&membership),
            Json::object([("rule", Json::str(UUID))])
        );
        let policy = kinds::policy_name_request(42, "Runtime");
        assert_eq!(
            key_of(&policy),
            Json::object([("policy_id", Json::str("42"))])
        );
    }
}
