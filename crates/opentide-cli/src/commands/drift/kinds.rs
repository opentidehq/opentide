//! The object kinds other than rules, in `opentide drift`: Sysdig's Falco
//! macros and lists of `platforms/sysdig.toml` (`sysdig_falco_definition`),
//! each rule's memberships of the policies (`sysdig_policy_membership`) and
//! the names the tenant setup gives its policies (`sysdig_policy_name`), drift
//! 1.4 *Object kinds*; and Splunk's search macros of `platforms/splunk.toml`
//! (`splunk_search_macro`, drift 1.15).
//!
//! What each expects is what the deploy would do: the entries of each file
//! are the deploy's own plan ([`deploy_definitions::plan`],
//! [`deploy_macros::plan`], on a full run), a rule's policies are the block's
//! own or the tenant's by type, and the record of the policies a rule joined
//! is deployment state's. Only what the state files record or the files hold
//! is compared: a macro an app ships, or one made in Splunk Web, is never
//! read. Everything here reads: the state files, the plans, and the tenant
//! through [`KindAuditor`].

use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::Owned;
use opentide_compile::plan::{self, Tenant};
use opentide_compile::strategy::StatusStrategy;
use opentide_connectors::connector::{
    AuditError, AuditFailure, KindAuditor, KindFinding, KindRequest, TenantContext,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::splunk::kinds as splunk_kinds;
use opentide_connectors::sysdig::kinds;
use opentide_connectors::{Environment, Registry};
use opentide_schema::platforms::PlatformKey;
use opentide_workspace::Workspace;
use tokio_util::sync::CancellationToken;

use super::{
    Context, Expected, Finding, RULE, identifiers, read_with, recorded_in, seen_remote_id,
};
use crate::commands::deploy_definitions::{self, PLATFORM, Search};
use crate::commands::deploy_macros;
use crate::env::Env;
use crate::json::Json;

/// One object of another kind to read: what it is, and the request that
/// reads it; no request for an object whose state records no id.
#[derive(Clone, Debug)]
pub struct Item {
    /// The finding's identity.
    pub expected: Expected,
    /// What to read; `None` for an object never deployed (`not_deployed`),
    /// or one that is only noted.
    pub request: Option<KindRequest>,
    /// The note of an object that is not read and is not drift: a Splunk
    /// macro the state records and the file no longer holds for the tenant
    /// (`splunk_macro_retirable`).
    pub note: Option<&'static str>,
    /// Why the objects of its kind on its tenant could not be planned (a
    /// file or a state file the deploy's plan refuses): the item is not
    /// read, and is `unreadable` with this reason, so the run cannot pass.
    pub unread: Option<String>,
    /// Bound by the tenant's inflight record alone, not its state file: a
    /// `PREVIEW`-only tenant's entry a pull request staged (deployment-state
    /// "Drift"). Its finding, when not in sync, carries [`STAGED`], and
    /// `drift fix` only reports it: the pull request's staging run owns it.
    pub staged: bool,
}

/// The info code of a finding whose object only the tenant's inflight record
/// binds ([`Item::staged`]).
pub const STAGED: &str = "inflight_record_staged";

/// An [`Expected`] of *kind*, named by *key*, on *tenant* of Sysdig.
fn expected(tenant: &str, kind: &'static str, name: &str, key: Json) -> Expected {
    expected_on(PLATFORM, tenant, kind, name, key)
}

/// An [`Expected`] of *kind*, named by *key*, on *tenant* of *platform*.
fn expected_on(
    platform: &str,
    tenant: &str,
    kind: &'static str,
    name: &str,
    key: Json,
) -> Expected {
    Expected {
        platform: platform.to_owned(),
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

/// The tenants of *platform* the run compares: `--tenant`, and those that
/// accept one of the run's strategies, as a deploy opens them.
fn tenants_in_scope<'a>(
    owned: &'a Owned,
    platform: &str,
    tenants: &[String],
    strategies: &[StatusStrategy],
) -> Vec<&'a opentide_compile::config::Tenant> {
    plan::tenants(&owned.config, &PlatformKey::new(platform))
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

/// Whether the run reads *platform*'s other kinds: `--platform` names it or
/// names no platform, and the workspace enables it.
fn compares_platform(platform: &str, only_platforms: &[String], enabled: &[String]) -> bool {
    (only_platforms.is_empty() || only_platforms.iter().any(|only| only == platform))
        && enabled.iter().any(|name| name == platform)
}

/// What the run reads the other kinds for.
pub struct Scope<'a> {
    /// `--kind`.
    pub selected: &'a [String],
    /// `--platform`.
    pub only_platforms: &'a [String],
    /// `--tenant`.
    pub tenants: &'a [String],
    /// The run's strategies.
    pub strategies: &'a [StatusStrategy],
    /// The environment: a Splunk tenant's `setup.app` placeholder.
    pub env: &'a Env,
}

/// The objects of the other kinds the run compares: the Falco entries
/// `sysdig.toml` defines, the memberships of each rule the dry run plans for
/// Sysdig, the policy names of the tenant setups, and the search macros
/// `splunk.toml` defines.
pub fn items(
    scope: &Scope<'_>,
    workspace: &Workspace,
    owned: &Owned,
    root: &Path,
    rules: &[Expected],
) -> Vec<Item> {
    let enabled = plan::enabled_with(&owned.config, &[]);
    let mut found = Vec::new();
    if compares_platform(PLATFORM, scope.only_platforms, &enabled) {
        found.extend(sysdig_items(scope, workspace, owned, root, rules));
    }
    if compares_platform(deploy_macros::PLATFORM, scope.only_platforms, &enabled)
        && wanted(scope.selected, splunk_kinds::SEARCH_MACRO)
    {
        let in_scope = tenants_in_scope(
            owned,
            deploy_macros::PLATFORM,
            scope.tenants,
            scope.strategies,
        );
        let names: Vec<&str> = in_scope.iter().map(|table| table.name.as_str()).collect();
        found.extend(splunk_macros(workspace, owned, scope.env, &names));
    }
    found
}

/// Sysdig's three kinds.
fn sysdig_items(
    scope: &Scope<'_>,
    workspace: &Workspace,
    owned: &Owned,
    root: &Path,
    rules: &[Expected],
) -> Vec<Item> {
    let selected = scope.selected;
    let in_scope = tenants_in_scope(owned, PLATFORM, scope.tenants, scope.strategies);
    let names: Vec<&str> = in_scope.iter().map(|table| table.name.as_str()).collect();
    let mut found = Vec::new();
    if wanted(selected, kinds::FALCO_DEFINITION) {
        found.extend(falco(workspace, owned, scope.env, &names));
    }
    if wanted(selected, kinds::POLICY_MEMBERSHIP) {
        let records = |tenant: &str| super::inflight::takes_shards(owned, PLATFORM, tenant);
        found.extend(memberships(root, rules, &names, &records));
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
fn falco(workspace: &Workspace, owned: &Owned, env: &Env, in_scope: &[&str]) -> Vec<Item> {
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
        env,
        // A `PREVIEW`-only tenant's record is its state, read as a
        // pull-request run reads it (deployment-state "Drift").
        ownership: crate::commands::deploy_send::Ownership::PreviewOnly,
    });
    let issues: Vec<(&str, String)> = run
        .issues
        .iter()
        .map(|issue| (issue.code, issue.message.clone()))
        .collect();
    let states = |tenant: &str| {
        opentide_workspace::sysdig_falco::load_state(
            workspace.fs().as_ref(),
            workspace.root(),
            tenant,
        )
        .err()
        .map(|error| (error.code, error.message))
    };
    let mut found = unplanned(
        PLATFORM,
        kinds::FALCO_DEFINITION,
        in_scope,
        &issues,
        &states,
    );
    found.extend(
        run.items
            .iter()
            .filter(|item| in_scope.contains(&item.tenant.as_str()))
            // Production's through this tenant: compared on production's.
            .filter(|item| item.elsewhere.is_none())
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
                    note: None,
                    unread: None,
                    staged: item.from_record,
                })
            }),
    );
    found
}

/// A rule's memberships, for each rule the dry run plans for a Sysdig tenant
/// that deployment state binds: reconcile would join the desired policies and
/// leave those recorded and no longer desired, and a rule to disable leaves
/// them all. A tuning joins none. A rule with no binding is `not_deployed` as
/// a rule, and has no memberships to read. On a tenant whose state is the
/// inflight id record too (*records*), the record's binding is read after
/// the shard's; a record that does not read leaves the rule's `unreadable`
/// finding to say so.
fn memberships(
    root: &Path,
    rules: &[Expected],
    in_scope: &[&str],
    records: &dyn Fn(&str) -> bool,
) -> Vec<Item> {
    rules
        .iter()
        .filter(|rule| rule.platform == PLATFORM && rule.kind == RULE)
        .filter(|rule| in_scope.contains(&rule.tenant.as_str()))
        .filter(|rule| rule.action != "delete")
        .filter_map(|rule| {
            let records = records(&rule.tenant);
            seen_remote_id(root, rule, records).ok()??;
            let recorded = recorded_in(root, PLATFORM, &rule.tenant, rule, records)?;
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
                note: None,
                unread: None,
                staged: false,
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
                note: None,
                unread: None,
                staged: false,
            });
        }
    }
    found
}

/// The search macros of `platforms/splunk.toml` on each tenant, as the
/// deploy of a full run plans them ([`deploy_macros::plan`]): an enabled entry
/// the state file records is read and compared with what the entry would
/// send; one it does not record was never deployed (`not_deployed`), or its
/// state was lost. A macro the state records and the file no longer holds for
/// the tenant is retirable, not drift: it is noted, not read. A macro the
/// tenant holds that neither records (an app's own, one made in Splunk Web)
/// is never compared.
fn splunk_macros(workspace: &Workspace, owned: &Owned, env: &Env, in_scope: &[&str]) -> Vec<Item> {
    let runs = [StatusStrategy::Release, StatusStrategy::Preview];
    let none = IndexMap::new();
    let run = deploy_macros::plan(&deploy_macros::Search {
        workspace,
        owned,
        runs: &runs,
        platform: Some(deploy_macros::PLATFORM),
        retire: false,
        selecting: false,
        keys: &[],
        rules: &none,
        env,
        ownership: crate::commands::deploy_send::Ownership::PreviewOnly,
    });
    let issues: Vec<(&str, String)> = run
        .issues
        .iter()
        .map(|issue| (issue.code, issue.message.clone()))
        .collect();
    let states = |tenant: &str| {
        opentide_connectors::splunk::macros::load_state(
            workspace.fs().as_ref(),
            workspace.root(),
            tenant,
        )
        .err()
        .map(|error| (error.code, error.message))
    };
    let mut found = unplanned(
        deploy_macros::PLATFORM,
        splunk_kinds::SEARCH_MACRO,
        in_scope,
        &issues,
        &states,
    );
    found.extend(
        run.items
            .iter()
            .filter(|item| in_scope.contains(&item.tenant.as_str()))
            // Production's through this tenant: compared on production's.
            .filter(|item| !item.elsewhere)
            .map(|item| {
                let expected = expected_on(
                    deploy_macros::PLATFORM,
                    &item.tenant,
                    splunk_kinds::SEARCH_MACRO,
                    &item.identity.name,
                    splunk_kinds::macro_key(&item.identity),
                );
                match &item.want {
                    Some(want) => Item {
                        expected,
                        request: item
                            .recorded
                            .is_some()
                            .then(|| splunk_kinds::macro_request(want)),
                        note: None,
                        unread: None,
                        staged: item.from_record,
                    },
                    None => Item {
                        expected,
                        request: None,
                        note: Some(splunk_kinds::RETIRABLE),
                        unread: None,
                        staged: false,
                    },
                }
            }),
    );
    found
}

/// The plan's *issues* as `unreadable` items of *kind* on *platform*: one
/// whose state file *state_error* refuses on a tenant in scope, or whose
/// inflight record does not read, is that tenant's alone; any other (the file breaks a constraint, and nothing is
/// planned) is every tenant's in scope.
fn unplanned(
    platform: &str,
    kind: &'static str,
    in_scope: &[&str],
    issues: &[(&str, String)],
    state_error: &dyn Fn(&str) -> Option<(&'static str, String)>,
) -> Vec<Item> {
    if issues.is_empty() {
        return Vec::new();
    }
    let states: Vec<(&str, (&'static str, String))> = in_scope
        .iter()
        .filter_map(|tenant| state_error(tenant).map(|error| (*tenant, error)))
        .collect();
    let item = |tenant: &str, code: &str, message: &str| Item {
        expected: expected_on(platform, tenant, kind, code, Json::Null),
        request: None,
        note: None,
        unread: Some(format!("{code}: {message}")),
        staged: false,
    };
    let mut found: Vec<Item> = states
        .iter()
        .map(|(tenant, (code, message))| item(tenant, code, message))
        .collect();
    for (code, message) in issues {
        // A state file's issue, of a tenant in scope or not, is that
        // tenant's.
        let of_a_state = states.iter().any(|(_, (_, held))| held == message) || in_scope.is_empty();
        if of_a_state || message.contains(".opentide/states/") {
            continue;
        }
        // An inflight record's issue (read on a `PREVIEW`-only tenant) is the
        // issue of the tenant whose record it names.
        if message.contains(".opentide/inflight/") {
            found.extend(
                in_scope
                    .iter()
                    .filter(|tenant| message.contains(&format!("/{tenant}.json")))
                    .map(|tenant| item(tenant, code, message)),
            );
            continue;
        }
        found.extend(in_scope.iter().map(|tenant| item(tenant, code, message)));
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
        compiled_exclusions: false,
    }
}

/// Reads every item on every tenant, tenant by tenant, as the rules are read:
/// a failure of the tenant ends the reads of it, and an item the platform has
/// no read-back for is `unsupported`. A noted item is not read: it is
/// `in_sync`, with its note.
pub fn audit(items: &[Item], owned: &Owned, cx: &Context<'_>, registry: &Registry) -> Vec<Finding> {
    let environment = Environment::from_pairs(cx.env.iter());
    let mut by_tenant: IndexMap<(&str, &str), Vec<&Item>> = IndexMap::new();
    let mut findings = Vec::new();
    for item in items {
        if let Some(reason) = &item.unread {
            findings.push(bare(item, "unreadable", Some(reason.clone())));
            continue;
        }
        // A noted object is not read: its finding is the note alone.
        if let Some(note) = item.note {
            let mut finding = bare(item, "in_sync", None);
            finding.info.push(note);
            findings.push(finding);
            continue;
        }
        by_tenant
            .entry((
                item.expected.platform.as_str(),
                item.expected.tenant.as_str(),
            ))
            .or_default()
            .push(item);
    }
    for ((platform, tenant), items) in by_tenant {
        let Some(kind_auditor) = registry
            .get(platform)
            .and_then(|connector| connector.kind_auditor())
        else {
            findings.extend(items.iter().map(|item| bare(item, "unsupported", None)));
            continue;
        };
        let setup = plan::tenants(&owned.config, &PlatformKey::new(platform))
            .iter()
            .find(|table| table.name == tenant)
            .and_then(|table| table.setup.as_object().cloned())
            .unwrap_or_default();
        findings.extend(audit_tenant(
            (platform, tenant),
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
    (platform, tenant): (&str, &str),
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
        platform,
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
        match read_with(|_| kind_auditor.audit_kind(context, request), &cancel, cx) {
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
    let state = found.audit.state.name();
    Finding {
        expected,
        remote_id: found.remote_id,
        state,
        differences: found
            .audit
            .differences
            .iter()
            .map(|difference| difference.masked(identifiers))
            .collect(),
        reason: None,
        // In sync, a staged object is no finding to list.
        info: if item.staged && state != "in_sync" {
            found.notes.into_iter().chain([STAGED]).collect()
        } else {
            found.notes
        },
        inflight: None,
        held: found.audit.held,
        compiled_exclusions: false,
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
        assert!(compares_platform("sysdig", &[], &enabled));
        assert!(compares_platform("sysdig", &names(&["sysdig"]), &enabled));
        assert!(compares_platform(
            "sysdig",
            &names(&["datadog", "sysdig"]),
            &enabled
        ));
        assert!(!compares_platform("sysdig", &names(&["datadog"]), &enabled));
        // Not enabled: nothing to read, named or not.
        let datadog = names(&["datadog"]);
        assert!(!compares_platform("sysdig", &[], &datadog));
        assert!(!compares_platform("sysdig", &names(&["sysdig"]), &datadog));
        assert!(!compares_platform("sysdig", &[], &[]));
        // Each platform by its own name.
        assert!(!compares_platform("splunk", &[], &enabled));
        assert!(compares_platform("splunk", &[], &names(&["splunk"])));
        assert!(!compares_platform(
            "splunk",
            &names(&["sysdig"]),
            &names(&["splunk", "sysdig"])
        ));
    }

    /// A Sysdig rule that deployment state binds is read as the membership
    /// reconcile would make: its desired policies, the recorded ones, and the
    /// rule's name.
    #[test]
    fn a_bound_sysdig_rule_is_a_membership_to_read() {
        let dir = root("[7]", false);
        let found = memberships(
            dir.path(),
            &[rule("sysdig", "eu3", "update")],
            &["eu3"],
            &|_| false,
        );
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
        let found = memberships(
            dir.path(),
            &[rule("sysdig", "eu3", "disable")],
            &["eu3"],
            &|_| false,
        );
        let request = found[0].request.as_ref().unwrap();
        assert_eq!(request.input.get("disabled"), Some(&Json::Bool(true)));
    }

    /// The rule `UUID` bound on Sysdig tenant `eu3` by its inflight id record
    /// alone (pull request 41's), recording the policies *policies*.
    fn recorded_root(policies: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let records = dir.path().join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&records).unwrap();
        std::fs::write(
            records.join(format!("{UUID}.json")),
            format!(
                "{{\"changes\": {{\"sysdig\": {{\"eu3\": [{{\"number\": 41, \"platform\": \
                 \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
                 \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
                 \"{UUID}\", \"platforms\": {{\"sysdig\": {{\"eu3\": {{\"id\": \"43\", \"name\": \
                 \"Recorded name\", \"policies\": {policies}}}}}}}, \"schema\": \
                 \"inflight.deployment::1.0\"}}\n"
            ),
        )
        .unwrap();
        dir
    }

    /// #4350: on a tenant whose state is the inflight id record too (a
    /// `PREVIEW`-only one), a rule the record alone binds has memberships, read
    /// from the record's policies; elsewhere the record is not read, and the
    /// rule has none.
    #[test]
    fn a_sysdig_rule_only_the_record_binds_has_memberships_where_the_record_is_read() {
        let dir = recorded_root("[9]");
        let preview = |tenant: &str| tenant == "eu3";
        let found = memberships(
            dir.path(),
            &[rule("sysdig", "eu3", "update")],
            &["eu3"],
            &preview,
        );
        assert_eq!(found.len(), 1);
        let request = found[0].request.as_ref().unwrap();
        assert_eq!(request.input.get("recorded").unwrap().to_compact(), "[9]");
        assert!(
            memberships(
                dir.path(),
                &[rule("sysdig", "eu3", "update")],
                &["eu3"],
                &|_| false,
            )
            .is_empty()
        );
    }

    /// What is not a Sysdig rule in scope, or is to be deleted, or is a
    /// tuning, or has no binding, has no membership to read.
    #[test]
    fn only_a_bound_sysdig_rule_in_scope_that_is_not_deleted_or_a_tuning_has_memberships() {
        let dir = root("[7]", false);
        let read = |rule: Expected, scope: &[&str]| {
            memberships(dir.path(), &[rule], scope, &|_| false).len()
        };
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
            memberships(
                tuning.path(),
                &[rule("sysdig", "eu3", "update")],
                &["eu3"],
                &|_| false
            )
            .is_empty()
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

    #[test]
    fn a_plans_issues_are_unreadable_on_the_tenants_they_concern() {
        let state = |tenant: &str| {
            (tenant == "b").then(|| {
                (
                    "deployment_state_shape",
                    "/ws/.opentide/states/sysdig-falco/b.json cannot be read".to_owned(),
                )
            })
        };
        let issues = [
            (
                "deployment_state_shape",
                "/ws/.opentide/states/sysdig-falco/b.json cannot be read".to_owned(),
            ),
            (
                "deployment_state_shape",
                "/ws/.opentide/states/sysdig-falco/other.json cannot be read".to_owned(),
            ),
        ];
        let found = unplanned(
            PLATFORM,
            kinds::FALCO_DEFINITION,
            &["a", "b"],
            &issues,
            &state,
        );
        let seen: Vec<(&str, Option<&str>)> = found
            .iter()
            .map(|item| (item.expected.tenant.as_str(), item.unread.as_deref()))
            .collect();
        assert_eq!(
            seen,
            [(
                "b",
                Some(
                    "deployment_state_shape: /ws/.opentide/states/sysdig-falco/b.json cannot be read"
                )
            )]
        );
        // A file's issue is every tenant's in scope.
        let file = [("sysdig_falco_duplicate", "two entries".to_owned())];
        let found = unplanned(
            PLATFORM,
            kinds::FALCO_DEFINITION,
            &["a", "b"],
            &file,
            &|_| None,
        );
        assert_eq!(found.len(), 2);
        assert!(found.iter().all(|item| item.request.is_none()
            && item.unread.as_deref() == Some("sysdig_falco_duplicate: two entries")));
        assert!(unplanned(PLATFORM, kinds::FALCO_DEFINITION, &["a"], &[], &state).is_empty());
    }
}
