//! The objects of Sysdig that are not rules, read back by `opentide drift`
//! (drift 1.4, Object kinds): a Falco macro or list (`sysdig_falco_definition`),
//! a rule's membership of a policy (`sysdig_policy_membership`) and a policy's
//! name (`sysdig_policy_name`).
//!
//! Each kind has a constructor for its [`KindRequest`], a pure function that
//! judges what a read found (the parity fixtures call it), and a read. Nothing
//! here writes. The verdicts are the deploy's: a definition is unchanged by
//! the deploy's own `falco_unchanged`, a membership by what `reconcile`
//! would join and leave, a policy name by [`policy_renamed`], the check
//! behind the deploy's `sysdig_policy_renamed` warning.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use opentide_compile::Json;
use opentide_core::json::Object;

use super::{
    Client, Content, PolicyIndex, Sysdig, audit_error, holding, joined, policy_renamed, resolve,
};
use crate::connector::{
    Audit, AuditError, AuditFailure, AuditState, BoxFuture, Expect, KindAuditor, KindFinding,
    KindRequest, TenantContext,
};
use crate::drift::{Difference, Kind, shown};
use opentide_workspace::sysdig_falco::Kind as EntryKind;

/// A Falco macro or list of `platforms/sysdig.toml`, on one tenant.
pub const FALCO_DEFINITION: &str = "sysdig_falco_definition";
/// A rule's membership of one policy.
pub const POLICY_MEMBERSHIP: &str = "sysdig_policy_membership";
/// The name of a policy of `tenants.setup.policies`.
pub const POLICY_NAME: &str = "sysdig_policy_name";
/// The kinds this module reads, after `rule`.
pub const KINDS: [&str; 3] = [FALCO_DEFINITION, POLICY_MEMBERSHIP, POLICY_NAME];
/// The note of a membership a person added by hand: information, not drift.
pub const POLICY_UNRECORDED: &str = super::POLICY_UNRECORDED;

fn object<const N: usize>(members: [(&str, Json); N]) -> Json {
    Json::object(members)
}

fn ids(ids: &[i64]) -> Json {
    Json::Array(ids.iter().map(|id| Json::Int(*id)).collect())
}

// ---- Falco definitions -------------------------------------------------

/// The request for the entry of kind *kind*, *name* and *append*, on a
/// tenant: *wanted* is what the file's enabled entry would send, `None` for a
/// key the file no longer holds (an append, expected absent). *id* is the
/// Sysdig id the tenant's state file records, `None` when it records none.
#[must_use]
pub fn falco_request(
    kind: EntryKind,
    name: &str,
    append: bool,
    id: Option<String>,
    wanted: Option<&Content>,
) -> KindRequest {
    let mut members = vec![
        ("kind", Json::str(kind.as_str())),
        ("name", Json::str(name)),
        ("append", Json::Bool(append)),
    ];
    match wanted {
        Some(Content::Condition(condition)) => {
            members.push(("condition", Json::str(condition)));
        }
        Some(Content::Items(items)) => {
            members.push(("items", Json::Array(items.iter().map(Json::str).collect())));
        }
        None => {}
    }
    KindRequest {
        kind: FALCO_DEFINITION,
        remote_id: id,
        input: Json::object(members),
    }
}

/// The key of an entry as a report names it: `{kind, name, append}`.
fn falco_key(input: &Json) -> Json {
    let member = |key: &str| input.get(key).cloned().unwrap_or(Json::Null);
    object([
        ("kind", member("kind")),
        ("name", member("name")),
        ("append", member("append")),
    ])
}

/// What the request expects: the entry's content, or `None` for absent.
fn falco_wanted(input: &Json) -> Option<Content> {
    if let Some(Json::Str(condition)) = input.get("condition") {
        return Some(Content::Condition(condition.clone()));
    }
    let Json::Array(items) = input.get("items")? else {
        return None;
    };
    Some(Content::Items(items.iter().map(Json::to_text).collect()))
}

/// The verdict on the entry the tenant answered (`held`, `None` when it
/// answered `404` naming it): the deploy's own check (`falco_unchanged`)
/// decides; `wanted` is `None` for an entry expected absent (an append the file
/// no longer holds), which is `lingering` while the tenant holds it. `None`
/// when the answer is no entry.
#[must_use]
pub fn falco_audit_held(wanted: Option<&Content>, held: Option<&Json>) -> Option<Audit> {
    let Some(wanted) = wanted else {
        return Some(Audit::of(Expect::Absent, held, |_| false, |_| Vec::new()));
    };
    let mut readable = true;
    let audit = Audit::of_without_held(
        Expect::Present,
        held,
        |held| match super::falco_unchanged(wanted, held) {
            Some(unchanged) => !unchanged,
            None => {
                readable = false;
                true
            }
        },
        |held| falco_differences(wanted, held),
    );
    // A write-back reads the content in the form the differences name it
    // (`condition`, `items`), not the entry as the API answers it.
    let content = held
        .filter(|_| audit.state == AuditState::Drifted)
        .and_then(|held| super::falco_held_content(wanted.kind(), held));
    let audit = match content {
        Some(Content::Condition(condition)) => {
            audit.with_held(object([("condition", Json::str(&condition))]))
        }
        Some(Content::Items(items)) => audit.with_held(object([(
            "items",
            Json::Array(items.iter().map(Json::str).collect()),
        )])),
        None => audit,
    };
    readable.then_some(audit)
}

/// The field that differs: a macro's `condition`, a list's `items`.
fn falco_differences(wanted: &Content, held: &Json) -> Vec<Difference> {
    use crate::drift::path::Segment;
    let Some(observed) = super::falco_held_content(wanted.kind(), held) else {
        return Vec::new();
    };
    let (field, expected, observed) = match (wanted, observed) {
        (Content::Condition(expected), Content::Condition(observed)) => {
            ("condition", Json::str(expected), Json::str(&observed))
        }
        (Content::Items(expected), Content::Items(observed)) => (
            "items",
            Json::Array(expected.iter().map(Json::str).collect()),
            Json::Array(observed.iter().map(Json::str).collect()),
        ),
        _ => return Vec::new(),
    };
    let at = [Segment::Key(field.to_owned())];
    vec![Difference {
        path: field.to_owned(),
        kind: Kind::Changed,
        expected: Some(shown(&super::DRIFT, &at, &expected)),
        observed: Some(shown(&super::DRIFT, &at, &observed)),
    }]
}

// ---- Policy memberships -------------------------------------------------

/// The request for the memberships of the rule named *name* (uuid *uuid*) in
/// the policies of a tenant. *policies* is the block's own list, `None` when it
/// names none (the tenant's policies of the type its *source* joins are then
/// the desired ones); *recorded* the policies deployment state records for the
/// rule; *disabled* a rule to disable, which leaves them all.
#[must_use]
pub fn membership_request(
    uuid: &str,
    name: &str,
    source: &str,
    policies: Option<&[i64]>,
    recorded: &[i64],
    disabled: bool,
) -> KindRequest {
    KindRequest {
        kind: POLICY_MEMBERSHIP,
        remote_id: None,
        input: object([
            ("uuid", Json::str(uuid)),
            ("rule", Json::str(name)),
            ("source", Json::str(source)),
            ("policies", policies.map_or(Json::Null, ids)),
            ("recorded", ids(recorded)),
            ("disabled", Json::Bool(disabled)),
        ]),
    }
}

/// A membership's key as a report names it: the rule's uuid and the policy.
fn membership_key(uuid: &str, policy: i64) -> Json {
    object([
        ("rule", Json::str(uuid)),
        ("policy_id", Json::str(policy.to_string())),
    ])
}

/// The verdict on one membership. *expected*: reconcile would leave the rule
/// in the policy (a desired policy of a rule to run); *holds*: whether the
/// policy holds the rule, `None` when the tenant has no such policy (a policy
/// it no longer lists was deleted, and counts as left). A policy that lacks a
/// rule it should hold, or holds one it should not, is `drifted`.
#[must_use]
pub fn membership_audit(rule: &str, expected: bool, holds: Option<bool>) -> Audit {
    use crate::drift::path::Segment;
    let at = [Segment::Key("ruleNames".to_owned())];
    let name = Json::str(rule);
    let (state, differences) = match (expected, holds) {
        (true, None) => (AuditState::Missing, Vec::new()),
        (true, Some(true)) | (false, None | Some(false)) => (AuditState::InSync, Vec::new()),
        (true, Some(false)) => (
            AuditState::Drifted,
            vec![Difference {
                path: "ruleNames".to_owned(),
                kind: Kind::Missing,
                expected: Some(shown(&super::DRIFT, &at, &name)),
                observed: None,
            }],
        ),
        (false, Some(true)) => (
            AuditState::Drifted,
            vec![Difference {
                path: "ruleNames".to_owned(),
                kind: Kind::Added,
                expected: None,
                observed: Some(shown(&super::DRIFT, &at, &name)),
            }],
        ),
    };
    let held = matches!(state, AuditState::Drifted)
        .then(|| object([("holds", Json::Bool(holds == Some(true)))]));
    let audit = Audit::without_held(state, differences);
    match held {
        Some(held) => audit.with_held(held),
        None => audit,
    }
}

/// What a rule's memberships are judged by.
#[derive(Clone, Copy, Debug)]
pub struct Membership<'a> {
    /// The rule's uuid.
    pub uuid: &'a str,
    /// The rule's name, which policies hold it by.
    pub rule: &'a str,
    /// The policies it is desired in.
    pub desired: &'a [i64],
    /// The policies deployment state records for it.
    pub recorded: &'a [i64],
    /// A rule to disable, which leaves them all.
    pub disabled: bool,
}

/// The findings for a rule's memberships: one for each policy desired or
/// recorded (*read*: the policy by id, `None` where the tenant answered `404`
/// naming it), and, from the tenant's one *listing*, one information note for
/// each other policy that holds the rule (joined by hand). `None` when a
/// policy it read has no `ruleNames`. Reconcile would join and leave nothing
/// exactly when none is `drifted`.
#[must_use]
pub fn membership_findings(
    facts: &Membership<'_>,
    read: &BTreeMap<i64, Option<Object>>,
    listing: &[Object],
) -> Option<Vec<KindFinding>> {
    let known: BTreeSet<i64> = facts
        .desired
        .iter()
        .chain(facts.recorded)
        .copied()
        .collect();
    let mut found = Vec::new();
    for id in &known {
        let held = match read.get(id)? {
            Some(policy) => Some(holds(policy, facts.rule)?),
            None => None,
        };
        let expected = !facts.disabled && facts.desired.contains(id);
        found.push(KindFinding {
            key: membership_key(facts.uuid, *id),
            remote_id: Some(id.to_string()),
            audit: membership_audit(facts.rule, expected, held),
            notes: Vec::new(),
        });
    }
    // A policy that holds the rule and is neither recorded nor desired was
    // joined by hand: information, not drift.
    for (id, _) in holding(listing, facts.rule) {
        if !known.contains(&id) {
            found.push(KindFinding {
                key: membership_key(facts.uuid, id),
                remote_id: Some(id.to_string()),
                audit: Audit::without_held(AuditState::InSync, Vec::new()),
                notes: vec![POLICY_UNRECORDED],
            });
        }
    }
    Some(found)
}

/// The policies a rule is desired in: the block's own, else the tenant's
/// listed policies of the type *source* joins ([`joined`]).
fn desired(
    cx: TenantContext<'_>,
    listing: &[Object],
    own: Option<Vec<i64>>,
    source: &str,
) -> Vec<i64> {
    if let Some(own) = own {
        return own;
    }
    let kind = opentide_core::sysdig::policy_type(source).unwrap_or("falco");
    joined(cx.tenant, listing, kind)
        .iter()
        .filter_map(|id| id.parse().ok())
        .collect()
}

/// The ids of *input*'s `member`, a list of integers.
fn id_list(input: &Json, member: &str) -> Option<Vec<i64>> {
    match input.get(member)? {
        Json::Array(items) => items.iter().map(Json::as_i64).collect(),
        _ => None,
    }
}

// ---- Policy names -------------------------------------------------------

/// The request for the name of policy *id*, which the tenant setup labels
/// *label*.
#[must_use]
pub fn policy_name_request(id: i64, label: &str) -> KindRequest {
    KindRequest {
        kind: POLICY_NAME,
        remote_id: Some(id.to_string()),
        input: object([("policy", Json::Int(id)), ("label", Json::str(label))]),
    }
}

/// A policy's key as a report names it.
fn policy_key(id: i64) -> Json {
    object([("policy_id", Json::str(id.to_string()))])
}

/// The verdict on a policy's name (`held`, `None` when the tenant answered
/// `404` naming it): the name on the tenant must be the label
/// ([`policy_renamed`], the deploy's check). `None` when the answer has no
/// name.
#[must_use]
pub fn policy_name_audit(label: &str, held: Option<&Object>) -> Option<Audit> {
    use crate::drift::path::Segment;
    let Some(held) = held else {
        return Some(Audit::without_held(AuditState::Missing, Vec::new()));
    };
    let Some(Json::Str(name)) = held.get("name") else {
        return None;
    };
    if !policy_renamed(name, label) {
        return Some(Audit::without_held(AuditState::InSync, Vec::new()));
    }
    let at = [Segment::Key("name".to_owned())];
    Some(
        Audit::without_held(
            AuditState::Drifted,
            vec![Difference {
                path: "name".to_owned(),
                kind: Kind::Changed,
                expected: Some(shown(&super::DRIFT, &at, &Json::str(label))),
                observed: Some(shown(&super::DRIFT, &at, &Json::str(name))),
            }],
        )
        .with_held(Json::Object(held.clone())),
    )
}

// ---- The reads ----------------------------------------------------------

impl Client<'_> {
    /// The policy *id* by `GET /api/v2/policies/{id}`, once a tenant run
    /// (`None`: the tenant answered `404` naming it).
    async fn audited_policy(&self, id: i64) -> Result<Option<Object>, AuditError> {
        let key = id.to_string();
        if let Some(read) = self
            .policies
            .read
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&key)
        {
            return Ok(read.clone());
        }
        let path = self.policy_path(&key).map_err(AuditError::from)?;
        let read = match self
            .read_object(&path, &key, &format!("read policy {key}"))
            .await?
        {
            Some(Json::Object(policy)) => Some(policy),
            Some(_) => return Err(AuditError::new(AuditFailure::Unreadable)),
            None => None,
        };
        self.policies
            .read
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .insert(key, read.clone());
        Ok(read)
    }

    /// The tenant's policy listing for a read-back, once a tenant run.
    async fn audited_listing(&self) -> Result<Arc<Vec<Object>>, AuditError> {
        self.listed_policies().await.map_err(audit_error)
    }
}

/// Whether *policy* holds the rule *name*; `None` without a `ruleNames` list.
fn holds(policy: &Object, name: &str) -> Option<bool> {
    match policy.get("ruleNames")? {
        Json::Array(names) => Some(names.iter().any(|held| held.as_str() == Some(name))),
        _ => None,
    }
}

impl Sysdig {
    async fn audit_falco(
        &self,
        cx: TenantContext<'_>,
        request: &KindRequest,
    ) -> Result<Vec<KindFinding>, AuditError> {
        let unreadable = || AuditError::new(AuditFailure::Unreadable);
        let kind = match request.input.get("kind").and_then(Json::as_str) {
            Some(text) => EntryKind::parse(text).ok_or_else(unreadable)?,
            None => return Err(unreadable()),
        };
        let wanted = falco_wanted(&request.input);
        let id = request.remote_id.clone().ok_or_else(unreadable)?;
        let index = self.audit_index(&cx.tenant.label.tenant);
        let client = self.client(cx, &index);
        let path = client.entry_path(kind, &id).map_err(AuditError::from)?;
        let held = client
            .read_object(&path, &id, &format!("read {} {id}", kind.as_str()))
            .await?;
        let audit = falco_audit_held(wanted.as_ref(), held.as_ref()).ok_or_else(unreadable)?;
        Ok(vec![KindFinding {
            key: falco_key(&request.input),
            remote_id: Some(id),
            audit,
            notes: Vec::new(),
        }])
    }

    async fn audit_membership(
        &self,
        cx: TenantContext<'_>,
        request: &KindRequest,
    ) -> Result<Vec<KindFinding>, AuditError> {
        let unreadable = || AuditError::new(AuditFailure::Unreadable);
        let text = |key: &str| {
            request
                .input
                .get(key)
                .and_then(Json::as_str)
                .map(str::to_owned)
                .ok_or_else(unreadable)
        };
        let (uuid, rule, source) = (text("uuid")?, text("rule")?, text("source")?);
        let own = id_list(&request.input, "policies");
        let recorded = id_list(&request.input, "recorded").ok_or_else(unreadable)?;
        let disabled = request.input.get("disabled") == Some(&Json::Bool(true));
        let index = self.audit_index(&cx.tenant.label.tenant);
        let client = self.client(cx, &index);
        let listing = client.audited_listing().await?;
        let desired = desired(cx, &listing, own, &source);
        let mut read = BTreeMap::new();
        for id in desired.iter().chain(&recorded) {
            read.insert(*id, client.audited_policy(*id).await?);
        }
        let facts = Membership {
            uuid: &uuid,
            rule: &rule,
            desired: &desired,
            recorded: &recorded,
            disabled,
        };
        membership_findings(&facts, &read, &listing).ok_or_else(unreadable)
    }

    async fn audit_policy_name(
        &self,
        cx: TenantContext<'_>,
        request: &KindRequest,
    ) -> Result<Vec<KindFinding>, AuditError> {
        let unreadable = || AuditError::new(AuditFailure::Unreadable);
        let id = request
            .input
            .get("policy")
            .and_then(Json::as_i64)
            .ok_or_else(unreadable)?;
        let label = request
            .input
            .get("label")
            .and_then(Json::as_str)
            .ok_or_else(unreadable)?;
        let index = self.audit_index(&cx.tenant.label.tenant);
        let client = self.client(cx, &index);
        let policy = client.audited_policy(id).await?;
        let audit = policy_name_audit(label, policy.as_ref()).ok_or_else(unreadable)?;
        Ok(vec![KindFinding {
            key: policy_key(id),
            remote_id: Some(id.to_string()),
            audit,
            notes: Vec::new(),
        }])
    }

    /// A client for a read-back on the tenant's shared listing.
    fn client<'a>(&self, cx: TenantContext<'a>, index: &'a PolicyIndex) -> Client<'a> {
        Client::new(cx, index)
            .with_clock(Arc::clone(&self.clock))
            .auditing()
    }
}

impl KindAuditor for Sysdig {
    /// One object, or a rule's memberships, read by `GET` only: the entry by
    /// id (`/api/secure/falco/macros/{id}`, lists likewise), the policy by id
    /// (`/api/v2/policies/{id}`, once a tenant run) and the one policy listing.
    fn audit_kind<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>> {
        Box::pin(async move {
            resolve(cx).map_err(AuditError::from)?;
            match request.kind {
                FALCO_DEFINITION => self.audit_falco(cx, request).await,
                POLICY_MEMBERSHIP => self.audit_membership(cx, request).await,
                POLICY_NAME => self.audit_policy_name(cx, request).await,
                _ => Err(AuditError::new(AuditFailure::Unreadable)),
            }
        })
    }
}
