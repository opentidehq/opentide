//! `deploy --dry-run` with a tenant's credentials (#3437;
//! microsoft-defender-1.5, Dry run): each Microsoft Defender rule the plan
//! would write is read (`GET`, never a write) and its row says what a real
//! run would do: `create`, `update` or `disable` with the paths that differ
//! (`changed`), `unchanged`, or `absent`. A tenant whose `setup` names an
//! unset `$NAME` is not read: the plan stays offline, as the warning about
//! the unset variables says. A read that fails warns
//! `microsoft_defender_rule_unread` and leaves its row as it was.

use opentide_compile::plan;
use opentide_connectors::connector::{DeployError, Deployer, TenantContext};
use opentide_connectors::credentials::Mode;
use opentide_connectors::microsoft_defender::{self, Deployed, MicrosoftDefender, Sent};
use opentide_schema::platforms::PlatformKey;
use tokio_util::sync::CancellationToken;

use super::deploy::{Context, DryRun};
use crate::json::{Json, Object};

/// The warning code of a rule a dry run with credentials could not read.
pub const RULE_UNREAD: &str = "microsoft_defender_rule_unread";

/// One rule a tenant's dry run reads: its row in `changes`, its Defender
/// rule id and the update body the plan shows for the tenant.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Read {
    /// The row's index in `changes`.
    pub row: usize,
    /// `opentide-<uuid>`.
    pub id: String,
    /// The `PATCH` body a real run compares with the stored rule.
    pub body: Json,
    /// A DISABLEMENT: a `404` is `absent`, a difference `disable`.
    pub disabling: bool,
}

/// The rules of *changes* a dry run reads on Defender's tenant *tenant*:
/// each row of an active status (`upsert`) or a DISABLEMENT (`disable`) the
/// plan sends there whose `PATCH` the payloads show; never a DELETION, a
/// retirement, or a rule that does not compile.
pub(crate) fn reads(changes: &[Json], payloads: Option<&Json>, tenant: &str) -> Vec<Read> {
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    let mut found = Vec::new();
    for (index, row) in changes.iter().enumerate() {
        if text(row, "platform").as_deref() != Some(microsoft_defender::PLATFORM)
            || text(row, "tenant").as_deref() != Some(tenant)
            || row.get("fails") == Some(&Json::Bool(true))
        {
            continue;
        }
        let disabling = match text(row, "action").as_deref() {
            Some("upsert") => false,
            Some("disable") => true,
            _ => continue,
        };
        let Some(uuid) = text(row, "uuid") else {
            continue;
        };
        let Some(body) = patch_body(payloads, &uuid, tenant) else {
            continue;
        };
        found.push(Read {
            row: index,
            id: opentide_compile::microsoft_defender::rule_id_of(&uuid),
            body,
            disabling,
        });
    }
    found
}

/// The body of the `PATCH` the payloads show for the rule *uuid* on
/// *tenant*: the update a real run compares with the stored rule.
fn patch_body(payloads: Option<&Json>, uuid: &str, tenant: &str) -> Option<Json> {
    let Some(Json::Array(entries)) = payloads?.get(microsoft_defender::PLATFORM) else {
        return None;
    };
    let canonical = opentide_compile::rule::canonical_uuid(uuid);
    let entry = entries.iter().find(|entry| {
        entry
            .get("uuid")
            .and_then(Json::as_str)
            .is_some_and(|found| opentide_compile::rule::canonical_uuid(found) == canonical)
    })?;
    let Some(Json::Array(writes)) = entry.get("bodies")?.get(tenant) else {
        return None;
    };
    writes
        .iter()
        .find(|write| write.get("method").and_then(Json::as_str) == Some("PATCH"))?
        .get("body")
        .cloned()
}

/// The row of a rule read as *deployed*: `outcome`, and `changed` when a
/// write would replace something.
pub(crate) fn with_outcome(row: &Json, deployed: &Deployed) -> Json {
    let Json::Object(members) = row else {
        return row.clone();
    };
    let mut members = members.clone();
    let outcome = match deployed.sent {
        Sent::Created => "create",
        Sent::Updated if row.get("action").and_then(Json::as_str) == Some("disable") => "disable",
        Sent::Updated => "update",
        Sent::Unchanged => "unchanged",
        Sent::Absent => "absent",
        // A read never deletes.
        Sent::Deleted => return Json::Object(members),
    };
    members.insert("outcome".to_owned(), Json::str(outcome));
    if !deployed.changed.is_empty() {
        members.insert(
            "changed".to_owned(),
            Json::Array(deployed.changed.iter().map(Json::str).collect()),
        );
    }
    Json::Object(members)
}

/// The warning of a read that failed.
pub(crate) fn unread(message: &str) -> String {
    format!("{RULE_UNREAD}: {message}; the plan shows the write without what it would change")
}

/// The warning of a tenant whose sign-in failed: none of its rules is read.
pub(crate) fn unread_tenant(tenant: &str, message: &str) -> String {
    format!(
        "{RULE_UNREAD}: could not sign in to Microsoft Defender tenant '{tenant}' to read its \
         rules: {message}; the plan shows the writes without what they would change"
    )
}

/// What reading one tenant's rules gave: each read rule's row index and
/// outcome, and the warnings.
#[derive(Debug, Default)]
pub(crate) struct Tenant {
    /// `(row, outcome)` of each rule read.
    pub read: Vec<(usize, Deployed)>,
    /// `microsoft_defender_rule_unread` warnings, in order.
    pub warnings: Vec<String>,
}

/// Reads *rules* on the tenant of *cx*: its sign-in, then one `GET` each.
pub(crate) async fn read_tenant(cx: TenantContext<'_>, rules: &[Read]) -> Tenant {
    let connector = MicrosoftDefender::new();
    let mut done = Tenant::default();
    if let Err(error) = Deployer::open(&connector, cx).await {
        done.warnings
            .push(unread_tenant(&cx.tenant.label.tenant, &message(&error)));
        return done;
    }
    for rule in rules {
        match connector
            .preview(cx, &rule.id, &rule.body, rule.disabling)
            .await
        {
            Ok(deployed) => done.read.push((rule.row, deployed)),
            Err(error) => done.warnings.push(unread(&message(&error))),
        }
    }
    done
}

/// A failure's message, with the connector's when it has one.
fn message(error: &DeployError) -> String {
    error.failure.message.clone()
}

/// The dry run's Defender rows, read on each tenant whose credentials are
/// set (microsoft-defender-1.5, Dry run).
pub(crate) fn with_stored(dry: &mut DryRun, cx: &Context<'_>, owned: &opentide_compile::Owned) {
    if !dry.outcome.ok() {
        return;
    }
    let Some(Json::Array(changes)) = dry.result.get("changes").cloned() else {
        return;
    };
    let payloads = dry.result.get("payloads").cloned();
    let environment = opentide_connectors::Environment::from_pairs(cx.env.iter());
    let is_set = |name: &str| cx.env.get(name).is_some();
    let mut changes = changes;
    let mut touched = false;
    for tenant in plan::tenants(
        &owned.config,
        &PlatformKey::new(microsoft_defender::PLATFORM),
    ) {
        let rules = reads(&changes, payloads.as_ref(), &tenant.name);
        if rules.is_empty() {
            continue;
        }
        // A `$NAME` unset: no credentials, no call (the plan says which).
        let pair = [(microsoft_defender::PLATFORM, tenant.name.as_str())];
        if !plan::unset_variables(&owned.config, &pair, &is_set).is_empty() {
            continue;
        }
        let empty = Object::new();
        let setup = match &tenant.setup {
            Json::Object(setup) => setup,
            _ => &empty,
        };
        let read = match opentide_connectors::deploy_connection(
            microsoft_defender::PLATFORM,
            &tenant.name,
            setup,
            &environment,
            Mode::Required,
            cx.proxy,
        ) {
            Ok((connected, http)) => {
                let cancel = CancellationToken::new();
                let context = TenantContext {
                    tenant: &connected,
                    http: &http,
                    cancel: &cancel,
                };
                opentide_connectors::runtime::block_on(read_tenant(context, &rules)).unwrap_or_else(
                    |error| Tenant {
                        read: Vec::new(),
                        warnings: vec![unread_tenant(&tenant.name, &error.to_string())],
                    },
                )
            }
            Err(error) => Tenant {
                read: Vec::new(),
                warnings: vec![unread_tenant(&tenant.name, &error.to_string())],
            },
        };
        for (row, deployed) in &read.read {
            if let Some(slot) = changes.get_mut(*row) {
                *slot = with_outcome(slot, deployed);
                touched = true;
            }
        }
        dry.warnings.extend(read.warnings);
    }
    if !touched {
        return;
    }
    let changes = Json::Array(changes);
    dry.outcome
        .data
        .insert("changes".to_owned(), changes.clone());
    if let Json::Object(members) = &mut dry.result {
        members.insert("changes".to_owned(), changes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap_or(Json::Null)
    }

    const UUID: &str = "00000000-0000-4000-8047-0000000000d2";

    fn changes() -> Vec<Json> {
        let row = |uuid: &str, action: &str, platform: &str, tenant: &str| {
            json(&format!(
                r#"{{"action":"{action}","name":"r","platform":"{platform}","status":"S","tenant":"{tenant}","uuid":"{uuid}"}}"#
            ))
        };
        vec![
            row(UUID, "upsert", "microsoft_defender", "lab"),
            row(UUID, "upsert", "microsoft_defender", "prod"),
            row(UUID, "delete", "microsoft_defender", "lab"),
            row(UUID, "upsert", "sentinel", "lab"),
            row(
                "00000000-0000-4000-8047-0000000000d4",
                "disable",
                "microsoft_defender",
                "lab",
            ),
            row(
                "00000000-0000-4000-8047-0000000000d9",
                "upsert",
                "microsoft_defender",
                "lab",
            ),
        ]
    }

    fn payloads() -> Json {
        json(&format!(
            r#"{{"microsoft_defender":[
                {{"uuid":"{}","bodies":{{"lab":[{{"method":"PATCH","url":"u","body":{{"status":"enabled"}}}}],"prod":[]}}}},
                {{"uuid":"00000000-0000-4000-8047-0000000000d4","bodies":{{"lab":[{{"method":"PATCH","url":"u","body":{{"status":"disabled"}}}}]}}}}
            ]}}"#,
            UUID.to_uppercase()
        ))
    }

    /// Only the tenant's active and disabled Defender rows with a `PATCH`
    /// are read: not a DELETION, not another platform's, not another
    /// tenant's, not one whose payload has no write.
    #[test]
    fn a_tenant_reads_its_upserts_and_disablements() {
        let payloads = payloads();
        let found = reads(&changes(), Some(&payloads), "lab");
        assert_eq!(
            found,
            [
                Read {
                    row: 0,
                    id: format!("opentide-{UUID}"),
                    body: json(r#"{"status":"enabled"}"#),
                    disabling: false,
                },
                Read {
                    row: 4,
                    id: "opentide-00000000-0000-4000-8047-0000000000d4".to_owned(),
                    body: json(r#"{"status":"disabled"}"#),
                    disabling: true,
                },
            ]
        );
        assert_eq!(reads(&changes(), Some(&payloads), "prod"), []);
        assert_eq!(reads(&changes(), None, "lab"), []);
        let mut failing = changes();
        if let Json::Object(members) = &mut failing[0] {
            members.insert("fails".to_owned(), Json::Bool(true));
        }
        assert_eq!(reads(&failing, Some(&payloads), "lab").len(), 1);
    }

    /// Each outcome is named as the spec's table names it, and `changed`
    /// only when a write would replace something.
    #[test]
    fn each_outcome_is_named() {
        let row = &changes()[0];
        let disable = &changes()[4];
        let outcome = |row: &Json, sent: Sent, changed: &[&str]| {
            let deployed = Deployed {
                sent,
                changed: changed.iter().map(|path| (*path).to_owned()).collect(),
            };
            let read = with_outcome(row, &deployed);
            (
                read.get("outcome")
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                read.get("changed").map(Json::to_compact),
            )
        };
        let named = |text: &str| Some(text.to_owned());
        assert_eq!(outcome(row, Sent::Created, &[]), (named("create"), None));
        assert_eq!(
            outcome(row, Sent::Updated, &["schedule.frequency", "status"]),
            (named("update"), named(r#"["schedule.frequency","status"]"#))
        );
        assert_eq!(
            outcome(row, Sent::Unchanged, &[]),
            (named("unchanged"), None)
        );
        assert_eq!(
            outcome(disable, Sent::Updated, &["status"]),
            (named("disable"), named(r#"["status"]"#))
        );
        assert_eq!(outcome(disable, Sent::Absent, &[]), (named("absent"), None));
        assert_eq!(outcome(row, Sent::Deleted, &[]), (None, None));
        assert_eq!(
            with_outcome(
                &Json::Null,
                &Deployed {
                    sent: Sent::Created,
                    changed: Vec::new(),
                }
            ),
            Json::Null
        );
    }

    #[test]
    fn a_failed_read_says_the_plan_stands() {
        assert_eq!(
            unread("Graph refused to read detection rule x on tenant lab: HTTP 403 (no)"),
            "microsoft_defender_rule_unread: Graph refused to read detection rule x on tenant \
             lab: HTTP 403 (no); the plan shows the write without what it would change"
        );
        assert_eq!(
            unread_tenant("lab", "refused"),
            "microsoft_defender_rule_unread: could not sign in to Microsoft Defender tenant \
             'lab' to read its rules: refused; the plan shows the writes without what they \
             would change"
        );
    }
}
