//! `deploy --dry-run` on Sysdig (#3548; sysdig-1.1, Plan, dry run, and
//! `--json`): the order of a tenant's rows, and the policies a rule binds to.
//!
//! A real run sends, per tenant, the Falco definitions it creates or updates
//! before any rule, so the plan lists them first ([`place`]). A Sysdig rule's
//! row carries `policies`, the ids it binds to (the block's, else the
//! tenant's listed ones of the type its source joins), and the plan prints
//! them with the names the tenant's snapshot gives them ([`policies_shown`]).

use opentide_workspace::state::sysdig::PLATFORM;

use super::deploy::{DryRun, Names};
use crate::json::Json;

/// The actions of a definition row that a run sends before the tenant's
/// rules; a delete or a retirement goes after them.
const BEFORE_RULES: [&str; 3] = ["create", "update", "unchanged"];

/// *rows* added to *changes*, in the order a real run sends them: a Falco
/// definition a run creates or updates goes before the first rule row of its
/// tenant, anything else (a retirement, a delete) at the end.
pub(crate) fn place(changes: &mut Vec<Json>, rows: Vec<Json>) {
    for row in rows {
        let text = |key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
        let before = row.get("kind").is_some()
            && text("action").is_some_and(|action| BEFORE_RULES.contains(&action.as_str()));
        let first_rule = before
            .then(|| {
                changes.iter().position(|held| {
                    held.get("kind").is_none()
                        && held.get("platform").and_then(Json::as_str) == Some(PLATFORM)
                        && held.get("tenant").and_then(Json::as_str) == text("tenant").as_deref()
                })
            })
            .flatten();
        match first_rule {
            Some(at) => changes.insert(at, row),
            None => changes.push(row),
        }
    }
}

/// Each Sysdig rule row of the plan with `policies`, the ids it binds to on
/// its tenant, and the names the tenant's snapshot gives them kept in
/// [`DryRun::policy_names`]. A rule that binds to none (a tuning, a rule to
/// disable) has no `policies`.
pub(crate) fn with_policies(
    dry: &mut DryRun,
    workspace: &opentide_workspace::Workspace,
    owned: &opentide_compile::Owned,
) {
    let Some(Json::Array(changes)) = dry.result.get("changes") else {
        return;
    };
    let key = opentide_schema::platforms::PlatformKey::new(PLATFORM);
    let tenants = opentide_compile::plan::tenants(&owned.config, &key);
    let cx = owned.context(workspace.index());
    let mut names = Names::new();
    let rows: Vec<Json> = changes
        .iter()
        .map(|row| {
            let Some(ids) = bound(row, workspace, tenants, &cx) else {
                return row.clone();
            };
            let Json::Object(members) = row else {
                return row.clone();
            };
            let tenant = row.get("tenant").and_then(Json::as_str).unwrap_or_default();
            names_of(workspace, tenant, &ids, &mut names);
            let mut members = members.clone();
            members.insert(
                "policies".to_owned(),
                Json::Array(ids.into_iter().map(Json::Int).collect()),
            );
            Json::Object(members)
        })
        .collect();
    dry.policy_names = names;
    let changes = Json::Array(rows);
    dry.outcome
        .data
        .insert("changes".to_owned(), changes.clone());
    if let Json::Object(members) = &mut dry.result {
        members.insert("changes".to_owned(), changes);
    }
}

/// The policy ids the rule of *row* binds to; `None` when it is no Sysdig
/// rule to deploy, or binds to none.
fn bound(
    row: &Json,
    workspace: &opentide_workspace::Workspace,
    tenants: &[opentide_compile::config::Tenant],
    cx: &opentide_compile::Context<'_>,
) -> Option<Vec<i64>> {
    let text = |key: &str| row.get(key).and_then(Json::as_str);
    if text("platform") != Some(PLATFORM)
        || row.get("kind").is_some()
        || row.get("fails") == Some(&Json::Bool(true))
        || !matches!(text("action"), Some("create" | "update" | "unchanged"))
    {
        return None;
    }
    let tenant = tenants
        .iter()
        .find(|held| Some(held.name.as_str()) == text("tenant"))?;
    let rule = super::validate_live::rule_of(workspace, text("uuid")?)?;
    let ids = opentide_compile::sysdig::bound_policies(cx, &rule, tenant).ok()?;
    (!ids.is_empty()).then_some(ids)
}

/// *names* with the names *tenant*'s snapshot gives *ids*; none for a tenant
/// without a snapshot or a policy it does not list.
fn names_of(
    workspace: &opentide_workspace::Workspace,
    tenant: &str,
    ids: &[i64],
    names: &mut Names,
) {
    let Ok(Some(listed)) = opentide_workspace::catalogs::sysdig::policies(
        workspace.fs().as_ref(),
        workspace.root(),
        tenant,
    ) else {
        return;
    };
    for policy in listed.into_iter().filter(|policy| ids.contains(&policy.id)) {
        names.insert((tenant.to_owned(), policy.id), policy.name);
    }
}

/// How the plan shows the policies of *row*: `policies 102 (Name), 103`; the
/// name is the snapshot's, left out where it gives none. `None` for a row
/// that binds to none.
pub(crate) fn policies_shown(row: &Json, names: &Names) -> Option<String> {
    let Some(Json::Array(ids)) = row.get("policies") else {
        return None;
    };
    let tenant = row.get("tenant").and_then(Json::as_str).unwrap_or_default();
    let shown: Vec<String> = ids
        .iter()
        .filter_map(Json::as_i64)
        .map(|id| match names.get(&(tenant.to_owned(), id)) {
            Some(name) => format!("{id} ({name})"),
            None => id.to_string(),
        })
        .collect();
    (!shown.is_empty()).then(|| format!("policies {}", shown.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(json: &str) -> Json {
        Json::parse(json).unwrap_or(Json::Null)
    }

    fn rule_row(tenant: &str) -> Json {
        row(&format!(
            r#"{{"platform":"sysdig","tenant":"{tenant}","name":"Rule","action":"update"}}"#
        ))
    }

    fn definition(tenant: &str, action: &str) -> Json {
        row(&format!(
            r#"{{"platform":"sysdig","tenant":"{tenant}","name":"x","kind":"list","action":"{action}"}}"#
        ))
    }

    fn actions(rows: &[Json]) -> Vec<String> {
        rows.iter()
            .map(|row| {
                format!(
                    "{}:{}:{}",
                    row.get("tenant").and_then(Json::as_str).unwrap_or(""),
                    if row.get("kind").is_some() {
                        "def"
                    } else {
                        "rule"
                    },
                    row.get("action").and_then(Json::as_str).unwrap_or("")
                )
            })
            .collect()
    }

    #[test]
    fn a_definition_goes_before_the_first_rule_of_its_own_tenant() {
        let mut changes = vec![rule_row("a"), rule_row("b"), rule_row("b")];
        place(
            &mut changes,
            vec![definition("b", "create"), definition("a", "unchanged")],
        );
        assert_eq!(
            actions(&changes),
            [
                "a:def:unchanged",
                "a:rule:update",
                "b:def:create",
                "b:rule:update",
                "b:rule:update"
            ]
        );
    }

    #[test]
    fn a_delete_or_a_definition_with_no_rule_goes_last() {
        let mut changes = vec![rule_row("a")];
        place(
            &mut changes,
            vec![
                definition("a", "delete"),
                definition("c", "create"),
                definition("a", "retire"),
            ],
        );
        assert_eq!(
            actions(&changes),
            [
                "a:rule:update",
                "a:def:delete",
                "c:def:create",
                "a:def:retire"
            ]
        );
    }

    #[test]
    fn the_ids_are_shown_with_the_names_a_snapshot_gives() {
        let mut names = Names::new();
        names.insert(("a".to_owned(), 102), "Runtime".to_owned());
        names.insert(("b".to_owned(), 103), "Other tenant's".to_owned());
        let row =
            row(r#"{"platform":"sysdig","tenant":"a","action":"update","policies":[102,103]}"#);
        assert_eq!(
            policies_shown(&row, &names).as_deref(),
            Some("policies 102 (Runtime), 103")
        );
        assert_eq!(policies_shown(&rule_row("a"), &names), None);
        let none = row_none();
        assert_eq!(policies_shown(&none, &names), None);
    }

    fn row_none() -> Json {
        row(r#"{"platform":"sysdig","tenant":"a","action":"update","policies":[]}"#)
    }
}
