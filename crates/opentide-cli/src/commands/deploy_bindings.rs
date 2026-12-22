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

/// Each Sysdig rule row of the plan with `policies` (sysdig-1.1, Plan, dry
/// run, and `--json`): `join`, the policies the rule would be added to,
/// `leave`, those it would be taken out of, `unrecorded`, which only the
/// tenant can say (a dry run reads none), so always empty, and `unresolved`,
/// the tenant's listed policies a deploy picks by type, which a dry run
/// without the tenant's snapshot cannot name (not in sysdig-1.1's shape:
/// it keeps them out of `join`). The names the
/// tenant's snapshot gives them are kept in [`DryRun::policy_names`].
pub(crate) fn with_policies(
    dry: &mut DryRun,
    workspace: &opentide_workspace::Workspace,
    owned: &opentide_compile::Owned,
    records: bool,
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
            let Some(Moves {
                join,
                leave,
                unresolved,
            }) = moves(row, workspace, tenants, &cx, records)
            else {
                return row.clone();
            };
            let Json::Object(members) = row else {
                return row.clone();
            };
            let tenant = row.get("tenant").and_then(Json::as_str).unwrap_or_default();
            names_of(
                workspace,
                tenant,
                &[&join[..], &leave[..], &unresolved[..]].concat(),
                &mut names,
            );
            let ids = |ids: Vec<i64>| Json::Array(ids.into_iter().map(Json::Int).collect());
            let mut members = members.clone();
            members.insert(
                "policies".to_owned(),
                Json::object([
                    ("join", ids(join)),
                    ("leave", ids(leave)),
                    ("unrecorded", Json::Array(Vec::new())),
                    ("unresolved", ids(unresolved)),
                ]),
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

/// What the rule of a plan row would do to its policies ([`moves`]).
struct Moves {
    join: Vec<i64>,
    leave: Vec<i64>,
    unresolved: Vec<i64>,
}

/// The policies the rule of *row* would join and leave, from the policies it
/// is to join and those deployment state records for it (none for a rule a
/// replacement creates anew); a rule to disable leaves every recorded or
/// named one, and a tuning moves none. `None` when *row* is no Sysdig rule
/// to create, update or disable.
fn moves(
    row: &Json,
    workspace: &opentide_workspace::Workspace,
    tenants: &[opentide_compile::config::Tenant],
    cx: &opentide_compile::Context<'_>,
    records: bool,
) -> Option<Moves> {
    let text = |key: &str| row.get(key).and_then(Json::as_str);
    let mut action = text("action")?;
    // A rule with no id is planned `adopt` whatever its status does; what it
    // would do to its policies is what its status does (a create joins, a
    // disable leaves, a delete moves none).
    if action == "adopt" {
        action = opentide_compile::plan::action(
            cx.statuses,
            PLATFORM,
            true,
            text("status").unwrap_or_default(),
            &|| None,
        );
    }
    if text("platform") != Some(PLATFORM)
        || row.get("kind").is_some()
        || row.get("fails") == Some(&Json::Bool(true))
        || row.get("retired") == Some(&Json::Bool(true))
        || !matches!(action, "create" | "update" | "disable")
    {
        return None;
    }
    let (uuid, name) = (text("uuid")?, text("tenant")?);
    let tenant = tenants.iter().find(|held| held.name == name)?;
    let rule = super::validate_live::rule_of(workspace, uuid)?;
    let recorded: Vec<i64> = if action == "create" || row.get("replaces").is_some() {
        Vec::new()
    } else {
        // The binding the run sees: a pull or merge request run's record's
        // when the shard has none.
        opentide_workspace::state::inflight::seen_sysdig(
            workspace.fs().as_ref(),
            workspace.root(),
            uuid,
            name,
            records,
        )
        .ok()?
        .map(|held| held.recorded.policies)
        .unwrap_or_default()
    };
    let bound = opentide_compile::sysdig::bound_policies(cx, &rule, tenant).ok()?;
    let held = |id: &i64| bound.named.contains(id) || bound.unresolved.contains(id);
    if action == "disable" {
        let mut leave = recorded;
        leave.extend(bound.named);
        leave.sort_unstable();
        leave.dedup();
        return Some(Moves {
            join: Vec::new(),
            leave,
            unresolved: bound.unresolved,
        });
    }
    let join = bound
        .named
        .iter()
        .copied()
        .filter(|id| !recorded.contains(id))
        .collect();
    let leave = recorded.iter().copied().filter(|id| !held(id)).collect();
    Some(Moves {
        join,
        leave,
        unresolved: bound.unresolved,
    })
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

/// How the plan shows the policies of *row*: `joins 102 (Name), 103 · leaves
/// 101`; the name is the snapshot's, left out where it gives none. `None`
/// for a row that joins and leaves none.
pub(crate) fn policies_shown(row: &Json, names: &Names) -> Option<String> {
    let policies = row.get("policies")?;
    let tenant = row.get("tenant").and_then(Json::as_str).unwrap_or_default();
    let list = |key: &str| -> Option<String> {
        let Some(Json::Array(ids)) = policies.get(key) else {
            return None;
        };
        let shown: Vec<String> = ids
            .iter()
            .filter_map(Json::as_i64)
            .map(|id| match names.get(&(tenant.to_owned(), id)) {
                Some(name) => format!("{id} ({name})"),
                None => id.to_string(),
            })
            .collect();
        let label = if key == "unresolved" {
            "by type at deploy".to_owned()
        } else {
            format!("{key}s")
        };
        (!shown.is_empty()).then(|| format!("{label} {}", shown.join(", ")))
    };
    let parts: Vec<String> = ["join", "leave", "unresolved"]
        .iter()
        .filter_map(|key| list(key))
        .collect();
    (!parts.is_empty()).then(|| parts.join(&format!(" {} ", crate::render::glyphs::SEPARATOR)))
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
        let row = row(
            r#"{"platform":"sysdig","tenant":"a","action":"update","policies":{"join":[102,103],"leave":[7],"unrecorded":[]}}"#,
        );
        assert_eq!(
            policies_shown(&row, &names).as_deref(),
            Some("joins 102 (Runtime), 103 · leaves 7")
        );
        assert_eq!(policies_shown(&rule_row("a"), &names), None);
        let none = row_none();
        assert_eq!(policies_shown(&none, &names), None);
    }

    fn row_none() -> Json {
        row(
            r#"{"platform":"sysdig","tenant":"a","action":"update","policies":{"join":[],"leave":[],"unrecorded":[]}}"#,
        )
    }
}
