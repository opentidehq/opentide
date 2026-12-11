//! `deploy --dry-run` on Sysdig (#3509; sysdig-1.1, Plan, dry run, and
//! `--json`): Sysdig keeps a rule's name on update, so a deploy replaces a
//! rule whose name changes, or that becomes or stops being a tuning (#3479).
//! The dry run makes the same decision offline, from the binding deployment
//! state records and the body the plan compiled for the tenant, and its row
//! carries the rule being replaced: `replaces` (its id) and `replaces_name`.
//! The plan prints it as `replace (rename)`.

use opentide_workspace::state::sysdig::{PLATFORM, SysdigBinding};

use super::deploy::DryRun;
use super::deploy_state::Shard;
use crate::json::Json;

/// The rule a replacement retires: the one the binding holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Replaced {
    /// Its Sysdig id (`replaces`).
    pub id: String,
    /// Its name as deployed (`replaces_name`).
    pub name: String,
}

/// The rule a deploy would replace on the tenant whose binding is *bound*,
/// for a block compiled to the rule *name*, a tuning when *tuning*: the
/// bound rule when its name differs, or when the binding's `tuning` differs
/// from the block's, as a deploy decides. A block to disable that is a
/// tuning is deleted, not replaced (*disabling*).
pub(crate) fn replacement(
    bound: &SysdigBinding,
    name: &str,
    tuning: bool,
    disabling: bool,
) -> Option<Replaced> {
    if disabling && tuning {
        return None;
    }
    let renamed = bound.recorded.name != name;
    let flipped = bound.recorded.tuning != tuning;
    (renamed || flipped).then(|| Replaced {
        id: bound.id.clone(),
        name: bound.recorded.name.clone(),
    })
}

/// The Falco rule name and whether it is a tuning, from the body *payloads*
/// show for the rule *uuid* on *tenant* (`name`, `details.append`): `None`
/// when they show none (a rule that does not compile, or sent nothing).
fn compiled(payloads: Option<&Json>, uuid: &str, tenant: &str) -> Option<(String, bool)> {
    let Some(Json::Array(entries)) = payloads?.get(PLATFORM) else {
        return None;
    };
    let canonical = opentide_compile::rule::canonical_uuid(uuid);
    let body = entries
        .iter()
        .find(|entry| {
            entry
                .get("uuid")
                .and_then(Json::as_str)
                .is_some_and(|found| opentide_compile::rule::canonical_uuid(found) == canonical)
        })?
        .get("bodies")?
        .get(tenant)?;
    let name = body.get("name").and_then(Json::as_str)?.to_owned();
    let tuning = body
        .get("details")
        .and_then(|details| details.get("append"))
        == Some(&Json::Bool(true));
    Some((name, tuning))
}

/// The row of *changes* at *row* with the rule it replaces.
fn with_replaced(row: &Json, replaced: &Replaced) -> Json {
    let Json::Object(members) = row else {
        return row.clone();
    };
    let mut members = members.clone();
    members.insert("replaces".to_owned(), Json::str(&replaced.id));
    members.insert("replaces_name".to_owned(), Json::str(&replaced.name));
    Json::Object(members)
}

/// The replacement of a row of a dry run's `changes`: a Sysdig `update` or
/// `disable` on a tenant whose binding *binding* reads, and that compiled.
fn row_replacement(
    row: &Json,
    payloads: Option<&Json>,
    binding: &dyn Fn(&str, &str) -> Option<SysdigBinding>,
) -> Option<Replaced> {
    let text = |key: &str| row.get(key).and_then(Json::as_str);
    if text("platform") != Some(PLATFORM)
        || row.get("fails") == Some(&Json::Bool(true))
        || row.get("retired") == Some(&Json::Bool(true))
    {
        return None;
    }
    let disabling = match text("action") {
        Some("update") => false,
        Some("disable") => true,
        _ => return None,
    };
    let (uuid, tenant) = (text("uuid")?, text("tenant")?);
    let bound = binding(uuid, tenant)?;
    let (name, tuning) = compiled(payloads, uuid, tenant)?;
    replacement(&bound, &name, tuning, disabling)
}

/// The rows of *changes* a deploy would replace, each with the rule it
/// replaces; `None` when there is none.
fn replaced_rows(
    changes: &[Json],
    payloads: Option<&Json>,
    binding: &dyn Fn(&str, &str) -> Option<SysdigBinding>,
) -> Option<Vec<Json>> {
    let mut touched = false;
    let rows = changes
        .iter()
        .map(|row| match row_replacement(row, payloads, binding) {
            Some(replaced) => {
                touched = true;
                with_replaced(row, &replaced)
            }
            None => row.clone(),
        })
        .collect();
    touched.then_some(rows)
}

/// The dry run's Sysdig replacements (#3509), in `changes`: a run that
/// fails for another rule still shows them.
pub(crate) fn with_replacements(dry: &mut DryRun, workspace: &opentide_workspace::Workspace) {
    let Some(Json::Array(changes)) = dry.result.get("changes") else {
        return;
    };
    let fs = workspace.fs().as_ref();
    let binding = |uuid: &str, tenant: &str| {
        Shard::load(fs, workspace.root(), uuid)
            .ok()?
            .sysdig_binding(tenant)
    };
    let Some(rows) = replaced_rows(changes, dry.result.get("payloads"), &binding) else {
        return;
    };
    let changes = Json::Array(rows);
    dry.outcome
        .data
        .insert("changes".to_owned(), changes.clone());
    if let Json::Object(members) = &mut dry.result {
        members.insert("changes".to_owned(), changes);
    }
}

/// What the plan's row says of the rule *row* replaces: the old name and
/// the new one, the body *payloads* show for the tenant; `None` when it
/// replaces none.
pub(crate) fn replace_note(row: &Json, payloads: Option<&Json>) -> Option<String> {
    let old = row.get("replaces_name").and_then(Json::as_str)?;
    let text = |key: &str| row.get(key).and_then(Json::as_str);
    match compiled(payloads, text("uuid")?, text("tenant")?) {
        Some((new, _)) => Some(format!("replaces '{old}' with '{new}'")),
        None => Some(format!("replaces '{old}'")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::state::sysdig::Recorded;

    const UUID: &str = "00000000-0000-4000-8047-000000000032";

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap_or(Json::Null)
    }

    fn bound(id: &str, name: &str) -> SysdigBinding {
        SysdigBinding::new(id, Recorded::new(name, vec![7]))
    }

    /// A binding of a tuning of the rule *name*.
    fn bound_tuning(id: &str, name: &str) -> SysdigBinding {
        SysdigBinding::new(id, Recorded::new(name, Vec::new()).with_tuning(true))
    }

    fn row(action: &str, tenant: &str) -> Json {
        json(&format!(
            r#"{{"action":"{action}","name":"Rule","platform":"sysdig","status":"STAGING","tenant":"{tenant}","uuid":"{UUID}"}}"#
        ))
    }

    fn payloads(name: &str, append: bool) -> Json {
        json(&format!(
            r#"{{"sysdig":[{{"uuid":"{UUID}","bodies":{{"lab":{{"name":"{name}","details":{{"append":{append}}}}}}}}}]}}"#
        ))
    }

    fn replaced(id: &str, name: &str) -> Option<Replaced> {
        Some(Replaced {
            id: id.to_owned(),
            name: name.to_owned(),
        })
    }

    #[test]
    fn a_rename_is_a_replacement_of_the_bound_rule() {
        assert_eq!(
            replacement(&bound("98", "Old"), "New", false, false),
            replaced("98", "Old")
        );
        // A rename disabled is replaced as well.
        assert_eq!(
            replacement(&bound("98", "Old"), "New", false, true),
            replaced("98", "Old")
        );
    }

    #[test]
    fn the_same_name_and_kind_is_no_replacement() {
        assert_eq!(
            replacement(&bound("98", "Same"), "Same", false, false),
            None
        );
        assert_eq!(replacement(&bound("98", "Same"), "Same", false, true), None);
        // A tuning still a tuning of the same rule.
        assert_eq!(
            replacement(&bound_tuning("98", "Same"), "Same", true, false),
            None
        );
    }

    #[test]
    fn a_block_that_becomes_or_stops_being_a_tuning_is_a_replacement() {
        assert_eq!(
            replacement(&bound("98", "Same"), "Same", true, false),
            replaced("98", "Same")
        );
        assert_eq!(
            replacement(&bound_tuning("97", "Same"), "Same", false, false),
            replaced("97", "Same")
        );
        // Disabled, a block that stops being a tuning is replaced too.
        assert_eq!(
            replacement(&bound_tuning("97", "Same"), "Same", false, true),
            replaced("97", "Same")
        );
    }

    #[test]
    fn a_tuning_to_disable_is_deleted_not_replaced() {
        assert_eq!(replacement(&bound("98", "Old"), "New", true, true), None);
        assert_eq!(
            replacement(&bound_tuning("98", "Same"), "Same", true, true),
            None
        );
        // Enabled, the same rename is replaced.
        assert_eq!(
            replacement(&bound("98", "Old"), "New", true, false),
            replaced("98", "Old")
        );
    }

    #[test]
    fn the_compiled_name_and_kind_come_from_the_tenants_body() {
        assert_eq!(
            compiled(Some(&payloads("New", false)), UUID, "lab"),
            Some(("New".to_owned(), false))
        );
        assert_eq!(
            compiled(Some(&payloads("Base", true)), UUID, "lab"),
            Some(("Base".to_owned(), true))
        );
        // Another tenant, another rule, another platform, no payloads.
        assert_eq!(compiled(Some(&payloads("New", false)), UUID, "prod"), None);
        let other = "00000000-0000-4000-8047-000000000099";
        assert_eq!(compiled(Some(&payloads("New", false)), other, "lab"), None);
        assert_eq!(
            compiled(Some(&json(r#"{"elastic":[]}"#)), UUID, "lab"),
            None
        );
        assert_eq!(compiled(None, UUID, "lab"), None);
        // An upper-case UUID is the same rule.
        assert_eq!(
            compiled(Some(&payloads("New", false)), &UUID.to_uppercase(), "lab"),
            Some(("New".to_owned(), false))
        );
    }

    #[test]
    fn only_a_sysdig_update_or_disable_that_compiled_is_read() {
        let binding = |uuid: &str, tenant: &str| {
            (uuid == UUID && tenant == "lab").then(|| bound("98", "Old"))
        };
        let shown = payloads("New", false);
        let replace = |row: &Json| row_replacement(row, Some(&shown), &binding);
        assert_eq!(replace(&row("update", "lab")), replaced("98", "Old"));
        assert_eq!(replace(&row("disable", "lab")), replaced("98", "Old"));
        for action in ["create", "delete", "upsert"] {
            assert_eq!(replace(&row(action, "lab")), None, "{action}");
        }
        // No binding on the tenant.
        assert_eq!(replace(&row("update", "prod")), None);
        let mut other = row("update", "lab");
        if let Json::Object(members) = &mut other {
            members.insert("platform".to_owned(), Json::str("datadog"));
        }
        assert_eq!(replace(&other), None);
        for flag in ["fails", "retired"] {
            let mut flagged = row("update", "lab");
            if let Json::Object(members) = &mut flagged {
                members.insert(flag.to_owned(), Json::Bool(true));
            }
            assert_eq!(replace(&flagged), None, "{flag}");
        }
        // Not compiled for the tenant.
        assert_eq!(row_replacement(&row("update", "lab"), None, &binding), None);
        // Unrenamed, the block now a tuning of the rule it held.
        let flipped = payloads("Old", true);
        assert_eq!(
            row_replacement(&row("update", "lab"), Some(&flipped), &binding),
            replaced("98", "Old")
        );
        // Unrenamed.
        let same = payloads("Old", false);
        assert_eq!(
            row_replacement(&row("update", "lab"), Some(&same), &binding),
            None
        );
    }

    #[test]
    fn a_replaced_row_carries_replaces_and_replaces_name() {
        let binding = |_: &str, tenant: &str| (tenant == "lab").then(|| bound("98", "Old"));
        let changes = vec![row("update", "lab"), row("update", "prod")];
        let rows = replaced_rows(&changes, Some(&payloads("New", false)), &binding);
        let Some(rows) = rows else {
            panic!("a replacement");
        };
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[0].get("replaces"), Some(&Json::str("98")));
        assert_eq!(rows[0].get("replaces_name"), Some(&Json::str("Old")));
        assert_eq!(rows[0].get("action"), Some(&Json::str("update")));
        assert_eq!(rows[1], changes[1]);
        // Nothing replaced: no rows.
        let same = payloads("Old", false);
        assert_eq!(replaced_rows(&changes, Some(&same), &binding), None);
        // A row that is not an object is kept.
        assert_eq!(
            with_replaced(
                &Json::Null,
                &Replaced {
                    id: "1".into(),
                    name: "x".into()
                }
            ),
            Json::Null
        );
    }

    #[test]
    fn the_note_names_the_old_and_the_new_name() {
        let mut replaced = row("update", "lab");
        if let Json::Object(members) = &mut replaced {
            members.insert("replaces_name".to_owned(), Json::str("Old"));
        }
        let shown = payloads("New", false);
        assert_eq!(
            replace_note(&replaced, Some(&shown)).as_deref(),
            Some("replaces 'Old' with 'New'")
        );
        assert_eq!(
            replace_note(&replaced, None).as_deref(),
            Some("replaces 'Old'")
        );
        assert_eq!(replace_note(&row("update", "lab"), Some(&shown)), None);
    }
}
