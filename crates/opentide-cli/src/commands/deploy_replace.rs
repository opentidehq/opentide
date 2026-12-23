//! `deploy --dry-run` on Sysdig (#3509; sysdig-1.1, Plan, dry run, and
//! `--json`): Sysdig keeps a rule's name on update, so a deploy replaces a
//! rule whose name changes, or that becomes or stops being a tuning (#3479).
//! The dry run makes the same decision offline, from the binding deployment
//! state records and the body the plan compiled for the tenant, and its row
//! carries the rule being replaced: `replaces` (its id) and `replaces_name`.
//! The plan prints it as `replace (rename)`, or, under the same name,
//! `replace (becomes a tuning)` or `replace (no longer a tuning)`. A real
//! run's `changes` carry the same keys, decided from the block before
//! anything is sent.

use opentide_workspace::state::sysdig::{PLATFORM, SysdigBinding};

use super::deploy::DryRun;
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
pub(crate) fn compiled(
    payloads: Option<&Json>,
    uuid: &str,
    tenant: &str,
) -> Option<(String, bool)> {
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

/// The Falco rule name a block compiles to and whether it is a tuning, as
/// `opentide_compile::sysdig` derives them: a non-empty `append_to_rule`
/// names a tuning of that rule; otherwise the block's non-empty `name`, else
/// the rule's *rule_name*.
fn block_identity(rule_name: &str, block: &Json) -> (String, bool) {
    let text = |key: &str| {
        block
            .get(key)
            .and_then(Json::as_str)
            .filter(|text| !text.is_empty())
    };
    match text("append_to_rule") {
        Some(tuned) => (tuned.to_owned(), true),
        None => (text("name").unwrap_or(rule_name).to_owned(), false),
    }
}

/// The Falco rule name and kind a rule compiles to on a tenant: by UUID and
/// tenant.
type Identity<'a> = &'a dyn Fn(&str, &str) -> Option<(String, bool)>;

/// The Sysdig binding of a rule on a tenant: by UUID and tenant.
type Binding<'a> = &'a dyn Fn(&str, &str) -> Option<SysdigBinding>;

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
/// `disable` on a tenant whose binding *binding* reads, and whose compiled
/// name and kind *identity* gives.
fn row_replacement(row: &Json, identity: Identity<'_>, binding: Binding<'_>) -> Option<Replaced> {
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
    let (name, tuning) = identity(uuid, tenant)?;
    replacement(&bound, &name, tuning, disabling)
}

/// The rows of *changes* a deploy would replace, each with the rule it
/// replaces; `None` when there is none.
fn replaced_rows(
    changes: &[Json],
    identity: Identity<'_>,
    binding: Binding<'_>,
) -> Option<Vec<Json>> {
    let mut touched = false;
    let rows = changes
        .iter()
        .map(|row| match row_replacement(row, identity, binding) {
            Some(replaced) => {
                touched = true;
                with_replaced(row, &replaced)
            }
            None => row.clone(),
        })
        .collect();
    touched.then_some(rows)
}

/// A real run's *changes* without the replacement of each rule row 3c kept
/// (#4549), named by platform, tenant and UUID in *kept*: the run wrote
/// nothing for it.
pub(crate) fn without_kept<'k>(
    changes: &mut [Json],
    kept: impl Iterator<Item = (&'k str, Option<&'k str>, &'k str)>,
) {
    let canonical = opentide_compile::rule::canonical_uuid;
    for (platform, tenant, uuid) in kept {
        for row in &mut *changes {
            let text = |key: &str| row.get(key).and_then(Json::as_str);
            if text("platform") == Some(platform)
                && text("tenant") == tenant
                && text("uuid").is_some_and(|found| canonical(found) == canonical(uuid))
                && let Json::Object(members) = row
            {
                members.shift_remove("replaces");
                members.shift_remove("replaces_name");
            }
        }
    }
}

/// The dry run's Sysdig replacements (#3509), in `changes`: a run that
/// fails for another rule still shows them.
pub(crate) fn with_replacements(
    dry: &mut DryRun,
    workspace: &opentide_workspace::Workspace,
    records: bool,
) {
    let Some(Json::Array(changes)) = dry.result.get("changes") else {
        return;
    };
    let payloads = dry.result.get("payloads");
    let identity = |uuid: &str, tenant: &str| compiled(payloads, uuid, tenant);
    let binding = bindings(workspace, records);
    let Some(rows) = replaced_rows(changes, &identity, &binding) else {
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

/// The bindings the run sees in *workspace*, as read before it sends
/// anything: a pull or merge request run's (*records*) inflight id record's
/// when the shard has none.
fn bindings(
    workspace: &opentide_workspace::Workspace,
    records: bool,
) -> impl Fn(&str, &str) -> Option<SysdigBinding> + '_ {
    move |uuid: &str, tenant: &str| {
        opentide_workspace::state::inflight::seen_sysdig(
            workspace.fs().as_ref(),
            workspace.root(),
            uuid,
            tenant,
            records,
        )
        .ok()
        .flatten()
    }
}

/// A real run's `changes` (#3509): each Sysdig row a deploy replaces, with
/// the rule it replaces, decided before anything is sent from the bindings
/// and each block's compiled name and kind ([`block_identity`]), the tenant's
/// `[[modifiers]]` applied.
pub(crate) fn sent_replacements(
    changes: Vec<Json>,
    workspace: &opentide_workspace::Workspace,
    config: &opentide_compile::config::Config,
    records: bool,
) -> Vec<Json> {
    let key = opentide_schema::platforms::PlatformKey::new(PLATFORM);
    let modifiers = opentide_compile::modifiers::of_platform(config, &key);
    // The block as the tenant is sent it, its `[[modifiers]]` applied, as
    // the dry run's tenant-compiled body reads it.
    let identity = |uuid: &str, tenant: &str| {
        let rule = super::validate_live::rule_of(workspace, uuid)?;
        let sent =
            opentide_compile::modifiers::rule_for_tenant(modifiers, &key, &rule, tenant).ok()?;
        let rule_name = sent.data.get("name").and_then(Json::as_str).unwrap_or(uuid);
        Some(block_identity(rule_name, sent.block(PLATFORM)?))
    };
    let binding = bindings(workspace, records);
    replaced_rows(&changes, &identity, &binding).unwrap_or(changes)
}

/// How the plan's row shows the rule *row* replaces: its label, and the
/// old name and the new one, the body *payloads* show for the tenant; `None`
/// when it replaces none. Under the same name, the label says which way the
/// kind changed.
pub(crate) fn replace_shown(row: &Json, payloads: Option<&Json>) -> Option<(&'static str, String)> {
    let old = row.get("replaces_name").and_then(Json::as_str)?;
    let text = |key: &str| row.get(key).and_then(Json::as_str);
    Some(match compiled(payloads, text("uuid")?, text("tenant")?) {
        Some((new, _)) if new != old => {
            ("replace (rename)", format!("replaces '{old}' with '{new}'"))
        }
        Some((_, true)) => ("replace (becomes a tuning)", format!("replaces '{old}'")),
        Some((_, false)) => ("replace (no longer a tuning)", format!("replaces '{old}'")),
        None => ("replace", format!("replaces '{old}'")),
    })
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

    /// The identity the payloads *shown* give.
    fn shown_by(shown: &Json) -> impl Fn(&str, &str) -> Option<(String, bool)> + '_ {
        move |uuid: &str, tenant: &str| compiled(Some(shown), uuid, tenant)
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
        let identity = |uuid: &str, tenant: &str| compiled(Some(&shown), uuid, tenant);
        let replace = |row: &Json| row_replacement(row, &identity, &binding);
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
        let none = |_: &str, _: &str| None;
        assert_eq!(
            row_replacement(&row("update", "lab"), &none, &binding),
            None
        );
        // Unrenamed, the block now a tuning of the rule it held.
        let flipped = payloads("Old", true);
        assert_eq!(
            row_replacement(&row("update", "lab"), &shown_by(&flipped), &binding),
            replaced("98", "Old")
        );
        // Unrenamed.
        let same = payloads("Old", false);
        assert_eq!(
            row_replacement(&row("update", "lab"), &shown_by(&same), &binding),
            None
        );
    }

    #[test]
    fn a_replaced_row_carries_replaces_and_replaces_name() {
        let binding = |_: &str, tenant: &str| (tenant == "lab").then(|| bound("98", "Old"));
        let changes = vec![row("update", "lab"), row("update", "prod")];
        let rows = replaced_rows(&changes, &shown_by(&payloads("New", false)), &binding);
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
        assert_eq!(replaced_rows(&changes, &shown_by(&same), &binding), None);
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
    fn the_row_shows_what_changed_and_the_old_and_the_new_name() {
        let with = |old: &str| {
            let mut replaced = row("update", "lab");
            if let Json::Object(members) = &mut replaced {
                members.insert("replaces_name".to_owned(), Json::str(old));
            }
            replaced
        };
        let shown = payloads("New", false);
        assert_eq!(
            replace_shown(&with("Old"), Some(&shown)),
            Some(("replace (rename)", "replaces 'Old' with 'New'".to_owned()))
        );
        assert_eq!(
            replace_shown(&with("New"), Some(&shown)),
            Some(("replace (no longer a tuning)", "replaces 'New'".to_owned()))
        );
        assert_eq!(
            replace_shown(&with("New"), Some(&payloads("New", true))),
            Some(("replace (becomes a tuning)", "replaces 'New'".to_owned()))
        );
        assert_eq!(
            replace_shown(&with("Old"), None),
            Some(("replace", "replaces 'Old'".to_owned()))
        );
        assert_eq!(replace_shown(&row("update", "lab"), Some(&shown)), None);
    }

    #[test]
    fn a_block_compiles_to_its_tuned_rule_its_name_or_the_rules() {
        let block = |text: &str| json(text);
        assert_eq!(
            block_identity("Rule", &block(r#"{"append_to_rule":"Base","name":"N"}"#)),
            ("Base".to_owned(), true)
        );
        assert_eq!(
            block_identity("Rule", &block(r#"{"append_to_rule":"","name":"N"}"#)),
            ("N".to_owned(), false)
        );
        assert_eq!(
            block_identity("Rule", &block(r#"{"name":""}"#)),
            ("Rule".to_owned(), false)
        );
        assert_eq!(
            block_identity("Rule", &block("{}")),
            ("Rule".to_owned(), false)
        );
    }
}
