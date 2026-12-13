//! Sysdig's three other kinds, toward the repository: a Falco macro's
//! condition or a list's items (the entry of `platforms/sysdig.toml` for that
//! tenant), a rule's policy membership (the block's `policies`, when the block
//! sets them), and a policy's name (the `name` label of its
//! `[[tenants.setup.policies]]` table).
//!
//! The forward mappings these invert are the entry's plan in
//! `opentide_workspace::sysdig_falco` (a condition's lines joined with single
//! spaces, items in order), the block's `policies`
//! (`sysdig::policy_ids`) and the label of `tenants.setup.policies` that
//! `sysdig_policy_renamed` compares.

use std::path::PathBuf;

use super::toml::{New, Op, Seg};
use super::{FileOp, Finding, Intent, Membership, Planner, State, sysdig_file, yaml};
use crate::Json;

/// `sysdig.toml` as data, for finding the entry's place; the edit is made on
/// the text.
fn read(p: &Planner<'_>) -> Result<(PathBuf, Json), String> {
    let path = sysdig_file(p.ws);
    let bytes =
        p.ws.fs()
            .read(&path)
            .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
    let text = String::from_utf8(bytes).map_err(|_| format!("{} is not UTF-8", path.display()))?;
    let data: Json = ::toml::from_str(&text)
        .map_err(|error| format!("{} does not read: {}", path.display(), error.message()))?;
    Ok((path, data))
}

fn text<'a>(json: &'a Json, key: &str) -> Option<&'a str> {
    json.get(key).and_then(Json::as_str)
}

/// A boolean member, `default` when it is not there.
fn flag(json: &Json, key: &str, default: bool) -> bool {
    match json.get(key) {
        Some(Json::Bool(flag)) => *flag,
        _ => default,
    }
}

/// A policy id, as a number or as the digits of one.
fn policy_id(key: &Json) -> Option<i64> {
    match key.get("policy_id")? {
        Json::Int(id) => Some(*id),
        Json::Str(digits) => digits.parse().ok(),
        _ => None,
    }
}

fn not_drifted(p: &mut Planner<'_>, index: usize, finding: &Finding) -> bool {
    let (code, why) = match finding.state {
        State::Drifted => return false,
        State::Missing => (
            "missing",
            "the object is absent on the tenant; 1.0 reports it",
        ),
        State::Lingering => (
            "lingering",
            "keeping it means choosing a status, a person's decision",
        ),
        State::NotDeployed => ("not_deployed", "the cause may be lost deployment state"),
    };
    p.report(index, code, why);
    true
}

/// Why an edit cannot be made: the code, the field, the reason.
type Refusal = (&'static str, Option<&'static str>, String);

/// A Falco macro's condition, or a list's items.
pub(super) fn definition(p: &mut Planner<'_>, index: usize, finding: &Finding) {
    if not_drifted(p, index, finding) {
        return;
    }
    match definition_intent(p, index, finding) {
        Ok(intent) => p.out.intents.push(intent),
        Err((code, field, reason)) => p.refuse(index, field, code, reason),
    }
}

fn definition_intent(p: &Planner<'_>, index: usize, finding: &Finding) -> Result<Intent, Refusal> {
    let (Some(kind), Some(name)) = (text(&finding.key, "kind"), text(&finding.key, "name")) else {
        return Err(("bad_key", None, "the key names no kind and name".to_owned()));
    };
    let (array, field) = match kind {
        "macro" => ("macros", "condition"),
        "list" => ("lists", "items"),
        other => {
            return Err((
                "bad_key",
                None,
                format!("`{other}` is neither a macro nor a list"),
            ));
        }
    };
    let append = matches!(finding.key.get("append"), Some(Json::Bool(true)));
    let (file, data) = read(p).map_err(|why| ("no_file", Some(field), why))?;
    let found: Vec<(usize, &Json)> = data
        .get(array)
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .enumerate()
        .filter(|(_, entry)| {
            text(entry, "name") == Some(name)
                && flag(entry, "append", false) == append
                && flag(entry, "enabled", true)
        })
        .collect();
    let (at, entry) = match found.as_slice() {
        [one] => *one,
        [] => {
            return Err((
                "no_entry",
                Some(field),
                format!("no enabled {kind} entry `{name}` in sysdig.toml"),
            ));
        }
        _ => {
            return Err((
                "duplicate_entry",
                Some(field),
                format!("several enabled {kind} entries `{name}`"),
            ));
        }
    };
    let tenants: Vec<&str> = entry
        .get("tenants")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .filter_map(Json::as_str)
        .collect();
    if tenants != [finding.tenant.as_str()] {
        return Err((
            "shared_entry",
            Some(field),
            format!(
                "the entry names {} tenants; writing it back for {} alone would split it, and 1.0 does not split an entry",
                tenants.len(),
                finding.tenant
            ),
        ));
    }
    Ok(Intent {
        id: 0,
        findings: vec![index],
        file,
        op: FileOp::Toml(Op {
            path: vec![Seg::key(array), Seg::Index(at), Seg::key(field)],
            value: held_value(finding, field)?,
        }),
        checks: Vec::new(),
    })
}

/// What the tenant holds of an entry, as the entry's value.
fn held_value(finding: &Finding, field: &'static str) -> Result<New, Refusal> {
    if field == "condition" {
        return match text(&finding.held, "condition") {
            // Lines are joined with single spaces when the entry is read, so
            // text with a break would not read back as held.
            Some(condition) if !condition.contains(['\n', '\r']) => {
                Ok(New::Text(condition.trim_end().to_owned()))
            }
            Some(_) => Err((
                "outside_schema",
                Some(field),
                "the held condition has a line break".to_owned(),
            )),
            None => Err((
                "not_held",
                Some(field),
                "the tenant holds no condition".to_owned(),
            )),
        };
    }
    let items = finding.held.get("items").and_then(Json::as_array).ok_or((
        "not_held",
        Some(field),
        "the tenant holds no items".to_owned(),
    ))?;
    items
        .iter()
        .map(|item| item.as_str().map(str::to_owned))
        .collect::<Option<Vec<String>>>()
        .map(New::Texts)
        .ok_or((
            "outside_schema",
            Some(field),
            "an item is not a string".to_owned(),
        ))
}

/// A policy's name, to the `name` label of its table.
pub(super) fn policy_name(p: &mut Planner<'_>, index: usize, finding: &Finding) {
    if not_drifted(p, index, finding) {
        return;
    }
    let Some(id) = policy_id(&finding.key) else {
        return p.refuse(index, Some("name"), "bad_key", "the key has no policy id");
    };
    let Some(name) = text(&finding.held, "name") else {
        return p.refuse(index, Some("name"), "not_held", "the tenant holds no name");
    };
    let (file, data) = match read(p) {
        Ok(read) => read,
        Err(why) => return p.refuse(index, Some("name"), "no_file", why),
    };
    let tenants = data.get("tenants").and_then(Json::as_array);
    let tenant = tenants
        .into_iter()
        .flatten()
        .enumerate()
        .find(|(_, tenant)| text(tenant, "name") == Some(finding.tenant.as_str()));
    let Some((tenant_at, tenant)) = tenant else {
        return p.refuse(
            index,
            Some("name"),
            "no_tenant",
            format!("no tenant `{}` in sysdig.toml", finding.tenant),
        );
    };
    let policies = tenant
        .get("setup")
        .and_then(|setup| setup.get("policies"))
        .and_then(Json::as_array);
    let policy = policies
        .into_iter()
        .flatten()
        .enumerate()
        .find(|(_, policy)| policy.get("id").and_then(Json::as_i64) == Some(id));
    let Some((policy_at, policy)) = policy else {
        return p.refuse(
            index,
            Some("name"),
            "no_policy",
            format!("tenant `{}` lists no policy {id}", finding.tenant),
        );
    };
    if text(policy, "name").is_none() {
        return p.refuse(
            index,
            Some("name"),
            "label_unset",
            "the policy's table has no `name` label, and an unset key is not added",
        );
    }
    p.out.intents.push(Intent {
        id: 0,
        findings: vec![index],
        file,
        op: FileOp::Toml(Op {
            path: vec![
                Seg::key("tenants"),
                Seg::Index(tenant_at),
                Seg::key("setup"),
                Seg::key("policies"),
                Seg::Index(policy_at),
                Seg::key("name"),
            ],
            value: New::Text(name.to_owned()),
        }),
        checks: Vec::new(),
    });
}

/// One policy's membership of a rule: collected, written by
/// [`finish_memberships`] as the block's `policies`.
pub(super) fn membership(p: &mut Planner<'_>, index: usize, finding: &Finding) {
    if not_drifted(p, index, finding) {
        return;
    }
    let (Some(uuid), Some(id)) = (finding.uuid.as_deref(), policy_id(&finding.key)) else {
        return p.refuse(
            index,
            Some("policies"),
            "bad_key",
            "the key has no rule or no policy id",
        );
    };
    let Some(holds) = finding.held.get("holds").and_then(|flag| match flag {
        Json::Bool(flag) => Some(*flag),
        _ => None,
    }) else {
        return p.refuse(
            index,
            Some("policies"),
            "not_held",
            "the tenant's answer does not say whether the policy holds the rule",
        );
    };
    let Some((file, data)) = p.rule_data(uuid) else {
        return p.refuse(
            index,
            None,
            "no_object",
            format!("the workspace has no rule {uuid}"),
        );
    };
    let Some(block) = data.get("configurations").and_then(|c| c.get("sysdig")) else {
        return p.refuse(
            index,
            None,
            "no_block",
            "the rule has no `configurations.sysdig` block",
        );
    };
    let Some(Json::Array(listed)) = block.get("policies") else {
        return p.refuse(
            index,
            Some("policies"),
            "membership_by_type",
            "the block sets no `policies`: the tenant chose the policies by type, and a membership is not written into a block that does not choose",
        );
    };
    let current: Option<Vec<i64>> = listed
        .iter()
        .map(|item| match item {
            Json::Int(id) => Some(*id),
            _ => None,
        })
        .collect();
    let Some(current) = current else {
        return p.refuse(
            index,
            Some("policies"),
            "outside_schema",
            "the block's `policies` holds a value that is no integer",
        );
    };
    let tenants = p.tenants_of("sysdig");
    if tenants != 1 {
        return p.refuse(
            index,
            Some("policies"),
            "shared_block",
            format!("the block's policies serve {tenants} Sysdig tenants, whose policy ids differ"),
        );
    }
    let entry = p
        .memberships
        .entry((
            uuid.to_owned(),
            finding.platform.clone(),
            finding.tenant.clone(),
        ))
        .or_insert_with(|| Membership {
            file,
            wanted: current.clone(),
            current,
            findings: Vec::new(),
        });
    entry.findings.push(index);
    if holds {
        if !entry.wanted.contains(&id) {
            entry.wanted.push(id);
        }
    } else {
        entry.wanted.retain(|held| *held != id);
    }
}

/// The block's `policies`, once every finding of a rule has been read.
pub(super) fn finish_memberships(p: &mut Planner<'_>) {
    for (_, membership) in std::mem::take(&mut p.memberships) {
        if membership.wanted == membership.current {
            for finding in membership.findings {
                p.refuse(
                    finding,
                    Some("policies"),
                    "no_change",
                    "the block already lists what the tenant holds",
                );
            }
            continue;
        }
        if membership.wanted.is_empty() {
            for finding in membership.findings {
                p.refuse(
                    finding,
                    Some("policies"),
                    "policy_required",
                    "the tenant holds the rule in no policy, and a block with an empty `policies` is refused (sysdig_policy_required)",
                );
            }
            continue;
        }
        p.out.intents.push(Intent {
            id: 0,
            findings: membership.findings,
            file: membership.file,
            op: FileOp::Yaml(yaml::Op::Set {
                path: vec![
                    yaml::Seg::key("configurations"),
                    yaml::Seg::key("sysdig"),
                    yaml::Seg::key("policies"),
                ],
                value: yaml::Value::Ints(membership.wanted),
            }),
            checks: Vec::new(),
        });
    }
}
