//! What an import does with the rules a tenant listed (#1954): the files it
//! writes, the rules it leaves out and why, and what it warns of, in the
//! order it does them. The command line lists through the connectors, logs
//! each [`Item`] and writes each file; nothing here reads a tenant, writes a
//! file or logs.

use opentide_compile::json::Json;

use super::defender::{self, Addressed};
use super::sentinel::{file_stem, flat_rule, render};
pub use super::stem::Names;
use super::stem::claim;
use super::{need_text, rule_yaml, unwritable_reason};

/// One thing an import does.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Item {
    /// A rule left out, and why.
    Skipped {
        /// The rule's name as shown.
        name: String,
        /// Why.
        reason: String,
    },
    /// A rule imported with something to say about it.
    Warning {
        /// The event the command logs it as.
        event: &'static str,
        /// The rule's name as shown.
        rule: String,
        /// The rule's uuid as the file holds it.
        uuid: String,
        /// What to do.
        detail: String,
    },
    /// A rule file to write: its stem (no `.yaml`) and its text.
    File {
        /// The file's name, without `.yaml`.
        stem: String,
        /// The rule document.
        text: String,
    },
}

/// What a platform's plan did, and the failure that stopped it, if one did:
/// the items before it are still the plan's.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Plan {
    /// What to do, in order.
    pub items: Vec<Item>,
    /// Why the plan stopped early, in words.
    pub failed: Option<String>,
}

/// A rule left out because every file name tried is taken: `unique_stem`
/// holds fewer names than the counters it tries, so no run meets this.
fn no_free_name(name: String) -> Item {
    Item::Skipped {
        name,
        reason: "no free file name".to_owned(),
    }
}

/// The rules of a tenant of Sentinel, each as a file or a skip. *written* holds
/// the (lowercased) stems of the files this run already planned, which a stem
/// must not repeat; the files of this plan are added.
pub fn sentinel(listed: &[Json], tenant: &str, written: &mut Names) -> Plan {
    let mut plan = Plan::default();
    for rule in listed.iter().map(flat_rule) {
        let Json::Object(rule) = rule else {
            plan.items.push(Item::Skipped {
                name: String::new(),
                reason: "the listed rule is not a JSON object".to_owned(),
            });
            continue;
        };
        let field = |key: &str| rule.get(key).map(Json::to_text).unwrap_or_default();
        let (display_name, text) = match render(&rule, tenant) {
            Ok(Some(rendered)) => rendered,
            Ok(None) => continue,
            Err(error) => {
                plan.items.push(Item::Skipped {
                    name: format!("{} - {tenant}", field("display_name")),
                    reason: format!("rule {}: {error}", field("name")),
                });
                continue;
            }
        };
        if let Err(error) = opentide_schema::node::load(&text) {
            let first = format!("{error}");
            let first = first.lines().next().unwrap_or_default();
            plan.items.push(Item::Skipped {
                name: display_name,
                reason: format!("would write invalid YAML: {first}"),
            });
            continue;
        }
        let stem = file_stem(&field("display_name"), tenant, &field("name"));
        let Some(stem) = claim(&stem, &field("name"), written) else {
            plan.items.push(no_free_name(display_name));
            continue;
        };
        plan.items.push(Item::File { stem, text });
    }
    plan
}

/// The rules one tenant of Defender listed, grouped under their Defender id
/// across tenants: a rule with no id is skipped (the first of the answer), the
/// others join the copies of that id in *listed*, in the order they came.
pub fn defender_group(
    tenant: &str,
    rules: Vec<Json>,
    listed: &mut Vec<(String, Vec<(String, Json)>)>,
) -> Vec<Item> {
    let mut skipped = Vec::new();
    for rule in rules {
        let shown = rule
            .get("displayName")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned();
        let id = match need_text(&rule, "id", "id") {
            Ok(id) => id.trim().to_owned(),
            Err(error) => {
                skipped.push(Item::Skipped {
                    name: shown,
                    reason: error.to_string(),
                });
                continue;
            }
        };
        match listed.iter_mut().find(|(seen, _)| *seen == id) {
            Some((_, copies)) => copies.push((tenant.to_owned(), rule)),
            None => listed.push((id, vec![(tenant.to_owned(), rule)])),
        }
    }
    skipped
}

/// What an import of Defender does with the rules its tenants listed
/// ([`defender_group`]): one file per uuid (#1886), the copies a uuid had left
/// out said, the tenants whose copies differ warned of, the id deploy cannot
/// address warned of, and each file named so no two share a name.
pub fn defender(listed: &[(String, Vec<(String, Json)>)]) -> Plan {
    let mut plan = Plan::default();
    let resolved: Vec<(String, Addressed)> = listed
        .iter()
        .map(|(id, _)| defender::rule_uuid(id))
        .collect();
    let (kept, left_out) = defender::one_per_uuid(&resolved);
    let shown_of = |index: usize| -> &str {
        let (id, copies) = &listed[index];
        copies[0]
            .1
            .get("displayName")
            .and_then(Json::as_str)
            .unwrap_or(id)
    };
    for (out, kept_in_place) in left_out {
        let (id, kept_id) = (&listed[out].0, &listed[kept_in_place].0);
        plan.items.push(Item::Skipped {
            name: shown_of(out).to_owned(),
            reason: format!(
                "rule {id} names the same uuid as rule {kept_id}, which the file holds: it \
                 is most likely the copy an earlier opentide release left; delete it in the \
                 portal, or rename both its name and its alert title"
            ),
        });
    }
    let mut written = Names::default();
    for index in kept {
        let (id, copies) = &listed[index];
        let names: Vec<String> = copies.iter().map(|(name, _)| name.clone()).collect();
        let first = &copies[0].1;
        let shown = shown_of(index);
        let (uuid, addressed) = resolved[index].clone();
        if copies[1..]
            .iter()
            .any(|(_, rule)| defender::content(rule) != defender::content(first))
        {
            plan.items.push(Item::Warning {
                event: "defender_import_tenants_differ",
                rule: shown.to_owned(),
                uuid: uuid.clone(),
                detail: format!(
                    "Imported from {}; the copies in {} differ",
                    names[0],
                    names[1..].join(", ")
                ),
            });
        }
        // Deploy addresses a Defender rule by `opentide-<uuid>` (#1886):
        // any other id deploys as a new rule, and Graph refuses its create
        // while the original holds the display name, even disabled.
        let unaddressed = match addressed {
            Addressed::Yes => None,
            Addressed::BareUuid => Some(format!(
                "the tenant's rule id {id} is not the id deploy addresses a rule by \
                 (opentide-<uuid>): deploying the file creates opentide-{uuid}; first \
                 delete the original in the portal, or rename both its name and its \
                 alert title"
            )),
            Addressed::Derived => Some(format!(
                "the tenant's rule id {id} is not a UUID, so deploy cannot address it: \
                 the file was given the UUID {uuid}, and deploying it creates a new rule; \
                 first delete the original in the portal, or rename both its name and \
                 its alert title"
            )),
        };
        if let Some(detail) = unaddressed {
            plan.items.push(Item::Warning {
                event: "defender_import_new_uuid",
                rule: shown.to_owned(),
                uuid: uuid.clone(),
                detail,
            });
        }
        let (filename, body) = match defender::render(first, &uuid, &names) {
            Ok(rendered) => rendered,
            Err(error) => {
                plan.items.push(Item::Skipped {
                    name: shown.to_owned(),
                    reason: format!("rule {id}: {error}"),
                });
                continue;
            }
        };
        let Some(filename) = claim(&filename, &uuid, &mut written) else {
            plan.items.push(no_free_name(shown.to_owned()));
            continue;
        };
        plan.items.push(Item::File {
            stem: filename,
            text: body,
        });
    }
    plan
}

/// One page of an Elastic space's rules, as files or skips; the prebuilt ones
/// only when *include_prebuilt*. *written* is as for [`sentinel()`]. A rule
/// that cannot be written as YAML stops the plan ([`Plan::failed`]).
pub fn elastic_page(rules: &[Json], include_prebuilt: bool, written: &mut Names) -> Plan {
    use super::elastic;
    let mut plan = Plan::default();
    for rule in rules {
        if elastic::is_prebuilt(rule) && !include_prebuilt {
            continue;
        }
        let document = elastic::document(rule, true);
        let text = match rule_yaml(&document) {
            Ok(text) => text,
            Err(error) => {
                plan.failed = Some(error.to_string());
                return plan;
            }
        };
        let name = document.get("name").map(Json::to_text).unwrap_or_default();
        if let Some(reason) = unwritable_reason(
            &document,
            &text,
            elastic::PLATFORM,
            "platform::elastic::1.0",
        ) {
            plan.items.push(Item::Skipped { name, reason });
            continue;
        }
        let uuid = document
            .get("metadata")
            .and_then(|metadata| metadata.get("uuid"))
            .map(Json::to_text)
            .unwrap_or_default();
        let Some(stem) = claim(&elastic::filename(&name), &uuid, written) else {
            plan.items.push(no_free_name(name));
            continue;
        };
        plan.items.push(Item::File { stem, text });
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(id: Option<&str>, name: &str) -> Json {
        let mut rule = opentide_compile::json::Object::new();
        if let Some(id) = id {
            rule.insert("id".into(), id.into());
        }
        rule.insert("displayName".into(), name.into());
        Json::Object(rule)
    }

    #[test]
    fn defender_rules_group_by_id_across_tenants_and_one_without_an_id_is_skipped() {
        let mut listed = Vec::new();
        let first = defender_group(
            "a",
            vec![rule(Some("r1"), "One"), rule(None, "No id")],
            &mut listed,
        );
        assert_eq!(first.len(), 1);
        assert!(matches!(&first[0], Item::Skipped { name, .. } if name == "No id"));
        let second = defender_group("b", vec![rule(Some("r1"), "One")], &mut listed);
        assert!(second.is_empty());
        assert_eq!(listed.len(), 1);
        let tenants: Vec<&str> = listed[0].1.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(tenants, ["a", "b"]);
    }

    #[test]
    fn a_defender_id_deploy_cannot_address_is_warned_of_and_a_rule_that_does_not_render_is_skipped()
    {
        // Not a uuid: the file is given one, and the plan says so; the rule has
        // none of the fields an import needs, so it is skipped after the warning.
        let listed = vec![(
            "portal-rule".to_owned(),
            vec![("a".to_owned(), rule(Some("portal-rule"), "Portal"))],
        )];
        let plan = defender(&listed);
        assert!(plan.failed.is_none());
        assert!(matches!(
            &plan.items[0],
            Item::Warning { event: "defender_import_new_uuid", rule, .. } if rule == "Portal"
        ));
        assert!(matches!(&plan.items[1], Item::Skipped { name, .. } if name == "Portal"));
    }

    /// The stems of a plan's files, in order.
    fn stems(plan: &Plan) -> Vec<&str> {
        plan.items
            .iter()
            .filter_map(|item| match item {
                Item::File { stem, .. } => Some(stem.as_str()),
                _ => None,
            })
            .collect()
    }

    /// A Defender detection named *name* under the id *id*.
    fn detection(id: &str, name: &str) -> Json {
        serde_json::from_str(&format!(
            r#"{{"id": "{id}", "displayName": "{name}", "description": "d", "status": "enabled",
                "createdBy": "a@contoso.example", "createdDateTime": "2026-01-02T03:04:05Z",
                "lastModifiedDateTime": "2026-01-02T03:04:05Z",
                "queryCondition": {{"queryText": "DeviceProcessEvents"}},
                "schedule": {{"frequency": "PT1H"}},
                "detectionAction": {{"alertTemplate": {{"title": "t", "severity": "low"}}}}}}"#
        ))
        .unwrap()
    }

    #[test]
    fn defender_rules_whose_names_collide_with_a_suffixed_name_write_one_file_each() {
        // #2599: `A`'s suffix ` 1234abcd` is the next rule's own name; the
        // suffixed stem is checked again, so the three write three files.
        let listed: Vec<(String, Vec<(String, Json)>)> = [
            ("opentide-aaaaaaaa-0000-4000-8000-000000000001", "A"),
            (
                "opentide-bbbbbbbb-0000-4000-8000-000000000002",
                "A 1234abcd",
            ),
            ("opentide-1234abcd-0000-4000-8000-000000000003", "A"),
        ]
        .into_iter()
        .map(|(id, name)| (id.to_owned(), vec![("lab".to_owned(), detection(id, name))]))
        .collect();
        let plan = defender(&listed);
        assert!(plan.failed.is_none(), "{plan:?}");
        assert_eq!(stems(&plan), ["A", "A 1234abcd", "A 2"], "{plan:?}");
    }

    #[test]
    fn imported_files_are_never_blank_or_hidden() {
        // #2660: a rule with no name, or one that starts with a dot, wrote
        // `.yaml` or `.hidden.yaml`, a hidden file.
        let mut written = Names::default();
        let page = elastic_page(
            &[
                kibana("aaaaaaaa-0000-4000-8000-000000000001", ""),
                kibana("bbbbbbbb-0000-4000-8000-000000000002", ".hidden"),
                kibana("cccccccc-0000-4000-8000-000000000003", "  "),
            ],
            false,
            &mut written,
        );
        assert!(page.failed.is_none(), "{page:?}");
        assert_eq!(
            stems(&page),
            ["rule", "hidden", "rule cccccccc"],
            "{page:?}"
        );
        let listed: Vec<(String, Vec<(String, Json)>)> = [
            ("opentide-aaaaaaaa-0000-4000-8000-000000000001", ""),
            ("opentide-bbbbbbbb-0000-4000-8000-000000000002", ".dot"),
        ]
        .into_iter()
        .map(|(id, name)| (id.to_owned(), vec![("lab".to_owned(), detection(id, name))]))
        .collect();
        let plan = defender(&listed);
        assert_eq!(stems(&plan), ["rule", "dot"], "{plan:?}");
        let rule: Json = serde_json::from_str(
            r#"{"kind": "Scheduled", "name": "00000000-0000-4000-8044-0000000000aa",
                "properties": {"displayName": ".x", "description": "D", "severity": "High",
                "enabled": true, "query": "T", "queryFrequency": "PT1H", "queryPeriod": "PT1H",
                "triggerOperator": "GreaterThan", "triggerThreshold": 0,
                "incidentConfiguration": {"createIncident": true,
                    "groupingConfiguration": {"enabled": false}},
                "lastModifiedUtc": "2026-01-02T03:04:05Z"}}"#,
        )
        .unwrap();
        let mut written = Names::default();
        let plan = sentinel(&[rule.clone(), rule], "soc", &mut written);
        assert!(plan.failed.is_none(), "{plan:?}");
        assert_eq!(stems(&plan), ["x - soc", "x - soc 00000000"], "{plan:?}");
    }

    /// A Kibana rule named *name* under the rule id *id*.
    fn kibana(id: &str, name: &str) -> Json {
        serde_json::from_str(&format!(
            r#"{{"rule_id": "{id}", "name": "{name}", "description": "d", "severity": "low",
                "type": "query", "language": "kuery", "query": "x", "risk_score": 21}}"#
        ))
        .unwrap()
    }

    #[test]
    fn elastic_rules_whose_names_collide_with_a_suffixed_name_write_one_file_each() {
        // #2599: as Defender's, across two pages of one run.
        let mut written = Names::default();
        let first = elastic_page(
            &[
                kibana("aaaaaaaa-0000-4000-8000-000000000001", "A"),
                kibana("bbbbbbbb-0000-4000-8000-000000000002", "A 1234abcd"),
            ],
            false,
            &mut written,
        );
        let second = elastic_page(
            &[kibana("1234abcd-0000-4000-8000-000000000003", "A")],
            false,
            &mut written,
        );
        assert!(first.failed.is_none() && second.failed.is_none());
        assert_eq!(stems(&first), ["A", "A 1234abcd"], "{first:?}");
        assert_eq!(stems(&second), ["A 2"], "{second:?}");
        assert_eq!(written.to_strings(), ["a", "a 1234abcd", "a 2"]);
    }
}
