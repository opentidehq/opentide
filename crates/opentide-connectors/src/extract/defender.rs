//! Microsoft Defender's custom detections as opentide rules (UC-4.4b, #834):
//! each one listed in Graph's beta shape (microsoft-defender-1.0) becomes a
//! rule document whose `microsoft_defender` block holds what the detection
//! sets, or the field that keeps it from being imported.
//!
//! Verus: proved in #2660

use opentide_compile::json::{Json, Object};

use super::{
    FieldError, YamlError, block_text, capitalised, date, need, need_text, optional_text,
    rule_yaml, sanitize_filename, unwritable_reason,
};

/// The platform's name in a rule's `configurations`.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::MicrosoftDefender.as_str();

/// The namespace of the UUIDs derived from Defender rule ids that are not
/// UUIDs (a rule created in the portal): the same id gives the same UUID.
fn defender_namespace() -> uuid::Uuid {
    uuid::Uuid::new_v5(
        &uuid::Uuid::NAMESPACE_URL,
        b"https://opentide.org/ns/microsoft-defender-rule",
    )
}

/// Graph's ISO 8601 schedule duration as the block writes it
/// (microsoft-defender-1.0, `schedule`): a zero duration is `NRT`, `PT<n>H`
/// is `<n>H`, `P<n>D` is `<n>D`, and whole hours in minutes are hours.
/// `None` for a duration the block cannot write. The proved kernel
/// (`opentide_core::duration::short_duration`, #2607): total on any text,
/// and what it writes reads back as the same length of time.
fn short_duration(iso: &str) -> Option<String> {
    opentide_core::duration::short_duration(iso)
}

/// A list of strings.
fn strings(value: &Json, shown: &str) -> Result<Vec<String>, FieldError> {
    match value {
        Json::Array(items) => items
            .iter()
            .map(|item| {
                item.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| FieldError::not(shown, "a list of strings"))
            })
            .collect(),
        _ => Err(FieldError::not(shown, "a list of strings")),
    }
}

/// The technique ids of Graph's `tactics` tree: each parent named with no
/// sub-technique, and each sub-technique, once, in order.
fn listed_techniques(tactics: &Json) -> Result<Vec<String>, FieldError> {
    const SHOWN: &str = "detectionAction.alertTemplate.tactics";
    let Json::Array(tactics) = tactics else {
        return Err(FieldError::not(SHOWN, "a list"));
    };
    let mut ids: Vec<String> = Vec::new();
    let mut push = |id: String| {
        if !ids.contains(&id) {
            ids.push(id);
        }
    };
    for tactic in tactics {
        let techniques = match tactic.get("techniques") {
            None | Some(Json::Null) => continue,
            Some(Json::Array(items)) => items,
            Some(_) => return Err(FieldError::not(&format!("{SHOWN}[].techniques"), "a list")),
        };
        for technique in techniques {
            let shown = format!("{SHOWN}[].techniques[]");
            let parent = need_text(technique, "technique", &format!("{shown}.technique"))?;
            let subs = match technique.get("subTechniques") {
                None | Some(Json::Null) => Vec::new(),
                Some(value) => strings(value, &format!("{shown}.subTechniques"))?,
            };
            if subs.is_empty() {
                push(parent.to_owned());
            }
            for sub in subs {
                push(sub);
            }
        }
    }
    Ok(ids)
}

/// Graph's mappings or targets (`entityMappings`, `automatedActions`) as the
/// block's `entities` or `actions`, through the kinds' table; a kind or a
/// field the table does not have keeps the rule from being imported.
fn imported_kinds(
    graph: &Json,
    table: &[opentide_schema::objects::platform::microsoft_defender::Kind],
    shown: &str,
) -> Result<Object, FieldError> {
    let Json::Object(kinds) = graph else {
        return Err(FieldError::not(shown, "an object"));
    };
    let mut out = Object::new();
    for kind in table {
        let items = match kinds.get(kind.graph) {
            None | Some(Json::Null) => continue,
            Some(Json::Array(items)) if items.is_empty() => continue,
            Some(Json::Array(items)) => items,
            Some(_) => {
                return Err(FieldError::not(
                    &format!("{shown}.{}", kind.graph),
                    "a list",
                ));
            }
        };
        let mut converted = Vec::new();
        for item in items {
            let Json::Object(fields) = item else {
                return Err(FieldError::not(
                    &format!("{shown}.{}[]", kind.graph),
                    "an object",
                ));
            };
            let mut mapping = Object::new();
            for (graph_field, value) in fields {
                if value.is_null() {
                    continue;
                }
                let Some((field, _)) = kind.fields.iter().find(|(_, graph)| graph == graph_field)
                else {
                    return Err(FieldError::not(
                        &format!("{shown}.{}[].{graph_field}", kind.graph),
                        "a field opentide models",
                    ));
                };
                mapping.insert((*field).into(), value.clone());
            }
            // The table's order.
            let mut ordered = Object::new();
            for (field, _) in kind.fields {
                if let Some(value) = mapping.get(*field) {
                    ordered.insert((*field).into(), value.clone());
                }
            }
            converted.push(Json::Object(ordered));
        }
        out.insert(kind.key.into(), Json::Array(converted));
    }
    for graph_kind in kinds.keys() {
        if !table.iter().any(|kind| kind.graph == graph_kind)
            && kinds.get(graph_kind).is_some_and(Json::is_filled)
        {
            return Err(FieldError::not(
                &format!("{shown}.{graph_kind}"),
                "a kind opentide models",
            ));
        }
    }
    Ok(out)
}

/// The path of an alert template's *key* in an error.
fn shown(key: &str) -> String {
    format!("detectionAction.alertTemplate.{key}")
}

/// The rule's `schedule` into *block*.
fn insert_schedule(block: &mut Object, rule: &Json) -> Result<(), FieldError> {
    let schedule = need(rule, "schedule", "schedule")?;
    let mut timing = Object::new();
    let frequency = need_text(schedule, "frequency", "schedule.frequency")?;
    timing.insert(
        "frequency".into(),
        short_duration(frequency)
            .ok_or_else(|| FieldError::not("schedule.frequency", "NRT, hours or days"))?
            .into(),
    );
    if let Some(lookback) = optional_text(schedule, "lookback", "schedule.lookback")? {
        timing.insert(
            "lookback".into(),
            short_duration(lookback)
                .filter(|lookback| lookback != "NRT")
                .ok_or_else(|| FieldError::not("schedule.lookback", "hours or days"))?
                .into(),
        );
    }
    block.insert("schedule".into(), Json::Object(timing));
    Ok(())
}

/// The `alert` block of an alert template.
fn alert_block(template: &Json) -> Result<Object, FieldError> {
    use opentide_schema::objects::platform::microsoft_defender::GROUPINGS;
    let mut alert = Object::new();
    if let Some(title) = optional_text(template, "title", &shown("title"))? {
        alert.insert("title".into(), title.into());
    }
    if let Some(recommended) =
        optional_text(template, "recommendedActions", &shown("recommendedActions"))?
    {
        alert.insert(
            "recommendation".into(),
            block_text(recommended, &shown("recommendedActions"))?.into(),
        );
    }
    if let Some(tactics) = template.get("tactics").filter(|tactics| !tactics.is_null()) {
        let ids = listed_techniques(tactics)?;
        if !ids.is_empty() {
            alert.insert(
                "techniques".into(),
                Json::Array(ids.into_iter().map(Json::from).collect()),
            );
        }
    }
    match template.get("customDetails") {
        None | Some(Json::Null) => {}
        Some(Json::Object(details)) if details.is_empty() => {}
        Some(Json::Object(details)) => {
            alert.insert("custom_details".into(), Json::Object(details.clone()));
        }
        Some(_) => return Err(FieldError::not(&shown("customDetails"), "an object")),
    }
    if let Some(kind) = optional_text(template, "eventGroupingKind", &shown("eventGroupingKind"))? {
        let grouping = GROUPINGS
            .iter()
            .find(|(_, graph)| *graph == kind)
            .map(|(name, _)| *name)
            .ok_or_else(|| {
                FieldError::not(&shown("eventGroupingKind"), "alertPerEvent or singleAlert")
            })?;
        alert.insert("grouping".into(), grouping.into());
    }
    Ok(alert)
}

/// The entities, actions, scope and incident blocks of the detection action.
fn insert_actions(block: &mut Object, action: &Json, template: &Json) -> Result<(), FieldError> {
    use opentide_schema::objects::platform::microsoft_defender::{ACTIONS, ENTITY_KINDS};
    if let Some(mappings) = template
        .get("entityMappings")
        .filter(|value| !value.is_null())
    {
        let entities = imported_kinds(mappings, &ENTITY_KINDS, &shown("entityMappings"))?;
        if !entities.is_empty() {
            block.insert("entities".into(), Json::Object(entities));
        }
    }
    if let Some(automated) = action
        .get("automatedActions")
        .filter(|value| !value.is_null())
    {
        let actions = imported_kinds(automated, &ACTIONS, "detectionAction.automatedActions")?;
        if !actions.is_empty() {
            block.insert("actions".into(), Json::Object(actions));
        }
    }
    if let Some(scope) = action
        .get("organizationalScope")
        .filter(|value| !value.is_null())
    {
        let groups = match scope.get("deviceGroups") {
            None | Some(Json::Null) => Vec::new(),
            Some(value) => strings(value, "detectionAction.organizationalScope.deviceGroups")?,
        };
        if !groups.is_empty() {
            let mut scope = Object::new();
            scope.insert(
                "device_groups".into(),
                Json::Array(groups.into_iter().map(Json::from).collect()),
            );
            block.insert("scope".into(), Json::Object(scope));
        }
    }
    if let Some(incident) = action
        .get("incidentConfiguration")
        .filter(|value| !value.is_null())
    {
        match incident.get("isExcludedFromIncidentCorrelation") {
            None | Some(Json::Null) => {}
            Some(Json::Bool(excluded)) => {
                let mut incident = Object::new();
                incident.insert("exclude_from_correlation".into(), Json::Bool(*excluded));
                block.insert("incident".into(), Json::Object(incident));
            }
            Some(_) => {
                return Err(FieldError::not(
                    "detectionAction.incidentConfiguration.isExcludedFromIncidentCorrelation",
                    "a boolean",
                ));
            }
        }
    }
    Ok(())
}

/// The block `microsoft_defender` of one custom detection, listed in Graph's
/// beta shape (microsoft-defender-1.0), deployed to `tenant_names`.
fn block(rule: &Json, tenant_names: &[String]) -> Result<Object, FieldError> {
    let author = optional_text(rule, "createdBy", "createdBy")?;
    let mut block = Object::new();
    block.insert(
        "schema".into(),
        Json::from("platform::microsoft_defender::1.0"),
    );
    let status = match optional_text(rule, "status", "status")? {
        Some("disabled") => "DISABLED",
        _ => "PRODUCTION",
    };
    block.insert("status".into(), status.into());
    block.insert(
        "tenants".into(),
        Json::Array(
            tenant_names
                .iter()
                .map(|name| Json::from(name.as_str()))
                .collect(),
        ),
    );
    // A rule last changed by someone other than its author names them.
    if let Some(editor) = optional_text(rule, "lastModifiedBy", "lastModifiedBy")?
        && Some(editor) != author
    {
        block.insert("contributors".into(), Json::Array(vec![editor.into()]));
    }
    let query = need_text(
        need(rule, "queryCondition", "queryCondition")?,
        "queryText",
        "queryCondition.queryText",
    )?;
    block.insert(
        "query".into(),
        block_text(query, "queryCondition.queryText")?.into(),
    );
    insert_schedule(&mut block, rule)?;

    let action = need(rule, "detectionAction", "detectionAction")?;
    let empty = Json::Object(Object::new());
    let template = action.get("alertTemplate").unwrap_or(&empty);
    let alert = alert_block(template)?;
    if !alert.is_empty() {
        block.insert("alert".into(), Json::Object(alert));
    }
    insert_actions(&mut block, action, template)?;
    Ok(block)
}

/// How deploy addresses the rule a Defender rule id names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Addressed {
    /// `opentide-<uuid>`, exactly: the id deploy gives the rule (#1886).
    Yes,
    /// A UUID in any other form (a bare one, a rule opentide 1.0.0 deployed;
    /// `OPENTIDE-<UUID>`): the file keeps it, and deploying it creates
    /// `opentide-<uuid>` beside the original.
    BareUuid,
    /// Any other id (a rule created in the portal): the file gets a UUID
    /// derived from it, and deploying it creates a new rule.
    Derived,
}

/// The rule's `metadata.uuid`: the uuid after `opentide-` in the Defender
/// rule id, as deploy addresses the rule by `opentide-<uuid>`; the uuid the
/// id holds in any other form (bare, or after `opentide-` in another case);
/// otherwise a UUID derived from the id.
pub fn rule_uuid(id: &str) -> (String, Addressed) {
    if let Some(uuid) = opentide_compile::microsoft_defender::uuid_of_rule_id(id) {
        return (uuid, Addressed::Yes);
    }
    let prefix = opentide_compile::microsoft_defender::RULE_ID_PREFIX;
    let held = id
        .split_at_checked(prefix.len())
        .filter(|(head, _)| head.eq_ignore_ascii_case(prefix))
        .map_or(id, |(_, rest)| rest);
    match opentide_core::ids::canonical(held) {
        Some(canonical) => (canonical, Addressed::BareUuid),
        None => (
            uuid::Uuid::new_v5(&defender_namespace(), id.as_bytes())
                .hyphenated()
                .to_string(),
            Addressed::Derived,
        ),
    }
}

/// The kernel of [`one_per_uuid`], proved with Verus (#2660,
/// `.agents/skills/verus/SKILL.md`): over the uuids of the listed rules and
/// whether deploy addresses each.
mod pick;

/// One rule file per uuid (#1886): of the listed rules (`(uuid, addressed)`
/// of each rule id, in order) that share a uuid, the one deploy addresses
/// (`opentide-<uuid>`) is kept, or else the first. Returns the kept rules'
/// positions, in order, and each left-out rule's position with the position
/// of the one kept in its place, so a rule opentide 1.0.0 left under the
/// bare uuid beside its `opentide-<uuid>` copy writes no second file.
///
/// Proved (`pick::one_per_uuid`, #2660): one position is kept per uuid and
/// every other position is left out once, with the kept one of its uuid.
pub fn one_per_uuid(resolved: &[(String, Addressed)]) -> (Vec<usize>, Vec<(usize, usize)>) {
    let uuids: Vec<(String, bool)> = resolved
        .iter()
        .map(|(uuid, addressed)| (uuid.clone(), *addressed == Addressed::Yes))
        .collect();
    pick::one_per_uuid(&uuids)
}

/// The rule document of one custom detection, listed in Graph's beta shape,
/// deployed to `tenant_names`, under `uuid`: the rule's name, metadata,
/// description and severity, and its `microsoft_defender` block.
fn document(rule: &Json, uuid: &str, tenant_names: &[String]) -> Result<Object, FieldError> {
    let name = need_text(rule, "displayName", "displayName")?;
    let created = date(need_text(rule, "createdDateTime", "createdDateTime")?);
    let modified = date(need_text(
        rule,
        "lastModifiedDateTime",
        "lastModifiedDateTime",
    )?);
    let template = need(rule, "detectionAction", "detectionAction")?
        .get("alertTemplate")
        .cloned()
        .unwrap_or(Json::Object(Object::new()));
    let severity = need_text(
        &template,
        "severity",
        "detectionAction.alertTemplate.severity",
    )?;
    let description = match optional_text(rule, "description", "description")? {
        Some(text) => text.to_owned(),
        None => need_text(
            &template,
            "description",
            "detectionAction.alertTemplate.description",
        )?
        .to_owned(),
    };
    let mut metadata = Object::new();
    metadata.insert("uuid".into(), uuid.into());
    metadata.insert("schema".into(), "rule::1.0".into());
    metadata.insert("version".into(), Json::Int(1));
    metadata.insert("created".into(), created.into());
    metadata.insert("modified".into(), modified.into());
    metadata.insert("tlp".into(), "amber+strict".into());
    if let Some(author) = optional_text(rule, "createdBy", "createdBy")? {
        metadata.insert("author".into(), author.into());
    }
    let mut response = Object::new();
    response.insert(
        "alert_severity".into(),
        capitalised(&severity.to_lowercase()).into(),
    );
    let mut configurations = Object::new();
    configurations.insert(PLATFORM.into(), Json::Object(block(rule, tenant_names)?));
    let mut document = Object::new();
    document.insert("name".into(), name.into());
    document.insert("metadata".into(), Json::Object(metadata));
    document.insert(
        "description".into(),
        block_text(&description, "description")?.into(),
    );
    document.insert("response".into(), Json::Object(response));
    document.insert("configurations".into(), Json::Object(configurations));
    Ok(document)
}

/// Why a custom detection is not imported ([`render`]).
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum RenderError {
    /// A field the import needs is missing or of another type.
    #[error(transparent)]
    Field(#[from] FieldError),
    /// The rule cannot be written as YAML.
    #[error(transparent)]
    Yaml(#[from] YamlError),
    /// The YAML would not load as a rule: the first error, counting the
    /// others ([`unwritable_reason`]).
    #[error("{0}")]
    Unwritable(String),
}

/// The file name and YAML of one custom detection, or the field that keeps
/// it from being imported, or why the YAML would not validate.
///
/// # Errors
///
/// A [`RenderError`] naming which of these it is.
pub fn render(
    rule: &Json,
    uuid: &str,
    tenant_names: &[String],
) -> Result<(String, String), RenderError> {
    let name = need_text(rule, "displayName", "displayName")?;
    let document = document(rule, uuid, tenant_names)?;
    let text = rule_yaml(&document)?;
    if let Some(reason) = unwritable_reason(
        &document,
        &text,
        PLATFORM,
        "platform::microsoft_defender::1.0",
    ) {
        return Err(RenderError::Unwritable(reason));
    }
    Ok((sanitize_filename(name), text))
}

/// What makes two tenants' copies of one detection the same rule.
pub fn content(rule: &Json) -> [Option<&Json>; 6] {
    [
        rule.get("displayName"),
        rule.get("description"),
        rule.get("status"),
        rule.get("schedule"),
        rule.get("queryCondition"),
        rule.get("detectionAction"),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The grouping as it was written before it was proved (#2660): a slot
    /// per uuid, replaced by a later copy deploy addresses, then sorted.
    fn one_per_uuid_reference(
        resolved: &[(String, Addressed)],
    ) -> (Vec<usize>, Vec<(usize, usize)>) {
        let mut kept: Vec<usize> = Vec::new();
        let mut left_out: Vec<usize> = Vec::new();
        for (index, (uuid, addressed)) in resolved.iter().enumerate() {
            match kept.iter_mut().find(|slot| resolved[**slot].0 == *uuid) {
                None => kept.push(index),
                Some(slot)
                    if *addressed == Addressed::Yes && resolved[*slot].1 != Addressed::Yes =>
                {
                    left_out.push(*slot);
                    *slot = index;
                }
                Some(_) => left_out.push(index),
            }
        }
        left_out.sort_unstable();
        let pairs = left_out
            .into_iter()
            .filter_map(|out| {
                kept.iter()
                    .find(|slot| resolved[**slot].0 == resolved[out].0)
                    .map(|slot| (out, *slot))
            })
            .collect();
        kept.sort_unstable();
        (kept, pairs)
    }

    #[test]
    fn the_proved_grouping_is_the_grouping_it_replaced() {
        // Every list of up to six rules over three uuids, each addressed or not.
        let uuids = ["a", "b", "c"];
        let mut cases = vec![Vec::new()];
        for _ in 0..6 {
            let longer: Vec<Vec<(String, Addressed)>> = cases
                .iter()
                .flat_map(|rules: &Vec<(String, Addressed)>| {
                    uuids.iter().flat_map(move |uuid| {
                        [Addressed::Yes, Addressed::BareUuid].map(move |addressed| {
                            let mut longer = rules.clone();
                            longer.push(((*uuid).to_owned(), addressed));
                            longer
                        })
                    })
                })
                .collect();
            for rules in &longer {
                assert_eq!(
                    one_per_uuid(rules),
                    one_per_uuid_reference(rules),
                    "{rules:?}"
                );
            }
            cases = longer;
        }
    }

    #[test]
    fn durations_read_back_as_the_block_writes_them() {
        for (iso, short) in [
            ("PT0S", Some("NRT")),
            ("PT0M", Some("NRT")),
            ("P0D", Some("NRT")),
            ("PT1H", Some("1H")),
            ("PT24H", Some("24H")),
            ("PT120M", Some("2H")),
            ("P1D", Some("1D")),
            ("PT90M", None),
            ("PT01H", None),
            ("1H", None),
            // #1926: a multi-byte last character is no unit, not a panic.
            ("PT1é", None),
            ("PT1😀", None),
            ("PTé", None),
            ("P1é", None),
        ] {
            assert_eq!(short_duration(iso).as_deref(), short, "{iso}");
        }
    }

    #[test]
    fn a_uuid_id_is_kept_and_another_id_gets_a_derived_uuid() {
        // #1886: deploy's own id names the rule's uuid; the uuid in another
        // form of it is kept, but deploy does not address that rule.
        assert_eq!(
            rule_uuid("opentide-2594bf5e-0000-4000-8000-000000000201"),
            (
                "2594bf5e-0000-4000-8000-000000000201".to_owned(),
                Addressed::Yes
            )
        );
        assert_eq!(
            rule_uuid("OPENTIDE-2594BF5E-0000-4000-8000-000000000201"),
            (
                "2594bf5e-0000-4000-8000-000000000201".to_owned(),
                Addressed::BareUuid
            )
        );
        assert_eq!(
            rule_uuid("8D7C6B5A-0000-4000-8000-000000000201"),
            (
                "8d7c6b5a-0000-4000-8000-000000000201".to_owned(),
                Addressed::BareUuid
            )
        );
        // #1946: an id with a multi-byte character where the prefix would
        // end is no `opentide-` id: it gets a derived uuid.
        for id in [
            "opentid😀2594bf5e-0000-4000-8000-000000000201",
            "é",
            "opentidé-x",
        ] {
            assert_eq!(rule_uuid(id).1, Addressed::Derived, "{id}");
        }
        let (derived, addressed) = rule_uuid("7506");
        assert_eq!(addressed, Addressed::Derived);
        assert_eq!(derived, rule_uuid("7506").0, "the same id, the same uuid");
        assert!(uuid::Uuid::try_parse(&derived).is_ok());
    }

    #[test]
    fn a_bare_uuid_beside_its_opentide_copy_writes_one_file() {
        // #1886: a 1.0.0 rule renamed in the portal beside the one deploy
        // now creates: one file, from `opentide-<uuid>`, wherever it is listed.
        let ids = [
            "8d7c6b5a-0000-4000-8000-000000000201",
            "7506",
            "opentide-8d7c6b5a-0000-4000-8000-000000000201",
            "OPENTIDE-8D7C6B5A-0000-4000-8000-000000000201",
            "8d7c6b5a-0000-4000-8000-000000000202",
        ];
        let resolved: Vec<(String, Addressed)> = ids.iter().map(|id| rule_uuid(id)).collect();
        assert_eq!(
            one_per_uuid(&resolved),
            (vec![1, 2, 4], vec![(0, 2), (3, 2)])
        );
        // No `opentide-` copy: the first listed is kept.
        let resolved: Vec<(String, Addressed)> = [ids[3], ids[0], ids[1]]
            .iter()
            .map(|id| rule_uuid(id))
            .collect();
        assert_eq!(one_per_uuid(&resolved), (vec![0, 2], vec![(1, 0)]));
    }

    fn rule() -> Json {
        serde_json::from_str(
            r#"{
              "id": "8d7c6b5a-0000-4000-8000-000000000201",
              "displayName": "Suspicious PowerShell: \"encoded\" command",
              "description": "An encoded command line.",
              "status": "enabled",
              "createdBy": "alice@contoso.example",
              "createdDateTime": "2026-01-02T03:04:05.123Z",
              "lastModifiedBy": "bob@contoso.example",
              "lastModifiedDateTime": "2026-02-03T04:05:06Z",
              "queryCondition": {"queryText": "DeviceProcessEvents\n  | where FileName == \"powershell.exe\"\n"},
              "schedule": {"frequency": "PT1H", "lookback": "PT4H"},
              "detectionAction": {
                "alertTemplate": {
                  "title": "Encoded PowerShell",
                  "description": "An encoded command line.",
                  "severity": "medium",
                  "recommendedActions": "Isolate the device.",
                  "tactics": [
                    {"tactic": "Execution", "techniques": [{"technique": "T1059", "subTechniques": ["T1059.001"]}]},
                    {"tactic": "DefenseEvasion", "techniques": [{"technique": "T1027"}]}
                  ],
                  "entityMappings": {"hosts": [{"nameColumn": "DeviceName", "deviceIdColumn": "DeviceId"}]},
                  "customDetails": {"CommandLine": "ProcessCommandLine"},
                  "eventGroupingKind": "singleAlert"
                },
                "automatedActions": {"isolateDevices": [{"deviceIdColumn": "DeviceId", "isolationType": "full"}]},
                "organizationalScope": {"deviceGroups": ["Tier 0"]},
                "incidentConfiguration": {"isExcludedFromIncidentCorrelation": true}
              }
            }"#,
        )
        .unwrap()
    }

    #[test]
    fn a_detection_becomes_a_rule_that_validates() {
        let (uuid, _) = rule_uuid("8d7c6b5a-0000-4000-8000-000000000201");
        let (name, body) = render(&rule(), &uuid, &["lab".into(), "prod".into()]).unwrap();
        assert_eq!(
            name,
            "Suspicious PowerShell  \"encoded\" command".replace('"', " ")
        );
        let expected = r#"name: "Suspicious PowerShell: \"encoded\" command"
metadata:
  uuid: 8d7c6b5a-0000-4000-8000-000000000201
  schema: rule::1.0
  version: 1
  created: "2026-01-02"
  modified: "2026-02-03"
  tlp: amber+strict
  author: alice@contoso.example
description: An encoded command line.
response:
  alert_severity: Medium
configurations:
  microsoft_defender:
    schema: platform::microsoft_defender::1.0
    status: PRODUCTION
    tenants:
      - lab
      - prod
    contributors:
      - bob@contoso.example
    query: |
      DeviceProcessEvents
        | where FileName == "powershell.exe"
    schedule:
      frequency: 1H
      lookback: 4H
    alert:
      title: Encoded PowerShell
      recommendation: Isolate the device.
      techniques:
        - T1059.001
        - T1027
      custom_details:
        CommandLine: ProcessCommandLine
      grouping: single_alert
    entities:
      hosts:
        - device_id: DeviceId
          name: DeviceName
    actions:
      isolate_devices:
        - device_id: DeviceId
          isolation_type: full
    scope:
      device_groups:
        - Tier 0
    incident:
      exclude_from_correlation: true
"#;
        assert_eq!(body, expected);
    }

    #[test]
    fn a_missing_mistyped_or_unmodelled_field_names_the_field() {
        let failed = |change: &dyn Fn(&mut Object)| {
            let mut rule = rule();
            if let Json::Object(fields) = &mut rule {
                change(fields);
            }
            render(&rule, "8d7c6b5a-0000-4000-8000-000000000201", &[]).unwrap_err()
        };
        // #1950: a missing field is the `Field` variant, a typed error whose
        // text is the field's.
        let missing = failed(&|rule| {
            rule.shift_remove("displayName");
        });
        assert!(
            matches!(&missing, RenderError::Field(field) if field.field == "displayName"),
            "{missing:?}"
        );
        let failed = |change: &dyn Fn(&mut Object)| failed(change).to_string();
        assert_eq!(
            failed(&|rule| {
                rule.shift_remove("displayName");
            }),
            "field `displayName` is missing"
        );
        assert_eq!(
            failed(&|rule| {
                rule.insert(
                    "schedule".into(),
                    serde_json::from_str(r#"{"frequency": "PT90M"}"#).unwrap(),
                );
            }),
            "field `schedule.frequency` is not NRT, hours or days"
        );
        assert_eq!(
            failed(&|rule| {
                rule.insert(
                    "detectionAction".into(),
                    serde_json::from_str(r#"{"alertTemplate": {"severity": "low", "entityMappings": {"hosts": [{"deviceIdColumn": "DeviceId", "osColumn": "Os"}]}}}"#).unwrap(),
                );
            }),
            "field `detectionAction.alertTemplate.entityMappings.hosts[].osColumn` is not a field opentide models"
        );
    }
}
