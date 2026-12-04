//! Microsoft Defender's custom detections as opentide rules (UC-4.4b, #834):
//! each one listed in Graph's beta shape (microsoft-defender-1.0) becomes a
//! rule document whose `microsoft_defender` block holds what the detection
//! sets, or the field that keeps it from being imported.

use opentide_compile::json::{Json, Object};

use super::{
    FieldError, YamlError, block_text, capitalised, date, need, need_text, optional_text,
    rule_yaml, sanitize_filename, unwritable_reason,
};

/// The platform's name in a rule's `configurations`.
pub const PLATFORM: &str = "microsoft_defender";

/// The namespace of the UUIDs derived from Defender rule ids that are not
/// UUIDs (a rule created in the portal): the same id gives the same UUID.
fn defender_namespace() -> uuid::Uuid {
    uuid::Uuid::new_v5(
        &uuid::Uuid::NAMESPACE_URL,
        b"https://opentide.org/ns/microsoft-defender-rule",
    )
}

/// A positive whole number without a leading zero, as written.
fn count(text: &str) -> Option<u64> {
    (!text.is_empty() && !text.starts_with('0') && text.bytes().all(|b| b.is_ascii_digit()))
        .then(|| text.parse().ok())
        .flatten()
}

/// Graph's ISO 8601 schedule duration as the block writes it
/// (microsoft-defender-1.0, `schedule`): a zero duration is `NRT`, `PT<n>H`
/// is `<n>H`, `P<n>D` is `<n>D`, and whole hours in minutes are hours.
/// `None` for a duration the block cannot write.
fn short_duration(iso: &str) -> Option<String> {
    let zero = |text: &str| !text.is_empty() && text.bytes().all(|b| b == b'0');
    if let Some(time) = iso.strip_prefix("PT") {
        // `None` when the last character is not one byte, so not a unit
        // (#1926).
        let (number, unit) = time.split_at_checked(time.len().checked_sub(1)?)?;
        if zero(number) && matches!(unit, "S" | "M" | "H") {
            return Some("NRT".to_owned());
        }
        return match unit {
            "H" => count(number).map(|hours| format!("{hours}H")),
            "M" => count(number)
                .filter(|minutes| minutes % 60 == 0)
                .map(|minutes| format!("{}H", minutes / 60)),
            _ => None,
        };
    }
    let days = iso.strip_prefix('P')?.strip_suffix('D')?;
    if zero(days) {
        return Some("NRT".to_owned());
    }
    count(days).map(|days| format!("{days}D"))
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
mod pick {
    use vstd::prelude::*;

    verus! {

    /// Rules `i` and `j` have one uuid.
    pub open spec fn same_uuid(u: Seq<(String, bool)>, i: int, j: int) -> bool {
        u[i].0@ == u[j].0@
    }

    /// Some copy of rule `i`'s uuid is one deploy addresses.
    pub open spec fn has_addressed(u: Seq<(String, bool)>, i: int) -> bool {
        exists|j: int| 0 <= j < u.len() && #[trigger] same_uuid(u, i, j) && u[j].1
    }

    /// `w` is the copy of rule `i`'s uuid the file keeps: the first copy deploy
    /// addresses, or, when none is, the first copy.
    pub open spec fn is_winner(u: Seq<(String, bool)>, i: int, w: int) -> bool {
        &&& 0 <= w < u.len()
        &&& same_uuid(u, i, w)
        &&& if has_addressed(u, i) {
            u[w].1 && forall|j: int| 0 <= j < w ==> !(#[trigger] same_uuid(u, i, j) && u[j].1)
        } else {
            forall|j: int| 0 <= j < w ==> !#[trigger] same_uuid(u, i, j)
        }
    }

    /// A rule has one winner.
    proof fn lemma_winner_unique(u: Seq<(String, bool)>, i: int, w1: int, w2: int)
        requires
            is_winner(u, i, w1),
            is_winner(u, i, w2),
        ensures
            w1 == w2,
    {
        if w1 < w2 {
            assert(same_uuid(u, i, w1));
            if has_addressed(u, i) {
                assert(u[w1].1);
            }
        }
        if w2 < w1 {
            assert(same_uuid(u, i, w2));
            if has_addressed(u, i) {
                assert(u[w2].1);
            }
        }
    }

    /// Rules of one uuid have one winner, and the winner is its own.
    proof fn lemma_winner_of_winner(u: Seq<(String, bool)>, i: int, w: int)
        requires
            is_winner(u, i, w),
        ensures
            is_winner(u, w, w),
            forall|j: int| 0 <= j < u.len() && same_uuid(u, i, j) ==> is_winner(u, j, w),
    {
        assert forall|j: int| 0 <= j < u.len() && same_uuid(u, i, j) implies is_winner(u, j, w) by {
            assert forall|k: int| 0 <= k < u.len() implies same_uuid(u, j, k) == same_uuid(u, i, k) by {}
            assert(has_addressed(u, j) == has_addressed(u, i)) by {
                if has_addressed(u, i) {
                    let k = choose|k: int| 0 <= k < u.len() && #[trigger] same_uuid(u, i, k) && u[k].1;
                    assert(same_uuid(u, j, k));
                }
                if has_addressed(u, j) {
                    let k = choose|k: int| 0 <= k < u.len() && #[trigger] same_uuid(u, j, k) && u[k].1;
                    assert(same_uuid(u, i, k));
                }
            }
        }
        assert(is_winner(u, w, w)) by {
            assert(same_uuid(u, i, w));
        }
    }

    /// The copy of rule `i`'s uuid the file keeps.
    fn winner_of(u: &[(String, bool)], i: usize) -> (w: usize)
        requires
            i < u.len(),
        ensures
            is_winner(u@, i as int, w as int),
    {
        let mut first_same: Option<usize> = None;
        let mut first_yes: Option<usize> = None;
        let mut j = 0;
        while j < u.len()
            invariant
                0 <= j <= u.len(),
                i < u.len(),
                match first_same {
                    None => forall|k: int| 0 <= k < j ==> !#[trigger] same_uuid(u@, i as int, k),
                    Some(f) => f < j && same_uuid(u@, i as int, f as int) && forall|k: int|
                        0 <= k < f ==> !#[trigger] same_uuid(u@, i as int, k),
                },
                match first_yes {
                    None => forall|k: int|
                        0 <= k < j ==> !(#[trigger] same_uuid(u@, i as int, k) && u@[k].1),
                    Some(f) => f < j && same_uuid(u@, i as int, f as int) && u@[f as int].1
                        && forall|k: int| 0 <= k < f ==> !(#[trigger] same_uuid(u@, i as int, k) && u@[k].1),
                },
            decreases u.len() - j,
        {
            if u[j].0 == u[i].0 {
                if first_same.is_none() {
                    first_same = Some(j);
                }
                if u[j].1 && first_yes.is_none() {
                    first_yes = Some(j);
                }
            }
            j += 1;
        }
        match first_yes {
            Some(w) => {
                proof {
                    assert(has_addressed(u@, i as int)) by {
                        assert(same_uuid(u@, i as int, w as int));
                    }
                }
                w
            },
            None => {
                proof {
                    assert(!has_addressed(u@, i as int));
                    assert(same_uuid(u@, i as int, i as int));
                }
                match first_same {
                    Some(w) => w,
                    None => {
                        proof {
                            assert(false);
                        }
                        i
                    },
                }
            },
        }
    }

    /// Some position of `s` is `j`.
    pub open spec fn has_pos(s: Seq<usize>, j: int) -> bool {
        exists|k: int| 0 <= k < s.len() && #[trigger] s[k] as int == j
    }

    /// Some position of `kept` has rule `i`'s uuid.
    pub open spec fn kept_for(u: Seq<(String, bool)>, kept: Seq<usize>, i: int) -> bool {
        exists|k: int| 0 <= k < kept.len() && #[trigger] same_uuid(u, i, kept[k] as int)
    }

    /// Some pair of `s` leaves out rule `j`.
    pub open spec fn has_out(s: Seq<(usize, usize)>, j: int) -> bool {
        exists|p: int| 0 <= p < s.len() && #[trigger] s[p].0 as int == j
    }

    /// A position pushed is a position more.
    proof fn lemma_has_pos_push(s: Seq<usize>, x: usize, j: int)
        ensures
            has_pos(s.push(x), j) == (has_pos(s, j) || x as int == j),
    {
        let t = s.push(x);
        if x as int == j {
            assert(t[s.len() as int] == x);
        }
        if has_pos(s, j) {
            let k = choose|k: int| 0 <= k < s.len() && #[trigger] s[k] as int == j;
            assert(t[k] == s[k]);
        }
        if has_pos(t, j) && x as int != j {
            let k = choose|k: int| 0 <= k < t.len() && #[trigger] t[k] as int == j;
            assert(k < s.len());
            assert(s[k] == t[k]);
        }
    }

    /// A pair pushed is a rule more left out.
    proof fn lemma_has_out_push(s: Seq<(usize, usize)>, x: (usize, usize), j: int)
        ensures
            has_out(s.push(x), j) == (has_out(s, j) || x.0 as int == j),
    {
        let t = s.push(x);
        if x.0 as int == j {
            assert(t[s.len() as int] == x);
        }
        if has_out(s, j) {
            let p = choose|p: int| 0 <= p < s.len() && #[trigger] s[p].0 as int == j;
            assert(t[p] == s[p]);
        }
        if has_out(t, j) && x.0 as int != j {
            let p = choose|p: int| 0 <= p < t.len() && #[trigger] t[p].0 as int == j;
            assert(p < s.len());
            assert(s[p] == t[p]);
        }
    }

    /// Two winners of one uuid are one rule.
    proof fn lemma_winners_of_one_uuid(u: Seq<(String, bool)>, a: int, b: int)
        requires
            is_winner(u, a, a),
            is_winner(u, b, b),
            same_uuid(u, a, b),
        ensures
            a == b,
    {
        lemma_winner_of_winner(u, a, a);
        assert(is_winner(u, b, a));
        lemma_winner_unique(u, b, a, b);
    }

    /// Of the rules `u` (the uuid of each rule id, and whether deploy addresses
    /// it), the positions kept, ascending: one per uuid, the copy deploy
    /// addresses, or else the first; and each other position, ascending, with
    /// the one kept in its place.
    #[expect(
        clippy::too_many_lines,
        reason = "the loop's invariants and the proof that closes it are most of it"
    )]
    pub fn one_per_uuid(u: &[(String, bool)]) -> (r: (Vec<usize>, Vec<(usize, usize)>))
        ensures
            // The kept positions, ascending, each the winner of its uuid.
            forall|k: int|
                0 <= k < r.0.len() ==> is_winner(u@, (#[trigger] r.0@[k]) as int, r.0@[k] as int),
            forall|k1: int, k2: int| 0 <= k1 < k2 < r.0.len() ==> r.0@[k1] < r.0@[k2],
            // One kept per uuid, and every uuid has one.
            forall|k1: int, k2: int|
                0 <= k1 < k2 < r.0.len() ==> u@[(#[trigger] r.0@[k1]) as int].0@ != u@[(#[trigger] r.0@[k2]) as int].0@,
            forall|i: int| 0 <= i < u.len() ==> #[trigger] kept_for(u@, r.0@, i),
            // The others, ascending, each with the kept one of its uuid.
            forall|p: int|
                0 <= p < r.1.len() ==> (#[trigger] r.1@[p]).0 < u.len() && r.1@[p].0 != r.1@[p].1
                    && is_winner(u@, r.1@[p].0 as int, r.1@[p].1 as int),
            forall|p1: int, p2: int|
                0 <= p1 < p2 < r.1.len() ==> (#[trigger] r.1@[p1]).0 < (#[trigger] r.1@[p2]).0,
            forall|p: int| 0 <= p < r.1.len() ==> has_pos(r.0@, (#[trigger] r.1@[p]).1 as int),
            // Every position is kept or left out, and not both.
            forall|i: int| 0 <= i < u.len() ==> has_pos(r.0@, i) != has_out(r.1@, i),
    {
        let mut kept: Vec<usize> = Vec::new();
        let mut left_out: Vec<(usize, usize)> = Vec::new();
        let ghost mut winners: Seq<int> = Seq::empty();
        let mut i = 0;
        while i < u.len()
            invariant
                0 <= i <= u.len(),
                winners.len() == i,
                forall|j: int| 0 <= j < i ==> is_winner(u@, j, #[trigger] winners[j]),
                forall|k: int|
                    0 <= k < kept.len() ==> (#[trigger] kept@[k]) < i && is_winner(
                        u@,
                        kept@[k] as int,
                        kept@[k] as int,
                    ),
                forall|k1: int, k2: int| 0 <= k1 < k2 < kept.len() ==> kept@[k1] < kept@[k2],
                forall|p: int|
                    0 <= p < left_out.len() ==> (#[trigger] left_out@[p]).0 < i && left_out@[p].0
                        != left_out@[p].1 && is_winner(
                        u@,
                        left_out@[p].0 as int,
                        left_out@[p].1 as int,
                    ),
                forall|p1: int, p2: int|
                    0 <= p1 < p2 < left_out.len() ==> (#[trigger] left_out@[p1]).0 < (#[trigger] left_out@[p2]).0,
                forall|j: int| 0 <= j < i ==> #[trigger] has_pos(kept@, j) == is_winner(u@, j, j),
                forall|j: int| 0 <= j < i ==> #[trigger] has_out(left_out@, j) == !is_winner(u@, j, j),
                forall|j: int| i <= j ==> !has_pos(kept@, j) && !has_out(left_out@, j),
            decreases u.len() - i,
        {
            let w = winner_of(u, i);
            let ghost kept_before = kept@;
            let ghost left_before = left_out@;
            proof {
                winners = winners.push(w as int);
                assert forall|j: int| i <= j implies !has_pos(kept_before, j) && !has_out(
                    left_before,
                    j,
                ) by {}
                if w != i {
                    assert(!is_winner(u@, i as int, i as int)) by {
                        if is_winner(u@, i as int, i as int) {
                            lemma_winner_unique(u@, i as int, i as int, w as int);
                        }
                    }
                }
            }
            if w == i {
                kept.push(i);
            } else {
                left_out.push((i, w));
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies #[trigger] has_pos(kept@, j) == is_winner(
                    u@,
                    j,
                    j,
                ) by {
                    if w == i {
                        lemma_has_pos_push(kept_before, i, j);
                    } else if j == i {
                        assert(kept@ == kept_before);
                    }
                }
                assert forall|j: int| 0 <= j < i + 1 implies #[trigger] has_out(left_out@, j) == !is_winner(
                    u@,
                    j,
                    j,
                ) by {
                    if w != i {
                        lemma_has_out_push(left_before, (i, w), j);
                    } else if j == i {
                        assert(left_out@ == left_before);
                    }
                }
                assert forall|j: int| i + 1 <= j implies !has_pos(kept@, j) && !has_out(
                    left_out@,
                    j,
                ) by {
                    if w == i {
                        lemma_has_pos_push(kept_before, i, j);
                    }
                    if w != i {
                        lemma_has_out_push(left_before, (i, w), j);
                    }
                }
                assert forall|k: int| 0 <= k < kept.len() implies kept@[k] < i + 1 by {
                    if w == i && k == kept_before.len() as int {
                        assert(kept@[k] == i);
                    } else if w == i {
                        assert(kept@[k] == kept_before[k]);
                    }
                }
                assert forall|p: int| 0 <= p < left_out.len() implies (#[trigger] left_out@[p]).0 < i + 1 by {
                    if w != i && p == left_before.len() as int {
                        assert(left_out@[p].0 == i);
                    } else if w != i {
                        assert(left_out@[p] == left_before[p]);
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|k1: int, k2: int|
                0 <= k1 < k2 < kept.len() implies u@[(#[trigger] kept@[k1]) as int].0@
                != u@[(#[trigger] kept@[k2]) as int].0@ by {
                if u@[kept@[k1] as int].0@ == u@[kept@[k2] as int].0@ {
                    lemma_winners_of_one_uuid(u@, kept@[k1] as int, kept@[k2] as int);
                }
            }
            assert forall|i2: int| 0 <= i2 < u.len() implies #[trigger] kept_for(u@, kept@, i2) by {
                let w = winners[i2];
                lemma_winner_of_winner(u@, i2, w);
                assert(has_pos(kept@, w));
                let k = choose|k: int| 0 <= k < kept.len() && kept@[k] as int == w;
                assert(same_uuid(u@, i2, kept@[k] as int));
                assert(0 <= k < kept@.len() && same_uuid(u@, i2, kept@[k] as int));
            }
            assert forall|p: int| 0 <= p < left_out.len() implies has_pos(
                kept@,
                (#[trigger] left_out@[p]).1 as int,
            ) by {
                lemma_winner_of_winner(u@, left_out@[p].0 as int, left_out@[p].1 as int);
            }
        }
        (kept, left_out)
    }

    } // verus!
}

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
