//! Microsoft Defender: the custom detection rule a deploy sends to one
//! tenant through the Microsoft Graph beta custom detection API
//! (microsoft-defender-1.0, Request body). Create and update send the same
//! body; create adds `id`, the rule's Defender rule id ([`rule_id`]:
//! `opentide-` and its lowercase canonical `metadata.uuid`, #1886).
//! A create omits a key the block leaves unset, never sends `null`, and sends
//! no deprecated Graph property. Graph's update keeps a property the body
//! leaves out (#1891), so the update body ([`body_with_warnings`]) sends an
//! explicit value for each property a key of the block can set: the
//! documented default or the empty collection. A key removed from the block
//! returns the rule to it, whether Graph replaces or merges. [`create_body`]
//! takes those explicit values out again, so a create is what it was.

use std::collections::{BTreeMap, BTreeSet};

use indexmap::IndexMap;
use opentide_schema::objects::platform::microsoft_defender::{
    ACTIONS, DEVICE_GROUPS, DefenderAlert, DefenderGrouping, DefenderIncident, DefenderSchedule,
    DefenderScope, Duration, ENTITY_KINDS, Kind, MicrosoftDefenderConfig, PLATFORM,
    required_columns::{DEFENDER_XDR_LOOKBACKS, reads_defender_xdr},
};
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::microsoft_defender::{
    DefenderActions, DefenderEntities, duration_of,
};
use opentide_schema::vocab::technique;

use crate::Context;
use crate::attack;
use crate::deploy::{self, Write};
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::request::{members_at, only, same_but, text_at, text_set, value_of};
use crate::request::{put, put_members, put_text};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};
#[cfg(verus_keep_ghost)]
use opentide_core::ids::{
    canonical_of, hyphen_at, lemma_canonical_idempotent, lemma_canonical_iff,
};
#[cfg(verus_keep_ghost)]
use opentide_core::json::lemma_index_of;
#[cfg(verus_keep_ghost)]
use opentide_core::yara::hex_value;
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::{is_ascii_uppercase, to_ascii_lowercase};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Microsoft Defender";

/// The detection rules collection of the Graph beta API (`{base}`).
pub const ENDPOINT: &str = "https://graph.microsoft.com/beta/security/rules/detectionRules";

/// The code of the warning a technique deploy leaves out earns: one outside
/// Enterprise ATT&CK, or one the `att&ck` vocabulary does not know.
pub const TECHNIQUE_LEFT_OUT_CODE: &str = "technique_not_enterprise_left_out";

/// The Graph `tactic` of each `att&ck` stage, in the order Graph's
/// `tactics` lists them (microsoft-defender-1.0, ATT&CK). Stealth and Defense
/// Impairment, ATT&CK v19's split of Defense Evasion, are both
/// `DefenseEvasion`.
pub const TACTICS: [(&str, &str); 15] = [
    ("Reconnaissance", "Reconnaissance"),
    ("Resource Development", "ResourceDevelopment"),
    ("Initial Access", "InitialAccess"),
    ("Execution", "Execution"),
    ("Persistence", "Persistence"),
    ("Privilege Escalation", "PrivilegeEscalation"),
    ("Stealth", "DefenseEvasion"),
    ("Defense Impairment", "DefenseEvasion"),
    ("Credential Access", "CredentialAccess"),
    ("Discovery", "Discovery"),
    ("Lateral Movement", "LateralMovement"),
    ("Collection", "Collection"),
    ("Command and Control", "CommandAndControl"),
    ("Exfiltration", "Exfiltration"),
    ("Impact", "Impact"),
];

/// The position in Graph's order of the tactic of a vocabulary stage (its
/// name in any case; the legacy `Defense Evasion` is Stealth), or `None`
/// for a stage outside the table.
fn tactic_rank(stage: &str) -> Option<usize> {
    let (name, _) = attack::tactic(stage)?;
    let graph = TACTICS
        .iter()
        .find(|(stage, _)| *stage == name)
        .map(|(_, graph)| *graph)?;
    // Both of DefenseEvasion's stages rank as the first.
    TACTICS.iter().position(|(_, tactic)| *tactic == graph)
}

/// Graph's severity of an opentide severity: lower-cased, `Critical` as
/// `high`.
#[verus_spec(r =>
    ensures
        match severity_of(name@) {
            Some(sent) => r matches Ok(is) && is@ == sent,
            None => r is Err,
        },
)]
fn severity(name: &str) -> Result<&'static str, CompileError> {
    if name == "Informational" {
        Ok("informational")
    } else if name == "Low" {
        Ok("low")
    } else if name == "Medium" {
        Ok("medium")
    } else if name == "High" || name == "Critical" {
        Ok("high")
    } else {
        Err(refused_severity(name))
    }
}

/// `compile_failed` for a severity Graph has no value for.
// unproved(library): `format!` quotes the value
#[verus_verify(external_body)]
fn refused_severity(name: &str) -> CompileError {
    CompileError::failed(DISPLAY, &format!("{name:?}"))
}

/// A block's warnings: `(code, message)`.
pub type Warnings = Vec<(&'static str, String)>;

/// A rule compiled for one tenant ([`crate::compiler::MicrosoftDefender`]):
/// its update body ([`body_with_warnings`]), and the warnings it earned.
pub type Compiled = (Json, Warnings);

/// The alert's `tactics`, derived from `ids` (microsoft-defender-1.0,
/// ATT&CK), and the warnings of the ids left out; `None` when no technique
/// is left.
pub fn tactics(cx: &Context<'_>, rule: &Rule, ids: &[String]) -> (Option<Json>, Warnings) {
    let (tree, warnings) = tactic_tree(cx, rule, ids);
    (rendered(&tree), warnings)
}

/// The tactics of the ids, each with its techniques and their
/// sub-techniques, in the order Graph lists them.
type TacticTree = Vec<(&'static str, Vec<(String, Vec<String>)>)>;

/// `ids` grouped under their tactics, and the warnings of those left out.
// unproved(library): `BTreeMap` sorts and groups what the `att&ck` vocabulary answers
fn tactic_tree(cx: &Context<'_>, rule: &Rule, ids: &[String]) -> (TacticTree, Warnings) {
    let mut warnings = Vec::new();
    // tactic rank -> parent -> sub-techniques
    let mut tree: BTreeMap<usize, BTreeMap<String, BTreeSet<String>>> = BTreeMap::new();
    for id in ids {
        let Some(name) = cx.attack.name(id) else {
            warnings.push((
                TECHNIQUE_LEFT_OUT_CODE,
                format!(
                    "Rule {} ({}): leaving out {id}, which the att&ck vocabulary does not know, so \
                     {DISPLAY} cannot file it under a tactic",
                    rule.uuid, rule.name
                ),
            ));
            continue;
        };
        if attack::non_enterprise(name) {
            warnings.push((
                TECHNIQUE_LEFT_OUT_CODE,
                format!(
                    "Rule {} ({}): leaving out {id}, which is not an Enterprise ATT&CK \
                     technique, so {DISPLAY} does not take it",
                    rule.uuid, rule.name
                ),
            ));
            continue;
        }
        let parent = technique::parent(id);
        let sub = technique::is_sub_technique(id).then(|| id.clone());
        for stage in cx.attack.stages(id) {
            let Some(rank) = tactic_rank(&stage) else {
                continue;
            };
            let subs = tree
                .entry(rank)
                .or_default()
                .entry(parent.clone())
                .or_default();
            if let Some(sub) = &sub {
                subs.insert(sub.clone());
            }
        }
    }
    let tree = tree
        .into_iter()
        .map(|(rank, techniques)| {
            let techniques = techniques
                .into_iter()
                .map(|(parent, subs)| (parent, subs.into_iter().collect()))
                .collect();
            (TACTICS[rank].1, techniques)
        })
        .collect();
    (tree, warnings)
}

/// The Graph `tactics` of `tree`; `None` when it has none.
#[verus_spec(r =>
    ensures
        r is Some == (tree@.len() > 0),
        r matches Some(sent) ==> sent matches Json::Array(sent) && sent@.len() == tree@.len()
            && forall|i: int| 0 <= i < tree@.len() ==> tactic_sent(#[trigger] sent@[i], tree@[i]),
)]
fn rendered(tree: &TacticTree) -> Option<Json> {
    if tree.is_empty() {
        return None;
    }
    let mut tactics: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= tree@.len(),
            tactics@.len() == at,
            forall|i: int| 0 <= i < at ==> tactic_sent(#[trigger] tactics@[i], tree@[i]),
        decreases tree@.len() - at,
    ))]
    while at < tree.len() {
        let (name, techniques) = &tree[at];
        let mut list: Vec<Json> = Vec::new();
        let mut of = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                of <= techniques@.len(),
                list@.len() == of,
                forall|i: int| 0 <= i < of ==> technique_sent(#[trigger] list@[i], techniques@[i]),
            decreases techniques@.len() - of,
        ))]
        while of < techniques.len() {
            let (parent, subs) = &techniques[of];
            list.push(technique_of(parent, subs));
            of += 1;
        }
        proof! {
            reveal_strlit("tactic");
            reveal_strlit("techniques");
        }
        let mut tactic = Object::new();
        put_text(&mut tactic, "tactic", name);
        put(&mut tactic, "techniques", Json::Array(list));
        tactics.push(Json::Object(tactic));
        at += 1;
    }
    Some(Json::Array(tactics))
}

/// The Graph object of a technique and its sub-techniques.
#[verus_spec(r => ensures forall|held: (String, Vec<String>)|
    held.0@ == parent@ && held.1@ == subs@ ==> #[trigger] technique_sent(r, held))]
fn technique_of(parent: &str, subs: &[String]) -> Json {
    proof! {
        reveal_strlit("technique");
        reveal_strlit("subTechniques");
    }
    let mut technique = Object::new();
    put_text(&mut technique, "technique", parent);
    if !subs.is_empty() {
        put(&mut technique, "subTechniques", Json::Array(texts_of(subs)));
    }
    Json::Object(technique)
}

/// `texts` as JSON strings.
#[verus_spec(r =>
    ensures
        strings_are(r@, texts_view(texts@)),
)]
pub(crate) fn texts_of(texts: &[String]) -> Vec<Json> {
    let mut list: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= texts@.len(),
            list@.len() == at,
            forall|i: int| 0 <= i < at ==> (#[trigger] list@[i] matches Json::Str(sent)
                && sent@ == texts@[i]@),
        decreases texts@.len() - at,
    ))]
    while at < texts.len() {
        list.push(Json::Str(texts[at].as_str().to_owned()));
        at += 1;
    }
    list
}

/// The value of `key`, if `json` is an object that has it.
#[verus_spec(r =>
    ensures
        r is Some == member(*json, key@) is Some,
        r matches Some(value) ==> member(*json, key@) == Some(*value),
)]
fn member_of<'a>(json: &'a Json, key: &str) -> Option<&'a Json> {
    proof! {
        if let Json::Object(members) = json {
            lemma_index_of(members@, key@);
        }
    }
    json.get(key)
}

/// The names of a list, the strings it holds; nothing for anything else.
#[verus_spec(r => ensures strings_are(r@, names_in(*value)))]
fn names_of(value: &Json) -> Vec<Json> {
    let mut list: Vec<Json> = Vec::new();
    if let Json::Array(items) = value {
        let mut at = 0;
        proof! { assert(strings_are(list@, names_among(items@.take(0)))); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= items@.len(),
                strings_are(list@, names_among(items@.take(at as int))),
            decreases items@.len() - at,
        ))]
        while at < items.len() {
            proof! {
                assert(items@.take(at + 1).drop_last() =~= items@.take(at as int));
                assert(items@.take(at + 1).last() == items@[at as int]);
            }
            if let Json::Str(name) = &items[at] {
                list.push(Json::Str(name.as_str().to_owned()));
            }
            at += 1;
        }
        proof! { assert(items@.take(at as int) =~= items@); }
    }
    list
}

/// The Graph object of one mapping or target of a kind: each field of
/// `fields` the item sets, under its Graph property, a column name verbatim.
#[verus_spec(r => ensures r matches Json::Object(sent) && object_of_item(sent@, fields@, *item))]
fn mapped_item(fields: &[(&str, &str)], item: &Json) -> Json {
    let mut out = Object::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= fields@.len(),
            object_of_first(out@, fields@, *item, at as int),
        decreases fields@.len() - at,
    ))]
    while at < fields.len() {
        let (field, graph) = fields[at];
        match member_of(item, field) {
            Some(value) if !matches!(value, Json::Null) => {
                proof! { reveal_strlit("device_groups"); }
                let sent = if field == DEVICE_GROUPS {
                    Json::Array(names_of(value))
                } else {
                    value.copied()
                };
                proof_decl! { let ghost before = out@; }
                put(&mut out, graph, sent);
                proof! { lemma_field_put(before, out@, fields@, *item, at as int); }
            }
            _ => {}
        }
        proof! { lemma_field_step(out@, fields@, *item, at as int); }
        at += 1;
    }
    Json::Object(out)
}

/// The Graph objects of a list of mappings or targets of a kind.
#[verus_spec(r => ensures mapped_as(r@, fields@, items@))]
fn mapped(fields: &[(&str, &str)], items: &[Json]) -> Vec<Json> {
    let mut list: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= items@.len(),
            list@.len() == at,
            forall|n: int| 0 <= n < at ==> (#[trigger] list@[n] matches Json::Object(sent)
                && object_of_item(sent@, fields@, items@[n])),
        decreases items@.len() - at,
    ))]
    while at < items.len() {
        list.push(mapped_item(fields, &items[at]));
        at += 1;
    }
    list
}

/// The block's kinds under `key` (`entities` or `actions`) as Graph objects:
/// for an update, every kind of `table`, the unset ones as `[]`, so
/// a kind removed from the block is cleared on the tenant (#1891).
///
/// With `update` false (a create) only the kinds the block sets, and `None`
/// when it sets none.
#[verus_spec(r =>
    ensures
        r is Some == (update || any_set(*written, key@, table@, table@.len() as int)),
        r matches Some(sent) ==> sent matches Json::Object(sent)
            && kinds_sent(sent@, *written, key@, table@, update),
)]
fn kinds_of(written: &Json, key: &str, table: &[Kind], update: bool) -> Option<Json> {
    let section = member_of(written, key);
    let mut out = Object::new();
    let mut any = false;
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= table@.len(),
            section is Some == member(*written, key@) is Some,
            section matches Some(held) ==> member(*written, key@) == Some(*held),
            any == any_set(*written, key@, table@, at as int),
            (update || any) == false ==> out@.len() == 0,
            kinds_first(out@, *written, key@, table@, update, at as int),
        decreases table@.len() - at,
    ))]
    while at < table.len() {
        let kind = table[at];
        let held = match section {
            Some(section) => member_of(section, kind.key),
            None => None,
        };
        let items = match held {
            Some(Json::Array(items)) if !items.is_empty() => Some(mapped(kind.fields, items)),
            _ => None,
        };
        let set = items.is_some();
        let items = match items {
            Some(items) => Some(items),
            None if update => Some(Vec::new()),
            None => None,
        };
        if let Some(items) = items {
            proof_decl! { let ghost before = out@; }
            put(&mut out, kind.graph, Json::Array(items));
            proof! {
                lemma_kind_put(before, out@, *written, key@, table@, update, at as int);
            }
        }
        any = any || set;
        proof! { lemma_kind_step(out@, *written, key@, table@, update, at as int); }
        at += 1;
    }
    if update || any {
        Some(Json::Object(out))
    } else {
        None
    }
}

/// The lookback Defender applies to a rule that runs every `frequency_hours`
/// and reads Defender XDR data (`DEFENDER_XDR_LOOKBACKS`, from Microsoft's
/// custom detection docs), as Graph's ISO 8601 duration; `None` for a
/// frequency the docs name none for.
#[verus_spec(r =>
    ensures
        match lookback_hours(frequency_hours) {
            Some(hours) => r matches Some(sent) && sent@ == iso_of(Duration::Hours(hours)),
            None => r is None,
        },
)]
fn default_lookback(frequency_hours: u64) -> Option<String> {
    let table = DEFENDER_XDR_LOOKBACKS;
    proof! { assert(table@ =~= seq![(1u64, 4u64), (3u64, 12u64), (12u64, 48u64), (24u64, 720u64)]); }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= table@.len(),
            table@ == seq![(1u64, 4u64), (3u64, 12u64), (12u64, 48u64), (24u64, 720u64)],
            forall|i: int| 0 <= i < at ==> (#[trigger] table@[i]).0 != frequency_hours,
        decreases table@.len() - at,
    ))]
    while at < table.len() {
        let (every, lookback) = table[at];
        if every == frequency_hours {
            return Some(iso(Duration::Hours(lookback)));
        }
        at += 1;
    }
    proof! {
        assert(table@[0].0 == 1 && table@[1].0 == 3 && table@[2].0 == 12 && table@[3].0 == 24);
    }
    None
}

/// The ISO 8601 text of `duration`.
// unproved(library): `format!` writes the number
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == iso_of(duration))]
fn iso(duration: Duration) -> String {
    duration.iso8601()
}

/// The Graph `status` of a deployment status: `enabled`, or `disabled` for
/// a DISABLEMENT.
pub fn status(cx: &Context<'_>, block: &Json) -> Result<&'static str, CompileError> {
    let status = deploy::status(block).unwrap_or_default();
    graph_status(cx, &status)
}

/// [`status`] of the block's `status` text.
fn graph_status(cx: &Context<'_>, status: &str) -> Result<&'static str, CompileError> {
    Ok(
        if deploy::strategy(cx, DISPLAY, status)? == StatusStrategy::Disablement {
            "disabled"
        } else {
            "enabled"
        },
    )
}

/// The block of `rule`, or the error a rule without one is.
fn block(rule: &Rule) -> Result<&Json, CompileError> {
    rule.block(PLATFORM)
        .filter(|block| block.is_filled())
        .ok_or_else(|| {
            CompileError::invalid_rule(format!(
                "Rule {} ({}): configurations.{PLATFORM} is missing",
                rule.uuid, rule.name
            ))
        })
}

/// The rule's block as the model `opentide validate` checks it with
/// (`MicrosoftDefenderConfig`, #1951; [`typed::read_block`]), and as the
/// rule wrote it: a block the model refuses fails with the field path the
/// rule wrote and the model's reason (`configurations.microsoft_defender
/// .schedule: missing required field`). The entity mappings and the actions are sent
/// from the written block (`kinds`), and so are the exclusions, once the
/// model has read them: through serde a non-finite float of a `let` would
/// become `null` and its statement be dropped.
///
/// A block whose only faults are values a field's or the block's own check
/// refuses (`read_block`'s note) is compiled as before: `validate` reports
/// them.
fn block_of(rule: &Rule) -> Result<(MicrosoftDefenderConfig, &Json), CompileError> {
    let written = block(rule)?;
    Ok((typed::read_block(written, PLATFORM, DISPLAY)?, written))
}

/// A `schedule` duration as Graph takes it.
#[verus_spec(r =>
    ensures
        match duration_of(value.spec_bytes()) {
            Some(duration) => r matches Ok(sent) && sent@ == iso_of(duration),
            None => r is Err,
        },
)]
fn duration(value: &str, field: &str) -> Result<String, CompileError> {
    match Duration::parse(value) {
        Some(duration) => Ok(iso(duration)),
        None => Err(refused_duration(value, field)),
    }
}

/// `compile_failed` for a `schedule` value that is no duration.
// unproved(library): `format!` quotes the value
#[verus_verify(external_body)]
fn refused_duration(value: &str, field: &str) -> CompileError {
    CompileError::failed(
        DISPLAY,
        &format!("schedule.{field} {value:?} is not a duration"),
    )
}

/// What the request says that the block does not.
#[verus_verify]
struct Facts<'a> {
    name: &'a str,
    description: &'a str,
    /// The rule's `response.alert_severity`, when it sets one.
    severity: Option<&'a str>,
    strategy: StatusStrategy,
    /// The block's query with the exclusions that apply on the tenant.
    query: String,
}

/// The custom details as Graph takes them, detail name to result column, in
/// the block's order; `None` for a block that has none.
// unproved(library): `IndexMap` iteration
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some == (detail_entries(details).len() > 0),
        r matches Some(sent) ==> details_sent(sent@, detail_entries(details)),
)]
fn detail_members(details: Option<&IndexMap<String, String>>) -> Option<Object> {
    let members: Object = details
        .into_iter()
        .flatten()
        .map(|(name, column)| (name.clone(), Json::from(column.as_str())))
        .collect();
    (!members.is_empty()).then_some(members)
}

/// The schema's table of entity kinds.
// unproved(no-decision): gives the table
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == entity_table())]
fn entity_kinds() -> &'static [Kind] {
    &ENTITY_KINDS
}

/// The schema's table of automated actions.
// unproved(no-decision): gives the table
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == action_table())]
fn action_kinds() -> &'static [Kind] {
    &ACTIONS
}

/// Whether the KQL `query` reads a Defender XDR table.
// unproved(library): `opentide-kql` parses the query
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == reads_xdr(query@))]
fn reads_xdr_table(query: &str) -> bool {
    reads_defender_xdr(query)
}

/// The `alertTemplate` of `alert`, with the `tactics` of its techniques and
/// the mappings of the block as written.
///
/// The alert is taken apart field by field, so a field the model gains does
/// not compile until this says what becomes of it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(template) => templates(template@, held(alert), *written, *facts, tactics->Ok_0, update)
                && tactics is Ok,
            Err(_) => severity_of(named_severity(held(alert), facts.severity)) is None
                || tactics is Err,
        },
)]
fn alert_template(
    alert: Option<&DefenderAlert>,
    written: &Json,
    facts: &Facts<'_>,
    tactics: Result<Option<Json>, CompileError>,
    update: bool,
) -> Result<Object, CompileError> {
    let (title, description, own_severity, recommendation, custom_details, grouping) = match alert {
        Some(alert) => {
            let DefenderAlert {
                title,
                description,
                severity,
                recommendation,
                // In `tactics`.
                techniques: _,
                custom_details,
                grouping,
            } = alert;
            (
                set(title.as_ref()),
                set(description.as_ref()),
                set(severity.as_ref()),
                set(recommendation.as_ref()),
                detail_members(custom_details.as_ref()),
                *grouping,
            )
        }
        None => (None, None, None, None, None, None),
    };
    proof! {
        reveal_strlit("title");
        reveal_strlit("description");
        reveal_strlit("severity");
        reveal_strlit("recommendedActions");
        reveal_strlit("tactics");
        reveal_strlit("entityMappings");
        reveal_strlit("customDetails");
        reveal_strlit("eventGroupingKind");
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    let mut template = Object::new();
    put_text(
        &mut template,
        "title",
        match title {
            Some(title) => title,
            None => facts.name,
        },
    );
    put_text(
        &mut template,
        "description",
        match description {
            Some(description) => description,
            None => facts.description,
        },
    );
    let named = own_severity.unwrap_or(facts.severity.unwrap_or("Medium"));
    put_text(&mut template, "severity", severity(named)?);
    // Unset is `""` on an update: one that left it out would keep the
    // recommendation a removed key set, and the tenant would differ from the
    // block on every run. A create has nothing to clear and omits it.
    if let Some(recommendation) = recommendation {
        put_text(&mut template, "recommendedActions", recommendation);
    } else if update {
        put_text(&mut template, "recommendedActions", "");
    }
    if let Some(tactics) = tactics? {
        put(&mut template, "tactics", tactics);
    }
    if let Some(mappings) = kinds_of(written, "entities", entity_kinds(), update) {
        put(&mut template, "entityMappings", mappings);
    }
    // Unset is `{}` on an update: one that left it out would keep the
    // details a removed key set.
    if let Some(details) = custom_details {
        put_members(&mut template, "customDetails", details);
    } else if update {
        put_members(&mut template, "customDetails", Object::new());
    }
    // Unset is `alert_per_event`, the kind Graph documents as the default:
    // an update that left it out would keep the kind a removed key set.
    let grouping = grouping.unwrap_or(DefenderGrouping::AlertPerEvent);
    put_text(&mut template, "eventGroupingKind", grouping.graph());
    Ok(template)
}

/// The lookback Defender applies to a rule that runs every `frequency`.
#[verus_spec(r =>
    requires
        duration_of(frequency.spec_bytes()) is Some,
    ensures
        match applied_hours(duration_of(frequency.spec_bytes())->Some_0) {
            Some(hours) => r matches Some(sent) && sent@ == iso_of(Duration::Hours(hours)),
            None => r is None,
        },
)]
fn applied_lookback(frequency: &str) -> Option<String> {
    match Duration::parse(frequency) {
        Some(every) => match every.hours() {
            Some(hours) => default_lookback(hours),
            None => None,
        },
        None => None,
    }
}

/// The `schedule` of a rule whose block's query is `query`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(sent) => scheduled(sent@, *schedule, query@, update) && timed(*schedule),
            Err(_) => !timed(*schedule),
        },
)]
fn timing(schedule: &DefenderSchedule, query: &str, update: bool) -> Result<Object, CompileError> {
    let DefenderSchedule {
        frequency,
        lookback,
    } = schedule;
    proof! {
        reveal_strlit("frequency");
        reveal_strlit("lookback");
    }
    let mut timing = Object::new();
    put_text(&mut timing, "frequency", &duration(frequency, "frequency")?);
    // Unset is the lookback Defender applies to the frequency, but only for
    // a query that reads Defender XDR data and a frequency the docs name one
    // for: a rule on Microsoft Sentinel data sets its own, and sending one
    // would pin what Defender derives. An update that left it out would keep
    // a removed key's.
    let sent = match set(lookback.as_ref()) {
        Some(lookback) => Some(duration(lookback, "lookback")?),
        None if update && reads_xdr_table(query) => applied_lookback(frequency),
        None => None,
    };
    if let Some(lookback) = sent {
        put_text(&mut timing, "lookback", &lookback);
    }
    Ok(timing)
}

/// The update or create body of `block`: each field the block sets is under
/// the property Graph reads (`requests`), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does
/// not compile until this says what becomes of it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => requests(body@, *block, *written, *facts, tactics->Ok_0, update)
                && tactics is Ok,
            Err(_) => !takes(*block, *facts) || tactics is Err,
        },
)]
fn detection_rule(
    block: &MicrosoftDefenderConfig,
    written: &Json,
    facts: &Facts<'_>,
    tactics: Result<Option<Json>, CompileError>,
    update: bool,
) -> Result<Object, CompileError> {
    let MicrosoftDefenderConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // Graph's custom detection rule has no property for them.
        contributors: _,
        // In `facts`: the strategy, and the query with its exclusions.
        status: _,
        exclusions: _,
        // Sent from the block as written, by the tables of kinds (`kinds_of`).
        entities: _,
        actions: _,
        name,
        query,
        schedule,
        alert,
        scope,
        incident,
    } = block;
    proof! {
        reveal_strlit("displayName");
        reveal_strlit("description");
        reveal_strlit("status");
        reveal_strlit("queryCondition");
        reveal_strlit("queryText");
        reveal_strlit("schedule");
        reveal_strlit("detectionAction");
        reveal_strlit("alertTemplate");
        reveal_strlit("automatedActions");
        reveal_strlit("organizationalScope");
        reveal_strlit("deviceGroups");
        reveal_strlit("incidentConfiguration");
        reveal_strlit("isExcludedFromIncidentCorrelation");
    }
    let mut body = Object::new();
    put_text(
        &mut body,
        "displayName",
        if name.as_str().is_empty() {
            facts.name
        } else {
            name.as_str()
        },
    );
    put_text(&mut body, "description", facts.description);
    put_text(
        &mut body,
        "status",
        match facts.strategy {
            StatusStrategy::Disablement => "disabled",
            _ => "enabled",
        },
    );
    let mut condition = Object::new();
    put_text(&mut condition, "queryText", &facts.query);
    put_members(&mut body, "queryCondition", condition);
    put_members(&mut body, "schedule", timing(schedule, query, update)?);

    let template = alert_template(alert.as_ref(), written, facts, tactics, update)?;
    let mut detection = Object::new();
    put_members(&mut detection, "alertTemplate", template);
    if let Some(actions) = kinds_of(written, "actions", action_kinds(), update) {
        put(&mut detection, "automatedActions", actions);
    }
    // Unset is an empty `deviceGroups` on an update, which Graph reads as
    // every device.
    let groups = match scope {
        Some(scope) => {
            let DefenderScope { device_groups } = scope;
            texts_of(device_groups)
        }
        None => Vec::new(),
    };
    if update || !groups.is_empty() {
        let mut organizational = Object::new();
        put(&mut organizational, "deviceGroups", Json::Array(groups));
        put_members(&mut detection, "organizationalScope", organizational);
    }
    // Unset is `false`, Graph's default on create. On update Graph leaves an
    // omitted setting as it is, so a removed `incident` must say `false`.
    let exclude = match incident {
        Some(incident) => {
            let DefenderIncident {
                exclude_from_correlation,
            } = incident;
            *exclude_from_correlation
        }
        None => false,
    };
    let mut correlation = Object::new();
    put(
        &mut correlation,
        "isExcludedFromIncidentCorrelation",
        Json::Bool(exclude),
    );
    put_members(&mut detection, "incidentConfiguration", correlation);
    put_members(&mut body, "detectionAction", detection);
    Ok(body)
}

/// The update body `rule` deploys to `tenant` (no `id`), and the warnings it
/// earned. Graph's update keeps a property the body leaves out, so every
/// property the block can set is in it, the unset ones as the documented
/// default or the empty value (#1891); [`create_body`] drops those.
pub fn body_with_warnings(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
) -> Result<(Json, Warnings), CompileError> {
    body_of(cx, rule, tenant, true)
}

/// The body of the create `rule` falls back to when Graph has no rule with
/// its id (no `id`): [`body_with_warnings`] without the explicit defaults and
/// empty values, which a create has nothing to reset with (#1891).
pub fn create_shape(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Result<Json, CompileError> {
    body_of(cx, rule, tenant, false).map(|(body, _)| body)
}

// unproved(library): serde and the model read the block, `detection_rule` builds the request
fn body_of(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
    update: bool,
) -> Result<(Json, Warnings), CompileError> {
    let (block, written) = block_of(rule)?;
    let strategy = deploy::strategy(cx, DISPLAY, &block.status)?;
    let query = crate::exclusions::compile_block(
        cx,
        rule,
        &block.query,
        PlatformId::MicrosoftDefender,
        tenant,
    )
    .map_err(|findings| crate::exclusions::refused(DISPLAY, "microsoft_defender", &findings))?;
    let facts = Facts {
        name: &rule.name,
        description: rule.description(),
        severity: rule
            .response()
            .and_then(|response| response.get("alert_severity"))
            .and_then(Json::as_str)
            .filter(|name| !name.is_empty()),
        strategy,
        query,
    };
    let own = block
        .alert
        .as_ref()
        .and_then(|alert| alert.techniques.clone())
        .unwrap_or_default();
    let mut warnings = Vec::new();
    let derived = deploy::platform_techniques(cx, DISPLAY, rule, own).map(|ids| {
        let (derived, left_out) = tactics(cx, rule, &ids);
        warnings = left_out;
        derived
    });
    let body = detection_rule(&block, written, &facts, derived, update)?;
    Ok((Json::Object(body), warnings))
}

/// What every Defender rule id opentide gives a rule starts with (#1886):
/// Graph refuses a rule id that does not begin with a letter, and a UUID
/// begins with a digit ten times in sixteen.
pub const RULE_ID_PREFIX: &str = "opentide-";

/// The Defender rule id of `rule`: [`rule_id_of`] its `metadata.uuid`.
pub fn rule_id(rule: &Rule) -> String {
    rule_id_of(&rule.uuid)
}

/// The Defender rule id of the rule whose `metadata.uuid` is `uuid`:
/// [`RULE_ID_PREFIX`], then the lowercase canonical uuid
/// (`opentide-8f3c4a7e-...`, 45 characters, within Graph's 100). Every
/// request that names a rule (deploy, disable, delete, `--prune`, the dry
/// run's `api_request`) takes its id from here. An id that already starts
/// with the prefix names the same rule, so it is returned as the same id:
/// the text is read as a uuid as written, and when it is none, read again
/// once lowercased ([`rule_id_tail`], proved idempotent), so `URN:UUID:<u>`
/// names `<u>` the first time as it does the second (#2941).
pub fn rule_id_of(uuid: &str) -> String {
    format!("{RULE_ID_PREFIX}{}", rule_id_tail(bare_part(uuid)))
}

/// `id` trimmed, without [`RULE_ID_PREFIX`] (any case) when it starts with
/// it. shortcut: not proved (`str::trim`, `eq_ignore_ascii_case`); held by
/// the tests, the part a round trip relies on is [`rule_id_tail`]'s. Of a
/// rule id it gives back its tail: the tail has no white space at its end
/// (it is a trimmed text, lowercased), and it is what follows the prefix.
fn bare_part(id: &str) -> &str {
    let trimmed = id.trim();
    trimmed
        .split_at_checked(RULE_ID_PREFIX.len())
        .filter(|(head, _)| head.eq_ignore_ascii_case(RULE_ID_PREFIX))
        .map_or(trimmed, |(_, rest)| rest)
}

/// The `metadata.uuid` a Defender rule id names: the lowercase canonical
/// UUID after [`RULE_ID_PREFIX`] (`generate extract defender` imports an
/// opentide rule under its own uuid), only when the id is exactly the one
/// [`rule_id_of`] gives that uuid, as deploy addresses no other; `None` for
/// any other id (`OPENTIDE-<UUID>`, a braced uuid, a bare uuid).
pub fn uuid_of_rule_id(id: &str) -> Option<String> {
    uuid_after_prefix(id.strip_prefix(RULE_ID_PREFIX)?)
}

/// The canonical form of the uuid `bare` spells, the tail of its rule id
/// ([`rule_id_of`]); `None` when `bare` is no uuid. Proved, on
/// [`opentide_core::ids::canonical`]'s contract (#2941): the tail is
/// `canonical_of(bare)`, and it is its own canonical form, so
/// [`uuid_after_prefix`] reads it back as it is ([`uuid_read_back`]).
#[verus_spec(r =>
    ensures
        r is Some == canonical_of(bare@) is Some,
        r is Some ==> r->Some_0@ == canonical_of(bare@)->Some_0,
        r is Some ==> canonical_of(r->Some_0@) == Some(r->Some_0@),
)]
pub fn uuid_tail(bare: &str) -> Option<String> {
    let tail = opentide_core::ids::canonical(bare);
    proof! {
        if tail is Some {
            lemma_canonical_idempotent(bare@);
        }
    }
    tail
}

/// The uuid a rule id names after its prefix: `rest` itself, exactly when it
/// is a uuid in its canonical form (lower case, `8-4-4-4-12`), the only tail
/// [`rule_id_of`] writes; `None` for any other (#1886: an upper-case,
/// braced or bare spelling names no rule deploy addressed).
#[verus_spec(r =>
    ensures
        r is Some == (canonical_of(rest@) == Some(rest@)),
        r is Some ==> r->Some_0@ == rest@,
)]
pub fn uuid_after_prefix(rest: &str) -> Option<String> {
    if opentide_core::ids::is_canonical(rest) {
        Some(rest.to_owned())
    } else {
        None
    }
}

/// The round trip (#2941): what [`uuid_of_rule_id`] reads back after the
/// prefix of the id [`rule_id_of`] writes for `bare`, the tail
/// [`rule_id_tail`] then [`uuid_after_prefix`]. Proved: for a `bare` that
/// spells a uuid, exactly its canonical form, `canonical_of(bare)` (the
/// issue's `Some(canonical(u))`); for one that spells a uuid only once
/// lowercased (`URN:UUID:<u>`), that lower case's canonical form; `None`
/// exactly when neither spells one.
#[verus_spec(r =>
    ensures
        r is Some == (canonical_of(bare@) is Some || canonical_of(lower(bare@)) is Some),
        canonical_of(bare@) is Some ==> r is Some && r->Some_0@ == canonical_of(bare@)->Some_0,
        r is Some ==> r->Some_0@ == canonical_of(lower(bare@))->Some_0 || r->Some_0@ == canonical_of(bare@)->Some_0,
)]
pub fn uuid_read_back(bare: &str) -> Option<String> {
    let tail = rule_id_tail(bare);
    uuid_after_prefix(&tail)
}

/// `text` in ASCII lower case (`lower`): `str::to_ascii_lowercase`, one
/// char at a time.
#[expect(
    clippy::while_let_loop,
    reason = "the `else` arm of the `let` carries proof blocks"
)]
#[verus_spec(out => ensures out@ == lower(text@))]
fn ascii_lowercase(text: &str) -> String {
    proof_decl! { let ghost t = text@; }
    let mut out = String::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut j: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= j <= t.len(),
            chars.remaining() == t.skip(j),
            out@ == lower(t.take(j)),
        ensures
            out@ == lower(t),
        decreases t.len() - j,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! { assert(t.skip(j).len() == 0); }
            proof! { assert(t.take(j) =~= t); }
            break;
        };
        proof! { assert(c == t[j]); }
        out.push(c.to_ascii_lowercase());
        proof! {
            assert(lower(t.take(j + 1)) =~= lower(t.take(j)).push(to_ascii_lowercase(c)));
            j = j + 1;
        }
    }
    out
}

/// The tail of the Defender rule id of `bare` ([`rule_id_of`], after
/// `bare_part`): `bare` read as a uuid ([`uuid_tail`]) in its canonical
/// form; else its lower case read so; else that lower case.
///
/// Proved (#2941): it is `tail_of`; a uuid `canonical` reads is its
/// canonical form, and so is one it reads once lowercased; and the tail of
/// a tail is itself, so `rule_id_of` of a rule id is that id (with
/// `bare_part`, which gives a rule id's tail back: tested, not proved). The
/// lower-case read is what makes the second hold: `canonical` reads `urn:`
/// and `uuid:` in lower case only, so `URN:UUID:<u>` is no uuid as written,
/// and its lower case is. That branch's tail is its own lower case because
/// a canonical form holds no upper-case letter (`lemma_canonical_is_lower`);
/// the last branch's because lowercasing is idempotent.
#[verus_spec(r =>
    ensures
        r@ == tail_of(bare@),
        canonical_of(bare@) is Some || canonical_of(lower(bare@)) is Some ==> canonical_of(r@) == Some(r@),
        tail_of(r@) == r@,
)]
pub fn rule_id_tail(bare: &str) -> String {
    if let Some(tail) = uuid_tail(bare) {
        return tail;
    }
    let lowered = ascii_lowercase(bare);
    match uuid_tail(&lowered) {
        Some(tail) => {
            proof! {
                lemma_canonical_is_lower(tail@);
            }
            tail
        }
        None => {
            proof! {
                lemma_lower_idempotent(bare@);
                assert(lower(lowered@) == lowered@);
            }
            lowered
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExMicrosoftDefenderConfig(MicrosoftDefenderConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExDefenderSchedule(DefenderSchedule);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExDefenderAlert(DefenderAlert);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDefenderEntities(DefenderEntities);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDefenderActions(DefenderActions);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExDefenderScope(DefenderScope);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExDefenderIncident(DefenderIncident);

/// The rows of `ENTITY_KINDS`, which the schema holds.
pub uninterp spec fn entity_table() -> Seq<Kind>;

/// The rows of `ACTIONS`, which the schema holds.
pub uninterp spec fn action_table() -> Seq<Kind>;

/// What `Duration::iso8601` writes.
pub uninterp spec fn iso_of(duration: Duration) -> Seq<char>;

/// Whether the query reads a Defender XDR table (`reads_defender_xdr`).
pub uninterp spec fn reads_xdr(query: Seq<char>) -> bool;

/// The custom details as written: each name and its column, in order.
pub uninterp spec fn detail_entries(details: Option<&IndexMap<String, String>>) -> Seq<
    (Seq<char>, Seq<char>),
>;

/// Graph's severity of an opentide severity.
pub open spec fn severity_of(name: Seq<char>) -> Option<Seq<char>> {
    if name == "Informational"@ {
        Some("informational"@)
    } else if name == "Low"@ {
        Some("low"@)
    } else if name == "Medium"@ {
        Some("medium"@)
    } else if name == "High"@ || name == "Critical"@ {
        Some("high"@)
    } else {
        None
    }
}

/// Microsoft's lookback, in hours, of a rule that runs every `every` hours.
pub open spec fn lookback_hours(every: u64) -> Option<u64> {
    if every == 1 {
        Some(4u64)
    } else if every == 3 {
        Some(12u64)
    } else if every == 12 {
        Some(48u64)
    } else if every == 24 {
        Some(720u64)
    } else {
        None
    }
}

/// The hours of a duration (`Duration::hours`).
pub open spec fn hours_of(duration: Duration) -> Option<u64> {
    match duration {
        Duration::NearRealTime => Some(0u64),
        Duration::Hours(hours) => Some(hours),
        Duration::Days(days) => if days * 24 <= u64::MAX {
            Some((days * 24) as u64)
        } else {
            None
        },
    }
}

/// Microsoft's lookback, in hours, of a rule that runs every `frequency`.
pub open spec fn applied_hours(frequency: Duration) -> Option<u64> {
    match hours_of(frequency) {
        Some(every) => lookback_hours(every),
        None => None,
    }
}

/// The value of `key`, if `json` is an object that has it.
pub open spec fn member(json: Json, key: Seq<char>) -> Option<Json> {
    match json {
        Json::Object(members) => value_of(members@, key),
        _ => None,
    }
}

/// The strings among `items`, in order.
pub open spec fn names_among(items: Seq<Json>) -> Seq<Seq<char>>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        match items.last() {
            Json::Str(name) => names_among(items.drop_last()).push(name@),
            _ => names_among(items.drop_last()),
        }
    }
}

/// The names of a list; nothing for anything else.
pub open spec fn names_in(value: Json) -> Seq<Seq<char>> {
    match value {
        Json::Array(items) => names_among(items@),
        _ => Seq::empty(),
    }
}

/// The texts of `texts`.
pub open spec fn texts_view(texts: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(texts.len(), |i: int| texts[i]@)
}

/// `sent` is the JSON strings of `texts`, in order.
pub open spec fn strings_are(sent: Seq<Json>, texts: Seq<Seq<char>>) -> bool {
    &&& sent.len() == texts.len()
    &&& forall|i: int|
        0 <= i < sent.len() ==> (#[trigger] sent[i] matches Json::Str(text) && text@ == texts[i])
}

/// The item sets `field`: it has it, and not as `null`.
pub open spec fn given(item: Json, field: Seq<char>) -> bool {
    member(item, field) matches Some(value) && !(value is Null)
}

/// One of the first `n` fields that the item sets is sent as `graph`.
pub open spec fn field_named(
    fields: Seq<(&str, &str)>,
    item: Json,
    graph: Seq<char>,
    n: int,
) -> bool {
    exists|f: int| 0 <= f < n && #[trigger] fields[f].1@ == graph && given(item, fields[f].0@)
}

/// No field after `f`, up to `n`, that the item sets is sent as `f`'s property.
pub open spec fn last_field(fields: Seq<(&str, &str)>, item: Json, f: int, n: int) -> bool {
    forall|later: int|
        f < later < n && given(item, fields[later].0@) ==> #[trigger] fields[later].1@
            != fields[f].1@
}

/// `sent` is what the item's `field` is sent as: a list of device group names
/// as its names, anything else as it is.
pub open spec fn carries(sent: Option<Json>, field: Seq<char>, value: Json) -> bool {
    if field == "device_groups"@ {
        sent matches Some(Json::Array(names)) && strings_are(names@, names_in(value))
    } else {
        sent == Some(value)
    }
}

/// `sent` holds the item's first `n` fields, each under its Graph property,
/// and nothing else.
pub open spec fn object_of_first(
    sent: Seq<(String, Json)>,
    fields: Seq<(&str, &str)>,
    item: Json,
    n: int,
) -> bool {
    &&& forall|key: Seq<char>|
        #[trigger] value_of(sent, key) is Some <==> field_named(fields, item, key, n)
    &&& forall|f: int|
        0 <= f < n && given(item, fields[f].0@) && #[trigger] last_field(fields, item, f, n)
            ==> carries(value_of(sent, fields[f].1@), fields[f].0@, member(item, fields[f].0@)->Some_0)
}

/// `sent` is the Graph object of `item`.
pub open spec fn object_of_item(
    sent: Seq<(String, Json)>,
    fields: Seq<(&str, &str)>,
    item: Json,
) -> bool {
    object_of_first(sent, fields, item, fields.len() as int)
}

/// `sent` is the Graph objects of `items`, one each, in order.
pub open spec fn mapped_as(sent: Seq<Json>, fields: Seq<(&str, &str)>, items: Seq<Json>) -> bool {
    &&& sent.len() == items.len()
    &&& forall|n: int|
        0 <= n < sent.len() ==> (#[trigger] sent[n] matches Json::Object(object) && object_of_item(
            object@,
            fields,
            items[n],
        ))
}

/// The list the block writes under `key.kind`, when it is not empty.
pub open spec fn items_of(written: Json, key: Seq<char>, kind: Seq<char>) -> Option<Seq<Json>> {
    match member(written, key) {
        Some(section) => match member(section, kind) {
            Some(Json::Array(items)) if items@.len() > 0 => Some(items@),
            _ => None,
        },
        None => None,
    }
}

/// The block sets one of the first `n` kinds of the table.
pub open spec fn any_set(written: Json, key: Seq<char>, table: Seq<Kind>, n: int) -> bool {
    exists|i: int| 0 <= i < n && items_of(written, key, #[trigger] table[i].key@) is Some
}

/// Row `i` of the table is sent: the block sets its kind, or this is an update.
pub open spec fn row_sent(
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
    i: int,
) -> bool {
    update || items_of(written, key, table[i].key@) is Some
}

/// One of the first `n` rows sent is under `graph`.
pub open spec fn row_named(
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
    graph: Seq<char>,
    n: int,
) -> bool {
    exists|i: int|
        0 <= i < n && #[trigger] table[i].graph@ == graph && row_sent(written, key, table, update, i)
}

/// No row after `i`, up to `n`, that is sent has `i`'s Graph name.
pub open spec fn last_row(
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
    i: int,
    n: int,
) -> bool {
    forall|later: int|
        i < later < n && row_sent(written, key, table, update, later) ==> #[trigger] table[later].graph@
            != table[i].graph@
}

/// What is sent under a row's Graph name: the block's list, mapped, or `[]`.
pub open spec fn row_carries(
    sent: Option<Json>,
    fields: Seq<(&str, &str)>,
    items: Option<Seq<Json>>,
) -> bool {
    sent matches Some(Json::Array(list)) && match items {
        Some(items) => mapped_as(list@, fields, items),
        None => list@.len() == 0,
    }
}

/// `sent` holds the first `n` rows of the table and nothing else.
pub open spec fn kinds_first(
    sent: Seq<(String, Json)>,
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
    n: int,
) -> bool {
    &&& forall|graph: Seq<char>|
        #[trigger] value_of(sent, graph) is Some <==> row_named(written, key, table, update, graph, n)
    &&& forall|i: int|
        0 <= i < n && row_sent(written, key, table, update, i) && #[trigger] last_row(
            written,
            key,
            table,
            update,
            i,
            n,
        ) ==> row_carries(
            value_of(sent, table[i].graph@),
            table[i].fields@,
            items_of(written, key, table[i].key@),
        )
}

/// `sent` is the block's kinds under `key`, by `table`.
pub open spec fn kinds_sent(
    sent: Seq<(String, Json)>,
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
) -> bool {
    kinds_first(sent, written, key, table, update, table.len() as int)
}

/// The member `graph` of `members` is the block's kinds under `key`.
pub open spec fn section_sent(
    members: Seq<(String, Json)>,
    graph: Seq<char>,
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
) -> bool {
    &&& value_of(members, graph) is Some == (update || any_set(written, key, table, table.len() as int))
    &&& value_of(members, graph) is Some ==> (members_at(members, graph) matches Some(sent)
        && kinds_sent(sent, written, key, table, update))
}

/// `sent` is the Graph object of one technique and its sub-techniques.
pub open spec fn technique_sent(sent: Json, held: (String, Vec<String>)) -> bool {
    sent matches Json::Object(object) && {
        &&& text_at(object@, "technique"@) == Some(held.0@)
        &&& value_of(object@, "subTechniques"@) is Some == (held.1@.len() > 0)
        &&& held.1@.len() > 0 ==> (value_of(object@, "subTechniques"@) matches Some(Json::Array(subs))
            && strings_are(subs@, texts_view(held.1@)))
        &&& only(object@, set!["technique"@, "subTechniques"@])
    }
}

/// `sent` is the Graph object of one tactic and its techniques.
pub open spec fn tactic_sent(sent: Json, held: (&str, Vec<(String, Vec<String>)>)) -> bool {
    sent matches Json::Object(object) && {
        &&& text_at(object@, "tactic"@) == Some(held.0@)
        &&& value_of(object@, "techniques"@) matches Some(Json::Array(list)) && list@.len()
            == held.1@.len() && forall|i: int|
            0 <= i < list@.len() ==> technique_sent(#[trigger] list@[i], held.1@[i])
        &&& only(object@, set!["tactic"@, "techniques"@])
    }
}

/// `sent` holds each custom detail, and nothing else.
pub open spec fn details_sent(sent: Seq<(String, Json)>, held: Seq<(Seq<char>, Seq<char>)>) -> bool {
    &&& sent.len() == held.len()
    &&& forall|i: int|
        0 <= i < sent.len() ==> (#[trigger] sent[i]).0@ == held[i].0 && (sent[i].1 matches Json::Str(
            column,
        ) && column@ == held[i].1)
}

/// The alert behind the reference.
pub open spec fn held(alert: Option<&DefenderAlert>) -> Option<DefenderAlert> {
    match alert {
        Some(alert) => Some(*alert),
        None => None,
    }
}

/// The alert's title, description, severity and recommendation, when set.
pub open spec fn title_set(alert: Option<DefenderAlert>) -> Option<Seq<char>> {
    match alert {
        Some(alert) => text_set(alert.title),
        None => None,
    }
}

pub open spec fn description_set(alert: Option<DefenderAlert>) -> Option<Seq<char>> {
    match alert {
        Some(alert) => text_set(alert.description),
        None => None,
    }
}

pub open spec fn recommendation_set(alert: Option<DefenderAlert>) -> Option<Seq<char>> {
    match alert {
        Some(alert) => text_set(alert.recommendation),
        None => None,
    }
}

/// The severity the rule is filed with: the alert's, else the rule's, else
/// `Medium`.
pub open spec fn named_severity(alert: Option<DefenderAlert>, rule: Option<&str>) -> Seq<char> {
    let own = match alert {
        Some(alert) => text_set(alert.severity),
        None => None,
    };
    match own {
        Some(named) => named,
        None => match rule {
            Some(named) => named@,
            None => "Medium"@,
        },
    }
}

/// The custom details the alert writes.
pub open spec fn details_of(alert: Option<DefenderAlert>) -> Seq<(Seq<char>, Seq<char>)> {
    match alert {
        Some(alert) => detail_entries(
            match alert.custom_details {
                Some(details) => Some(&details),
                None => None,
            },
        ),
        None => Seq::empty(),
    }
}

/// The Graph `eventGroupingKind` of the alert.
pub open spec fn grouping_sent(alert: Option<DefenderAlert>) -> Seq<char> {
    match alert {
        Some(alert) => match alert.grouping {
            Some(DefenderGrouping::SingleAlert) => "singleAlert"@,
            _ => "alertPerEvent"@,
        },
        None => "alertPerEvent"@,
    }
}

/// `template` is the alert template of the block.
spec fn templates(
    template: Seq<(String, Json)>,
    alert: Option<DefenderAlert>,
    written: Json,
    facts: Facts<'_>,
    tactics: Option<Json>,
    update: bool,
) -> bool {
    &&& text_at(template, "title"@) == Some(
        match title_set(alert) {
            Some(title) => title,
            None => facts.name@,
        },
    )
    &&& text_at(template, "description"@) == Some(
        match description_set(alert) {
            Some(description) => description,
            None => facts.description@,
        },
    )
    &&& text_at(template, "severity"@) == severity_of(named_severity(alert, facts.severity))
    &&& severity_of(named_severity(alert, facts.severity)) is Some
    &&& text_at(template, "recommendedActions"@) == match recommendation_set(alert) {
        Some(text) => Some(text),
        None => if update {
            Some(Seq::<char>::empty())
        } else {
            None
        },
    }
    &&& value_of(template, "recommendedActions"@) is Some == (recommendation_set(alert) is Some
        || update)
    &&& value_of(template, "tactics"@) == tactics
    &&& section_sent(template, "entityMappings"@, written, "entities"@, entity_table(), update)
    &&& value_of(template, "customDetails"@) is Some == (update || details_of(alert).len() > 0)
    &&& value_of(template, "customDetails"@) is Some ==> (members_at(template, "customDetails"@)
        matches Some(sent) && details_sent(sent, details_of(alert)))
    &&& text_at(template, "eventGroupingKind"@) == Some(grouping_sent(alert))
    &&& only(
        template,
        set![
            "title"@,
            "description"@,
            "severity"@,
            "recommendedActions"@,
            "tactics"@,
            "entityMappings"@,
            "customDetails"@,
            "eventGroupingKind"@,
        ],
    )
}

/// The block's schedule is one Graph takes.
pub open spec fn timed(schedule: DefenderSchedule) -> bool {
    &&& duration_of(encode_utf8(schedule.frequency@)) is Some
    &&& match text_set(schedule.lookback) {
        Some(_) => duration_of(encode_utf8(schedule.lookback->Some_0@)) is Some,
        None => true,
    }
}

/// The lookback sent: the block's, else on an update Microsoft's for the
/// frequency of a query that reads Defender XDR data.
pub open spec fn lookback_sent(
    schedule: DefenderSchedule,
    query: Seq<char>,
    update: bool,
) -> Option<Seq<char>> {
    match text_set(schedule.lookback) {
        Some(_) => Some(iso_of(duration_of(encode_utf8(schedule.lookback->Some_0@))->Some_0)),
        None => if update && reads_xdr(query) {
            match applied_hours(duration_of(encode_utf8(schedule.frequency@))->Some_0) {
                Some(hours) => Some(iso_of(Duration::Hours(hours))),
                None => None,
            }
        } else {
            None
        },
    }
}

/// `sent` is the schedule of the block.
pub open spec fn scheduled(
    sent: Seq<(String, Json)>,
    schedule: DefenderSchedule,
    query: Seq<char>,
    update: bool,
) -> bool {
    &&& text_at(sent, "frequency"@) == Some(
        iso_of(duration_of(encode_utf8(schedule.frequency@))->Some_0),
    )
    &&& text_at(sent, "lookback"@) == lookback_sent(schedule, query, update)
    &&& value_of(sent, "lookback"@) is Some == lookback_sent(schedule, query, update) is Some
    &&& only(sent, set!["frequency"@, "lookback"@])
}

/// The device groups the block names.
pub open spec fn groups_of(scope: Option<DefenderScope>) -> Seq<Seq<char>> {
    match scope {
        Some(scope) => texts_view(scope.device_groups@),
        None => Seq::empty(),
    }
}

/// `detection` is the `detectionAction` of the block.
spec fn detects(
    detection: Seq<(String, Json)>,
    block: MicrosoftDefenderConfig,
    written: Json,
    facts: Facts<'_>,
    tactics: Option<Json>,
    update: bool,
) -> bool {
    let groups = groups_of(block.scope);
    &&& members_at(detection, "alertTemplate"@) matches Some(template) && templates(
        template,
        block.alert,
        written,
        facts,
        tactics,
        update,
    )
    &&& section_sent(detection, "automatedActions"@, written, "actions"@, action_table(), update)
    &&& value_of(detection, "organizationalScope"@) is Some == (update || groups.len() > 0)
    &&& value_of(detection, "organizationalScope"@) is Some ==> (members_at(
        detection,
        "organizationalScope"@,
    ) matches Some(scope) && (value_of(scope, "deviceGroups"@) matches Some(Json::Array(list))
        && strings_are(list@, groups)) && only(scope, set!["deviceGroups"@]))
    &&& members_at(detection, "incidentConfiguration"@) matches Some(correlation) && value_of(
        correlation,
        "isExcludedFromIncidentCorrelation"@,
    ) == Some(
        Json::Bool(
            match block.incident {
                Some(incident) => incident.exclude_from_correlation,
                None => false,
            },
        ),
    ) && only(correlation, set!["isExcludedFromIncidentCorrelation"@])
    &&& only(
        detection,
        set![
            "alertTemplate"@,
            "automatedActions"@,
            "organizationalScope"@,
            "incidentConfiguration"@,
        ],
    )
}

/// Defender takes the block: its severity and its schedule are ones it has.
spec fn takes(block: MicrosoftDefenderConfig, facts: Facts<'_>) -> bool {
    &&& severity_of(named_severity(block.alert, facts.severity)) is Some
    &&& timed(block.schedule)
}

/// `body` is the request of `block`: each value under its key, and nothing else.
spec fn requests(
    body: Seq<(String, Json)>,
    block: MicrosoftDefenderConfig,
    written: Json,
    facts: Facts<'_>,
    tactics: Option<Json>,
    update: bool,
) -> bool {
    &&& takes(block, facts)
    &&& text_at(body, "displayName"@) == Some(
        if block.name@.len() == 0 {
            facts.name@
        } else {
            block.name@
        },
    )
    &&& text_at(body, "description"@) == Some(facts.description@)
    &&& text_at(body, "status"@) == Some(
        if facts.strategy is Disablement {
            "disabled"@
        } else {
            "enabled"@
        },
    )
    &&& members_at(body, "queryCondition"@) matches Some(condition) && text_at(
        condition,
        "queryText"@,
    ) == Some(facts.query@) && only(condition, set!["queryText"@])
    &&& members_at(body, "schedule"@) matches Some(timing) && scheduled(
        timing,
        block.schedule,
        block.query@,
        update,
    )
    &&& members_at(body, "detectionAction"@) matches Some(detection) && detects(
        detection,
        block,
        written,
        facts,
        tactics,
        update,
    )
    &&& only(
        body,
        set![
            "displayName"@,
            "description"@,
            "status"@,
            "queryCondition"@,
            "schedule"@,
            "detectionAction"@,
        ],
    )
}

/// `sent` is `body` with the rule's `id`.
pub open spec fn creates(body: Json, id: Seq<char>, sent: Seq<(String, Json)>) -> bool {
    &&& forall|key: Seq<char>|
        #![trigger value_of(sent, key)]
        member(body, key) is Some ==> value_of(sent, key) == member(body, key)
    &&& member(body, "id"@) is None ==> text_at(sent, "id"@) == Some(id)
    &&& forall|key: Seq<char>|
        #[trigger] value_of(sent, key) is Some ==> member(body, key) is Some || key == "id"@
}

/// Putting the field at `at` keeps the fields before it.
proof fn lemma_field_put(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    fields: Seq<(&str, &str)>,
    item: Json,
    at: int,
)
    requires
        0 <= at < fields.len(),
        object_of_first(before, fields, item, at),
        given(item, fields[at].0@),
        same_but(before, after, fields[at].1@),
        carries(value_of(after, fields[at].1@), fields[at].0@, member(item, fields[at].0@)->Some_0),
    ensures
        object_of_first(after, fields, item, at + 1),
{
    let graph = fields[at].1@;
    assert(value_of(after, graph) is Some);
    assert forall|key: Seq<char>|
        #[trigger] value_of(after, key) is Some <==> field_named(fields, item, key, at + 1) by {
        if key == graph {
            assert(fields[at].1@ == key);
        } else {
            assert(value_of(after, key) == value_of(before, key));
            if field_named(fields, item, key, at + 1) {
                let f = choose|f: int|
                    0 <= f < at + 1 && #[trigger] fields[f].1@ == key && given(item, fields[f].0@);
                assert(f < at);
                assert(field_named(fields, item, key, at));
            }
            if field_named(fields, item, key, at) {
                let f = choose|f: int|
                    0 <= f < at && #[trigger] fields[f].1@ == key && given(item, fields[f].0@);
                assert(0 <= f < at + 1);
            }
        }
    }
    assert forall|f: int|
        0 <= f < at + 1 && given(item, fields[f].0@) && #[trigger] last_field(
            fields,
            item,
            f,
            at + 1,
        ) implies carries(
        value_of(after, fields[f].1@),
        fields[f].0@,
        member(item, fields[f].0@)->Some_0,
    ) by {
        if f < at {
            assert(fields[at].1@ != fields[f].1@);
            assert(value_of(after, fields[f].1@) == value_of(before, fields[f].1@));
            assert(last_field(fields, item, f, at));
        }
    }
}

/// A field the item does not set adds nothing; one it sets was put.
proof fn lemma_field_step(sent: Seq<(String, Json)>, fields: Seq<(&str, &str)>, item: Json, at: int)
    requires
        0 <= at < fields.len(),
        object_of_first(sent, fields, item, at) || object_of_first(sent, fields, item, at + 1),
        given(item, fields[at].0@) ==> object_of_first(sent, fields, item, at + 1),
    ensures
        object_of_first(sent, fields, item, at + 1),
{
    if !given(item, fields[at].0@) && object_of_first(sent, fields, item, at) {
        assert forall|key: Seq<char>|
            #[trigger] value_of(sent, key) is Some <==> field_named(fields, item, key, at + 1) by {
            if field_named(fields, item, key, at + 1) {
                let f = choose|f: int|
                    0 <= f < at + 1 && #[trigger] fields[f].1@ == key && given(item, fields[f].0@);
                assert(f < at);
                assert(field_named(fields, item, key, at));
            }
            if field_named(fields, item, key, at) {
                let f = choose|f: int|
                    0 <= f < at && #[trigger] fields[f].1@ == key && given(item, fields[f].0@);
                assert(0 <= f < at + 1);
            }
        }
        assert forall|f: int|
            0 <= f < at + 1 && given(item, fields[f].0@) && #[trigger] last_field(
                fields,
                item,
                f,
                at + 1,
            ) implies carries(
            value_of(sent, fields[f].1@),
            fields[f].0@,
            member(item, fields[f].0@)->Some_0,
        ) by {
            assert(f < at);
            assert(last_field(fields, item, f, at));
        }
    }
}

/// Putting the row at `at` keeps the rows before it.
proof fn lemma_kind_put(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
    at: int,
)
    requires
        0 <= at < table.len(),
        kinds_first(before, written, key, table, update, at),
        row_sent(written, key, table, update, at),
        same_but(before, after, table[at].graph@),
        row_carries(
            value_of(after, table[at].graph@),
            table[at].fields@,
            items_of(written, key, table[at].key@),
        ),
    ensures
        kinds_first(after, written, key, table, update, at + 1),
{
    let name = table[at].graph@;
    assert(value_of(after, name) is Some);
    assert forall|graph: Seq<char>|
        #[trigger] value_of(after, graph) is Some <==> row_named(
            written,
            key,
            table,
            update,
            graph,
            at + 1,
        ) by {
        if graph == name {
            assert(table[at].graph@ == graph);
        } else {
            assert(value_of(after, graph) == value_of(before, graph));
            if row_named(written, key, table, update, graph, at + 1) {
                let i = choose|i: int|
                    0 <= i < at + 1 && #[trigger] table[i].graph@ == graph && row_sent(
                        written,
                        key,
                        table,
                        update,
                        i,
                    );
                assert(i < at);
                assert(row_named(written, key, table, update, graph, at));
            }
            if row_named(written, key, table, update, graph, at) {
                let i = choose|i: int|
                    0 <= i < at && #[trigger] table[i].graph@ == graph && row_sent(
                        written,
                        key,
                        table,
                        update,
                        i,
                    );
                assert(0 <= i < at + 1);
            }
        }
    }
    assert forall|i: int|
        0 <= i < at + 1 && row_sent(written, key, table, update, i) && #[trigger] last_row(
            written,
            key,
            table,
            update,
            i,
            at + 1,
        ) implies row_carries(
        value_of(after, table[i].graph@),
        table[i].fields@,
        items_of(written, key, table[i].key@),
    ) by {
        if i < at {
            assert(table[at].graph@ != table[i].graph@);
            assert(value_of(after, table[i].graph@) == value_of(before, table[i].graph@));
            assert(last_row(written, key, table, update, i, at));
        }
    }
}

/// A row that is not sent adds nothing; one that is was put.
proof fn lemma_kind_step(
    sent: Seq<(String, Json)>,
    written: Json,
    key: Seq<char>,
    table: Seq<Kind>,
    update: bool,
    at: int,
)
    requires
        0 <= at < table.len(),
        kinds_first(sent, written, key, table, update, at) || kinds_first(
            sent,
            written,
            key,
            table,
            update,
            at + 1,
        ),
        row_sent(written, key, table, update, at) ==> kinds_first(
            sent,
            written,
            key,
            table,
            update,
            at + 1,
        ),
    ensures
        kinds_first(sent, written, key, table, update, at + 1),
        any_set(written, key, table, at + 1) == (any_set(written, key, table, at) || items_of(
            written,
            key,
            table[at].key@,
        ) is Some),
{
    if any_set(written, key, table, at + 1) {
        let i = choose|i: int|
            0 <= i < at + 1 && items_of(written, key, #[trigger] table[i].key@) is Some;
        if i < at {
            assert(any_set(written, key, table, at));
        }
    }
    if any_set(written, key, table, at) {
        let i = choose|i: int|
            0 <= i < at && items_of(written, key, #[trigger] table[i].key@) is Some;
        assert(0 <= i < at + 1);
    }
    if !row_sent(written, key, table, update, at) && kinds_first(
        sent,
        written,
        key,
        table,
        update,
        at,
    ) {
        assert forall|graph: Seq<char>|
            #[trigger] value_of(sent, graph) is Some <==> row_named(
                written,
                key,
                table,
                update,
                graph,
                at + 1,
            ) by {
            if row_named(written, key, table, update, graph, at + 1) {
                let i = choose|i: int|
                    0 <= i < at + 1 && #[trigger] table[i].graph@ == graph && row_sent(
                        written,
                        key,
                        table,
                        update,
                        i,
                    );
                assert(i < at);
                assert(row_named(written, key, table, update, graph, at));
            }
            if row_named(written, key, table, update, graph, at) {
                let i = choose|i: int|
                    0 <= i < at && #[trigger] table[i].graph@ == graph && row_sent(
                        written,
                        key,
                        table,
                        update,
                        i,
                    );
                assert(0 <= i < at + 1);
            }
        }
        assert forall|i: int|
            0 <= i < at + 1 && row_sent(written, key, table, update, i) && #[trigger] last_row(
                written,
                key,
                table,
                update,
                i,
                at + 1,
            ) implies row_carries(
            value_of(sent, table[i].graph@),
            table[i].fields@,
            items_of(written, key, table[i].key@),
        ) by {
            assert(i < at);
            assert(last_row(written, key, table, update, i, at));
        }
    }
}

/// `t` in ASCII lower case, as `str::to_ascii_lowercase` writes it.
pub open spec fn lower(t: Seq<char>) -> Seq<char> {
    t.map_values(|c: char| to_ascii_lowercase(c))
}

/// The tail of the rule id of `bare` ([`rule_id_tail`]): `bare` read as a
/// uuid, in canonical form; else its lower case read so (`URN:UUID:<u>`);
/// else the lower case itself.
pub open spec fn tail_of(bare: Seq<char>) -> Seq<char> {
    match canonical_of(bare) {
        Some(c) => c,
        None => match canonical_of(lower(bare)) {
            Some(c) => c,
            None => lower(bare),
        },
    }
}

/// ASCII lower case changes a lower-case text in nothing.
proof fn lemma_lower_idempotent(t: Seq<char>)
    ensures
        lower(lower(t)) == lower(t),
{
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] lower(lower(t))[i] == lower(t)[i] by {
        let c = t[i];
        if is_ascii_uppercase(c) {
            assert(!is_ascii_uppercase(((c as u32) + 32) as char));
        }
    }
    assert(lower(lower(t)) =~= lower(t));
}

/// A uuid in its canonical form holds no upper-case letter: ASCII lower
/// case changes it in nothing.
proof fn lemma_canonical_is_lower(t: Seq<char>)
    requires
        canonical_of(t) == Some(t),
    ensures
        lower(t) == t,
{
    lemma_canonical_iff(t);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] lower(t)[i] == t[i] by {
        if !hyphen_at(i) {
            assert(hex_value(t[i]) is Some);
        }
    }
    assert(lower(t) =~= t);
}

} // verus!

/// [`put`] of every member of `members`, in order.
// unproved(library): `IndexMap` iteration
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        forall|key: Seq<char>| #![trigger value_of(final(body)@, key)]
            value_of(final(body)@, key) == match value_of(members@, key) {
                Some(value) => Some(value),
                None => value_of(old(body)@, key),
            },
)]
fn put_all(body: &mut Object, members: &Object) {
    for (key, value) in members {
        put(body, key, value.clone());
    }
}

/// The create body: `id` first, then `body`, which is [`create_shape`]'s: a
/// create has nothing to reset, so it leaves unset keys out (#1891).
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Json::Object(sent) && creates(*body, id@, sent@),
)]
pub fn create_body(id: &str, body: &Json) -> Json {
    let mut out = Object::new();
    put_text(&mut out, "id", id);
    if let Json::Object(fields) = body {
        put_all(&mut out, fields);
    }
    Json::Object(out)
}

/// `{base}/{id}`, for a Defender rule id ([`rule_id_of`]).
pub fn rule_url(id: &str) -> String {
    format!("{ENDPOINT}/{id}")
}

/// The first call a deploy of `rule` to `tenant` makes (microsoft-defender-1.0,
/// Deploy): `PATCH {base}/{id}` with the body for an active or DISABLEMENT
/// status, `DELETE {base}/{id}` for a DELETION, none for an INERT one, `id`
/// being the rule's [`rule_id`]. The body is the one the deploy sends
/// ([`crate::compiler::MicrosoftDefender`]). The `POST` a `404` leads to is
/// not shown: a dry run reaches no tenant.
pub fn compile(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Result<Vec<Write>, CompileError> {
    use crate::compiler::{Compiler, MicrosoftDefender};
    let block = block(rule)?;
    let status = deploy::status(block).unwrap_or_default();
    let id = rule_id(rule);
    Ok(match deploy::strategy(cx, DISPLAY, &status)? {
        StatusStrategy::Inert => Vec::new(),
        StatusStrategy::Deletion => vec![Write::new("DELETE", rule_url(&id), Json::Null)],
        _ => {
            let compiled = MicrosoftDefender::compile(cx, rule, tenant)?;
            vec![Write::new(
                "PATCH",
                rule_url(&id),
                MicrosoftDefender::body(&compiled),
            )]
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rule::canonical_uuid;

    /// `tactics` files a sub-technique under the parent `technique::parent`
    /// reads, exactly as `split_once('.')` did (#2656).
    #[test]
    fn the_parent_is_the_shared_reading() {
        for id in [
            "T1059",
            "T1059.001",
            "",
            ".",
            ".001",
            "T1059.",
            "T1.2.3",
            "é.é",
        ] {
            let (parent, sub) = match id.split_once('.') {
                Some((parent, _)) => (parent.to_owned(), Some(id.to_owned())),
                None => (id.to_owned(), None),
            };
            assert_eq!(technique::parent(id), parent, "{id:?}");
            assert_eq!(
                technique::is_sub_technique(id).then(|| id.to_owned()),
                sub,
                "{id:?}"
            );
        }
    }

    /// A create sends only the kinds with items: a kind set to `[]` is as
    /// good as unset; an update sends it, empty, to clear it (#1891).
    #[test]
    fn an_empty_kind_is_left_out_of_a_create_and_cleared_by_an_update() {
        let kind = &ENTITY_KINDS[0];
        let mut section = Object::new();
        section.insert(kind.key.into(), Json::Array(Vec::new()));
        let mut block = Object::new();
        block.insert("entities".into(), Json::Object(section));
        let block = Json::Object(block);
        assert_eq!(kinds_of(&block, "entities", &ENTITY_KINDS, false), None);
        let updated = kinds_of(&block, "entities", &ENTITY_KINDS, true).unwrap();
        assert_eq!(updated.get(kind.graph), Some(&Json::Array(Vec::new())));
    }

    #[test]
    fn critical_is_high() {
        assert_eq!(severity("Critical").unwrap(), "high");
        assert_eq!(severity("Informational").unwrap(), "informational");
        assert!(severity("Severe").is_err());
    }

    #[test]
    fn every_severity_the_model_accepts_compiles() {
        for name in opentide_schema::objects::platform::SEVERITIES {
            assert!(severity(name).is_ok(), "{name}");
            assert!(severity(&name.to_lowercase()).is_err(), "{name}");
        }
    }

    #[test]
    fn stages_rank_in_graphs_order_and_fold_defense_evasion() {
        assert_eq!(tactic_rank("Initial Access"), Some(2));
        assert_eq!(tactic_rank("stealth"), tactic_rank("Defense Impairment"));
        assert_eq!(tactic_rank("Defense Evasion"), tactic_rank("Stealth"));
        assert_eq!(TACTICS[tactic_rank("Stealth").unwrap()].1, "DefenseEvasion");
        assert_eq!(
            tactic_rank("Command and Control").map(|r| TACTICS[r].1),
            Some("CommandAndControl")
        );
        assert_eq!(tactic_rank("Inhibit Response Function"), None);
    }

    #[test]
    fn the_rule_id_starts_with_a_letter_whatever_the_uuid() {
        // #1886: Graph refuses an id that begins with a digit.
        for (uuid, id) in [
            (
                "8F3C4A7E-0000-4000-8000-000000000001",
                "opentide-8f3c4a7e-0000-4000-8000-000000000001",
            ),
            (
                " ff19aaaa-0000-4000-8000-000000000001 ",
                "opentide-ff19aaaa-0000-4000-8000-000000000001",
            ),
            (
                "{2594bf5e000040008000000000000001}",
                "opentide-2594bf5e-0000-4000-8000-000000000001",
            ),
            // An id already given names the same rule.
            (
                "OPENTIDE-2594BF5E-0000-4000-8000-000000000001",
                "opentide-2594bf5e-0000-4000-8000-000000000001",
            ),
        ] {
            assert_eq!(rule_id_of(uuid), id, "{uuid}");
            assert!(id.len() <= 100);
            assert_eq!(
                uuid_of_rule_id(id).as_deref(),
                id.strip_prefix(RULE_ID_PREFIX)
            );
        }
    }

    #[test]
    fn only_the_id_deploy_gives_a_rule_names_its_uuid() {
        // #1886: any other form of the id is not the rule deploy addresses.
        for id in [
            "8f3c4a7e-0000-4000-8000-000000000001",
            "OPENTIDE-8F3C4A7E-0000-4000-8000-000000000001",
            "opentide-8F3C4A7E-0000-4000-8000-000000000001",
            "Opentide-8f3c4a7e-0000-4000-8000-000000000001",
            "opentide-{8f3c4a7e-0000-4000-8000-000000000001}",
            "opentide-8f3c4a7e000040008000000000000001",
            " opentide-8f3c4a7e-0000-4000-8000-000000000001",
            "opentide-8f3c4a7e-0000-4000-8000-000000000001 ",
            "opentide-7506",
            "opentide-",
            "7506",
        ] {
            assert_eq!(uuid_of_rule_id(id), None, "{id}");
        }
        assert_eq!(
            uuid_of_rule_id("opentide-8f3c4a7e-0000-4000-8000-000000000001").as_deref(),
            Some("8f3c4a7e-0000-4000-8000-000000000001")
        );
    }

    #[test]
    fn the_create_body_puts_the_id_first() {
        let mut body = Object::new();
        body.insert("displayName".into(), "x".into());
        assert_eq!(
            create_body("00000000-0000-4000-8000-000000000001", &Json::Object(body)).to_compact(),
            r#"{"id":"00000000-0000-4000-8000-000000000001","displayName":"x"}"#
        );
    }

    #[test]
    fn a_multi_byte_character_where_the_prefix_would_end_is_no_prefix() {
        // #1946: the prefix is split off only on a char boundary.
        for id in ["opentid😀x", "opentidé", "😀", "é-8f3c4a7e"] {
            assert_eq!(
                rule_id_of(id),
                format!(
                    "{RULE_ID_PREFIX}{}",
                    canonical_uuid(id.trim()).to_ascii_lowercase()
                ),
                "{id}"
            );
            assert_eq!(uuid_of_rule_id(id), None, "{id}");
        }
    }

    /// #2941: `rule_id_of` is idempotent for every text, and the id of a
    /// uuid, in any spelling `canonical` reads, names that uuid's canonical
    /// form; the id of a text that is no uuid names none.
    #[test]
    fn a_rule_id_is_its_own_rule_id_and_names_its_uuid() {
        let canonical = "2594bf5e-0000-4000-8000-000000000001";
        for uuid in [
            canonical,
            "2594BF5E-0000-4000-8000-000000000001",
            "{2594bf5e-0000-4000-8000-000000000001}",
            "urn:uuid:2594bf5e-0000-4000-8000-000000000001",
            "2594bf5e000040008000000000000001",
            " 2594bf5e-0000-4000-8000-000000000001\n",
            "opentide-2594bf5e-0000-4000-8000-000000000001",
            "OpenTide-{2594BF5E-0000-4000-8000-000000000001}",
            // `canonical` reads `urn:` and `uuid:` in lower case only: a
            // text that is no uuid as written is read again once lowercased,
            // so each names its uuid the first time, not only once
            // lowercased (#2941).
            "URN:UUID:2594bf5e-0000-4000-8000-000000000001",
            "UUID:2594bf5e-0000-4000-8000-000000000001",
            "Urn:2594bf5e-0000-4000-8000-000000000001",
            "opentide-URN:uuid:2594BF5E-0000-4000-8000-000000000001",
        ] {
            let id = rule_id_of(uuid);
            assert_eq!(rule_id_of(&id), id, "{uuid}");
            assert_eq!(uuid_of_rule_id(&id).as_deref(), Some(canonical), "{uuid}");
        }
        // The proved composition, on the bare spellings `canonical` reads.
        assert_eq!(
            uuid_read_back("2594BF5E-0000-4000-8000-000000000001").as_deref(),
            Some(canonical)
        );
        assert_eq!(
            uuid_read_back("{2594bf5e000040008000000000000001}").as_deref(),
            Some(canonical)
        );
        assert_eq!(
            uuid_read_back("URN:UUID:2594BF5E-0000-4000-8000-000000000001").as_deref(),
            Some(canonical)
        );
        assert_eq!(
            uuid_read_back("opentide-2594bf5e-0000-4000-8000-000000000001"),
            None
        );
        assert_eq!(uuid_read_back("7506"), None);
        for text in [
            "",
            "7506",
            "not a uuid",
            " Opentide-X ",
            "opentide-opentide-a",
            "é",
        ] {
            let id = rule_id_of(text);
            assert_eq!(rule_id_of(&id), id, "{text:?}");
            assert_eq!(uuid_of_rule_id(&id), None, "{text:?}");
        }
    }
}
