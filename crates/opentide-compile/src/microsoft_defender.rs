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

use opentide_schema::objects::platform::microsoft_defender::{
    ACTIONS, DEVICE_GROUPS, DefenderAlert, DefenderGrouping, Duration, ENTITY_KINDS, Kind,
    MicrosoftDefenderConfig, PLATFORM,
    required_columns::{DEFENDER_XDR_LOOKBACKS, reads_defender_xdr},
};
use opentide_schema::vocab::technique;

use crate::Context;
use crate::attack;
use crate::deploy::{self, Write, strings};
use crate::json::{Json, Object};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};
#[cfg(verus_keep_ghost)]
use opentide_core::ids::{
    canonical_of, hyphen_at, lemma_canonical_idempotent, lemma_canonical_iff,
};
#[cfg(verus_keep_ghost)]
use opentide_core::yara::hex_value;
use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::{is_ascii_uppercase, to_ascii_lowercase};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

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
fn severity(name: &str) -> Result<&'static str, CompileError> {
    Ok(match name {
        "Informational" => "informational",
        "Low" => "low",
        "Medium" => "medium",
        "High" | "Critical" => "high",
        other => return Err(CompileError::failed(DISPLAY, &format!("{other:?}"))),
    })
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
    if tree.is_empty() {
        return (None, warnings);
    }
    let tactics = tree
        .into_iter()
        .map(|(rank, techniques)| {
            let mut tactic = Object::new();
            tactic.insert("tactic".into(), TACTICS[rank].1.into());
            let techniques = techniques
                .into_iter()
                .map(|(parent, subs)| {
                    let mut technique = Object::new();
                    technique.insert("technique".into(), parent.into());
                    if !subs.is_empty() {
                        technique.insert(
                            "subTechniques".into(),
                            Json::Array(subs.into_iter().map(Json::from).collect()),
                        );
                    }
                    Json::Object(technique)
                })
                .collect();
            tactic.insert("techniques".into(), Json::Array(techniques));
            Json::Object(tactic)
        })
        .collect();
    (Some(Json::Array(tactics)), warnings)
}

/// The Graph objects of a list of mappings or targets of `kind`, each field
/// sent as its Graph property in the kind's order, a column name verbatim.
fn mapped(kind: &Kind, items: &[Json]) -> Json {
    Json::Array(
        items
            .iter()
            .map(|item| {
                let mut out = Object::new();
                for (field, graph) in kind.fields {
                    let Some(value) = item.get(field).filter(|value| !value.is_null()) else {
                        continue;
                    };
                    let value = if *field == DEVICE_GROUPS {
                        Json::Array(strings(Some(value)).into_iter().map(Json::from).collect())
                    } else {
                        value.clone()
                    };
                    out.insert((*graph).into(), value);
                }
                Json::Object(out)
            })
            .collect(),
    )
}

/// The block's kinds under `key` (`entities` or `actions`) as Graph objects:
/// for an update, every kind of `table`, the unset ones as `[]`, so
/// a kind removed from the block is cleared on the tenant (#1891).
///
/// With `update` false (a create) only the kinds the block sets, and `None`
/// when it sets none.
fn kinds_of(block: &Json, key: &str, table: &[Kind], update: bool) -> Option<Json> {
    let section = block.get(key);
    let mut out = Object::new();
    for kind in table {
        let items = match section.and_then(|section| section.get(kind.key)) {
            Some(Json::Array(items)) if !items.is_empty() => mapped(kind, items),
            _ if update => Json::Array(Vec::new()),
            _ => continue,
        };
        out.insert(kind.graph.into(), items);
    }
    (update || !out.is_empty()).then_some(Json::Object(out))
}

/// The lookback Defender applies to a rule that runs every `frequency_hours`
/// and reads Defender XDR data (`DEFENDER_XDR_LOOKBACKS`, from Microsoft's
/// custom detection docs), as Graph's ISO 8601 duration; `None` for a
/// frequency the docs name none for.
fn default_lookback(frequency_hours: u64) -> Option<String> {
    DEFENDER_XDR_LOOKBACKS
        .iter()
        .find(|(every, _)| *every == frequency_hours)
        .map(|(_, lookback)| format!("PT{lookback}H"))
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
fn duration(value: &str, field: &str) -> Result<String, CompileError> {
    Duration::parse(value)
        .map(Duration::iso8601)
        .ok_or_else(|| {
            CompileError::failed(
                DISPLAY,
                &format!("schedule.{field} {value:?} is not a duration"),
            )
        })
}

/// The `alertTemplate` of `block`, and the warnings its techniques earned.
fn alert_template(
    cx: &Context<'_>,
    rule: &Rule,
    block: &MicrosoftDefenderConfig,
    written: &Json,
    update: bool,
) -> Result<(Object, Warnings), CompileError> {
    let alert: Option<&DefenderAlert> = block.alert.as_ref();
    let mut template = Object::new();
    template.insert(
        "title".into(),
        alert
            .and_then(|alert| set(alert.title.as_ref()))
            .unwrap_or(&rule.name)
            .into(),
    );
    template.insert(
        "description".into(),
        alert
            .and_then(|alert| set(alert.description.as_ref()))
            .unwrap_or(rule.description())
            .into(),
    );
    let named = alert
        .and_then(|alert| set(alert.severity.as_ref()))
        .or_else(|| {
            rule.response()
                .and_then(|response| response.get("alert_severity"))
                .and_then(Json::as_str)
                .filter(|name| !name.is_empty())
        });
    template.insert(
        "severity".into(),
        severity(named.unwrap_or("Medium"))?.into(),
    );
    // Unset is `""` on an update: one that left it out would keep the
    // recommendation a removed key set, and the tenant would differ from the
    // block on every run. A create has nothing to clear and omits it.
    if let Some(recommendation) = alert.and_then(|alert| set(alert.recommendation.as_ref())) {
        template.insert("recommendedActions".into(), recommendation.into());
    } else if update {
        template.insert("recommendedActions".into(), "".into());
    }
    let own = alert
        .and_then(|alert| alert.techniques.clone())
        .unwrap_or_default();
    let ids = deploy::platform_techniques(cx, DISPLAY, rule, own)?;
    let (tactics, warnings) = tactics(cx, rule, &ids);
    if let Some(tactics) = tactics {
        template.insert("tactics".into(), tactics);
    }
    if let Some(mappings) = kinds_of(written, "entities", &ENTITY_KINDS, update) {
        template.insert("entityMappings".into(), mappings);
    }
    // Unset is `{}` on an update: one that left it out would keep the
    // details a removed key set.
    let details: Object = alert
        .and_then(|alert| alert.custom_details.as_ref())
        .into_iter()
        .flatten()
        .map(|(name, column)| (name.clone(), Json::from(column.as_str())))
        .collect();
    if update || !details.is_empty() {
        template.insert("customDetails".into(), Json::Object(details));
    }
    // Unset is `alert_per_event`, the kind Graph documents as the default:
    // an update that left it out would keep the kind a removed key set.
    let grouping = alert
        .and_then(|alert| alert.grouping)
        .unwrap_or(DefenderGrouping::AlertPerEvent);
    template.insert("eventGroupingKind".into(), grouping.graph().into());
    Ok((template, warnings))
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

fn body_of(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
    update: bool,
) -> Result<(Json, Warnings), CompileError> {
    let (block, written) = block_of(rule)?;
    let mut body = Object::new();
    body.insert(
        "displayName".into(),
        Some(block.name.as_str())
            .filter(|name| !name.is_empty())
            .unwrap_or(&rule.name)
            .into(),
    );
    body.insert("description".into(), rule.description().into());
    body.insert("status".into(), graph_status(cx, &block.status)?.into());
    let mut condition = Object::new();
    let query = crate::exclusions::compile_block(
        cx,
        rule,
        &block.query,
        PlatformId::MicrosoftDefender,
        tenant,
    )
    .map_err(|findings| crate::exclusions::refused(DISPLAY, "microsoft_defender", &findings))?;
    condition.insert("queryText".into(), query.into());
    body.insert("queryCondition".into(), Json::Object(condition));
    let mut timing = Object::new();
    timing.insert(
        "frequency".into(),
        duration(&block.schedule.frequency, "frequency")?.into(),
    );
    // Unset is the lookback Defender applies to the frequency, but only for
    // a query that reads Defender XDR data and a frequency the docs name one
    // for: a rule on Microsoft Sentinel data sets its own, and sending one
    // would pin what Defender derives. An update that left it out would keep
    // a removed key's.
    if let Some(lookback) = set(block.schedule.lookback.as_ref()) {
        timing.insert("lookback".into(), duration(lookback, "lookback")?.into());
    } else if update
        && reads_defender_xdr(&block.query)
        && let Some(lookback) = Duration::parse(&block.schedule.frequency)
            .and_then(Duration::hours)
            .and_then(default_lookback)
    {
        timing.insert("lookback".into(), lookback.into());
    }
    body.insert("schedule".into(), Json::Object(timing));

    let (template, warnings) = alert_template(cx, rule, &block, written, update)?;
    let mut detection = Object::new();
    detection.insert("alertTemplate".into(), Json::Object(template));
    if let Some(actions) = kinds_of(written, "actions", &ACTIONS, update) {
        detection.insert("automatedActions".into(), actions);
    }
    // Unset is an empty `deviceGroups` on an update, which Graph reads as
    // every device.
    let groups: Vec<Json> = block
        .scope
        .iter()
        .flat_map(|scope| &scope.device_groups)
        .map(|group| Json::from(group.as_str()))
        .collect();
    if update || !groups.is_empty() {
        let mut organizational = Object::new();
        organizational.insert("deviceGroups".into(), Json::Array(groups));
        detection.insert("organizationalScope".into(), Json::Object(organizational));
    }
    // Unset is `false`, Graph's default on create. On update Graph leaves an
    // omitted setting as it is, so a removed `incident` must say `false`.
    let exclude = block
        .incident
        .as_ref()
        .is_some_and(|incident| incident.exclude_from_correlation);
    let mut incident = Object::new();
    incident.insert(
        "isExcludedFromIncidentCorrelation".into(),
        Json::Bool(exclude),
    );
    detection.insert("incidentConfiguration".into(), Json::Object(incident));
    body.insert("detectionAction".into(), Json::Object(detection));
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

/// The create body: `id` first, then `body`, which is [`create_shape`]'s: a
/// create has nothing to reset, so it leaves unset keys out (#1891).
pub fn create_body(id: &str, body: &Json) -> Json {
    let mut out = Object::new();
    out.insert("id".into(), id.into());
    if let Json::Object(fields) = body {
        for (key, value) in fields {
            out.insert(key.clone(), value.clone());
        }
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
