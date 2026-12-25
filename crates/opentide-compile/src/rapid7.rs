//! Rapid7 SIEM (rapid7-1.0, beta): the create body, the requests, the reading
//! of a `RuleResource` and the update events. Built from Rapid7's published
//! sources; no request was ever sent to Rapid7, and opentide does not deploy
//! there yet.
//!
//! Proved with Verus (rapid7-1.0, Verification R5), for every input:
//! [`set_fields`] names exactly the owned fields the body has and the read
//! differs in, each once, in the body's order; [`missing`] is a difference of
//! sets without a repeat. So the events applied to the read give the compiled
//! body, there are none exactly when the two are equal, and each technique is
//! added or removed once (`lemma_fields_reached`, `lemma_techniques_reached`).
//! R1 is `crate::marker`'s, R2 to R4 are the block model's
//! (`opentide_schema::objects::platform::rapid7`). The JSON shapes mirror the
//! spec's tables and are held by its request goldens (rule 5).

use opentide_schema::configuration::types::StatusStrategy;
use opentide_schema::objects::platform::rapid7::{
    PriorityFault, Rapid7Config, Rapid7Priority, Rapid7Threshold, condition, sent_action,
    sent_priority,
};
use vstd::prelude::*;

use crate::Context;
use crate::deploy;
use crate::json::{Json, Object};
use crate::marker::with_marker;
use crate::rule::{CompileCode, CompileError, Rule};
use crate::typed::read_block;
use crate::unique::{contains_text, push_unique};
#[cfg(verus_keep_ghost)]
use crate::unique::{distinct, lemma_contains_push, texts};

/// The platform's key in a rule's `configurations`.
const KEY: &str = "rapid7";
/// The platform's name in messages.
const DISPLAY: &str = "Rapid7 SIEM";

/// A read that opentide cannot compare: nothing is written to the rule.
pub const UNREADABLE: &str = "rapid7_rule_unreadable";

/// The variable an API key is shown as when the tenant names none.
const API_KEY_PLACEHOLDER: &str = "$RAPID7_API_KEY";

/// The regions that have no Log Search host.
const NO_LOG_SEARCH: [&str; 2] = ["aps2", "me1"];

/// The fields of a compiled body that opentide owns and `SET`s, in the body's
/// order. Techniques are added and removed one by one.
pub const OWNED: [&str; 7] = [
    "name",
    "description",
    "rule_action",
    "priority_level",
    "recommendation",
    "match_value",
    "threshold",
];

/// A compiled rule.
#[derive(Debug, Clone, PartialEq)]
pub struct Rapid7Rule {
    /// The create body.
    pub body: Json,
    /// What the rule's status deploys.
    pub strategy: StatusStrategy,
}

/// White space collapsed to single spaces, none at either end.
fn collapsed(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The rule's `techniques`, each once, in order.
fn techniques(rule: &Rule) -> Vec<String> {
    let mut out = Vec::new();
    for technique in rule
        .data
        .get("techniques")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .filter_map(Json::as_str)
    {
        push_unique(&mut out, technique.to_owned());
    }
    out
}

fn texts_json(items: &[String]) -> Json {
    items.to_vec().into()
}

fn invalid(reason: String, field: &str) -> CompileError {
    CompileError::new(
        CompileCode::InvalidValue,
        reason,
        Some(crate::typed::REFUSED_HINT),
    )
    .at(&["configurations", KEY, field])
}

fn threshold_json(threshold: &Rapid7Threshold) -> Result<Json, CompileError> {
    let count = |value: Option<i64>| {
        value
            .map(|value| {
                u64::try_from(value).map_err(|_| {
                    invalid(format!("threshold counts from 1, not {value}"), "threshold")
                })
            })
            .transpose()
    };
    let mut out = Object::new();
    out.insert(
        "condition".into(),
        condition(count(threshold.min)?, count(threshold.max)?).into(),
    );
    out.insert("timespan".into(), threshold.within.clone().into());
    out.insert(
        "group_by".into(),
        texts_json(threshold.group_by.as_deref().unwrap_or_default()),
    );
    out.insert(
        "count_by".into(),
        texts_json(threshold.count_by.as_deref().unwrap_or_default()),
    );
    Ok(Json::Object(out))
}

/// The create body of `rule` (rapid7-1.0, "Compiled body"), its keys in the
/// spec's order, those with no value left out.
///
/// # Errors
///
/// The block is not the model's, the status is none of the configuration's, the
/// rule's uuid is no UUID, or the priority is one Rapid7 refuses.
pub fn compile(cx: &Context<'_>, rule: &Rule) -> Result<Rapid7Rule, CompileError> {
    let json = rule.block(KEY).ok_or_else(|| {
        CompileError::new(
            CompileCode::EmptyBlock,
            format!("the rule has no configurations.{KEY}"),
            None,
        )
    })?;
    let block: Rapid7Config = read_block(json, KEY, DISPLAY)?;
    let strategy = deploy::strategy(cx, DISPLAY, &deploy::status(json).unwrap_or_default())?;
    let uuid = opentide_core::ids::canonical(&rule.uuid).ok_or_else(|| {
        CompileError::invalid_rule(format!("metadata.uuid is not a UUID: {}", rule.uuid))
    })?;
    let severity = rule.alert_severity();
    let derived = Rapid7Priority::of_severity(severity).ok_or_else(|| {
        CompileError::invalid_rule(format!(
            "response.alert_severity {severity} has no Rapid7 priority"
        ))
    })?;
    let action = block.action_or_default();
    let preview = strategy == StatusStrategy::Preview;
    let disabled = strategy == StatusStrategy::Disablement;
    let priority = sent_priority(action, preview, disabled, block.priority, Some(derived))
        .map_err(|fault| {
            invalid(
                match fault {
                    PriorityFault::NotTaken => "notable and assess take no priority",
                    PriorityFault::InfoOnInvestigation => "an investigation is never info",
                }
                .to_owned(),
                "priority",
            )
        })?;

    let mut body = Object::new();
    let name = Some(block.name.as_str())
        .filter(|name| !name.is_empty())
        .unwrap_or(&rule.name);
    body.insert("name".into(), name.to_owned().into());
    body.insert(
        "description".into(),
        with_marker(&collapsed(rule.description()), &uuid).into(),
    );
    let rule_action = if disabled {
        "OFF"
    } else {
        sent_action(action, preview).rule_action()
    };
    body.insert("rule_action".into(), rule_action.into());
    if let Some(priority) = priority {
        body.insert("priority_level".into(), priority.level().into());
    }
    if let Some(recommendation) = block
        .recommendation
        .as_deref()
        .map(collapsed)
        .filter(|text| !text.is_empty())
    {
        body.insert("recommendation".into(), recommendation.into());
    }
    body.insert("techniques".into(), texts_json(&techniques(rule)));
    body.insert("match_value".into(), block.query.trim().to_owned().into());
    if let Some(threshold) = &block.threshold {
        body.insert("threshold".into(), threshold_json(threshold)?);
    }
    Ok(Rapid7Rule {
        body: Json::Object(body),
        strategy,
    })
}

// ---------------------------------------------------------------------------
// The requests.
// ---------------------------------------------------------------------------

/// Where a tenant's requests go and what names its key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Access<'a> {
    /// `setup.region`.
    pub region: &'a str,
    /// The `$NAME` of the key: a request shown never holds the key itself.
    pub api_key: &'a str,
}

impl<'a> Access<'a> {
    /// The access `setup`, a tenant's `[tenants.setup]`, gives; with none, or
    /// without a region, the region is shown as `<tenant:region>`.
    pub fn of(setup: Option<&'a Json>) -> Self {
        let text = |key: &str| {
            setup
                .and_then(|setup| setup.get(key))
                .and_then(Json::as_str)
        };
        Self {
            region: text("region").unwrap_or("<tenant:region>"),
            api_key: text("api_key")
                .filter(|key| key.starts_with('$'))
                .unwrap_or(API_KEY_PLACEHOLDER),
        }
    }

    fn headers(self, content: bool) -> Json {
        let mut headers = Object::new();
        headers.insert("X-Api-Key".into(), self.api_key.into());
        if content {
            headers.insert("Content-Type".into(), "application/json".into());
        }
        headers.insert("Accept-version".into(), "strong-force-preview".into());
        Json::Object(headers)
    }

    fn request(self, method: &str, suffix: &str, body: Option<Json>) -> Object {
        let mut out = Object::new();
        out.insert("method".into(), method.into());
        out.insert(
            "url".into(),
            format!(
                "https://{}.api.insight.rapid7.com/idr/v1/rules{suffix}",
                self.region
            )
            .into(),
        );
        out.insert("headers".into(), self.headers(body.is_some()));
        if let Some(body) = body {
            out.insert("body".into(), body);
        }
        out
    }

    /// `POST /rules/create`.
    pub fn create(self, compiled: &Rapid7Rule) -> Json {
        Json::Object(self.request("POST", "/create", Some(compiled.body.clone())))
    }

    /// `POST /rules/update` with one rule's events; `None` with none, when
    /// no call is made.
    pub fn update(self, rrn: &str, events: Vec<Json>) -> Option<Json> {
        if events.is_empty() {
            return None;
        }
        let mut entry = Object::new();
        entry.insert("rrn".into(), rrn.into());
        entry.insert("events".into(), Json::Array(events));
        let body = Json::Array(vec![Json::Object(entry)]);
        Some(Json::Object(self.request("POST", "/update", Some(body))))
    }

    /// `DELETE /rules/{rrn}`, which Rapid7 answers by obsoleting the rule.
    pub fn delete(self, rrn: &str) -> Json {
        Json::Object(self.request("DELETE", &format!("/{rrn}"), None))
    }

    /// The first page of the listing a rule is looked up in by its marker, with
    /// how the listing is read.
    pub fn lookup(self, uuid: &str) -> Json {
        let mut out = self.request("GET", "?size=100", None);
        out.insert(
            "next".into(),
            "&position=<position>, until position is null or absent".into(),
        );
        let mut read = Object::new();
        read.insert("rule_set".into(), "CDR".into());
        read.insert(
            "description_missing".into(),
            "GET /idr/v1/rules/{rrn}".into(),
        );
        out.insert("read".into(), Json::Object(read));
        out.insert("quota".into(), "metadata.cdr.remaining".into());
        let mut matched = Object::new();
        matched.insert("field".into(), "rule.description".into());
        matched.insert("line".into(), crate::marker::description_line(uuid).into());
        out.insert("match".into(), Json::Object(matched));
        Json::Object(out)
    }

    /// The Log Search request that has Rapid7 read a rule's `where` clause
    /// over the last minute of its event type. `None` where Rapid7 names no Log
    /// Search host, or for a query that does not read.
    pub fn live(self, query: &str) -> Option<Json> {
        if NO_LOG_SEARCH.contains(&self.region) {
            return None;
        }
        let (event_type, statement) = opentide_leql::from_parts(query.trim())?;
        let host = format!("https://{}.rest.logs.insight.rapid7.com", self.region);
        let mut during = Object::new();
        during.insert("time_range".into(), "last 1 min".into());
        let mut leql = Object::new();
        leql.insert("statement".into(), statement.into());
        leql.insert("during".into(), Json::Object(during));
        let mut body = Object::new();
        body.insert("event_type".into(), Json::Array(vec![event_type.into()]));
        body.insert("leql".into(), Json::Object(leql));
        let mut headers = Object::new();
        headers.insert("x-api-key".into(), self.api_key.into());
        headers.insert("Content-Type".into(), "application/json".into());
        let mut out = Object::new();
        out.insert("method".into(), "POST".into());
        out.insert("url".into(), format!("{host}/query/logs").into());
        out.insert(
            "after".into(),
            format!(
                "GET {host}/management/logs: a log whose event_type is {event_type}, \
                 case-insensitively"
            )
            .into(),
        );
        out.insert("headers".into(), Json::Object(headers));
        out.insert("body".into(), Json::Object(body));
        Some(Json::Object(out))
    }
}

// ---------------------------------------------------------------------------
// The read and the update.
// ---------------------------------------------------------------------------

/// A `RuleResource` as deploy reads it (rapid7-1.0, "Reading a rule").
#[derive(Debug, Clone, PartialEq)]
pub struct Remote {
    /// The rule's id.
    pub rrn: String,
    /// The value read for each [`OWNED`] field, `null` for one not answered.
    pub owned: Object,
    /// The `code` of each technique and sub-technique.
    pub techniques: Vec<String>,
    /// `obsolete`, or `state.value` `OBSOLETE`: restored before an update.
    pub obsolete: bool,
    /// `invalid`.
    pub invalid: bool,
    /// `state.value`.
    pub state: Option<String>,
    /// `state.reason`.
    pub reason: Option<String>,
}

/// Why a read is [`UNREADABLE`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unreadable(pub &'static str);

impl std::fmt::Display for Unreadable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for Unreadable {}

/// `resource`, the answer of `GET /rules/{rrn}`.
///
/// # Errors
///
/// [`Unreadable`]: no `rrn` or `rule`, a condition that is not LEQL or has no
/// text, or a technique without a `code`.
pub fn read(resource: &Json) -> Result<Remote, Unreadable> {
    let text = |value: Option<&Json>| value.and_then(Json::as_str).map(str::to_owned);
    let rrn = text(resource.get("rrn"))
        .filter(|rrn| !rrn.is_empty())
        .ok_or(Unreadable("the answer has no rrn"))?;
    let rule = resource
        .get("rule")
        .filter(|rule| rule.as_object().is_some())
        .ok_or(Unreadable("the answer has no rule"))?;
    let condition = rule.get("condition");
    if condition.and_then(|c| c.get("type")).and_then(Json::as_str) != Some("LEQL") {
        return Err(Unreadable("the rule's condition is not LEQL"));
    }
    let query = condition
        .and_then(|c| c.get("value"))
        .filter(|value| value.as_str().is_some())
        .ok_or(Unreadable("the rule's LEQL condition has no value"))?;

    let mut techniques = Vec::new();
    let code = |technique: &Json| {
        technique
            .get("code")
            .and_then(Json::as_str)
            .map(str::to_owned)
            .ok_or(Unreadable("a technique of the rule has no code"))
    };
    for technique in rule
        .get("techniques")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
    {
        techniques.push(code(technique)?);
        for sub in technique
            .get("sub_techniques")
            .and_then(Json::as_array)
            .into_iter()
            .flatten()
        {
            techniques.push(code(sub)?);
        }
    }

    let mut owned = Object::new();
    for field in OWNED {
        let value = match field {
            "match_value" => query.clone(),
            "description" | "recommendation" => rule
                .get(field)
                .filter(|value| !value.is_null())
                .cloned()
                .unwrap_or_else(|| "".into()),
            "threshold" => {
                let mut threshold = rule.get(field).cloned().unwrap_or(Json::Null);
                if let Json::Object(map) = &mut threshold {
                    map.shift_remove("dynamic_priority_levels");
                }
                threshold
            }
            _ => rule.get(field).cloned().unwrap_or(Json::Null),
        };
        owned.insert(field.into(), value);
    }

    let state = text(resource.get("state").and_then(|state| state.get("value")));
    Ok(Remote {
        rrn,
        owned,
        techniques,
        obsolete: resource.get("obsolete").and_then(Json::as_bool) == Some(true)
            || state.as_deref() == Some("OBSOLETE"),
        invalid: resource.get("invalid").and_then(Json::as_bool) == Some(true),
        reason: text(resource.get("state").and_then(|state| state.get("reason"))),
        state,
    })
}

/// Whether a read value is the compiled one: queries by their LEQL tokens,
/// everything else as JSON.
fn same(field: &str, have: &Json, want: &Json) -> bool {
    match (field, have.as_str(), want.as_str()) {
        ("match_value", Some(have), Some(want)) => opentide_leql::same_query(have, want),
        _ => have == want,
    }
}

/// The places to `SET`: those the body has and the read differs in.
#[verus_spec(r =>
    requires
        present@.len() == equal@.len(),
    ensures
        sets_of(present@, equal@, r@),
)]
pub fn set_fields(present: &[bool], equal: &[bool]) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            present@.len() == equal@.len(),
            i <= present@.len(),
            forall|k: int| 0 <= k < out@.len() ==> {
                let at = #[trigger] out@[k] as int;
                0 <= at < i && present@[at] && !equal@[at]
            },
            forall|j: int, k: int| 0 <= j < k < out@.len() ==> out@[j] < out@[k],
            forall|at: int| 0 <= at < i && #[trigger] present@[at] && !equal@[at]
                ==> out@.contains(at as usize),
        decreases present@.len() - i,
    ))]
    while i < present.len() {
        if present[i] && !equal[i] {
            proof_decl! { let ghost before = out@; }
            out.push(i);
            proof! {
                assert(out@[out@.len() - 1] == i);
                assert forall|at: int| 0 <= at < i + 1 && #[trigger] present@[at] && !equal@[at]
                    implies out@.contains(at as usize) by {
                    if at < i {
                        let k = choose|k: int| 0 <= k < before.len() && before[k] == at as usize;
                        assert(out@[k] == before[k]);
                    }
                }
            }
        }
        i += 1;
    }
    out
}

/// The `items` that `from` does not hold, each once, in order.
#[verus_spec(r =>
    ensures
        distinct(texts(r@)),
        forall|x: Seq<char>| #[trigger] texts(r@).contains(x)
            <==> texts(items@).contains(x) && !texts(from@).contains(x),
)]
pub fn missing(items: &[String], from: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            distinct(texts(out@)),
            forall|x: Seq<char>| #[trigger] texts(out@).contains(x)
                <==> texts(items@.take(i as int)).contains(x) && !texts(from@).contains(x),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let held = contains_text(from, &items[i]);
        proof_decl! { let ghost before = texts(out@); }
        if !held {
            push_unique(&mut out, items[i].clone());
        }
        proof! {
            let item = items@[i as int]@;
            assert(texts(items@.take(i + 1)) =~= texts(items@.take(i as int)).push(item));
            assert forall|x: Seq<char>| #[trigger] texts(out@).contains(x)
                <==> texts(items@.take(i + 1)).contains(x) && !texts(from@).contains(x) by {
                lemma_contains_push(texts(items@.take(i as int)), item, x);
                lemma_contains_push(before, item, x);
            }
            if !held && !before.contains(item) {
                lemma_push_distinct(before, item);
            }
        }
        i += 1;
    }
    proof! { assert(items@.take(items@.len() as int) =~= items@); }
    out
}

fn event(kind: &str, field: &str, old: Option<Json>, new: Option<Json>) -> Json {
    let mut out = Object::new();
    out.insert("type".into(), kind.into());
    out.insert("field".into(), field.into());
    if let Some(old) = old {
        out.insert("old_value".into(), old);
    }
    if let Some(new) = new {
        out.insert("new_value".into(), new);
    }
    Json::Object(out)
}

/// The events that make the rule read as `remote` the compiled one
/// (rapid7-1.0, "Update"): a `SET` per owned field that differs, then a
/// `REMOVE` per technique the body lacks, then an `ADD` per technique the rule
/// lacks. None when nothing differs.
pub fn update_events(compiled: &Rapid7Rule, remote: &Remote) -> Vec<Json> {
    let value = |fields: Option<&Json>| fields.cloned().unwrap_or(Json::Null);
    let present: Vec<bool> = OWNED
        .iter()
        .map(|field| compiled.body.get(field).is_some())
        .collect();
    let equal: Vec<bool> = OWNED
        .iter()
        .map(|field| {
            same(
                field,
                &value(remote.owned.get(*field)),
                &value(compiled.body.get(field)),
            )
        })
        .collect();
    let mut events: Vec<Json> = set_fields(&present, &equal)
        .into_iter()
        .filter_map(|at| OWNED.get(at))
        .map(|field| {
            event(
                "SET",
                field,
                Some(value(remote.owned.get(*field))),
                Some(value(compiled.body.get(field))),
            )
        })
        .collect();
    let want: Vec<String> = compiled
        .body
        .get("techniques")
        .and_then(Json::as_array)
        .into_iter()
        .flatten()
        .filter_map(|technique| technique.as_str().map(str::to_owned))
        .collect();
    events.extend(
        missing(&remote.techniques, &want)
            .into_iter()
            .map(|technique| event("REMOVE", "technique", Some(technique.into()), None)),
    );
    events.extend(
        missing(&want, &remote.techniques)
            .into_iter()
            .map(|technique| event("ADD", "technique", None, Some(technique.into()))),
    );
    events
}

/// The events of a `DISABLEMENT`: `rule_action` to `OFF`, none when it is.
pub fn disable_events(remote: &Remote) -> Vec<Json> {
    let held = remote
        .owned
        .get("rule_action")
        .cloned()
        .unwrap_or(Json::Null);
    if held.as_str() == Some("OFF") {
        return Vec::new();
    }
    vec![event("SET", "rule_action", Some(held), Some("OFF".into()))]
}

// The contract. Ghost only, erased from a normal build.
verus! {

/// `sets` are the places the body has and the read differs in, each once, in
/// order.
pub open spec fn sets_of(present: Seq<bool>, equal: Seq<bool>, sets: Seq<usize>) -> bool {
    &&& forall|k: int|
        0 <= k < sets.len() ==> {
            let at = #[trigger] sets[k] as int;
            0 <= at < present.len() && present[at] && !equal[at]
        }
    &&& forall|j: int, k: int| 0 <= j < k < sets.len() ==> sets[j] < sets[k]
    &&& forall|at: int|
        0 <= at < present.len() && #[trigger] present[at] && !equal[at] ==> sets.contains(
            at as usize,
        )
}

/// The read's values once each place of `sets` holds the compiled one.
pub open spec fn applied<V>(have: Seq<V>, want: Seq<V>, sets: Seq<usize>) -> Seq<V> {
    Seq::new(
        have.len(),
        |i: int|
            if sets.contains(i as usize) {
                want[i]
            } else {
                have[i]
            },
    )
}

proof fn lemma_push_distinct(list: Seq<Seq<char>>, item: Seq<char>)
    requires
        distinct(list),
        !list.contains(item),
    ensures
        distinct(list.push(item)),
{
    let after = list.push(item);
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies (#[trigger] after[i]) != (
    #[trigger] after[j]) by {
        assert(after[i] == list[i]);
        assert(list.contains(list[i]));
    }
}

/// R5, the fields: once the `SET`s are applied, every field of the body holds
/// the compiled value or one that was already the same; and there is no `SET`
/// exactly when every field of the body is already the same.
pub proof fn lemma_fields_reached<V>(
    have: Seq<V>,
    want: Seq<V>,
    present: Seq<bool>,
    equal: Seq<bool>,
    sets: Seq<usize>,
)
    requires
        have.len() == present.len(),
        want.len() == present.len(),
        equal.len() == present.len(),
        present.len() <= usize::MAX,
        sets_of(present, equal, sets),
    ensures
        forall|i: int|
            0 <= i < present.len() && #[trigger] present[i] ==> applied(have, want, sets)[i]
                == want[i] || equal[i],
        sets.len() == 0 <==> forall|i: int|
            0 <= i < present.len() && #[trigger] present[i] ==> equal[i],
{
    if sets.len() > 0 {
        let at = sets[0] as int;
        assert(present[at] && !equal[at]);
    }
}

/// R5, the techniques: removing what the read has and the body lacks, and
/// adding what the body has and the read lacks, gives the body's set; there is
/// nothing to remove or add exactly when the two sets are equal. No technique
/// is both, and `missing` repeats none.
pub proof fn lemma_techniques_reached(
    have: Set<Seq<char>>,
    want: Set<Seq<char>>,
    removes: Set<Seq<char>>,
    adds: Set<Seq<char>>,
)
    requires
        forall|x: Seq<char>| #[trigger]
            removes.contains(x) <==> have.contains(x) && !want.contains(x),
        forall|x: Seq<char>| #[trigger] adds.contains(x) <==> want.contains(x) && !have.contains(x),
    ensures
        have.difference(removes).union(adds) == want,
        removes.disjoint(adds),
        (removes == Set::<Seq<char>>::empty() && adds == Set::<Seq<char>>::empty()) <==> have
            == want,
{
    assert(have.difference(removes).union(adds) =~= want);
    if removes == Set::<Seq<char>>::empty() && adds == Set::<Seq<char>>::empty() {
        assert forall|x: Seq<char>| have.contains(x) <==> want.contains(x) by {
            assert(!removes.contains(x));
            assert(!adds.contains(x));
        }
        assert(have =~= want);
    }
    if have == want {
        assert(removes =~= Set::<Seq<char>>::empty());
        assert(adds =~= Set::<Seq<char>>::empty());
    }
}

} // verus!

#[cfg(test)]
#[path = "rapid7_tests.rs"]
mod tests;
