//! Verus: proved in #5377
//!
//! The body an update sends to Datadog, from the compiled one.
//!
//! Proved with Verus: an update's body is the compiled body, value for value
//! (`updates`), without `type`, with the `version` the read gave, and with the
//! fields the compiled body leaves out that Datadog holds a default for, each
//! at that default (`filled`); nothing else is added, and nothing is changed or
//! left out. A disable's body is `isEnabled: false` and the `version`, alone
//! (`disables`). That these are Datadog's defaults is a vendor fact (#3409). A
//! normal build erases the specs and proofs.

#[cfg(verus_keep_ghost)]
use opentide_core::json::index_of;
use opentide_core::json::{Json, Object};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::deploy::body::value_of;
use crate::deploy::body::{set, unset};
use crate::deploy::members::get;
#[cfg(verus_keep_ghost)]
use crate::deploy::members::member;

/// *fields* with *value* under *key*, when it has none there.
#[verus_spec(
    requires
        is_default(key@, value),
    ensures
        filled_in(old(fields)@, final(fields)@),
)]
fn fill(fields: &mut Object, key: &str, value: Json) {
    if fields.member(key).is_none() {
        set(fields, key, value);
    }
}

/// *query* with the options Datadog holds for one.
#[verus_spec(r => ensures filled(*query, r, 1))]
fn query_filled(query: &Json) -> Json {
    match query.copied() {
        Json::Object(mut fields) => {
            fill(&mut fields, "hasOptionalGroupByFields", Json::Bool(false));
            let filled = Json::Object(fields);
            proof! { lemma_fields_filled(*query, filled); }
            filled
        }
        other => other,
    }
}

/// *travel*, the options of an impossible travel rule, with Datadog's own.
#[verus_spec(r => ensures filled(*travel, r, 1))]
fn travel_filled(travel: &Json) -> Json {
    match travel.copied() {
        Json::Object(mut fields) => {
            fill(&mut fields, "detectIpTransition", Json::Bool(false));
            let filled = Json::Object(fields);
            proof! { lemma_fields_filled(*travel, filled); }
            filled
        }
        other => other,
    }
}

/// *anomaly*, the options of an anomaly rule, with what Datadog stores for one
/// left out (#3409, read back from every anomaly rule created).
#[verus_spec(r => ensures filled(*anomaly, r, 1))]
fn anomaly_filled(anomaly: &Json) -> Json {
    match anomaly.copied() {
        Json::Object(mut fields) => {
            fill(&mut fields, "instantaneousBaseline", Json::Bool(false));
            fill(&mut fields, "bucketDuration", Json::Int(300));
            fill(&mut fields, "learningDuration", Json::Int(24));
            fill(&mut fields, "detectionTolerance", Json::Int(5));
            fill(
                &mut fields,
                "instantaneousBaselineTimeoutMinutes",
                Json::Int(30),
            );
            let filled = Json::Object(fields);
            proof! { lemma_fields_filled(*anomaly, filled); }
            filled
        }
        other => other,
    }
}

/// *news*, the options of a new value rule, with what Datadog stores for one
/// left out (#3409, read back from every new value rule).
#[verus_spec(r => ensures filled(*news, r, 1))]
fn new_value_filled(news: &Json) -> Json {
    match news.copied() {
        Json::Object(mut fields) => {
            fill(&mut fields, "instantaneousBaseline", Json::Bool(false));
            fill(&mut fields, "learningThreshold", Json::Int(0));
            fill(
                &mut fields,
                "instantaneousBaselineTimeoutMinutes",
                Json::Int(30),
            );
            let filled = Json::Object(fields);
            proof! { lemma_fields_filled(*news, filled); }
            filled
        }
        other => other,
    }
}

/// *queries*, each filled.
#[verus_spec(r => ensures filled(*queries, r, 2))]
fn queries_filled(queries: &Json) -> Json {
    let Json::Array(held) = queries else {
        return queries.copied();
    };
    let mut all: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= held@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> filled(held@[k], #[trigger] all@[k], 1),
        decreases held@.len() - i,
    ))]
    while i < held.len() {
        all.push(query_filled(&held[i]));
        i += 1;
    }
    Json::Array(all)
}

/// *options*, each method's filled.
#[verus_spec(r => ensures filled(*options, r, 2))]
fn options_filled(options: &Json) -> Json {
    let Json::Object(mut fields) = options.copied() else {
        return options.copied();
    };
    proof_decl! { let ghost before = fields@; }
    proof! { lemma_unchanged(before, 1); }
    if let Some(travel) = get(options, "impossibleTravelOptions") {
        set(
            &mut fields,
            "impossibleTravelOptions",
            travel_filled(travel),
        );
        proof! { assert(all_filled(before, fields@, 1)); }
    }
    if let Some(anomaly) = get(options, "anomalyDetectionOptions") {
        set(
            &mut fields,
            "anomalyDetectionOptions",
            anomaly_filled(anomaly),
        );
        proof! { assert(all_filled(before, fields@, 1)); }
    }
    if let Some(news) = get(options, "newValueOptions") {
        set(&mut fields, "newValueOptions", new_value_filled(news));
        proof! { assert(all_filled(before, fields@, 1)); }
    }
    proof! { assert(all_filled(before, fields@, 1)); }
    let filled = Json::Object(fields);
    proof! { lemma_all_filled(*options, filled, 1); }
    filled
}

/// The compiled body with the defaults Datadog holds for what it leaves out
/// written in (RFC §8.2, "absent equals default"): every query's
/// `hasOptionalGroupByFields: false`, `groupSignalsBy: []`,
/// `schedulingOptions: null`, `calculatedFields: []`, an impossible
/// travel rule's `detectIpTransition: false`, an anomaly rule's and a new value
/// rule's own, each with `instantaneousBaseline: false`. The comparison reads
/// it, so a value set on the tenant (a signal grouping, an optional group-by
/// field turned on in the UI) is a difference; the update sends it, so the
/// difference is cleared and the next deploy finds the rule unchanged.
#[verus_spec(r => ensures filled(*compiled, r, 3))]
pub fn with_defaults(compiled: &Json) -> Json {
    let Json::Object(mut fields) = compiled.copied() else {
        return compiled.copied();
    };
    proof_decl! { let ghost before = fields@; }
    proof! { lemma_unchanged(before, 2); }
    if let Some(queries) = get(compiled, "queries") {
        set(&mut fields, "queries", queries_filled(queries));
        proof! { assert(all_filled(before, fields@, 2)); }
    }
    if let Some(options) = get(compiled, "options") {
        set(&mut fields, "options", options_filled(options));
        proof! { assert(all_filled(before, fields@, 2)); }
    }
    // A `PUT` keeps what it leaves out (RFC 0031, probed on a schedule): a
    // rule without a schedule, or without calculated fields, clears each,
    // whether or not it has the other (#4778).
    fill(&mut fields, "schedulingOptions", Json::Null);
    fill(&mut fields, "calculatedFields", Json::Array(Vec::new()));
    fill(&mut fields, "groupSignalsBy", Json::Array(Vec::new()));
    proof! { assert(all_filled(before, fields@, 2)); }
    let filled = Json::Object(fields);
    proof! { lemma_all_filled(*compiled, filled, 2); }
    filled
}

/// The `PUT` body: the compiled body with Datadog's defaults written in
/// ([`with_defaults`]), without `type`, which the update does not take, and
/// with the `version` the `GET` read.
#[verus_spec(r => ensures updates(*compiled, version, r))]
pub fn update_body(compiled: &Json, version: Json) -> Object {
    let all = with_defaults(compiled);
    proof_decl! { let ghost whole = all; }
    let mut body = match all {
        Json::Object(fields) => fields,
        _ => Object::new(),
    };
    proof_decl! { let ghost before = body@; }
    unset(&mut body, "type");
    set(&mut body, "version", version);
    proof! {
        reveal_strlit("type");
        reveal_strlit("version");
        assert("type"@ != "version"@) by {
            assert("type"@.len() != "version"@.len());
        }
        assert(filled(*compiled, whole, 3));
        assert(sends(before, version, body@));
    }
    body
}

/// The `PUT` body that turns a rule off and changes nothing else (RFC §8.2).
#[verus_spec(r => ensures disables(version, r))]
pub(super) fn disable_body(version: Json) -> Object {
    let mut body = Object::new();
    set(&mut body, "isEnabled", Json::Bool(false));
    set(&mut body, "version", version);
    proof! {
        reveal_strlit("isEnabled");
        reveal_strlit("version");
        assert("isEnabled"@.len() != "version"@.len());
    }
    body
}

/// The `version` of *rule*, `null` when it has none.
#[verus_spec(r => ensures r == version_of(*rule))]
pub(super) fn version(rule: &Json) -> Json {
    match get(rule, "version") {
        Some(version) => version.copied(),
        None => Json::Null,
    }
}

// The contract: what an update says. Ghost only, erased from a normal build.
verus! {

/// `value` is what Datadog holds for the field `key` of a rule that leaves it
/// out.
pub open spec fn is_default(key: Seq<char>, value: Json) -> bool {
    ||| key == "hasOptionalGroupByFields"@ && value == Json::Bool(false)
    ||| key == "detectIpTransition"@ && value == Json::Bool(false)
    ||| key == "instantaneousBaseline"@ && value == Json::Bool(false)
    ||| key == "bucketDuration"@ && value == Json::Int(300)
    ||| key == "learningDuration"@ && value == Json::Int(24)
    ||| key == "detectionTolerance"@ && value == Json::Int(5)
    ||| key == "instantaneousBaselineTimeoutMinutes"@ && value == Json::Int(30)
    ||| key == "learningThreshold"@ && value == Json::Int(0)
    ||| key == "schedulingOptions"@ && value is Null
    ||| key == "calculatedFields"@ && (value matches Json::Array(items) && items@.len() == 0)
    ||| key == "groupSignalsBy"@ && (value matches Json::Array(items) && items@.len() == 0)
}

/// `after` has every field of `before`, as it was, and no other but fields at
/// Datadog's default.
pub(super) open(super) spec fn filled_in(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
) -> bool {
    forall|key: Seq<char>|
        match value_of(before, key) {
            Some(value) => #[trigger] value_of(after, key) == Some(value),
            None => value_of(after, key) matches Some(value) ==> is_default(key, value),
        }
}

/// `sent` is `compiled`, value for value, with nothing added but fields at
/// Datadog's default, at most `depth` objects or lists deep.
pub open spec fn filled(compiled: Json, sent: Json, depth: nat) -> bool
    decreases depth,
{
    compiled == sent || depth > 0 && match (compiled, sent) {
        (Json::Object(before), Json::Object(after)) => forall|key: Seq<char>|
            match value_of(before@, key) {
                Some(value) => #[trigger] value_of(after@, key) matches Some(now) && filled(
                    value,
                    now,
                    (depth - 1) as nat,
                ),
                None => value_of(after@, key) matches Some(value) ==> is_default(key, value),
            },
        (Json::Array(before), Json::Array(after)) => before@.len() == after@.len() && forall|i: int|
            0 <= i < before@.len() ==> filled(
                before@[i],
                #[trigger] after@[i],
                (depth - 1) as nat,
            ),
        _ => false,
    }
}

/// Every field of `before` is in `after`, filled at most `depth` deep, and no
/// other is but at Datadog's default.
pub(super) open(super) spec fn all_filled(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    depth: nat,
) -> bool {
    forall|key: Seq<char>|
        match value_of(before, key) {
            Some(value) => #[trigger] value_of(after, key) matches Some(now) && filled(
                value,
                now,
                depth,
            ),
            None => value_of(after, key) matches Some(value) ==> is_default(key, value),
        }
}

proof fn lemma_unchanged(fields: Seq<(String, Json)>, depth: nat)
    ensures
        all_filled(fields, fields, depth),
{
}

proof fn lemma_all_filled(before: Json, after: Json, depth: nat)
    requires
        before matches Json::Object(b) && after matches Json::Object(a) && all_filled(
            b@,
            a@,
            depth,
        ),
    ensures
        filled(before, after, depth + 1),
{
}

proof fn lemma_fields_filled(before: Json, after: Json)
    requires
        before matches Json::Object(b) && after matches Json::Object(a) && filled_in(b@, a@),
    ensures
        filled(before, after, 1),
{
    if let (Json::Object(b), Json::Object(a)) = (before, after) {
        assert forall|key: Seq<char>|
            match value_of(b@, key) {
                Some(value) => #[trigger] value_of(a@, key) matches Some(now) && filled(
                    value,
                    now,
                    0,
                ),
                None => value_of(a@, key) matches Some(value) ==> is_default(key, value),
            } by {}
        lemma_all_filled(before, after, 0);
    }
}

/// `body` is `all` without `type`, and at `version`.
pub open spec fn sends(
    all: Seq<(String, Json)>,
    version: Json,
    body: Seq<(String, Json)>,
) -> bool {
    &&& value_of(body, "type"@) is None
    &&& value_of(body, "version"@) == Some(version)
    &&& forall|key: Seq<char>|
        key != "type"@ && key != "version"@ ==> #[trigger] value_of(body, key) == value_of(all, key)
}

/// `body` updates a rule read at `version` to `compiled`.
pub open spec fn updates(compiled: Json, version: Json, body: Object) -> bool {
    exists|all: Json| #[trigger]
        filled(compiled, all, 3) && sends(
            match all {
                Json::Object(fields) => fields@,
                _ => Seq::empty(),
            },
            version,
            body@,
        )
}

/// `body` turns off a rule read at `version`, and says nothing else.
pub(super) open(super) spec fn disables(version: Json, body: Object) -> bool {
    &&& value_of(body@, "isEnabled"@) == Some(Json::Bool(false))
    &&& value_of(body@, "version"@) == Some(version)
    &&& forall|key: Seq<char>|
        key != "isEnabled"@ && key != "version"@ ==> #[trigger] value_of(body@, key) is None
}

/// The `version` a rule is at.
pub(super) open(super) spec fn version_of(rule: Json) -> Json {
    match member(rule, "version"@) {
        Some(version) => version,
        None => Json::Null,
    }
}

} // verus!
