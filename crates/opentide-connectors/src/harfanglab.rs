//! HarfangLab EDR (UC-4.2, #832): the Sigma rules and YARA files a deploy
//! sends, and the telemetry searches `opentide query` runs.
//!
//! Every request carries the `Token` header. A Sigma rule is put by the
//! rule's UUID and created with `POST` when the tenant answers 404; a YARA
//! file is addressed by the id the tenant gave it, and found by its marker
//! ([`yara`]); a delete goes to the endpoint of the rule's kind ([`Client`]).
//! Each rule's kind picks its endpoint: every tenant takes Sigma rules and
//! YARA files (platform-harfanglab 1.6). A query reads one telemetry source filtered by
//! `field=value` words ([`parse_telemetry_query`]). A Sigma rule is checked on
//! the tenant by a dry run of its create, a YARA file never ([`live_check`]).
//! No query language runs a rule: `opentide query` runs a telemetry search,
//! never a rule's query (no `--rule`).
//!
//! The rule bodies are `opentide-compile`'s (`harfanglab::compile`), as
//! bytes. Deployment state holds a YARA file's id; a Sigma rule keeps none.
//!
//! [`unchanged`] says whether the rule a tenant holds (a `GET` at [`rule_path`]) is the one a deploy
//! would write: the function a drift check calls. The deploy reads one thing: after a YARA
//! write, the Sigma rule of the same uuid, once and never retried ([`leftover`], #4224).
//!
//! The drift read-back is [`HarfangLab`]'s `Auditor`: one `GET` at [`rule_path`], whose verdict is
//! [`unchanged`] and whose explanation is the kind's [`drift`] profile. [`expectation`] is the one conversion, from
//! the dry run's body to the kind and the compiled rule `unchanged` takes.

pub mod compare;
pub mod leftover_yara;
pub mod live_check;
mod retire;
pub mod yara;

use compare::Compared;

use opentide_compile::Json;
use opentide_compile::json::Object;
use opentide_workspace::state::delete::{DeletePermit, Identity};
use serde::Deserialize;

use crate::answer::Answer;
use crate::connector::{
    BoxFuture, Completeness, Deletion, DeployOutcome, DeployRequest, Deployer, Operation, Platform,
    Prober, QueryOutcome, QueryRequest, QueryRunner, Retired, Row, SetupFinding, StagedDelete,
    TenantContext, TimeWindow, columns_of, flatten, kept_delete, probe_verdict,
};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::reply::{Lenient, Member, lenient};
use crate::retry::RetryPolicy;
use vstd::prelude::*;

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Harfanglab.as_str();

/// The Sigma rules endpoint, after the tenant's URL.
const SIGMA: &str = "/api/data/threat_intelligence/SigmaRule/";
/// The YARA files endpoint.
const YARA: &str = "/api/data/threat_intelligence/YaraFile/";
/// The endpoint of the Sigma rule sources: one is read at `<endpoint><id>/` (platform-harfanglab
/// 1.36, Doctor; #4217).
const SIGMA_SOURCE: &str = "/api/data/threat_intelligence/SigmaSource/";
/// The endpoint of the YARA file sources, read as [`SIGMA_SOURCE`] is.
const YARA_SOURCE: &str = "/api/data/threat_intelligence/YaraSource/";

/// Telemetry sources a query may name, and the API path that serves each
/// (`TELEMETRY_SOURCES`).
pub const TELEMETRY_SOURCES: [(&str, &str); 8] = [
    ("processes", "/api/data/telemetry/Processes/"),
    ("binary", "/api/data/telemetry/Binary/"),
    ("network", "/api/data/telemetry/Network/"),
    ("eventlog", "/api/data/telemetry/FullEventLog/"),
    ("dns", "/api/data/telemetry/DNSResolution/"),
    (
        "windows_authentications",
        "/api/data/telemetry/authentication/AuthenticationWindows/",
    ),
    (
        "linux_authentications",
        "/api/data/telemetry/authentication/AuthenticationLinux/",
    ),
    (
        "macos_authentications",
        "/api/data/telemetry/authentication/AuthenticationMacos/",
    ),
];

/// The field a source's window is read on, and its search ordered by, newest first: a binary's
/// `first_seen`, since a binary record has no event date (#4216), every other source's
/// `@event_create_date`. `first_seen__gte`, `first_seen__lte` and `ordering=-first_seen` follow
/// the `@event_create_date` parameters' convention; no tenant has confirmed them yet.
pub fn window_field(source: &str) -> &'static str {
    if source == "binary" {
        "first_seen"
    } else {
        "@event_create_date"
    }
}

/// The lookups a HarfangLab 6.3 tenant ignores: a filter with one of these answers rows the
/// lookup does not select, unfiltered (#4216, recorded on a 6.3.25 tenant).
const IGNORED_LOOKUPS: [&str; 5] = ["icontains", "contains", "startswith", "in", "regex"];

/// Whether the filter *field* ends with a lookup HarfangLab ignores ([`IGNORED_LOOKUPS`]).
fn is_ignored_lookup(field: &str) -> bool {
    field
        .rsplit_once("__")
        .is_some_and(|(base, lookup)| !base.is_empty() && IGNORED_LOOKUPS.contains(&lookup))
}

/// Whether *field* is a filter the runner sets itself on a search of *source*, from the window
/// and the limit: `limit`, `offset`, `ordering` and the window's two bounds.
fn is_reserved(source: &str, field: &str) -> bool {
    matches!(field, "limit" | "offset" | "ordering")
        || field
            .strip_prefix(window_field(source))
            .is_some_and(|bound| matches!(bound, "__gte" | "__lte"))
}

/// The query parameters of a search of *source*: the *filters* as given, in order, then the
/// window (*gte*, *lte*) on the source's [`window_field`], newest first, and one row past
/// *limit*. The caller has refused a reserved filter (limit, offset, ordering or a window
/// bound) before: every filter given is among the parameters, none is dropped.
pub fn search_params(
    source: &str,
    filters: &[(String, String)],
    gte: &str,
    lte: &str,
    limit: usize,
) -> Vec<(String, String)> {
    let field = window_field(source);
    let mut params = filters.to_vec();
    params.extend([
        (format!("{field}__gte"), gte.to_owned()),
        (format!("{field}__lte"), lte.to_owned()),
        ("ordering".to_owned(), format!("-{field}")),
        ("limit".to_owned(), limit.saturating_add(1).to_string()),
        ("offset".to_owned(), "0".to_owned()),
    ]);
    params
}

/// What becomes of the filters a query gives, by the names the tenant's answer lists in its
/// `filters.wildcard` (#4216): HarfangLab ignores a filter it does not know and answers
/// unfiltered rows, so every filter is either confirmed by name or reported in a warning, never
/// dropped. A text lookup the tenant ignores is refused before the search
/// ([`parse_telemetry_query`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FilterCheck {
    /// Every filter given is one the answer lists, or none was given.
    Listed,
    /// The filters given that the answer's wildcard list lacks, in the query's order: the rows
    /// are kept, with a warning, since the list is not every filter the tenant takes (`pid`).
    NotListed(Vec<String>),
    /// The answer lists no filters (no `filters.wildcard` array of strings): the filters given,
    /// none of which could be confirmed. The rows are kept, with a warning.
    Unlisted(Vec<String>),
}

/// The lookups a field listed by its base name takes: `exact`, `gte` and `lte` were recorded
/// working on a 6.3.25 tenant (#4216); `gt` and `lt` are Django's other range lookups, not yet
/// recorded. Any other suffix is confirmed only by its own name in the list.
const BASE_LOOKUPS: [&str; 5] = ["exact", "gte", "lte", "gt", "lt"];

/// Whether the filter *field* is one the answer *listed*: by its own name, or by its base name,
/// the part before its last `__`, when its lookup is one of [`BASE_LOOKUPS`]
/// (`commandline__exact` when the list names `commandline`). Any other suffix, a misspelt one
/// (`commandline__icontain`) or one no tenant has confirmed (`__endswith`), is not listed, so it
/// carries a warning rather than passing unconfirmed (#4216).
fn is_listed(field: &str, listed: &[String]) -> bool {
    let by_base = field.rsplit_once("__").is_some_and(|(base, lookup)| {
        !base.is_empty() && BASE_LOOKUPS.contains(&lookup) && listed.iter().any(|name| name == base)
    });
    by_base || listed.iter().any(|name| name == field)
}

/// [`FilterCheck`] of the filters *given* against the names the answer *listed*, `None` when
/// it lists none.
pub fn check_filters(given: &[(String, String)], listed: Option<&[String]>) -> FilterCheck {
    if given.is_empty() {
        return FilterCheck::Listed;
    }
    let Some(listed) = listed else {
        return FilterCheck::Unlisted(given.iter().map(|(field, _)| field.clone()).collect());
    };
    let missing: Vec<String> = given
        .iter()
        .filter(|(field, _)| !is_listed(field, listed))
        .map(|(field, _)| field.clone())
        .collect();
    if missing.is_empty() {
        FilterCheck::Listed
    } else {
        FilterCheck::NotListed(missing)
    }
}

/// The warning of a search that found nothing with a `*` in a filter's value, naming each such
/// filter: the tenant compares the value as it is, so a `*` meant as a wildcard matches nothing
/// (`commandline=*a*` answered no row on a 6.3.25 tenant, #4216, #4671). `None` without one.
fn starred(filters: &[(String, String)]) -> Option<String> {
    let names: Vec<&str> = filters
        .iter()
        .filter(|(_, value)| value.contains('*'))
        .map(|(field, _)| field.as_str())
        .collect();
    (!names.is_empty()).then(|| {
        format!(
            "no row matched, and the value of {} has a `*`: HarfangLab's telemetry API does not \
             read it as a wildcard, so give the whole value",
            names.join(", ")
        )
    })
}

/// How a HarfangLab tenant is reached when nothing else says: 120 s and
/// the connectors' retries.
pub fn http_defaults() -> HttpSettings {
    HttpSettings {
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// The kind of a rule, which its block names: it picks the endpoint.
pub use opentide_compile::harfanglab::Kind;

/// The code of a deploy request whose body is not `{"kind": .., "rule": ..}`.
pub const REQUEST_INVALID: &str = "harfanglab_request_invalid";

/// A Sigma rule of a YARA rule's uuid still live on the tenant: a change of kind left it
/// (harfanglab-1.0 1.20, #4224). A deploy warning, or an information event for a rule of
/// another source; a drift note.
pub const RULE_LEFTOVER: &str = "harfanglab_rule_leftover";

/// What the read of `SigmaRule/{uuid}/` after a YARA write found (harfanglab-1.0 1.20).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leftover {
    /// A Sigma rule of the tenant's own Sigma source: the warning.
    Owned,
    /// A Sigma rule of another source, or of none: not this tenant's to judge, a note.
    Foreign,
}

/// The leftover an answer to `GET SigmaRule/{uuid}/` shows, by harfanglab-1.0 1.20's table:
/// a `200` whose body is a JSON object is a Sigma rule, [`Leftover::Owned`] when its
/// `source_id` is *sigma_source*; any other answer (a `404`, a page, an error) shows none.
pub fn leftover(status: u16, body: &[u8], sigma_source: Option<&str>) -> Option<Leftover> {
    if status != 200 {
        return None;
    }
    let Ok(serde_json::Value::Object(rule)) = serde_json::from_slice(body) else {
        return None;
    };
    let held = rule.get("source_id").and_then(serde_json::Value::as_str);
    Some(match (held, sigma_source) {
        (Some(held), Some(own)) if held == own => Leftover::Owned,
        _ => Leftover::Foreign,
    })
}

/// The tenant's Sigma source: `sigma_source_id`, else the deprecated `source_id` that stands
/// for both kinds (harfanglab-1.0, Tenant setup), a blank value unset; `None` when it sets
/// neither.
fn sigma_source(cx: TenantContext<'_>) -> Option<String> {
    source_key(cx, Kind::Sigma).map(|(_, id)| id)
}

/// The setup key that names the tenant's source of *kind* and its value: the kind's own key
/// (`sigma_source_id`, `yara_source_id`), else the deprecated `source_id` that stands for both
/// (harfanglab-1.0, Tenant setup); a blank value is unset (#4258). `None` when neither is set.
fn source_key(cx: TenantContext<'_>, kind: Kind) -> Option<(&'static str, String)> {
    [own_source_key(kind), "source_id"]
        .into_iter()
        .find_map(|key| {
            cx.tenant
                .strings(key)
                .into_iter()
                .next()
                .filter(|value| !value.trim().is_empty())
                .map(|value| (key, value))
        })
}

/// The setup key of the source of *kind* alone.
const fn own_source_key(kind: Kind) -> &'static str {
    match kind {
        Kind::Sigma => "sigma_source_id",
        Kind::Yara => "yara_source_id",
    }
}

/// What a tenant's answer to a read of a source shows (platform-harfanglab 1.37, Doctor; #4217).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceRead {
    /// A `2xx` whose body is a JSON object: the source is there, of the kind read.
    Found,
    /// A `404` whose body is a JSON object with a string `detail`: no source of the kind read
    /// has the id. The tenant answers so for a source of the other kind too.
    Missing,
    /// Any other answer (a refusal, a `404` that is not JSON, a server error): the source is
    /// neither shown nor said to be missing, so it is not checked. Never a pass.
    Unchecked,
}

/// What *answer*, to a read of a source, shows ([`SourceRead`]).
pub fn source_read(answer: &Answer) -> SourceRead {
    match answer.status {
        200..=299 if matches!(answer.json(), Some(Json::Object(_))) => SourceRead::Found,
        404 if is_rule_not_found(answer) => SourceRead::Missing,
        _ => SourceRead::Unchecked,
    }
}

/// The path, after the tenant's URL, of the rule *rule_id* (its UUID) of *kind*: the one address a
/// create's `PUT`, a delete and a read of it use, so that a caller that reads the rule back (a drift
/// check) asks for the object a deploy wrote. Pure: nothing is sent.
///
/// # Errors
///
/// *rule_id* is empty, `.` or `..`, which no path segment can carry.
pub fn rule_path(kind: Kind, rule_id: &str) -> Result<String, opentide_compile::path::NotASegment> {
    Ok(format!(
        "{}{}/",
        if kind == Kind::Sigma { SIGMA } else { YARA },
        opentide_compile::path::seg(rule_id)?
    ))
}

/// A member a body writes, compared as it is.
const fn exact(key: &'static str) -> Compared {
    Compared {
        key,
        final_newlines: false,
        kept: false,
    }
}

/// A member the tenant keeps when the body leaves it out or sends it `null`. No HarfangLab member
/// is one since the overrides are sent `null` to clear them (#4297); the comparison still knows
/// the case, which its tests hold.
#[cfg(test)]
const fn kept(key: &'static str) -> Compared {
    Compared {
        key,
        final_newlines: false,
        kept: true,
    }
}

/// What a Sigma rule's body writes and the tenant keeps on the rule, each compared by
/// [`unchanged`]: a `content` without the newlines that end it, which the tenant strips (#4208,
/// HarfangLab 6.3.25). Every other member the tenant answers (`id`, dates, counters) is its own
/// and never compared; `overwrite` is the write's flag, which no read returns.
pub const SIGMA_PROFILE: [Compared; 10] = [
    exact("name"),
    Compared {
        key: "content",
        final_newlines: true,
        kept: false,
    },
    exact("source_id"),
    exact("enabled"),
    exact("global_state"),
    exact("hl_status"),
    exact("block_on_agent"),
    exact("quarantine_on_agent"),
    exact("rule_confidence_override"),
    exact("rule_level_override"),
];

/// What a YARA file's body writes and the tenant keeps on the file: a Sigma rule's members but
/// `enabled`, which the tenant does not let a YARA file change and the body does not send (#4209);
/// `block_on_agent` and `quarantine_on_agent`, which the body sends. The file's `id` is the
/// address the read was made at, not a member compared.
pub const YARA_PROFILE: [Compared; 9] = [
    exact("name"),
    Compared {
        key: "content",
        final_newlines: true,
        kept: false,
    },
    exact("source_id"),
    exact("global_state"),
    exact("hl_status"),
    exact("block_on_agent"),
    exact("quarantine_on_agent"),
    exact("rule_confidence_override"),
    exact("rule_level_override"),
];

/// The members [`unchanged`] compares for a rule of *kind*.
pub const fn profile(kind: Kind) -> &'static [Compared] {
    match kind {
        Kind::Sigma => &SIGMA_PROFILE,
        Kind::Yara => &YARA_PROFILE,
    }
}

/// Whether the rule the tenant holds (*held*, the answer of the `GET` at [`rule_path`]) is the one
/// a deploy would write (*expected*, the compiled body of a Sigma rule or a YARA file of *kind*,
/// never the request's `{"kind", "rule"}` envelope), so that a drift check says the rule is in
/// sync. Pure: nothing is sent.
///
/// Both are objects, and every member of the kind's [`profile`] agrees: the same `null`
/// (a member missing is `null`), boolean, whole number or text, a `content` without its final
/// newlines. Any other value, and a member answered in another form (`"true"` for `true`), is a
/// difference; a member outside the profile (the tenant's own, `id`, `overwrite`, a YARA file's
/// `enabled`) never is. Proved for every profile ([`compare`]).
///
/// A Sigma rule sent `hl_status: testing` that the tenant holds `stable` is unchanged on that
/// member: HarfangLab promotes a testing rule by itself ([`promoted`], #4215).
pub fn unchanged(kind: Kind, held: &Json, expected: &Json) -> bool {
    compare::unchanged(profile(kind), held, &promoted(kind, held, expected))
}

/// *expected* as HarfangLab would hold it after promoting it: a Sigma rule sent
/// `hl_status: testing` that the tenant holds `stable` expects `stable`, which HarfangLab sets
/// by itself (harfanglab-1.0 1.14, "`hl_status` promoted by HarfangLab", #4215). Every other
/// `hl_status`, `stable` sent and `testing` held included, and every YARA file, is left as sent.
/// Vendor behaviour, so outside the proved [`compare::unchanged`] (`.agents/skills/verus/SKILL.md`
/// rule 5). Pure.
pub fn promoted(kind: Kind, held: &Json, expected: &Json) -> Json {
    fn status(rule: &Json) -> Option<&str> {
        rule.get("hl_status").and_then(Json::as_str)
    }
    let mut expected = expected.clone();
    if kind == Kind::Sigma
        && status(&expected) == Some("testing")
        && status(held) == Some("stable")
        && let Some(status) = expected.get_mut("hl_status")
    {
        *status = Json::from("stable");
    }
    expected
}

/// The keys of a profile, as [`crate::drift::Profile::owned`] lists them.
const SIGMA_KEYS: [&str; 10] = [
    "name",
    "content",
    "source_id",
    "enabled",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
    "rule_confidence_override",
    "rule_level_override",
];

/// The keys of [`YARA_PROFILE`].
const YARA_KEYS: [&str; 9] = [
    "name",
    "content",
    "source_id",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
    "rule_confidence_override",
    "rule_level_override",
];

/// What HarfangLab does to a Sigma rule between the write and the read, as [`crate::drift::diff`]
/// lists it (`opentide drift`'s explanation of [`unchanged`], which alone decides): only the
/// members of [`SIGMA_PROFILE`] are compared, the tenant's own (`id`, dates, counters) never; a
/// member the body leaves out that the tenant holds is a difference; a `null` is a member left
/// out; `content` is compared without its final newlines. No member is a secret, a duration or a
/// set.
pub const SIGMA_DRIFT: crate::drift::Profile = drift_profile(&SIGMA_KEYS, &SIGMA_REQUIRED);

/// [`SIGMA_DRIFT`] for a YARA file: the members of [`YARA_PROFILE`], `enabled` not among them.
pub const YARA_DRIFT: crate::drift::Profile = drift_profile(&YARA_KEYS, &YARA_REQUIRED);

/// A sent member the tenant does not answer is a difference even when its value is empty
/// (`false`), as [`unchanged`] has it; `source_id` and the two overrides may be sent `null`, which
/// a missing member matches (#4297).
const SIGMA_REQUIRED: [&str; 7] = [
    "name",
    "content",
    "enabled",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
];

/// [`SIGMA_REQUIRED`] for a YARA file.
const YARA_REQUIRED: [&str; 6] = [
    "name",
    "content",
    "global_state",
    "hl_status",
    "block_on_agent",
    "quarantine_on_agent",
];

/// The drift profile of a kind that compares *owned* and requires *required*.
const fn drift_profile(
    owned: &'static [&'static str],
    required: &'static [&'static str],
) -> crate::drift::Profile {
    crate::drift::Profile {
        owned: Some(owned),
        server: &[],
        report_added: false,
        default: crate::drift::no_default,
        omitted: crate::drift::no_default,
        required,
        null_is_absent: true,
        empties_equal: false,
        // A held `false` that no body sends is a value: `unchanged` rejects any member of the
        // profile the body leaves out that the tenant holds, `false` included.
        false_is_empty: false,
        durations: &[],
        seconds: crate::drift::no_seconds,
        sets: &[],
        trim_end: false,
        final_newlines: &["content"],
        kept: &[],
        secrets: &[],
    }
}

/// The drift profile of a rule of *kind*.
pub const fn drift(kind: Kind) -> &'static crate::drift::Profile {
    match kind {
        Kind::Sigma => &SIGMA_DRIFT,
        Kind::Yara => &YARA_DRIFT,
    }
}

/// The kind and the compiled rule a drift expectation holds, or `None` for a body that names no
/// kind: what `opentide deploy --dry-run` shows for a tenant (`[{"method", "url", "body"}]`, one
/// write, the kind read from the endpoint of its `url`, a delete's `body` `null`), or a deploy
/// request's body (`{"kind", "rule"}`). The rule is what [`unchanged`] takes as *expected*.
/// Pure: nothing is sent.
pub fn expectation(body: &Json) -> Option<(Kind, Json)> {
    if let Some(kind) = body
        .get("kind")
        .and_then(Json::as_str)
        .and_then(Kind::parse)
    {
        return Some((kind, body.get("rule").cloned().unwrap_or(Json::Null)));
    }
    let [write] = body.as_array()?.as_slice() else {
        return None;
    };
    let url = write.get("url")?.as_str()?;
    let kind = if url.contains(SIGMA) {
        Kind::Sigma
    } else if url.contains(YARA) {
        Kind::Yara
    } else {
        return None;
    };
    Some((kind, write.get("body").cloned().unwrap_or(Json::Null)))
}

/// The rule a tenant's `200` answer holds, or `None` when the answer is not a rule the auditor can
/// read: not JSON, not an object, or with no `name` and `content` text (a list page, an error
/// document). Such an answer is `unreadable`, never a rule that differs.
fn held_rule(answer: &Answer) -> Option<Json> {
    let held = answer.json()?;
    let text = |member: &str| held.get(member).and_then(Json::as_str).is_some();
    (text("name") && text("content")).then_some(held)
}

/// The first entry of a HarfangLab write's answer (`status[0]`), as [`status_entry`] decodes it
/// at the edge: whether the tenant says it stored the rule, and its text.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// `status[0].status`: `true` when the tenant stored the rule.
    pub ok: bool,
    /// The tenant's text of the entry, its compiler's message when it refused the rule.
    pub text: Option<String>,
}

/// How a HarfangLab write settled: the tenant stored the rule, or it did not, with its text.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Settled {
    /// The tenant said it stored the rule.
    Stored(Option<String>),
    /// The tenant refused the rule, or did not say it stored it.
    Refused(Option<String>),
}

/// How a create settled, from its HTTP status *http* and the answer's first entry *entry*
/// (`None` when the answer holds no readable `status[0]`): "deployed" is said only when the
/// tenant said stored (#4193). HarfangLab answers a rule its compiler refuses with HTTP 200 and
/// `status[0].status: false`, so the status alone never stores a rule.
#[verus_spec(r =>
    ensures
        r is Stored ==> (http == 200 || http == 201) && entry is Some && entry->Some_0.ok,
        (http == 200 || http == 201) && entry is Some && entry->Some_0.ok ==> r is Stored,
        entry is Some && !entry->Some_0.ok ==> r is Refused,
        entry is None ==> r is Refused,
        entry is Some ==> settled_text(r) == entry->Some_0.text,
        entry is None ==> settled_text(r) is None,
)]
pub fn settle(http: u16, entry: Option<Entry>) -> Settled {
    match entry {
        Some(entry) => {
            if entry.ok && (http == 200 || http == 201) {
                Settled::Stored(entry.text)
            } else {
                Settled::Refused(entry.text)
            }
        }
        None => Settled::Refused(None),
    }
}

/// The longest text of a refused entry a deploy result quotes: longer than the 500 characters of an
/// answer's head, so a compiler's message survives, and bounded however large the entry is.
pub const ENTRY_CHARS: usize = 2_000;

/// The entry a write's answer (a create's `POST` or an update's `PUT`) gives [`settle`], decoded
/// at the edge; `None` when there is none to read:
///
/// 1. An answer with a `status` member: the first entry of that list, `ok` its boolean `status`
///    and its text the entry itself, as the tenant wrote it, so its message is kept whatever
///    member holds it. An empty list, a `status` that is not a list, or a first entry without a
///    boolean `status` is none.
/// 2. An answer with no `status` member that is the rule echoed back, a JSON object with a
///    non-empty text `id`: the tenant holds the rule under that id, an entry that says stored,
///    with no text.
/// 3. Anything else (not JSON, a list, an object with no `id`): none, so never stored.
///
/// Which members the tenant's answer uses is not documented: rule 2 and the entry's layout are
/// what the issue records (#4193), to be checked against a tenant's recorded answers. Any
/// top-level `status` member decides, so `{"id": "x", "status": null}` is none: a choice,
/// stricter than rule 2 and unconfirmed on a tenant, which the body sent (no top-level `status`)
/// never echoes back.
///
/// The entry's text is quoted as every quoted answer is, the request's credentials masked, and
/// cut to its first [`ENTRY_CHARS`] characters.
pub fn status_entry(answer: &Answer) -> Option<Entry> {
    let body = answer.json()?;
    let Some(status) = body.get("status") else {
        let echoed = body
            .get("id")
            .and_then(Json::as_str)
            .is_some_and(|id| !id.trim().is_empty());
        return echoed.then_some(Entry {
            ok: true,
            text: None,
        });
    };
    let first = status.as_array()?.first()?;
    let ok = first.get("status")?.as_bool()?;
    Some(Entry {
        ok,
        text: Some(
            answer
                .quoted(first)
                .to_compact()
                .chars()
                .take(ENTRY_CHARS)
                .collect(),
        ),
    })
}

/// Whether a `404` answers for the rule: the JSON document `{"detail": "..."}` of a REST framework
/// that found no such object. Any other `404` (a page, an empty answer) is the route's, which
/// every rule of the tenant would read alike.
fn is_rule_not_found(answer: &Answer) -> bool {
    answer
        .json()
        .is_some_and(|body| body.get("detail").and_then(Json::as_str).is_some())
}

fn refused(
    cx: TenantContext<'_>,
    status: Option<u16>,
    message: String,
    detail: Option<String>,
) -> ConnectorError {
    ConnectorError::Refused {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message,
        detail,
        status,
    }
}

fn setup(cx: TenantContext<'_>, message: String) -> ConnectorError {
    ConnectorError::Setup {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message,
    }
}

/// The console's `url` and `api_token`, resolved: what a deploy's open and a
/// connectivity probe both start with.
fn resolve(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
    Client::new(cx).base()?;
    cx.tenant.secret("api_token").map(|_| ())
}

/// One tenant's client.
#[derive(Debug, Clone, Copy)]
pub struct Client<'a> {
    cx: TenantContext<'a>,
}

impl<'a> Client<'a> {
    /// The tenant's client; its `url` and `api_token` are read when sent.
    pub fn new(cx: TenantContext<'a>) -> Self {
        Self { cx }
    }

    fn base(&self) -> Result<String, ConnectorError> {
        Ok(self
            .cx
            .tenant
            .secret("url")?
            .expose()
            .trim_end_matches('/')
            .to_owned())
    }

    /// A request with the service's headers.
    fn request(
        &self,
        method: crate::transport::Method,
        url: &str,
    ) -> Result<crate::transport::RequestBuilder, ConnectorError> {
        let token = self.cx.tenant.secret("api_token")?;
        Ok(self
            .cx
            .http
            .request(method, url)
            .secret_header("Authorization", format!("Token {}", token.expose()))
            .header("Content-Type", "application/json"))
    }

    async fn send(
        &self,
        builder: crate::transport::RequestBuilder,
    ) -> Result<Answer, ConnectorError> {
        let request = builder
            .build()
            .map_err(|error| setup(self.cx, error.describe()))?;
        Answer::fetch(self.cx.http, request, self.cx.cancel).await
    }

    /// An answer that is not the one expected: a 401
    /// refuses the token, so the tenant ([`ConnectorError::Authentication`],
    /// #1701); a 403 is the token's permissions, any other the rule's
    /// refusal.
    fn http_error(&self, answer: &Answer, failed: &str) -> ConnectorError {
        let tenant = &self.cx.tenant.label.tenant;
        let message = match answer.status {
            401 => {
                return ConnectorError::Authentication {
                    platform: PLATFORM.to_owned(),
                    tenant: tenant.clone(),
                    message: format!(
                        "HarfangLab tenant {tenant} refused the API token (HTTP 401): check the \
                         api_token"
                    ),
                    detail: Some(answer.text()).filter(|text| !text.trim().is_empty()),
                    status: Some(answer.status),
                };
            }
            403 => format!(
                "HarfangLab tenant {tenant} forbids it (HTTP 403): check the API token's permissions"
            ),
            status => format!("{failed} on HarfangLab tenant {tenant} (HTTP {status})"),
        };
        refused(self.cx, Some(answer.status), message, Some(answer.text()))
    }

    /// The URL of the rule *rule_id* of *kind* ([`rule_path`]).
    fn rule_url(&self, kind: Kind, rule_id: &str) -> Result<String, ConnectorError> {
        let path = rule_path(kind, rule_id).map_err(|error| ConnectorError::Refused {
            platform: self.cx.tenant.label.platform.clone(),
            tenant: self.cx.tenant.label.tenant.clone(),
            message: error.to_string(),
            detail: None,
            // Never sent: the tenant answered nothing.
            status: None,
        })?;
        Ok(format!("{}{path}", self.base()?))
    }

    fn endpoint(&self, kind: Kind) -> Result<String, ConnectorError> {
        Ok(format!(
            "{}{}",
            self.base()?,
            if kind == Kind::Sigma { SIGMA } else { YARA }
        ))
    }

    /// Puts the Sigma rule *rule_id* (the rule's UUID) from its compiled *body* at its own
    /// address, and creates it with `POST` to the Sigma endpoint when the tenant answers 404.
    /// The rule is deployed only when the answer says the tenant stored it ([`settle`] of
    /// [`status_entry`], for the `PUT` and the `POST` alike): a `200` whose `status[0]` says
    /// `false` is the tenant's refusal, with its text (#4193). A YARA file is not addressed by
    /// uuid ([`yara`]).
    pub async fn put_sigma_rule(&self, rule_id: &str, body: &[u8]) -> Result<(), ConnectorError> {
        let endpoint = self.endpoint(Kind::Sigma)?;
        let put = self
            .send(
                self.request(
                    crate::transport::Method::PUT,
                    &self.rule_url(Kind::Sigma, rule_id)?,
                )?
                .body(body.to_vec()),
            )
            .await?;
        let answer = if put.status == 404 {
            self.send(
                self.request(crate::transport::Method::POST, &endpoint)?
                    .body(body.to_vec()),
            )
            .await?
        } else {
            put
        };
        let settled = settle(answer.status, status_entry(&answer));
        self.stored(&answer, "the Sigma rule", settled)
    }

    /// `Ok` when a write's *answer* says the tenant stored *what* (*settled*).
    fn stored(&self, answer: &Answer, what: &str, settled: Settled) -> Result<(), ConnectorError> {
        match settled {
            Settled::Stored(_) => Ok(()),
            // A refusal of the transport's own (a 401, a 403, a 400) is told as such.
            Settled::Refused(_) if !matches!(answer.status, 200 | 201) => {
                Err(self.http_error(answer, &format!("Could not create or update {what}")))
            }
            Settled::Refused(text) => Err(self.not_stored(answer, what, text)),
        }
    }

    /// The error of a `200` or `201` that does not say the tenant stored the rule: its
    /// `status[0]` refused it (*text*, the entry), or the answer holds no such entry.
    fn not_stored(&self, answer: &Answer, what: &str, text: Option<String>) -> ConnectorError {
        let tenant = &self.cx.tenant.label.tenant;
        let message = if text.is_some() {
            format!(
                "HarfangLab tenant {tenant} refused {what} (HTTP {}): its answer's status[0] \
                 is false",
                answer.status
            )
        } else {
            format!(
                "HarfangLab tenant {tenant} did not say it stored {what} (HTTP {}): its answer \
                 has no status[0] entry",
                answer.status
            )
        };
        let detail = text.or_else(|| Some(answer.text_head(500)).filter(|text| !text.is_empty()));
        refused(self.cx, Some(answer.status), message, detail)
    }

    /// Reads the rule *rule_id* of *kind* at its own address ([`rule_path`]): the one request a
    /// drift check makes, whose answer the caller reads.
    pub async fn read_rule(&self, kind: Kind, rule_id: &str) -> Result<Answer, ConnectorError> {
        let url = self.rule_url(kind, rule_id)?;
        self.send(self.request(crate::transport::Method::GET, &url)?)
            .await
    }

    /// The Sigma rule of the uuid *rule_id* left on the tenant, read once after a YARA write
    /// ([`leftover`]), never sent again whatever the tenant answers: a 429, a 5xx or a dropped
    /// connection is the check skipped (harfanglab-1.0 1.20). A read that fails shows none:
    /// the check never fails a rule.
    pub async fn leftover_sigma_rule(&self, rule_id: &str) -> Option<Leftover> {
        let url = self.rule_url(Kind::Sigma, rule_id).ok()?;
        let request = self
            .request(crate::transport::Method::GET, &url)
            .ok()?
            .build()
            .ok()?;
        let once = self.cx.http.with_retry(crate::retry::RetryPolicy::none());
        let answer = Answer::fetch(&once, request, self.cx.cancel).await.ok()?;
        leftover(
            answer.status,
            &answer.body,
            sigma_source(self.cx).as_deref(),
        )
    }

    /// The `DELETE` of the rule of *kind* *permit* is for.
    async fn send_delete(
        &self,
        kind: Kind,
        permit: DeletePermit,
    ) -> Result<Answer, ConnectorError> {
        let url = self.rule_url(kind, &permit.spend())?;
        self.send(self.request(crate::transport::Method::DELETE, &url)?)
            .await
    }

    /// Deletes the rule of *kind* *permit* is for: a 200 or 204 deleted it, and
    /// the vendor's own 404 says the tenant does not hold it ([`Deletion`]).
    pub async fn delete_rule(
        &self,
        kind: Kind,
        permit: DeletePermit,
    ) -> Result<Deletion, ConnectorError> {
        let rule_id = permit.id().to_owned();
        let answer = self.send_delete(kind, permit).await?;
        if matches!(answer.status, 200 | 204) {
            return Ok(Deletion::Deleted);
        }
        // Only the vendor's own "no such rule" is already gone; any other 404
        // (a page, an empty answer) is the route's.
        if answer.status == 404 && is_rule_not_found(&answer) {
            return Ok(Deletion::confirmed_gone(answer.earlier_copy_may_have_run));
        }
        Err(self.http_error(&answer, &format!("Could not delete rule {rule_id}")))
    }

    /// One read of the Sigma rules, a page of one (`opentide doctor --live`, #4217): the
    /// tenant's `connectivity`. The YARA files are read by the setup check
    /// ([`Prober::audit`]), where a token that may not read them is a warning: a workspace may
    /// deploy Sigma rules alone (until a check per source, #4207). Nothing is written.
    pub async fn probe(&self) -> Result<(), ConnectorError> {
        let answer = self.read_one(Kind::Sigma).await?;
        probe_verdict(
            PLATFORM,
            &self.cx.tenant.label.tenant,
            "reading the Sigma rules",
            answer.status,
        )
    }

    /// A read of a page of one rule of *kind*.
    async fn read_one(&self, kind: Kind) -> Result<Answer, ConnectorError> {
        let url = format!("{}?limit=1", self.endpoint(kind)?);
        self.send(self.request(crate::transport::Method::GET, &url)?)
            .await
    }

    /// Whether the token may read the YARA files (#4217): a read of one, refused (`401`,
    /// `403`) as the warning `harfanglab_yara_unreadable`. Any other status that is not `2xx`
    /// fails the check.
    async fn yara_access(&self) -> Result<Option<SetupFinding>, ConnectorError> {
        let read = self.read_one(Kind::Yara).await?;
        if matches!(read.status, 401 | 403) {
            return Ok(Some(yara_unreadable(read.status)));
        }
        probe_verdict(
            PLATFORM,
            &self.cx.tenant.label.tenant,
            "reading the YARA files",
            read.status,
        )?;
        Ok(None)
    }

    /// What the `OPTIONS` answer of the endpoint of *kind* says of the token's permission to
    /// write there (#4217, [`write_confirmed`]). A server error (`5xx`) or a refused token
    /// (`401`) fails the check; any other answer without a `POST` action is the warning
    /// `harfanglab_write_unconfirmed`, worded by what the tenant answered.
    async fn write_access(&self, kind: Kind) -> Result<Option<SetupFinding>, ConnectorError> {
        let answer = self.options(kind).await?;
        if answer.status == 401 || answer.status >= 500 {
            return Err(self.http_error(
                &answer,
                &format!("Could not read the OPTIONS of the {}", kind_rules(kind)),
            ));
        }
        Ok((!write_confirmed(&answer)).then(|| write_unconfirmed(kind, &answer)))
    }

    /// A read of the source *id* of *kind*, at `SigmaSource/{id}/` or `YaraSource/{id}/`. Nothing
    /// is written.
    async fn read_source(&self, kind: Kind, id: &str) -> Result<Answer, ConnectorError> {
        let segment = opentide_compile::path::seg(id).map_err(|error| ConnectorError::Refused {
            platform: self.cx.tenant.label.platform.clone(),
            tenant: self.cx.tenant.label.tenant.clone(),
            message: error.to_string(),
            detail: None,
            // Never sent: the tenant answered nothing.
            status: None,
        })?;
        let endpoint = match kind {
            Kind::Sigma => SIGMA_SOURCE,
            Kind::Yara => YARA_SOURCE,
        };
        let url = format!("{}{endpoint}{segment}/", self.base()?);
        self.send(self.request(crate::transport::Method::GET, &url)?)
            .await
    }

    /// Whether the source of *kind* the tenant setup names is a source of that kind on the
    /// tenant (platform-harfanglab 1.37, Doctor; #4217). A kind with no source is not checked:
    /// validation reports it. A missing source is the error `harfanglab_source_missing`, and the
    /// same id is then read at the other kind's endpoint to name a source of the other kind;
    /// any answer that neither shows the source nor says it is missing is the warning
    /// `harfanglab_source_unchecked`.
    async fn source_access(&self, kind: Kind) -> Result<Option<SetupFinding>, ConnectorError> {
        let Some((key, id)) = source_key(self.cx, kind) else {
            return Ok(None);
        };
        let answer = self.read_source(kind, &id).await?;
        Ok(match source_read(&answer) {
            SourceRead::Found => None,
            SourceRead::Unchecked => Some(source_unchecked(kind, key, &id, answer.status)),
            SourceRead::Missing => {
                let other = match kind {
                    Kind::Sigma => Kind::Yara,
                    Kind::Yara => Kind::Sigma,
                };
                // Only a source found there names the mistake: no answer of this read fails
                // the check, which has its finding already.
                let of_other = self
                    .read_source(other, &id)
                    .await
                    .is_ok_and(|answer| source_read(&answer) == SourceRead::Found);
                Some(source_missing(kind, key, &id, of_other))
            }
        })
    }

    /// The `OPTIONS` answer of the endpoint of *kind*: a read, which lists the methods the
    /// token may use there (#4217). Nothing is written.
    pub async fn options(&self, kind: Kind) -> Result<Answer, ConnectorError> {
        let url = self.endpoint(kind)?;
        self.send(self.request(crate::transport::Method::OPTIONS, &url)?)
            .await
    }

    /// A telemetry search answered with *answer*, not a `200`: a `401` or a
    /// `403` is the token's ([`crate::error::refuses_credential`]), any other
    /// a refusal of the search.
    fn search_failure(&self, answer: &Answer) -> ConnectorError {
        let tenant = &self.cx.tenant.label.tenant;
        let status = answer.status;
        let detail = answer
            .not_json_detail()
            .or_else(|| Some(answer.text_head(500)).filter(|text| !text.is_empty()));
        if crate::error::refuses_credential(status) {
            let said = detail
                .map(|detail| format!(": {detail}"))
                .unwrap_or_default();
            return ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(status),
                format!(
                    "HarfangLab tenant {tenant} refused the telemetry search (HTTP {status}): \
                     check the API token and its permissions{said}"
                ),
            );
        }
        refused(
            self.cx,
            Some(status),
            format!("HarfangLab refused the telemetry search on {tenant} (HTTP {status})"),
            detail,
        )
    }

    /// A telemetry search: the source's filters, the window, newest first, one row past
    /// the limit.
    pub async fn telemetry(
        &self,
        source: &str,
        filters: &[(String, String)],
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        let path = TELEMETRY_SOURCES
            .iter()
            .find(|(name, _)| *name == source)
            .map_or("", |(_, path)| path);
        // A filter the runner sets itself is refused, never dropped: the window and the limit
        // are the command's options.
        if let Some((field, _)) = filters.iter().find(|(field, _)| is_reserved(source, field)) {
            return Err(refused(
                self.cx,
                None,
                TelemetryQueryError::Reserved(field.clone()).to_string(),
                None,
            ));
        }
        if let Some((field, _)) = filters.iter().find(|(field, _)| is_ignored_lookup(field)) {
            return Err(refused(
                self.cx,
                None,
                TelemetryQueryError::IgnoredLookup(field.clone()).to_string(),
                None,
            ));
        }
        let params = search_params(
            source,
            filters,
            &TimeWindow::utc_z(request.window.start),
            &TimeWindow::utc_z(request.window.end),
            request.limit,
        );
        let url = format!(
            "{}{path}?{}",
            self.base()?,
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs(params)
                .finish()
        );
        let answer = self
            .send(
                self.request(crate::transport::Method::GET, &url)?
                    .timeout(request.timeout),
            )
            .await?;
        let tenant = &self.cx.tenant.label.tenant;
        if answer.status != 200 {
            return Err(self.search_failure(&answer));
        }
        let Some(Found {
            rows,
            count,
            filters: listed,
        }) = search_of(&answer)
        else {
            return Err(crate::completeness::not_understood(
                PLATFORM,
                tenant,
                format!("HarfangLab did not answer the telemetry search on {tenant} with JSON"),
                answer.not_json_detail(),
            ));
        };
        if crate::completeness::listing(&answer.body, "/results", serde_json::Value::is_object)
            .is_none()
        {
            return Err(crate::completeness::unanswered(
                PLATFORM,
                tenant,
                "HarfangLab",
            ));
        }
        let mut warnings = self.confirm_filters(source, filters, listed);
        if rows.is_empty() {
            warnings.extend(starred(filters));
        }
        let truncated =
            rows.len() > request.limit || count.is_some_and(|count| count > request.limit);
        let kept: Vec<Row> = rows.into_iter().take(request.limit).collect();
        Ok(QueryOutcome {
            columns: columns_of(&kept),
            rows: kept,
            truncated,
            warnings,
            // A telemetry search has no signal of an incomplete answer
            // opentide knows.
            completeness: Completeness::Complete,
            vendor_query_id: None,
            sent: None,
            language: Some("telemetry".to_owned()),
        })
    }

    /// The warnings a search of *source* answered with the *listed* filters carries for the
    /// *filters* given ([`check_filters`]): none when each is listed, one naming those the
    /// tenant's wildcard list lacks, one naming them all when the answer lists none. Never a
    /// refusal: the list is not every filter the tenant takes (#4216).
    fn confirm_filters(
        &self,
        source: &str,
        filters: &[(String, String)],
        listed: Option<Vec<String>>,
    ) -> Vec<String> {
        let tenant = &self.cx.tenant.label.tenant;
        match check_filters(filters, listed.as_deref()) {
            FilterCheck::Listed => Vec::new(),
            // The list is not every filter the tenant takes (`pid` works unlisted, #4216): a
            // filter it lacks is a warning, never a refusal.
            FilterCheck::NotListed(missing) => vec![format!(
                "HarfangLab's {source} telemetry on {tenant} does not list the filter{} {} among \
                 its wildcard filters: HarfangLab answers rows unfiltered by a filter it does not \
                 know, so check that the rows match",
                if missing.len() == 1 { "" } else { "s" },
                missing.join(", ")
            )],
            FilterCheck::Unlisted(names) => vec![format!(
                "HarfangLab did not list the {source} telemetry's filters on {tenant}: {} could \
                 not be confirmed, and HarfangLab answers rows unfiltered by a filter it does not \
                 know",
                names.join(", ")
            )],
        }
    }
}

/// Whether an endpoint's `OPTIONS` *answer* confirms the token may write there: a `2xx` whose
/// JSON object has an `actions` object with a `POST` member, which Django REST Framework's
/// metadata lists only for a user allowed to create (#4217). Anything else confirms nothing,
/// and denies nothing either.
pub fn write_confirmed(answer: &Answer) -> bool {
    (200..300).contains(&answer.status)
        && answer.json().is_some_and(|body| match body.get("actions") {
            Some(Json::Object(actions)) => actions.contains_key("POST"),
            _ => false,
        })
}

/// The rules of *kind* as a sentence names them.
fn kind_rules(kind: Kind) -> &'static str {
    if kind == Kind::Sigma {
        "Sigma rules"
    } else {
        "YARA files"
    }
}

/// The finding of a write permission the tenant's `OPTIONS` *answer* on the endpoint of *kind*
/// does not confirm: a warning, since a tenant may not list its actions at all. A `2xx` lists
/// no `POST` action; any other answer is named by its status.
fn write_unconfirmed(kind: Kind, answer: &Answer) -> SetupFinding {
    let rules = kind_rules(kind);
    let status = answer.status;
    let why = if (200..300).contains(&status) {
        format!("the tenant's OPTIONS answer (HTTP {status}) lists no POST action")
    } else {
        format!("OPTIONS answered HTTP {status}")
    };
    SetupFinding {
        code: opentide_core::codes::HARFANGLAB_WRITE_UNCONFIRMED,
        error: false,
        message: format!("the API token's permission to write {rules} is not confirmed: {why}"),
    }
}

/// The source kind as a sentence names it.
const fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Sigma => "Sigma",
        Kind::Yara => "YARA",
    }
}

/// The finding of a source key *key* = *id* that names no source of *kind* on the tenant: an
/// error, since a deploy of that kind to it is refused. *of_other* when the id is a source of
/// the other kind, which the finding names with the key to set it as. The deprecated
/// `source_id`, a source of the other kind, is a warning naming the kind's own key instead: a
/// workspace of the other kind alone deploys with it.
fn source_missing(kind: Kind, key: &str, id: &str, of_other: bool) -> SetupFinding {
    let (name, rules) = (kind_name(kind), kind_rules(kind));
    let mut message = format!(
        "{key} = \"{id}\" names no {name} source on the tenant: a deploy of {rules} to it would \
         be refused"
    );
    if of_other {
        let other = match kind {
            Kind::Sigma => Kind::Yara,
            Kind::Yara => Kind::Sigma,
        };
        message.push_str(&format!(
            "; it is a {} source, which {} names",
            kind_name(other),
            own_source_key(other)
        ));
    }
    // The deprecated `source_id` stands for both kinds, so a tenant with one kind's source in it
    // always misses at the other kind's endpoint: a workspace of that one kind deploys fine, so
    // it is a warning naming the kind's own key (#4217 review).
    let shared = key == "source_id" && of_other;
    if shared {
        message.push_str(&format!("; set {} for {rules}", own_source_key(kind)));
    }
    SetupFinding {
        code: opentide_core::codes::HARFANGLAB_SOURCE_MISSING,
        error: !shared,
        message,
    }
}

/// The finding of a source of *kind*, *key* = *id*, whose read answered *status*, which neither
/// shows it nor says it is missing: a warning, never a pass.
fn source_unchecked(kind: Kind, key: &str, id: &str, status: u16) -> SetupFinding {
    SetupFinding {
        code: opentide_core::codes::HARFANGLAB_SOURCE_UNCHECKED,
        error: false,
        message: format!(
            "the {} source {key} = \"{id}\" could not be checked: reading it answered HTTP {status}",
            kind_name(kind)
        ),
    }
}

/// The finding of a token that may not read the YARA files (*status* `401` or `403`): a
/// warning, since a workspace may deploy Sigma rules alone; a deploy of YARA rules with it is
/// refused.
fn yara_unreadable(status: u16) -> SetupFinding {
    SetupFinding {
        code: opentide_core::codes::HARFANGLAB_YARA_UNREADABLE,
        error: false,
        message: format!(
            "the API token may not read YARA files (HTTP {status}): a deploy of YARA rules with \
             it would be refused"
        ),
    }
}

/// What a telemetry search answers.
#[derive(Default, Deserialize)]
struct Search {
    /// The events found, the objects among them.
    #[serde(default, deserialize_with = "lenient")]
    results: Vec<Lenient<Option<Object>>>,
    /// How many there are in all.
    #[serde(default)]
    count: Member,
    /// The names of the filters the source takes.
    #[serde(default)]
    filters: Member,
}

/// A telemetry search's answer, read.
struct Found {
    /// The objects among its `results`, flattened into rows.
    rows: Vec<Row>,
    /// The `count` of everything it found, when it is a non-negative integer.
    count: Option<usize>,
    /// The names its `filters` lists, when it is an array of strings.
    filters: Option<Vec<String>>,
}

/// What a telemetry search answers ([`Found`]); `None` when the answer is not JSON.
fn search_of(answer: &Answer) -> Option<Found> {
    let search: Search = answer.read()?;
    let rows = search
        .results
        .iter()
        .filter_map(|result| result.0.as_ref())
        .map(flatten)
        .collect();
    let count = match search.count.get() {
        Some(Json::Int(count)) => usize::try_from(*count).ok(),
        _ => None,
    };
    // `filters` is an object whose `wildcard` lists filter names (#4216, recorded on a 6.3.25
    // tenant); it is not every filter the tenant takes (`pid` works and is not listed).
    let filters = match search.filters.get() {
        Some(Json::Object(filters)) => match filters.get("wildcard") {
            Some(Json::Array(names)) => names
                .iter()
                .map(|name| match name {
                    Json::Str(name) => Some(name.clone()),
                    _ => None,
                })
                .collect(),
            _ => None,
        },
        _ => None,
    };
    Some(Found {
        rows,
        count,
        filters,
    })
}

/// Why a telemetry query is refused: its text is the refusal a query run
/// reports.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TelemetryQueryError {
    /// The text holds every private-use character, so none can stand in for
    /// a backslash.
    #[error("cannot read the telemetry query: it holds every private-use character")]
    Unreadable,
    /// A quotation is not closed.
    #[error("cannot read the telemetry query: No closing quotation")]
    UnclosedQuotation,
    /// The query is empty or starts with a word that is no telemetry source.
    #[error("a HarfangLab query starts with a telemetry source")]
    NoSource,
    /// A word after the source that is not `field=value`.
    #[error("'{0}' is not a field=value filter")]
    NotAFilter(String),
    /// A field the command's own options set.
    #[error("{0} is set from --since, --from, --to and --limit")]
    Reserved(String),
    /// A field given twice: one of its values would be dropped (#4216).
    #[error("{0} is given twice: give each field once")]
    Repeated(String),
    /// A text lookup HarfangLab ignores, answering rows it does not select (#4216).
    #[error(
        "{0} uses a lookup HarfangLab ignores (__icontains, __contains, __startswith, __in, \
         __regex): it would answer rows the lookup does not select; give the exact value"
    )]
    IgnoredLookup(String),
}

/// `(source, filters)` of `SOURCE field=value ...` (`parse_telemetry_query`).
///
/// The words are split as a shell splits them (the `shlex` crate): quotes
/// group, and a backslash is part of the word, as in a Windows path, not an
/// escape. A word that starts with `#` starts a comment.
///
/// # Errors
///
/// [`TelemetryQueryError`]: why the text is no source with filters.
pub fn parse_telemetry_query(
    text: &str,
) -> Result<(String, Vec<(String, String)>), TelemetryQueryError> {
    // shlex reads a backslash as an escape; a private-use character the
    // text does not hold stands in for each one while it splits.
    let stand_in = ('\u{E000}'..='\u{F8FF}')
        .find(|candidate| !text.contains(*candidate))
        .ok_or(TelemetryQueryError::Unreadable)?;
    let words = shlex::split(&text.replace('\\', &stand_in.to_string()))
        .ok_or(TelemetryQueryError::UnclosedQuotation)?;
    let words: Vec<String> = words
        .into_iter()
        .map(|word| word.replace(stand_in, "\\"))
        .collect();
    let Some((first, rest)) = words.split_first() else {
        return Err(TelemetryQueryError::NoSource);
    };
    let source = first.to_lowercase();
    if !TELEMETRY_SOURCES.iter().any(|(name, _)| *name == source) {
        return Err(TelemetryQueryError::NoSource);
    }
    let mut filters: Vec<(String, String)> = Vec::new();
    for word in rest {
        let Some((field, value)) = word.split_once('=').filter(|(field, _)| !field.is_empty())
        else {
            return Err(TelemetryQueryError::NotAFilter(word.clone()));
        };
        if is_reserved(&source, field) {
            return Err(TelemetryQueryError::Reserved(field.to_owned()));
        }
        if is_ignored_lookup(field) {
            return Err(TelemetryQueryError::IgnoredLookup(field.to_owned()));
        }
        // A field named twice is refused: keeping one value would drop the other.
        if filters.iter().any(|(known, _)| known == field) {
            return Err(TelemetryQueryError::Repeated(field.to_owned()));
        }
        filters.push((field.to_owned(), value.to_owned()));
    }
    Ok((source, filters))
}

/// The sources a query may name, as a refusal's detail lists them.
pub fn sources_detail() -> String {
    let names: Vec<&str> = TELEMETRY_SOURCES.iter().map(|(name, _)| *name).collect();
    format!("one of: {}; then field=value filters", names.join(", "))
}

/// The platform: a deployer of Sigma rules and YARA files, each to the
/// endpoint of its own kind, and the telemetry runner. No live validator.
#[derive(Debug, Default)]
pub struct HarfangLab {
    /// The YARA listing of each tenant one drift run reads.
    listings: yara::Cache,
}

impl Prober for HarfangLab {
    /// Resolves the console's `url` and `api_token` as a deploy does, then reads one Sigma rule
    /// (`GET <url>/api/data/threat_intelligence/SigmaRule/?limit=1`). HarfangLab has no sign-in
    /// of its own: the token is the credential. The YARA files are the setup check's.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            resolve(cx)?;
            Client::new(cx).probe().await
        })
    }

    /// The token's access to each kind's endpoint: a read of the YARA files
    /// (`.../YaraFile/?limit=1`) first, then an `OPTIONS` read of the Sigma rules' endpoint and,
    /// unless the YARA read was refused, of the YARA files' endpoint. Nothing is written, so the
    /// check changes nothing on the tenant.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Vec<SetupFinding>>, crate::connector::DeployError>> {
        Box::pin(async move {
            let client = Client::new(cx);
            let fail = crate::connector::DeployError::from;
            // The read comes first, so its failure never drops a warning already found.
            let unreadable = client.yara_access().await.map_err(fail)?;
            let mut found: Vec<SetupFinding> = client
                .write_access(Kind::Sigma)
                .await
                .map_err(fail)?
                .into_iter()
                .collect();
            let yara_readable = unreadable.is_none();
            match unreadable {
                Some(finding) => found.push(finding),
                None => found.extend(client.write_access(Kind::Yara).await.map_err(fail)?),
            }
            // Then each source the tenant setup names (#4217); not the YARA source when the
            // token may not read YARA files.
            found.extend(client.source_access(Kind::Sigma).await.map_err(fail)?);
            if yara_readable {
                found.extend(client.source_access(Kind::Yara).await.map_err(fail)?);
            }
            Ok(Some(found))
        })
    }
}

impl Deployer for HarfangLab {
    /// The staging copy of a closed pull request, read by its recorded id and deleted only
    /// once it is the file or rule asked for, of the tenant's own source of its kind and, for a
    /// YARA file that is not `displaced`, carrying its rule's marker.
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, crate::connector::DeployError>> {
        Box::pin(retire::retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }

    /// The console's `url` and `api_token`: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { resolve(cx) })
    }

    /// A run's state for the tenant: its YARA listing, empty until a rule needs it
    /// ([`yara::tenant_state`]).
    fn begin<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<crate::connector::TenantState, crate::connector::DeployError>> {
        Box::pin(async move { self.open(cx).await.map(|()| yara::tenant_state()) })
    }

    /// By the kind *request*'s body names, its body
    /// `{"kind": "Sigma" | "YARA", "rule": <the compiled rule>}`
    /// (`opentide_compile::harfanglab::request_body`; a delete's names the
    /// kind alone).
    ///
    /// A Sigma rule is addressed by its UUID (`rule_id`): put, created on a 404, or deleted.
    /// Nothing is kept in deployment state. A YARA file is addressed by the id the tenant gave
    /// it, and found by its marker when the request has none ([`DeployRequest::adopt`]) or the
    /// recorded one is gone ([`yara`]).
    ///
    /// After a YARA write or delete, one read of the Sigma rule of the same uuid
    /// ([`Client::leftover_sigma_rule`]): a change of kind leaves the Sigma rule live, so the
    /// tenant's own is the warning [`RULE_LEFTOVER`] and another source's an event of that
    /// name. It never fails the rule and never deletes (harfanglab-1.0 1.20, #4224). A rule
    /// retired or disabled in the merge that changed its kind leaves that Sigma rule too
    /// (#4894, #5506).
    ///
    /// After a Sigma write or delete, the run's complete YARA listing, when there is
    /// one, names the files that carry the rule's marker ([`leftover_yara::report`]). It never
    /// lists, never fails the rule and never deletes (harfanglab-1.0 1.23, #4369).
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        Box::pin(async move {
            let client = Client::new(cx);
            let (kind, rule) = read_request(request)?;
            if kind == Kind::Yara {
                let uuid = request.uuid.as_deref().unwrap_or(&request.rule_id);
                return match yara::deploy(cx, request, &rule).await {
                    Ok(mut done) => {
                        leftover_sigma(cx, uuid, &mut done).await;
                        Ok(done)
                    }
                    // A rule retired (#4894) or disabled (#5506) before its
                    // file was ever sent finds no file, and its Sigma rule
                    // may still run.
                    Err(mut error) if error.failure.code == crate::deploy::adopt::MISSING => {
                        let partial = error.partial.take();
                        let mut done = partial
                            .map_or_else(|| DeployOutcome::new(None, request.operation), |p| *p);
                        leftover_sigma(cx, uuid, &mut done).await;
                        Err(error.with_partial(done))
                    }
                    Err(error) => Err(error),
                };
            }
            // A delete of a rule the tenant does not hold deleted nothing:
            // the sender skips it ([`RULE_GONE`]), it is not a delete.
            let mut gone = false;
            if request.operation == Operation::Delete {
                // A Sigma rule's id is the rule's uuid, the address opentide derives.
                let id = request.rule_id.as_str();
                let permit = match request.cleared().permit(id, Identity::Proven) {
                    Ok(permit) => permit,
                    Err(why) => {
                        let tenant = &cx.tenant.label.tenant;
                        return kept_delete("HarfangLab rule", id, (tenant, None), why);
                    }
                };
                gone = client.delete_rule(kind, permit).await? == Deletion::AlreadyGone;
            } else {
                client.put_sigma_rule(&request.rule_id, &rule).await?;
            }
            // A YARA file of this uuid in the run's listing (harfanglab-1.0 1.23, #4369).
            let (warnings, left) = leftover_yara::report(cx, request);
            let mut events = Vec::new();
            if gone {
                events.push(crate::connector::DeployEvent::new(
                    crate::connector::RULE_GONE,
                ));
            }
            events.extend(left);
            Ok(DeployOutcome {
                id_change: None,
                sysdig: None,
                sysdig_beside: None,
                events,
                remote_id: None,
                operation: request.operation,
                warnings,
                released: false,
            })
        })
    }
}

/// What the warning [`RULE_LEFTOVER`] says of a rule or file of the *old* kind after
/// *operation* on the rule's *new* one.
fn left_live(operation: Operation, old: &str, new: &str) -> String {
    let ended = match operation {
        Operation::Delete => "retired",
        Operation::Disable => "disabled",
        _ => {
            return format!(
                "a change of kind leaves the old {old} live. Delete it on the tenant if the \
                 {new} replaces it; deploy never deletes it"
            );
        }
    };
    format!(
        "the rule is {ended}, and a change of kind left the old {old} live, where it may \
         still detect. Delete it on the tenant too; deploy never deletes it"
    )
}

/// Adds to *done* what one read of the Sigma rule of *uuid* says after a YARA write or delete,
/// or a disable that found no file ([`Client::leftover_sigma_rule`], harfanglab-1.0 1.20, 1.49).
async fn leftover_sigma(cx: TenantContext<'_>, uuid: &str, done: &mut DeployOutcome) {
    match Client::new(cx).leftover_sigma_rule(uuid).await {
        Some(Leftover::Owned) => done.warnings.push(crate::connector::DeployWarning::new(
            RULE_LEFTOVER,
            format!(
                "HarfangLab tenant {} still holds the Sigma rule {uuid}, of this YARA rule's \
                 uuid: {}",
                cx.tenant.label.tenant,
                left_live(done.operation, "rule", "YARA file")
            ),
        )),
        Some(Leftover::Foreign) => done
            .events
            .push(crate::connector::DeployEvent::new(RULE_LEFTOVER).with_field("sigma_rule", uuid)),
        None => {}
    }
}

/// The kind a request's body names and the rule it carries, byte for byte
/// as compiled: `{"kind": "Sigma" | "YARA", "rule": {...}}`, a delete's
/// without `rule`. Any other body fails the rule ([`REQUEST_INVALID`]).
fn read_request(request: &DeployRequest) -> Result<(Kind, Vec<u8>), crate::connector::DeployError> {
    let invalid = |reason: &str| {
        crate::connector::DeployError::rule(crate::connector::DeployFailure::new(
            REQUEST_INVALID,
            format!(
                "A HarfangLab deploy request's body is {{\"kind\": \"Sigma\" or \"YARA\", \"rule\": \
                 <the compiled rule>}}: {reason}"
            ),
        ))
    };
    if request.body.is_empty() {
        return Err(invalid(
            "it is empty; a HarfangLab delete names its kind too: {\"kind\": \"Sigma\" or \"YARA\"}",
        ));
    }
    let fields: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
        serde_json::from_slice(&request.body).map_err(|_| invalid("not JSON"))?;
    let kind = match fields.get("kind") {
        None => return Err(invalid("no kind")),
        Some(kind) => serde_json::from_str::<String>(kind.get())
            .ok()
            .and_then(|kind| Kind::parse(&kind))
            .ok_or_else(|| invalid("kind is not \"Sigma\" or \"YARA\""))?,
    };
    let rule = match fields.get("rule").map(|rule| rule.get()) {
        Some(rule) if rule != "null" => rule.as_bytes().to_vec(),
        _ if request.operation == Operation::Delete => Vec::new(),
        _ => return Err(invalid("no rule")),
    };
    Ok((kind, rule))
}

impl QueryRunner for HarfangLab {
    /// A telemetry search; a query that names no source, or a filter that is
    /// not `field=value`, is refused before any request.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move {
            let (source, filters) = parse_telemetry_query(&request.text).map_err(|error| {
                let detail = (error == TelemetryQueryError::NoSource).then(sources_detail);
                // Refused before any request: no answer.
                refused(cx, None, error.to_string(), detail)
            })?;
            cx.tenant.secret("url")?;
            cx.tenant.secret("api_token")?;
            Client::new(cx).telemetry(&source, &filters, request).await
        })
    }
}

impl Platform for HarfangLab {
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn prober(&self) -> Option<&dyn Prober> {
        Some(self)
    }

    fn live_validator(&self) -> Option<&dyn crate::connector::LiveValidator> {
        Some(self)
    }

    fn query_runner(&self) -> Option<&dyn QueryRunner> {
        Some(self)
    }

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }

    /// Its YARA files are found by their marker ([`yara`]); a Sigma rule's request never adopts.
    fn adopts_by_marker(&self) -> bool {
        true
    }
}

impl HarfangLab {
    /// A YARA file read back (harfanglab-1.0, "Drift read-back"): at the id deployment state
    /// records, or, with none (`rule_id` is the rule's uuid, which the tenant never keeps as a
    /// file's id) or with a recorded id the tenant answers `404` for and lists in no source, at
    /// the one file the lookup by marker finds. No file found is `missing`, or `in_sync` for a
    /// rule expected disabled or removed; several, or a listing that is not complete, are
    /// `unreadable` with the code as reason, and so is a recorded id answered `404` that the
    /// listing still holds. Drift writes nothing and records no id.
    async fn audit_yara(
        &self,
        cx: TenantContext<'_>,
        request: &crate::connector::AuditRequest,
    ) -> Result<crate::connector::Audit, crate::connector::AuditError> {
        use crate::connector::{Audit, AuditError, AuditFailure, AuditState, Expect};
        let client = Client::new(cx);
        let read = |answer: &Answer| match answer.status {
            200 => held_rule(answer)
                .map(Some)
                .ok_or(AuditError::new(AuditFailure::Unreadable)),
            404 if is_rule_not_found(answer) => Ok(None),
            404 => Err(AuditError::with_status(AuditFailure::Route, 404)),
            status => Err(AuditError::answered(status)),
        };
        let uuid = request.uuid.as_deref();
        let cache = &self.listings;
        let source = yara::drift_source(cx)?;
        if uuid != Some(request.rule_id.as_str()) {
            let answer = client.read_rule(Kind::Yara, &request.rule_id).await?;
            if let Some(held) = read(&answer)? {
                return Ok(audit_held(request, Some(&held)));
            }
            yara::drift_gone(client, cache, source.as_deref(), &request.rule_id).await?;
        }
        let Some(uuid) = uuid else {
            return Err(AuditError::coded(yara::RULE_LOOKUP_FAILED));
        };
        match yara::drift_find(client, cache, source.as_deref(), uuid).await? {
            yara::Found::Nothing if request.expect == Expect::Present && request.disabled => {
                Ok(Audit {
                    found: None,
                    state: AuditState::InSync,
                    differences: Vec::new(),
                    held: None,
                })
            }
            yara::Found::Nothing => Ok(audit_held(request, None)),
            yara::Found::One(id) => {
                let answer = client.read_rule(Kind::Yara, &id).await?;
                // Listed, then gone: which file holds the rule is not known.
                let held = read(&answer)?.ok_or(AuditError::coded(yara::RULE_LOOKUP_FAILED))?;
                Ok(Audit {
                    found: Some(id),
                    ..audit_held(request, Some(&held))
                })
            }
        }
    }
}

/// Whether the tenant names a YARA source: `yara_source_id`, or the deprecated `source_id`
/// (`yara::yara_source`). A key that cannot be read counts as named: the read reports it.
/// `opentide drift` skips a YARA rule to disable or delete with no recorded id on a tenant that
/// names none, as deploy sends it nothing there (harfanglab-1.0, "YARA files").
#[must_use]
pub fn names_yara_source(cx: TenantContext<'_>) -> bool {
    !matches!(yara::yara_source(cx), Ok(None))
}

impl crate::connector::Auditor for HarfangLab {
    /// Forgets every tenant's YARA listing: a run never answers with an older run's.
    fn begin_run(&self) {
        self.listings.clear();
    }

    /// `GET` of the rule at its kind's endpoint ([`rule_path`]), and the verdict of
    /// [`unchanged`]: a Sigma rule by its uuid, a YARA file by its recorded id or its marker
    /// (`audit_yara`, which settles a YARA `404` by the listing). A Sigma `404` that names the
    /// rule (`is_rule_not_found`) is a missing rule; any other is the route's. A `200` that is
    /// no rule (`held_rule`) is unreadable.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            use crate::connector::{AuditError, AuditFailure, Expect};
            let unreadable = AuditError::new(AuditFailure::Unreadable);
            // A YARA deletion with no recorded id has no write (`[]`): it names no kind.
            let (kind, rule) = match expectation(&request.body) {
                Some(found) => found,
                None if request.expect == Expect::Absent => (Kind::Yara, Json::Null),
                None => return Err(unreadable),
            };
            if request.expect == Expect::Present && rule.as_object().is_none() {
                return Err(unreadable);
            }
            if kind == Kind::Yara {
                return self.audit_yara(cx, request).await;
            }
            let answer = Client::new(cx).read_rule(kind, &request.rule_id).await?;
            let held = match answer.status {
                200 => Some(held_rule(&answer).ok_or(unreadable)?),
                404 if is_rule_not_found(&answer) => None,
                404 => return Err(AuditError::with_status(AuditFailure::Route, 404)),
                status => return Err(AuditError::answered(status)),
            };
            Ok(audit_held(request, held.as_ref()))
        })
    }

    /// [`RULE_LEFTOVER`] for a YARA rule whose uuid also names a Sigma rule of the tenant's
    /// Sigma source, read as deploy reads it ([`Client::leftover_sigma_rule`]); nothing for a
    /// Sigma rule, a rule being deleted, or any other answer (drift 1.18).
    fn notes<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Vec<&'static str>> {
        Box::pin(async move {
            match expectation(&request.body) {
                Some((Kind::Yara, rule)) if request.expect == crate::connector::Expect::Present => {
                    // `rule_id` is the tenant's id of the file: the Sigma rule is at the uuid.
                    let uuid = rule
                        .get("id")
                        .and_then(Json::as_str)
                        .unwrap_or(&request.rule_id);
                    match Client::new(cx).leftover_sigma_rule(uuid).await {
                        Some(Leftover::Owned) => vec![RULE_LEFTOVER],
                        _ => Vec::new(),
                    }
                }
                _ => Vec::new(),
            }
        })
    }
}

/// The verdict on the rule the tenant holds (`held`, `None` when it has none): [`unchanged`]
/// decides, the kind's [`drift`] profile explains. A body that names no rule is a difference (uncertain is changed).
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    held: Option<&Json>,
) -> crate::connector::Audit {
    let expected = |held: &Json| {
        expectation(&request.body).map(|(kind, rule)| {
            let rule = crate::drift::resolve_placeholders(&rule, held);
            (kind, promoted(kind, held, &rule))
        })
    };
    crate::connector::Audit::of(
        request.expect,
        held,
        |held| expected(held).is_none_or(|(kind, rule)| !unchanged(kind, held, &rule)),
        |held| {
            expected(held).map_or_else(Vec::new, |(kind, rule)| {
                crate::drift::diff(&rule, held, drift(kind))
            })
        },
    )
}

// The contract: what `settle` is proved against. Ghost only, erased from a
// normal build.
verus! {

/// The tenant's text a settled write carries, either way.
pub open spec fn settled_text(settled: Settled) -> Option<String> {
    match settled {
        Settled::Stored(text) => text,
        Settled::Refused(text) => text,
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// A rule's address is one function of its kind and uuid, the same for the put, the delete and
    /// a read-back (#3574): the uuid is one encoded segment under its kind's endpoint.
    #[test]
    fn a_rule_is_addressed_by_its_uuid_under_its_kinds_endpoint() {
        let uuid = "00000000-0000-4000-8005-000000000603";
        assert_eq!(
            rule_path(Kind::Yara, uuid).unwrap(),
            "/api/data/threat_intelligence/YaraFile/00000000-0000-4000-8005-000000000603/"
        );
        assert_eq!(
            rule_path(Kind::Sigma, uuid).unwrap(),
            "/api/data/threat_intelligence/SigmaRule/00000000-0000-4000-8005-000000000603/"
        );
        assert_eq!(
            rule_path(Kind::Yara, "a/b?c#d").unwrap(),
            "/api/data/threat_intelligence/YaraFile/a%2Fb%3Fc%23d/"
        );
        for refused in ["", ".", ".."] {
            assert!(rule_path(Kind::Yara, refused).is_err(), "{refused:?}");
        }
    }

    fn entry(ok: bool, text: Option<&str>) -> Option<Entry> {
        Some(Entry {
            ok,
            text: text.map(str::to_owned),
        })
    }

    /// #4193: a create is stored only for a `200` or `201` whose `status[0]` says `true`; an
    /// entry that says `false` is refused whatever the status, an answer with none is never
    /// stored, and the tenant's text is kept either way. Every row written out.
    #[test]
    fn a_create_is_stored_only_when_its_entry_says_so() {
        let stored = |text: &str| Settled::Stored(Some(text.to_owned()));
        let refused = |text: &str| Settled::Refused(Some(text.to_owned()));
        for http in [200, 201] {
            assert_eq!(settle(http, entry(true, Some("t"))), stored("t"), "{http}");
            assert_eq!(
                settle(http, entry(true, None)),
                Settled::Stored(None),
                "{http}"
            );
            assert_eq!(
                settle(http, entry(false, Some("e"))),
                refused("e"),
                "{http}"
            );
            assert_eq!(
                settle(http, entry(false, None)),
                Settled::Refused(None),
                "{http}"
            );
            assert_eq!(settle(http, None), Settled::Refused(None), "{http}");
        }
        for http in [0, 199, 202, 204, 299, 400, 404, 500, u16::MAX] {
            assert_eq!(settle(http, entry(true, Some("t"))), refused("t"), "{http}");
            assert_eq!(
                settle(http, entry(false, Some("e"))),
                refused("e"),
                "{http}"
            );
            assert_eq!(settle(http, None), Settled::Refused(None), "{http}");
        }
    }

    /// The first entry of `status`, its text the entry as the tenant wrote it; the rule echoed
    /// back as stored; nothing for any other answer.
    #[test]
    fn a_status_entry_is_the_first_of_the_list() {
        let read = |body: &str| {
            let mut answer = crate::answer::answer_to_bearer(body);
            answer.status = 200;
            status_entry(&answer)
        };
        assert_eq!(
            read(r#"{"status":[{"status":false,"error":"no condition"}]}"#),
            entry(false, Some(r#"{"status":false,"error":"no condition"}"#))
        );
        assert_eq!(
            read(r#"{"status":[{"status":true},{"status":false}],"id":"x"}"#),
            entry(true, Some(r#"{"status":true}"#))
        );
        // The rule echoed back, with no `status`: stored, no text.
        assert_eq!(read(r#"{"id":"sigma-1","name":"R"}"#), entry(true, None));
        // A `status` list decides, an `id` beside it notwithstanding.
        assert_eq!(
            read(r#"{"id":"sigma-1","status":[{"status":false}]}"#),
            entry(false, Some(r#"{"status":false}"#))
        );
        // The entry is quoted with the request's credentials masked, and bounded.
        let echoed = format!(
            r#"{{"status":[{{"status":false,"error":"bad header Bearer {}"}}]}}"#,
            crate::answer::TEST_BEARER
        );
        assert_eq!(
            read(&echoed),
            entry(
                false,
                Some(r#"{"status":false,"error":"bad header Bearer ***"}"#)
            )
        );
        let long = format!(
            r#"{{"status":[{{"status":false,"content":"{}"}}]}}"#,
            "x".repeat(5_000)
        );
        let text = read(&long).and_then(|entry| entry.text).unwrap();
        assert_eq!(text.chars().count(), ENTRY_CHARS);
        assert!(
            text.starts_with(r#"{"status":false,"content":"xxx"#),
            "{text}"
        );
        let exact = format!(
            r#"{{"status":[{{"status":false,"e":"{}"}}]}}"#,
            "y".repeat(ENTRY_CHARS - r#"{"status":false,"e":""}"#.len())
        );
        assert_eq!(
            read(&exact)
                .and_then(|entry| entry.text)
                .map(|text| text.chars().count()),
            Some(ENTRY_CHARS)
        );
        for body in [
            r#"{"status":[]}"#,
            r#"{"status":[{"status":"false"}]}"#,
            r#"{"status":[{"status":null}]}"#,
            r#"{"status":[{"error":"x"}]}"#,
            r#"{"status":[false]}"#,
            r#"{"status":{"status":false}}"#,
            r#"{"status":false}"#,
            r#"{"status":null,"id":"sigma-1"}"#,
            r#"{"id":"","name":"R"}"#,
            r#"{"id":"  ","name":"R"}"#,
            r#"{"id":7,"name":"R"}"#,
            r#"{"name":"R"}"#,
            "[]",
            "null",
            "<html>",
            "",
        ] {
            assert_eq!(read(body), None, "{body}");
        }
    }

    /// A search answer's rows and count: the objects of `results`, flattened,
    /// and a `count` that is a non-negative integer; nothing for the rest.
    #[test]
    fn a_search_answer_reads_its_results_and_its_count() {
        let search = |body: &str| {
            let mut answer = crate::answer::answer_to_bearer(body);
            answer.status = 200;
            search_of(&answer).map(|Found { rows, count, .. }| {
                (
                    rows.into_iter()
                        .map(|row| Json::Object(row).to_compact())
                        .collect::<Vec<_>>(),
                    count,
                )
            })
        };
        assert_eq!(
            search(r#"{"count":5,"results":[{"a":{"b":1},"c":[2]},"x",null,{"d":3}]}"#),
            Some((
                vec![r#"{"a.b":1,"c":[2]}"#.to_owned(), r#"{"d":3}"#.to_owned()],
                Some(5)
            ))
        );
        for count in ["-1", "1.5", "null", r#""5""#, "true", "[1]", "{}"] {
            assert_eq!(
                search(&format!(r#"{{"count":{count},"results":[]}}"#)),
                Some((Vec::new(), None)),
                "{count}"
            );
        }
        for body in [
            r#"{"results":"x"}"#,
            r#"{"results":{"a":1}}"#,
            r#"{"results":null}"#,
            "{}",
            "[1]",
            "null",
        ] {
            assert_eq!(search(body), Some((Vec::new(), None)), "{body}");
        }
        assert_eq!(search("<html>"), None);
    }

    /// #4216: a text lookup a 6.3.25 tenant ignores is refused by name before any search;
    /// `__exact`, a range and a lookup-like name with no base are kept.
    #[test]
    fn a_text_lookup_the_tenant_ignores_is_refused() {
        for lookup in IGNORED_LOOKUPS {
            let field = format!("commandline__{lookup}");
            assert_eq!(
                parse_telemetry_query(&format!("processes {field}=x")),
                Err(TelemetryQueryError::IgnoredLookup(field.clone())),
                "{field}"
            );
        }
        for kept in [
            "commandline__exact",
            "pid__gte",
            "__in",
            "commandline__icontain",
        ] {
            assert!(
                parse_telemetry_query(&format!("processes {kept}=x")).is_ok(),
                "{kept}"
            );
        }
        assert_eq!(
            TelemetryQueryError::IgnoredLookup("a__in".to_owned()).to_string(),
            "a__in uses a lookup HarfangLab ignores (__icontains, __contains, __startswith, __in, \
             __regex): it would answer rows the lookup does not select; give the exact value"
        );
    }

    /// #4216: a search answer's `filters` is an object whose `wildcard` lists names, as a 6.3.25
    /// tenant answers; anything else lists no filters.
    #[test]
    fn a_search_answer_lists_its_wildcard_filters_as_strings_only() {
        let listed = |body: &str| {
            let mut answer = crate::answer::answer_to_bearer(body);
            answer.status = 200;
            search_of(&answer).and_then(|found| found.filters)
        };
        assert_eq!(
            listed(r#"{"results":[],"filters":{"wildcard":["process_name","commandline"]}}"#),
            Some(names(&["process_name", "commandline"]))
        );
        assert_eq!(
            listed(r#"{"results":[],"filters":{"wildcard":[]}}"#),
            Some(Vec::new())
        );
        for filters in [
            r#"{"wildcard":["a",1]}"#,
            r#"{"wildcard":["a",null]}"#,
            r#"{"wildcard":"a"}"#,
            r#"{"exact":["a"]}"#,
            r#"["a","b"]"#,
            r#""a""#,
            "null",
            "true",
        ] {
            assert_eq!(
                listed(&format!(r#"{{"results":[],"filters":{filters}}}"#)),
                None,
                "{filters}"
            );
        }
        assert_eq!(listed(r#"{"results":[]}"#), None);
    }

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    /// The Sigma rule a deploy sends, and the rule as the tenant answers a read of it: the same
    /// members, and those the tenant writes itself.
    const SENT: &str = r#"{"name":"R","content":"title: R\n","source_id":"src-1","enabled":true,
        "global_state":"block","hl_status":"testing","block_on_agent":true,
        "quarantine_on_agent":false,"rule_confidence_override":"strong",
        "rule_level_override":"high","overwrite":true}"#;
    const HELD: &str = r#"{"id":"u-1","name":"R","content":"title: R\n","source_id":"src-1",
        "enabled":true,"global_state":"block","hl_status":"testing","block_on_agent":true,
        "quarantine_on_agent":false,"rule_confidence_override":"strong",
        "rule_level_override":"high","creation_date":"2026-12-01T00:00:00Z",
        "last_update":"2026-12-02T00:00:00Z","hits":4,"rule_level":"high"}"#;

    /// `SENT` with `key` set to `value` (`None` removes it).
    fn sent_with(key: &str, value: Option<Json>) -> Json {
        let Json::Object(mut sent) = json(SENT) else {
            unreachable!()
        };
        match value {
            Some(value) => sent.insert(key.to_owned(), value),
            None => sent.shift_remove(key),
        };
        Json::Object(sent)
    }

    /// HarfangLab promotes a testing Sigma rule to stable by itself (#4215): that alone is no
    /// difference. Every other `hl_status` held against the one sent is, the reverse included,
    /// and a YARA file is compared exactly.
    #[test]
    fn only_a_sigma_rules_own_promotion_to_stable_is_in_sync() {
        let status = |s: &str| Some(Json::from(s));
        let verdict = |kind: Kind, sent: &str, held: &str| {
            unchanged(
                kind,
                &held_with("hl_status", status(held)),
                &sent_with("hl_status", status(sent)),
            )
        };
        assert!(verdict(Kind::Sigma, "testing", "stable"));
        assert!(verdict(Kind::Sigma, "testing", "testing"));
        assert!(verdict(Kind::Sigma, "stable", "stable"));
        assert!(!verdict(Kind::Sigma, "stable", "testing"));
        assert!(!verdict(Kind::Sigma, "experimental", "stable"));
        assert!(!verdict(Kind::Sigma, "testing", "experimental"));
        assert!(!verdict(Kind::Yara, "testing", "stable"));
        // A held member in another form is not a promotion.
        assert!(!unchanged(
            Kind::Sigma,
            &held_with("hl_status", status("Stable")),
            &sent_with("hl_status", status("testing")),
        ));
        // `promoted` changes nothing else, and leaves a body with no `hl_status` as it is.
        let held = held_with("hl_status", status("stable"));
        assert_eq!(
            promoted(
                Kind::Sigma,
                &held,
                &sent_with("hl_status", status("testing"))
            ),
            sent_with("hl_status", status("stable"))
        );
        let none = sent_with("hl_status", None);
        assert_eq!(promoted(Kind::Sigma, &held, &none), none);
    }

    fn held_with(key: &str, value: Option<Json>) -> Json {
        let Json::Object(mut held) = json(HELD) else {
            unreachable!()
        };
        match value {
            Some(value) => held.insert(key.to_owned(), value),
            None => held.shift_remove(key),
        };
        Json::Object(held)
    }

    /// A Sigma rule's verdict.
    fn sigma(held: &Json, expected: &Json) -> bool {
        unchanged(Kind::Sigma, held, expected)
    }

    /// The rule the tenant holds as the body has it is unchanged, whatever the tenant adds: its
    /// ids, dates and counters, and `overwrite`, which the write sends and no read returns.
    #[test]
    fn a_rule_held_as_sent_is_sigma() {
        assert!(sigma(&json(HELD), &json(SENT)));
        assert!(sigma(&json(SENT), &json(SENT)));
        // A YARA file's `id` is the address the read was made at.
        assert!(sigma(&json(HELD), &sent_with("id", Some("another".into()))));
        assert!(sigma(&json(HELD), &sent_with("overwrite", None)));
    }

    /// Each member sent that the tenant holds otherwise is a difference.
    #[test]
    fn each_member_sent_that_differs_is_a_change() {
        for (key, value) in [
            ("name", "R2"),
            ("content", "title: R\n "),
            ("source_id", "src-2"),
            ("global_state", "alert"),
            ("hl_status", "stable"),
            ("rule_confidence_override", "weak"),
            ("rule_level_override", "low"),
        ] {
            assert!(
                !sigma(&json(HELD), &sent_with(key, Some(value.into()))),
                "{key}"
            );
        }
        for key in ["enabled", "block_on_agent", "quarantine_on_agent"] {
            let flipped = !matches!(json(SENT).get(key), Some(Json::Bool(true)));
            assert!(
                !sigma(&json(HELD), &sent_with(key, Some(Json::Bool(flipped)))),
                "{key}"
            );
            // The member is held as another kind of value.
            assert!(
                !sigma(&held_with(key, Some("true".into())), &json(SENT)),
                "{key}"
            );
        }
    }

    /// A member sent that the tenant does not answer is a difference, unless it is `null`.
    #[test]
    fn a_member_the_tenant_lacks_is_a_change_unless_sent_null() {
        for key in [
            "name",
            "content",
            "source_id",
            "enabled",
            "global_state",
            "hl_status",
            "block_on_agent",
            "quarantine_on_agent",
            "rule_confidence_override",
            "rule_level_override",
        ] {
            assert!(!sigma(&held_with(key, None), &json(SENT)), "{key}");
        }
        // A `source_id` sent `null` (a tenant that sets none) must be held missing or `null`.
        let sent = sent_with("source_id", Some(Json::Null));
        assert!(sigma(&held_with("source_id", None), &sent));
        assert!(sigma(&held_with("source_id", Some(Json::Null)), &sent));
        assert!(!sigma(&json(HELD), &sent));
        assert!(!crate::drift::diff(&sent, &json(HELD), drift(Kind::Sigma)).is_empty());
    }

    /// #4297: an override the rule does not set is sent `null`, and a deploy clears it, so an
    /// override set on the tenant is a difference, for each kind, and is explained. A cleared
    /// override reads back as the recording shows it, `null`, or left out of the read: neither is
    /// a difference. Sent with a value, it is compared too.
    #[test]
    fn an_override_set_on_the_tenant_and_absent_from_the_rule_is_a_difference() {
        for key in ["rule_confidence_override", "rule_level_override"] {
            let stale = held_with(key, Some(Json::Str("stale".into())));
            let sent = sent_with(key, Some(Json::Null));
            for kind in [Kind::Sigma, Kind::Yara] {
                assert!(!unchanged(kind, &stale, &sent), "{key} {kind:?}");
                let found = crate::drift::diff(&sent, &stale, drift(kind));
                let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
                assert_eq!(paths, [key], "{kind:?}");
                // Cleared: held `null`, or not answered at all.
                for cleared in [held_with(key, Some(Json::Null)), held_with(key, None)] {
                    assert!(unchanged(kind, &cleared, &sent), "{key} {kind:?}");
                    assert!(
                        crate::drift::diff(&sent, &cleared, drift(kind)).is_empty(),
                        "{key} {kind:?}"
                    );
                }
            }
            // Sent with a value, it is compared.
            assert!(!sigma(&stale, &json(SENT)), "{key}");
        }
    }

    /// Any other member the body leaves out (a `source_id` the repository does not set) is a
    /// difference while the tenant holds a value there, and is explained.
    #[test]
    fn any_other_member_the_body_leaves_out_is_a_change_while_held() {
        for key in ["source_id", "quarantine_on_agent", "name"] {
            let sent = sent_with(key, None);
            assert!(!sigma(&json(HELD), &sent), "{key}");
            assert!(sigma(&held_with(key, None), &sent), "{key}");
            assert!(sigma(&held_with(key, Some(Json::Null)), &sent), "{key}");
            let found = crate::drift::diff(&sent, &json(HELD), drift(Kind::Sigma));
            let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
            assert_eq!(paths, [key]);
        }
    }

    /// A value compared by a profile: a whole number by its value, a text, a boolean and `null`
    /// exactly; anything else (a fraction, a list, an object) is a difference, even against itself.
    #[test]
    fn whole_numbers_compare_by_value_and_anything_else_uncertain_is_a_change() {
        const A: [Compared; 1] = [exact("a")];
        let same =
            |held: &str, expected: &str| compare::unchanged(&A, &json(held), &json(expected));
        assert!(same(r#"{"a":5}"#, r#"{"a":5}"#));
        assert!(same(
            r#"{"a":9223372036854775808}"#,
            r#"{"a":9223372036854775808}"#
        ));
        assert!(same(r#"{"a":"x"}"#, r#"{"a":"x"}"#));
        assert!(same(r#"{"a":false}"#, r#"{"a":false}"#));
        assert!(same(r#"{"a":null}"#, "{}"));
        assert!(same("{}", r#"{"a":null}"#));
        // Whichever variant holds a whole number.
        assert!(compare::unchanged(
            &A,
            &Json::object([("a", Json::UInt(7))]),
            &Json::object([("a", Json::Int(7))])
        ));
        assert!(compare::unchanged(
            &A,
            &Json::object([("a", Json::Int(7))]),
            &Json::object([("a", Json::UInt(7))])
        ));
        assert!(!compare::unchanged(
            &A,
            &Json::object([("a", Json::Int(-1))]),
            &Json::object([("a", Json::UInt(u64::MAX))])
        ));
        assert!(!compare::unchanged(
            &A,
            &Json::object([("a", Json::UInt(u64::MAX))]),
            &Json::object([("a", Json::Int(-1))])
        ));
        for (held, expected) in [
            (r#"{"a":73}"#, r#"{"a":74}"#),
            (r#"{"a":1}"#, r#"{"a":"1"}"#),
            (r#"{"a":1}"#, r#"{"a":true}"#),
            (r#"{"a":true}"#, r#"{"a":false}"#),
            (r#"{"a":"x"}"#, r#"{"a":"X"}"#),
            (r#"{"a":null}"#, r#"{"a":"x"}"#),
            ("{}", r#"{"a":false}"#),
            // Uncertain is changed: no profile member holds one, so none is compared.
            (r#"{"a":73.0}"#, r#"{"a":73}"#),
            (r#"{"a":1.5}"#, r#"{"a":1.5}"#),
            (r#"{"a":[1,2]}"#, r#"{"a":[1,2]}"#),
            (r#"{"a":{}}"#, r#"{"a":{}}"#),
        ] {
            assert!(!same(held, expected), "{held} {expected}");
        }
        // A member outside the profile is never compared; one the body leaves out or sends
        // `null` must be held so, unless it is kept, whatever is held there.
        assert!(same(r#"{"b":1}"#, r#"{"b":2}"#));
        assert!(!same(r#"{"a":0}"#, "{}"));
        assert!(!same(r#"{"a":"x"}"#, r#"{"a":null}"#));
        const KEPT: [Compared; 1] = [kept("a")];
        let kept_same =
            |held: &str, expected: &str| compare::unchanged(&KEPT, &json(held), &json(expected));
        assert!(kept_same(r#"{"a":0}"#, "{}"));
        assert!(kept_same(r#"{"a":"x"}"#, r#"{"a":null}"#));
        assert!(!kept_same(r#"{"a":"x"}"#, r#"{"a":"y"}"#));
    }

    /// The tenant answers a `content` without the newlines that end it (#4208): they are not a
    /// difference, for a Sigma rule and a YARA file; anything else about the text is, and so is a
    /// final newline on a member that keeps it.
    #[test]
    fn a_content_is_compared_without_its_final_newlines_only() {
        for kind in [Kind::Sigma, Kind::Yara] {
            let sent = sent_with("content", Some("title: R\n".into()));
            let held = |content: &str| held_with("content", Some(content.into()));
            for content in ["title: R", "title: R\n", "title: R\n\n"] {
                assert!(
                    unchanged(kind, &held(content), &sent),
                    "{kind:?} {content:?}"
                );
            }
            let bare = sent_with("content", Some("title: R".into()));
            assert!(unchanged(kind, &held("title: R\n\n"), &bare), "{kind:?}");
            for content in [
                "title: R ",
                "title: R\r\n",
                "title: R\r",
                "\ntitle: R",
                "title:\nR",
                "title: S",
                "title: ",
                "",
                "title: R\n x",
            ] {
                assert!(
                    !unchanged(kind, &held(content), &sent),
                    "{kind:?} {content:?}"
                );
            }
            // A text of newlines alone is an empty text.
            let empty = sent_with("content", Some("\n".into()));
            assert!(unchanged(kind, &held(""), &empty), "{kind:?}");
            assert!(!unchanged(kind, &held("x"), &empty), "{kind:?}");
            // `name` keeps its final newline.
            assert!(
                !unchanged(kind, &held_with("name", Some("R\n".into())), &json(SENT)),
                "{kind:?}"
            );
        }
    }

    /// A YARA file compares its own members: never `enabled`, which its body does not send and
    /// the tenant does not let it change (#4209); `block_on_agent` and `quarantine_on_agent`,
    /// which it sends.
    #[test]
    fn a_yara_file_never_compares_enabled() {
        let sent = sent_with("enabled", None);
        for enabled in [
            Some(Json::Bool(true)),
            Some(Json::Bool(false)),
            None,
            Some("x".into()),
        ] {
            assert!(
                unchanged(Kind::Yara, &held_with("enabled", enabled.clone()), &sent),
                "{enabled:?}"
            );
        }
        // A Sigma rule compares `enabled` when the body sends it.
        for enabled in [Some(Json::Bool(false)), None, Some("x".into())] {
            assert!(
                !sigma(&held_with("enabled", enabled.clone()), &json(SENT)),
                "{enabled:?}"
            );
        }
        for key in ["block_on_agent", "quarantine_on_agent"] {
            let flipped = !matches!(json(SENT).get(key), Some(Json::Bool(true)));
            assert!(
                !unchanged(
                    Kind::Yara,
                    &held_with(key, Some(Json::Bool(flipped))),
                    &sent
                ),
                "{key}"
            );
            assert!(
                !unchanged(Kind::Yara, &held_with(key, None), &sent),
                "{key}"
            );
        }
        // Each profile lists each key once, and what the drift profile owns is what it compares.
        for kind in [Kind::Sigma, Kind::Yara] {
            let keys: Vec<&str> = profile(kind).iter().map(|member| member.key).collect();
            assert_eq!(drift(kind).owned, Some(keys.as_slice()), "{kind:?}");
            let unique: std::collections::BTreeSet<&str> = keys.iter().copied().collect();
            assert_eq!(unique.len(), keys.len(), "{kind:?}");
            let newline: Vec<&str> = profile(kind)
                .iter()
                .filter(|member| member.final_newlines)
                .map(|member| member.key)
                .collect();
            assert_eq!(newline, drift(kind).final_newlines, "{kind:?}");
            // Every member owned is required but those a body may send `null`: `source_id` and,
            // since #4297, the two overrides.
            let nullable = [
                "source_id",
                "rule_confidence_override",
                "rule_level_override",
            ];
            let required: Vec<&str> = keys
                .iter()
                .copied()
                .filter(|key| !nullable.contains(key))
                .collect();
            assert_eq!(drift(kind).required, required.as_slice(), "{kind:?}");
        }
        assert_eq!(
            profile(Kind::Sigma)
                .iter()
                .map(|m| m.key)
                .collect::<Vec<_>>(),
            [
                "name",
                "content",
                "source_id",
                "enabled",
                "global_state",
                "hl_status",
                "block_on_agent",
                "quarantine_on_agent",
                "rule_confidence_override",
                "rule_level_override"
            ]
        );
        assert_eq!(
            profile(Kind::Yara)
                .iter()
                .map(|m| m.key)
                .collect::<Vec<_>>(),
            [
                "name",
                "content",
                "source_id",
                "global_state",
                "hl_status",
                "block_on_agent",
                "quarantine_on_agent",
                "rule_confidence_override",
                "rule_level_override"
            ]
        );
    }

    /// What cannot be read as an object is a difference, on either side.
    #[test]
    fn what_cannot_be_read_is_a_change() {
        for held in ["null", "[]", "\"x\"", "1"] {
            assert!(!sigma(&json(held), &json(SENT)), "{held}");
        }
        for sent in ["null", "[]", "\"x\""] {
            assert!(!sigma(&json(HELD), &json(sent)), "{sent}");
        }
        // Two empty objects agree on every member: each is `null` on both sides.
        assert!(sigma(&json("{}"), &json("{}")));
        assert!(unchanged(Kind::Yara, &json("{}"), &json("{}")));
    }

    fn writes(url: &str, body: &str) -> Json {
        json(&format!(
            r#"[{{"method":"PUT","url":"{url}","body":{body}}}]"#
        ))
    }

    /// The dry run's body, and a deploy request's, give the kind and the rule `unchanged` takes;
    /// anything else names no rule.
    #[test]
    fn an_expectation_is_the_kind_and_the_rule_of_the_dry_runs_body() {
        let sigma = "https://h.invalid/api/data/threat_intelligence/SigmaRule/u/";
        let yara = "https://h.invalid/api/data/threat_intelligence/YaraFile/u/";
        assert_eq!(
            expectation(&writes(sigma, r#"{"name":"R"}"#)),
            Some((Kind::Sigma, json(r#"{"name":"R"}"#)))
        );
        assert_eq!(
            expectation(&writes(yara, r#"{"name":"R"}"#)),
            Some((Kind::Yara, json(r#"{"name":"R"}"#)))
        );
        // A deletion names the kind by its address, and has no rule.
        assert_eq!(
            expectation(&writes(yara, "null")),
            Some((Kind::Yara, Json::Null))
        );
        assert_eq!(
            expectation(&json(r#"{"kind":"YARA","rule":{"name":"R"}}"#)),
            Some((Kind::Yara, json(r#"{"name":"R"}"#)))
        );
        assert_eq!(
            expectation(&json(r#"{"kind":"Sigma"}"#)),
            Some((Kind::Sigma, Json::Null))
        );
        for body in [
            writes("https://h.invalid/api/other/", "{}"),
            json("[]"),
            json(&format!(
                "[{{\"url\":\"{sigma}\"}},{{\"url\":\"{sigma}\"}}]"
            )),
            json(r#"[{"method":"PUT"}]"#),
            json(r#"{"kind":"Falco","rule":{}}"#),
            json("null"),
            json(r#""SigmaRule""#),
        ] {
            assert_eq!(expectation(&body), None, "{}", body.to_compact());
        }
    }

    /// A member the body leaves out that the tenant holds, even as `false`, is a difference
    /// ([`unchanged`] rejects it), and the profile explains it there.
    #[test]
    fn a_false_held_for_a_member_the_body_leaves_out_is_a_difference() {
        let expected = json(r#"{"name":"R"}"#);
        let held = json(r#"{"name":"R","enabled":false,"hits":0,"source_id":null}"#);
        assert!(!sigma(&held, &expected));
        let found = crate::drift::diff(&expected, &held, drift(Kind::Sigma));
        let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
        assert_eq!(paths, ["enabled"]);
        // Sent and held `false`, it is compared and explained.
        let expected = json(r#"{"name":"R","enabled":true}"#);
        assert!(!sigma(&held, &expected));
        let found = crate::drift::diff(&expected, &held, drift(Kind::Sigma));
        let paths: Vec<&str> = found.iter().map(|found| found.path.as_str()).collect();
        assert_eq!(paths, ["enabled"]);
    }

    fn pairs(words: &[(&str, &str)]) -> Vec<(String, String)> {
        words
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect()
    }

    #[test]
    fn telemetry_queries_are_read_as_words() {
        assert_eq!(
            parse_telemetry_query(r#"Processes a=1 'b=x y' c="C:\Windows\cmd.exe""#).unwrap(),
            (
                "processes".to_owned(),
                pairs(&[("a", "1"), ("b", "x y"), ("c", r"C:\Windows\cmd.exe")])
            )
        );
        // #4216: a field given twice is refused, not kept with its last value, which dropped
        // the first; the same field with another lookup is another filter.
        assert_eq!(
            parse_telemetry_query("processes a=1 b=2 a=3").unwrap_err(),
            TelemetryQueryError::Repeated("a".to_owned())
        );
        assert_eq!(
            parse_telemetry_query("processes a=1 a=1")
                .unwrap_err()
                .to_string(),
            "a is given twice: give each field once"
        );
        assert_eq!(
            parse_telemetry_query("processes a=1 a__exact=1 A=1")
                .unwrap()
                .1,
            pairs(&[("a", "1"), ("a__exact", "1"), ("A", "1")])
        );
        assert_eq!(
            parse_telemetry_query(r"dns name=a\b").unwrap().1,
            pairs(&[("name", r"a\b")])
        );
        assert_eq!(
            parse_telemetry_query("dns x=1 # a comment").unwrap().1,
            pairs(&[("x", "1")])
        );
        // The source the refusal lists is told by the variant, not the text.
        for query in ["", "registry key=x"] {
            assert_eq!(
                parse_telemetry_query(query).unwrap_err(),
                TelemetryQueryError::NoSource,
                "{query}"
            );
        }
        for (query, message) in [
            ("", "a HarfangLab query starts with a telemetry source"),
            (
                "registry key=x",
                "a HarfangLab query starts with a telemetry source",
            ),
            ("processes cmd.exe", "'cmd.exe' is not a field=value filter"),
            ("processes =x", "'=x' is not a field=value filter"),
            (
                "processes limit=5",
                "limit is set from --since, --from, --to and --limit",
            ),
            (
                "processes 'open",
                "cannot read the telemetry query: No closing quotation",
            ),
        ] {
            assert_eq!(
                parse_telemetry_query(query).unwrap_err().to_string(),
                message,
                "{query}"
            );
        }
    }

    /// #4217: only a `2xx` JSON object with an `actions` object holding `POST` confirms a write.
    #[test]
    fn a_write_is_confirmed_by_a_post_action_alone() {
        let answer = |status: u16, body: &str| {
            let mut answer = crate::answer::answer_to_bearer(body);
            answer.status = status;
            answer
        };
        for status in [200, 204, 299] {
            assert!(
                write_confirmed(&answer(status, r#"{"actions":{"POST":{}}}"#)),
                "{status}"
            );
        }
        assert!(write_confirmed(&answer(
            200,
            r#"{"name":"x","actions":{"PUT":{},"POST":null}}"#
        )));
        for status in [199, 300, 401, 403, 405] {
            assert!(
                !write_confirmed(&answer(status, r#"{"actions":{"POST":{}}}"#)),
                "{status}"
            );
        }
        for body in [
            r#"{"actions":{"PUT":{}}}"#,
            r#"{"actions":{"post":{}}}"#,
            r#"{"actions":["POST"]}"#,
            r#"{"actions":"POST"}"#,
            r#"{"actions":null}"#,
            r#"{"POST":{}}"#,
            r#"[{"actions":{"POST":{}}}]"#,
            "{}",
            "",
            "<html>",
        ] {
            assert!(!write_confirmed(&answer(200, body)), "{body}");
        }
    }

    /// #4216: a binary's window is read on `first_seen`, every other source's on
    /// `@event_create_date`; the runner's own filters are reserved for the source alone.
    #[test]
    fn a_binary_window_is_read_on_first_seen() {
        for (source, _) in TELEMETRY_SOURCES {
            let field = window_field(source);
            assert_eq!(
                field,
                if source == "binary" {
                    "first_seen"
                } else {
                    "@event_create_date"
                },
                "{source}"
            );
            for reserved in ["limit", "offset", "ordering"] {
                assert!(is_reserved(source, reserved), "{source} {reserved}");
            }
            assert!(is_reserved(source, &format!("{field}__gte")), "{source}");
            assert!(is_reserved(source, &format!("{field}__lte")), "{source}");
            for free in [
                field.to_owned(),
                format!("{field}__gt"),
                format!("{field}__lt"),
                format!("{field}__gte_"),
                format!("x{field}__gte"),
                "limits".to_owned(),
                "process_name".to_owned(),
            ] {
                assert!(!is_reserved(source, &free), "{source} {free}");
            }
        }
        // The other window's bounds are filters like any other.
        assert!(!is_reserved("binary", "@event_create_date__gte"));
        assert!(!is_reserved("processes", "first_seen__lte"));
        assert_eq!(
            parse_telemetry_query("binary first_seen__gte=x")
                .unwrap_err()
                .to_string(),
            "first_seen__gte is set from --since, --from, --to and --limit"
        );
        assert_eq!(
            parse_telemetry_query("binary @event_create_date__gte=x")
                .unwrap()
                .1,
            pairs(&[("@event_create_date__gte", "x")])
        );
        assert_eq!(
            parse_telemetry_query("processes first_seen__gte=x")
                .unwrap()
                .1,
            pairs(&[("first_seen__gte", "x")])
        );
        assert_eq!(
            parse_telemetry_query("processes @event_create_date__lte=x")
                .unwrap_err()
                .to_string(),
            "@event_create_date__lte is set from --since, --from, --to and --limit"
        );
    }

    fn names(words: &[&str]) -> Vec<String> {
        words.iter().map(|word| (*word).to_owned()).collect()
    }

    /// #4216: each filter given is listed, refused by name or reported unconfirmed.
    #[test]
    fn filters_are_checked_against_the_answers_list() {
        let listed = names(&["process_name", "hostname"]);
        let given = pairs(&[("process_name", "a"), ("typo", "b"), ("hostnam", "c")]);
        assert_eq!(
            check_filters(&given, Some(&listed)),
            FilterCheck::NotListed(names(&["typo", "hostnam"]))
        );
        assert_eq!(
            check_filters(&given[..1], Some(&listed)),
            FilterCheck::Listed
        );
        assert_eq!(
            check_filters(&given[1..2], Some(&listed)),
            FilterCheck::NotListed(names(&["typo"]))
        );
        assert_eq!(
            check_filters(&given, None),
            FilterCheck::Unlisted(names(&["process_name", "typo", "hostnam"]))
        );
        // An empty list takes no filter; no filter needs no list.
        assert_eq!(
            check_filters(&given[..1], Some(&[])),
            FilterCheck::NotListed(names(&["process_name"]))
        );
        assert_eq!(check_filters(&[], None), FilterCheck::Listed);
        assert_eq!(check_filters(&[], Some(&[])), FilterCheck::Listed);
        // Names compare exactly: no case folding, no trimming.
        assert_eq!(
            check_filters(&pairs(&[("Process_Name", "a")]), Some(&listed)),
            FilterCheck::NotListed(names(&["Process_Name"]))
        );
        assert_eq!(
            check_filters(&pairs(&[("process_name ", "a")]), Some(&listed)),
            FilterCheck::NotListed(names(&["process_name "]))
        );
        // A range or exact lookup on a listed base name is listed: the part before the last
        // `__`, for `exact`, `gte`, `lte`, `gt` and `lt` only.
        let bases = names(&["commandline", "agent.hostname", "a__b", "pid"]);
        assert_eq!(
            check_filters(
                &pairs(&[
                    ("commandline__exact", "x"),
                    ("agent.hostname__exact", "y"),
                    ("a__b__gte", "z"),
                    ("a__b", "w"),
                    ("pid__gte", "1"),
                    ("pid__lte", "2"),
                    ("pid__gt", "3"),
                    ("pid__lt", "4"),
                ]),
                Some(&bases)
            ),
            FilterCheck::Listed
        );
        // Any other suffix on a listed base name is not listed: a misspelt lookup, or one no
        // tenant has confirmed, carries a warning rather than passing (#4216 review).
        assert_eq!(
            check_filters(
                &pairs(&[
                    ("commandline__icontain", "x"),
                    ("commandline__endswith", "y"),
                    ("commandline__iexact", "y"),
                    ("commandlin__exact", "x"),
                    ("a__c", "y"),
                    ("__commandline", "z"),
                    ("commandline_exact", "w"),
                    ("pid__exacts", "v"),
                ]),
                Some(&bases)
            ),
            FilterCheck::NotListed(names(&[
                "commandline__icontain",
                "commandline__endswith",
                "commandline__iexact",
                "commandlin__exact",
                "a__c",
                "__commandline",
                "commandline_exact",
                "pid__exacts",
            ]))
        );
        // The full name listed takes it whatever its suffix.
        assert_eq!(
            check_filters(
                &pairs(&[("x__endswith", "a")]),
                Some(&names(&["x__endswith"]))
            ),
            FilterCheck::Listed
        );
        assert!(!is_listed("__exact", &names(&[""])));
    }

    proptest::proptest! {
        /// #4216: over arbitrary query text, every `(field, value)` the parser keeps is in the
        /// search's parameters, in order, and once; a reserved field or a repeated one is
        /// refused by the parser, never dropped.
        #[test]
        fn every_parsed_filter_is_sent_or_refused(
            source in proptest::sample::select(TELEMETRY_SOURCES.map(|(name, _)| name).to_vec()),
            words in proptest::collection::vec(
                (
                    proptest::prop_oneof![
                        "[a-z_.@]{1,6}",
                        proptest::strategy::Strategy::prop_map(proptest::sample::select(vec![
                            "limit", "offset", "ordering", "first_seen__gte", "first_seen__lte",
                            "@event_create_date__gte", "@event_create_date__lte", "a", "a__icontains",
                        ]), str::to_owned),
                    ],
                    "[a-z0-9=]{0,4}",
                ),
                0..6,
            ),
        ) {
            let text = std::iter::once(source.to_owned())
                .chain(words.iter().map(|(field, value)| format!("{field}={value}")))
                .collect::<Vec<_>>()
                .join(" ");
            match parse_telemetry_query(&text) {
                Ok((parsed_source, filters)) => {
                    proptest::prop_assert_eq!(parsed_source.as_str(), source);
                    // Every word is a filter: nothing the text gives is lost.
                    let given: Vec<(String, String)> = words
                        .iter()
                        .map(|(field, value)| (field.clone(), value.clone()))
                        .collect();
                    proptest::prop_assert_eq!(&filters, &given);
                    proptest::prop_assert!(filters.iter().all(|(f, _)| !is_reserved(source, f)));
                    proptest::prop_assert!(filters.iter().all(|(f, _)| !is_ignored_lookup(f)));
                    let params = search_params(source, &filters, "G", "L", 9);
                    // The filters lead the parameters, as given, and none is named again.
                    proptest::prop_assert_eq!(&params[..filters.len()], &filters[..]);
                    for (field, _) in &filters {
                        proptest::prop_assert_eq!(
                            params.iter().filter(|(name, _)| name == field).count(),
                            1
                        );
                    }
                    let window = window_field(source);
                    proptest::prop_assert_eq!(
                        &params[filters.len()..],
                        &[
                            (format!("{window}__gte"), "G".to_owned()),
                            (format!("{window}__lte"), "L".to_owned()),
                            ("ordering".to_owned(), format!("-{window}")),
                            ("limit".to_owned(), "10".to_owned()),
                            ("offset".to_owned(), "0".to_owned()),
                        ][..]
                    );
                }
                Err(TelemetryQueryError::Reserved(field)) => {
                    proptest::prop_assert!(is_reserved(source, &field));
                    proptest::prop_assert!(words.iter().any(|(f, _)| *f == field));
                }
                Err(TelemetryQueryError::Repeated(field)) => {
                    proptest::prop_assert!(words.iter().filter(|(f, _)| *f == field).count() > 1);
                }
                Err(TelemetryQueryError::IgnoredLookup(field)) => {
                    proptest::prop_assert!(is_ignored_lookup(&field));
                    proptest::prop_assert!(words.iter().any(|(f, _)| *f == field));
                }
                Err(other) => proptest::prop_assert!(false, "{text:?}: {other}"),
            }
        }

        /// #4216's contract: every filter given is applied (listed) or refused by name, never
        /// dropped; with no list, every one is reported.
        #[test]
        fn every_filter_is_applied_or_refused_never_dropped(
            given in proptest::collection::vec(("[a-z_@.]{1,8}", ".{0,4}"), 0..8),
            listed in proptest::option::of(proptest::collection::vec("[a-z_@.]{1,8}", 0..8)),
        ) {
            let given: Vec<(String, String)> = given;
            let verdict = check_filters(&given, listed.as_deref());
            let fields: Vec<String> = given.iter().map(|(field, _)| field.clone()).collect();
            match (&listed, verdict) {
                (_, FilterCheck::Listed) => {
                    let listed = listed.unwrap_or_default();
                    proptest::prop_assert!(fields.iter().all(|f| is_listed(f, &listed)));
                    proptest::prop_assert!(given.is_empty() || !listed.is_empty());
                }
                (Some(listed), FilterCheck::NotListed(missing)) => {
                    // Exactly the fields the list lacks, in the query's order.
                    let expected: Vec<String> =
                        fields.iter().filter(|f| !is_listed(f, listed)).cloned().collect();
                    proptest::prop_assert!(!missing.is_empty());
                    proptest::prop_assert_eq!(missing, expected);
                }
                (None, FilterCheck::Unlisted(reported)) => {
                    proptest::prop_assert!(!reported.is_empty());
                    proptest::prop_assert_eq!(reported, fields);
                }
                (listed, verdict) => {
                    proptest::prop_assert!(false, "{listed:?} gave {verdict:?}");
                }
            }
        }
    }
}
