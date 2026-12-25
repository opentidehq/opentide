//! What `opentide drift` compares (#drift): the rule a deploy would send
//! to a tenant (the compiled body) against the rule the tenant holds (the
//! connector's read of it), field by field.
//!
//! **The verdict is the platform's unchanged check.** A deploy that reads first and finds the tenant's rule
//! already as a write would leave it sends nothing (`rule_unchanged`,
//! #1711); drift reports `in_sync` exactly when that deploy would skip the
//! write, by calling the very function the deploy calls where it reads first (Sentinel `holds`,
//! Elastic `unchanged`, Datadog `unchanged_check`), never a second
//! implementation of it ([`crate::connector::Audit::of`]).
//!
//! [`diff`] only *explains* a verdict that is not `in_sync`. Each platform
//! describes what its API does to a rule in a [`Profile`]: the members the
//! server writes itself, the defaults it gives a member the rule leaves out,
//! the members it answers in another form (a duration in seconds), the lists
//! whose order it does not keep, and the members whose value a report never
//! prints. [`diff`] walks both documents under that profile and returns every
//! [`Difference`], each at its path. A rule the deploy would write and the
//! profile finds no field in is still drifted, with no difference listed;
//! the platforms' parity fixtures hold that to a rare case
//! (`tests/drift_parity.rs`).
//!
//! Nothing here reads a tenant or prints: the connectors read
//! ([`crate::connector::Auditor`]) and the command line reports.

#[cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes accessors for the path enums, which have no docs"
    )
)]
pub mod path;
pub mod policy;

use opentide_compile::Json;
use opentide_schema::platforms::PlatformId;
use path::Segment;

/// What kind of difference a field has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The tenant holds another value than the one a deploy sends.
    Changed,
    /// A deploy sends the field; the tenant's rule does not have it.
    Missing,
    /// The tenant's rule has a field no deploy sends, with a value that is
    /// neither empty, nor the server's own, nor its default: set by hand on
    /// the tenant.
    Added,
}

impl Kind {
    /// Its name, as `--json` prints it.
    pub fn name(self) -> &'static str {
        match self {
            Self::Changed => "changed",
            Self::Missing => "missing",
            Self::Added => "added",
        }
    }
}

/// One field that differs.
#[derive(Clone, Debug, PartialEq)]
pub struct Difference {
    /// Where, as a dotted path with list indexes (`properties.query`,
    /// `queries[0].query`).
    pub path: String,
    /// How it differs.
    pub kind: Kind,
    /// What a deploy sends ([`Kind::Added`] has none), shortened and
    /// redacted for a report ([`shown`]).
    pub expected: Option<Json>,
    /// What the tenant holds ([`Kind::Missing`] has none), shortened and
    /// redacted for a report.
    pub observed: Option<Json>,
}

impl Difference {
    /// `{"path", "kind", "expected", "observed", "direction",
    /// "expressible"}`, `direction` `null` and `expressible` `false`: a
    /// difference alone knows neither its object's kind nor the drift
    /// policy, so the report sets both (the command line's drift finding,
    /// from the policy and the write-back engine's reverse mappings).
    pub fn to_json(&self) -> Json {
        let mut object = opentide_compile::json::Object::new();
        object.insert("path".into(), Json::Str(self.path.clone()));
        object.insert("kind".into(), Json::Str(self.kind.name().into()));
        object.insert(
            "expected".into(),
            self.expected.clone().unwrap_or(Json::Null),
        );
        object.insert(
            "observed".into(),
            self.observed.clone().unwrap_or(Json::Null),
        );
        object.insert("direction".into(), Json::Null);
        object.insert("expressible".into(), Json::Bool(false));
        Json::Object(object)
    }
}

/// What a platform's API does to a rule between the write and the read.
///
/// A *pattern* names a member by its path ([`path`]): `properties.lastModifiedUtc`,
/// `queries[].hasOptionalGroupByFields`, where `[]` is any list index and `*`
/// any one key. `server` and `secrets` patterns apply to every path they
/// cover; `default`, `durations` and `sets` to the path they match.
#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "a profile is a platform's flags, one per thing its API does to a rule; a state machine or enums would only rename them"
)]
pub struct Profile {
    /// Only these top-level members are compared, when given (the members
    /// opentide owns: Datadog's `OWNED`); `None` compares every member.
    pub owned: Option<&'static [&'static str]>,
    /// Members the server writes itself (ids, revisions, timestamps), never
    /// a difference wherever they appear.
    pub server: &'static [&'static str],
    /// Whether a member the tenant has and no deploy sends is reported
    /// ([`Kind::Added`]) when it is not empty, the server's, or a default:
    /// `true` where a deploy replaces the whole rule (a `PUT`), so such a
    /// member would be dropped; `false` where a deploy only sets the
    /// members it sends.
    pub report_added: bool,
    /// The value the server gives a member the rule leaves out: `true` when
    /// *value* at *pattern* is that default. It excuses a member only the
    /// tenant has.
    pub default: fn(pattern: &str, value: &Json) -> bool,
    /// A member a deploy sends with a value the tenant may leave out,
    /// besides an empty one ([`is_empty`]): `true` when *value* at *pattern*
    /// is such a value. Datadog's zero values; Sentinel and Elastic have
    /// none, and accept only an empty one.
    pub omitted: fn(pattern: &str, value: &Json) -> bool,
    /// Members the tenant always answers, whatever the rule sent: a sent
    /// member with this last key (`enabled`) that the tenant does not hold is
    /// a difference even when its value is empty.
    pub required: &'static [&'static str],
    /// Whether a `false` is what the tenant answers for a member nobody set
    /// ([`is_empty`]), at any depth, for a member held and not sent and for
    /// one sent and not held: `true` for most platforms. Elastic's and
    /// Graylog's unchanged checks hold such a `false` to be a value, so the
    /// explanation lists what the check rejects.
    pub false_is_empty: bool,
    /// Whether a held `null` is a member the tenant leaves out (Datadog), not
    /// a value of its own.
    pub null_is_absent: bool,
    /// Whether two empty values (`null`, `false`, `""`, `[]`, `{}`) are the
    /// same value (Sentinel), or only equal ones are (Elastic).
    pub empties_equal: bool,
    /// Members the server answers as a duration in its own form, compared by
    /// their seconds ([`Profile::seconds`]).
    pub durations: &'static [&'static str],
    /// A duration's seconds, in any form the API writes or reads.
    pub seconds: fn(&str) -> Option<i64>,
    /// Lists whose order the server does not keep, compared as sets.
    pub sets: &'static [&'static str],
    /// Whether trailing whitespace of a string is the server's (it trims
    /// it).
    pub trim_end: bool,
    /// Text members whose final newlines are the server's (it answers the text
    /// without them): compared without them, and only them. A path is a
    /// pattern ([`path::matches_text`]).
    pub final_newlines: &'static [&'static str],
    /// Owned members a deploy that leaves them out (or sends them `null`) does
    /// not set, so that whatever the tenant holds there is no difference
    /// (HarfangLab's overrides, #4208). Every other owned member left out must
    /// hold its default on the tenant (Datadog: a member left out is reset).
    pub kept: &'static [&'static str],
    /// Paths whose values a report never prints (a webhook URL, a token, a
    /// notification handle): a difference there says only that the value
    /// changed. A path is a pattern ([`path::covers`]): `[]` for any list index,
    /// `*` for any one key, and it covers everything below it.
    pub secrets: &'static [&'static str],
}

/// No default anywhere.
pub fn no_default(_: &str, _: &Json) -> bool {
    false
}

/// No duration form of its own.
pub fn no_seconds(_: &str) -> Option<i64> {
    None
}

impl Default for Profile {
    fn default() -> Self {
        Self {
            owned: None,
            server: &[],
            report_added: true,
            false_is_empty: true,
            default: no_default,
            omitted: no_default,
            required: &[],
            null_is_absent: false,
            empties_equal: false,
            durations: &[],
            seconds: no_seconds,
            sets: &[],
            trim_end: false,
            final_newlines: &[],
            kept: &[],
            secrets: &[],
        }
    }
}

/// The longest string a [`Difference`] shows, in characters: a query is
/// cut there, with `…`.
pub const SHOWN_CHARS: usize = 240;

/// `text` cut to [`SHOWN_CHARS`] characters, with `…` after a cut: the cut
/// is on a character boundary, by the proved [`opentide_core::text::cut`].
pub fn shorten(text: &str) -> String {
    match text.char_indices().nth(SHOWN_CHARS) {
        Some((end, _)) => format!("{}…", opentide_core::text::cut(text, 0, end)),
        None => text.to_owned(),
    }
}

/// What a report prints of a value at `at`: `"<redacted>"` under a secret
/// path, a long string cut to [`SHOWN_CHARS`], each member and item likewise.
pub fn shown(profile: &Profile, at: &[Segment], value: &Json) -> Json {
    if is_secret(profile, at) {
        return Json::Str(REDACTED.into());
    }
    match value {
        Json::Str(text) => Json::Str(shorten(text)),
        Json::Array(items) => Json::Array(
            items
                .iter()
                .enumerate()
                .map(|(index, item)| shown(profile, &below_index(at, index), item))
                .collect(),
        ),
        Json::Object(members) => Json::Object(
            members
                .iter()
                .map(|(key, item)| (key.clone(), shown(profile, &below_key(at, key), item)))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// The path of member `key` of the object at `at`.
fn below_key(at: &[Segment], key: &str) -> Vec<Segment> {
    let mut below = at.to_vec();
    below.push(Segment::Key(key.to_owned()));
    below
}

/// The path of item `index` of the list at `at`.
fn below_index(at: &[Segment], index: usize) -> Vec<Segment> {
    let mut below = at.to_vec();
    below.push(Segment::Index(index));
    below
}

/// Whether a `secrets` pattern covers `at`: nothing under it is printed.
fn is_secret(profile: &Profile, at: &[Segment]) -> bool {
    profile
        .secrets
        .iter()
        .any(|secret| path::covers_text(secret, at))
}

/// The `secrets` patterns of *platform*'s drift profile: the paths under
/// which nothing is printed. None for a platform without a profile of its
/// own (CrowdStrike, Bitdefender) or a plugin's.
#[must_use]
pub fn secrets_of(platform: &str) -> &'static [&'static str] {
    PlatformId::parse(platform)
        .and_then(profile_of)
        .map_or(&[], |profile| profile.secrets)
}

/// The drift profile of a built-in platform, `None` for one whose read-back
/// compares with [`Profile::default`] (CrowdStrike, Bitdefender): a platform
/// added to the registry fails to compile here until it says which.
fn profile_of(platform: PlatformId) -> Option<&'static Profile> {
    match platform {
        PlatformId::Sentinel => Some(&crate::sentinel::DRIFT),
        PlatformId::MicrosoftDefender => Some(&crate::microsoft_defender::DRIFT),
        PlatformId::Splunk => Some(&crate::splunk::DRIFT),
        PlatformId::SentinelOne => Some(&crate::sentinel_one::DRIFT),
        PlatformId::Harfanglab => Some(&crate::harfanglab::SIGMA_DRIFT),
        PlatformId::CarbonBlackCloud => Some(&crate::carbon_black::DRIFT),
        PlatformId::Elastic => Some(&crate::elastic::DRIFT),
        PlatformId::Sysdig => Some(&crate::sysdig::DRIFT),
        PlatformId::Graylog => Some(&crate::graylog::DRIFT),
        PlatformId::Exabeam => Some(&crate::exabeam::DRIFT),
        PlatformId::GoogleSecops => Some(&crate::google_secops::audit::DRIFT),
        PlatformId::Datadog => Some(&crate::datadog::DRIFT),
        PlatformId::Crowdstrike | PlatformId::Bitdefender | PlatformId::Rapid7 => None,
    }
}

/// Whether *path* (a difference's path) of *platform* is one its profile
/// marks `secrets`, or lies under one: a path that does not read is taken as
/// one, since nothing is known of what it names.
#[must_use]
pub fn is_secret_path(platform: &str, path: &str) -> bool {
    let Some(segments) = path::split(path) else {
        return true;
    };
    secrets_of(platform).iter().any(|pattern| {
        path::parse_pattern(pattern).is_none_or(|pattern| path::covers(&pattern, &segments))
    })
}

/// What replaces a secret value, and an identifier a report must not print.
pub const REDACTED: &str = "<redacted>";

/// `text` with every identifier that is a whole word (a subscription id, a
/// resource group, a workspace) replaced by [`REDACTED`], by the proved
/// [`opentide_core::mask`]: never a redaction of our own.
pub fn mask(text: &str, identifiers: &[&str]) -> String {
    let identifiers: Vec<&str> = identifiers
        .iter()
        .copied()
        .filter(|identifier| !identifier.is_empty())
        .collect();
    opentide_core::mask::mask_identifiers(text, &identifiers, REDACTED)
}

/// `value` with every string masked ([`mask`]), then cut ([`shorten`]).
pub fn masked(value: &Json, identifiers: &[&str]) -> Json {
    match value {
        Json::Str(text) => Json::Str(shorten(&mask(text, identifiers))),
        Json::Array(items) => {
            Json::Array(items.iter().map(|item| masked(item, identifiers)).collect())
        }
        Json::Object(members) => Json::Object(
            members
                .iter()
                .map(|(key, item)| (key.clone(), masked(item, identifiers)))
                .collect(),
        ),
        other => other.clone(),
    }
}

impl Difference {
    /// The difference with every printed value, and its path, masked of
    /// `identifiers` ([`mask`]).
    #[must_use]
    pub fn masked(&self, identifiers: &[&str]) -> Self {
        Self {
            path: shorten(&mask(&self.path, identifiers)),
            kind: self.kind,
            expected: self
                .expected
                .as_ref()
                .map(|value| masked(value, identifiers)),
            observed: self
                .observed
                .as_ref()
                .map(|value| masked(value, identifiers)),
        }
    }
}

/// Whether a value placeholder a dry run writes for what only the send
/// knows (`<send-time:…>`, `<tenant-read:…>`, `<tenant:…>`): such a member
/// cannot be compared, and is not.
pub fn is_placeholder(value: &Json) -> bool {
    value.as_str().is_some_and(|text| {
        let text = text.trim();
        text.ends_with('>')
            && ["<send-time:", "<tenant-read:", "<tenant:"]
                .iter()
                .any(|prefix| text.starts_with(prefix))
    })
}

/// The body a deploy sends, given an [`AuditRequest`] body.
///
/// `opentide deploy --dry-run` shows a deployer platform's request as the
/// list of its writes, `[{"method", "url", "body"}]`, and drift hands an
/// auditor that list as it is ([`crate::connector::AuditRequest::body`]).
/// CrowdStrike, SentinelOne and Defender each write one rule with one
/// request, and compare the *sent* body with what the tenant holds: this is
/// that body, the `body` of the one write. Any other value is returned as it
/// is, so a body already unwrapped (the specifications' fixtures, a create's
/// rule alone) and a one-item list that is not a write (CrowdStrike's
/// update body, `[rule]`) are unchanged. A list of no writes, or of several,
/// is no single body and is returned as it is too.
///
/// A platform that reads the writes themselves (Splunk's `expected_settings`,
/// HarfangLab's `expectation`, which needs each write's `url`) does not call
/// this.
///
/// [`AuditRequest`]: crate::connector::AuditRequest
pub fn sent_body(body: &Json) -> &Json {
    if let Json::Array(writes) = body
        && let [write] = writes.as_slice()
        && ["method", "url"].iter().all(|key| write.get(key).is_some())
        && let Some(sent) = write.get("body")
    {
        return sent;
    }
    body
}

/// `expected` with each placeholder replaced by what the tenant holds at the
/// same path, or removed when it holds nothing there. A dry run cannot know
/// such a value without a tenant, so the held value stands in for it before the
/// deploy's check is called: a placeholder never makes the check reject, and
/// is never compared as text (specifications `specs/drift.md`, *The
/// comparison*).
pub fn resolve_placeholders(expected: &Json, held: &Json) -> Json {
    match expected {
        Json::Object(members) => {
            let mut out = opentide_compile::json::Object::new();
            for (key, value) in members {
                let theirs = held.get(key);
                if is_placeholder(value) {
                    if let Some(theirs) = theirs {
                        out.insert(key.clone(), theirs.clone());
                    }
                } else {
                    out.insert(
                        key.clone(),
                        resolve_placeholders(value, theirs.unwrap_or(&Json::Null)),
                    );
                }
            }
            Json::Object(out)
        }
        Json::Array(items) => {
            let theirs = held.as_array();
            let mut out = Vec::new();
            for (index, item) in items.iter().enumerate() {
                let there = theirs.and_then(|theirs| theirs.get(index));
                if is_placeholder(item) {
                    if let Some(there) = there {
                        out.push(there.clone());
                    }
                } else {
                    out.push(resolve_placeholders(item, there.unwrap_or(&Json::Null)));
                }
            }
            Json::Array(out)
        }
        other => other.clone(),
    }
}

/// Every field where the tenant's rule (`observed`) differs from the one a
/// deploy sends (`expected`), under `profile`, in the order of the expected
/// document, then the members only the tenant has. Empty: nothing identified.
/// The platform's unchanged check decides whether a rule is in sync
/// ([`crate::connector::Audit::of`]); this only explains.
pub fn diff(expected: &Json, observed: &Json, profile: &Profile) -> Vec<Difference> {
    let mut found = Vec::new();
    match (expected.as_object(), observed.as_object()) {
        (Some(ours), Some(theirs)) => {
            let owned = |key: &str| profile.owned.is_none_or(|owned| owned.contains(&key));
            // A kept member the deploy sends `null` is left out too: not set.
            let sent = |key: &str, value: &Json| !(value.is_null() && profile.kept.contains(&key));
            for (key, value) in ours
                .iter()
                .filter(|(key, value)| owned(key) && sent(key, value))
            {
                member(
                    profile,
                    &below_key(&[], key),
                    value,
                    theirs.get(key),
                    &mut found,
                );
            }
            if let Some(owned) = profile.owned {
                // An owned member the deploy leaves out must hold its
                // default on the tenant, unless the tenant keeps it.
                for key in owned
                    .iter()
                    .filter(|key| !ours.contains_key(**key) && !profile.kept.contains(key))
                {
                    if let Some(held) = theirs.get(*key) {
                        added(profile, &below_key(&[], key), held, &mut found);
                    }
                }
            } else if profile.report_added {
                for (key, held) in theirs.iter().filter(|(key, _)| !ours.contains_key(*key)) {
                    added(profile, &below_key(&[], key), held, &mut found);
                }
            }
        }
        _ => compare(profile, &[], expected, observed, &mut found),
    }
    found
}

/// Whether a path is one the server writes: a `server` pattern covers it.
fn is_server(profile: &Profile, at: &[Segment]) -> bool {
    profile
        .server
        .iter()
        .any(|server| path::covers_text(server, at))
}

/// One member a deploy sends, at `at`, against what the tenant holds there.
fn member(
    profile: &Profile,
    at: &[Segment],
    sent: &Json,
    held: Option<&Json>,
    found: &mut Vec<Difference>,
) {
    if is_placeholder(sent) || is_server(profile, at) {
        return;
    }
    let held = if profile.null_is_absent {
        held.filter(|held| !held.is_null())
    } else {
        held
    };
    let required =
        matches!(at.last(), Some(Segment::Key(key)) if profile.required.contains(&key.as_str()));
    match held {
        Some(held) => compare(profile, at, sent, held, found),
        None if !required && (empty(profile, sent) || (profile.omitted)(&path::join(at), sent)) => {
        }
        None => found.push(Difference {
            path: path::join(at),
            kind: Kind::Missing,
            expected: Some(shown(profile, at, sent)),
            observed: None,
        }),
    }
}

/// A member only the tenant's rule has: a difference unless it is the
/// server's, empty or the default.
fn added(profile: &Profile, at: &[Segment], held: &Json, found: &mut Vec<Difference>) {
    if is_server(profile, at) || empty(profile, held) || (profile.default)(&path::join(at), held) {
        return;
    }
    found.push(Difference {
        path: path::join(at),
        kind: Kind::Added,
        expected: None,
        observed: Some(shown(profile, at, held)),
    });
}

/// `sent` and `held`, both present, at `at`.
fn compare(
    profile: &Profile,
    at: &[Segment],
    sent: &Json,
    held: &Json,
    found: &mut Vec<Difference>,
) {
    let changed = |found: &mut Vec<Difference>| {
        found.push(Difference {
            path: path::join(at),
            kind: Kind::Changed,
            expected: Some(shown(profile, at, sent)),
            observed: Some(shown(profile, at, held)),
        });
    };
    match (sent, held) {
        (Json::Object(ours), Json::Object(theirs)) => {
            for (key, value) in ours {
                member(profile, &below_key(at, key), value, theirs.get(key), found);
            }
            if profile.report_added {
                for (key, value) in theirs.iter().filter(|(key, _)| !ours.contains_key(*key)) {
                    added(profile, &below_key(at, key), value, found);
                }
            }
        }
        (Json::Array(ours), Json::Array(theirs))
            if profile.sets.iter().any(|set| path::matches_text(set, at)) =>
        {
            // A set: its order and its repeated items are not differences.
            let canon = |items: &[Json]| {
                items
                    .iter()
                    .map(canonical)
                    .collect::<std::collections::BTreeSet<String>>()
            };
            if canon(ours) != canon(theirs) {
                changed(found);
            }
        }
        (Json::Array(ours), Json::Array(theirs)) => {
            if ours.len() == theirs.len() {
                for (index, (ours, theirs)) in ours.iter().zip(theirs).enumerate() {
                    compare(profile, &below_index(at, index), ours, theirs, found);
                }
            } else {
                changed(found);
            }
        }
        _ if is_placeholder(sent) => {}
        _ if !same_scalar(profile, at, sent, held) => changed(found),
        _ => {}
    }
}

/// Whether two values that are not both objects or lists are the same: a
/// number by its value (`5` and `5.0`), a duration by its seconds, a string
/// with or without the trailing whitespace the server trims, or both empty.
fn same_scalar(profile: &Profile, at: &[Segment], sent: &Json, held: &Json) -> bool {
    if let Some(same) = exact_integers(sent, held) {
        return same;
    }
    if let (Some(ours), Some(theirs)) = (number(sent), number(held)) {
        return (ours - theirs).abs() < f64::EPSILON;
    }
    if let (Json::Str(ours), Json::Str(theirs)) = (sent, held) {
        if profile
            .durations
            .iter()
            .any(|duration| path::matches_text(duration, at))
            && let (Some(ours), Some(theirs)) = ((profile.seconds)(ours), (profile.seconds)(theirs))
        {
            return ours == theirs;
        }
        if profile
            .final_newlines
            .iter()
            .any(|member| path::matches_text(member, at))
        {
            return ours.trim_end_matches('\n') == theirs.trim_end_matches('\n');
        }
        if profile.trim_end {
            return ours.trim_end() == theirs.trim_end();
        }
        return ours == theirs;
    }
    sent == held || (profile.empties_equal && is_empty(sent) && is_empty(held))
}

/// Whether two integers are equal, compared exactly (an id above 2^53 is not
/// rounded), or `None` when either is not an integer.
fn exact_integers(sent: &Json, held: &Json) -> Option<bool> {
    let wide = |value: &Json| match value {
        Json::Int(number) => Some(i128::from(*number)),
        Json::UInt(number) => Some(i128::from(*number)),
        _ => None,
    };
    Some(wide(sent)? == wide(held)?)
}

/// A number's value.
#[expect(
    clippy::cast_precision_loss,
    reason = "a rule's numbers (windows, thresholds, scores) are small; equal values stay equal"
)]
fn number(value: &Json) -> Option<f64> {
    match value {
        Json::Int(number) => Some(*number as f64),
        Json::UInt(number) => Some(*number as f64),
        Json::Float(number) => Some(*number),
        _ => None,
    }
}

/// A value as one canonical line, its object members sorted: two lists
/// compared as sets hold the same items when their lines are the same.
fn canonical(value: &Json) -> String {
    match value {
        Json::Object(members) => {
            let mut keys: Vec<&String> = members.keys().collect();
            keys.sort();
            let inner: Vec<String> = keys
                .into_iter()
                .map(|key| {
                    format!(
                        "{}:{}",
                        Json::Str(key.clone()).to_compact(),
                        members.get(key).map_or_else(String::new, canonical)
                    )
                })
                .collect();
            format!("{{{}}}", inner.join(","))
        }
        Json::Array(items) => format!(
            "[{}]",
            items.iter().map(canonical).collect::<Vec<_>>().join(",")
        ),
        other => number(other).map_or_else(|| other.to_compact(), |number| number.to_string()),
    }
}

/// [`is_empty`] under `profile`: a `false` is a value where the profile says so.
fn empty(profile: &Profile, value: &Json) -> bool {
    is_empty(value) && (profile.false_is_empty || value != &Json::Bool(false))
}

/// Whether a value is what an API answers for a member nobody set: `null`,
/// `false`, an empty string, list or object.
pub fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null | Json::Bool(false) => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap_or(Json::Null)
    }

    fn paths(found: &[Difference]) -> Vec<(String, &'static str)> {
        found
            .iter()
            .map(|difference| (difference.path.clone(), difference.kind.name()))
            .collect()
    }

    /// A number above `i64::MAX` (read as `UInt`) is the same as the float of
    /// its value, as a smaller one is: `same_scalar` and the set comparison
    /// both read it by value. 2^63 is the first such number, and a float
    /// holds it exactly.
    #[test]
    fn a_number_above_the_signed_range_is_compared_by_its_value() {
        let sent = json(r#"{"n": 9223372036854775808}"#);
        assert_eq!(sent.get("n"), Some(&Json::UInt(1 << 63)));
        let held = json(r#"{"n": 9223372036854775808.0}"#);
        assert!(diff(&sent, &held, &Profile::default()).is_empty());
        assert_eq!(
            paths(&diff(&sent, &json(r#"{"n": 1.0}"#), &Profile::default())),
            [("n".to_owned(), "changed")]
        );
        assert_eq!(
            number(&Json::UInt(1 << 63)),
            Some(9_223_372_036_854_775_808.0)
        );
        assert_eq!(canonical(&Json::UInt(1 << 63)), "9223372036854776000");
    }

    #[test]
    fn the_body_of_the_dry_runs_one_write_is_the_sent_body() {
        const SENT: &str = r#"{"name": "rule", "status": "active"}"#;
        let sent = json(SENT);
        let write = |method: &str| {
            json(&format!(
                r#"{{"method": "{method}", "url": "https://x.invalid/rules", "body": {SENT}}}"#
            ))
        };
        for method in ["POST", "PATCH", "PUT"] {
            let list = Json::Array(vec![write(method)]);
            assert_eq!(sent_body(&list), &sent, "{method}");
        }
        // The body of a write may itself be a list (CrowdStrike's update).
        const UPDATE: &str = r#"[{"id": "x", "name": "rule"}]"#;
        let list = json(&format!(
            r#"[{{"method": "PATCH", "url": "https://x.invalid/rules", "body": {UPDATE}}}]"#
        ));
        assert_eq!(sent_body(&list), &json(UPDATE));
    }

    #[test]
    fn a_body_that_is_not_one_write_is_returned_as_it_is() {
        let write = r#"{"method": "POST", "url": "https://x.invalid/rules", "body": {"a": 1}}"#;
        let cases = [
            // No write, and two: no single body.
            "[]".to_owned(),
            format!("[{write}, {write}]"),
            // An object, even one that looks like a write, is already a body.
            write.to_owned(),
            r#"{"data": {"name": "rule"}, "filter": {"accountIds": ["1"]}}"#.to_owned(),
            // CrowdStrike's update body: a one-rule list is not a write.
            r#"[{"id": "x", "name": "rule", "search": {"filter": "a"}}]"#.to_owned(),
            // A one-item list of an object missing a member of a write.
            r#"[{"method": "POST", "body": {"a": 1}}]"#.to_owned(),
            r#"[{"method": "POST", "url": "https://x.invalid/rules"}]"#.to_owned(),
            r#"["write"]"#.to_owned(),
            "null".to_owned(),
            r#""text""#.to_owned(),
        ];
        for case in cases {
            let body = json(&case);
            assert_eq!(sent_body(&body), &body, "{case}");
        }
    }

    #[test]
    fn the_same_rule_has_no_difference_whatever_the_server_adds() {
        let profile = Profile {
            server: &["id", "properties.lastModifiedUtc"],
            ..Profile::default()
        };
        let sent = json(r#"{"properties": {"query": "T | take 1", "severity": 5}}"#);
        let held = json(
            r#"{"id": "x", "properties": {"query": "T | take 1", "severity": 5.0, "lastModifiedUtc": "now", "tactics": []}}"#,
        );
        assert!(diff(&sent, &held, &profile).is_empty());
    }

    #[test]
    fn each_difference_names_its_path_and_kind() {
        let sent = json(r#"{"a": {"b": "one", "c": [1, 2]}, "d": "kept"}"#);
        let held = json(r#"{"a": {"b": "two", "c": [1, 3]}, "e": "by hand"}"#);
        assert_eq!(
            paths(&diff(&sent, &held, &Profile::default())),
            vec![
                ("a.b".to_owned(), "changed"),
                ("a.c[1]".to_owned(), "changed"),
                ("d".to_owned(), "missing"),
                ("e".to_owned(), "added"),
            ]
        );
    }

    #[test]
    fn a_member_only_the_tenant_has_is_reported_only_where_a_write_replaces() {
        let sent = json(r#"{"a": 1}"#);
        let held = json(r#"{"a": 1, "b": "by hand"}"#);
        let patching = Profile {
            report_added: false,
            ..Profile::default()
        };
        assert!(diff(&sent, &held, &patching).is_empty());
        assert_eq!(diff(&sent, &held, &Profile::default()).len(), 1);
    }

    #[test]
    fn a_profile_without_durations_of_its_own_reads_no_seconds() {
        assert_eq!(no_seconds("PT1H"), None);
        assert_eq!(no_seconds("3600"), None);
        let profile = Profile {
            durations: &["every"],
            ..Profile::default()
        };
        let sent = json(r#"{"every": "PT1H"}"#);
        let held = json(r#"{"every": "PT01H00M00S"}"#);
        assert_eq!(diff(&sent, &held, &profile).len(), 1);
        assert!(diff(&sent, &sent, &profile).is_empty());
    }

    #[test]
    fn durations_sets_trimming_and_defaults_follow_the_profile() {
        fn seconds(text: &str) -> Option<i64> {
            match text {
                "PT1H" | "PT01H00M00S" => Some(3600),
                _ => None,
            }
        }
        fn default(pattern: &str, value: &Json) -> bool {
            pattern == "trigger" && value.as_str() == Some("GreaterThan")
        }
        let profile = Profile {
            durations: &["every"],
            seconds,
            sets: &["tags"],
            trim_end: true,
            default,
            ..Profile::default()
        };
        let sent = json(r#"{"every": "PT01H00M00S", "tags": ["a", "b"], "query": "x\n"}"#);
        let held = json(
            r#"{"every": "PT1H", "tags": ["b", "a"], "query": "x", "trigger": "GreaterThan"}"#,
        );
        assert!(diff(&sent, &held, &profile).is_empty());
        let moved = json(r#"{"every": "PT1H", "tags": ["b"], "query": "x"}"#);
        assert_eq!(
            paths(&diff(&sent, &moved, &profile)),
            vec![("tags".to_owned(), "changed")]
        );
    }

    #[test]
    fn only_owned_members_are_compared_when_the_profile_names_them() {
        let profile = Profile {
            owned: Some(&["name", "groupSignalsBy"]),
            ..Profile::default()
        };
        let sent = json(r#"{"name": "r", "internal": 1}"#);
        let held = json(r#"{"name": "r", "internal": 2, "groupSignalsBy": ["host"]}"#);
        assert_eq!(
            paths(&diff(&sent, &held, &profile)),
            vec![("groupSignalsBy".to_owned(), "added")]
        );
    }

    #[test]
    fn placeholders_are_not_compared_and_secrets_are_not_printed() {
        let profile = Profile {
            secrets: &["webhook"],
            ..Profile::default()
        };
        let sent = json(r#"{"at": "<send-time:minute>", "webhook": "https://a/secret"}"#);
        let held = json(r#"{"at": "12:00", "webhook": "https://b/other"}"#);
        let found = diff(&sent, &held, &profile);
        assert_eq!(paths(&found), vec![("webhook".to_owned(), "changed")]);
        assert_eq!(found[0].expected, Some(Json::Str("<redacted>".into())));
        assert_eq!(found[0].observed, Some(Json::Str("<redacted>".into())));
    }

    #[test]
    fn long_strings_are_cut_for_the_report() {
        let long = "x".repeat(SHOWN_CHARS + 10);
        let shown = shown(
            &Profile::default(),
            &[Segment::Key("q".into())],
            &Json::Str(long),
        );
        assert_eq!(
            shown.as_str().map(|text| text.chars().count()),
            Some(SHOWN_CHARS + 1)
        );
    }

    #[test]
    fn a_secret_pattern_hides_a_value_below_it_and_only_the_path_it_names() {
        let profile = Profile {
            secrets: &["actions[].params"],
            ..Profile::default()
        };
        let sent = json(r#"{"actions": [{"id": "x", "params": {"token": "t1"}}]}"#);
        let held = json(r#"{"actions": [{"id": "y", "params": {"token": "t2"}}]}"#);
        let found = diff(&sent, &held, &profile);
        assert_eq!(
            found
                .iter()
                .map(|d| (d.path.as_str(), d.expected.clone(), d.observed.clone()))
                .collect::<Vec<_>>(),
            vec![
                (
                    "actions[0].id",
                    Some(Json::Str("x".into())),
                    Some(Json::Str("y".into()))
                ),
                (
                    "actions[0].params.token",
                    Some(Json::Str(REDACTED.into())),
                    Some(Json::Str(REDACTED.into()))
                ),
            ]
        );
    }

    #[test]
    fn a_value_is_cut_at_240_characters_on_a_character_boundary() {
        let exact = "x".repeat(SHOWN_CHARS);
        assert_eq!(shorten(&exact), exact);
        let long = "y".repeat(SHOWN_CHARS + 1);
        assert_eq!(shorten(&long), format!("{}…", "y".repeat(SHOWN_CHARS)));
        let wide = "é".repeat(SHOWN_CHARS + 5);
        let cut = shorten(&wide);
        assert_eq!(cut.chars().count(), SHOWN_CHARS + 1);
        assert_eq!(cut, format!("{}…", "é".repeat(SHOWN_CHARS)));
        assert_eq!(shorten(""), "");
    }

    #[test]
    fn identifiers_are_masked_as_whole_words_only() {
        assert_eq!(
            mask(
                "/subscriptions/sub-0001/resourceGroups/soc-rg/x sub-00012",
                &["sub-0001", "soc-rg", ""]
            ),
            "/subscriptions/<redacted>/resourceGroups/<redacted>/x sub-00012"
        );
        assert_eq!(mask("nothing here", &["secret"]), "nothing here");
        assert_eq!(mask("keep", &[]), "keep");
    }

    #[test]
    fn a_difference_is_masked_in_its_path_and_both_values() {
        let difference = Difference {
            path: "tags[0]".into(),
            kind: Kind::Changed,
            expected: Some(json(
                r#"{"id": "/subscriptions/sub-0001/x", "n": 3, "l": ["soc-rg"]}"#,
            )),
            observed: Some(Json::Str(format!("soc-rg {}", "z".repeat(SHOWN_CHARS + 1)))),
        };
        let masked = difference.masked(&["sub-0001", "soc-rg"]);
        assert_eq!(masked.path, "tags[0]");
        assert_eq!(masked.kind, Kind::Changed);
        assert_eq!(
            masked.expected,
            Some(json(
                r#"{"id": "/subscriptions/<redacted>/x", "n": 3, "l": ["<redacted>"]}"#
            ))
        );
        assert_eq!(
            masked.observed,
            Some(Json::Str(format!(
                "<redacted> {}…",
                "z".repeat(SHOWN_CHARS - 11)
            )))
        );
    }

    #[test]
    fn a_difference_alone_says_no_direction_and_not_expressible() {
        let difference = Difference {
            path: "a".into(),
            kind: Kind::Missing,
            expected: Some(Json::Int(1)),
            observed: None,
        };
        assert_eq!(
            difference.to_json().to_compact(),
            r#"{"path":"a","kind":"missing","expected":1,"observed":null,"direction":null,"expressible":false}"#
        );
    }

    #[test]
    fn a_required_member_is_a_difference_even_when_empty_and_an_omitted_value_is_not() {
        fn zero(_: &str, value: &Json) -> bool {
            *value == Json::Int(0)
        }
        let sent = json(r#"{"enabled": false, "count": 0, "list": []}"#);
        let held = json("{}");
        // Only an empty value may be left out; `enabled` must be held.
        let strict = Profile {
            required: &["enabled"],
            ..Profile::default()
        };
        assert_eq!(
            paths(&diff(&sent, &held, &strict)),
            vec![
                ("enabled".to_owned(), "missing"),
                ("count".to_owned(), "missing")
            ]
        );
        // `omitted` excuses a zero as well.
        let lenient = Profile {
            required: &["enabled"],
            omitted: zero,
            ..Profile::default()
        };
        assert_eq!(
            paths(&diff(&sent, &held, &lenient)),
            vec![("enabled".to_owned(), "missing")]
        );
        // `required` matches the member's own key, at any depth.
        let nested = json(r#"{"a": {"enabled": false}}"#);
        assert_eq!(
            paths(&diff(&nested, &json(r#"{"a": {}}"#), &strict)),
            vec![("a.enabled".to_owned(), "missing")]
        );
        assert!(diff(&nested, &json(r#"{"a": {}}"#), &Profile::default()).is_empty());
    }

    #[test]
    fn a_held_null_is_absent_or_a_value_by_the_profile() {
        let sent = json(r#"{"m": "x"}"#);
        let held = json(r#"{"m": null}"#);
        let absent = Profile {
            null_is_absent: true,
            ..Profile::default()
        };
        assert_eq!(
            paths(&diff(&sent, &held, &absent)),
            vec![("m".to_owned(), "missing")]
        );
        assert_eq!(
            paths(&diff(&sent, &held, &Profile::default())),
            vec![("m".to_owned(), "changed")]
        );
        // A null the tenant holds for an empty member is the member left out.
        let empty = json(r#"{"m": []}"#);
        assert!(diff(&empty, &held, &absent).is_empty());
    }

    #[test]
    fn two_empty_values_are_one_value_only_where_the_profile_says_so() {
        let sent = json(r#"{"m": []}"#);
        let held = json(r#"{"m": null}"#);
        let equal = Profile {
            empties_equal: true,
            ..Profile::default()
        };
        assert!(diff(&sent, &held, &equal).is_empty());
        assert_eq!(
            paths(&diff(&sent, &held, &Profile::default())),
            vec![("m".to_owned(), "changed")]
        );
        // Not an empty list against a full one.
        assert_eq!(
            paths(&diff(&sent, &json(r#"{"m": [1]}"#), &equal)),
            vec![("m".to_owned(), "changed")]
        );
    }

    #[test]
    fn a_set_ignores_order_and_repeats() {
        let profile = Profile {
            sets: &["tags"],
            ..Profile::default()
        };
        let sent = json(r#"{"tags": ["a", "a", "b"]}"#);
        assert!(diff(&sent, &json(r#"{"tags": ["b", "a"]}"#), &profile).is_empty());
        assert_eq!(
            paths(&diff(&sent, &json(r#"{"tags": ["a"]}"#), &profile)),
            vec![("tags".to_owned(), "changed")]
        );
    }

    #[test]
    fn a_default_excuses_a_member_only_the_tenant_has_not_one_the_rule_sends() {
        fn default(pattern: &str, value: &Json) -> bool {
            pattern == "max" && *value == Json::Int(100)
        }
        let profile = Profile {
            default,
            ..Profile::default()
        };
        // Held and not sent: the default is excused.
        assert!(diff(&json("{}"), &json(r#"{"max": 100}"#), &profile).is_empty());
        // Sent and not held: the deploy sends it, so it is a difference.
        assert_eq!(
            paths(&diff(&json(r#"{"max": 100}"#), &json("{}"), &profile)),
            vec![("max".to_owned(), "missing")]
        );
    }

    #[test]
    fn a_placeholder_is_replaced_by_the_held_value_or_removed_when_there_is_none() {
        let expected = json(
            r#"{"a": "<send-time:minute>", "b": {"c": "<tenant:x>", "d": 1, "e": "<tenant-read:y>"},
                "l": ["<tenant:z>", "k", "<send-time:w>"], "n": "plain", "m": "<not a placeholder>"}"#,
        );
        let held = json(
            r#"{"a": "12:00", "b": {"c": 7, "d": 2}, "l": ["first", "second"], "n": "other"}"#,
        );
        assert_eq!(
            resolve_placeholders(&expected, &held),
            json(
                r#"{"a": "12:00", "b": {"c": 7, "d": 1}, "l": ["first", "k"], "n": "plain",
                    "m": "<not a placeholder>"}"#
            )
        );
        // Nothing held at all: every placeholder path is removed.
        assert_eq!(
            resolve_placeholders(&expected, &Json::Null),
            json(r#"{"b": {"d": 1}, "l": ["k"], "n": "plain", "m": "<not a placeholder>"}"#)
        );
        // No placeholder, no change.
        assert_eq!(
            resolve_placeholders(&json(r#"{"a": [1, {"b": 2}]}"#), &held),
            json(r#"{"a": [1, {"b": 2}]}"#)
        );
    }

    #[test]
    fn integers_are_compared_exactly_and_other_numbers_by_value() {
        let one = |sent: &str, held: &str| {
            diff(
                &json(&format!(r#"{{"n": {sent}}}"#)),
                &json(&format!(r#"{{"n": {held}}}"#)),
                &Profile::default(),
            )
            .is_empty()
        };
        // Above 2^53 two different integers share an f64.
        assert!(one("9007199254740993", "9007199254740993"));
        assert!(!one("9007199254740993", "9007199254740992"));
        assert!(!one("1900000000000000001", "1900000000000000000"));
        assert!(one("1900000000000000001", "1900000000000000001"));
        assert!(one("5", "5.0"));
        assert!(!one("5", "5.5"));
        assert!(!one("-1", "18446744073709551615"));
        // Two integers above i64::MAX (read as unsigned) differ by one: the
        // same f64, so only the exact comparison tells them apart.
        assert!(!one("18446744073709551615", "18446744073709551614"));
        assert!(one("18446744073709551615", "18446744073709551615"));
    }

    #[test]
    fn a_placeholder_in_a_list_is_not_compared_with_what_the_tenant_holds() {
        let sent = json(r#"{"l": ["<tenant:z>", "k"]}"#);
        let held = json(r#"{"l": ["whatever", "k"]}"#);
        assert!(diff(&sent, &held, &Profile::default()).is_empty());
        // The item beside it is still compared.
        let held = json(r#"{"l": ["whatever", "other"]}"#);
        assert_eq!(
            paths(&diff(&sent, &held, &Profile::default())),
            vec![("l[1]".to_owned(), "changed")]
        );
    }

    #[test]
    fn a_secret_under_a_key_that_holds_special_characters_stays_redacted() {
        let profile = Profile {
            secrets: &["a\\.b", "c\\*", "d\\[0\\]"],
            ..Profile::default()
        };
        let sent = json(r#"{"a.b": {"t": "x"}, "c*": "x", "d[0]": "x", "a": {"b": "plain"}}"#);
        let held = json(r#"{"a.b": {"t": "y"}, "c*": "y", "d[0]": "y", "a": {"b": "other"}}"#);
        let found: Vec<(String, Option<Json>)> = diff(&sent, &held, &profile)
            .into_iter()
            .map(|d| (d.path, d.observed))
            .collect();
        let hidden = Some(Json::Str(REDACTED.into()));
        assert_eq!(
            found,
            vec![
                ("a\\.b.t".to_owned(), hidden.clone()),
                ("c\\*".to_owned(), hidden.clone()),
                ("d\\[0\\]".to_owned(), hidden),
                // The key `a` holding `b` is not the key `a.b`.
                ("a.b".to_owned(), Some(Json::Str("other".into()))),
            ]
        );
    }

    /// Each platform's `secrets` are its own profile's; a platform whose
    /// profile has none, one with no profile of its own and a plugin's have
    /// none.
    #[test]
    fn the_secrets_of_a_platform_are_its_own_profiles() {
        assert_eq!(
            secrets_of("elastic"),
            ["actions[].params", "response_actions[].params"]
        );
        assert_eq!(secrets_of("datadog"), ["message"]);
        assert_eq!(secrets_of("exabeam"), ["sequencesConfig.outcomes.email"]);
        let none: &[&str] = &[];
        for platform in [
            "sentinel",
            "microsoft_defender",
            "splunk",
            "sentinel_one",
            "harfanglab",
            "carbon_black_cloud",
            "sysdig",
            "graylog",
            "google_secops",
            "crowdstrike",
            "bitdefender",
            "a_plugin",
            "Elastic",
        ] {
            assert_eq!(secrets_of(platform), none, "{platform}");
        }
    }

    /// A path under one of the platform's `secrets` is a secret, one beside
    /// it is not, and a path that does not read is taken for one.
    #[test]
    fn a_secret_path_is_one_under_the_platforms_secrets_or_one_that_does_not_read() {
        assert!(is_secret_path("elastic", "actions[0].params"));
        assert!(is_secret_path("elastic", "actions[2].params.body"));
        assert!(!is_secret_path("elastic", "actions[0].group"));
        assert!(!is_secret_path("sentinel", "actions[0].params"));
        assert!(is_secret_path("datadog", "message"));
        assert!(!is_secret_path("datadog", "name"));
        assert!(is_secret_path("sentinel", "a["));
    }
}
