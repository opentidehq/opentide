//! What `opentide hygiene` compares (#hygiene): the rule a deploy would send
//! to a tenant (the compiled body) against the rule the tenant holds (the
//! connector's read of it), field by field.
//!
//! The comparison is the deploy's own idempotency check made to speak: a
//! deploy that finds the tenant's rule already as a write would leave it
//! sends nothing (`rule_unchanged`, #1711), and hygiene reports **no drift
//! exactly when that deploy would send nothing**. Each platform describes
//! what its API does to a rule in a [`Profile`]: the members the server
//! writes itself, the defaults it gives a member the rule leaves out, the
//! members it answers in another form (a duration in seconds), the lists
//! whose order it does not keep, and the members whose value a report never
//! prints. [`diff`] walks both documents under that profile and returns
//! every [`Difference`], each at its path; an empty list is a rule in sync.
//!
//! Nothing here reads a tenant or prints: the connectors read
//! ([`crate::connector::Auditor`]) and the command line reports.

use opentide_compile::Json;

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
    /// `{"path", "kind", "expected", "observed"}`.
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
        Json::Object(object)
    }
}

/// What a platform's API does to a rule between the write and the read.
///
/// A *pattern* names a member by its path with every list index written
/// `[]`: `properties.lastModifiedUtc`, `queries[].hasOptionalGroupByFields`.
#[derive(Clone, Copy, Debug)]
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
    /// *value* at *pattern* is that default.
    pub default: fn(pattern: &str, value: &Json) -> bool,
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
    /// Members whose values a report never prints (a webhook URL, a token):
    /// a difference there says only that the value changed.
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
            default: no_default,
            durations: &[],
            seconds: no_seconds,
            sets: &[],
            trim_end: false,
            secrets: &[],
        }
    }
}

/// The longest string a [`Difference`] shows, in characters: a query is
/// cut there, with `…`.
pub const SHOWN_CHARS: usize = 240;

/// What a report prints of a value at `pattern`: `"<redacted>"` for a
/// secret member, a long string cut to [`SHOWN_CHARS`], each member and
/// item likewise.
pub fn shown(profile: &Profile, pattern: &str, value: &Json) -> Json {
    if profile
        .secrets
        .iter()
        .any(|secret| matches(secret, pattern))
    {
        return Json::Str("<redacted>".into());
    }
    match value {
        Json::Str(text) if text.chars().count() > SHOWN_CHARS => {
            let cut: String = text.chars().take(SHOWN_CHARS).collect();
            Json::Str(format!("{cut}…"))
        }
        Json::Array(items) => Json::Array(
            items
                .iter()
                .map(|item| shown(profile, &format!("{pattern}[]"), item))
                .collect(),
        ),
        Json::Object(members) => Json::Object(
            members
                .iter()
                .map(|(key, item)| (key.clone(), shown(profile, &join(pattern, key), item)))
                .collect(),
        ),
        other => other.clone(),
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

/// Every field where the tenant's rule (`observed`) differs from the one a
/// deploy sends (`expected`), under `profile`, in the order of the expected
/// document, then the members only the tenant has. Empty: the rule is in
/// sync, and a deploy would send nothing.
pub fn diff(expected: &Json, observed: &Json, profile: &Profile) -> Vec<Difference> {
    let mut found = Vec::new();
    match (expected.as_object(), observed.as_object()) {
        (Some(ours), Some(theirs)) => {
            let owned = |key: &str| profile.owned.is_none_or(|owned| owned.contains(&key));
            for (key, value) in ours.iter().filter(|(key, _)| owned(key)) {
                member(profile, key, key, value, theirs.get(key), &mut found);
            }
            if let Some(owned) = profile.owned {
                // An owned member the deploy leaves out must hold its
                // default on the tenant.
                for key in owned.iter().filter(|key| !ours.contains_key(**key)) {
                    if let Some(held) = theirs.get(*key) {
                        added(profile, key, key, held, &mut found);
                    }
                }
            } else if profile.report_added {
                for (key, held) in theirs.iter().filter(|(key, _)| !ours.contains_key(*key)) {
                    added(profile, key, key, held, &mut found);
                }
            }
        }
        _ => compare(profile, "", "", expected, observed, &mut found),
    }
    found
}

/// `parent.key` (or `key` at the top).
fn join(parent: &str, key: &str) -> String {
    if parent.is_empty() {
        key.to_owned()
    } else {
        format!("{parent}.{key}")
    }
}

/// Whether `pattern` names the member at `at` (a pattern, list indexes
/// written `[]`).
fn matches(pattern: &str, at: &str) -> bool {
    pattern == at
}

/// One member a deploy sends, at `path` (`pattern` its pattern), against
/// what the tenant holds there.
fn member(
    profile: &Profile,
    path: &str,
    pattern: &str,
    sent: &Json,
    held: Option<&Json>,
    found: &mut Vec<Difference>,
) {
    if is_placeholder(sent) || profile.server.contains(&pattern) {
        return;
    }
    match held.filter(|held| !held.is_null()) {
        Some(held) => compare(profile, path, pattern, sent, held, found),
        None if is_empty(sent) || (profile.default)(pattern, sent) => {}
        None => found.push(Difference {
            path: path.to_owned(),
            kind: Kind::Missing,
            expected: Some(shown(profile, pattern, sent)),
            observed: None,
        }),
    }
}

/// A member only the tenant's rule has: a difference unless it is the
/// server's, empty or the default.
fn added(profile: &Profile, path: &str, pattern: &str, held: &Json, found: &mut Vec<Difference>) {
    if profile.server.contains(&pattern) || is_empty(held) || (profile.default)(pattern, held) {
        return;
    }
    found.push(Difference {
        path: path.to_owned(),
        kind: Kind::Added,
        expected: None,
        observed: Some(shown(profile, pattern, held)),
    });
}

/// `sent` and `held`, both present, at `path`.
fn compare(
    profile: &Profile,
    path: &str,
    pattern: &str,
    sent: &Json,
    held: &Json,
    found: &mut Vec<Difference>,
) {
    let changed = |found: &mut Vec<Difference>| {
        found.push(Difference {
            path: path.to_owned(),
            kind: Kind::Changed,
            expected: Some(shown(profile, pattern, sent)),
            observed: Some(shown(profile, pattern, held)),
        });
    };
    match (sent, held) {
        (Json::Object(ours), Json::Object(theirs)) => {
            for (key, value) in ours {
                member(
                    profile,
                    &join(path, key),
                    &join(pattern, key),
                    value,
                    theirs.get(key),
                    found,
                );
            }
            if profile.report_added {
                for (key, value) in theirs.iter().filter(|(key, _)| !ours.contains_key(*key)) {
                    added(profile, &join(path, key), &join(pattern, key), value, found);
                }
            }
        }
        (Json::Array(ours), Json::Array(theirs)) if profile.sets.contains(&pattern) => {
            let canon = |items: &[Json]| {
                let mut texts: Vec<String> = items.iter().map(canonical).collect();
                texts.sort();
                texts
            };
            if canon(ours) != canon(theirs) {
                changed(found);
            }
        }
        (Json::Array(ours), Json::Array(theirs)) => {
            if ours.len() == theirs.len() {
                let item = format!("{pattern}[]");
                for (index, (ours, theirs)) in ours.iter().zip(theirs).enumerate() {
                    compare(
                        profile,
                        &format!("{path}[{index}]"),
                        &item,
                        ours,
                        theirs,
                        found,
                    );
                }
            } else {
                changed(found);
            }
        }
        _ if is_placeholder(sent) => {}
        _ if !same_scalar(profile, pattern, sent, held) => changed(found),
        _ => {}
    }
}

/// Whether two values that are not both objects or lists are the same: a
/// number by its value (`5` and `5.0`), a duration by its seconds, a string
/// with or without the trailing whitespace the server trims, or both empty.
fn same_scalar(profile: &Profile, pattern: &str, sent: &Json, held: &Json) -> bool {
    if let (Some(ours), Some(theirs)) = (number(sent), number(held)) {
        return (ours - theirs).abs() < f64::EPSILON;
    }
    if let (Json::Str(ours), Json::Str(theirs)) = (sent, held) {
        if profile.durations.contains(&pattern)
            && let (Some(ours), Some(theirs)) = ((profile.seconds)(ours), (profile.seconds)(theirs))
        {
            return ours == theirs;
        }
        if profile.trim_end {
            return ours.trim_end() == theirs.trim_end();
        }
        return ours == theirs;
    }
    sent == held || (is_empty(sent) && is_empty(held))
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
        let shown = shown(&Profile::default(), "q", &Json::Str(long));
        assert_eq!(
            shown.as_str().map(|text| text.chars().count()),
            Some(SHOWN_CHARS + 1)
        );
    }
}
