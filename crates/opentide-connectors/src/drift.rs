//! Drift detection's read-back (specifications `drift-1.0`, RFC 0024): one
//! rule read from its tenant by its remote id, and compared with the body a
//! deploy would send by **that platform's deploy unchanged check**, the one
//! that decides a deploy skips the write. A rule is [`State::InSync`]
//! exactly when the next deploy would send it nothing; a platform keeps no
//! second comparison for drift.
//!
//! A [`Reader`] only reads: it makes the read a deploy makes before it
//! writes, and nothing else. A platform without one is reported
//! `unsupported` by `opentide drift`, never in sync.

use crate::ConnectorError;
use crate::connector::{BoxFuture, TenantContext};
use opentide_compile::Json;
use opentide_compile::json::Object;

/// What the repository expects of a rule on a tenant: the plan's action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    /// Deployed and enabled (a create or an update).
    Enabled,
    /// Deployed and turned off (a DISABLEMENT).
    Disabled,
    /// Gone (a DELETION).
    Absent,
}

impl Expect {
    /// Its name, as a finding's `expect` prints it.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Enabled => "enabled",
            Self::Disabled => "disabled",
            Self::Absent => "absent",
        }
    }
}

/// One rule [`Reader::read`] reads back and compares.
#[derive(Clone, Debug, PartialEq)]
pub struct Request {
    /// The rule's id on the tenant: deployment state's binding on a platform
    /// whose tenants assign ids, otherwise the id the deploy derives.
    pub rule_id: String,
    /// What the rule should be.
    pub expect: Expect,
    /// The body the dry run compiles for the tenant (`Json::Null` for a
    /// DELETION), in the shape the dry run shows it.
    pub body: Json,
}

/// What the tenant holds of a rule, against what was expected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// The next deploy would send nothing.
    InSync,
    /// Held, but the deploy's check finds [`Drift::differences`].
    Drifted,
    /// Expected, and not on the tenant.
    Missing,
    /// Expected gone, and still on the tenant.
    Lingering,
}

impl State {
    /// Its name, as `--json` prints it.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::InSync => "in_sync",
            Self::Drifted => "drifted",
            Self::Missing => "missing",
            Self::Lingering => "lingering",
        }
    }
}

/// How a held value differs from the expected one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Both there, with other values.
    Changed,
    /// Sent, and not held.
    Missing,
    /// Held, and not sent.
    Added,
}

impl Kind {
    /// Its name, as `--json` prints it.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Changed => "changed",
            Self::Missing => "missing",
            Self::Added => "added",
        }
    }
}

/// One path the deploy's check found different, at the depth that check
/// compares (a Datadog owned property, a Sentinel member of `properties`,
/// an Elastic field), with the value at that path on each side.
#[derive(Clone, Debug, PartialEq)]
pub struct Difference {
    /// The path: `isEnabled`, `properties.enabled`.
    pub path: String,
    /// How it differs.
    pub kind: Kind,
    /// What the deploy would send there; `None` when it sends nothing.
    pub expected: Option<Json>,
    /// What the tenant holds there; `None` when it holds nothing.
    pub observed: Option<Json>,
}

impl Difference {
    /// The difference at *path* between *expected* and *observed*; a held
    /// `null` is nothing held.
    #[must_use]
    pub fn at(path: impl Into<String>, expected: Option<&Json>, observed: Option<&Json>) -> Self {
        let observed = observed.filter(|value| !value.is_null());
        let kind = match (expected, observed) {
            (None, _) => Kind::Added,
            (Some(_), None) => Kind::Missing,
            (Some(_), Some(_)) => Kind::Changed,
        };
        Self {
            path: path.into(),
            kind,
            expected: expected.cloned(),
            observed: observed.cloned(),
        }
    }

    /// The difference of the member *key* of two objects, at
    /// `<prefix><key>`.
    #[must_use]
    pub fn of_member(prefix: &str, key: &str, expected: &Object, observed: &Object) -> Self {
        Self::at(
            format!("{prefix}{key}"),
            expected.get(key),
            observed.get(key),
        )
    }
}

/// [`Reader::read`]'s answer.
#[derive(Clone, Debug, PartialEq)]
pub struct Drift {
    /// The verdict.
    pub state: State,
    /// Each path that differs, for [`State::Drifted`].
    pub differences: Vec<Difference>,
}

/// The dry run's placeholders for what it cannot know without a tenant
/// (drift-1.0, The comparison): a path whose expected value holds one is not
/// compared.
pub const PLACEHOLDERS: [&str; 3] = ["<send-time:", "<tenant-read:", "<tenant:"];

/// Whether *value* holds a dry-run placeholder anywhere.
#[must_use]
pub fn holds_placeholder(value: &Json) -> bool {
    match value {
        Json::Str(text) => PLACEHOLDERS.iter().any(|mark| text.contains(mark)),
        Json::Array(items) => items.iter().any(holds_placeholder),
        Json::Object(members) => members.values().any(holds_placeholder),
        _ => false,
    }
}

impl Drift {
    /// The verdict on what the tenant answered (*held*, `None` when it has
    /// no such rule) for *expect*: a DELETION is in sync when nothing is
    /// held and lingering otherwise; a rule expected deployed is missing
    /// when nothing is held, else *check* (the platform's deploy unchanged
    /// check, as differences) decides. A difference whose expected value
    /// holds a dry-run placeholder is not compared.
    pub fn of<Held>(
        expect: Expect,
        held: Option<&Held>,
        check: impl FnOnce(&Held) -> Vec<Difference>,
    ) -> Self {
        let (state, differences) = match (expect, held) {
            (Expect::Absent, None) => (State::InSync, Vec::new()),
            (Expect::Absent, Some(_)) => (State::Lingering, Vec::new()),
            (Expect::Enabled | Expect::Disabled, None) => (State::Missing, Vec::new()),
            (Expect::Enabled | Expect::Disabled, Some(held)) => {
                let found: Vec<Difference> = check(held)
                    .into_iter()
                    .filter(|difference| {
                        !difference.expected.as_ref().is_some_and(holds_placeholder)
                    })
                    .collect();
                if found.is_empty() {
                    (State::InSync, found)
                } else {
                    (State::Drifted, found)
                }
            }
        };
        Self { state, differences }
    }
}

/// Reads a rule back from its tenant and compares it with the body a
/// deploy would send, with the platform's deploy unchanged check. It writes
/// nothing.
pub trait Reader: Send + Sync {
    /// Reads *request*'s rule on the tenant of *cx* and compares it.
    ///
    /// # Errors
    ///
    /// The tenant could not be reached, or refused the read, or answered a
    /// body that is not a rule.
    fn read<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a Request,
    ) -> BoxFuture<'a, Result<Drift, ConnectorError>>;
}

/// Whether *error* means the tenant was never reached (a credential unset,
/// no answer, an interruption): `not_reached`. Otherwise the tenant answered
/// and refused the read, or sent what is not a rule: `unreadable`.
#[must_use]
pub fn not_reached(error: &ConnectorError) -> bool {
    matches!(
        error,
        ConnectorError::Unreachable { .. }
            | ConnectorError::Timeout { .. }
            | ConnectorError::Setup { .. }
            | ConnectorError::MissingCredential { .. }
            | ConnectorError::Gateway { .. }
            | ConnectorError::Cancelled
            | ConnectorError::NetworkUnavailable { .. }
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        Json::parse(text).unwrap_or(Json::Null)
    }

    fn changed(path: &str) -> Difference {
        Difference::at(path, Some(&Json::Bool(true)), Some(&Json::Bool(false)))
    }

    #[test]
    fn each_name_is_the_spec_s() {
        assert_eq!(
            [Expect::Enabled, Expect::Disabled, Expect::Absent].map(Expect::name),
            ["enabled", "disabled", "absent"]
        );
        assert_eq!(
            [
                State::InSync,
                State::Drifted,
                State::Missing,
                State::Lingering
            ]
            .map(State::name),
            ["in_sync", "drifted", "missing", "lingering"]
        );
        assert_eq!(
            [Kind::Changed, Kind::Missing, Kind::Added].map(Kind::name),
            ["changed", "missing", "added"]
        );
    }

    #[test]
    fn a_difference_s_kind_is_which_side_holds_a_value() {
        let one = Json::Int(1);
        let two = Json::Int(2);
        assert_eq!(
            Difference::at("a", Some(&one), Some(&two)).kind,
            Kind::Changed
        );
        assert_eq!(Difference::at("a", Some(&one), None).kind, Kind::Missing);
        assert_eq!(
            Difference::at("a", Some(&one), Some(&Json::Null)),
            Difference {
                path: "a".into(),
                kind: Kind::Missing,
                expected: Some(one.clone()),
                observed: None,
            }
        );
        assert_eq!(
            Difference::at("b", None, Some(&two)),
            Difference {
                path: "b".into(),
                kind: Kind::Added,
                expected: None,
                observed: Some(two),
            }
        );
        let expected = json(r#"{"k": 1}"#);
        let observed = json(r#"{"k": 3}"#);
        let (Some(expected), Some(observed)) = (expected.as_object(), observed.as_object()) else {
            panic!("objects");
        };
        assert_eq!(
            Difference::of_member("properties.", "k", expected, observed),
            Difference {
                path: "properties.k".into(),
                kind: Kind::Changed,
                expected: Some(Json::Int(1)),
                observed: Some(Json::Int(3)),
            }
        );
    }

    #[test]
    fn a_deletion_is_in_sync_only_when_nothing_is_held() {
        let held = json(r#"{"id": "x"}"#);
        let never = |_: &Json| -> Vec<Difference> { panic!("a deletion compares no body") };
        assert_eq!(Drift::of(Expect::Absent, None, never).state, State::InSync);
        assert_eq!(
            Drift::of(Expect::Absent, Some(&held), never),
            Drift {
                state: State::Lingering,
                differences: Vec::new()
            }
        );
    }

    #[test]
    fn a_rule_expected_deployed_is_missing_or_checked() {
        let held = json(r#"{"id": "x"}"#);
        let never = |_: &Json| -> Vec<Difference> { panic!("nothing held, nothing compared") };
        assert_eq!(
            Drift::of(Expect::Enabled, None, never).state,
            State::Missing
        );
        assert_eq!(
            Drift::of(Expect::Disabled, None, never).state,
            State::Missing
        );
        let same = Drift::of(Expect::Enabled, Some(&held), |_| Vec::new());
        assert_eq!(same.state, State::InSync);
        let off = Drift::of(Expect::Disabled, Some(&held), |seen| {
            assert_eq!(seen, &held);
            vec![changed("isEnabled")]
        });
        assert_eq!(
            off,
            Drift {
                state: State::Drifted,
                differences: vec![changed("isEnabled")]
            }
        );
    }

    #[test]
    fn a_placeholder_is_not_compared() {
        let held = json(r#"{"id": "x"}"#);
        let placeholder = Json::str("<tenant-read:notification:soc>");
        let only = Drift::of(Expect::Enabled, Some(&held), |_| {
            vec![Difference::at("n", Some(&placeholder), Some(&Json::Int(1)))]
        });
        assert_eq!(only.state, State::InSync);
        assert_eq!(only.differences, Vec::new());
        let nested = json(r#"{"a": [1, {"b": "x <send-time:now> y"}]}"#);
        let other = Drift::of(Expect::Enabled, Some(&held), |_| {
            vec![
                Difference::at("n", Some(&nested), Some(&Json::Int(1))),
                changed("enabled"),
            ]
        });
        assert_eq!(other.differences, vec![changed("enabled")]);
        assert_eq!(other.state, State::Drifted);
        // A held placeholder-like text is the tenant's, compared as any value.
        let kept = Drift::of(Expect::Enabled, Some(&held), |_| {
            vec![Difference::at("n", Some(&Json::Int(1)), Some(&placeholder))]
        });
        assert_eq!(kept.state, State::Drifted);
    }

    #[test]
    fn each_placeholder_mark_is_found() {
        for mark in PLACEHOLDERS {
            assert!(holds_placeholder(&Json::str(format!("{mark}x>"))), "{mark}");
        }
        assert!(!holds_placeholder(&Json::str("<tenants>")));
        assert!(!holds_placeholder(&Json::Int(3)));
        assert!(holds_placeholder(&json(r#"["a", "<tenant:x>"]"#)));
        assert!(!holds_placeholder(&json(r#"["a", "b"]"#)));
        assert!(holds_placeholder(&json(r#"{"k": "<send-time:t>"}"#)));
        assert!(!holds_placeholder(&json(r#"{"k": "v"}"#)));
    }

    #[test]
    fn only_a_tenant_never_answering_is_not_reached() {
        let tenant = |message: &str| ConnectorError::refused("datadog", "eu", message, None);
        assert!(!not_reached(&tenant("HTTP 403")));
        assert!(!not_reached(&ConnectorError::authentication(
            "datadog", "eu", "401"
        )));
        assert!(not_reached(&ConnectorError::Cancelled));
        assert!(not_reached(&ConnectorError::MissingCredential {
            platform: "datadog".into(),
            tenant: "eu".into(),
            key: "api_key".into(),
            variable: "DD_API_KEY".into(),
        }));
        assert!(not_reached(&ConnectorError::Unreachable {
            platform: "datadog".into(),
            tenant: "eu".into(),
            address: "a".into(),
            reason: "dns".into(),
        }));
        assert!(not_reached(&ConnectorError::Timeout {
            platform: "datadog".into(),
            tenant: "eu".into(),
            address: "a".into(),
            seconds: 30,
        }));
        assert!(not_reached(&ConnectorError::Setup {
            platform: "datadog".into(),
            tenant: "eu".into(),
            message: "site".into(),
        }));
        assert!(not_reached(&ConnectorError::Gateway {
            platform: "datadog".into(),
            tenant: "eu".into(),
            message: "502".into(),
            status: 502,
        }));
        assert!(not_reached(&ConnectorError::NetworkUnavailable {
            platform: "datadog".into(),
            tenant: "eu".into(),
        }));
        assert!(!not_reached(&ConnectorError::Answer {
            platform: "datadog".into(),
            tenant: "eu".into(),
            address: "a".into(),
            reason: "not json".into(),
        }));
    }
}
