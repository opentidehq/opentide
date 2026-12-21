//! Splunk's object kind other than rules, read back by `opentide drift`
//! (drift 1.15, *The starting kinds*): a search macro of the `[[macros]]` of
//! `platforms/splunk.toml` on one tenant (`splunk_search_macro`,
//! splunk-macros-1.0 "Drift").
//!
//! A macro is named by its identity on the tenant, `{app, name, arity}`, as
//! the macros state file keys it. What it expects is what the file's enabled
//! entry would send ([`Macro`]); what it reads is the stanza in its app
//! (`GET /servicesNS/nobody/<app>/configs/conf-macros/<stanza>`); and the
//! verdict is the deploy's own check ([`macros::unchanged`]), so a macro is
//! `drifted` exactly when deploy would write it. Nothing here writes.

use opentide_compile::Json;

use super::Splunk;
use super::macros::{self, HeldMacro, Identity, Macro, OWNER, Sharing};
use crate::connector::{
    Audit, AuditError, AuditFailure, AuditState, BoxFuture, KindAuditor, KindFinding, KindRequest,
    TenantContext,
};
use crate::drift::path::Segment;
use crate::drift::{Difference, Kind, shown};

/// A search macro of `platforms/splunk.toml`, on one tenant.
pub const SEARCH_MACRO: &str = "splunk_search_macro";
/// The kinds this module reads, after `rule`.
pub const KINDS: [&str; 1] = [SEARCH_MACRO];
/// The note of a macro the state file records and the file no longer holds
/// for the tenant: retirable, not drift (deploy's `splunk_macro_retirable`).
pub const RETIRABLE: &str = macros::RETIRABLE;

/// The fields a finding can name, in the order the differences list them:
/// the content, then the ACL's sharing and owner, then `disabled`.
pub const FIELDS: [&str; 9] = [
    "definition",
    "args",
    "iseval",
    "validation",
    "errormsg",
    "description",
    "sharing",
    "owner",
    "disabled",
];

/// A macro's key as a report names it: `{app, name, arity}`.
#[must_use]
pub fn macro_key(identity: &Identity) -> Json {
    Json::object([
        ("app", Json::str(&identity.app)),
        ("name", Json::str(&identity.name)),
        (
            "arity",
            Json::Int(i64::try_from(identity.arity).unwrap_or(i64::MAX)),
        ),
    ])
}

/// The identity a key names, when it is `{app, name, arity}`.
#[must_use]
pub fn identity_of(key: &Json) -> Option<Identity> {
    let app = key.get("app")?.as_str()?;
    let name = key.get("name")?.as_str()?;
    let arity = usize::try_from(key.get("arity")?.as_i64()?).ok()?;
    Some(Identity::new(app, name, arity))
}

/// The request for the macro *wanted*, which the file's enabled entry would
/// send to the tenant: its identity and every managed field.
#[must_use]
pub fn macro_request(wanted: &Macro) -> KindRequest {
    KindRequest {
        kind: SEARCH_MACRO,
        remote_id: None,
        input: Json::object([
            ("app", Json::str(&wanted.app)),
            ("name", Json::str(&wanted.name)),
            (
                "arity",
                Json::Int(i64::try_from(wanted.arity()).unwrap_or(i64::MAX)),
            ),
            (
                "args",
                Json::Array(wanted.args.iter().map(Json::str).collect()),
            ),
            ("definition", Json::str(&wanted.definition)),
            ("iseval", Json::Bool(wanted.iseval)),
            ("validation", Json::str(&wanted.validation)),
            ("errormsg", Json::str(&wanted.errormsg)),
            ("description", Json::str(&wanted.description)),
            ("sharing", Json::str(wanted.sharing.as_str())),
        ]),
    }
}

/// The macro a request's input expects; `None` when the input is not the
/// form [`macro_request`] writes.
#[must_use]
pub fn wanted_of(input: &Json) -> Option<Macro> {
    let text = |key: &str| input.get(key).and_then(Json::as_str);
    let args = input
        .get("args")?
        .as_array()?
        .iter()
        .map(|arg| arg.as_str().map(str::to_owned))
        .collect::<Option<Vec<String>>>()?;
    let iseval = match input.get("iseval")? {
        Json::Bool(flag) => *flag,
        _ => return None,
    };
    let wanted = Macro::new(text("app")?, text("name")?, text("definition")?)
        .with_args(args)
        .with_iseval(iseval)
        .with_validation(text("validation")?, text("errormsg")?)
        .with_description(text("description")?)
        .with_sharing(Sharing::parse(text("sharing")?)?);
    // The arity the key names is the argument count the entry sends.
    let arity = usize::try_from(input.get("arity")?.as_i64()?).ok()?;
    (arity == wanted.arity()).then_some(wanted)
}

/// A field of *held* in the form a difference shows and a write-back reads:
/// `args` a list, `iseval` and `disabled` booleans (`null` for a word that is
/// no Splunk boolean), anything else text.
fn held_field(held: &HeldMacro, field: &str) -> Json {
    match field {
        "definition" => Json::str(&held.definition),
        "args" => Json::Array(held.args.iter().map(Json::str).collect()),
        "iseval" => held.iseval.map_or(Json::Null, Json::Bool),
        "validation" => Json::str(&held.validation),
        "errormsg" => Json::str(&held.errormsg),
        "description" => Json::str(&held.description),
        "sharing" => Json::str(&held.sharing),
        "owner" => Json::str(&held.owner),
        _ => Json::Bool(held.disabled),
    }
}

/// A field of *wanted* in the same form: the owner is always `nobody`, and
/// the stanza is always enabled.
fn wanted_field(wanted: &Macro, field: &str) -> Json {
    match field {
        "definition" => Json::str(&wanted.definition),
        "args" => Json::Array(wanted.args.iter().map(Json::str).collect()),
        "iseval" => Json::Bool(wanted.iseval),
        "validation" => Json::str(&wanted.validation),
        "errormsg" => Json::str(&wanted.errormsg),
        "description" => Json::str(&wanted.description),
        "sharing" => Json::str(wanted.sharing.as_str()),
        "owner" => Json::str(OWNER),
        _ => Json::Bool(false),
    }
}

/// What the tenant holds, by field, in the form the differences name it:
/// what a write-back reads.
#[must_use]
pub fn held_json(held: &HeldMacro) -> Json {
    Json::object(FIELDS.map(|field| (field, held_field(held, field))))
}

/// The fields that differ, each `changed`, in [`FIELDS`] order: those of the
/// deploy's own check ([`macros::differences`]).
#[must_use]
pub fn macro_differences(wanted: &Macro, held: &HeldMacro) -> Vec<Difference> {
    macros::differences(wanted, held)
        .into_iter()
        .map(|field| {
            let at = [Segment::Key(field.to_owned())];
            Difference {
                path: field.to_owned(),
                kind: Kind::Changed,
                expected: Some(shown(&super::DRIFT, &at, &wanted_field(wanted, field))),
                observed: Some(shown(&super::DRIFT, &at, &held_field(held, field))),
            }
        })
        .collect()
}

/// The verdict on the stanza the tenant answered (*held*, `None` when it
/// answered `404` naming it, or only another app's entry): `missing` without
/// it, else the deploy's own check ([`macros::unchanged`]) decides between
/// `in_sync` and `drifted`, and a drifted macro holds what the tenant holds
/// ([`held_json`]).
#[must_use]
pub fn macro_audit_held(wanted: &Macro, held: Option<&HeldMacro>) -> Audit {
    let Some(held) = held else {
        return Audit::without_held(AuditState::Missing, Vec::new());
    };
    if macros::unchanged(wanted, held) {
        return Audit::without_held(AuditState::InSync, Vec::new());
    }
    Audit::without_held(AuditState::Drifted, macro_differences(wanted, held))
        .with_held(held_json(held))
}

/// [`macro_audit_held`] for an answer as Splunk sends it (`{"entry": [...]}`,
/// or `null` for a `404` naming the stanza): only the entry of the wanted
/// macro's identity, in its app, is its stanza.
#[must_use]
pub fn macro_audit_answer(wanted: &Macro, answer: Option<&serde_json::Value>) -> Audit {
    let held = answer.and_then(|answer| HeldMacro::of(answer, &wanted.identity()));
    macro_audit_held(wanted, held.as_ref())
}

/// The read of [`KindAuditor::audit_kind`], kept apart so that an absent
/// expectation never reaches it.
fn expected(request: &KindRequest) -> Result<Macro, AuditError> {
    wanted_of(&request.input).ok_or(AuditError::new(AuditFailure::Unreadable))
}

impl Splunk {
    async fn audit_macro(
        &self,
        cx: TenantContext<'_>,
        request: &KindRequest,
    ) -> Result<Vec<KindFinding>, AuditError> {
        let wanted = expected(request)?;
        let identity = wanted.identity();
        let held = self.read_macro(cx, &identity).await?;
        Ok(vec![KindFinding {
            key: macro_key(&identity),
            remote_id: None,
            audit: macro_audit_held(&wanted, held.as_ref()),
            notes: Vec::new(),
        }])
    }
}

impl KindAuditor for Splunk {
    /// One macro, read by `GET` only: its stanza in its app, the read deploy
    /// makes before it writes. A macro the file no longer holds is
    /// retirable, never read.
    fn audit_kind<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a KindRequest,
    ) -> BoxFuture<'a, Result<Vec<KindFinding>, AuditError>> {
        Box::pin(async move {
            match request.kind {
                SEARCH_MACRO => self.audit_macro(cx, request).await,
                _ => Err(AuditError::new(AuditFailure::Unreadable)),
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_wanted_field_reads_iseval_from_the_macro() {
        let eval = wanted().with_iseval(true);
        assert_eq!(wanted_field(&eval, "iseval"), Json::Bool(true));
        assert_eq!(wanted_field(&wanted(), "iseval"), Json::Bool(false));
    }

    fn wanted() -> Macro {
        Macro::new("search", "corp_by_user", "index=main user=\"$user$\"")
            .with_args(["user"])
            .with_validation("len(\"$user$\") > 0", "user must not be empty")
            .with_description("By user.")
            .with_sharing(Sharing::Global)
    }

    fn held(content: serde_json::Value, acl: serde_json::Value) -> HeldMacro {
        HeldMacro::from_entry(&serde_json::json!({
            "name": "corp_by_user(1)",
            "updated": "2026-12-16T14:02:11+00:00",
            "acl": acl,
            "content": content,
        }))
        .unwrap()
    }

    fn same() -> HeldMacro {
        held(
            serde_json::json!({
                "args": "user",
                "definition": "index=main user=\"$user$\"",
                "description": "By user.",
                "disabled": false,
                "errormsg": "user must not be empty",
                "iseval": "0",
                "validation": "len(\"$user$\") > 0",
            }),
            serde_json::json!({"app": "search", "owner": "nobody", "sharing": "global"}),
        )
    }

    /// A request carries every field the entry sends, and reads back as the
    /// same macro; an input of another shape is no macro.
    #[test]
    fn a_request_reads_back_as_the_macro_it_was_made_from() {
        let request = macro_request(&wanted());
        assert_eq!(request.kind, SEARCH_MACRO);
        assert_eq!(request.remote_id, None);
        assert_eq!(wanted_of(&request.input), Some(wanted()));
        assert_eq!(
            identity_of(&request.input),
            Some(Identity::new("search", "corp_by_user", 1))
        );
        // An arity that is not the argument count, a sharing word Splunk's
        // configuration refuses, a boolean as text: none is a macro.
        for (key, value) in [
            ("arity", Json::Int(2)),
            ("sharing", Json::str("user")),
            ("iseval", Json::str("0")),
            ("args", Json::Array(vec![Json::Int(1)])),
        ] {
            let mut input = request.input.clone();
            if let Json::Object(members) = &mut input {
                members.insert(key.into(), value);
            }
            assert_eq!(wanted_of(&input), None, "{key}");
        }
        assert_eq!(identity_of(&Json::Null), None);
        assert_eq!(
            identity_of(&Json::object([
                ("app", Json::str("search")),
                ("name", Json::str("x")),
                ("arity", Json::Int(-1)),
            ])),
            None
        );
    }

    /// The key names the identity, as the state file does.
    #[test]
    fn the_key_is_app_name_and_arity() {
        assert_eq!(
            macro_key(&Identity::new("search", "corp", 2)).to_compact(),
            r#"{"app":"search","name":"corp","arity":2}"#
        );
    }

    /// In sync is the deploy's own check: no difference, nothing held.
    #[test]
    fn a_stanza_deploy_would_not_write_is_in_sync() {
        let audit = macro_audit_held(&wanted(), Some(&same()));
        assert_eq!(audit.state, AuditState::InSync);
        assert!(audit.differences.is_empty());
        assert!(audit.held.is_none());
        let missing = macro_audit_held(&wanted(), None);
        assert_eq!(missing.state, AuditState::Missing);
        assert!(missing.held.is_none());
    }

    /// Each field deploy would write is a difference of its own, with both
    /// values in the form a write-back reads, and the tenant's values held.
    #[test]
    fn each_field_deploy_would_write_is_a_difference_with_both_values() {
        let changed = held(
            serde_json::json!({
                "args": "who",
                "definition": "index=other",
                "description": "Other.",
                "disabled": "1",
                "errormsg": "other",
                "iseval": "yes",
                "validation": "true()",
            }),
            serde_json::json!({"app": "search", "owner": "admin", "sharing": "app"}),
        );
        let audit = macro_audit_held(&wanted(), Some(&changed));
        assert_eq!(audit.state, AuditState::Drifted);
        let paths: Vec<&str> = audit.differences.iter().map(|d| d.path.as_str()).collect();
        assert_eq!(paths, FIELDS);
        let by = |path: &str| {
            audit
                .differences
                .iter()
                .find(|difference| difference.path == path)
                .unwrap()
        };
        assert_eq!(
            by("args").observed,
            Some(Json::Array(vec![Json::str("who")]))
        );
        assert_eq!(
            by("args").expected,
            Some(Json::Array(vec![Json::str("user")]))
        );
        assert_eq!(by("iseval").observed, Some(Json::Bool(true)));
        assert_eq!(by("iseval").expected, Some(Json::Bool(false)));
        assert_eq!(by("disabled").observed, Some(Json::Bool(true)));
        assert_eq!(by("disabled").expected, Some(Json::Bool(false)));
        assert_eq!(by("owner").expected, Some(Json::str("nobody")));
        assert_eq!(by("owner").observed, Some(Json::str("admin")));
        assert_eq!(by("sharing").expected, Some(Json::str("global")));
        assert_eq!(by("sharing").observed, Some(Json::str("app")));
        assert!(
            audit
                .differences
                .iter()
                .all(|difference| difference.kind == Kind::Changed)
        );
        let held = audit.held.unwrap();
        let held = held.json();
        assert_eq!(held.get("definition"), Some(&Json::str("index=other")));
        assert_eq!(held.get("validation"), Some(&Json::str("true()")));
        assert_eq!(held.get("errormsg"), Some(&Json::str("other")));
        assert_eq!(held.get("description"), Some(&Json::str("Other.")));
        assert_eq!(held.get("iseval"), Some(&Json::Bool(true)));
        assert_eq!(held.get("disabled"), Some(&Json::Bool(true)));
    }

    /// An `iseval` that is no Splunk boolean differs, and is held as `null`:
    /// nothing a write-back can write.
    #[test]
    fn an_iseval_that_is_no_boolean_is_held_as_null() {
        let mut odd = same();
        odd.iseval = None;
        let audit = macro_audit_held(&wanted(), Some(&odd));
        assert_eq!(audit.state, AuditState::Drifted);
        assert_eq!(audit.differences.len(), 1);
        assert_eq!(audit.differences[0].observed, Some(Json::Null));
        assert_eq!(audit.held.unwrap().json().get("iseval"), Some(&Json::Null));
    }

    /// Only the entry of the identity's app is its stanza: another app's,
    /// even global, is `missing`; no answer is `missing`.
    #[test]
    fn another_apps_entry_is_missing() {
        let answer = |app: &str| {
            serde_json::json!({"entry": [{
                "name": "corp_by_user(1)",
                "acl": {"app": app, "owner": "nobody", "sharing": "global"},
                "content": {
                    "args": "user",
                    "definition": "index=main user=\"$user$\"",
                    "description": "By user.",
                    "errormsg": "user must not be empty",
                    "iseval": "0",
                    "validation": "len(\"$user$\") > 0",
                },
            }]})
        };
        assert_eq!(
            macro_audit_answer(&wanted(), Some(&answer("search"))).state,
            AuditState::InSync
        );
        assert_eq!(
            macro_audit_answer(&wanted(), Some(&answer("corp_soc"))).state,
            AuditState::Missing
        );
        assert_eq!(
            macro_audit_answer(&wanted(), None).state,
            AuditState::Missing
        );
    }

    /// A request of another kind, or an input that is no macro, is unreadable
    /// before anything is read.
    #[test]
    fn an_input_that_is_no_macro_is_unreadable() {
        let request = KindRequest {
            kind: SEARCH_MACRO,
            remote_id: None,
            input: Json::Null,
        };
        assert_eq!(
            expected(&request).unwrap_err(),
            AuditError::new(AuditFailure::Unreadable)
        );
    }
}
