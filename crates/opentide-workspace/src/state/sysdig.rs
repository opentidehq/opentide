//! Sysdig's bindings (deployment-state 1.13, sysdig-1.1 "Deployment state",
//! #3448): a Sysdig rule runs only through a policy, and deploy reconciles the
//! rule's policy membership against what it added before, so the binding
//! records more than the id.
//!
//! The object form is `{"id", "name", "policies", "replaces"?,
//! "replaces_name"?}`: the rule id, its name as deployed, the policy ids
//! deploy recorded (ascending, distinct), and the rule a replacement is
//! retiring. A Sysdig binding is always an object: a bare id string, the form
//! every other platform's binding takes, is refused
//! (`deployment_state_shape`).
//!
//! The shard keeps each tenant's object beside the id its verified map holds
//! ([`Shard::sysdig`]); an object whose `id` is not the tenant's id is stale
//! (the id was set again without it) and is neither read nor written.

use serde_json::{Map, Value};

use super::shard::{ExternalId, Shard, StateError, normalise_external_id, tenant_key};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Sysdig.as_str();

/// The keys a binding object may hold.
const KEYS: [&str; 7] = [
    "id",
    "name",
    "policies",
    "tuning",
    "replaces",
    "replaces_name",
    "replaces_tuning",
];

/// The rule a replacement is retiring (sysdig-1.1, Replacement), until it is
/// deleted. Built with [`Replaced::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Replaced {
    /// Its id, a canonical decimal integer.
    pub id: String,
    /// Its name, recorded at the replacement's create.
    pub name: String,
    /// Whether it is a tuning (`replaces_tuning`): its name is the tuned
    /// rule's, so retiring it leaves no policy (sysdig-1.1 1.8).
    pub tuning: bool,
}

/// What a Sysdig binding records beside the rule id. Built with
/// [`Recorded::new`] and [`Recorded::replacing`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Recorded {
    /// The rule's name as deployed (a tuning's `append_to_rule`).
    pub name: String,
    /// The policies deploy recorded as desired and that still hold the rule,
    /// ascending and distinct: empty for a tuning and for a disabled rule.
    pub policies: Vec<i64>,
    /// The rule a replacement is retiring.
    pub replaces: Option<Replaced>,
    /// Whether the rule is a tuning (`append_to_rule`, `tuning`): its name
    /// is the tuned rule's, so a delete or a prune leaves no policy, and
    /// `policies` is empty (deployment-state 1.15).
    pub tuning: bool,
}

/// A whole Sysdig binding, as a deploy records it. Built with
/// [`SysdigBinding::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct SysdigBinding {
    /// The Sysdig rule id, a canonical decimal integer.
    pub id: String,
    /// What it records beside the id.
    pub recorded: Recorded,
}

/// Whether the binding object *binding* names the rule *id*: as its own, or as
/// the one it still replaces, which is on the tenant until that is finished.
pub(super) fn names(binding: &Value, id: &str) -> bool {
    ["id", "replaces"]
        .iter()
        .any(|key| binding.get(key).and_then(Value::as_str) == Some(id))
}

/// The rules a Sysdig deploy took off the tenant, or found missing there: what
/// the writer of the inflight id record need not list for a cleanup
/// (deployment-state 1.39).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OffTenant {
    /// The ids a finished replacement retired: deleted, or gone before it.
    pub retired: Vec<String>,
    /// The ids the tenant answered not found for, whose rule was created
    /// again or adopted under another id.
    pub gone: Vec<String>,
}

impl OffTenant {
    /// Whether rule *id* is one of them.
    #[must_use]
    pub fn holds(&self, id: &str) -> bool {
        self.retired
            .iter()
            .chain(&self.gone)
            .any(|ended| ended == id)
    }
}

impl Replaced {
    /// The rule *id*, named *name*, that a replacement retires.
    pub fn new(id: impl Into<String>, name: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            name: name.into(),
            tuning: false,
        }
    }

    /// The same rule, a tuning when *tuning* ([`Replaced::tuning`]).
    #[must_use]
    pub fn with_tuning(mut self, tuning: bool) -> Self {
        self.tuning = tuning;
        self
    }
}

impl Recorded {
    /// The rule named *name*, held by *policies*, with no replacement
    /// pending.
    pub fn new(name: impl Into<String>, policies: impl Into<Vec<i64>>) -> Self {
        Self {
            name: name.into(),
            policies: policies.into(),
            replaces: None,
            tuning: false,
        }
    }

    /// The same record, of a tuning when *tuning* ([`Recorded::tuning`]):
    /// a tuning holds no policy.
    #[must_use]
    pub fn with_tuning(mut self, tuning: bool) -> Self {
        self.tuning = tuning;
        self
    }

    /// The same record, retiring *replaces* (`None`: nothing pending).
    #[must_use]
    pub fn replacing(mut self, replaces: Option<Replaced>) -> Self {
        self.replaces = replaces;
        self
    }
}

impl SysdigBinding {
    /// The rule *id* and what deployment state records beside it.
    pub fn new(id: impl Into<String>, recorded: Recorded) -> Self {
        Self {
            id: id.into(),
            recorded,
        }
    }
}

/// A binding's value as a shard holds it: its id, and what it records
/// beside. The id's shape is the caller's to check, as for every platform's
/// id.
///
/// # Errors
///
/// Why *value* is no Sysdig binding, as the end of a sentence that names it:
/// `"is a number, not ..."`, `"has key \"x\"; ..."`.
pub fn read(value: &Value) -> Result<(String, Recorded), String> {
    let object = match value {
        Value::Object(object) => object,
        other => {
            return Err(format!(
                "is {}, not a Sysdig binding object ({{\"id\", \"name\", \"policies\"}})",
                kind(other)
            ));
        }
    };
    if let Some(key) = object.keys().find(|key| !KEYS.contains(&key.as_str())) {
        return Err(format!(
            "has key {key:?}; a Sysdig binding holds only id, name, policies, tuning, replaces, \
             replaces_name and replaces_tuning"
        ));
    }
    let Some(Value::String(id)) = object.get("id") else {
        return Err("has no string id".to_owned());
    };
    let name = named(object.get("name"), "name")?;
    let Some(Value::Array(items)) = object.get("policies") else {
        return Err("has no policies array".to_owned());
    };
    let mut policies = Vec::with_capacity(items.len());
    for item in items {
        match item.as_i64().filter(|policy| *policy >= 1) {
            Some(policy) if !policies.contains(&policy) => policies.push(policy),
            Some(policy) => return Err(format!("lists policy {policy} twice")),
            None => {
                return Err(format!(
                    "lists policy {item}, which is not a Sysdig policy id (an integer of at \
                     least 1)"
                ));
            }
        }
    }
    policies.sort_unstable();
    let tuning = flag(object.get("tuning"), "tuning")?;
    if tuning && !policies.is_empty() {
        return Err("is a tuning with policies; a tuning joins no policy".to_owned());
    }
    let replaces = match (object.get("replaces"), object.get("replaces_name")) {
        (None, None) if object.contains_key("replaces_tuning") => {
            return Err("has replaces_tuning without replaces".into());
        }
        (None, None) => None,
        (Some(Value::String(replaced)), Some(replaced_name)) => {
            if let Err(error) = normalise_external_id(PLATFORM, &ExternalId::Text(replaced.clone()))
            {
                return Err(format!("replaces: {}", error.message));
            }
            Some(Replaced {
                id: replaced.clone(),
                name: named(Some(replaced_name), "replaces_name")?,
                tuning: flag(object.get("replaces_tuning"), "replaces_tuning")?,
            })
        }
        (Some(Value::String(_)), None) => return Err("has replaces without replaces_name".into()),
        (None, Some(_)) => return Err("has replaces_name without replaces".into()),
        (Some(other), _) => return Err(format!("replaces is {}, not a string", kind(other))),
    };
    if let Some(replaced) = &replaces
        && replaced.id == *id
    {
        return Err(replaces_itself(id));
    }
    Ok((
        id.clone(),
        Recorded {
            name,
            policies,
            replaces,
            tuning,
        },
    ))
}

/// The flag at *key*: absent is false, and only `true` is written
/// (deployment-state 1.15), so `false` or another value is refused.
fn flag(value: Option<&Value>, key: &str) -> Result<bool, String> {
    match value {
        None => Ok(false),
        Some(Value::Bool(true)) => Ok(true),
        Some(Value::Bool(false)) => Err(format!(
            "has {key} false; {key} is written only as true, and absent means false"
        )),
        Some(other) => Err(format!("{key} is {}, not true", kind(other))),
    }
}

/// The non-blank string at *key*.
fn named(value: Option<&Value>, key: &str) -> Result<String, String> {
    match value {
        Some(Value::String(text)) if !text.trim().is_empty() => Ok(text.clone()),
        Some(Value::String(_)) => Err(format!("has a blank {key}")),
        _ => Err(format!("has no string {key}")),
    }
}

/// What a JSON value is, as a message names it.
fn kind(value: &Value) -> &'static str {
    match value {
        Value::Null => "null",
        Value::Bool(_) => "a boolean",
        Value::Number(_) => "a number",
        Value::String(_) => "a string",
        Value::Array(_) => "an array",
        Value::Object(_) => "an object",
    }
}

/// The object form of the binding *id* and *recorded*: `policies` ascending
/// and distinct, `replaces` and `replaces_name` only for a replacement.
#[must_use]
pub fn object(id: &str, recorded: &Recorded) -> Value {
    let mut policies = recorded.policies.clone();
    policies.sort_unstable();
    policies.dedup();
    let mut object = Map::new();
    object.insert("id".into(), id.into());
    object.insert("name".into(), recorded.name.clone().into());
    object.insert(
        "policies".into(),
        Value::Array(policies.into_iter().map(Value::from).collect()),
    );
    if recorded.tuning {
        object.insert("tuning".into(), true.into());
    }
    if let Some(replaced) = &recorded.replaces {
        object.insert("replaces".into(), replaced.id.clone().into());
        object.insert("replaces_name".into(), replaced.name.clone().into());
        if replaced.tuning {
            object.insert("replaces_tuning".into(), Value::Bool(true));
        }
    }
    Value::Object(object)
}

/// Why a binding whose `replaces` is its own id is refused: a rule cannot
/// replace itself, and finishing that replacement would delete the rule the
/// binding names. A pending replacement of another rule is kept: the next
/// deploy finishes it (sysdig-1.1, Replacement).
fn replaces_itself(id: &str) -> String {
    format!("replaces rule {id}, itself")
}

/// `deployment_state_shape`: a binding a deploy would write is not one.
fn refused(tenant: &str, problem: &str) -> StateError {
    StateError::new(
        "deployment_state_shape",
        format!(
            "the {PLATFORM} binding for tenant {:?} {problem}",
            tenant.trim()
        ),
    )
}

impl Shard {
    /// What the tenant's Sysdig binding records beside its id: `None` when
    /// there is no binding.
    #[must_use]
    pub fn sysdig_recorded(&self, tenant: &str) -> Option<Recorded> {
        let id = self.get(PLATFORM, tenant)?;
        let value = self.sysdig.get(tenant_key(tenant))?;
        match read(value) {
            Ok((held, recorded)) if held == id => Some(recorded),
            _ => None,
        }
    }

    /// The tenant's Sysdig binding, whole.
    #[must_use]
    pub fn sysdig_binding(&self, tenant: &str) -> Option<SysdigBinding> {
        let recorded = self.sysdig_recorded(tenant)?;
        Some(SysdigBinding {
            id: self.get(PLATFORM, tenant)?.to_owned(),
            recorded,
        })
    }

    /// Binds the tenant's Sysdig rule as *binding* says, in the object form;
    /// the id as stored.
    ///
    /// # Errors
    ///
    /// The id is not a canonical decimal integer, the name is blank, a
    /// policy is below 1, or the rule replaced is not one
    /// (`deployment_state_shape`); the shard is left as it was.
    pub fn set_sysdig(
        &mut self,
        tenant: &str,
        binding: &SysdigBinding,
    ) -> Result<String, StateError> {
        let recorded = &binding.recorded;
        if recorded.name.trim().is_empty() {
            return Err(refused(tenant, "has a blank name"));
        }
        if let Some(policy) = recorded.policies.iter().find(|policy| **policy < 1) {
            return Err(refused(
                tenant,
                &format!("lists policy {policy}, which is not a Sysdig policy id"),
            ));
        }
        if recorded.tuning && !recorded.policies.is_empty() {
            return Err(refused(
                tenant,
                "is a tuning with policies; a tuning joins no policy",
            ));
        }
        if let Some(replaced) = &recorded.replaces {
            if replaced.name.trim().is_empty() {
                return Err(refused(tenant, "has a blank replaces_name"));
            }
            normalise_external_id(PLATFORM, &ExternalId::Text(replaced.id.clone()))
                .map_err(|error| refused(tenant, &format!("replaces: {}", error.message)))?;
            if replaced.id == binding.id {
                return Err(refused(tenant, &replaces_itself(&binding.id)));
            }
        }
        let stored = self.set(PLATFORM, tenant, &ExternalId::Text(binding.id.clone()))?;
        self.sysdig
            .insert(tenant_key(tenant).to_owned(), object(&stored, recorded));
        Ok(stored)
    }

    /// Removes the tenant's binding of *platform*, and a Sysdig one's object
    /// with it, so a later [`Shard::set`] of the same id cannot bring the
    /// old name and policies back; the id removed. Prefer it to
    /// [`Shard::remove`], which leaves the object.
    pub fn unbind(&mut self, platform: &str, tenant: &str) -> Option<String> {
        let removed = self.remove(platform, tenant);
        if platform == PLATFORM {
            self.sysdig.remove(tenant_key(tenant));
        }
        removed
    }

    /// The tenant's binding as the file writes it: another platform's bare
    /// id, or the Sysdig object the shard holds for *id*.
    ///
    /// # Errors
    ///
    /// A Sysdig id with no object for it (set without
    /// [`Shard::set_sysdig`]), which a bare id would leave unreadable.
    pub(crate) fn binding_json(
        &self,
        platform: &str,
        tenant: &str,
        id: &str,
    ) -> std::io::Result<Value> {
        if platform != PLATFORM {
            return Ok(Value::String(id.to_owned()));
        }
        match self.sysdig.get(tenant) {
            Some(value) if matches!(read(value), Ok((held, _)) if held == id) => Ok(value.clone()),
            _ => Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "the {PLATFORM} binding for tenant {tenant:?} (rule {id}) has no name or \
                     policies to write: a Sysdig binding is an object"
                ),
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;
    use crate::fs::FileSystem;
    use std::path::Path;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn recorded(name: &str, policies: &[i64]) -> Recorded {
        Recorded {
            tuning: false,
            name: name.to_owned(),
            policies: policies.to_vec(),
            replaces: None,
        }
    }

    fn shard_with(fs: &MemoryFs, sysdig: &str) -> Result<Shard, StateError> {
        let path = Path::new("/ws/.opentide/states/deployment").join(format!("{UUID}.json"));
        fs.write(
            &path,
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"sysdig": {{"eu3": {sysdig}}}}}}}"#
            ),
        );
        Shard::load(fs, Path::new("/ws"), UUID)
    }

    #[test]
    fn the_object_form_reads_with_its_policies_ascending() {
        let fs = MemoryFs::new();
        let shard = shard_with(
            &fs,
            r#"{"id": "20482", "name": "Shell (opentide)", "policies": [103, 7]}"#,
        )
        .unwrap();
        assert_eq!(shard.get(PLATFORM, " eu3 "), Some("20482"));
        assert_eq!(
            shard.sysdig_recorded("eu3"),
            Some(recorded("Shell (opentide)", &[7, 103]))
        );
        assert_eq!(
            shard.sysdig_binding("eu3").map(|binding| binding.id),
            Some("20482".to_owned())
        );
    }

    #[test]
    fn a_binding_object_out_of_shape_refuses_the_shard() {
        for (body, says) in [
            (r#""20482""#, "is a string, not a Sysdig binding object"),
            (
                r#"{"id": "1", "name": "n", "policies": [], "extra": 1}"#,
                r#"key "extra""#,
            ),
            (r#"{"name": "n", "policies": []}"#, "no string id"),
            (r#"{"id": 1, "name": "n", "policies": []}"#, "no string id"),
            (
                r#"{"id": "01", "name": "n", "policies": []}"#,
                "canonical decimal",
            ),
            (r#"{"id": "1", "policies": []}"#, "no string name"),
            (r#"{"id": "1", "name": " ", "policies": []}"#, "blank name"),
            (r#"{"id": "1", "name": "n"}"#, "no policies array"),
            (r#"{"id": "1", "name": "n", "policies": [0]}"#, "policy 0"),
            (
                r#"{"id": "1", "name": "n", "policies": ["7"]}"#,
                r#"policy "7""#,
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [1.5]}"#,
                "policy 1.5",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [7, 7]}"#,
                "policy 7 twice",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [], "replaces": "2"}"#,
                "without replaces_name",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [], "replaces_name": "m"}"#,
                "without replaces",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [], "replaces": 2, "replaces_name": "m"}"#,
                "replaces is a number",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [], "replaces": "x", "replaces_name": "m"}"#,
                "replaces: ",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [], "replaces": "2", "replaces_name": ""}"#,
                "blank replaces_name",
            ),
            ("[]", "is an array, not a Sysdig binding object"),
            ("7", "is a number"),
        ] {
            let fs = MemoryFs::new();
            let error = shard_with(&fs, body).unwrap_err();
            assert_eq!(error.code, "deployment_state_shape", "{body}");
            assert!(error.message.contains(says), "{body}: {}", error.message);
            assert!(
                error.message.contains("platforms.sysdig.eu3"),
                "{}",
                error.message
            );
        }
    }

    /// A pending replacement is read and written whole, for the next deploy
    /// to finish (#3449); a rule replacing itself is refused, read or
    /// written.
    #[test]
    fn a_pending_replacement_is_kept_and_one_of_itself_refused() {
        let fs = MemoryFs::new();
        let pending = shard_with(
            &fs,
            r#"{"id": "9", "name": "New", "policies": [7], "replaces": "8", "replaces_name": "Old"}"#,
        )
        .unwrap();
        assert_eq!(
            pending.sysdig_recorded("eu3"),
            Some(Recorded {
                replaces: Some(Replaced::new("8", "Old")),
                ..recorded("New", &[7])
            })
        );
        let itself = shard_with(
            &fs,
            r#"{"id": "9", "name": "New", "policies": [], "replaces": "9", "replaces_name": "Old"}"#,
        )
        .unwrap_err();
        assert_eq!(itself.code, "deployment_state_shape");
        assert!(
            itself.message.contains("replaces rule 9, itself"),
            "{}",
            itself.message
        );

        let mut shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": []}"#).unwrap();
        let replacing = |replaced: &str| SysdigBinding {
            id: "9".into(),
            recorded: Recorded {
                replaces: Some(Replaced::new(replaced, "Old")),
                ..recorded("New", &[])
            },
        };
        let refused = shard.set_sysdig("eu3", &replacing("9")).unwrap_err();
        assert_eq!(refused.code, "deployment_state_shape");
        assert!(refused.message.contains("itself"), "{}", refused.message);
        assert_eq!(shard.get(PLATFORM, "eu3"), Some("5"));
        assert_eq!(shard.set_sysdig("eu3", &replacing("8")).unwrap(), "9");
        assert_eq!(shard.sysdig_binding("eu3"), Some(replacing("8")));
        shard.save(&fs).unwrap();
        let text = String::from_utf8(fs.read(&shard.path).unwrap()).unwrap();
        assert!(
            text.contains(r#""replaces": "8""#) && text.contains(r#""replaces_name": "Old""#),
            "{text}"
        );
    }

    /// `replaces_tuning` is read and written only as `true`, and only with
    /// `replaces` (deployment-state 1.15).
    #[test]
    fn replaces_tuning_is_true_or_absent() {
        let fs = MemoryFs::new();
        let tuning = shard_with(
            &fs,
            r#"{"id": "9", "name": "New", "policies": [], "replaces": "8", "replaces_name": "Old", "replaces_tuning": true}"#,
        )
        .unwrap();
        let replaced = Replaced::new("8", "Old").with_tuning(true);
        assert_eq!(
            tuning.sysdig_recorded("eu3"),
            Some(recorded("New", &[]).replacing(Some(replaced.clone())))
        );
        for (binding, says) in [
            (
                r#"{"id": "9", "name": "New", "policies": [], "replaces": "8", "replaces_name": "Old", "replaces_tuning": false}"#,
                "replaces_tuning false",
            ),
            (
                r#"{"id": "9", "name": "New", "policies": [], "replaces": "8", "replaces_name": "Old", "replaces_tuning": "yes"}"#,
                "replaces_tuning is a string",
            ),
            (
                r#"{"id": "9", "name": "New", "policies": [], "replaces_tuning": true}"#,
                "replaces_tuning without replaces",
            ),
        ] {
            let refused = shard_with(&fs, binding).unwrap_err();
            assert_eq!(refused.code, "deployment_state_shape", "{binding}");
            assert!(
                refused.message.contains(says),
                "{binding}: {}",
                refused.message
            );
        }
        // Written only when it holds.
        let written = |tuning: bool| {
            object(
                "9",
                &recorded("New", &[])
                    .replacing(Some(Replaced::new("8", "Old").with_tuning(tuning))),
            )
        };
        assert_eq!(written(true)["replaces_tuning"], serde_json::json!(true));
        assert!(written(false).get("replaces_tuning").is_none());
    }

    #[test]
    fn a_write_is_the_object_form_with_sorted_keys_and_ascending_policies() {
        let fs = MemoryFs::new();
        let mut shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": []}"#).unwrap();
        let stored = shard
            .set_sysdig(
                " eu3",
                &SysdigBinding {
                    id: "20482".into(),
                    recorded: recorded("Shell", &[103, 7, 103, 1]),
                },
            )
            .unwrap();
        assert_eq!(stored, "20482");
        shard.save(&fs).unwrap();
        let text = String::from_utf8(fs.read(&shard.path).unwrap()).unwrap();
        assert_eq!(
            text,
            format!(
                "{{\n  \"object_uuid\": \"{UUID}\",\n  \"platforms\": {{\n    \"sysdig\": {{\n      \
                 \"eu3\": {{\n        \"id\": \"20482\",\n        \"name\": \"Shell\",\n        \
                 \"policies\": [\n          1,\n          7,\n          103\n        ]\n      }}\n    }}\n  }},\n  \
                 \"schema\": \"deployment.state::1.0\"\n}}\n"
            )
        );
        let again = Shard::load(&fs, Path::new("/ws"), UUID).unwrap();
        assert_eq!(
            again.sysdig_recorded("eu3"),
            Some(recorded("Shell", &[1, 7, 103]))
        );
    }

    /// A tuning's binding records `tuning: true` and no policy, read and
    /// written as deployment-state 1.15's valid fixture holds it; `false`, a
    /// tuning with policies, and another value are refused.
    #[test]
    fn a_tuning_is_recorded_as_tuning_true_and_its_bad_shapes_refused() {
        let fs = MemoryFs::new();
        let binding = r#"{"id": "20511", "name": "Terminal shell in container", "policies": [], "tuning": true}"#;
        let shard = shard_with(&fs, binding).unwrap();
        let tuned = shard.sysdig_recorded("eu3").unwrap();
        assert!(tuned.tuning);
        assert!(tuned.policies.is_empty());
        let text = shard.render().unwrap();
        assert!(
            text.contains("\"policies\": [],\n        \"tuning\": true\n"),
            "{text}"
        );
        // A rule that is not a tuning writes no key at all.
        let plain = shard_with(&fs, r#"{"id": "1", "name": "n", "policies": [7]}"#).unwrap();
        assert!(!plain.sysdig_recorded("eu3").unwrap().tuning);
        assert!(!plain.render().unwrap().contains("tuning"));
        for (body, says) in [
            (
                r#"{"id": "1", "name": "n", "policies": [103], "tuning": false}"#,
                "has tuning false",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [103], "tuning": true}"#,
                "is a tuning with policies",
            ),
            (
                r#"{"id": "1", "name": "n", "policies": [], "tuning": "yes"}"#,
                "tuning is a string, not true",
            ),
        ] {
            let refused = shard_with(&fs, body).unwrap_err();
            assert_eq!(refused.code, "deployment_state_shape", "{body}");
            assert!(
                refused.message.contains(says),
                "{body}: {}",
                refused.message
            );
        }
        let mut shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": []}"#).unwrap();
        let refused = shard
            .set_sysdig(
                "eu3",
                &SysdigBinding {
                    id: "6".into(),
                    recorded: Recorded {
                        tuning: true,
                        ..recorded("Base", &[7])
                    },
                },
            )
            .unwrap_err();
        assert!(
            refused.message.contains("a tuning with policies"),
            "{}",
            refused.message
        );
        assert_eq!(shard.get(PLATFORM, "eu3"), Some("5"));
    }

    #[test]
    fn a_write_out_of_shape_changes_nothing() {
        let fs = MemoryFs::new();
        let shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": [1]}"#).unwrap();
        let binding = |id: &str, recorded: Recorded| SysdigBinding {
            id: id.to_owned(),
            recorded,
        };
        let replaced = |id: &str, name: &str| Recorded {
            replaces: Some(Replaced::new(id, name)),
            ..recorded("n", &[])
        };
        let shape = "deployment_state_shape";
        for (bad, code, says) in [
            (binding("6", recorded(" ", &[])), shape, "blank name"),
            (binding("6", recorded("n", &[0])), shape, "policy 0"),
            (
                binding("6", replaced("7", "")),
                shape,
                "blank replaces_name",
            ),
            (binding("6", replaced("07", "m")), shape, "replaces: "),
            (
                binding("x", recorded("n", &[])),
                "external_id_shape",
                "canonical decimal",
            ),
        ] {
            let mut changed = shard.clone();
            let error = changed.set_sysdig("eu3", &bad).unwrap_err();
            assert_eq!(error.code, code);
            assert!(error.message.contains(says), "{}", error.message);
            assert_eq!(changed, shard);
        }
    }

    #[test]
    fn an_object_left_for_an_id_set_again_is_stale_and_not_written() {
        let fs = MemoryFs::new();
        let mut shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": [1]}"#).unwrap();
        shard
            .set(PLATFORM, "eu3", &ExternalId::Text("6".into()))
            .unwrap();
        assert_eq!(shard.sysdig_recorded("eu3"), None);
        // No bare id the next read would refuse: the write fails instead.
        let refused = shard.render().unwrap_err();
        assert!(refused.to_string().contains("(rule 6)"), "{refused}");
    }

    #[test]
    fn unbind_drops_the_object_so_a_later_set_brings_nothing_back() {
        let fs = MemoryFs::new();
        let mut shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": [1]}"#).unwrap();
        assert_eq!(shard.unbind(PLATFORM, " eu3 ").as_deref(), Some("5"));
        shard
            .set(PLATFORM, "eu3", &ExternalId::Text("5".into()))
            .unwrap();
        assert_eq!(shard.sysdig_recorded("eu3"), None);
        // Another platform's unbind leaves Sysdig's object alone.
        let mut other = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": [1]}"#).unwrap();
        assert_eq!(other.unbind("sentinel_one", "eu3"), None);
        assert!(other.sysdig_recorded("eu3").is_some());
    }

    #[test]
    fn another_platforms_id_is_written_bare() {
        let fs = MemoryFs::new();
        let mut shard = shard_with(&fs, r#"{"id": "5", "name": "n", "policies": [1]}"#).unwrap();
        // A same-named tenant of another platform never takes Sysdig's object.
        shard
            .set("sentinel_one", "eu3", &ExternalId::Text("5".into()))
            .unwrap();
        assert_eq!(
            shard.binding_json("sentinel_one", "eu3", "5").unwrap(),
            Value::String("5".into())
        );
        assert!(
            shard
                .binding_json(PLATFORM, "eu3", "5")
                .unwrap()
                .is_object()
        );
    }

    #[test]
    fn a_flag_that_is_an_object_is_refused_by_what_it_is() {
        let binding = serde_json::json!({"id": "1", "name": "a", "policies": [], "tuning": {}});
        assert_eq!(read(&binding).unwrap_err(), "tuning is an object, not true");
    }
}
