//! A `[[macros]]` or `[[lists]]` entry of `sysdig.toml` on a Sysdig tenant (sysdig-falco-1.0, RFC
//! 0029, #3457): one Falco macro or list entry per tenant, created, updated
//! and deleted through `/api/secure/falco/macros` and
//! `/api/secure/falco/lists`.
//!
//! What the tenant was seen to do (RFC 0029, F10 to F16) shapes every step:
//!
//! - an append is an entry of its own, and has no meaning without a base
//!   (`400`, `could not find the parent`);
//! - a second base of a name is refused (`without append flag`);
//! - a write is not checked against the entry's `version`: the last writer
//!   wins. The state file records the `version` deploy last left, an update
//!   reads the entry first ([`CHANGED`]) and again after ([`OVERWRITTEN`]);
//! - a name cannot change in place: an entry is addressed by its kind, name
//!   and append flag, so a rename is a new key;
//! - a macro some rule names cannot be deleted (`Undefined macro`,
//!   [`IN_USE`]); a list a macro names inside a value list can, and takes its
//!   appends: so a base is deleted only when a run retires definitions, after
//!   the checks of sysdig-falco-1.0, "Retiring a base".
//!
//! A run drives an entry in two steps: [`Client::apply_definition`] before the
//! tenant's rules (create, update), and [`Client::finish_definition`] after
//! them, for an entry that left the file (the delete of an append, a base
//! retired or left retirable).

use opentide_core::json::Object;
use opentide_workspace::sysdig_falco::{Key, Kind as EntryKind, StateEntry};
use serde::Deserialize;

use super::{
    ApiError, CREATE_UNCONFIRMED, Client, Failure, Json, REQUEST_FAILED, Warning, api_error,
    http_failure,
};
use crate::ConnectorError;
use crate::answer::Answer;
use crate::connector::Deletion;
use crate::deploy::listing::lists;
use crate::segment::seg;
use crate::transport::Method;

/// The code of an append whose base is on neither the tenant nor the run.
pub const BASE_MISSING: &str = "sysdig_falco_base_missing";
/// The code of a base whose name the tenant already defines.
pub const NAME_TAKEN: &str = "sysdig_falco_name_taken";
/// The code of a staging create refused because the tenant holds the key
/// more than once unrecorded: two bases of the name, or an append of the
/// name with the same text (sysdig-falco 1.3, "Outcomes").
pub const ENTRY_DUPLICATED: &str = "sysdig_falco_entry_duplicated";
/// The code of a staging create whose lookup failed: nothing is written,
/// never a create (sysdig-falco 1.3, "Outcomes").
pub const ENTRY_LOOKUP_FAILED: &str = "sysdig_falco_entry_lookup_failed";
/// The code (a log record at `WARNING` that does not raise the run's
/// warnings) of an entry a pull-request run bound through the tenant's
/// inflight record (sysdig-falco 1.3, "Outcomes").
pub const ENTRY_ADOPTED: &str = "sysdig_falco_entry_adopted";
/// The code of a bound entry that Sysdig manages.
pub const MANAGED: &str = "sysdig_falco_managed";
/// The code of a definition's write that was refused: the rules that name it
/// are held back for the run.
pub const FAILED: &str = "sysdig_falco_failed";
/// The code of a read-back after a `PUT` that shows a later write.
pub const OVERWRITTEN: &str = "sysdig_falco_overwritten";
/// The code (a warning) of an entry whose `version` is above the binding's.
pub const CHANGED: &str = "sysdig_falco_changed";
/// The code (a warning) of a bound entry the tenant lost, created again.
pub const RECREATED: &str = "sysdig_falco_recreated";
/// The code (a warning) of a base kept on the tenant until a run retires
/// definitions.
pub const RETIRABLE: &str = "sysdig_falco_retirable";
/// The code (a warning) of a base whose retire was skipped because a rule of
/// the run failed on the tenant.
pub const RETIRE_SKIPPED: &str = "sysdig_falco_retire_skipped";
/// The code of a base to retire on a tenant with no committed snapshot.
pub const UNVERIFIED: &str = "sysdig_falco_unverified";
/// The code of a delete Sysdig refused, or a base something still names.
pub const IN_USE: &str = "sysdig_falco_in_use";

/// The `origin` of an entry Sysdig manages.
const MANAGED_ORIGIN: &str = "Sysdig";

const MACROS: &str = "/api/secure/falco/macros";
const LISTS: &str = "/api/secure/falco/lists";

/// What a definition holds: a macro's condition, a list's items.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Content {
    /// A macro's condition.
    Condition(String),
    /// A list's items, in order.
    Items(Vec<String>),
}

impl Content {
    /// The kind of entry this content makes.
    #[must_use]
    pub const fn kind(&self) -> EntryKind {
        match self {
            Self::Condition(_) => EntryKind::Macro,
            Self::Items(_) => EntryKind::List,
        }
    }
}

/// One entry to apply to one tenant: create or update. Built with
/// [`DefinitionDeploy::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionDeploy {
    /// The macro's or list's name.
    pub name: String,
    /// Whether the entry appends to the definition of that name.
    pub append: bool,
    /// What it holds.
    pub content: Content,
    /// What the tenant's state file records for the entry's key.
    pub recorded: Option<StateEntry>,
    /// What other files record for the key, by other ids, in order: the first
    /// the tenant holds as this entry is taken when [`Self::recorded`] is gone
    /// from it (deployment-state 1.46, "Tenants of one backend").
    pub also_recorded: Vec<StateEntry>,
    /// A base of this name is written to the tenant earlier in the run: an
    /// append's base exists then, even where the tenant lacks it yet.
    pub base_in_run: bool,
    /// Why a create must not be sent: its id could not be kept
    /// (`deployment_state_ignored`, `deployment_state_unpersisted`), the code
    /// and the message. It refuses a create, and the create again of a lost
    /// entry, before any vendor call.
    pub create_refusal: Option<(&'static str, String)>,
    /// A pull or merge request's run, which records in the tenant's inflight
    /// record: its lookup's outcomes are those of sysdig-falco 1.3,
    /// "Pull-request staging". `None` in any other run.
    pub staging: Option<Staging>,
}

/// What a pull-request run's lookup knows of the tenant (sysdig-falco 1.3,
/// "Outcomes").
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Staging {
    /// The ids the tenant's state file and inflight record bind, under any
    /// key: an append among them is recorded, not a duplicate.
    pub recorded_ids: Vec<String>,
}

impl Staging {
    /// A staging run's lookup, *recorded_ids* bound by the state file or the
    /// record.
    #[must_use]
    pub fn new(recorded_ids: Vec<String>) -> Self {
        Self { recorded_ids }
    }
}

impl DefinitionDeploy {
    /// The entry *name* holding *content*, as an append when *append*, with
    /// nothing recorded.
    pub fn new(name: impl Into<String>, append: bool, content: Content) -> Self {
        Self {
            name: name.into(),
            append,
            content,
            recorded: None,
            also_recorded: Vec::new(),
            base_in_run: false,
            create_refusal: None,
            staging: None,
        }
    }

    /// The same entry, deployed by a pull-request run when *staging* is
    /// set.
    #[must_use]
    pub fn with_staging(mut self, staging: Option<Staging>) -> Self {
        self.staging = staging;
        self
    }

    /// The same entry, a create of it refused with *refusal* (the code and
    /// the message) when its id could not be kept.
    #[must_use]
    pub fn with_create_refusal(mut self, refusal: Option<(&'static str, String)>) -> Self {
        self.create_refusal = refusal;
        self
    }

    /// The same entry, recorded by other files as *entries* say too.
    #[must_use]
    pub fn with_also_recorded(mut self, entries: Vec<StateEntry>) -> Self {
        self.also_recorded = entries;
        self
    }

    /// The same entry, recorded as *recorded* says.
    #[must_use]
    pub fn with_recorded(mut self, recorded: Option<StateEntry>) -> Self {
        self.recorded = recorded;
        self
    }

    /// The same entry, its base written earlier in the run when
    /// *base_in_run*.
    #[must_use]
    pub fn with_base_in_run(mut self, base_in_run: bool) -> Self {
        self.base_in_run = base_in_run;
        self
    }

    /// The key it is addressed by.
    #[must_use]
    pub fn key(&self) -> Key {
        Key {
            kind: self.content.kind(),
            name: self.name.clone(),
            append: self.append,
        }
    }
}

/// How a run retires bases.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Retire {
    /// What still names the base, found by the run's checks (workspace
    /// rules, entries of the file, the snapshot's macros): each a name for the
    /// message. A base with a referrer is [`IN_USE`], and nothing is sent.
    pub referrers: Vec<String>,
    /// The ids of the appends to the base that the state file records: Sysdig
    /// deletes them with it, so the live read does not count them as someone
    /// else's.
    pub own_appends: Vec<String>,
}

impl Retire {
    /// A retire with *referrers*.
    #[must_use]
    pub fn new(referrers: Vec<String>) -> Self {
        Self {
            referrers,
            own_appends: Vec::new(),
        }
    }

    /// The same retire, the state file's appends to the base being
    /// *own_appends*.
    #[must_use]
    pub fn with_own_appends(mut self, own_appends: Vec<String>) -> Self {
        self.own_appends = own_appends;
        self
    }
}

/// What to do to an entry that left the file, after the tenant's rules:
/// delete an append, retire a base or leave it retirable. Built with
/// [`DefinitionFinish::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionFinish {
    /// What the state file records for the entry.
    pub recorded: StateEntry,
    /// A retire of bases is asked for, with what it found.
    pub retire: Option<Retire>,
}

impl DefinitionFinish {
    /// A finish of *recorded*.
    #[must_use]
    pub fn new(recorded: StateEntry) -> Self {
        Self {
            recorded,
            retire: None,
        }
    }

    /// The same finish, retiring bases as *retire* says.
    #[must_use]
    pub fn with_retire(mut self, retire: Option<Retire>) -> Self {
        self.retire = retire;
        self
    }
}

/// What a deploy did to an entry on a tenant: the `action` of the dry run's
/// and the result's rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionAction {
    /// The entry was created.
    Create,
    /// The entry was updated.
    Update,
    /// The tenant already held the entry as the run would write it.
    Unchanged,
    /// An append that left the file was deleted.
    Delete,
    /// A base that left the file is kept until a run retires definitions.
    Retirable,
    /// A base was deleted by a run that retires definitions.
    Retire,
}

impl DefinitionAction {
    /// The row's `action`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Create => "create",
            Self::Update => "update",
            Self::Unchanged => "unchanged",
            Self::Delete => "delete",
            Self::Retirable => "retirable",
            Self::Retire => "retire",
        }
    }
}

/// What the state file makes of an entry's deploy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BindingChange {
    /// The state entry stays as it is.
    Keep,
    /// Record this entry (a create, an update's new `version`).
    Record(StateEntry),
    /// The entry is gone: remove its state entry.
    Forget,
}

/// What a deploy of one entry on one tenant did.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionOutcome {
    /// What was done; `None` when nothing was.
    pub action: Option<DefinitionAction>,
    /// The state-file change, made whether a later request failed or not.
    pub state: BindingChange,
    /// Warnings raised.
    pub warnings: Vec<Warning>,
    /// The entry's failure.
    pub failure: Option<ApiError>,
    /// The writes that landed, in order.
    pub landed: Vec<String>,
}

impl DefinitionOutcome {
    fn new() -> Self {
        Self {
            action: None,
            state: BindingChange::Keep,
            warnings: Vec::new(),
            failure: None,
            landed: Vec::new(),
        }
    }

    fn warn(&mut self, event: &'static str, detail: String) {
        self.warnings.push(Warning { event, detail });
    }
}

/// An entry as the tenant answers it (`GET`, `groups?name=`, a write's
/// answer).
#[derive(Clone, Debug, Default, Deserialize)]
struct Entry {
    #[serde(default)]
    id: serde_json::Value,
    #[serde(default, deserialize_with = "or_default")]
    name: String,
    #[serde(default, deserialize_with = "or_default")]
    append: bool,
    #[serde(default, deserialize_with = "or_default")]
    origin: Option<String>,
    #[serde(default, deserialize_with = "or_default")]
    version: Option<u64>,
    #[serde(default, deserialize_with = "or_default")]
    condition: Option<ConditionIn>,
    #[serde(default, deserialize_with = "or_default")]
    items: Option<ItemsIn>,
}

/// A field that is `null` reads as its default, as one that is missing does:
/// one `null` must not make a whole answer unreadable.
fn or_default<'de, D, T>(deserializer: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de> + Default,
{
    Ok(Option::<T>::deserialize(deserializer)?.unwrap_or_default())
}

#[derive(Clone, Debug, Default, Deserialize)]
struct ConditionIn {
    #[serde(default, deserialize_with = "or_default")]
    condition: String,
}

#[derive(Clone, Debug, Default, Deserialize)]
struct ItemsIn {
    #[serde(default, deserialize_with = "or_default")]
    items: Vec<serde_json::Value>,
}

impl Entry {
    fn id_text(&self) -> String {
        match &self.id {
            serde_json::Value::String(text) => text.clone(),
            other => other.to_string(),
        }
    }

    /// Whether the id is a canonical decimal integer, as a state file keeps
    /// it.
    fn id_is_canonical(&self) -> bool {
        let id = self.id_text();
        id == "0"
            || (!id.is_empty() && !id.starts_with('0') && id.chars().all(|ch| ch.is_ascii_digit()))
    }

    fn managed(&self) -> bool {
        self.origin.as_deref() == Some(MANAGED_ORIGIN)
    }

    /// What the entry holds, as the run compares it.
    fn content(&self, kind: EntryKind) -> Content {
        match kind {
            EntryKind::Macro => Content::Condition(
                self.condition
                    .as_ref()
                    .map(|held| held.condition.clone())
                    .unwrap_or_default(),
            ),
            EntryKind::List => Content::Items(
                self.items
                    .iter()
                    .flat_map(|held| held.items.iter())
                    .map(|item| match item {
                        serde_json::Value::String(text) => text.clone(),
                        other => other.to_string(),
                    })
                    .collect(),
            ),
        }
    }
}

/// Whether the entry's content is what the run would write: a condition with
/// its trailing white space ignored, items in order.
fn same_content(wanted: &Content, held: &Content) -> bool {
    match (wanted, held) {
        (Content::Condition(wanted), Content::Condition(held)) => {
            wanted.trim_end() == held.trim_end()
        }
        (Content::Items(wanted), Content::Items(held)) => wanted == held,
        _ => false,
    }
}

/// What the entry *held*, as a `GET` answers it, holds: `None` when the answer
/// is no entry.
#[must_use]
pub fn held_content(kind: EntryKind, held: &Json) -> Option<Content> {
    let value = serde_json::to_value(held).ok()?;
    let entry: Entry = serde_json::from_value(value).ok()?;
    Some(entry.content(kind))
}

/// Whether the entry *held* is what the run would write for *wanted*: the
/// check the deploy skips an unchanged `PUT` by (`same_content`), and the
/// one `opentide drift` calls. `None` when the answer is no entry.
#[must_use]
pub fn unchanged(wanted: &Content, held: &Json) -> Option<bool> {
    held_content(wanted.kind(), held).map(|held| same_content(wanted, &held))
}

fn collection(kind: EntryKind) -> &'static str {
    match kind {
        EntryKind::Macro => MACROS,
        EntryKind::List => LISTS,
    }
}

/// The write body: the create's, or with *held* (`id`, `version`) the
/// update's.
fn body(def: &DefinitionDeploy, held: Option<(&str, u64)>) -> Json {
    let mut object = Object::new();
    if let Some((id, version)) = held {
        object.insert(
            "id".into(),
            id.parse::<i64>()
                .map_or_else(|_| Json::Str(id.to_owned()), Json::Int),
        );
        object.insert(
            "version".into(),
            Json::Int(i64::try_from(version).unwrap_or(i64::MAX)),
        );
    }
    object.insert("name".into(), Json::Str(def.name.clone()));
    object.insert("append".into(), Json::Bool(def.append));
    match &def.content {
        Content::Condition(condition) => {
            object.insert(
                "condition".into(),
                Json::object([("condition", Json::Str(condition.clone()))]),
            );
        }
        Content::Items(items) => {
            object.insert(
                "items".into(),
                Json::object([(
                    "items",
                    Json::Array(items.iter().cloned().map(Json::Str).collect()),
                )]),
            );
        }
    }
    Json::Object(object)
}

/// The code a `400` message maps to (falco-1.0, "Failure handling"):
/// matched case-insensitively as a substring; any other is [`FAILED`].
fn refusal_code(message: &str) -> &'static str {
    let message = message.to_lowercase();
    if message.contains("could not find the parent") {
        BASE_MISSING
    } else if message.contains("without append flag") {
        NAME_TAKEN
    } else {
        FAILED
    }
}

/// What `retire-staging` made of one staged entry.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StagedRetire {
    /// Deleted on the tenant.
    Deleted,
    /// Sysdig no longer has it (404 on the read, or on the delete).
    Gone,
    /// Left on the tenant: the ownership check failed (why).
    Left(String),
    /// Sysdig refused the delete, or a base still has an append not in
    /// `own_appends`: kept for the next run (code, message).
    Failed(&'static str, String),
}

impl Client<'_> {
    pub(super) fn entry_path(&self, kind: EntryKind, id: &str) -> Result<String, ConnectorError> {
        Ok(format!(
            "{}/{}",
            collection(kind),
            seg(&self.cx.tenant.label, id)?
        ))
    }

    /// Every entry of *name* (`GET .../groups?name=`), exactly that name.
    async fn entries_named(&self, kind: EntryKind, name: &str) -> Result<Vec<Entry>, Failure> {
        let action = format!("look up {} name '{name}'", kind.as_str());
        let query = url::form_urlencoded::Serializer::new(String::new())
            .append_pair("name", name)
            .finish();
        let answer = self
            .send(
                &Method::GET,
                &format!("{}/groups?{query}", collection(kind)),
                None,
                &action,
            )
            .await?;
        if answer.status >= 300 {
            return Err(http_failure(&action, &answer).into());
        }
        let entries: Vec<Entry> = serde_json::from_slice(&answer.body).map_err(|_| {
            ApiError::request(
                Some(answer.status),
                format!("{action}: the answer is not a list of entries"),
            )
        })?;
        Ok(entries
            .into_iter()
            .filter(|entry| entry.name == name)
            .collect())
    }

    /// The entry, or `None` when Sysdig no longer has it.
    async fn get_entry(&self, kind: EntryKind, id: &str) -> Result<Option<Entry>, Failure> {
        let action = format!("read {} {id}", kind.as_str());
        let answer = self
            .send(&Method::GET, &self.entry_path(kind, id)?, None, &action)
            .await?;
        if answer.status == 404 {
            return Ok(None);
        }
        Ok(Some(entry_of(&action, &answer)?))
    }

    /// Creates the entry. A create is sent once (falco-1.0, "Failure
    /// handling"): one with no answer, or a `5xx`, is [`CREATE_UNCONFIRMED`],
    /// since Sysdig may have created it, and a resent append would be a
    /// second one.
    async fn create_entry(
        &self,
        kind: EntryKind,
        name: &str,
        payload: &Json,
    ) -> Result<Entry, Failure> {
        let action = format!("create {} '{name}'", kind.as_str());
        let unconfirmed = |status: Option<u16>, why: String| ApiError {
            code: CREATE_UNCONFIRMED,
            status,
            message: format!(
                "{action}: {why}; Sysdig may have created the {}, so it is not sent again. If it \
                 did, find it in Sysdig Secure and delete it, or write its id into the tenant's state file by hand",
                kind.as_str()
            ),
        };
        let bytes = self.serialise(payload)?;
        let answer = match self
            .send(&Method::POST, collection(kind), Some(&bytes), &action)
            .await
        {
            Ok(answer) => answer,
            Err(Failure::Tenant(
                error @ (ConnectorError::Timeout { .. } | ConnectorError::Answer { .. }),
            )) => return Err(unconfirmed(None, format!("no answer ({error})")).into()),
            Err(Failure::Tenant(error @ ConnectorError::Unreachable { .. }))
                if self.unanswered.load(std::sync::atomic::Ordering::Relaxed) =>
            {
                return Err(unconfirmed(None, format!("no answer ({error})")).into());
            }
            Err(failure) => return Err(failure),
        };
        if answer.status >= 500 {
            return Err(unconfirmed(
                Some(answer.status),
                format!("HTTP {}: {}", answer.status, api_error(&answer)),
            )
            .into());
        }
        refused(&action, &answer)?;
        let entry = entry_of(&action, &answer)?;
        if !entry.id_is_canonical() || entry.version == Some(0) {
            self.landed(format!("{} created (its id is unreadable)", kind.as_str()));
            return Err(unconfirmed(
                Some(answer.status),
                format!(
                    "the answer carries no usable id ({}) or version",
                    entry.id_text()
                ),
            )
            .into());
        }
        self.landed(format!("{} {} created", kind.as_str(), entry.id_text()));
        Ok(entry)
    }

    /// Replaces the entry with *payload*; the entry as the tenant answers.
    async fn put_entry(&self, kind: EntryKind, id: &str, payload: &Json) -> Result<Entry, Failure> {
        let action = format!("update {} {id}", kind.as_str());
        let bytes = self.serialise(payload)?;
        let answer = self
            .send(
                &Method::PUT,
                &self.entry_path(kind, id)?,
                Some(&bytes),
                &action,
            )
            .await?;
        refused(&action, &answer)?;
        let entry = entry_of(&action, &answer)?;
        self.landed(format!("{} {id} updated", kind.as_str()));
        Ok(entry)
    }

    /// Deletes the entry; one already gone (`404`) is not an error
    /// ([`Deletion::confirmed_gone`], which the caller still confirms). A
    /// `400` that says `Undefined macro` is [`IN_USE`]: a rule names the
    /// macro.
    async fn delete_entry(&self, kind: EntryKind, id: &str) -> Result<Deletion, Failure> {
        let action = format!("delete {} {id}", kind.as_str());
        let answer = self
            .send(&Method::DELETE, &self.entry_path(kind, id)?, None, &action)
            .await?;
        if answer.status == 400 {
            let message = api_error(&answer);
            let code = if message.to_lowercase().contains("undefined macro") {
                IN_USE
            } else {
                FAILED
            };
            return Err(Failure::Rule(ApiError {
                code,
                status: Some(400),
                message: format!("{action}: Sysdig refused the delete (HTTP 400): {message}"),
            }));
        }
        if answer.status != 404 && answer.status >= 300 {
            return Err(http_failure(&action, &answer).into());
        }
        self.landed(format!("{} {id} deleted", kind.as_str()));
        Ok(if answer.status == 404 {
            Deletion::confirmed_gone(answer.earlier_copy_may_have_run)
        } else {
            Deletion::Deleted
        })
    }

    /// Creates or updates the entry on the tenant, as sysdig-falco-1.0's
    /// lifecycle says. An entry's failure is in the outcome; an `Err` is the
    /// tenant's (a refused token, an unreachable tenant).
    ///
    /// # Errors
    ///
    /// The tenant's failure.
    pub async fn apply_definition(
        &self,
        def: &DefinitionDeploy,
    ) -> Result<DefinitionOutcome, ConnectorError> {
        let mut outcome = DefinitionOutcome::new();
        self.take_landed();
        let ran = self.apply(def, &mut outcome).await;
        outcome.landed = self.take_landed();
        settle(ran, outcome, &def.name)
    }

    /// Finishes an entry that left the file, after the tenant's rules: an
    /// append is deleted, a base is left retirable or, when the run retires
    /// definitions, deleted.
    ///
    /// # Errors
    ///
    /// The tenant's failure.
    pub async fn finish_definition(
        &self,
        finish: &DefinitionFinish,
    ) -> Result<DefinitionOutcome, ConnectorError> {
        let mut outcome = DefinitionOutcome::new();
        self.take_landed();
        let ran = self.finish(finish, &mut outcome).await;
        outcome.landed = self.take_landed();
        settle(ran, outcome, &finish.recorded.name)
    }

    /// Deletes an entry a closed pull request's staging run created, after
    /// the ownership check: Sysdig reads it by id and finds the recorded
    /// name and append, and does not manage it. A base is kept while an
    /// append not in *`own_appends`* is on it. An entry that fails a check
    /// is left on the tenant.
    ///
    /// # Errors
    ///
    /// The tenant's failure.
    pub async fn retire_staged_definition(
        &self,
        recorded: &StateEntry,
        own_appends: &[String],
    ) -> Result<StagedRetire, ConnectorError> {
        self.take_landed();
        let ran = self.retire_staged(recorded, own_appends).await;
        self.take_landed();
        match ran {
            Ok(retired) => Ok(retired),
            Err(Failure::Rule(error)) => Ok(StagedRetire::Failed(error.code, error.message)),
            Err(Failure::Tenant(error)) => Err(error),
        }
    }

    async fn retire_staged(
        &self,
        recorded: &StateEntry,
        own_appends: &[String],
    ) -> Result<StagedRetire, Failure> {
        let id = &recorded.id;
        let Some(key) = recorded.key() else {
            return Ok(StagedRetire::Left(format!(
                "the state records id {id} with the unknown kind '{}'",
                recorded.kind
            )));
        };
        let kind = key.kind.as_str();
        let Some(held) = self.get_entry(key.kind, id).await? else {
            return self.confirm_gone(&key, id).await;
        };
        // An answer that is not this entry (`200 {}`, another id) proves
        // nothing: the entry is kept, not left and forgotten.
        if held.id_text() != *id || held.name.is_empty() {
            return Ok(StagedRetire::Failed(
                FAILED,
                format!(
                    "read {kind} {id}: Sysdig's answer is not that {kind} (id {}, name '{}'); it \
                     is not deleted",
                    held.id_text(),
                    held.name
                ),
            ));
        }
        if held.name != key.name || held.append != key.append {
            return Ok(StagedRetire::Left(format!(
                "{kind} id {id} is '{}' (append: {}) on the tenant, but the state records '{}' \
                 (append: {})",
                held.name, held.append, key.name, key.append
            )));
        }
        if held.managed() {
            return Ok(StagedRetire::Left(format!(
                "Sysdig manages the {kind} '{}' (id {id})",
                key.name
            )));
        }
        if !key.append {
            let foreign: Vec<String> = self
                .entries_named(key.kind, &key.name)
                .await?
                .iter()
                .filter(|entry| entry.append && !own_appends.contains(&entry.id_text()))
                .map(|entry| format!("append {}", entry.id_text()))
                .collect();
            if !foreign.is_empty() {
                return Ok(StagedRetire::Failed(
                    IN_USE,
                    format!(
                        "the base {kind} '{}' (id {id}) still has {}; it is not deleted",
                        key.name,
                        foreign.join(", ")
                    ),
                ));
            }
        }
        let deletion = self.delete_entry(key.kind, id).await?;
        if deletion == Deletion::Deleted {
            return Ok(StagedRetire::Deleted);
        }
        Ok(match self.confirm_gone(&key, id).await? {
            StagedRetire::Gone if deletion == Deletion::DeletedUnanswered => StagedRetire::Deleted,
            shown => shown,
        })
    }

    /// A `404` for the entry *id* is gone only when the name lookup, which
    /// answered, no longer lists it: a wrong base URL or a proxy's route
    /// answers `404` too, and would forget a live entry.
    async fn confirm_gone(&self, key: &Key, id: &str) -> Result<StagedRetire, Failure> {
        let named = self.entries_named(key.kind, &key.name).await?;
        let listed = lists(&named, |entry| entry.id_text() == id);
        Ok(if listed {
            StagedRetire::Failed(
                FAILED,
                format!(
                    "{} {id} answered 404, but Sysdig still lists it under '{}'; it is kept",
                    key.kind.as_str(),
                    key.name
                ),
            )
        } else {
            StagedRetire::Gone
        })
    }

    async fn apply(
        &self,
        def: &DefinitionDeploy,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let kind = def.content.kind();
        let Some(recorded) = def.recorded.clone() else {
            return self.create_new(def, outcome).await;
        };
        let found = match self.get_entry(kind, &recorded.id).await? {
            Some(held) => Some((recorded.clone(), held)),
            None => self.also_held(def).await?,
        };
        let Some((bound, held)) = found else {
            outcome.warn(
                RECREATED,
                format!(
                    "the {} '{}' (id {}) is gone from the tenant, so it is created again",
                    kind.as_str(),
                    def.name,
                    recorded.id
                ),
            );
            return self.create_new(def, outcome).await;
        };
        if held.managed() {
            return Err(managed(kind, &def.name, &bound.id).into());
        }
        if held.name != def.name || held.append != def.append {
            return Err(ApiError {
                code: FAILED,
                status: None,
                message: format!(
                    "{} {} is '{}'{} on the tenant, not '{}'{}: the state file does not name \
                     this entry",
                    kind.as_str(),
                    bound.id,
                    held.name,
                    if held.append { " (an append)" } else { "" },
                    def.name,
                    if def.append { " (an append)" } else { "" },
                ),
            }
            .into());
        }
        let version = held.version.unwrap_or(1);
        let content = held.content(kind);
        if same_content(&def.content, &content) {
            outcome.action = Some(DefinitionAction::Unchanged);
            let entry = state_of(def, &bound.id, Some(version));
            if entry != recorded {
                outcome.state = BindingChange::Record(entry);
            }
            return Ok(());
        }
        // Sysdig does not check `version`: a version above the recorded one
        // is someone else's write since the last deploy, overwritten here.
        if let Some(recorded) = bound.version
            && version > recorded
        {
            outcome.warn(
                CHANGED,
                format!(
                    "the {} '{}' (id {}) is at version {version} on the tenant, above the {recorded} \
                     deploy last left: it was changed since, and is overwritten with the file's",
                    kind.as_str(),
                    def.name,
                    bound.id
                ),
            );
        }
        let payload = body(def, Some((&bound.id, version)));
        let answered = self.put_entry(kind, &bound.id, &payload).await?;
        let put_version = answered
            .version
            .unwrap_or_else(|| version.saturating_add(1));
        // The PUT landed: its version is what the file now holds, whatever
        // the read-back says.
        outcome.action = Some(DefinitionAction::Update);
        outcome.state = BindingChange::Record(state_of(def, &bound.id, Some(put_version)));
        let back = self.get_entry(kind, &bound.id).await?;
        let fail = |outcome: &mut DefinitionOutcome, why: &str| {
            // Someone else wrote right after: the binding is left as it was.
            outcome.action = None;
            outcome.state = BindingChange::Keep;
            Failure::from(overwritten(kind, &def.name, &bound.id, why))
        };
        let Some(back) = back else {
            return Err(fail(outcome, "it is gone"));
        };
        let back_version = back.version.unwrap_or(put_version);
        if back_version > put_version {
            return Err(fail(
                outcome,
                &format!(
                    "it is at version {back_version}, above the {put_version} the update answered"
                ),
            ));
        }
        if !same_content(&def.content, &back.content(kind)) {
            return Err(fail(outcome, "its content differs from what was sent"));
        }
        outcome.action = Some(DefinitionAction::Update);
        outcome.state = BindingChange::Record(state_of(def, &bound.id, Some(back_version)));
        Ok(())
    }

    /// The first of [`DefinitionDeploy::also_recorded`] the tenant holds as
    /// this entry, with what it holds.
    async fn also_held(
        &self,
        def: &DefinitionDeploy,
    ) -> Result<Option<(StateEntry, Entry)>, Failure> {
        for other in &def.also_recorded {
            let held = self.get_entry(def.content.kind(), &other.id).await?;
            if let Some(held) = held
                && held.name == def.name
                && held.append == def.append
            {
                return Ok(Some((other.clone(), held)));
            }
        }
        Ok(None)
    }

    /// The preflight (sysdig-falco-1.0, "Preflight"), then the create.
    async fn create_new(
        &self,
        def: &DefinitionDeploy,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        if let Some((code, message)) = &def.create_refusal {
            return Err(ApiError {
                code,
                status: None,
                message: message.clone(),
            }
            .into());
        }
        let bound = def.recorded.as_ref().map(|bound| bound.id.as_str());
        self.preflight(def, bound).await?;
        let kind = def.content.kind();
        // A `400` is already mapped to its code (`refused`).
        let created = self.create_entry(kind, &def.name, &body(def, None)).await?;
        outcome.action = Some(DefinitionAction::Create);
        outcome.state = BindingChange::Record(state_of(
            def,
            &created.id_text(),
            Some(created.version.unwrap_or(1)),
        ));
        Ok(())
    }

    /// sysdig-falco-1.0, "Preflight": before any write for an entry.
    async fn preflight(&self, def: &DefinitionDeploy, bound: Option<&str>) -> Result<(), Failure> {
        let kind = def.content.kind();
        let entries = match (self.entries_named(kind, &def.name).await, &def.staging) {
            (Ok(entries), _) => entries,
            // A staging lookup that fails writes nothing: without it, the
            // create could add a second copy (sysdig-falco 1.3, "Outcomes").
            (Err(Failure::Rule(error)), Some(_)) => {
                return Err(ApiError {
                    code: ENTRY_LOOKUP_FAILED,
                    status: error.status,
                    message: format!(
                        "{}; the {} '{}' is not created",
                        error.message,
                        kind.as_str(),
                        def.name
                    ),
                }
                .into());
            }
            (Err(error), _) => return Err(error),
        };
        if let Some(staging) = &def.staging {
            self.staging_duplicates(def, &entries, staging, bound)?;
        }
        if def.append {
            let base = entries.iter().any(|entry| !entry.append);
            if !base && !def.base_in_run {
                return Err(ApiError {
                    code: BASE_MISSING,
                    status: None,
                    message: format!(
                        "the {} '{}' appends to a definition that is on neither the tenant nor \
                         this run; Sysdig refuses an append with no base (could not find the \
                         parent)",
                        kind.as_str(),
                        def.name,
                    ),
                }
                .into());
            }
        } else if let Some(taken) = entries
            .iter()
            .find(|entry| !entry.append && Some(entry.id_text().as_str()) != bound)
        {
            let managed = if taken.managed() {
                ", managed by Sysdig"
            } else {
                ""
            };
            let message = if def.staging.is_some() {
                format!(
                    "the {kind} '{name}' is already defined on tenant '{tenant}' (id {id}{managed}), \
                     and neither the state file nor the inflight record names it. It may be one an \
                     earlier run of this change created without a record (a fork's pipeline, or a \
                     record that was never published). Rerun from a branch of the repository \
                     instead of a fork, or delete the {kind} '{name}' in Sysdig on the staging \
                     tenant and rerun",
                    kind = kind.as_str(),
                    name = def.name,
                    tenant = self.cx.tenant.label.tenant,
                    id = taken.id_text(),
                )
            } else {
                format!(
                    "the {} '{}' is already defined on the tenant (id {}{managed}); Sysdig refuses \
                     a second base of a name. Append to it, or write its id into the tenant's \
                     state file by hand",
                    kind.as_str(),
                    def.name,
                    taken.id_text(),
                )
            };
            return Err(ApiError {
                code: NAME_TAKEN,
                status: None,
                message,
            }
            .into());
        }
        Ok(())
    }

    /// A staging create refused because the tenant holds its key more than
    /// once, unrecorded ([`ENTRY_DUPLICATED`], sysdig-falco 1.3, "Outcomes"):
    /// for a base, more than one base of the name; for an append, one or more
    /// appends of the name that no file binds whose text equals the entry's.
    /// Every id is named. An append of other text is another team's, and
    /// does not stop the create.
    fn staging_duplicates(
        &self,
        def: &DefinitionDeploy,
        entries: &[Entry],
        staging: &Staging,
        bound: Option<&str>,
    ) -> Result<(), Failure> {
        let kind = def.content.kind();
        let unrecorded = |entry: &&Entry| {
            let id = entry.id_text();
            Some(id.as_str()) != bound && !staging.recorded_ids.contains(&id)
        };
        let ids: Vec<String> = if def.append {
            entries
                .iter()
                .filter(|entry| entry.append)
                .filter(unrecorded)
                .filter(|entry| same_content(&def.content, &entry.content(kind)))
                .map(Entry::id_text)
                .collect()
        } else {
            let bases: Vec<String> = entries
                .iter()
                .filter(|entry| !entry.append)
                .map(Entry::id_text)
                .collect();
            if bases.len() > 1 { bases } else { Vec::new() }
        };
        if ids.is_empty() {
            return Ok(());
        }
        let what = if def.append {
            format!(
                "an append to the {} '{}' with this text",
                kind.as_str(),
                def.name
            )
        } else {
            format!("the base {} '{}'", kind.as_str(), def.name)
        };
        Err(ApiError {
            code: ENTRY_DUPLICATED,
            status: None,
            message: format!(
                "tenant '{}' already holds {what} more than this run can tell apart (ids {}), \
                 and no file binds {}: nothing is written, so no second copy is made. Adopt the \
                 one to keep by writing its id into the tenant's state file, or delete the others \
                 in Sysdig",
                self.cx.tenant.label.tenant,
                ids.join(", "),
                if ids.len() == 1 { "it" } else { "them" },
            ),
        }
        .into())
    }

    async fn finish(
        &self,
        finish: &DefinitionFinish,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let entry = &finish.recorded;
        let Some(key) = entry.key() else {
            return Ok(());
        };
        if !key.append {
            return match &finish.retire {
                Some(retire) => {
                    self.retire_base(key.kind, &entry.id, &key.name, retire, outcome)
                        .await?;
                    outcome.state = BindingChange::Forget;
                    Ok(())
                }
                None => {
                    outcome.action = Some(DefinitionAction::Retirable);
                    outcome.warn(
                        RETIRABLE,
                        format!(
                            "the base {} '{}' (id {}) left the file for this tenant: it is kept on \
                             the tenant and in the state file until a run retires definitions \
                             (`opentide deploy --retire-definitions`)",
                            key.kind.as_str(),
                            key.name,
                            entry.id
                        ),
                    );
                    Ok(())
                }
            };
        }
        if let Some(held) = self.get_entry(key.kind, &entry.id).await?
            && held.managed()
        {
            return Err(managed(key.kind, &key.name, &entry.id).into());
        }
        self.delete_entry(key.kind, &entry.id).await?;
        outcome.action = Some(DefinitionAction::Delete);
        outcome.state = BindingChange::Forget;
        Ok(())
    }

    /// Deletes a base after the checks that this client can make: the run's
    /// referrers, then `groups?name=` read live just before the `DELETE` for
    /// an append someone else made.
    async fn retire_base(
        &self,
        kind: EntryKind,
        id: &str,
        name: &str,
        retire: &Retire,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let mut referrers: Vec<String> = retire.referrers.clone();
        let named = self.entries_named(kind, name).await?;
        if named
            .iter()
            .any(|entry| entry.managed() && entry.id_text() == id)
        {
            return Err(managed(kind, name, id).into());
        }
        for entry in named {
            if entry.append && !retire.own_appends.contains(&entry.id_text()) {
                referrers.push(format!(
                    "append {} (not made by this workspace)",
                    entry.id_text()
                ));
            }
        }
        if !referrers.is_empty() {
            return Err(ApiError {
                code: IN_USE,
                status: None,
                message: format!(
                    "the base {} '{name}' (id {id}) is still named by {}; it is not deleted",
                    kind.as_str(),
                    referrers.join(", ")
                ),
            }
            .into());
        }
        self.delete_entry(kind, id).await?;
        outcome.action = Some(DefinitionAction::Retire);
        Ok(())
    }
}

fn state_of(def: &DefinitionDeploy, id: &str, version: Option<u64>) -> StateEntry {
    StateEntry::new(&def.key(), id, version)
}

fn managed(kind: EntryKind, name: &str, id: &str) -> ApiError {
    ApiError {
        code: MANAGED,
        status: None,
        message: format!(
            "the {} '{name}' (id {id}) is managed by Sysdig; opentide never writes one. Append \
             to it with an entry of your own",
            kind.as_str()
        ),
    }
}

fn overwritten(kind: EntryKind, name: &str, id: &str, why: &str) -> ApiError {
    ApiError {
        code: OVERWRITTEN,
        status: None,
        message: format!(
            "the {} '{name}' (id {id}) was written by someone else right after the update: {why}",
            kind.as_str()
        ),
    }
}

/// A `400` on a write, read as falco-1.0's "Failure handling" table says.
fn refused(action: &str, answer: &Answer) -> Result<(), ApiError> {
    if answer.status != 400 {
        return Ok(());
    }
    let message = api_error(answer);
    Err(ApiError {
        code: refusal_code(&message),
        status: Some(400),
        message: format!("{action}: Sysdig refused it (HTTP 400): {message}"),
    })
}

/// The entry an answer holds, or the definition's failure.
fn entry_of(action: &str, answer: &Answer) -> Result<Entry, ApiError> {
    if answer.status >= 300 {
        return Err(http_failure(action, answer));
    }
    serde_json::from_slice::<Entry>(&answer.body).map_err(|_| {
        ApiError::request(
            Some(answer.status),
            format!("{action}: the answer is not an entry"),
        )
    })
}

/// A definition's failure belongs to the outcome, the tenant's to the
/// caller; a tenant failure after a write landed is the definition's.
fn settle(
    ran: Result<(), Failure>,
    mut outcome: DefinitionOutcome,
    what: &str,
) -> Result<DefinitionOutcome, ConnectorError> {
    match ran {
        Ok(()) => Ok(outcome),
        Err(Failure::Rule(error)) => {
            outcome.failure = Some(error);
            Ok(outcome)
        }
        // A write that landed makes the tenant's failure the definition's
        // (state is only ever set after a write has landed).
        Err(Failure::Tenant(error)) if !outcome.landed.is_empty() => {
            outcome.failure = Some(ApiError {
                code: super::tenant_code(&error).unwrap_or(REQUEST_FAILED),
                status: None,
                message: format!("{what}: {error}"),
            });
            Ok(outcome)
        }
        Err(Failure::Tenant(error)) => Err(error),
    }
}

#[cfg(test)]
#[cfg(not(target_os = "wasi"))]
mod tests {
    use serde_json::{Value, json};
    use tokio_util::sync::CancellationToken;
    use wiremock::{Mock, MockServer, ResponseTemplate};

    use super::*;
    use crate::connector::TenantContext;
    use crate::sysdig::PolicyIndex;

    /// The answer to one request: method, path, status and body.
    type Route = (&'static str, &'static str, u16, Value);

    const MACRO: &str = "/api/secure/falco/macros/7";
    const GROUPS: &str = "/api/secure/falco/macros/groups";
    const LIST: &str = "/api/secure/falco/lists/7";

    /// Retires *recorded* against a tenant that answers *routes* (anything
    /// else is a `404`); what it was asked, as `METHOD path?query`.
    fn retire(
        routes: Vec<Route>,
        recorded: &StateEntry,
        own_appends: &[&str],
    ) -> (Result<StagedRetire, ConnectorError>, Vec<String>) {
        retire_after(None, routes, recorded, own_appends)
    }

    /// [`retire`], with the first request *gateway* names answered `504`.
    fn retire_after(
        gateway: Option<(&str, &str)>,
        routes: Vec<Route>,
        recorded: &StateEntry,
        own_appends: &[&str],
    ) -> (Result<StagedRetire, ConnectorError>, Vec<String>) {
        let rt = tokio::runtime::Runtime::new().unwrap();
        let server = rt.block_on(MockServer::start());
        if let Some((method, path)) = gateway {
            rt.block_on(
                Mock::given(wiremock::matchers::method(method))
                    .and(wiremock::matchers::path(path))
                    .respond_with(ResponseTemplate::new(504))
                    .up_to_n_times(1)
                    .mount(&server),
            );
        }
        for (method, path, status, body) in routes {
            rt.block_on(
                Mock::given(wiremock::matchers::method(method))
                    .and(wiremock::matchers::path(path))
                    .respond_with(ResponseTemplate::new(status).set_body_json(body))
                    .mount(&server),
            );
        }
        let env = crate::Environment::from_pairs([("TOKEN", "sysdig-test-token-only")]);
        let setup: Object = toml::from_str(&format!(
            "url = \"{}\"\napi_token = \"$TOKEN\"\n",
            server.uri()
        ))
        .unwrap();
        let tenant = crate::Tenant::from_setup(
            "sysdig",
            "staging",
            &setup,
            &env,
            crate::credentials::Mode::Required,
            &crate::sysdig::http_defaults(),
        )
        .unwrap();
        let http = crate::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = CancellationToken::new();
        let policies = PolicyIndex::default();
        let client = Client::new(
            TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            },
            &policies,
        );
        let own: Vec<String> = own_appends.iter().map(|id| (*id).to_owned()).collect();
        let result = crate::runtime::block_on(async {
            client.retire_staged_definition(recorded, &own).await
        })
        .unwrap();
        assert!(!client.has_landed(), "no write is left for the next call");
        let requests = rt
            .block_on(server.received_requests())
            .unwrap()
            .iter()
            .map(|request| match request.url.query() {
                Some(query) => format!("{} {}?{query}", request.method, request.url.path()),
                None => format!("{} {}", request.method, request.url.path()),
            })
            .collect();
        (result, requests)
    }

    fn recorded(kind: EntryKind, append: bool) -> StateEntry {
        StateEntry::new(
            &Key {
                kind,
                name: "m".to_owned(),
                append,
            },
            "7",
            Some(1),
        )
    }

    fn entry(id: u64, name: &str, append: bool, origin: &str) -> Value {
        json!({"id": id, "name": name, "append": append, "origin": origin, "version": 1})
    }

    fn held(append: bool) -> Value {
        entry(7, "m", append, "Secure UI")
    }

    fn read(path: &'static str, body: Value) -> Route {
        ("GET", path, 200, body)
    }

    fn deleted(path: &'static str) -> Route {
        ("DELETE", path, 204, Value::Null)
    }

    fn left(result: Result<StagedRetire, ConnectorError>) -> String {
        match result.unwrap() {
            StagedRetire::Left(why) => why,
            other => panic!("not left: {other:?}"),
        }
    }

    fn failed(result: Result<StagedRetire, ConnectorError>) -> (&'static str, String) {
        match result.unwrap() {
            StagedRetire::Failed(code, message) => (code, message),
            other => panic!("not failed: {other:?}"),
        }
    }

    const READ: &str = "GET /api/secure/falco/macros/7";
    const LOOKUP: &str = "GET /api/secure/falco/macros/groups?name=m";
    const DELETE: &str = "DELETE /api/secure/falco/macros/7";

    #[test]
    fn a_staged_entry_of_an_unknown_kind_is_left_without_a_request() {
        let mut entry = recorded(EntryKind::Macro, false);
        entry.kind = "rule".to_owned();
        let (result, requests) = retire(Vec::new(), &entry, &[]);
        assert!(left(result).contains("unknown kind 'rule'"));
        assert!(requests.is_empty(), "{requests:?}");
    }

    #[test]
    fn a_staged_entry_sysdig_no_longer_has_is_gone() {
        let routes = vec![
            ("GET", MACRO, 404, json!({})),
            read(GROUPS, json!([entry(8, "m", true, "Secure UI")])),
            deleted(MACRO),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        assert_eq!(result.unwrap(), StagedRetire::Gone);
        assert_eq!(requests, [READ, LOOKUP]);
    }

    #[test]
    fn a_staged_entry_gone_before_its_delete_is_gone() {
        let routes = vec![
            read(MACRO, held(true)),
            ("DELETE", MACRO, 404, json!({})),
            read(GROUPS, json!([])),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        assert_eq!(result.unwrap(), StagedRetire::Gone);
        assert_eq!(requests, [READ, DELETE, LOOKUP]);
    }

    #[test]
    fn a_staged_entry_gone_after_a_gateways_answer_to_its_delete_was_deleted() {
        let routes = vec![
            read(MACRO, held(true)),
            ("DELETE", MACRO, 404, json!({})),
            read(GROUPS, json!([])),
        ];
        let (result, requests) = retire_after(
            Some(("DELETE", MACRO)),
            routes,
            &recorded(EntryKind::Macro, true),
            &[],
        );
        assert_eq!(result.unwrap(), StagedRetire::Deleted);
        assert_eq!(requests, [READ, DELETE, DELETE, LOOKUP]);
    }

    #[test]
    fn a_404_the_name_lookup_contradicts_or_cannot_confirm_keeps_the_entry() {
        // A route that is not Sysdig's answers 404 for the entry, and the
        // lookup still lists it.
        let still = json!([held(true)]);
        let routes = vec![("GET", MACRO, 404, json!({})), read(GROUPS, still.clone())];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        let (code, message) = failed(result);
        assert_eq!(code, FAILED);
        assert!(message.contains("still lists it"), "{message}");
        assert_eq!(requests, [READ, LOOKUP]);
        let routes = vec![
            read(MACRO, held(true)),
            ("DELETE", MACRO, 404, json!({})),
            read(GROUPS, still),
        ];
        let (result, _) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        assert_eq!(failed(result).0, FAILED);
        // The lookup 404s too (a wrong base URL): kept.
        let routes = vec![
            ("GET", MACRO, 404, json!({})),
            ("GET", GROUPS, 404, json!({})),
        ];
        let (result, _) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        failed(result);
    }

    #[test]
    fn an_answer_that_is_not_the_entry_keeps_it() {
        for answer in [
            json!({}),
            entry(70, "m", true, "Secure UI"),
            entry(7, "", true, "Secure UI"),
        ] {
            let routes = vec![read(MACRO, answer.clone()), deleted(MACRO)];
            let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
            let (code, message) = failed(result);
            assert_eq!(code, FAILED, "{answer}");
            assert!(message.contains("not that macro"), "{message}");
            assert_eq!(requests, [READ]);
        }
    }

    #[test]
    fn a_staged_entry_under_another_name_is_left() {
        let routes = vec![
            read(MACRO, entry(7, "other", true, "Secure UI")),
            deleted(MACRO),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        let why = left(result);
        assert!(why.contains("id 7 is 'other' (append: true)"), "{why}");
        assert!(why.contains("records 'm' (append: true)"), "{why}");
        assert_eq!(requests, [READ]);
    }

    #[test]
    fn a_staged_entry_with_another_append_flag_is_left() {
        for append in [false, true] {
            let routes = vec![
                read(MACRO, held(!append)),
                read(GROUPS, json!([])),
                deleted(MACRO),
            ];
            let (result, requests) = retire(routes, &recorded(EntryKind::Macro, append), &[]);
            let why = left(result);
            assert!(why.contains(&format!("(append: {})", !append)), "{why}");
            assert_eq!(requests, [READ]);
        }
    }

    #[test]
    fn a_staged_entry_sysdig_manages_is_left() {
        let routes = vec![read(MACRO, entry(7, "m", true, "Sysdig")), deleted(MACRO)];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        assert!(left(result).contains("Sysdig manages"));
        assert_eq!(requests, [READ]);
    }

    #[test]
    fn a_staged_base_with_a_foreign_append_is_kept() {
        let named = json!([
            held(false),
            entry(8, "m", true, "Secure UI"),
            entry(9, "m", true, "Secure UI"),
        ]);
        let routes = vec![
            read(MACRO, held(false)),
            read(GROUPS, named),
            deleted(MACRO),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, false), &["8"]);
        let (code, message) = failed(result);
        assert_eq!(code, IN_USE);
        assert!(message.contains("still has append 9;"), "{message}");
        assert_eq!(requests, [READ, LOOKUP]);
    }

    #[test]
    fn a_staged_base_whose_appends_are_the_runs_own_is_deleted() {
        let named = json!([held(false), entry(8, "m", true, "Secure UI")]);
        let routes = vec![
            read(MACRO, held(false)),
            read(GROUPS, named),
            deleted(MACRO),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, false), &["8"]);
        assert_eq!(result.unwrap(), StagedRetire::Deleted);
        assert_eq!(requests, [READ, LOOKUP, DELETE]);
    }

    #[test]
    fn a_staged_append_is_deleted_without_a_lookup() {
        let routes = vec![read(LIST, held(true)), deleted(LIST)];
        let (result, requests) = retire(routes, &recorded(EntryKind::List, true), &[]);
        assert_eq!(result.unwrap(), StagedRetire::Deleted);
        assert_eq!(
            requests,
            [
                "GET /api/secure/falco/lists/7",
                "DELETE /api/secure/falco/lists/7"
            ]
        );
    }

    #[test]
    fn a_refused_delete_keeps_the_staged_entry() {
        let routes = vec![
            read(MACRO, held(true)),
            (
                "DELETE",
                MACRO,
                400,
                json!({"message": "Undefined macro 'm' used in filter"}),
            ),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        let (code, message) = failed(result);
        assert_eq!(code, IN_USE);
        assert!(message.contains("Undefined macro"), "{message}");
        assert_eq!(requests, [READ, DELETE]);
    }

    #[test]
    fn a_failed_read_or_lookup_keeps_the_staged_entry() {
        let routes = vec![("GET", MACRO, 500, json!({})), deleted(MACRO)];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        failed(result);
        assert_eq!(requests, [READ]);

        let routes = vec![
            read(MACRO, held(false)),
            ("GET", GROUPS, 500, json!({})),
            deleted(MACRO),
        ];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, false), &[]);
        failed(result);
        assert_eq!(requests, [READ, LOOKUP]);
    }

    #[test]
    fn a_refused_token_is_the_tenants_failure() {
        let routes = vec![("GET", MACRO, 401, json!({})), deleted(MACRO)];
        let (result, requests) = retire(routes, &recorded(EntryKind::Macro, true), &[]);
        assert!(result.is_err(), "{result:?}");
        assert_eq!(requests, [READ]);
    }
}
