//! A workspace `falco::1.0` definition on a Sysdig tenant (falco-1.0, "Deploy
//! to Sysdig", RFC 0029, #3457): one Falco macro or list entry per tenant,
//! created, updated and deleted through `/api/secure/falco/macros` and
//! `/api/secure/falco/lists`.
//!
//! What the tenant was seen to do (RFC 0029, F10 to F16) shapes every step:
//!
//! - an append is an entry of its own, and has no meaning without a base
//!   (`400`, `could not find the parent`);
//! - a second base of a name is refused (`without append flag`);
//! - a write is not checked against the entry's `version`: the last writer
//!   wins. The binding records the `version` deploy last left, an update
//!   reads the entry first ([`CHANGED`]) and again after ([`OVERWRITTEN`]);
//! - a name cannot change in place: a rename is a replacement;
//! - a macro some rule names cannot be deleted (`Undefined macro`,
//!   [`IN_USE`]); a list a macro names inside a value list can, and takes its
//!   appends: so a base is deleted only when a run retires definitions, after
//!   the checks of falco-1.0, "Retiring a base".
//!
//! A run drives a definition in two steps: [`Client::apply_definition`]
//! before the tenant's rules (create, update, replace), and
//! [`Client::finish_definition`] after them (the delete of an append, the old
//! entry of a replacement, a base to retire).

use opentide_core::json::Object;
use opentide_workspace::state::sysdig_definition::{DefinitionBinding, EntryKind, ReplacedEntry};
use serde::Deserialize;

use super::{
    ApiError, CREATE_UNCONFIRMED, Client, Failure, Json, REQUEST_FAILED, Warning, api_error,
    http_failure,
};
use crate::ConnectorError;
use crate::answer::Answer;
use crate::segment::seg;
use crate::transport::Method;

/// The code of an append whose base is on neither the tenant nor the run.
pub const BASE_MISSING: &str = "sysdig_falco_base_missing";
/// The code of a base whose name the tenant already defines.
pub const NAME_TAKEN: &str = "sysdig_falco_name_taken";
/// The code of a bound or adopted entry that Sysdig manages.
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
/// The code (a warning) of a binding that is not there to delete.
pub const EXTERNAL_ID_MISSING: &str = "external_id_missing";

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

/// One definition to apply to one tenant: create, update, or replace.
/// Built with [`DefinitionDeploy::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionDeploy {
    /// The macro's or list's name.
    pub name: String,
    /// Whether the entry appends to the definition of that name.
    pub append: bool,
    /// What it holds.
    pub content: Content,
    /// What deployment state records for the entry on this tenant.
    pub recorded: Option<DefinitionBinding>,
    /// A workspace base of this name deploys to the tenant earlier in the
    /// run: an append's base exists then, even where the tenant lacks it yet.
    pub base_in_run: bool,
}

impl DefinitionDeploy {
    /// The definition *name* holding *content*, as an append when *append*,
    /// with no binding.
    pub fn new(name: impl Into<String>, append: bool, content: Content) -> Self {
        Self {
            name: name.into(),
            append,
            content,
            recorded: None,
            base_in_run: false,
        }
    }

    /// The same definition, bound as *recorded* says.
    #[must_use]
    pub fn with_recorded(mut self, recorded: Option<DefinitionBinding>) -> Self {
        self.recorded = recorded;
        self
    }

    /// The same definition, its base deploying earlier in the run when
    /// *base_in_run*.
    #[must_use]
    pub fn with_base_in_run(mut self, base_in_run: bool) -> Self {
        self.base_in_run = base_in_run;
        self
    }
}

/// How a run retires bases.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Retire {
    /// What still names the base, found by the run's checks (workspace
    /// rules and definitions, the snapshot's macros): each a name for the
    /// message. A base with a referrer is [`IN_USE`], and nothing is sent.
    pub referrers: Vec<String>,
}

impl Retire {
    /// A retire with *referrers*.
    #[must_use]
    pub fn new(referrers: Vec<String>) -> Self {
        Self { referrers }
    }
}

/// What to do to a definition's entry after the tenant's rules: delete an
/// append, finish a replacement, retire a base. Built with
/// [`DefinitionFinish::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionFinish {
    /// What deployment state records for the entry (`None`: nothing).
    pub recorded: Option<DefinitionBinding>,
    /// The entry is to go (its status deletes or disables it, its object is
    /// an orphan under `--prune`); else only a pending replacement is
    /// finished.
    pub remove: bool,
    /// Whether the replaced entry was an append, when this run knows it (it
    /// replaced the entry itself); else it is read.
    pub replaced_append: Option<bool>,
    /// A retire of bases is asked for, with what it found.
    pub retire: Option<Retire>,
}

impl DefinitionFinish {
    /// A finish of *recorded*, removing the entry when *remove*.
    #[must_use]
    pub fn new(recorded: Option<DefinitionBinding>, remove: bool) -> Self {
        Self {
            recorded,
            remove,
            replaced_append: None,
            retire: None,
        }
    }

    /// The same finish, the replaced entry known to append (or not).
    #[must_use]
    pub fn with_replaced_append(mut self, append: Option<bool>) -> Self {
        self.replaced_append = append;
        self
    }

    /// The same finish, retiring bases as *retire* says.
    #[must_use]
    pub fn with_retire(mut self, retire: Option<Retire>) -> Self {
        self.retire = retire;
        self
    }
}

/// What a deploy did to a definition on a tenant: the `action` of the dry
/// run's and the result's rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionAction {
    /// The entry was created.
    Create,
    /// The entry was updated.
    Update,
    /// The tenant already held the entry as the run would write it.
    Unchanged,
    /// A new entry was created for a changed name, kind or append flag.
    Replace,
    /// An append, or the old entry of a replacement, was deleted.
    Delete,
    /// A base is kept until a run retires definitions.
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
            Self::Replace => "replace",
            Self::Delete => "delete",
            Self::Retirable => "retirable",
            Self::Retire => "retire",
        }
    }
}

/// What deployment state makes of a definition's deploy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BindingChange {
    /// The binding stays as it is.
    Keep,
    /// Record this binding (a create, an update's new `version`, a
    /// replacement begun or finished).
    Record(DefinitionBinding),
    /// The entry is gone: remove the binding.
    Forget,
}

/// What a deploy of one definition on one tenant did.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DefinitionOutcome {
    /// What was done; `None` when nothing was (no binding to delete).
    pub action: Option<DefinitionAction>,
    /// The deployment-state change, made whether a later request failed or
    /// not (a create is recorded before the old entry of a replacement is
    /// deleted).
    pub state: BindingChange,
    /// Warnings raised.
    pub warnings: Vec<Warning>,
    /// The definition's failure.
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
    #[serde(default)]
    name: String,
    #[serde(default)]
    append: bool,
    #[serde(default)]
    origin: Option<String>,
    #[serde(default)]
    version: Option<u64>,
    #[serde(default)]
    condition: Option<ConditionIn>,
    #[serde(default)]
    items: Option<ItemsIn>,
}

#[derive(Clone, Debug, Default, Deserialize)]
struct ConditionIn {
    #[serde(default)]
    condition: String,
}

#[derive(Clone, Debug, Default, Deserialize)]
struct ItemsIn {
    #[serde(default)]
    items: Vec<serde_json::Value>,
}

impl Entry {
    fn id_text(&self) -> String {
        match &self.id {
            serde_json::Value::String(text) => text.clone(),
            other => other.to_string(),
        }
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

impl Client<'_> {
    fn entry_path(&self, kind: EntryKind, id: &str) -> Result<String, ConnectorError> {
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
                 did, find it in Sysdig Secure and record its id in deployment state, or delete it",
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

    /// Deletes the entry; one already gone (`404`) is not an error. A `400`
    /// that says `Undefined macro` is [`IN_USE`]: a rule names the macro.
    async fn delete_entry(&self, kind: EntryKind, id: &str) -> Result<(), Failure> {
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
        Ok(())
    }

    /// Creates, updates or replaces the definition's entry on the tenant, as
    /// falco-1.0's lifecycle says. A definition's failure is in the outcome;
    /// an `Err` is the tenant's (a refused token, an unreachable tenant).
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

    /// Finishes the definition's entry after the tenant's rules: the old
    /// entry of a replacement, an append that is to go, a base to retire.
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
        settle(ran, outcome, "definition")
    }

    async fn apply(
        &self,
        def: &DefinitionDeploy,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let kind = def.content.kind();
        let Some(bound) = def.recorded.clone() else {
            return self.create_new(def, None, outcome).await;
        };
        // A changed name, kind or append flag is a replacement: the name
        // cannot change in place (RFC 0029, F15).
        if bound.name != def.name || bound.kind != kind || bound.append != def.append {
            let old = ReplacedEntry::new(bound.id.clone(), bound.name.clone(), bound.kind);
            return self.replace(def, &bound, old, outcome).await;
        }
        let Some(held) = self.get_entry(kind, &bound.id).await? else {
            outcome.warn(
                RECREATED,
                format!(
                    "the {} '{}' (id {}) is gone from the tenant, so it is created again",
                    kind.as_str(),
                    def.name,
                    bound.id
                ),
            );
            let carried = bound.replaces.clone();
            return self.create_new(def, carried, outcome).await;
        };
        if held.managed() {
            return Err(managed(kind, &def.name, &bound.id).into());
        }
        if held.name != def.name || held.append != def.append {
            return Err(ApiError {
                code: FAILED,
                status: None,
                message: format!(
                    "{} {} is '{}'{} on the tenant, not '{}'{}: the binding does not name this \
                     definition's entry",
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
        let carried = bound.replaces.clone();
        if same_content(&def.content, &content) {
            outcome.action = Some(DefinitionAction::Unchanged);
            let binding = binding_of(def, &bound.id, Some(version), carried);
            if binding != bound {
                outcome.state = BindingChange::Record(binding);
            }
            return Ok(());
        }
        // Sysdig does not check `version`: a version above the binding's is
        // someone else's write since the last deploy, overwritten here.
        if let Some(recorded) = bound.version
            && version > recorded
        {
            outcome.warn(
                CHANGED,
                format!(
                    "the {} '{}' (id {}) is at version {version} on the tenant, above the {recorded} \
                     deploy last left: it was changed since, and is overwritten with the workspace's",
                    kind.as_str(),
                    def.name,
                    bound.id
                ),
            );
        }
        let payload = body(def, Some((&bound.id, version)));
        let answered = self.put_entry(kind, &bound.id, &payload).await?;
        let put_version = answered.version.unwrap_or(version + 1);
        let back = self
            .get_entry(kind, &bound.id)
            .await?
            .ok_or_else(|| overwritten(kind, &def.name, &bound.id, "it is gone"))?;
        let back_version = back.version.unwrap_or(put_version);
        if back_version > put_version {
            return Err(overwritten(
                kind,
                &def.name,
                &bound.id,
                &format!(
                    "it is at version {back_version}, above the {put_version} the update answered"
                ),
            )
            .into());
        }
        if !same_content(&def.content, &back.content(kind)) {
            return Err(overwritten(
                kind,
                &def.name,
                &bound.id,
                "its content differs from what was sent",
            )
            .into());
        }
        outcome.action = Some(DefinitionAction::Update);
        outcome.state =
            BindingChange::Record(binding_of(def, &bound.id, Some(back_version), carried));
        Ok(())
    }

    /// The preflight (falco-1.0, "Preflight"), then the create. *bound* is
    /// the entry deployment state binds (`replaces` carries over).
    async fn create_new(
        &self,
        def: &DefinitionDeploy,
        carried: Option<ReplacedEntry>,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let bound = def.recorded.as_ref().map(|bound| bound.id.as_str());
        self.preflight(def, bound).await?;
        let kind = def.content.kind();
        let created = match self.create_entry(kind, &def.name, &body(def, None)).await {
            Ok(created) => created,
            Err(Failure::Rule(error)) if error.status == Some(400) => {
                return Err(ApiError {
                    code: refusal_code(&error.message),
                    ..error
                }
                .into());
            }
            Err(error) => return Err(error),
        };
        let id = created.id_text();
        outcome.action = Some(DefinitionAction::Create);
        let version = created.version.unwrap_or(1);
        outcome.state = BindingChange::Record(binding_of(def, &id, Some(version), carried));
        Ok(())
    }

    /// A replacement: the new entry is created and recorded with the old one
    /// as `replaces`; the old is finished after the rules.
    async fn replace(
        &self,
        def: &DefinitionDeploy,
        bound: &DefinitionBinding,
        old: ReplacedEntry,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        // The old entry is not the one a name check counts against.
        let held = self.get_entry(old.kind, &old.id).await?;
        if held.as_ref().is_some_and(Entry::managed) {
            return Err(managed(old.kind, &old.name, &old.id).into());
        }
        let mut def = def.clone();
        def.recorded = Some(bound.clone());
        self.create_new(&def, Some(old), outcome).await?;
        outcome.action = Some(DefinitionAction::Replace);
        Ok(())
    }

    /// falco-1.0, "Preflight": before any write for a definition.
    async fn preflight(&self, def: &DefinitionDeploy, bound: Option<&str>) -> Result<(), Failure> {
        let kind = def.content.kind();
        let entries = self.entries_named(kind, &def.name).await?;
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
                        def.name
                    ),
                }
                .into());
            }
        } else if let Some(taken) = entries
            .iter()
            .find(|entry| !entry.append && Some(entry.id_text().as_str()) != bound)
        {
            return Err(ApiError {
                code: NAME_TAKEN,
                status: None,
                message: format!(
                    "the {} '{}' is already defined on the tenant (id {}{}); Sysdig refuses a \
                     second base of a name. Append to it, or adopt it by recording its id in \
                     deployment state",
                    kind.as_str(),
                    def.name,
                    taken.id_text(),
                    if taken.managed() {
                        ", managed by Sysdig"
                    } else {
                        ""
                    }
                ),
            }
            .into());
        }
        Ok(())
    }

    async fn finish(
        &self,
        finish: &DefinitionFinish,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let mut binding = finish.recorded.clone();
        // The old entry of a replacement.
        if let Some(bound) = &finish.recorded
            && let Some(old) = &bound.replaces
        {
            let append = match finish.replaced_append {
                Some(append) => Some(append),
                None => self
                    .get_entry(old.kind, &old.id)
                    .await?
                    .map(|entry| entry.append),
            };
            let cleared = bound.clone().replacing(None);
            match append {
                // Already gone.
                None => {
                    outcome.state = BindingChange::Record(cleared.clone());
                    binding = Some(cleared);
                }
                Some(true) => {
                    self.delete_entry(old.kind, &old.id).await?;
                    outcome.action = Some(DefinitionAction::Delete);
                    outcome.state = BindingChange::Record(cleared.clone());
                    binding = Some(cleared);
                }
                Some(false) => match &finish.retire {
                    Some(retire) => {
                        self.retire_base(old.kind, &old.id, &old.name, retire, outcome)
                            .await?;
                        outcome.state = BindingChange::Record(cleared.clone());
                        binding = Some(cleared);
                    }
                    None => {
                        outcome.action = Some(DefinitionAction::Retirable);
                        outcome.warn(
                            RETIRABLE,
                            format!(
                                "the base {} '{}' (id {}) was replaced and is kept on the tenant \
                                 until a run retires definitions (`opentide deploy \
                                 --retire-definitions`)",
                                old.kind.as_str(),
                                old.name,
                                old.id
                            ),
                        );
                    }
                },
            }
        }
        if !finish.remove {
            return Ok(());
        }
        let Some(bound) = binding else {
            outcome.warn(
                EXTERNAL_ID_MISSING,
                "no Sysdig entry is recorded for this definition on the tenant, so there is \
                 nothing to delete"
                    .to_owned(),
            );
            return Ok(());
        };
        if bound.append {
            self.delete_entry(bound.kind, &bound.id).await?;
            outcome.action = Some(DefinitionAction::Delete);
            outcome.state = BindingChange::Forget;
            return Ok(());
        }
        match &finish.retire {
            Some(retire) => {
                self.retire_base(bound.kind, &bound.id, &bound.name, retire, outcome)
                    .await?;
                outcome.state = BindingChange::Forget;
            }
            None => {
                outcome.action = Some(DefinitionAction::Retirable);
                outcome.warn(
                    RETIRABLE,
                    format!(
                        "the base {} '{}' (id {}) is kept on the tenant and in deployment state \
                         until a run retires definitions (`opentide deploy --retire-definitions`)",
                        bound.kind.as_str(),
                        bound.name,
                        bound.id
                    ),
                );
            }
        }
        Ok(())
    }

    /// Deletes a base after falco-1.0's checks that this client can make: the
    /// run's referrers, then `groups?name=` read live just before the
    /// `DELETE` for an append someone else made.
    async fn retire_base(
        &self,
        kind: EntryKind,
        id: &str,
        name: &str,
        retire: &Retire,
        outcome: &mut DefinitionOutcome,
    ) -> Result<(), Failure> {
        let mut referrers: Vec<String> = retire.referrers.clone();
        for entry in self.entries_named(kind, name).await? {
            if entry.append {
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

fn binding_of(
    def: &DefinitionDeploy,
    id: &str,
    version: Option<u64>,
    replaces: Option<ReplacedEntry>,
) -> DefinitionBinding {
    DefinitionBinding::new(id, def.name.clone(), def.content.kind(), def.append)
        .with_version(version)
        .replacing(replaces)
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
        Err(Failure::Tenant(error))
            if !matches!(outcome.state, BindingChange::Keep) || !outcome.landed.is_empty() =>
        {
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

/// The names `condition` or `items` reads: the identifiers in *text*, as a
/// reference to another definition looks.
#[must_use]
pub fn identifiers(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut word = String::new();
    for ch in text.chars().chain(std::iter::once(' ')) {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            word.push(ch);
        } else if !word.is_empty() {
            if word.starts_with(|c: char| c.is_ascii_digit()) {
                word.clear();
            } else {
                found.push(std::mem::take(&mut word));
            }
        }
    }
    found
}
