//! An organisation's Splunk search macros on a tenant (splunk-macros-1.0, RFC
//! 0033, #3554): one `[[macros]]` entry of `platforms/splunk.toml` per tenant,
//! created, updated, shared and deleted through Splunk's configuration
//! endpoint for `macros.conf`, `servicesNS/nobody/<app>/configs/conf-macros`,
//! with form bodies and `output_mode=json` answers.
//!
//! The wire is Splunk's documented one, not probed on a tenant
//! (splunk-macros-1.0, "Unverified"). What it says shapes every step:
//!
//! - a macro is (app, name, arity): its stanza is `name`, or `name(n)` with
//!   `n` arguments, in one app ([`Identity`]);
//! - a read in an app's namespace can answer a global stanza of another app:
//!   only an entry whose `acl.app` is the identity's app is the identity's;
//! - a write is never checked against anything: the last writer wins. The
//!   state file ([`state`]) records the `updated` deploy last left; an update
//!   reads the stanza first ([`CHANGED`]) and again after ([`OVERWRITTEN`]);
//! - the sharing is a call of its own (`<stanza>/acl`), made only when the
//!   stanza's `acl.sharing` or `acl.owner` is not the entry's, with the
//!   `perms` the read held;
//! - Splunk does not refuse to delete a macro a saved search calls, so a
//!   macro is only deleted when a run retires definitions, after the checks of
//!   "Retiring a macro".
//!
//! A run drives a macro in two steps: [`Splunk::apply_macro`] before the
//! tenant's saved searches (create, update), and [`Splunk::finish_macro`]
//! after them, for a recorded macro that left the file (left retirable, or
//! retired). [`unchanged`] is the one check deploy skips a write with, and
//! drift's verdict.

pub mod state;

use serde_json::Value;

use super::{NOT_FOUND, PLATFORM, Reply, Splunk, entity_name, html_answer, looks_like_html};
use crate::answer::{Answer, Credentials};
use crate::connector::TenantContext;
use crate::error::ConnectorError;
use crate::segment::seg;
use crate::transport::Method;

pub use state::{
    MacroState, STATE_DIR, STATE_SCHEMA, StateEntry, load_state, parse_state, save_state,
    state_path, state_text,
};

/// The code (a warning) of a stanza written since the last deploy: deploy
/// overwrites it.
pub const CHANGED: &str = "splunk_macro_changed";
/// The code of a read-back that shows other content than deploy sent.
pub const OVERWRITTEN: &str = "splunk_macro_overwritten";
/// The code (a warning) of a recorded stanza that was gone and was created
/// again.
pub const RECREATED: &str = "splunk_macro_recreated";
/// The code of a write that was refused: the saved searches that call the
/// macro are held back for the run.
pub const FAILED: &str = "splunk_macro_failed";
/// The code of a create with no answer or a `5xx`, and a read that does not
/// show it landed.
pub const UNCONFIRMED: &str = "splunk_macro_unconfirmed";
/// The code of an identity the tenant holds and the state file does not
/// record.
pub const NAME_TAKEN: &str = "splunk_macro_name_taken";
/// The code of a staging run's read of an identity that failed: nothing is
/// written, never a create (splunk-macros 1.2, "Outcomes").
pub const LOOKUP_FAILED: &str = "splunk_macro_lookup_failed";
/// The code (a log record at `WARNING` that does not raise the run's
/// warnings) of a macro a pull-request run bound through the tenant's
/// inflight record (splunk-macros 1.2, "Outcomes").
pub const ADOPTED: &str = "splunk_macro_adopted";
/// The code of a macro to retire on a tenant with no committed snapshot.
pub const UNVERIFIED: &str = "splunk_macro_unverified";
/// The code of a macro to retire that something still calls.
pub const IN_USE: &str = "splunk_macro_in_use";
/// The code (a warning) of a recorded macro the file no longer holds for the
/// tenant, kept until a run retires definitions.
pub const RETIRABLE: &str = "splunk_macro_retirable";
/// The code (a warning) of a retire skipped: a saved search of the run failed
/// or was held back on that tenant.
pub const RETIRE_SKIPPED: &str = "splunk_macro_retire_skipped";
/// The code of a macro to retire that an app ships (`acl.removable` false).
pub const MANAGED: &str = "splunk_macro_managed";

/// The owner of every macro opentide writes.
pub const OWNER: &str = "nobody";

/// The deploy codes of splunk-macros-1.0 a macro's outcome carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MacroCode {
    /// [`CHANGED`], a warning.
    Changed,
    /// [`OVERWRITTEN`], an error.
    Overwritten,
    /// [`RECREATED`], a warning.
    Recreated,
    /// [`FAILED`], an error.
    Failed,
    /// [`UNCONFIRMED`], an error.
    Unconfirmed,
    /// [`NAME_TAKEN`], an error.
    NameTaken,
    /// [`UNVERIFIED`], an error.
    Unverified,
    /// [`IN_USE`], an error.
    InUse,
    /// [`RETIRABLE`], a warning.
    Retirable,
    /// [`RETIRE_SKIPPED`], a warning.
    RetireSkipped,
    /// [`MANAGED`], an error.
    Managed,
    /// [`LOOKUP_FAILED`], an error.
    LookupFailed,
}

impl MacroCode {
    /// Every code, in the order of the enum.
    pub const ALL: [Self; 12] = [
        Self::Changed,
        Self::Overwritten,
        Self::Recreated,
        Self::Failed,
        Self::Unconfirmed,
        Self::NameTaken,
        Self::Unverified,
        Self::InUse,
        Self::Retirable,
        Self::RetireSkipped,
        Self::Managed,
        Self::LookupFailed,
    ];

    /// The code's text.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Changed => CHANGED,
            Self::Overwritten => OVERWRITTEN,
            Self::Recreated => RECREATED,
            Self::Failed => FAILED,
            Self::Unconfirmed => UNCONFIRMED,
            Self::NameTaken => NAME_TAKEN,
            Self::Unverified => UNVERIFIED,
            Self::InUse => IN_USE,
            Self::Retirable => RETIRABLE,
            Self::RetireSkipped => RETIRE_SKIPPED,
            Self::Managed => MANAGED,
            Self::LookupFailed => LOOKUP_FAILED,
        }
    }

    /// The code of *text*, when it is one of these.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|code| code.as_str() == text)
    }

    /// Whether the spec makes it a warning (else an error).
    #[must_use]
    pub const fn is_warning(self) -> bool {
        matches!(
            self,
            Self::Changed | Self::Recreated | Self::Retirable | Self::RetireSkipped
        )
    }
}

/// Who may call a macro: its app (`app`), or every app (`global`). A
/// private macro is refused by the configuration.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sharing {
    /// Visible in its app.
    #[default]
    App,
    /// Visible in every app.
    Global,
}

impl Sharing {
    /// The ACL's word.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::App => "app",
            Self::Global => "global",
        }
    }

    /// The sharing *text* names; `None` for any other word (`user`).
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "app" => Some(Self::App),
            "global" => Some(Self::Global),
            _ => None,
        }
    }
}

/// A macro's identity on a tenant: its app, its name and its argument count.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Identity {
    /// The app the stanza is in.
    pub app: String,
    /// The name, without the argument count.
    pub name: String,
    /// The number of arguments.
    pub arity: usize,
}

impl Identity {
    /// The identity *name* of *arity* in *app*.
    pub fn new(app: impl Into<String>, name: impl Into<String>, arity: usize) -> Self {
        Self {
            app: app.into(),
            name: name.into(),
            arity,
        }
    }

    /// Its stanza's name ([`stanza`]).
    #[must_use]
    pub fn stanza(&self) -> String {
        stanza(&self.name, self.arity)
    }
}

impl std::fmt::Display for Identity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "'{}' in app {}", self.stanza(), self.app)
    }
}

/// The stanza of the macro *name* with *arity* arguments: `name`, or
/// `name(n)`.
#[must_use]
pub fn stanza(name: &str, arity: usize) -> String {
    if arity == 0 {
        name.to_owned()
    } else {
        format!("{name}({arity})")
    }
}

/// The name and arity a stanza's name holds: `name(n)` is `n` arguments, any
/// other is none.
#[must_use]
pub fn split_stanza(stanza: &str) -> (String, usize) {
    if let Some((name, rest)) = stanza.rsplit_once('(')
        && let Some(count) = rest.strip_suffix(')')
        && !count.is_empty()
        && count.bytes().all(|byte| byte.is_ascii_digit())
        && let Ok(arity) = count.parse::<usize>()
    {
        return (name.to_owned(), arity);
    }
    (stanza.to_owned(), 0)
}

/// Whether *name* is a macro name: `^[A-Za-z0-9_-]+$`.
#[must_use]
pub fn is_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

/// What a file's enabled entry sends to one tenant. Built with
/// [`Macro::new`] and the `with_` methods.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Macro {
    /// The app it is written to (the entry's, else the tenant's `setup.app`).
    pub app: String,
    /// The name, without the argument count.
    pub name: String,
    /// The argument names, in call order.
    pub args: Vec<String>,
    /// What a call expands to.
    pub definition: String,
    /// Whether the definition is an eval expression.
    pub iseval: bool,
    /// The eval expression that refuses a call.
    pub validation: String,
    /// The message of a `validation` that fails.
    pub errormsg: String,
    /// The description, shown in Splunk Web.
    pub description: String,
    /// Who may call it.
    pub sharing: Sharing,
}

impl Macro {
    /// The macro *name* of *app* expanding to *definition*, with no argument,
    /// app-shared, everything else empty.
    pub fn new(
        app: impl Into<String>,
        name: impl Into<String>,
        definition: impl Into<String>,
    ) -> Self {
        Self {
            app: app.into(),
            name: name.into(),
            args: Vec::new(),
            definition: definition.into(),
            iseval: false,
            validation: String::new(),
            errormsg: String::new(),
            description: String::new(),
            sharing: Sharing::App,
        }
    }

    /// What the file's enabled *entry* sends to a tenant whose saved searches
    /// run in *tenant_app*: the forward mapping of every managed field
    /// (splunk-macros-1.0, "Deploy to Splunk"), which deploy sends and drift
    /// compares, and whose inverse a write-back writes. An entry without
    /// `app` is in *tenant_app*.
    #[must_use]
    pub fn from_entry(entry: &opentide_workspace::splunk_macros::Entry, tenant_app: &str) -> Self {
        let sharing = match entry.sharing {
            opentide_core::splunk_macros::Sharing::App => Sharing::App,
            opentide_core::splunk_macros::Sharing::Global => Sharing::Global,
        };
        Self::new(
            entry.app.as_deref().unwrap_or(tenant_app),
            &entry.name,
            &entry.definition.value,
        )
        .with_args(entry.args.iter().cloned())
        .with_iseval(entry.iseval)
        .with_validation(
            entry
                .validation
                .as_ref()
                .map(|validation| validation.value.clone())
                .unwrap_or_default(),
            entry.errormsg.clone(),
        )
        .with_description(entry.description.clone())
        .with_sharing(sharing)
    }

    /// The same macro, with *args*.
    #[must_use]
    pub fn with_args<I, S>(mut self, args: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.args = args.into_iter().map(Into::into).collect();
        self
    }

    /// The same macro, an eval expression when *iseval*.
    #[must_use]
    pub fn with_iseval(mut self, iseval: bool) -> Self {
        self.iseval = iseval;
        self
    }

    /// The same macro, with *validation* and its *errormsg*.
    #[must_use]
    pub fn with_validation(
        mut self,
        validation: impl Into<String>,
        errormsg: impl Into<String>,
    ) -> Self {
        self.validation = validation.into();
        self.errormsg = errormsg.into();
        self
    }

    /// The same macro, with *description*.
    #[must_use]
    pub fn with_description(mut self, description: impl Into<String>) -> Self {
        self.description = description.into();
        self
    }

    /// The same macro, shared as *sharing*.
    #[must_use]
    pub fn with_sharing(mut self, sharing: Sharing) -> Self {
        self.sharing = sharing;
        self
    }

    /// Its number of arguments.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.args.len()
    }

    /// Its stanza's name.
    #[must_use]
    pub fn stanza(&self) -> String {
        stanza(&self.name, self.arity())
    }

    /// Its identity.
    #[must_use]
    pub fn identity(&self) -> Identity {
        Identity::new(&self.app, &self.name, self.arity())
    }

    /// The create's form fields, in order: `name`, `definition`, then `args`,
    /// `validation`, `errormsg` and `description` when not empty, and
    /// `iseval` as `1` or `0` (splunk-macros-1.0, "Requests").
    #[must_use]
    pub fn create_form(&self) -> Vec<(&'static str, String)> {
        let mut form = vec![
            ("name", self.stanza()),
            ("definition", self.definition.clone()),
        ];
        if !self.args.is_empty() {
            form.push(("args", self.args.join(",")));
        }
        form.push(("iseval", flag(self.iseval).to_owned()));
        for (key, value) in [
            ("validation", &self.validation),
            ("errormsg", &self.errormsg),
            ("description", &self.description),
        ] {
            if !value.is_empty() {
                form.push((key, value.clone()));
            }
        }
        form
    }

    /// The update's form fields: every field sent, empty to clear it, and
    /// `disabled=0` when the tenant holds the stanza disabled (*enable*).
    #[must_use]
    pub fn update_form(&self, enable: bool) -> Vec<(&'static str, String)> {
        let mut form = vec![
            ("definition", self.definition.clone()),
            ("args", self.args.join(",")),
            ("iseval", flag(self.iseval).to_owned()),
            ("validation", self.validation.clone()),
            ("errormsg", self.errormsg.clone()),
            ("description", self.description.clone()),
        ];
        if enable {
            form.push(("disabled", "0".to_owned()));
        }
        form
    }
}

const fn flag(value: bool) -> &'static str {
    if value { "1" } else { "0" }
}

/// A Splunk boolean word: `1`, `t`, `true`, `yes`, and `0`, `f`, `false`,
/// `no` or empty, in any case; `None` for any other.
#[must_use]
pub fn splunk_bool(text: &str) -> Option<bool> {
    match text.trim().to_ascii_lowercase().as_str() {
        "1" | "t" | "true" | "yes" => Some(true),
        "0" | "f" | "false" | "no" | "" => Some(false),
        _ => None,
    }
}

/// A stanza as a read answers it: `entry[n]` of Splunk's envelope.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct HeldMacro {
    /// The stanza's name (`name`, or `name(n)`).
    pub stanza: String,
    /// The name, without the argument count.
    pub name: String,
    /// The argument count the stanza's name holds.
    pub arity: usize,
    /// When it was last written, as Splunk says it.
    pub updated: Option<String>,
    /// `content.definition`.
    pub definition: String,
    /// `content.args`, split at commas and trimmed.
    pub args: Vec<String>,
    /// `content.iseval` read as a Splunk boolean; `None` for a word that is
    /// none.
    pub iseval: Option<bool>,
    /// `content.validation`.
    pub validation: String,
    /// `content.errormsg`.
    pub errormsg: String,
    /// `content.description`.
    pub description: String,
    /// `content.disabled` is not false.
    pub disabled: bool,
    /// `acl.app`.
    pub app: String,
    /// `acl.owner`.
    pub owner: String,
    /// `acl.sharing` (`app`, `global`, `user`).
    pub sharing: String,
    /// `acl.removable` is not false: an app does not ship it.
    pub removable: bool,
    /// `acl.perms.read`, when the read holds it.
    pub perms_read: Option<Vec<String>>,
    /// `acl.perms.write`, when the read holds it.
    pub perms_write: Option<Vec<String>>,
}

fn text(value: Option<&Value>) -> String {
    match value {
        None | Some(Value::Null) => String::new(),
        Some(Value::String(text)) => text.clone(),
        Some(other) => other.to_string(),
    }
}

fn boolean(value: Option<&Value>) -> Option<bool> {
    match value {
        None | Some(Value::Null) => Some(false),
        Some(Value::Bool(value)) => Some(*value),
        Some(Value::Number(number)) => number.as_f64().map(|number| number != 0.0),
        Some(Value::String(word)) => splunk_bool(word),
        Some(_) => None,
    }
}

fn words(value: Option<&Value>) -> Option<Vec<String>> {
    match value? {
        Value::Array(items) => Some(
            items
                .iter()
                .map(|item| text(Some(item)))
                .filter(|item| !item.is_empty())
                .collect(),
        ),
        Value::String(joined) => Some(
            joined
                .split(',')
                .map(str::trim)
                .filter(|item| !item.is_empty())
                .map(str::to_owned)
                .collect(),
        ),
        _ => None,
    }
}

impl HeldMacro {
    /// One `entry` of Splunk's envelope; `None` when it has no `name`.
    #[must_use]
    pub fn from_entry(entry: &Value) -> Option<Self> {
        let stanza = entry.get("name")?.as_str()?.to_owned();
        let (name, arity) = split_stanza(&stanza);
        let content = entry.get("content");
        let field = |key: &str| content.and_then(|content| content.get(key));
        let acl = entry.get("acl");
        let acl_field = |key: &str| acl.and_then(|acl| acl.get(key));
        let perms = acl_field("perms");
        Some(Self {
            stanza,
            name,
            arity,
            updated: entry
                .get("updated")
                .and_then(Value::as_str)
                .filter(|updated| !updated.is_empty())
                .map(str::to_owned),
            definition: text(field("definition")),
            args: words(field("args")).unwrap_or_default(),
            iseval: boolean(field("iseval")),
            validation: text(field("validation")),
            errormsg: text(field("errormsg")),
            description: text(field("description")),
            disabled: boolean(field("disabled")) != Some(false),
            app: text(acl_field("app")),
            owner: text(acl_field("owner")),
            sharing: text(acl_field("sharing")),
            removable: !matches!(
                acl_field("removable"),
                Some(said) if !said.is_null() && boolean(Some(said)) == Some(false)
            ),
            perms_read: words(perms.and_then(|perms| perms.get("read"))),
            perms_write: words(perms.and_then(|perms| perms.get("write"))),
        })
    }

    /// Every entry of an answer (`{"entry": [...]}`) that has a name.
    #[must_use]
    pub fn entries(answer: &Value) -> Vec<Self> {
        answer
            .get("entry")
            .and_then(Value::as_array)
            .map(|entries| entries.iter().filter_map(Self::from_entry).collect())
            .unwrap_or_default()
    }

    /// The entry of *identity* in an answer: `entry[n]` whose `acl.app` is
    /// its app and whose stanza is its stanza. Another app's entry is not
    /// it.
    #[must_use]
    pub fn of(answer: &Value, identity: &Identity) -> Option<Self> {
        let wanted = identity.stanza();
        Self::entries(answer)
            .into_iter()
            .find(|held| held.app == identity.app && held.stanza == wanted)
    }

    /// Its identity.
    #[must_use]
    pub fn identity(&self) -> Identity {
        Identity::new(&self.app, &self.name, self.arity)
    }
}

/// What of *held* is not what *wanted* would send, in its content
/// (`definition`, `args`, `iseval`, `validation`, `errormsg`,
/// `description`), by field name; the definition's trailing white space is
/// not counted.
#[must_use]
pub fn content_differences(wanted: &Macro, held: &HeldMacro) -> Vec<&'static str> {
    let mut differ = Vec::new();
    if wanted.definition.trim_end() != held.definition.trim_end() {
        differ.push("definition");
    }
    let args: Vec<&str> = wanted.args.iter().map(|arg| arg.trim()).collect();
    if args != held.args.iter().map(String::as_str).collect::<Vec<_>>() {
        differ.push("args");
    }
    if held.iseval != Some(wanted.iseval) {
        differ.push("iseval");
    }
    if wanted.validation != held.validation {
        differ.push("validation");
    }
    if wanted.errormsg != held.errormsg {
        differ.push("errormsg");
    }
    if wanted.description != held.description {
        differ.push("description");
    }
    differ
}

/// What of *held* is not what *wanted* would send ([`unchanged`]'s
/// judgment), by field name: the content's fields, then `sharing`, `owner`
/// and `disabled`.
#[must_use]
pub fn differences(wanted: &Macro, held: &HeldMacro) -> Vec<&'static str> {
    let mut differ = content_differences(wanted, held);
    if held.sharing != wanted.sharing.as_str() {
        differ.push("sharing");
    }
    if held.owner != OWNER {
        differ.push("owner");
    }
    if held.disabled {
        differ.push("disabled");
    }
    differ
}

/// Whether the stanza *held* is what *wanted* would send (splunk-macros-1.0,
/// "Unchanged"): the definition equal with trailing white space ignored,
/// `args` the same list, `iseval` the same boolean, `validation`, `errormsg`
/// and `description` equal, `acl.sharing` the entry's, `acl.owner` `nobody`,
/// and not disabled. The check deploy skips a write by, and drift's verdict.
#[must_use]
pub fn unchanged(wanted: &Macro, held: &HeldMacro) -> bool {
    differences(wanted, held).is_empty()
}

/// The backtick calls in SPL *text*, as (name, arity): the calls
/// [`opentide_core::splunk_macros::calls`] reads (text between two backticks
/// outside a double-quoted value, a backslash escaping the next character,
/// ```` ``` ```` comments skipped), so deploy, drift and validation read one
/// search alike. A malformed call (`name (a)`, an empty argument, unbalanced
/// quotes or parentheses) or one whose name no macro can have is left out.
#[must_use]
pub fn calls(text: &str) -> Vec<(String, usize)> {
    opentide_core::splunk_macros::calls(text)
        .into_iter()
        .filter_map(|scanned| match scanned {
            opentide_core::splunk_macros::Scanned::Call(call) if is_name(&call.name) => {
                let arity = call.arity();
                Some((call.name, arity))
            }
            _ => None,
        })
        .collect()
}

/// One macro to apply to one tenant: create or update. Built with
/// [`MacroDeploy::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct MacroDeploy {
    /// What the file's entry sends.
    pub wanted: Macro,
    /// What the tenant's state file records for its identity.
    pub recorded: Option<StateEntry>,
    /// Why a create must not be sent (its state could not be kept), the code
    /// and the message. It refuses a create, and the create again of a lost
    /// macro, before any request.
    pub create_refusal: Option<(&'static str, String)>,
    /// A pull or merge request's run, which records in the tenant's inflight
    /// record: its read of an unrecorded identity has the outcomes of
    /// splunk-macros 1.2, "Pull-request staging".
    pub staging: bool,
    /// Why another workspace of the repository has, or may have, the
    /// identity: a refusal of the unrecorded macro says so.
    pub holder: Option<String>,
}

impl MacroDeploy {
    /// A deploy of *wanted*, nothing recorded.
    #[must_use]
    pub fn new(wanted: Macro) -> Self {
        Self {
            wanted,
            recorded: None,
            create_refusal: None,
            staging: false,
            holder: None,
        }
    }

    /// The same deploy, by a pull-request run when *staging*.
    #[must_use]
    pub fn with_staging(mut self, staging: bool) -> Self {
        self.staging = staging;
        self
    }

    /// The same deploy, recorded as *recorded* says.
    #[must_use]
    pub fn with_recorded(mut self, recorded: Option<StateEntry>) -> Self {
        self.recorded = recorded;
        self
    }

    /// The same deploy, another workspace's as *holder* says.
    #[must_use]
    pub fn with_holder(mut self, holder: Option<String>) -> Self {
        self.holder = holder;
        self
    }

    /// The same deploy, a create refused with *refusal*.
    #[must_use]
    pub fn with_create_refusal(mut self, refusal: Option<(&'static str, String)>) -> Self {
        self.create_refusal = refusal;
        self
    }
}

/// How a run retires macros: what it knows of the tenant.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Retire {
    /// A saved search of the run failed or was held back on the tenant:
    /// nothing is retired ([`RETIRE_SKIPPED`]).
    pub run_failed: bool,
    /// The tenant has a committed snapshot; without one nothing is retired
    /// ([`UNVERIFIED`]).
    pub snapshot: bool,
}

impl Retire {
    /// A retire on a tenant with a committed snapshot when *snapshot*.
    #[must_use]
    pub fn new(snapshot: bool) -> Self {
        Self {
            run_failed: false,
            snapshot,
        }
    }

    /// The same retire, a saved search of the run failed when *run_failed*.
    #[must_use]
    pub fn with_run_failed(mut self, run_failed: bool) -> Self {
        self.run_failed = run_failed;
        self
    }
}

/// Who a retire's caller is, whatever source found it: a calling macro's
/// `macro '<stanza>' (app <app>` (the file's entry, the snapshot's stanza and
/// the tenant's are one macro), else the whole label (a rule, a saved
/// search).
#[must_use]
pub fn caller_key(label: &str) -> &str {
    let Some((stanza, rest)) = label
        .strip_prefix("macro '")
        .and_then(|rest| rest.split_once("' (app "))
    else {
        return label;
    };
    let Some(end) = rest.find([')', ',']) else {
        return label;
    };
    let len = "macro '".len() + stanza.len() + "' (app ".len() + end;
    label.get(..len).unwrap_or(label)
}

/// Adds each caller of *more* to *callers* unless one of them already names
/// it ([`caller_key`]): the first source that found a caller names it, so a
/// macro the file, the snapshot and the tenant all hold is listed once.
pub fn add_callers(callers: &mut Vec<String>, more: impl IntoIterator<Item = String>) {
    for caller in more {
        if !callers
            .iter()
            .any(|known| caller_key(known) == caller_key(&caller))
        {
            callers.push(caller);
        }
    }
}

/// What to do with a recorded macro that left the file, after the tenant's
/// saved searches: leave it retirable, or retire it. Built with
/// [`MacroFinish::new`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct MacroFinish {
    /// What the state file records.
    pub recorded: StateEntry,
    /// What still calls it, found offline by the run (workspace rules,
    /// entries of the file, the snapshot's macros), each named for the
    /// message. A retire of a macro with a caller is [`IN_USE`].
    pub callers: Vec<String>,
    /// A retire is asked for (`--retire-definitions` on a full run).
    pub retire: Option<Retire>,
}

impl MacroFinish {
    /// A finish of *recorded*.
    #[must_use]
    pub fn new(recorded: StateEntry) -> Self {
        Self {
            recorded,
            callers: Vec::new(),
            retire: None,
        }
    }

    /// The same finish, with the *callers* the run found.
    #[must_use]
    pub fn with_callers(mut self, callers: Vec<String>) -> Self {
        self.callers = callers;
        self
    }

    /// The same finish, retiring as *retire* says.
    #[must_use]
    pub fn with_retire(mut self, retire: Option<Retire>) -> Self {
        self.retire = retire;
        self
    }
}

/// What a deploy did to a macro: the `action` of `deploy --json`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MacroAction {
    /// It was created.
    Create,
    /// It was updated.
    Update,
    /// The tenant already held it as the run would write it.
    Unchanged,
    /// It left the file and is kept until a run retires definitions.
    Retirable,
    /// It was deleted by a run that retires definitions.
    Retire,
}

impl MacroAction {
    /// The row's `action`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Create => "create",
            Self::Update => "update",
            Self::Unchanged => "unchanged",
            Self::Retirable => "retirable",
            Self::Retire => "retire",
        }
    }
}

/// What the state file makes of a macro's deploy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateChange {
    /// The state entry stays as it is.
    Keep,
    /// Record this entry (a create, an update's new `updated`).
    Record(StateEntry),
    /// The macro is gone: remove its state entry.
    Forget,
}

/// A warning a macro's deploy raised.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroWarning {
    /// [`CHANGED`], [`RECREATED`], [`RETIRABLE`] or [`RETIRE_SKIPPED`].
    pub code: &'static str,
    /// What happened.
    pub message: String,
}

/// Why a macro's deploy failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroError {
    /// One of [`MacroCode`]'s, or a create refusal's own code.
    pub code: &'static str,
    /// The answer's status, when there was one.
    pub status: Option<u16>,
    /// What failed, and the tenant's reason.
    pub message: String,
}

impl MacroError {
    fn new(code: &'static str, status: Option<u16>, message: String) -> Self {
        Self {
            code,
            status,
            message,
        }
    }

    /// Its code as one of the spec's, when it is one.
    #[must_use]
    pub fn macro_code(&self) -> Option<MacroCode> {
        MacroCode::parse(self.code)
    }
}

impl std::fmt::Display for MacroError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// What a deploy of one macro on one tenant did.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct MacroOutcome {
    /// What was done; `None` when nothing was.
    pub action: Option<MacroAction>,
    /// The state-file change, made whether a later request failed or not.
    pub state: StateChange,
    /// Warnings raised.
    pub warnings: Vec<MacroWarning>,
    /// The macro's failure.
    pub failure: Option<MacroError>,
    /// The writes that landed, in order.
    pub landed: Vec<String>,
}

impl MacroOutcome {
    fn new() -> Self {
        Self {
            action: None,
            state: StateChange::Keep,
            warnings: Vec::new(),
            failure: None,
            landed: Vec::new(),
        }
    }

    fn warn(&mut self, code: &'static str, message: String) {
        self.warnings.push(MacroWarning { code, message });
    }
}

/// What failed: the macro, or the tenant (a refused token, an unreachable
/// tenant).
#[derive(Debug)]
enum Failure {
    Macro(MacroError),
    Tenant(ConnectorError),
}

impl From<ConnectorError> for Failure {
    fn from(error: ConnectorError) -> Self {
        Self::Tenant(error)
    }
}

impl From<MacroError> for Failure {
    fn from(error: MacroError) -> Self {
        Self::Macro(error)
    }
}

/// `Splunk answered HTTP <status> <reason>`, then the answer's messages
/// (JSON's `messages[].text`, else XML's first `<msg>`, else the text).
fn said(reply: &Reply) -> String {
    let body = reply.answer.text();
    if let Ok(json) = serde_json::from_str::<Value>(&body) {
        let messages: Vec<String> = json
            .get("messages")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .map(|message| text(message.get("text")))
            .filter(|message| !message.is_empty())
            .collect();
        let status = reply.answer.status;
        let reason = crate::transport::StatusCode::from_u16(status)
            .ok()
            .and_then(|status| status.canonical_reason())
            .map(|reason| format!(" {reason}"))
            .unwrap_or_default();
        return if messages.is_empty() {
            format!("Splunk answered HTTP {status}{reason}")
        } else {
            format!(
                "Splunk answered HTTP {status}{reason}: {}",
                messages.join("; ")
            )
        };
    }
    reply.http_error()
}

/// Whether *reply* is Splunk's own "no such stanza": HTTP 404 and `Could not
/// find object`. Any other `404` is the route's.
fn missing(reply: &Reply) -> bool {
    reply.answer.status == 404 && reply.answer.text().contains(NOT_FOUND)
}

/// The failure a non-2xx *reply* to *action* is: a `401` is the tenant's
/// credential, anything else the macro's ([`FAILED`]).
fn refusal(cx: TenantContext<'_>, action: &str, reply: &Reply) -> Failure {
    if reply.answer.status == 401 {
        return ConnectorError::authentication(
            PLATFORM,
            &cx.tenant.label.tenant,
            Some(reply.answer.status),
            format!("{action}: {}", said(reply)),
        )
        .into();
    }
    MacroError::new(
        FAILED,
        Some(reply.answer.status),
        format!("{action}: {}", said(reply)),
    )
    .into()
}

fn form(fields: &[(&str, String)]) -> String {
    url::form_urlencoded::Serializer::new(String::new())
        .extend_pairs(fields.iter().map(|(key, value)| (*key, value.as_str())))
        .finish()
}

fn json_of(reply: &Reply) -> Option<Value> {
    serde_json::from_slice(&reply.answer.body).ok()
}

impl Splunk {
    /// `/servicesNS/nobody/<app>/configs/conf-macros`.
    fn macros_path(cx: TenantContext<'_>, app: &str) -> Result<String, ConnectorError> {
        Ok(format!(
            "/servicesNS/nobody/{}/configs/conf-macros",
            seg(&cx.tenant.label, app)?
        ))
    }

    /// `/servicesNS/nobody/<app>/configs/conf-macros/<stanza>`, the stanza
    /// form-encoded (`name(2)` is `name%282%29`).
    fn macro_path(cx: TenantContext<'_>, identity: &Identity) -> Result<String, ConnectorError> {
        Ok(format!(
            "{}/{}",
            Self::macros_path(cx, &identity.app)?,
            entity_name(&identity.stanza())
        ))
    }

    /// The stanza of *identity*, or `None` when the tenant answers Splunk's
    /// not-found or only another app's entry.
    async fn get_macro(
        cx: TenantContext<'_>,
        identity: &Identity,
    ) -> Result<Option<HeldMacro>, Failure> {
        Ok(Self::read_envelope(cx, identity)
            .await?
            .and_then(|answer| HeldMacro::of(&answer, identity)))
    }

    /// The entry envelope Splunk answers for *identity*'s stanza, or `None`
    /// for Splunk's own not-found (a `404` that says it could not find the
    /// object).
    async fn read_envelope(
        cx: TenantContext<'_>,
        identity: &Identity,
    ) -> Result<Option<Value>, Failure> {
        let action = format!("read macro {identity}");
        let path = format!("{}?output_mode=json", Self::macro_path(cx, identity)?);
        let reply = Self::send(cx, Method::GET, &path, None).await?;
        if missing(&reply) {
            return Ok(None);
        }
        if reply.failed() {
            return Err(refusal(cx, &action, &reply));
        }
        let Some(answer) = json_of(&reply).filter(|answer| answer.get("entry").is_some()) else {
            return Err(MacroError::new(
                FAILED,
                Some(reply.answer.status),
                format!("{action}: the answer is not Splunk's entry envelope"),
            )
            .into());
        };
        Ok(Some(answer))
    }

    /// A `POST` of *fields* to *path* (with `output_mode=json`); the answer's
    /// entry when it holds one.
    async fn post_macro(
        cx: TenantContext<'_>,
        path: &str,
        fields: &[(&str, String)],
        action: &str,
    ) -> Result<Option<HeldMacro>, Failure> {
        let reply = Self::send(
            cx,
            Method::POST,
            &format!("{path}?output_mode=json"),
            Some(form(fields)),
        )
        .await?;
        if reply.failed() {
            return Err(refusal(cx, action, &reply));
        }
        Ok(json_of(&reply).and_then(|answer| HeldMacro::entries(&answer).into_iter().next()))
    }

    /// Reads the stanza of *identity* on the tenant: `None` when it is not
    /// there (Splunk's not-found, or only another app's entry).
    ///
    /// # Errors
    ///
    /// The tenant's failure, or a refused read
    /// ([`ConnectorError::Refused`]).
    pub async fn read_macro(
        &self,
        cx: TenantContext<'_>,
        identity: &Identity,
    ) -> Result<Option<HeldMacro>, ConnectorError> {
        Self::get_macro(cx, identity)
            .await
            .map_err(|failure| tenant_error(cx, failure))
    }

    /// Every stanza of `macros.conf` the tenant's token can see, in every
    /// app (`GET /servicesNS/-/-/configs/conf-macros?count=0`): what
    /// `opentide sync splunk` writes to the snapshot. Read-only.
    ///
    /// # Errors
    ///
    /// The tenant's failure, or a refused read.
    pub async fn list_macros(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<Vec<HeldMacro>, ConnectorError> {
        Self::listing(
            cx,
            "/servicesNS/-/-/configs/conf-macros?output_mode=json&count=0",
            "list macros",
        )
        .await
        .map(|answer| HeldMacro::entries(&answer))
        .map_err(|failure| tenant_error(cx, failure))
    }

    async fn listing(cx: TenantContext<'_>, path: &str, action: &str) -> Result<Value, Failure> {
        let reply = Self::send(cx, Method::GET, path, None).await?;
        if reply.failed() {
            return Err(refusal(cx, action, &reply));
        }
        json_of(&reply)
            .filter(|answer| answer.get("entry").is_some())
            .ok_or_else(|| {
                MacroError::new(
                    FAILED,
                    Some(reply.answer.status),
                    format!("{action}: the answer is not Splunk's entry envelope"),
                )
                .into()
            })
    }

    /// What calls the macro *identity*, shared as *sharing*, on the tenant,
    /// read live (splunk-macros-1.0, "Retiring a macro", check 4): each saved
    /// search and each other macro of the tenant whose text holds a backtick
    /// call of its name and arity, in an app that can see it (its own app, or
    /// any app for a global macro). Named for a message, in the listings'
    /// order.
    ///
    /// # Errors
    ///
    /// The tenant's failure, or a refused listing.
    pub async fn macro_callers(
        &self,
        cx: TenantContext<'_>,
        identity: &Identity,
        sharing: &str,
    ) -> Result<Vec<String>, ConnectorError> {
        Self::callers(cx, identity, sharing)
            .await
            .map_err(|failure| tenant_error(cx, failure))
    }

    async fn callers(
        cx: TenantContext<'_>,
        identity: &Identity,
        sharing: &str,
    ) -> Result<Vec<String>, Failure> {
        let query = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([
                ("search", identity.name.as_str()),
                ("count", "0"),
                ("output_mode", "json"),
            ])
            .finish();
        let sees = |app: &str| sharing == Sharing::Global.as_str() || app == identity.app;
        let calls_it = |text: &str| {
            calls(text)
                .iter()
                .any(|(name, arity)| *name == identity.name && *arity == identity.arity)
        };
        let mut found = Vec::new();
        let searches = Self::listing(
            cx,
            &format!("/servicesNS/-/-/saved/searches?{query}"),
            &format!("list the saved searches that may call macro {identity}"),
        )
        .await?;
        for entry in searches
            .get("entry")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let name = text(entry.get("name"));
            let app = text(entry.get("acl").and_then(|acl| acl.get("app")));
            let search = text(
                entry
                    .get("content")
                    .and_then(|content| content.get("search")),
            );
            if sees(&app) && calls_it(&search) {
                found.push(format!("saved search '{name}' (app {app})"));
            }
        }
        let macros = Self::listing(
            cx,
            &format!("/servicesNS/-/-/configs/conf-macros?{query}"),
            &format!("list the macros that may call macro {identity}"),
        )
        .await?;
        let own = identity.stanza();
        for held in HeldMacro::entries(&macros) {
            if held.app == identity.app && held.stanza == own {
                continue;
            }
            let validation_calls = calls_it(&held.validation);
            if sees(&held.app) && (calls_it(&held.definition) || validation_calls) {
                found.push(format!("macro '{}' (app {})", held.stanza, held.app));
            }
        }
        Ok(found)
    }

    /// Creates or updates the macro on the tenant, as splunk-macros-1.0's
    /// lifecycle says: preflight, write, sharing, read-back. A macro's
    /// failure is in the outcome; an `Err` is the tenant's (a refused token,
    /// an unreachable tenant) before anything landed.
    ///
    /// # Errors
    ///
    /// The tenant's failure.
    pub async fn apply_macro(
        &self,
        cx: TenantContext<'_>,
        deploy: &MacroDeploy,
    ) -> Result<MacroOutcome, ConnectorError> {
        let mut outcome = MacroOutcome::new();
        let ran = Self::apply(cx, deploy, &mut outcome).await;
        settle(ran, outcome, &deploy.wanted.identity())
    }

    /// Finishes a recorded macro that left the file, after the tenant's
    /// saved searches: left retirable ([`RETIRABLE`]) or, when the run
    /// retires definitions and every check of "Retiring a macro" passes,
    /// deleted.
    ///
    /// # Errors
    ///
    /// The tenant's failure.
    pub async fn finish_macro(
        &self,
        cx: TenantContext<'_>,
        finish: &MacroFinish,
    ) -> Result<MacroOutcome, ConnectorError> {
        let mut outcome = MacroOutcome::new();
        let ran = Self::finish(cx, finish, &mut outcome).await;
        settle(ran, outcome, &finish.recorded.identity())
    }

    async fn apply(
        cx: TenantContext<'_>,
        deploy: &MacroDeploy,
        outcome: &mut MacroOutcome,
    ) -> Result<(), Failure> {
        let wanted = &deploy.wanted;
        let identity = wanted.identity();
        let Some(bound) = &deploy.recorded else {
            // Preflight: an unrecorded identity the tenant holds is someone
            // else's. A staging read that fails writes nothing (splunk-macros
            // 1.2, "Outcomes").
            let held = match Self::get_macro(cx, &identity).await {
                Err(Failure::Macro(error)) if deploy.staging => {
                    return Err(MacroError::new(
                        LOOKUP_FAILED,
                        error.status,
                        format!("{}; the macro {identity} is not created", error.message),
                    )
                    .into());
                }
                read => read?,
            };
            if let Some(held) = held {
                let staging = deploy.staging.then_some(cx.tenant.label.tenant.as_str());
                let holder = deploy.holder.as_deref();
                return Err(name_taken(&identity, &held, staging, holder).into());
            }
            return Self::create(cx, deploy, outcome).await;
        };
        let Some(held) = Self::get_macro(cx, &identity).await? else {
            outcome.warn(
                RECREATED,
                format!("the macro {identity} is gone from the tenant, so it is created again"),
            );
            return Self::create(cx, deploy, outcome).await;
        };
        if unchanged(wanted, &held) {
            outcome.action = Some(MacroAction::Unchanged);
            let entry = StateEntry::new(&identity, wanted.sharing, held.updated.clone());
            if entry != *bound {
                outcome.state = StateChange::Record(entry);
            }
            return Ok(());
        }
        if let Some(recorded) = &bound.updated
            && held.updated.as_deref() != Some(recorded.as_str())
        {
            let differ = content_differences(wanted, &held);
            if !differ.is_empty() {
                outcome.warn(
                    CHANGED,
                    format!(
                        "the macro {identity} was written on the tenant since the last deploy \
                         (updated {}, not the {recorded} deploy last left; its {} differ): it \
                         is overwritten with the file's",
                        held.updated.as_deref().unwrap_or("unknown"),
                        differ.join(", ")
                    ),
                );
            }
        }
        let path = Self::macro_path(cx, &identity)?;
        let answered = Self::post_macro(
            cx,
            &path,
            &wanted.update_form(held.disabled),
            &format!("update macro {identity}"),
        )
        .await?;
        outcome.landed.push(format!("macro {identity} updated"));
        // The update landed: record it, whatever comes after.
        outcome.action = Some(MacroAction::Update);
        let kept = Sharing::parse(&held.sharing).unwrap_or(wanted.sharing);
        outcome.state = StateChange::Record(StateEntry::new(
            &identity,
            kept,
            answered.and_then(|answer| answer.updated),
        ));
        if held.sharing != wanted.sharing.as_str() || held.owner != OWNER {
            Self::share(cx, &identity, wanted.sharing, &held).await?;
            outcome.landed.push(format!(
                "macro {identity} shared as {}",
                wanted.sharing.as_str()
            ));
        }
        let back = Self::get_macro(cx, &identity).await?;
        let verdict = check_back(wanted, back.as_ref(), "the update");
        match verdict {
            Ok(updated) => {
                outcome.state =
                    StateChange::Record(StateEntry::new(&identity, wanted.sharing, updated));
                Ok(())
            }
            Err(error) => {
                // Someone else wrote right after: the state is left as it
                // was, and the next deploy sees their write.
                outcome.action = None;
                outcome.state = StateChange::Keep;
                Err(error.into())
            }
        }
    }

    /// The create, its sharing and its read-back (the preflight is done).
    async fn create(
        cx: TenantContext<'_>,
        deploy: &MacroDeploy,
        outcome: &mut MacroOutcome,
    ) -> Result<(), Failure> {
        if let Some((code, message)) = &deploy.create_refusal {
            return Err(MacroError::new(code, None, message.clone()).into());
        }
        let wanted = &deploy.wanted;
        let identity = wanted.identity();
        let answered = Self::create_macro(cx, wanted).await?;
        outcome.landed.push(format!("macro {identity} created"));
        outcome.action = Some(MacroAction::Create);
        // Recorded now: the stanza is on the tenant, and an unrecorded one
        // would be someone else's to the next run.
        outcome.state = StateChange::Record(StateEntry::new(
            &identity,
            wanted.sharing,
            answered.and_then(|answer| answer.updated),
        ));
        let Some(back) = Self::get_macro(cx, &identity).await? else {
            return Err(overwritten(&identity, "it is gone right after its create").into());
        };
        let differ = content_differences(wanted, &back);
        if !differ.is_empty() {
            return Err(overwritten(
                &identity,
                &format!("its {} differ from what the create sent", differ.join(", ")),
            )
            .into());
        }
        if back.sharing == wanted.sharing.as_str() && back.owner == OWNER {
            let verdict = check_back(wanted, Some(&back), "the create")?;
            outcome.state =
                StateChange::Record(StateEntry::new(&identity, wanted.sharing, verdict));
            return Ok(());
        }
        Self::share(cx, &identity, wanted.sharing, &back).await?;
        outcome.landed.push(format!(
            "macro {identity} shared as {}",
            wanted.sharing.as_str()
        ));
        let again = Self::get_macro(cx, &identity).await?;
        let updated = check_back(wanted, again.as_ref(), "the sharing call")?;
        outcome.state = StateChange::Record(StateEntry::new(&identity, wanted.sharing, updated));
        Ok(())
    }

    /// The create's `POST`, sent once (splunk-macros-1.0, "Write safety"):
    /// one with no answer, or a `5xx`, is followed by a read; the stanza of
    /// this app with the content sent, whatever its owner, is the create landing,
    /// anything else [`UNCONFIRMED`]. A `409` is [`NAME_TAKEN`], any other
    /// refusal [`FAILED`]. The answer's entry, when it holds one.
    async fn create_macro(
        cx: TenantContext<'_>,
        wanted: &Macro,
    ) -> Result<Option<HeldMacro>, Failure> {
        let identity = wanted.identity();
        let action = format!("create macro {identity}");
        let path = format!("{}?output_mode=json", Self::macros_path(cx, &identity.app)?);
        let (builder, url) =
            Self::request(cx, Method::POST, &path, Some(form(&wanted.create_form())))?;
        let request = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: cx.tenant.label.tenant.clone(),
            message: error.describe(),
        })?;
        let credentials = Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = match cx.http.send_or_unsent(request, cx.cancel).await {
            Ok(response) => response,
            Err(failed) => {
                let unanswered = !failed.unsent
                    && matches!(
                        failed.error,
                        ConnectorError::Timeout { .. }
                            | ConnectorError::Answer { .. }
                            | ConnectorError::Unreachable { .. }
                    );
                if unanswered {
                    return Self::confirm(cx, wanted, &format!("no answer ({})", failed.error))
                        .await;
                }
                return Err(failed.error.into());
            }
        };
        let elapsed = started.elapsed().saturating_sub(response.reading());
        let status = response.status().as_u16();
        let content_type = response
            .headers()
            .get(http::header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok())
            .map(str::to_owned);
        let body = match cx.http.bytes(response, cx.cancel).await {
            Ok(body) => body,
            Err(ConnectorError::Cancelled) => return Err(ConnectorError::Cancelled.into()),
            Err(error) => {
                return Self::confirm(cx, wanted, &format!("no whole answer ({error})")).await;
            }
        };
        let answer = Answer::new(status, content_type, body, elapsed, &credentials);
        if status >= 500 {
            let reply = Reply { answer };
            return Self::confirm(cx, wanted, &said(&reply)).await;
        }
        if looks_like_html(&answer) {
            return Err(html_answer(cx, &url, &answer).into());
        }
        let reply = Reply { answer };
        if status == 409 {
            return Err(MacroError::new(
                NAME_TAKEN,
                Some(409),
                format!(
                    "{action}: the tenant already holds the stanza ({}); it is someone else's \
                     macro. Adopt it by writing it into the tenant's state file by hand, or \
                     rename the entry",
                    said(&reply)
                ),
            )
            .into());
        }
        if reply.failed() {
            return Err(refusal(cx, &action, &reply));
        }
        Ok(json_of(&reply).and_then(|answer| HeldMacro::of(&answer, &identity)))
    }

    /// After a create with no answer: a read that shows the create landed,
    /// or [`UNCONFIRMED`]. Nothing is resent.
    async fn confirm(
        cx: TenantContext<'_>,
        wanted: &Macro,
        why: &str,
    ) -> Result<Option<HeldMacro>, Failure> {
        let identity = wanted.identity();
        let read = Self::get_macro(cx, &identity).await;
        let unconfirmed = |seen: String| {
            Failure::from(MacroError::new(
                UNCONFIRMED,
                None,
                format!(
                    "create macro {identity}: {why}; {seen}. Splunk may have created it, so it \
                     is not sent again: if it did, adopt it by writing it into the tenant's \
                     state file by hand, or delete it in Splunk"
                ),
            ))
        };
        match read {
            // Any owner: a create through `servicesNS/nobody` leaves the
            // token's user as the owner (probed), and the sharing call that
            // follows every create gives it to `nobody`.
            Ok(Some(held)) if content_differences(wanted, &held).is_empty() => Ok(Some(held)),
            Ok(Some(_)) => Err(unconfirmed(
                "the tenant holds the stanza with other content".to_owned(),
            )),
            Ok(None) => Err(unconfirmed("a read does not show it".to_owned())),
            Err(Failure::Macro(error)) => Err(unconfirmed(format!("the read failed: {error}"))),
            Err(Failure::Tenant(error)) => Err(unconfirmed(format!("the read failed: {error}"))),
        }
    }

    /// The sharing call: `owner=nobody`, *sharing*, and the `perms` *held*
    /// holds.
    async fn share(
        cx: TenantContext<'_>,
        identity: &Identity,
        sharing: Sharing,
        held: &HeldMacro,
    ) -> Result<(), Failure> {
        let mut fields = vec![
            ("owner", OWNER.to_owned()),
            ("sharing", sharing.as_str().to_owned()),
        ];
        for (key, perms) in [
            ("perms.read", &held.perms_read),
            ("perms.write", &held.perms_write),
        ] {
            if let Some(perms) = perms.as_ref().filter(|perms| !perms.is_empty()) {
                fields.push((key, perms.join(",")));
            }
        }
        let path = format!("{}/acl", Self::macro_path(cx, identity)?);
        Self::post_macro(
            cx,
            &path,
            &fields,
            &format!("share macro {identity} as {}", sharing.as_str()),
        )
        .await
        .map(|_| ())
    }

    async fn finish(
        cx: TenantContext<'_>,
        finish: &MacroFinish,
        outcome: &mut MacroOutcome,
    ) -> Result<(), Failure> {
        let identity = finish.recorded.identity();
        let mut offline = Vec::new();
        add_callers(&mut offline, finish.callers.iter().cloned());
        let known = if offline.is_empty() {
            String::new()
        } else {
            format!("; called by {}", offline.join(", "))
        };
        let Some(retire) = &finish.retire else {
            outcome.action = Some(MacroAction::Retirable);
            outcome.warn(
                RETIRABLE,
                format!(
                    "the macro {identity} left the file for this tenant: it is kept on the \
                     tenant and in the state file until a run retires definitions (`opentide \
                     deploy --retire-definitions`){known}"
                ),
            );
            return Ok(());
        };
        if retire.run_failed {
            outcome.action = Some(MacroAction::Retirable);
            outcome.warn(
                RETIRE_SKIPPED,
                format!(
                    "the macro {identity} is not retired: a saved search of this run failed or \
                     was held back on the tenant, so it is kept until the next run that \
                     retires definitions"
                ),
            );
            return Ok(());
        }
        if !retire.snapshot {
            return Err(MacroError::new(
                UNVERIFIED,
                None,
                format!(
                    "the macro {identity} is not retired: the tenant has no committed snapshot, \
                     so what calls it cannot be checked. Run `opentide sync splunk` and commit \
                     the snapshot"
                ),
            )
            .into());
        }
        let Some(answer) = Self::read_envelope(cx, &identity).await? else {
            // Splunk's own not-found: already gone, nothing to delete.
            outcome.action = Some(MacroAction::Retire);
            outcome.state = StateChange::Forget;
            return Ok(());
        };
        // An answer without the stanza (no entry, only another app's) is no
        // proof it is gone: the macro is kept, not forgotten undeleted.
        let Some(held) = HeldMacro::of(&answer, &identity) else {
            return Err(MacroError::new(
                FAILED,
                None,
                format!(
                    "read macro {identity}: Splunk's answer holds no entry for it, but is not \
                     its not-found; it is not deleted"
                ),
            )
            .into());
        };
        if !held.removable {
            return Err(MacroError::new(
                MANAGED,
                None,
                format!(
                    "the macro {identity} is shipped by its app (acl.removable is false): \
                     Splunk refuses to delete it, so it is not deleted"
                ),
            )
            .into());
        }
        let mut callers = offline;
        add_callers(
            &mut callers,
            Self::callers(cx, &identity, &held.sharing).await?,
        );
        if !callers.is_empty() {
            return Err(MacroError::new(
                IN_USE,
                None,
                format!(
                    "the macro {identity} is still called by {}; it is not deleted",
                    callers.join(", ")
                ),
            )
            .into());
        }
        let path = format!("{}?output_mode=json", Self::macro_path(cx, &identity)?);
        let reply = Self::send(cx, Method::DELETE, &path, None).await?;
        if !missing(&reply) && reply.failed() {
            return Err(refusal(cx, &format!("delete macro {identity}"), &reply));
        }
        outcome.landed.push(format!("macro {identity} deleted"));
        outcome.action = Some(MacroAction::Retire);
        outcome.state = StateChange::Forget;
        Ok(())
    }
}

/// A read-back judged against what was sent: the stanza's `updated` when it
/// is unchanged, else [`OVERWRITTEN`].
fn check_back(
    wanted: &Macro,
    back: Option<&HeldMacro>,
    after: &str,
) -> Result<Option<String>, MacroError> {
    let identity = wanted.identity();
    let Some(back) = back else {
        return Err(overwritten(
            &identity,
            &format!("it is gone right after {after}"),
        ));
    };
    let differ = differences(wanted, back);
    if differ.is_empty() {
        Ok(back.updated.clone())
    } else {
        Err(overwritten(
            &identity,
            &format!("its {} differ from what was sent", differ.join(", ")),
        ))
    }
}

fn overwritten(identity: &Identity, why: &str) -> MacroError {
    MacroError::new(
        OVERWRITTEN,
        None,
        format!("the macro {identity} was written by someone else right after deploy: {why}"),
    )
}

/// The identity is held unrecorded. In a staging run (*staging*, the
/// tenant), the message names the tenant and says what to do: the macro may
/// be one an earlier run of this change created without a record
/// (splunk-macros 1.2, "A fork, or a run that cannot publish the record").
/// With a *holder*, another workspace of the repository has the macro, or
/// may: the message says so, and never says to delete it.
fn name_taken(
    identity: &Identity,
    held: &HeldMacro,
    staging: Option<&str>,
    holder: Option<&str>,
) -> MacroError {
    let shipped = if held.removable {
        ""
    } else {
        ", shipped by the app"
    };
    let owner = if held.owner.is_empty() {
        "unknown"
    } else {
        &held.owner
    };
    if let Some(holder) = holder {
        let message = format!(
            "the tenant already holds the macro {identity} (owner {owner}{shipped}) and the state \
             file does not record it. An inflight record alone does not overwrite it, since \
             {holder}: nothing is written. Rename the entry in one of the two workspaces"
        );
        return MacroError::new(NAME_TAKEN, None, message);
    }
    let message = match staging {
        Some(tenant) => format!(
            "tenant '{tenant}' already holds the macro {identity} (owner {owner}{shipped}), and \
             neither the state file nor the inflight record names it. It may be one an earlier \
             run of this change created without a record (a fork's pipeline, or a record that \
             was never published). Rerun from a branch of the repository instead of a fork, or \
             delete the macro {identity} on the staging tenant and rerun"
        ),
        None => format!(
            "the tenant already holds the macro {identity} (owner {owner}{shipped}) and the state \
             file does not record it: it is someone else's, and nothing is written. Adopt it by \
             writing it into the tenant's state file by hand, or rename the entry"
        ),
    };
    MacroError::new(NAME_TAKEN, None, message)
}

/// A macro's failure as the error of a public read.
fn tenant_error(cx: TenantContext<'_>, failure: Failure) -> ConnectorError {
    match failure {
        Failure::Tenant(error) => error,
        Failure::Macro(error) => ConnectorError::refused(
            PLATFORM,
            &cx.tenant.label.tenant,
            error.status,
            error.message,
            None,
        ),
    }
}

/// A macro's failure belongs to the outcome, the tenant's to the caller; a
/// tenant failure after a write landed is the macro's.
fn settle(
    ran: Result<(), Failure>,
    mut outcome: MacroOutcome,
    identity: &Identity,
) -> Result<MacroOutcome, ConnectorError> {
    match ran {
        Ok(()) => Ok(outcome),
        Err(Failure::Macro(error)) => {
            outcome.failure = Some(error);
            Ok(outcome)
        }
        Err(Failure::Tenant(error)) if !outcome.landed.is_empty() => {
            outcome.failure = Some(MacroError::new(
                FAILED,
                None,
                format!("macro {identity}: {error}"),
            ));
            Ok(outcome)
        }
        Err(Failure::Tenant(error)) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An error's code reads back as the spec's code it is, and a code of no spec as none.
    #[test]
    fn an_errors_code_is_the_specs_when_it_is_one() {
        for code in MacroCode::ALL {
            let error = MacroError::new(code.as_str(), None, String::new());
            assert_eq!(error.macro_code(), Some(code));
        }
        assert_eq!(
            MacroError::new("other", None, String::new()).macro_code(),
            None
        );
    }

    #[test]
    fn an_identity_displays_its_stanza_and_app() {
        assert_eq!(
            Identity::new("search", "a", 2).to_string(),
            "'a(2)' in app search"
        );
        assert_eq!(
            Identity::new("other", "b", 0).to_string(),
            "'b' in app other"
        );
    }

    /// A calling macro is one caller whichever source names it; anything
    /// else is its whole label (#4032).
    #[test]
    fn a_callers_key_is_the_calling_macro_or_the_whole_label() {
        let key = "macro 'corp_hosts(1)' (app search";
        assert_eq!(caller_key("macro 'corp_hosts(1)' (app search)"), key);
        assert_eq!(
            caller_key("macro 'corp_hosts(1)' (app search, snapshot)"),
            key
        );
        assert_eq!(
            caller_key("macro 'corp_hosts(1)' (app search) of splunk.toml"),
            key
        );
        assert_ne!(caller_key("macro 'corp_hosts(1)' (app other)"), key);
        assert_ne!(caller_key("macro 'corp_hosts(2)' (app search)"), key);
        for label in [
            "rule 0001 (Probe)",
            "saved search 'x' (app search)",
            "macro 'odd",
            "macro 'x' (app y",
        ] {
            assert_eq!(caller_key(label), label);
        }
    }

    /// Callers are added in order, each once, the first source's label kept.
    #[test]
    fn callers_are_added_once_in_the_order_found() {
        let mut callers = vec![
            "macro 'a' (app s) of splunk.toml".to_owned(),
            "macro 'a' (app s, snapshot)".to_owned(),
        ];
        let first = callers.remove(0);
        let mut found = vec![first];
        add_callers(&mut found, callers);
        add_callers(
            &mut found,
            [
                "macro 'b' (app s)".to_owned(),
                "macro 'a' (app s)".to_owned(),
                "saved search 'x' (app s)".to_owned(),
                "macro 'b' (app s)".to_owned(),
            ],
        );
        assert_eq!(
            found,
            [
                "macro 'a' (app s) of splunk.toml",
                "macro 'b' (app s)",
                "saved search 'x' (app s)",
            ]
        );
    }
    use serde_json::json;

    fn args_macro() -> Macro {
        Macro::new(
            "search",
            "corp_process_by_user",
            "`corp_windows_process` user=\"$user$\" process_name=\"$process$\"",
        )
        .with_args(["user", "process"])
        .with_validation("len(\"$process$\") > 0", "process must not be empty")
        .with_description("Process creations by one user on the corporate Windows hosts.")
    }

    fn held(content: Value, acl: Value) -> HeldMacro {
        HeldMacro::from_entry(&json!({
            "name": "corp_process_by_user(2)",
            "updated": "2026-12-16T14:02:11+00:00",
            "acl": acl,
            "content": content,
        }))
        .unwrap()
    }

    fn same_content() -> Value {
        json!({
            "args": "user, process",
            "definition": "`corp_windows_process` user=\"$user$\" process_name=\"$process$\"  \n",
            "description": "Process creations by one user on the corporate Windows hosts.",
            "disabled": false,
            "errormsg": "process must not be empty",
            "iseval": "0",
            "validation": "len(\"$process$\") > 0",
        })
    }

    fn app_acl() -> Value {
        json!({"app": "search", "owner": "nobody", "sharing": "app", "removable": true})
    }

    #[test]
    fn a_stanza_names_its_arity() {
        assert_eq!(stanza("a", 0), "a");
        assert_eq!(stanza("a", 2), "a(2)");
        assert_eq!(split_stanza("a(2)"), ("a".to_owned(), 2));
        assert_eq!(split_stanza("a(12)"), ("a".to_owned(), 12));
        assert_eq!(split_stanza("a"), ("a".to_owned(), 0));
        assert_eq!(split_stanza("a()"), ("a()".to_owned(), 0));
        assert_eq!(split_stanza("a(x)"), ("a(x)".to_owned(), 0));
        assert_eq!(split_stanza("a(1"), ("a(1".to_owned(), 0));
    }

    #[test]
    fn names_follow_the_pattern() {
        for (name, ok) in [
            ("a", true),
            ("a-b_9", true),
            ("", false),
            ("a(1)", false),
            ("a b", false),
            ("`a`", false),
        ] {
            assert_eq!(is_name(name), ok, "{name}");
        }
    }

    #[test]
    fn splunk_words_are_booleans() {
        for word in ["1", "t", "TRUE", "Yes"] {
            assert_eq!(splunk_bool(word), Some(true), "{word}");
        }
        for word in ["0", "f", "False", "NO", ""] {
            assert_eq!(splunk_bool(word), Some(false), "{word}");
        }
        assert_eq!(splunk_bool("maybe"), None);
    }

    #[test]
    fn a_held_macro_is_unchanged_when_every_field_the_spec_names_is() {
        let wanted = args_macro();
        assert!(unchanged(&wanted, &held(same_content(), app_acl())));
        let mut iseval_true = same_content();
        iseval_true["iseval"] = json!(true);
        let cases: Vec<(&str, HeldMacro)> = vec![
            ("iseval", held(iseval_true, app_acl())),
            ("definition", {
                let mut content = same_content();
                content["definition"] = json!("index=other");
                held(content, app_acl())
            }),
            ("args", {
                let mut content = same_content();
                content["args"] = json!("process,user");
                held(content, app_acl())
            }),
            ("validation", {
                let mut content = same_content();
                content["validation"] = json!("");
                held(content, app_acl())
            }),
            ("errormsg", {
                let mut content = same_content();
                content["errormsg"] = json!("x");
                held(content, app_acl())
            }),
            ("description", {
                let mut content = same_content();
                content["description"] = json!("");
                held(content, app_acl())
            }),
            ("disabled", {
                let mut content = same_content();
                content["disabled"] = json!("1");
                held(content, app_acl())
            }),
            (
                "sharing",
                held(
                    same_content(),
                    json!({"app": "search", "owner": "nobody", "sharing": "global"}),
                ),
            ),
            (
                "owner",
                held(
                    same_content(),
                    json!({"app": "search", "owner": "admin", "sharing": "app"}),
                ),
            ),
        ];
        for (field, held) in cases {
            assert_eq!(differences(&wanted, &held), [field], "{field}");
            assert!(!unchanged(&wanted, &held), "{field}");
        }
    }

    #[test]
    fn an_iseval_word_that_is_no_boolean_is_never_unchanged() {
        let mut content = same_content();
        content["iseval"] = json!("perhaps");
        assert!(!unchanged(&args_macro(), &held(content, app_acl())));
    }

    #[test]
    fn a_numeric_iseval_reads_as_a_boolean() {
        let mut content = same_content();
        content["iseval"] = json!(1);
        let held = held(content, app_acl());
        assert_eq!(held.iseval, Some(true));
        assert!(unchanged(&args_macro().with_iseval(true), &held));
    }

    #[test]
    fn removable_is_false_only_when_said() {
        let shipped = held(
            same_content(),
            json!({"app": "search", "owner": "nobody", "sharing": "app", "removable": false}),
        );
        assert!(!shipped.removable);
        let unsaid = held(
            same_content(),
            json!({"app": "search", "owner": "nobody", "sharing": "app"}),
        );
        assert!(unsaid.removable);
    }

    #[test]
    fn an_entry_of_another_app_is_not_the_identity() {
        let answer = json!({"entry": [{
            "name": "corp_x",
            "acl": {"app": "other", "sharing": "global", "owner": "nobody"},
            "content": {"definition": "x"},
        }]});
        assert!(HeldMacro::of(&answer, &Identity::new("search", "corp_x", 0)).is_none());
        assert!(HeldMacro::of(&answer, &Identity::new("other", "corp_x", 0)).is_some());
        assert!(HeldMacro::of(&answer, &Identity::new("other", "corp_x", 1)).is_none());
    }

    #[test]
    fn the_forms_are_the_specs() {
        let global = Macro::new("search", "corp_windows_process", "index=x")
            .with_description("d")
            .with_sharing(Sharing::Global);
        assert_eq!(
            global.create_form(),
            [
                ("name", "corp_windows_process".to_owned()),
                ("definition", "index=x".to_owned()),
                ("iseval", "0".to_owned()),
                ("description", "d".to_owned()),
            ]
        );
        let update = global.update_form(true);
        assert_eq!(update.last(), Some(&("disabled", "0".to_owned())));
        assert_eq!(update.len(), 7);
        assert_eq!(global.update_form(false).len(), 6);
        assert_eq!(
            args_macro().with_iseval(true).create_form()[2..4],
            [
                ("args", "user,process".to_owned()),
                ("iseval", "1".to_owned())
            ]
        );
    }

    #[test]
    fn calls_are_found_outside_quotes_and_comments() {
        assert_eq!(
            calls(r#"`a` | search x="`b`" | `c(1, "x,y")` ``` `d` ``` `e(f(1,2), 3)`"#),
            [
                ("a".to_owned(), 0),
                ("c".to_owned(), 2),
                ("e".to_owned(), 2)
            ]
        );
        assert_eq!(calls("`a()` `b(,)` `c(1` `d e`"), []);
        assert_eq!(calls("`unclosed"), []);
        assert_eq!(calls(r"\`a\` `b`"), [("b".to_owned(), 0)]);
        assert_eq!(calls("` spaced(x) `"), [("spaced".to_owned(), 1)]);
        // A space before the parenthesis is no call, as validation reads it.
        assert_eq!(calls("`name (a)` `b`"), [("b".to_owned(), 0)]);
        // A backtick inside a quoted argument does not close the call.
        assert_eq!(
            calls(r#"`m("a`b")` `n`"#),
            [("m".to_owned(), 1), ("n".to_owned(), 0)]
        );
    }

    #[test]
    fn calls_read_a_search_as_validation_reads_it() {
        use opentide_core::splunk_macros::{Scanned, calls as core_calls};
        for text in [
            "`name (a)`",
            "`a` `b(1, 2)` `c(` `d e` `f()`",
            r#"`m("a`b")` x="`q`" ``` `c` ``` `\`e\``"#,
            "` spaced(x) ` `g(h(1,2), \"i,j\")`",
        ] {
            let core: Vec<(String, usize)> = core_calls(text)
                .into_iter()
                .filter_map(|scanned| match scanned {
                    // A name no macro can have resolves nowhere in either.
                    Scanned::Call(call) if is_name(&call.name) => {
                        let arity = call.arity();
                        Some((call.name, arity))
                    }
                    Scanned::Call(_) | Scanned::Malformed { .. } => None,
                })
                .collect();
            assert_eq!(calls(text), core, "{text}");
        }
    }

    #[test]
    fn each_action_is_the_word_of_the_rows_action() {
        let words: Vec<&str> = [
            MacroAction::Create,
            MacroAction::Update,
            MacroAction::Unchanged,
            MacroAction::Retirable,
            MacroAction::Retire,
        ]
        .into_iter()
        .map(MacroAction::as_str)
        .collect();
        assert_eq!(
            words,
            ["create", "update", "unchanged", "retirable", "retire"]
        );
    }

    #[test]
    fn the_codes_round_trip_and_know_their_level() {
        for code in MacroCode::ALL {
            assert_eq!(MacroCode::parse(code.as_str()), Some(code));
        }
        assert_eq!(MacroCode::parse("splunk_macro_unknown"), None);
        let warnings: Vec<_> = MacroCode::ALL
            .into_iter()
            .filter(|code| code.is_warning())
            .map(MacroCode::as_str)
            .collect();
        assert_eq!(warnings, [CHANGED, RECREATED, RETIRABLE, RETIRE_SKIPPED]);
    }
}
