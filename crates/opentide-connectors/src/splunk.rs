//! Splunk's management API (UC-4.3, #833): the saved searches deploy writes, the
//! one-shot searches of `opentide query`, the
//! `search/parser` check (`validate query --live`), and the `server/info`
//! reads that choose between the v1 and v2 search endpoints.
//!
//! Every call carries `Authorization: Splunk <token>` (the token as is when
//! it already starts with `Splunk `); a body is a form, with
//! `Content-Type: application/x-www-form-urlencoded`. The tenant is
//! `https://<url>:<port>`, and every path but `server/info` is under the
//! app's namespace (`/servicesNS/nobody/<app>/`). An HTML page in place of
//! the API's answer is a gateway's or a proxy's.

use std::collections::BTreeMap;
use std::sync::{Mutex, PoisonError};
use std::time::Duration;

use opentide_compile::json::{Json, Object};
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use serde::Deserialize;

use crate::answer::{Answer, describe_answer, gateway_answer, page_title};
use crate::connector::{
    Audit, AuditError, AuditFailure, AuditRequest, BoxFuture, DeployError, DeployEvent,
    DeployFailure, DeployOutcome, DeployRequest, DeployWarning, Deployer, LiveCheck, LiveValidator,
    Operation, Platform, Prober, QueryColumn, QueryOutcome, QueryRequest, QueryRunner,
    RULE_UNCHANGED, RenameCleanup, Row, TenantContext, columns_of, kept_undeleted, probe_verdict,
    refused_delete,
};
use crate::error::ConnectorError;
use crate::reply::{Lenient, Member, Obj, lenient};
use crate::segment::seg;
use crate::{HttpSettings, TenantLabel};
use url::form_urlencoded::byte_serialize;

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();

pub mod kinds;
pub mod macros;

/// The management port when the tenant names none.
pub const DEFAULT_PORT: &str = "8089";

/// The warning of a parse a gateway timed out: the query is assumed valid
/// (`PARSER_TIMEOUT_WARNING`).
pub const PARSER_TIMEOUT_WARNING: &str =
    "Splunk's parser timed out behind a gateway; the query is assumed valid";

/// The settings a saved search takes only once the others are set, in the
/// order they are sent: a switch is turned *on* after the members it needs
/// (`alert.suppress` after its period) are set. A switch turned *off* is not
/// one of them ([`SECOND_STAGE_SWITCHES`]).
pub const SECOND_STAGE: [&str; 4] = ["alert.suppress", "is_scheduled", "actions", "search"];

/// The switches of [`SECOND_STAGE`] that go in the first update when they
/// are turned off, with the members they clear. Splunk refuses to clear a
/// switch's member while the switch is still on: `alert.suppress.period` set
/// to the empty string answers HTTP 400 `Error while validating
/// alert.suppress.period: suppression relative time cannot be the empty
/// string` unless the same request also turns `alert.suppress` off. Recorded
/// on Splunk Enterprise 10.6.1.1.
pub const SECOND_STAGE_SWITCHES: [&str; 2] = ["alert.suppress", "is_scheduled"];

/// The names of an `actions` value (`email, notable`): Splunk answers it
/// sorted, the compile writes it in the tenant's order.
fn action_names(actions: &str) -> Vec<String> {
    actions
        .split(',')
        .map(str::trim)
        .filter(|name| !name.is_empty())
        .map(str::to_owned)
        .collect()
}

/// The actions the saved search holds (`actions`, as answered).
fn held_actions(held: Option<&(String, String)>) -> Vec<String> {
    held.map(|(_, value)| action_names(value))
        .unwrap_or_default()
}

/// Whether *key*, to be written as *value*, waits for the second update: a
/// [`SECOND_STAGE`] key does, except a switch being turned off
/// ([`SECOND_STAGE_SWITCHES`]).
fn second_stage(key: &str, value: &Json) -> bool {
    SECOND_STAGE.contains(&key)
        && !(SECOND_STAGE_SWITCHES.contains(&key) && flag(&value.to_text()) == Some(false))
}

/// The HTTP settings of a Splunk tenant: *timeout* on connecting and on
/// each read, and the connectors' retries.
pub fn http_settings(timeout: Duration) -> HttpSettings {
    HttpSettings {
        timeout,
        retry: crate::retry::RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// One answer of the management port, an HTML page already refused.
#[derive(Debug)]
struct Reply {
    answer: Answer,
}

impl Reply {
    /// Whether the status is outside 2xx.
    fn failed(&self) -> bool {
        !(200..300).contains(&self.answer.status)
    }

    /// Whether this is Splunk's own "no such saved search": HTTP 404 and the
    /// message `Could not find object id=<name>`. Any other `404` is the
    /// route's (a wrong app answers `Action forbidden.`, a wrong path `Not
    /// Found`) and says nothing of the saved search. Recorded on Splunk
    /// Enterprise 10.6.1.1.
    fn object_missing(&self) -> bool {
        self.answer.status == 404
            && matches!(
                xml_message(self.answer.text().as_bytes()),
                XmlDetail::Message(text) if text.starts_with(NOT_FOUND)
            )
    }

    /// Whether this is Splunk's not-found for the saved search *name*
    /// itself: HTTP 404 and the message `Could not find object id=<name>`,
    /// in XML or, for `output_mode=json`, as a `messages` entry of type
    /// `ERROR` (splunk 1.7, retire step 2). A not-found naming another
    /// object, or of another type, is not this saved search's.
    fn names_missing(&self, name: &str) -> bool {
        if self.answer.status != 404 {
            return false;
        }
        let expected = format!("{NOT_FOUND} id={name}");
        if matches!(
            xml_message(self.answer.text().as_bytes()),
            XmlDetail::Message(text) if text.trim() == expected
        ) {
            return true;
        }
        self.answer.json().is_some_and(|body| {
            matches!(body.get("messages"), Some(Json::Array(messages))
            if messages.iter().any(|message| {
                message.get("type").and_then(Json::as_str) == Some("ERROR")
                    && message
                        .get("text")
                        .and_then(Json::as_str)
                        .is_some_and(|text| text.trim() == expected)
            }))
        })
    }

    /// The error a failed answer is for a call that is not about one saved
    /// search: a `401` refuses the token and a `403` the account's rights, so
    /// the tenant ([`ConnectorError::Authentication`], `authentication_failed`),
    /// whatever the call; any other status is a refusal of `message`, with
    /// `detail` (the check's `rejected` list, a deploy's `tenant_refused`).
    fn refusal(&self, tenant: &str, message: String, detail: Option<String>) -> ConnectorError {
        let status = self.answer.status;
        if crate::error::refuses_credential(status) {
            return ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(status),
                format!("Splunk refused the credential (HTTP {status}) on {tenant}"),
            );
        }
        ConnectorError::refused(PLATFORM, tenant, Some(status), message, detail)
    }

    /// Logs an error status as a warning: deploy reads the answer on. A
    /// `404` for a saved search that is not there is no failure, and its
    /// caller logs it at debug instead.
    fn log_failure(&self) {
        if self.failed() {
            tracing::warn!(status = self.answer.status, "{}", self.http_error());
        }
    }

    /// `Splunk answered HTTP <status> <reason>`, then the first `<msg>` of an
    /// XML error, else the body's text when there is one.
    /// A failed search's detail: its `ERROR` and `FATAL` messages, else
    /// [`http_error`](Self::http_error), read from the masked text.
    fn search_refusal(&self) -> String {
        let found = messages(&parse(self.answer.text().as_bytes()), &["ERROR", "FATAL"]);
        if found.is_empty() {
            self.http_error()
        } else {
            found
        }
    }

    /// A searched answer's `ERROR` and `FATAL` messages, masked: a body
    /// that is not JSON is one message holding its text.
    fn search_errors(&self, body: &Body) -> String {
        self.answer
            .credentials
            .mask_text(&messages(body, &["ERROR", "FATAL"]))
    }

    /// What a failed parser check is, read from the masked
    /// text: a 307 "Network Error" is the parser's timeout, a 502 to 504
    /// that is not JSON a gateway's, a 401 or 403 the credential's, any other 5xx,
    /// 408 or 429 inconclusive (#3425), anything else a refusal.
    fn check_failure(&self, tenant: &str) -> Result<LiveCheck, ConnectorError> {
        let status = self.answer.status;
        let text = self.answer.text();
        if status == 307 && text.contains("Network Error") {
            return Ok(LiveCheck {
                result: None,
                errors: Vec::new(),
                warnings: vec![PARSER_TIMEOUT_WARNING.into()],
            });
        }
        if matches!(status, 502..=504) && serde_json::from_str::<Json>(&text).is_err() {
            return Err(ConnectorError::Gateway {
                platform: PLATFORM.into(),
                tenant: tenant.to_owned(),
                message: format!(
                    "Splunk's parser did not answer on {tenant}: {}",
                    describe_answer(status, text.as_bytes(), None, None)
                ),
                status,
            });
        }
        let all = all_messages(&parse(text.as_bytes()));
        if crate::error::refuses_credential(status) {
            // The credential (401) or the account's rights (403), not the
            // query: no query was checked (#1658, E8). Splunk refuses a query
            // it cannot parse with a 400.
            let reason = if all.is_empty() {
                String::new()
            } else {
                format!(": {all}")
            };
            return Err(ConnectorError::authentication(
                PLATFORM,
                tenant,
                Some(status),
                format!("Splunk refused the credential (HTTP {status}){reason}"),
            ));
        }
        let detail = (!all.is_empty()).then_some(all);
        if crate::error::is_inconclusive(status) {
            // A server error, or a 408 or 429 still there after the
            // retries, says nothing about the query (#3425).
            return Err(ConnectorError::inconclusive(
                PLATFORM,
                tenant,
                status,
                format!("Splunk's parser answered HTTP {status} on {tenant}"),
                detail,
            ));
        }
        Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Splunk refused the query on {tenant}"),
            detail,
        ))
    }

    fn http_error(&self) -> String {
        let status = self.answer.status;
        let reason = crate::transport::StatusCode::from_u16(status)
            .ok()
            .and_then(|status| status.canonical_reason())
            .map(|reason| format!(" {reason}"))
            .unwrap_or_default();
        // Masked text: a message the API wrote may echo the token.
        let detail = match xml_message(self.answer.text().as_bytes()) {
            XmlDetail::Message(text) => text,
            XmlDetail::None => String::new(),
            XmlDetail::NotXml => self.answer.text().trim().to_owned(),
        };
        if detail.is_empty() {
            format!("Splunk answered HTTP {status}{reason}")
        } else {
            format!("Splunk answered HTTP {status}{reason}: {detail}")
        }
    }
}

/// The first `./messages/msg` of an XML error body.
enum XmlDetail {
    Message(String),
    None,
    NotXml,
}

fn xml_message(body: &[u8]) -> XmlDetail {
    let text = String::from_utf8_lossy(body);
    let trimmed = text.trim_start();
    if !trimmed.starts_with('<') || !trimmed.trim_end().ends_with('>') {
        return XmlDetail::NotXml;
    }
    // XML that does not parse is read as no message, as a page of HTML is.
    let Ok(document) = roxmltree::Document::parse(trimmed) else {
        return XmlDetail::None;
    };
    let message = first_element(document.root_element())
        .filter(|messages| messages.has_tag_name("messages"))
        .and_then(first_element)
        .filter(|msg| msg.has_tag_name("msg"));
    match message {
        Some(msg) => XmlDetail::Message(text_of(msg)),
        None => XmlDetail::None,
    }
}

/// The first element inside *node*.
fn first_element<'a, 'input>(
    node: roxmltree::Node<'a, 'input>,
) -> Option<roxmltree::Node<'a, 'input>> {
    node.children().find(roxmltree::Node::is_element)
}

/// The text inside *node*, character references unescaped.
fn text_of(node: roxmltree::Node<'_, '_>) -> String {
    node.descendants()
        .filter(roxmltree::Node::is_text)
        .filter_map(|text| text.text())
        .collect()
}

/// An entry of an Atom feed: what the saved-search and `server/info`
/// answers are read from.
#[derive(Debug, Default)]
struct Entry {
    /// Its `alternate` link (`state.links.alternate`).
    alternate: Option<String>,
    /// The `s:key`s of its content, by name: the first of a name wins.
    keys: Vec<(String, String)>,
}

impl Entry {
    fn read(entry: roxmltree::Node<'_, '_>) -> Self {
        let mut read = Self::default();
        for node in entry.descendants().filter(roxmltree::Node::is_element) {
            match node.tag_name().name() {
                "link"
                    if read.alternate.is_none() && node.attribute("rel") == Some("alternate") =>
                {
                    read.alternate = node.attribute("href").map(str::to_owned);
                }
                "key" => {
                    if let Some(name) = node.attribute("name") {
                        read.keys.push((name.to_owned(), text_of(node)));
                    }
                }
                _ => {}
            }
        }
        read
    }

    /// The value of the content key *name*.
    fn key(&self, name: &str) -> Option<String> {
        self.keys
            .iter()
            .find(|(key, _)| key == name)
            .map(|(_, value)| value.clone())
    }
}

/// The entries of an Atom feed; a body that is not XML has none.
fn entries(body: &[u8]) -> Vec<Entry> {
    let text = String::from_utf8_lossy(body);
    let Ok(document) = roxmltree::Document::parse(&text) else {
        return Vec::new();
    };
    document
        .descendants()
        .filter(|node| node.is_element() && node.tag_name().name() == "entry")
        .map(Entry::read)
        .collect()
}

/// An entity's path without its namespace: the link's,
/// percent-decoded, after `servicesNS/<owner>/<app>/` or `services/`.
fn entity_path(link: &str) -> String {
    let raw = percent_encoding::percent_decode_str(link)
        .decode_utf8_lossy()
        .into_owned();
    if let Some((_, rest)) = raw.split_once("servicesNS/") {
        let mut parts = rest.splitn(3, '/');
        let (_, _, tail) = (parts.next(), parts.next(), parts.next());
        return tail.unwrap_or_default().to_owned();
    }
    if let Some((_, rest)) = raw.split_once("services/") {
        return rest.to_owned();
    }
    raw
}

/// A saved search's name as the last segment of its path. Splunk decodes
/// the segment as a form value (`+` is a space), as its own clients write
/// it.
fn entity_name(name: &str) -> String {
    byte_serialize(name.as_bytes()).collect()
}

/// What Splunk says of an object it does not hold (`Could not find object
/// id=<name>`).
const NOT_FOUND: &str = "Could not find object";

/// The path of the saved searches under a namespace.
const SAVED_SEARCHES: &str = "saved/searches/";
/// The v2 search parser, under the namespace: a `POST` that only reads the query.
const PARSER_V2: &str = "search/v2/parser";

/// A saved search the tenant holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SavedSearch {
    /// Its path under the namespace, percent-decoded (`saved/searches/<name>`).
    pub path: String,
    /// Its search as the tenant answered it (`content.search`).
    pub search: Option<String>,
    /// Its settings as the tenant answered them (`content`), by name: the
    /// first of a name wins.
    pub content: Vec<(String, String)>,
}

impl SavedSearch {
    fn from_entry(entry: &Entry) -> Option<Self> {
        Some(Self {
            path: entity_path(entry.alternate.as_deref()?),
            search: entry.key("search"),
            content: entry.keys.clone(),
        })
    }

    /// Whether the tenant answers the saved search as disabled (`disabled`
    /// `1` or `true`); one that answers no `disabled` is not.
    #[must_use]
    pub fn disabled(&self) -> bool {
        self.content
            .iter()
            .find(|(name, _)| name == "disabled")
            .is_some_and(|(_, held)| flag(held) == Some(true))
    }

    /// The settings a deploy of *settings* writes to this saved search:
    ///
    /// - a request that says nothing of `disabled` wants the saved search
    ///   enabled (only a DISABLEMENT status sends `disabled=true`), so one the
    ///   tenant answers as disabled, by hand, gets an explicit
    ///   `disabled=false`, not left to omission;
    /// - a typed setting ([`TYPED_DEFAULTS`]) that *settings* omit, and the
    ///   tenant holds at a value that is neither empty nor its documented
    ///   default, is sent at the default: an update writes only what it sends,
    ///   so a setting the block stopped setting would otherwise stay (#3610).
    ///   One the tenant holds as the default, empty or not at all is left
    ///   out, so a request that needs no clearing is *settings* as they are.
    ///
    /// Settings outside [`TYPED_DEFAULTS`] (`advanced`, anything the compile
    /// never emits) are the tenant's when omitted. Pure: the deploy and the
    /// drift check both read it.
    #[must_use]
    pub fn wanted(&self, settings: &Object) -> Object {
        self.wanted_with(settings, &Inherited::new())
    }

    /// [`SavedSearch::wanted`] with the parameters the actions *settings*
    /// turns on inherit from `alert_actions.conf` (*inherited*, read from the
    /// tenant by [`Splunk::inherited_for`]): an omitted one the tenant holds
    /// differently is restored to that value. One the tenant did not answer
    /// for is not in *inherited*, so it stays the tenant's: no guess.
    #[must_use]
    pub fn wanted_with(&self, settings: &Object, inherited: &Inherited) -> Object {
        let mut wanted = settings.clone();
        if !settings.contains_key("disabled") && self.disabled() {
            wanted.insert("disabled".into(), Json::Str("false".into()));
        }
        for (key, default) in TYPED_DEFAULTS.iter().copied() {
            if settings.contains_key(key) {
                continue;
            }
            let Some((_, held)) = self.content.iter().find(|(name, _)| name == key) else {
                continue;
            };
            let same = held == default
                || matches!((flag(held), flag(default)), (Some(held), Some(default)) if held == default);
            if !held.is_empty() && !same {
                wanted.insert(key.into(), Json::Str(default.into()));
            }
        }
        for (key, default) in inherited {
            if settings.contains_key(key.as_str()) {
                continue;
            }
            let Some((_, held)) = self.content.iter().find(|(name, _)| name == key) else {
                continue;
            };
            let same = held == default
                || matches!((flag(held), flag(default)), (Some(held), Some(default)) if held == default);
            if !held.is_empty() && !same {
                wanted.insert(key.clone(), Json::Str(default.clone()));
            }
        }
        wanted
    }

    /// The two updates a deploy of *settings* writes, [`SavedSearch::wanted`]
    /// split: what Splunk takes only once the others are set
    /// ([`SECOND_STAGE`]) waits for the second, except a switch turned off,
    /// which goes in the first with the settings it clears
    /// ([`SECOND_STAGE_SWITCHES`]), and an action dropped from `actions`,
    /// which leaves it before its parameters are cleared.
    #[must_use]
    pub fn stages(&self, settings: &Object) -> (Object, Object) {
        self.stages_with(settings, &Inherited::new())
    }

    /// [`SavedSearch::stages`] of [`SavedSearch::wanted_with`].
    #[must_use]
    pub fn stages_with(&self, settings: &Object, inherited: &Inherited) -> (Object, Object) {
        let mut first = self.wanted_with(settings, inherited);
        let mut second = Object::new();
        // An action dropped from `actions` goes in the first update, before
        // its parameters are cleared: Splunk refuses `action.email.to` set to
        // the empty string while `actions` still lists `email` ("action.email.to
        // is required if email action is enabled"). Names added to it wait for
        // the second update, after their parameters.
        let actions = first.get("actions").map(Json::to_text).map(|wanted| {
            let held = held_actions(self.content.iter().find(|(name, _)| name == "actions"));
            let wanted = action_names(&wanted);
            let kept: Vec<String> = wanted
                .iter()
                .filter(|name| held.contains(name))
                .cloned()
                .collect();
            let dropped = held.iter().any(|name| !wanted.contains(name));
            (dropped.then_some(kept), wanted)
        });
        for key in SECOND_STAGE {
            if key == "actions"
                && let Some((Some(kept), wanted)) = &actions
            {
                first.insert("actions".into(), Json::Str(kept.join(", ")));
                if kept != wanted {
                    second.insert("actions".into(), Json::Str(wanted.join(", ")));
                }
                continue;
            }
            if first.get(key).is_some_and(|value| second_stage(key, value))
                && let Some(value) = first.shift_remove(key)
            {
                second.insert(key.into(), value);
            }
        }
        (first, second)
    }

    /// Whether a deploy of *settings* changes nothing: the tenant holds
    /// [`SavedSearch::wanted`] of them ([`SavedSearch::holds`]).
    #[must_use]
    pub fn unchanged(&self, settings: &Object) -> bool {
        self.holds(&self.wanted(settings))
    }

    /// [`SavedSearch::unchanged`] of [`SavedSearch::wanted_with`].
    #[must_use]
    pub fn unchanged_with(&self, settings: &Object, inherited: &Inherited) -> bool {
        self.holds(&self.wanted_with(settings, inherited))
    }

    /// Whether the saved search already has every one of *settings*, as
    /// an update would write them (#1711): an update only writes the
    /// settings it sends, so the others are not compared. Splunk answers a
    /// boolean as `1` or `0`; a list (sent as one value per item) is never
    /// taken as held. A setting the tenant does not answer is held only
    /// when the value sent is empty (the setting is then cleared, as unset).
    ///
    /// This is the one place the comparison is decided, over *every* key of
    /// the body an update writes: a setting added to the body (a marker in
    /// `description`, an emptied `alert.managedBy`) is compared without
    /// another change here.
    pub fn holds(&self, settings: &Object) -> bool {
        settings.iter().all(|(key, value)| {
            let sent = match value {
                // `form` sends a null as the text `null`, which no tenant
                // holds as "unset": a null is always a write.
                Json::Array(_) | Json::Null => return false,
                other => Json::to_text(other),
            };
            let Some(held) = self
                .content
                .iter()
                .find(|(name, _)| name == key)
                .map(|(_, held)| held.as_str())
            else {
                return sent.is_empty();
            };
            if key == "cron_schedule" && sent.contains(SEND_TIME) {
                return matches_send_time(&sent, held);
            }
            sent == held
                || normal(key, &sent) == normal(key, held)
                || matches!((flag(&sent), flag(held)), (Some(sent), Some(held)) if sent == held)
                // A word Splunk stored as `1` or `0` (`Yes` as a title).
                || coerced(&sent) == Some(held)
        })
    }
}

/// What `alerts/alert_actions/<name>` answers for the parameters the compile
/// emits, by the saved search's setting (`action.email.subject`): the values a
/// saved search inherits when it does not set them (an organisation's own
/// `alert_actions.conf`, Enterprise Security's).
pub type Inherited = BTreeMap<String, String>;

/// The actions whose parameters the compile emits, each with the setting names
/// under its `alert_actions` stanza (the saved search's `action.<name>.<key>`).
/// Not `email`'s `to`: its default is empty and Splunk refuses to clear it
/// while the action is on (`action.email.to is required if email action is
/// enabled`), so an omitted recipient stays the tenant's.
pub const EMITTED_PARAMETERS: &[(&str, &[&str])] = &[
    (
        "notable",
        &[
            "param.rule_title",
            "param.rule_description",
            "param.security_domain",
            "param.severity",
            "param.drilldown_name",
            "param.drilldown_search",
        ],
    ),
    (
        "risk",
        &["param._risk", "param._risk_message", "param._risk_score"],
    ),
    (
        "email",
        &[
            "cc",
            "bcc",
            "priority",
            "subject",
            "message.alert",
            "content_type",
            "sendcsv",
            "sendpdf",
            "inline",
            "include.results_link",
            "include.search",
            "include.trigger",
            "include.trigger_time",
        ],
    ),
];

/// Whether the request *settings* turns the action *name* on: `action.<name>`
/// is on, or the name is in `actions`.
fn action_requested(settings: &Object, name: &str) -> bool {
    settings
        .get(&format!("action.{name}"))
        .is_some_and(|value| flag(&value.to_text()) == Some(true))
        || settings
            .get("actions")
            .map(Json::to_text)
            .is_some_and(|actions| action_names(&actions).iter().any(|listed| listed == name))
}

/// The typed settings the compile emits only when the block sets them, each
/// with what a saved search holds when nothing sets the setting, so what a
/// request that omits it restores (#3610). A boolean is written as Splunk
/// answers it, `1` or `0`.
///
/// Two sources, both checked on Splunk Enterprise 10.6.1.1:
///
/// - the ten settings Splunk's `savedsearches.conf.spec` gives a `Default:`
///   (the copy read is headed `Version 10.6.1.1`; docs.splunk.com refused the
///   read from where this was written, so it is the spec file as mirrored at
///   `https://raw.githubusercontent.com/jewnix/splunk-spec-files/master/savedsearches.conf.spec`):
///   `alert.expires` through `dispatch.latest_time`;
/// - the rest, which the spec does not default (a schedule, the alert's
///   condition, `actions` and each action's switch, the correlation search's
///   switch), as one saved search answered after the setting was cleared with
///   the empty string (recorded: `tests/fixtures/splunk/`).
///
/// An action's *parameters* (`action.email.subject`,
/// `action.notable.param.*`) are not here: they are inherited from
/// `alert_actions.conf`, which an organisation customises and Enterprise
/// Security ships its own values for. A parameter of [`EMITTED_PARAMETERS`]
/// of an action the rule turns on is the tenant's configured default, read
/// from `alert_actions` once per run; any other omitted one, and every one of
/// an action left off, is the tenant's.
///
/// Check each line against the version of the tenant before relying on it.
/// Left out, so the tenant's when omitted and not written: an action's
/// parameters, `disabled` (the
/// status decides it, [`SavedSearch::wanted`]), `alert.managedBy` (always
/// sent), `search` and `description` (always sent), and every key the compile
/// never emits (`advanced`).
pub const TYPED_DEFAULTS: &[(&str, &str)] = &[
    // `alert.expires`: "Default: 24h".
    ("alert.expires", "24h"),
    // `alert.suppress`: "Default: false".
    ("alert.suppress", "0"),
    // `alert.suppress.period`, `.fields`, `.group_name`: "Default: empty string".
    ("alert.suppress.period", ""),
    ("alert.suppress.fields", ""),
    ("alert.suppress.group_name", ""),
    // `alert.digest_mode`: "Default: true".
    ("alert.digest_mode", "1"),
    // `alert.severity`: "Default: 3".
    ("alert.severity", "3"),
    // `alert_condition`, `dispatch.earliest_time`, `dispatch.latest_time`:
    // "Default: empty string".
    ("alert_condition", ""),
    ("dispatch.earliest_time", ""),
    ("dispatch.latest_time", ""),
    // The schedule: an unscheduled saved search holds no cron.
    ("cron_schedule", ""),
    ("is_scheduled", "0"),
    // The trigger condition: `always` with no comparator or threshold.
    ("alert_type", "always"),
    ("alert_comparator", ""),
    ("alert_threshold", ""),
    // The actions the saved search runs, and each one's switch.
    ("actions", ""),
    ("action.notable", "0"),
    ("action.risk", "0"),
    ("action.email", "0"),
    // The correlation search's switch.
    ("action.correlationsearch.enabled", "0"),
];

/// The prefix of a placeholder for a value only the send knows
/// (`<send-time:minute>`), which the dry run writes into a `current`
/// schedule's cron.
const SEND_TIME: &str = "<send-time:";

/// Whether *held* is the cron *sent*, where a field of *sent* that is a
/// `<send-time:…>` placeholder matches any field (the minute a `current`
/// schedule runs at is the send's, not the repository's) and every other
/// field is compared as text (specifications `specs/drift.md`,
/// *Placeholders*). Uncertain is changed: a different number of fields is
/// not held.
fn matches_send_time(sent: &str, held: &str) -> bool {
    let (sent, held): (Vec<&str>, Vec<&str>) = (
        sent.split_whitespace().collect(),
        held.split_whitespace().collect(),
    );
    sent.len() == held.len()
        && sent
            .iter()
            .zip(&held)
            .all(|(sent, held)| sent == held || is_send_time(sent))
}

/// *text* as Splunk answers the setting *key*: `actions` is a set, answered
/// sorted (`email, notable, risk`), whatever order it was sent in (the compile
/// writes the tenant's `actions_enabled` order). Recorded on Splunk Enterprise
/// 10.6.1.1.
fn normal(key: &str, text: &str) -> String {
    if key != "actions" {
        return text.to_owned();
    }
    let mut names = action_names(text);
    names.sort_unstable();
    names.join(", ")
}

/// Whether a cron field is exactly one `<send-time:NAME>` placeholder.
fn is_send_time(field: &str) -> bool {
    field
        .strip_prefix(SEND_TIME)
        .and_then(|rest| rest.strip_suffix('>'))
        .is_some_and(|name| !name.is_empty() && name.chars().all(|c| c.is_ascii_lowercase()))
}

/// What Splunk stores for a text setting whose value is one of the words it
/// reads as a boolean: `t`, `true` and `yes` (any case) are stored as `1`,
/// `f`, `false` and `no` as `0`, in every text setting (a title, a
/// description, a subject, the `search`), not only in the flags. Exact, with
/// no trimming; `y`, `n`, `on`, `off` and any other text are kept as sent.
/// Recorded on Splunk Enterprise 10.6.1.1 (`tests/fixtures/splunk/README.md`).
fn coerced(sent: &str) -> Option<&'static str> {
    match sent.to_ascii_lowercase().as_str() {
        "t" | "true" | "yes" => Some("1"),
        "f" | "false" | "no" => Some("0"),
        _ => None,
    }
}

/// A Splunk boolean as text (`1`, `true`, `0`, `false`, any case), for
/// [`SavedSearch::holds`].
fn flag(text: &str) -> Option<bool> {
    match text.trim().to_ascii_lowercase().as_str() {
        "1" | "true" => Some(true),
        "0" | "false" => Some(false),
        _ => None,
    }
}

/// *query* as Splunk runs it: a query that does not start with a command
/// searches (`spl_search`).
///
/// The first command is read from the query's code, past any leading
/// ``` comment ``` (`opentide_spl::code_start`, from the lexer): `|`, or
/// `search` followed by any white space. A query that opens with a comment
/// before its `|` is left as written, with the comment in place.
pub fn spl_search(query: &str) -> String {
    let text = query.trim();
    let code = text.get(opentide_spl::code_start(text)..).unwrap_or(text);
    let first_is_search = code
        .get(..6)
        .is_some_and(|word| word.eq_ignore_ascii_case("search"))
        && code
            .get(6..)
            .is_some_and(|rest| rest.starts_with(char::is_whitespace));
    if code.starts_with('|') || first_is_search {
        return text.to_owned();
    }
    format!("search {text}")
}

/// What Splunk answers to a search or a parser check: its messages, and a
/// search's result rows and field names.
#[derive(Default, Deserialize)]
struct Body {
    /// Each message that is an object (the rest say nothing).
    #[serde(default, deserialize_with = "lenient")]
    messages: Vec<Lenient<Option<Obj<Message>>>>,
    /// Each result that is an object (the rest are no row).
    #[serde(default, deserialize_with = "lenient")]
    results: Vec<Lenient<Option<Obj<Object>>>>,
    #[serde(default, deserialize_with = "lenient")]
    fields: Vec<Lenient<Option<Obj<Field>>>>,
}

/// One of a [`Body`]'s messages: its kind and its text, as the JSON they are.
#[derive(Default, Deserialize)]
struct Message {
    #[serde(default, rename = "type")]
    kind: Member,
    #[serde(default)]
    text: Member,
}

/// One of a [`Body`]'s fields: its name, when it is text.
#[derive(Default, Deserialize)]
struct Field {
    #[serde(default, deserialize_with = "lenient")]
    name: Option<String>,
}

/// The body read as a [`Body`]; a body that is not JSON is one `ERROR`
/// message holding its text, an empty one nothing.
fn parse(body: &[u8]) -> Body {
    let text = String::from_utf8_lossy(body);
    if text.is_empty() {
        return Body::default();
    }
    crate::reply::read::<Body>(text.as_bytes()).unwrap_or_else(|| Body {
        messages: vec![Lenient(Some(Obj(Message {
            kind: Member::Present(Json::Str("ERROR".into())),
            text: Member::Present(Json::Str(text.into_owned())),
        })))],
        ..Body::default()
    })
}

impl Body {
    /// The messages that are objects.
    fn messages(&self) -> impl Iterator<Item = &Message> {
        self.messages
            .iter()
            .filter_map(|message| message.0.as_ref())
            .map(|Obj(message)| message)
    }
}

/// The texts of the messages of the *kinds*, joined by `; `.
fn messages(body: &Body, kinds: &[&str]) -> String {
    body.messages()
        .filter(|message| {
            let kind = message.kind.get().map(Json::to_text).unwrap_or_default();
            kinds.contains(&kind.to_uppercase().as_str())
        })
        .map(|message| message.text.get().map(Json::to_text).unwrap_or_default())
        .filter(|text| !text.is_empty())
        .collect::<Vec<_>>()
        .join("; ")
}

/// A form of *pairs*, a list as one field per item and any other value as
/// its text ([`Json::to_text`]).
fn form(pairs: &[(String, Json)]) -> String {
    let mut form = url::form_urlencoded::Serializer::new(String::new());
    for (key, value) in pairs {
        match value {
            Json::Array(items) => {
                for item in items {
                    form.append_pair(key, &Json::to_text(item));
                }
            }
            other => {
                form.append_pair(key, &Json::to_text(other));
            }
        }
    }
    form.finish()
}

/// The Splunk connector. A tenant's search endpoints (v1 or v2) are read
/// from `server/info` once per tenant and kind of client (one for searches,
/// one for the parser), and the user the token signs in as, once per tenant
/// and only when a rename's cleanup needs it.
#[derive(Debug, Default)]
pub struct Splunk {
    v2: Mutex<BTreeMap<(TenantLabel, &'static str), bool>>,
    /// The user each tenant's token authenticates as (`None`: the lookup
    /// failed, and only `nobody`'s copies are opentide's).
    user: Mutex<BTreeMap<TenantLabel, Option<String>>>,
    /// What each tenant's `alert_actions` stanza of an action answers, read
    /// once per tenant per run (`None`: the read failed, so the parameters of
    /// the action stay the tenant's).
    #[expect(clippy::type_complexity, reason = "a cache keyed by tenant and action")]
    actions: Mutex<BTreeMap<(TenantLabel, String), Option<Vec<(String, String)>>>>,
    /// The read-only backtester (`Platform::backtester`).
    backtest: crate::backtest::splunk::SplunkBacktest,
}

impl Splunk {
    /// A connector that has read no tenant's version yet.
    pub fn new() -> Self {
        Self::default()
    }

    /// `https://<url>:<port>`.
    pub(crate) fn authority(cx: TenantContext<'_>) -> Result<String, ConnectorError> {
        let host = cx.tenant.secret("url")?.expose().trim().to_owned();
        let port = match cx.tenant.setup.get("port") {
            Some(_) => cx.tenant.secret("port")?.expose().trim().to_owned(),
            None => DEFAULT_PORT.to_owned(),
        };
        let port: u16 = port.parse().map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: cx.tenant.label.tenant.clone(),
            message: format!("port must be a number, got {port:?}"),
        })?;
        Ok(format!("https://{host}:{port}"))
    }

    /// The tenant's address, app and token, resolved: what a deploy's open
    /// and a connectivity probe both start with.
    fn resolve(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        Self::authority(cx)?;
        Self::namespace(cx)?;
        cx.tenant.secret("token").map(|_| ())
    }

    /// One read of `/services/server/info` (`opentide doctor --live`): the
    /// token is what the instance checks, nothing is written. An HTML page in
    /// place of the API is the gateway's or proxy's error, as for any call.
    async fn probe_info(cx: TenantContext<'_>) -> Result<(), ConnectorError> {
        let reply = Self::send(
            cx,
            crate::transport::Method::GET,
            "/services/server/info",
            None,
        )
        .await?;
        probe_verdict(
            PLATFORM,
            &cx.tenant.label.tenant,
            "reading server/info",
            reply.answer.status,
        )
    }

    /// The tenant's app (`search` when it names none).
    fn app(cx: TenantContext<'_>) -> Result<String, ConnectorError> {
        Ok(match cx.tenant.setup.get("app") {
            Some(_) => cx.tenant.secret("app")?.expose().to_owned(),
            None => "search".to_owned(),
        })
    }

    /// The app's namespace (`/servicesNS/nobody/<app>/`).
    pub(crate) fn namespace(cx: TenantContext<'_>) -> Result<String, ConnectorError> {
        Ok(format!(
            "/servicesNS/nobody/{}/",
            seg(&cx.tenant.label, &Self::app(cx)?)?
        ))
    }

    /// One request: the answer, or the error an HTML page in its place is.
    async fn send(
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        path: &str,
        body: Option<String>,
    ) -> Result<Reply, ConnectorError> {
        let (builder, url) = Self::request(cx, method, path, body)?;
        let answer = crate::answer::exchange(cx, builder).await?;
        if looks_like_html(&answer) {
            return Err(html_answer(cx, &url, &answer));
        }
        Ok(Reply { answer })
    }

    /// The request *method* on *path*, signed with the tenant's token, *body*
    /// as a form; and its URL.
    fn request(
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        path: &str,
        body: Option<String>,
    ) -> Result<(crate::transport::RequestBuilder, String), ConnectorError> {
        let token = cx.tenant.secret("token")?.expose();
        let authorization = if token.starts_with("Splunk ") {
            token.to_owned()
        } else {
            format!("Splunk {token}")
        };
        let url = format!("{}{path}", Self::authority(cx)?);
        let mut builder = cx
            .http
            .request(method, &url)
            .secret_header("Authorization", authorization);
        if let Some(body) = body {
            builder = builder
                .header("Content-Type", "application/x-www-form-urlencoded")
                .body(body);
        }
        if path.ends_with(PARSER_V2) {
            // The parser only reads the query: a 408, a 429 or a gateway's
            // 502, 503 or 504 is sent again (`crate::retry`, #3425).
            builder = builder.idempotent();
        }
        Ok((builder, url))
    }

    /// Whether the tenant's search endpoints are v2 (`not disable_v2_api`):
    /// `server/info` read twice, for the instance type and the version.
    async fn search_v2(
        &self,
        cx: TenantContext<'_>,
        kind: &'static str,
    ) -> Result<bool, ConnectorError> {
        let key = (cx.tenant.label.clone(), kind);
        if let Some(v2) = self
            .v2
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&key)
        {
            return Ok(*v2);
        }
        let info = |reply: &Reply| -> Result<Entry, ConnectorError> {
            if reply.failed() {
                return Err(reply.refusal(
                    &cx.tenant.label.tenant,
                    format!(
                        "Splunk did not answer server/info on {} (HTTP {})",
                        cx.tenant.label.tenant, reply.answer.status
                    ),
                    Some(reply.http_error()),
                ));
            }
            Ok(entries(&reply.answer.body)
                .into_iter()
                .next()
                .unwrap_or_default())
        };
        let first = Self::send(
            cx,
            crate::transport::Method::GET,
            "/services/server/info",
            None,
        )
        .await?;
        let instance = info(&first)?.key("instance_type").unwrap_or_default();
        let second = Self::send(
            cx,
            crate::transport::Method::GET,
            "/services/server/info",
            None,
        )
        .await?;
        let version = info(&second)?.key("version").unwrap_or_default();
        let parsed: Option<Vec<u64>> = version.split('.').map(|part| part.parse().ok()).collect();
        let Some(parsed) = parsed else {
            return Err(ConnectorError::refused(
                PLATFORM,
                &cx.tenant.label.tenant,
                Some(second.answer.status),
                format!(
                    "Splunk on {} answered server/info with the version {version:?}",
                    cx.tenant.label.tenant
                ),
                None,
            ));
        };
        let floor: &[u64] = if instance.to_lowercase() == "cloud" {
            &[9, 0, 2209]
        } else {
            &[9, 0, 2]
        };
        let v2 = parsed.as_slice() >= floor;
        self.v2
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key, v2);
        Ok(v2)
    }

    /// The saved search *name*, or `None` when the tenant answers 404 or no
    /// entry.
    pub async fn saved_search(
        &self,
        cx: TenantContext<'_>,
        name: &str,
    ) -> Result<Option<SavedSearch>, ConnectorError> {
        let path = format!(
            "{}saved/searches/{}",
            Self::namespace(cx)?,
            entity_name(name)
        );
        let reply = Self::send(cx, crate::transport::Method::GET, &path, None).await?;
        // Not there yet: the normal path to creating it, no failure. Only
        // Splunk's own "no such saved search" is that: any other `404` (a
        // wrong app, a wrong path) is the route's, and fails.
        if reply.object_missing() {
            tracing::debug!(status = reply.answer.status, "{}", reply.http_error());
            return Ok(None);
        }
        reply.log_failure();
        if reply.failed() {
            return Err(refused_call(cx, &reply));
        }
        let found = entries(&reply.answer.body);
        if found.len() > 1 {
            return Err(ConnectorError::refused(
                PLATFORM,
                &cx.tenant.label.tenant,
                Some(reply.answer.status),
                format!("Found multiple entities named {name:?}; please specify a namespace."),
                None,
            ));
        }
        Ok(found.first().and_then(SavedSearch::from_entry))
    }

    /// Creates the saved search *name* running *search*
    /// (`saved_searches.create`).
    pub async fn create_saved_search(
        &self,
        cx: TenantContext<'_>,
        name: &str,
        search: &str,
    ) -> Result<SavedSearch, ConnectorError> {
        self.create_noting(cx, (name, search, None), &mut false)
            .await
    }

    /// [`Splunk::create_saved_search`], *wrote* set once Splunk accepted the
    /// create, whatever its answer then says. The *description* goes with the
    /// create, so that a saved search whose update then fails carries its
    /// rule's marker, and the next deploy knows it (#4653).
    async fn create_noting(
        &self,
        cx: TenantContext<'_>,
        (name, search, description): (&str, &str, Option<&str>),
        wrote: &mut bool,
    ) -> Result<SavedSearch, ConnectorError> {
        let path = format!("{}saved/searches/", Self::namespace(cx)?);
        let body = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([("name", name), ("search", search)])
            .extend_pairs(description.map(|text| ("description", text)))
            .finish();
        let reply = Self::send(cx, crate::transport::Method::POST, &path, Some(body)).await?;
        reply.log_failure();
        if reply.failed() {
            return Err(refused_call(cx, &reply));
        }
        *wrote = true;
        match entries(&reply.answer.body)
            .first()
            .and_then(SavedSearch::from_entry)
        {
            Some(created) => Ok(created),
            None => self.saved_search(cx, name).await?.ok_or_else(|| {
                ConnectorError::refused(
                    PLATFORM,
                    &cx.tenant.label.tenant,
                    Some(reply.answer.status),
                    format!("Splunk created no saved search named {name:?}"),
                    None,
                )
            }),
        }
    }

    /// Sets *settings* on *saved*: its `search` first
    /// (the one given, else the one the tenant answered), then the others in
    /// order.
    pub async fn update_saved_search(
        &self,
        cx: TenantContext<'_>,
        saved: &SavedSearch,
        settings: &Object,
    ) -> Result<(), ConnectorError> {
        let search = settings
            .get("search")
            .cloned()
            .or_else(|| saved.search.clone().map(Json::Str))
            .unwrap_or(Json::Null);
        let mut pairs = vec![("search".to_owned(), search)];
        pairs.extend(
            settings
                .iter()
                .filter(|(key, _)| key.as_str() != "search")
                .map(|(key, value)| (key.clone(), value.clone())),
        );
        // The path is percent-decoded (`entity_path`): the name after
        // `saved/searches/` is one segment whatever it holds, a `/` included.
        let path = match saved.path.strip_prefix(SAVED_SEARCHES) {
            Some(name) => format!("{SAVED_SEARCHES}{}", seg(&cx.tenant.label, name)?),
            None => saved
                .path
                .split('/')
                .map(|segment| seg(&cx.tenant.label, segment).map(|segment| segment.to_string()))
                .collect::<Result<Vec<_>, _>>()?
                .join("/"),
        };
        let path = format!("{}{path}", Self::namespace(cx)?);
        let reply = Self::send(
            cx,
            crate::transport::Method::POST,
            &path,
            Some(form(&pairs)),
        )
        .await?;
        reply.log_failure();
        if reply.failed() {
            return Err(refused_call(cx, &reply));
        }
        Ok(())
    }

    /// `GET alerts/alert_actions/<name>`: the values the saved searches of the
    /// tenant's app inherit for the action *name*, by their setting under the
    /// stanza (`subject`, `param.rule_title`); `None` when the tenant does not
    /// answer (no such action, a refusal, no entry). Read once per tenant per
    /// run.
    async fn action_defaults(
        &self,
        cx: TenantContext<'_>,
        name: &str,
    ) -> Option<Vec<(String, String)>> {
        let key = (cx.tenant.label.clone(), name.to_owned());
        if let Some(known) = self
            .actions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&key)
        {
            return known.clone();
        }
        let read = async {
            let path = format!(
                "{}alerts/alert_actions/{}",
                Self::namespace(cx).ok()?,
                entity_name(name)
            );
            let reply = Self::send(cx, crate::transport::Method::GET, &path, None)
                .await
                .ok()?;
            if reply.failed() {
                return None;
            }
            entries(&reply.answer.body)
                .first()
                .map(|entry| entry.keys.clone())
        }
        .await;
        self.actions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key, read.clone());
        read
    }

    /// What the actions the request *settings* turns on inherit, for the
    /// parameters the compile emits ([`EMITTED_PARAMETERS`]): an action the
    /// tenant does not answer for adds nothing, so its parameters stay the
    /// tenant's.
    pub async fn inherited_for(&self, cx: TenantContext<'_>, settings: &Object) -> Inherited {
        let mut inherited = Inherited::new();
        for (name, keys) in EMITTED_PARAMETERS {
            if !action_requested(settings, name) {
                continue;
            }
            let Some(defaults) = self.action_defaults(cx, name).await else {
                continue;
            };
            for (key, value) in defaults {
                if keys.contains(&key.as_str()) {
                    inherited.insert(format!("action.{name}.{key}"), value);
                }
            }
        }
        inherited
    }

    /// The user the tenant's token authenticates as
    /// (`authentication/current-context`, `entry[0].content.username`): one
    /// read-only request per tenant, kept for the run. Splunk records this
    /// user, not the `nobody` of the namespace opentide writes through, as
    /// the owner of a saved search it creates (#1727). `None` when the
    /// lookup fails, which is logged: the cleanup then keeps to `nobody`'s.
    async fn current_user(&self, cx: TenantContext<'_>) -> Option<String> {
        if let Some(known) = self
            .user
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&cx.tenant.label)
        {
            return known.clone();
        }
        let found = match Self::send(
            cx,
            crate::transport::Method::GET,
            "/services/authentication/current-context?output_mode=json",
            None,
        )
        .await
        {
            Ok(reply) if !reply.failed() => {
                serde_json::from_slice::<serde_json::Value>(&reply.answer.body)
                    .ok()
                    .and_then(|body| {
                        body.pointer("/entry/0/content/username")
                            .and_then(serde_json::Value::as_str)
                            .map(str::trim)
                            .filter(|user| !user.is_empty())
                            .map(str::to_owned)
                    })
                    .ok_or_else(|| "its answer names no user".to_owned())
            }
            Ok(reply) => Err(format!("HTTP {}", reply.answer.status)),
            Err(error) => Err(error.to_string()),
        };
        if let Err(why) = &found {
            tracing::warn!(
                tenant = %cx.tenant.label.tenant,
                "could not read the user Splunk signs the token in as ({why}); \
                 a renamed rule's old saved searches are deleted only where `nobody` owns them"
            );
        }
        let found = found.ok();
        self.user
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(cx.tenant.label.clone(), found.clone());
        found
    }

    /// The saved searches of the tenant's app, but *keep*, whose
    /// description names the rule *uuid* on its last line
    /// ([`opentide_compile::splunk::described`]): the ones an earlier name of
    /// the rule left (#1657). One listing, narrowed by Splunk's `search`
    /// filter to the UUID, then to the exact marker, the app and the owner:
    /// `nobody`, or the user the token signs in as, which Splunk records as
    /// the owner of what opentide creates through `/servicesNS/nobody/`
    /// (#1727). That user is read, once per tenant, only when the listing
    /// holds a marked copy owned by someone else; a copy of a third owner is
    /// an analyst's and is kept. Keyed by the rule's own UUID, so another
    /// rule's saved search is never among them, whatever its name.
    pub async fn other_saved_searches(
        &self,
        cx: TenantContext<'_>,
        uuid: &str,
        keep: &str,
    ) -> Result<Vec<String>, ConnectorError> {
        let query = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([("search", uuid), ("count", "0")])
            .finish();
        let path = format!("{}saved/searches?{query}", Self::namespace(cx)?);
        let reply = Self::send(cx, crate::transport::Method::GET, &path, None).await?;
        reply.log_failure();
        if reply.failed() {
            return Err(refused_call(cx, &reply));
        }
        let app = Self::app(cx)?;
        // (name, owner) of the marked copies of this app under another name.
        let copies: Vec<(String, Option<String>)> = entries(&reply.answer.body)
            .iter()
            .filter(|entry| {
                entry.key("description").is_some_and(|description| {
                    opentide_compile::splunk::marked_rule(&description) == Some(uuid)
                })
            })
            .filter(|entry| entry.key("app").is_none_or(|found| found == app))
            .filter_map(|entry| {
                let saved = SavedSearch::from_entry(entry)?;
                let name = saved.path.strip_prefix(SAVED_SEARCHES)?.to_owned();
                Some((name, entry.key("owner")))
            })
            .filter(|(name, _)| name != keep)
            .collect();
        let owned_by_nobody =
            |owner: &Option<String>| owner.as_deref().is_none_or(|o| o == "nobody");
        let user = if copies.iter().all(|(_, owner)| owned_by_nobody(owner)) {
            None
        } else {
            self.current_user(cx).await
        };
        Ok(copies
            .into_iter()
            .filter(|(_, owner)| {
                owned_by_nobody(owner)
                    || owner.as_deref().is_some_and(|o| user.as_deref() == Some(o))
            })
            .map(|(name, _)| name)
            .collect())
    }

    /// The `DELETE` of the saved search *permit* is for.
    async fn send_delete(
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Reply, ConnectorError> {
        let name = entity_name(&permit.spend());
        let path = format!("{}{SAVED_SEARCHES}{name}", Self::namespace(cx)?);
        Self::send(cx, crate::transport::Method::DELETE, &path, None).await
    }

    /// Deletes the saved search *permit* is for (`saved_searches.delete`).
    pub async fn delete_saved_search(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<(), ConnectorError> {
        let reply = Self::send_delete(cx, permit).await?;
        // Gone between the read and the delete: nothing left to delete.
        if reply.object_missing() {
            return Ok(());
        }
        reply.log_failure();
        if reply.failed() {
            return Err(refused_call(cx, &reply));
        }
        Ok(())
    }

    /// Deletes the saved search the delete *request* of the rule *uuid*
    /// names, unless it is not the rule's ([`left_by_delete`]) or has no
    /// permit: what became of it, and what the run says of it.
    async fn delete_named(
        &self,
        cx: TenantContext<'_>,
        request: &DeployRequest,
        uuid: Option<&str>,
    ) -> Result<(Named, Option<DeployWarning>), ConnectorError> {
        let name = &request.rule_id;
        let Some(found) = self.saved_search(cx, name).await? else {
            return Ok((Named::NotDeleted, None));
        };
        let left = uuid.and_then(|uuid| left_by_delete(cx, &found, (name, uuid)));
        if left.is_some() {
            return Ok((Named::NotDeleted, left));
        }
        // Its marker is the rule's, but for a caller that names no rule.
        let identity = uuid.map_or(Identity::NameOnly, |_| Identity::Proven);
        let permit = match request.cleared().permit(name, identity) {
            Ok(permit) => permit,
            Err(why) => {
                let what = format!("nothing was sent: saved search {name:?}");
                let kept = kept_undeleted(&what, &cx.tenant.label.tenant, why);
                return Ok((Named::Kept, Some(kept)));
            }
        };
        self.delete_saved_search(cx, permit).await?;
        // Said, not raised: the run's warnings are for what to check.
        let deleted = DeployWarning::new("splunk_alert_deleted", name.clone()).unraised();
        Ok((Named::Deleted, Some(deleted)))
    }

    /// Deletes the saved searches an earlier name of the rule *uuid* left,
    /// once *request* wrote or deleted the one under its name now, each said
    /// in *warnings*: the events of those left on purpose
    /// ([`SAVED_SEARCH_KEPT`]), as the request's cleanup says
    /// ([`left_by_cleanup`]) or for want of a permit.
    async fn clean_up(
        &self,
        cx: TenantContext<'_>,
        request: &DeployRequest,
        uuid: &str,
        warnings: &mut Vec<DeployWarning>,
    ) -> Result<Vec<DeployEvent>, DeployError> {
        let done = Done {
            name: &request.rule_id,
            deleted: request.operation == Operation::Delete,
        };
        let failed = |old: Option<&str>, error: &ConnectorError, warnings: &mut Vec<_>| {
            done.cleanup_failed(old, error, request.operation, std::mem::take(warnings))
        };
        let others = match self.other_saved_searches(cx, uuid, done.name).await {
            Ok(others) => others,
            Err(error) => return Err(failed(None, &error, warnings)),
        };
        let clearance = request.cleared();
        let mut kept = Vec::new();
        for old in others {
            // Found by the rule's marker.
            let permit = match left_by_cleanup(cx, &request.rename_cleanup, uuid, &old) {
                Some(left) => Err(left),
                None => clearance.permit(&old, Identity::Proven).map_err(|why| {
                    let what = format!("saved search {old:?}, an earlier name of rule {uuid},");
                    kept_undeleted(&what, &cx.tenant.label.tenant, why)
                }),
            };
            let permit = match permit {
                Ok(permit) => permit,
                Err(left) => {
                    warnings.push(left);
                    kept.push(DeployEvent::new(SAVED_SEARCH_KEPT).with_field("name", old));
                    continue;
                }
            };
            if let Err(error) = self.delete_saved_search(cx, permit).await {
                return Err(failed(Some(&old), &error, warnings));
            }
            // Said, not raised: what the run did, not what to check.
            warnings.push(DeployWarning::new(RENAMED_DELETED, old).unraised());
        }
        Ok(kept)
    }

    /// [`Deployer::deploy`]: the saved search `request` names written, or
    /// deleted, and a renamed rule's old saved searches deleted.
    async fn deploy_saved_search(
        &self,
        cx: TenantContext<'_>,
        request: &DeployRequest,
    ) -> Result<DeployOutcome, DeployError> {
        let settings = match serde_json::from_slice::<Json>(&request.body) {
            Ok(Json::Object(settings)) => settings,
            Ok(_) | Err(_) if request.operation == Operation::Delete => Object::new(),
            _ => {
                return Err(ConnectorError::Setup {
                    platform: PLATFORM.into(),
                    tenant: cx.tenant.label.tenant.clone(),
                    message: "the compiled saved search is not a JSON object".into(),
                }
                .into());
            }
        };
        let uuid = rule_of(&settings);
        let name = &request.rule_id;
        let mut warnings = Vec::new();
        let mut unchanged = false;
        // A delete of a saved search the tenant does not hold deleted
        // nothing ([`RULE_GONE`]); any other failure (a refused credential,
        // a server error, a route that is not found) fails the rule.
        let mut gone = false;
        if request.operation == Operation::Delete {
            let (named, warning) = self.delete_named(cx, request, uuid.as_deref()).await?;
            gone = named == Named::NotDeleted;
            warnings.extend(warning);
            if named == Named::Kept {
                let event = DeployEvent::new(crate::connector::RULE_KEPT);
                return Ok(DeployOutcome::new(None, request.operation)
                    .with_warnings(warnings)
                    .with_events(vec![event.with_field("name", name.as_str())]));
            }
        } else {
            // The tenant already having it as sent (`Some(false)`) is
            // unchanged; the rename cleanup below runs all the same, so an
            // old copy a failed delete left is found on the next deploy.
            // The check reads the dry run's body, where a `current` schedule's
            // minute is a `<send-time:minute>` placeholder: the minute the
            // send writes is not the repository's (#3606).
            let template = request
                .dry_body
                .as_deref()
                .and_then(|body| serde_json::from_slice::<Json>(body).ok())
                .and_then(|body| match body {
                    Json::Object(template) => Some(template),
                    _ => None,
                });
            let mut wrote = false;
            let body = (&settings, template.as_ref());
            let found = self.saved_search(cx, name).await?;
            // One that carries another rule's marker is replaced: that rule
            // left the name, or was deleted, in the same push.
            if let (Some(uuid), Some(held)) = (&uuid, &found)
                && owner_of(held).is_none()
            {
                return Err(name_taken(cx, name, uuid));
            }
            let applied = self
                .write_saved_search(cx, (name, found), body, false, &mut wrote)
                .await
                .map_err(|error| {
                    let written = wrote.then(|| name.clone());
                    DeployError::from(error)
                        .with_partial(DeployOutcome::new(written, request.operation))
                })?;
            unchanged = applied == Some(false);
        }
        // The saved searches an earlier name of the rule left (a rename,
        // or ` - Rule` added or dropped), found by the rule's UUID on the
        // last line of their description, are deleted once the rule is
        // written under its name now, or retired (#1657). A request whose
        // body names no rule (an SDK's bare delete) looks for none.
        let kept = match uuid {
            Some(uuid) => self.clean_up(cx, request, &uuid, &mut warnings).await?,
            None => Vec::new(),
        };
        let remote_id = (request.operation != Operation::Delete).then(|| name.clone());
        let mut done = DeployOutcome::new(remote_id, request.operation).with_warnings(warnings);
        if unchanged {
            done = done.with_events(vec![
                DeployEvent::new(RULE_UNCHANGED).with_field("name", name.as_str()),
            ]);
        } else if gone
            && !done
                .warnings
                .iter()
                .any(|warning| warning.code == RENAMED_DELETED)
        {
            // Nothing was deleted, a renamed copy included.
            done = done.with_events(vec![
                DeployEvent::new(crate::connector::RULE_GONE).with_field("name", name.as_str()),
            ]);
        }
        done.events.extend(kept);
        Ok(done)
    }

    /// Writes the saved search *name* with *settings*: its settings, actions
    /// and `search`, as the
    /// deployer compiles them. Looked up first; created when missing; with
    /// *deletion*, deleted instead (nothing when it is already gone). The
    /// settings Splunk takes only once the others are set
    /// ([`SECOND_STAGE`]) go in a second update. `Some(true)` when the saved
    /// search was written, `Some(false)` when the tenant already had it with
    /// these settings ([`SavedSearch::holds`]), so nothing was written
    /// (#1711), `None` when it was deleted or already absent.
    pub async fn apply_saved_search(
        &self,
        cx: TenantContext<'_>,
        name: &str,
        settings: &Object,
        deletion: bool,
    ) -> Result<Option<bool>, ConnectorError> {
        self.apply_saved_search_checked(cx, name, settings, None, deletion)
            .await
    }

    /// [`Splunk::apply_saved_search`], where *template* (the dry run's body
    /// for *settings*, with `<send-time:…>` where the send writes a value of
    /// its own) is what [`SavedSearch::unchanged`] checks instead of
    /// *settings*: the same check drift calls. `None` checks *settings*.
    pub async fn apply_saved_search_checked(
        &self,
        cx: TenantContext<'_>,
        name: &str,
        settings: &Object,
        template: Option<&Object>,
        deletion: bool,
    ) -> Result<Option<bool>, ConnectorError> {
        let mut wrote = false;
        let found = self.saved_search(cx, name).await?;
        self.write_saved_search(
            cx,
            (name, found),
            (settings, template),
            deletion,
            &mut wrote,
        )
        .await
    }

    /// [`Splunk::apply_saved_search_checked`] of the settings and template of
    /// *body*. A saved search is written in several requests: *wrote* is set
    /// once one of them did, so a caller that sees a later one fail knows the
    /// tenant holds the search all the same (#4646).
    async fn write_saved_search(
        &self,
        cx: TenantContext<'_>,
        (name, found): (&str, Option<SavedSearch>),
        (settings, template): (&Object, Option<&Object>),
        deletion: bool,
        wrote: &mut bool,
    ) -> Result<Option<bool>, ConnectorError> {
        let query = settings
            .get("search")
            .map(Json::to_text)
            .unwrap_or_default();
        let saved = match found {
            Some(saved) => saved,
            None if deletion => return Ok(None),
            None => {
                let description = (settings.get("description").map(Json::to_text))
                    .filter(|text| opentide_compile::splunk::marked_rule(text).is_some());
                self.create_noting(cx, (name, &query, description.as_deref()), wrote)
                    .await?
            }
        };
        if deletion {
            // Only `apply_saved_search` asks it, for its caller, by a name.
            let permit = Clearance::by_caller().permit(name, Identity::NameOnly);
            let tenant = &cx.tenant.label.tenant;
            let permit = permit.map_err(|why| {
                let what = format!("saved search {name:?}");
                let message = refused_delete(&what, tenant, why);
                ConnectorError::refused(PLATFORM, tenant, None, message, None)
            })?;
            self.delete_saved_search(cx, permit).await?;
            return Ok(None);
        }
        // The body checked is the body sent: `wanted` (RFC 0024 §11.2).
        let inherited = self.inherited_for(cx, template.unwrap_or(settings)).await;
        if saved.unchanged_with(template.unwrap_or(settings), &inherited) {
            // One just created may hold every setting already: it is new all
            // the same.
            return Ok(Some(*wrote));
        }
        let (first, second) = saved.stages_with(settings, &inherited);
        self.update_saved_search(cx, &saved, &first).await?;
        *wrote = true;
        if !second.is_empty() {
            self.update_saved_search(cx, &saved, &second).await?;
        }
        Ok(Some(true))
    }

    /// Runs *request* as a one-shot search: epoch
    /// seconds for the window, one row more than the limit, JSON rows.
    pub async fn run(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<QueryOutcome, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let sent = spl_search(&request.text);
        let v2 = self.search_v2(cx, "search").await?;
        let path = format!(
            "{}{}",
            Self::namespace(cx)?,
            if v2 {
                "search/v2/jobs/"
            } else {
                "search/jobs/"
            }
        );
        let earliest = epoch(request.window.start);
        let latest = epoch(request.window.end);
        let count = request.limit.saturating_add(1).to_string();
        let body = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([
                ("search", sent.as_str()),
                ("exec_mode", "oneshot"),
                ("earliest_time", earliest.as_str()),
                ("latest_time", latest.as_str()),
                ("count", count.as_str()),
                ("output_mode", "json"),
                ("segmentation", "none"),
            ])
            .finish();
        let reply = Self::send(cx, crate::transport::Method::POST, &path, Some(body)).await?;
        if reply.failed() {
            let detail = reply.search_refusal();
            return Err(reply.refusal(
                &tenant,
                format!(
                    "Splunk refused the search on {tenant} (HTTP {})",
                    reply.answer.status
                ),
                Some(detail),
            ));
        }
        let body = parse(&reply.answer.body);
        let errors = reply.search_errors(&body);
        if !errors.is_empty() {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                Some(reply.answer.status),
                format!("Splunk refused the search on {tenant}"),
                Some(errors),
            ));
        }
        let (rows, names) = results(&body);
        let columns = if names.is_empty() {
            columns_of(&rows)
        } else {
            names.into_iter().map(QueryColumn::named).collect()
        };
        let answered = crate::completeness::listing(
            &reply.answer.body,
            "/results",
            serde_json::Value::is_object,
        )
        .ok_or_else(|| crate::completeness::unanswered(PLATFORM, &tenant, "Splunk"))?;
        let said = answered
            .get("messages")
            .and_then(|said| serde_json::from_value::<Json>(said.clone()).ok());
        let warning = messages(&body, &["WARN"]);
        let mut warnings = Vec::new();
        if !warning.is_empty() {
            warnings.push(warning);
        }
        let completeness = crate::completeness::splunk(said.as_ref()).warn(&mut warnings);
        let truncated = rows.len() > request.limit;
        Ok(QueryOutcome {
            columns,
            rows: rows.into_iter().take(request.limit).collect(),
            truncated,
            completeness,
            warnings,
            vendor_query_id: None,
            sent: (sent != request.text.trim()).then_some(sent),
            language: Some("spl".into()),
        })
    }

    /// Splunk's `search/parser`: the query is
    /// parsed with its macros and lookups, no search job runs. A refusal is
    /// [`ConnectorError::Refused`]; the gateway's 307 `Network Error` passes
    /// with [`PARSER_TIMEOUT_WARNING`].
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
    ) -> Result<LiveCheck, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let mut query = request.text.trim().to_owned();
        if !query.starts_with("| ") {
            query = format!("| search {query}");
        }
        let query = query.trim();
        let v2 = self.search_v2(cx, "parser").await?;
        let form = url::form_urlencoded::Serializer::new(String::new())
            .extend_pairs([
                ("q", query),
                ("enable_lookups", "True"),
                ("output_mode", "json"),
                ("reload_macros", "True"),
            ])
            .finish();
        let namespace = Self::namespace(cx)?;
        let reply = if v2 {
            let path = format!("{namespace}{PARSER_V2}");
            Self::send(cx, crate::transport::Method::POST, &path, Some(form)).await?
        } else {
            let path = format!("{namespace}search/parser?{form}");
            Self::send(cx, crate::transport::Method::GET, &path, None).await?
        };
        if reply.failed() {
            return reply.check_failure(&tenant);
        }
        // The parser answers the `commands` it read: any other 2xx did not
        // parse the query, so it is not valid (#4683).
        if crate::completeness::listing(&reply.answer.body, "/commands", |_| true).is_none() {
            return Err(crate::completeness::unanswered(PLATFORM, &tenant, "Splunk"));
        }
        Ok(LiveCheck::default())
    }
}

/// A search's result rows (the entries of `results` that are objects), and the
/// names of its `fields` (the text of each one's `name`).
fn results(body: &Body) -> (Vec<Row>, Vec<String>) {
    let rows = body
        .results
        .iter()
        .filter_map(|row| row.0.as_ref())
        .map(|Obj(row)| row.clone())
        .collect();
    let names = body
        .fields
        .iter()
        .filter_map(|field| field.0.as_ref())
        .filter_map(|Obj(field)| field.name.clone())
        .collect();
    (rows, names)
}

/// Every message's text, whatever its type, joined by `; ` (the parser's
/// refusal).
fn all_messages(body: &Body) -> String {
    body.messages()
        .map(|message| message.text.get().map(Json::to_text).unwrap_or_default())
        .filter(|text| !text.is_empty())
        .collect::<Vec<_>>()
        .join("; ")
}

/// *at* in epoch seconds with three decimals.
fn epoch(at: jiff::Timestamp) -> String {
    #[expect(
        clippy::cast_precision_loss,
        reason = "an epoch in seconds takes about 31 of an f64's 53 bits, which leaves well under a microsecond for the three decimals"
    )]
    let seconds = at.as_second() as f64 + f64::from(at.subsec_nanosecond()) / 1e9;
    format!("{seconds:.3}")
}

/// A saved search call the tenant refused: a 401 refuses the token, so the
/// tenant ([`ConnectorError::Authentication`], #1701); any other status the
/// rule.
fn refused_call(cx: TenantContext<'_>, reply: &Reply) -> ConnectorError {
    call_refusal(&cx.tenant.label.tenant, reply)
}

/// [`refused_call`] on *tenant*.
fn call_refusal(tenant: &str, reply: &Reply) -> ConnectorError {
    if reply.answer.status == 401 {
        return ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(reply.answer.status),
            reply.http_error(),
        );
    }
    ConnectorError::refused(
        PLATFORM,
        tenant,
        Some(reply.answer.status),
        reply.http_error(),
        None,
    )
}

/// An HTML page, which the REST API never sends: a
/// body labelled XML, JSON or text is trusted whatever it starts with.
fn looks_like_html(answer: &Answer) -> bool {
    let kind = answer
        .content_type
        .as_deref()
        .unwrap_or_default()
        .split(';')
        .next()
        .unwrap_or_default()
        .trim()
        .to_ascii_lowercase();
    if kind == "text/html" {
        return true;
    }
    if !kind.is_empty() {
        return false;
    }
    let trimmed = answer.body.trim_ascii_start();
    let head = trimmed[..trimmed.len().min(15)].to_ascii_lowercase();
    head.starts_with(b"<!doctype html") || head.starts_with(b"<html")
}

/// The error an HTML page answering *url* is: a gateway's
/// ([`ConnectorError::Gateway`]: one query timed out), else a proxy's or a
/// wrong port's ([`ConnectorError::Unreachable`]).
fn html_answer(cx: TenantContext<'_>, url: &str, answer: &Answer) -> ConnectorError {
    let parsed = url::Url::parse(url).ok();
    let origin = parsed
        .as_ref()
        .map(crate::error::origin)
        .unwrap_or_default();
    let page = page_title(answer.text().as_bytes())
        .map(|title| format!(" (page title: {title:?})"))
        .unwrap_or_default();
    let answered = format!(
        "Splunk at {origin} answered with an HTML page (HTTP {}), not its REST API{page}",
        answer.status
    );
    let proxy = parsed.as_ref().and_then(|url| cx.http.route(url));
    if let Some(gateway) = gateway_answer(answer.status, Some(answer.elapsed)) {
        let through = proxy
            .as_ref()
            .map(|proxy| format!(" The request went through the proxy {proxy}."))
            .unwrap_or_default();
        let mut characters = gateway.chars();
        let capitalised: String = characters
            .next()
            .map(|first| first.to_uppercase().chain(characters).collect())
            .unwrap_or_default();
        return ConnectorError::Gateway {
            platform: PLATFORM.into(),
            tenant: cx.tenant.label.tenant.clone(),
            message: format!(
                "{answered}. {capitalised}.{through} The request may be too slow for the \
                 gateway: make the query cheaper, or raise the gateway's timeout."
            ),
            status: answer.status,
        };
    }
    let reason = match proxy {
        Some(proxy) => {
            let host = parsed
                .as_ref()
                .and_then(|url| url.host_str().map(str::to_owned))
                .unwrap_or_default();
            format!(
                "{answered}. The request went through the proxy {proxy}, so the page is most \
                 likely the proxy's (a block or sign-in page). If this tenant is reached \
                 directly, add its host to NO_PROXY and no_proxy (NO_PROXY={host}); otherwise \
                 check the tenant's port: 8089 is the REST API, 8000 Splunk Web."
            )
        }
        None => format!(
            "{answered}. Check the tenant's url and port: the REST API listens on the \
             management port (8089 by default), while 8000 serves Splunk Web."
        ),
    };
    ConnectorError::Unreachable {
        platform: PLATFORM.into(),
        tenant: cx.tenant.label.tenant.clone(),
        address: origin,
        reason,
    }
}

/// The warning of a saved search an earlier name of its rule left, deleted
/// after the rule was written under its name now; its message is the old
/// name.
pub const RENAMED_DELETED: &str = "splunk_renamed_search_deleted";

/// The warning of a saved search an earlier name of its rule left, which a
/// pull or merge request run on a `PREVIEW`-only tenant did not delete:
/// another open change's copy, or one no record holds (splunk-1.0 1.10,
/// "Pull-request staging", #4587).
pub const RENAMED_KEPT: &str = "splunk_renamed_search_kept";

/// The event of a saved search an earlier name of its rule left that the
/// run kept on purpose ([`RENAMED_KEPT`], or `deployment_state_shard_kept`):
/// its field `name` is the saved search. The read-back of a delete holds the
/// rule to the absence of every other marked copy (#4594; deployment 1.22,
/// splunk-1.0 1.11, splunk-2.0 2.3).
pub const SAVED_SEARCH_KEPT: &str = "splunk_saved_search_kept";

/// The code of a rule written under its name whose old saved search could
/// not be looked up or deleted.
pub const RENAMED_CLEANUP_FAILED: &str = "splunk_renamed_search_not_deleted";

/// The warning of a saved search that has a deleted rule's name and is not
/// that rule's, so the delete left it.
pub const NOT_THE_RULES: &str = "splunk_saved_search_not_the_rules";

/// The code of a rule whose name a saved search no rule wrote has: a person
/// made it, so nothing is written (#4653).
pub const NAME_TAKEN: &str = "splunk_saved_search_name_taken";

/// The rule the *settings* a deploy sends name, by the marker of their
/// description.
fn rule_of(settings: &Object) -> Option<String> {
    let description = settings.get("description")?.to_text();
    opentide_compile::splunk::marked_rule(&description).map(str::to_owned)
}

/// The rule *found* is of, by the marker of its description; `None` for a
/// saved search no rule wrote.
fn owner_of(found: &SavedSearch) -> Option<&str> {
    let description = found.content.iter().find(|(key, _)| key == "description");
    description.and_then(|(_, text)| opentide_compile::splunk::marked_rule(text))
}

/// The refusal of a write of the rule *uuid* over the saved search a person
/// made under its *name* ([`NAME_TAKEN`]).
fn name_taken(cx: TenantContext<'_>, name: &str, uuid: &str) -> DeployError {
    let tenant = cx.tenant.label.tenant.trim();
    let marker = opentide_compile::splunk::RULE_MARKER;
    let message = format!(
        "Splunk already has a saved search named {name:?} on tenant {tenant:?} whose \
         description does not end with opentide's line, so a person may have made it and \
         nothing was written. Rename the rule, or rename or delete the saved search. To let the \
         rule replace it, make \"{marker}{uuid}\" the last line of its description"
    );
    DeployError::rule(DeployFailure::new(NAME_TAKEN, message))
}

/// What became of the saved search a delete names ([`Splunk::delete_named`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Named {
    /// It was deleted.
    Deleted,
    /// It is not there, or is not the rule's.
    NotDeleted,
    /// It had no permit: nothing was sent.
    Kept,
}

/// Why the delete of the rule *uuid* leaves *found*, the saved search under
/// its *name*, as the warning it is reported with; `None` when it is deleted
/// (#4709). One whose marker names another rule is that rule's, such as the
/// rule that took the name in the same push. An unmarked one is a person's
/// (#4653).
fn left_by_delete(
    cx: TenantContext<'_>,
    found: &SavedSearch,
    (name, uuid): (&str, &str),
) -> Option<DeployWarning> {
    let owner = owner_of(found);
    let why = match owner {
        Some(rule) if rule == uuid => return None,
        Some(other) => format!("is rule {other}'s"),
        None => "does not carry the rule's marker".to_owned(),
    };
    let tenant = cx.tenant.label.tenant.trim();
    let message = format!(
        "saved search {name:?} on tenant {tenant:?} {why}, so deleting rule {uuid} left it"
    );
    let left = DeployWarning::new(NOT_THE_RULES, message);
    // Another rule's needs no look; an unmarked one may be this rule's,
    // its description edited by hand.
    Some(if owner.is_some() {
        left.unraised()
    } else {
        left
    })
}

/// Why the rename cleanup of the rule *uuid* leaves its earlier name *old*
/// under *cleanup* (deployment 1.21, splunk-1.0 1.10 "Pull-request
/// staging", #4587), as the warning it is reported with; `None` when it is
/// deleted. On a tenant that accepts `RELEASE` the run deletes none: the
/// name this change alone recorded moves to the record's `duplicates`
/// (logged), any other is production's (`deployment_state_shard_kept`). On
/// a `PREVIEW`-only tenant it deletes only the names the record leaves this
/// run; any other is `splunk_renamed_search_kept`.
fn left_by_cleanup(
    cx: TenantContext<'_>,
    cleanup: &RenameCleanup,
    uuid: &str,
    old: &str,
) -> Option<DeployWarning> {
    let tenant = cx.tenant.label.tenant.trim();
    let kept = |why: &str| {
        DeployWarning::new(
            opentide_compile::state_plan::SHARD_KEPT,
            format!(
                "saved search {old:?} holds rule {uuid} under an earlier name on tenant \
                 {tenant:?}{why}, and this run cannot persist state, so it was not deleted. The \
                 production run (--strategy RELEASE on the default branch) deletes it after merge."
            ),
        )
    };
    match cleanup {
        RenameCleanup::All => None,
        RenameCleanup::Nothing { own } | RenameCleanup::NothingShared { own, .. }
            if own.as_deref() == Some(old) =>
        {
            Some(
                // Said, not raised: the staging cleanup deletes it.
                DeployWarning::new(
                    RENAMED_KEPT,
                    format!(
                        "saved search {old:?}, an earlier name of rule {uuid} that this change \
                     recorded on tenant {tenant:?}, was not deleted: it moves to the inflight \
                     id record's duplicates, which the staging cleanup deletes"
                    ),
                )
                .unraised(),
            )
        }
        RenameCleanup::Except { name, holder } => (name == old).then(|| {
            DeployWarning::new(
                RENAMED_KEPT,
                format!(
                    "saved search {old:?} on tenant {tenant:?} is the copy of rule {uuid} that \
                     {holder} staged, which is open, so it was not deleted: opentide deploy \
                     retire-staging does once no open change lists it"
                ),
            )
        }),
        RenameCleanup::Nothing { .. } => Some(kept(", which accepts RELEASE")),
        RenameCleanup::NothingShared { shared, .. } => Some(kept(&format!(" ({shared})"))),
        RenameCleanup::Only { names } if names.iter().any(|name| name == old) => None,
        RenameCleanup::Only { .. } => Some(DeployWarning::new(
            RENAMED_KEPT,
            format!(
                "saved search {old:?} holds rule {uuid} under an earlier name on tenant \
                 {tenant:?}, and this pull or merge request alone does not hold it in the \
                 inflight id record (another open change's copy, or one no record holds), so it \
                 was not deleted. Delete it by hand once no change uses it."
            ),
        )),
    }
}

/// The saved search a deploy wrote (or, with `deleted`, retired) under the
/// rule's name now, before it looked for the ones an earlier name left.
struct Done<'a> {
    name: &'a str,
    deleted: bool,
}

impl Done<'_> {
    /// The rule's failure when the saved search is written (or retired) but
    /// an old one (*old*, when known) of the same rule could not be found or
    /// deleted: the next deploy finds it again. The old ones deleted before
    /// it (*warnings*) stay in the failure's `partial`, so the caller still
    /// lists them, with the name of the saved search written.
    fn cleanup_failed(
        &self,
        old: Option<&str>,
        error: &ConnectorError,
        operation: Operation,
        warnings: Vec<DeployWarning>,
    ) -> DeployError {
        let name = self.name;
        let done = if self.deleted {
            format!("saved search {name:?} was deleted (or already absent)")
        } else {
            format!("saved search {name:?} was written")
        };
        let deleted: Vec<String> = warnings
            .iter()
            .filter(|warning| warning.code == RENAMED_DELETED)
            .map(|warning| format!("{:?}", warning.message))
            .collect();
        let before = if deleted.is_empty() {
            String::new()
        } else {
            format!(" (deleted before it: {})", deleted.join(", "))
        };
        let message = match old {
            Some(old) => format!(
                "{done}, but {old:?}, a saved search an earlier name of this rule left, \
                 could not be deleted{before}: {}",
                error.text()
            ),
            None => format!(
                "{done}, but the saved searches an earlier name of this rule left could not \
                 be looked up: {}",
                error.text()
            ),
        };
        // The saved search it wrote is on the tenant: a pull request's run
        // records it (#4646).
        let written = (!self.deleted).then(|| name.to_owned());
        DeployError::rule(DeployFailure::new(RENAMED_CLEANUP_FAILED, message))
            .with_partial(DeployOutcome::new(written, operation).with_warnings(warnings))
    }
}

impl Prober for Splunk {
    /// Resolves the tenant's address, app and token as a deploy does, then
    /// reads `GET https://<url>:<port>/services/server/info`. Splunk has no
    /// sign-in of its own: the token is the credential.
    fn probe<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::probing(async move {
            Self::resolve(cx)?;
            Self::probe_info(cx).await
        })
    }
}

impl Deployer for Splunk {
    /// A closed change's staging copy (splunk 1.7, retiring a closed pull
    /// request): the saved search of the recorded name, in the tenant's app,
    /// read with `output_mode=json`, then deleted only when its description's
    /// last non-empty line is `opentide rule <uuid>`, the rule's marker.
    /// Splunk's own not-found, to the read or the delete, is gone.
    ///
    /// # Errors
    ///
    /// A read that fails or is not that saved search, or a `DELETE` Splunk
    /// refuses (the rule's failure: the caller keeps the binding); a refused
    /// token or a connection that fails (the tenant's).
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::StagedDelete,
    ) -> BoxFuture<'a, Result<crate::connector::Retired, crate::connector::DeployError>> {
        Box::pin(Self::retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }

    /// The tenant's address, app and token: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { Self::resolve(cx) })
    }

    /// The saved search `rule_id` with the compiled settings in `body` (a
    /// JSON object: the rule's settings, its actions and `search`), through
    /// [`Splunk::apply_saved_search`]. A delete removes it when the tenant
    /// has it, with the warning `splunk_alert_deleted` (its message the
    /// name), and does nothing when it is already gone; its body may be
    /// `{"description": ..}`, the compiled description, to name the rule.
    ///
    /// When the body's `description` ends with the rule's marker
    /// ([`opentide_compile::splunk::described`]), the write or the delete is
    /// followed by one listing of the tenant app's saved searches and a
    /// delete of each other one owned by `nobody` that names the same rule:
    /// the ones an earlier name of the rule left, each said with the warning
    /// [`RENAMED_DELETED`] (its message the old name). A failed listing or
    /// delete fails the rule with [`RENAMED_CLEANUP_FAILED`]; the old ones
    /// deleted before it stay in the failure's `partial`.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, crate::connector::DeployError>> {
        // Connector errors convert as `deploying` converts them; a rename's
        // cleanup fails the rule with its own code.
        Box::pin(self.deploy_saved_search(cx, request))
    }
}

impl QueryRunner for Splunk {
    /// A one-shot search over the request's window.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(Splunk::run(self, cx, request))
    }
}

impl LiveValidator for Splunk {
    /// Splunk's parser: no search runs.
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(self.check(cx, request))
    }
}

impl Platform for Splunk {
    fn id(&self) -> &'static str {
        PLATFORM
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }

    fn prober(&self) -> Option<&dyn Prober> {
        Some(self)
    }

    fn live_validator(&self) -> Option<&dyn LiveValidator> {
        Some(self)
    }

    fn query_runner(&self) -> Option<&dyn QueryRunner> {
        Some(self)
    }

    fn auditor(&self) -> Option<&dyn crate::connector::Auditor> {
        Some(self)
    }

    fn kind_auditor(&self) -> Option<&dyn crate::connector::KindAuditor> {
        Some(self)
    }

    fn backtester(&self) -> Option<&dyn crate::backtest::Backtester> {
        Some(&self.backtest)
    }
}

/// What Splunk does to a saved search between the write and the read, as
/// [`explain`] reads it (`opentide drift`'s explanation): the tenant owns
/// every setting the body does not send (`advanced` keys the block no longer
/// sets, what an app or an analyst added), so only the settings sent are
/// compared, and a boolean is `1` or `0` however it is sent. A setting sent
/// empty is held by a tenant that leaves it out ([`SavedSearch::holds`]).
/// `action.*` settings are the secrets ([`SECRET_PREFIX`]).
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &[],
    report_added: false,
    default: crate::drift::no_default,
    omitted: crate::drift::no_default,
    required: &[],
    null_is_absent: false,
    empties_equal: false,
    false_is_empty: true,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &[],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    secrets: &[],
};

/// A setting whose name starts so is an action's own (`action.email.to`,
/// `action.webhook.param.url`, `action.slack.param.token`): it carries the
/// addresses and credentials of whoever set it up, and a report says only
/// that it changed. A `secrets` pattern of [`crate::drift::path`] matches
/// whole keys, and these keys hold dots, so Splunk's rule is a prefix.
pub const SECRET_PREFIX: &str = "action.";

/// The saved search's name and the settings a deploy sends for it, from the
/// writes a dry run shows (a create, then its updates): the name is the
/// create's, and the settings are every update after the create, merged
/// ([`opentide_compile::splunk::settings_body`]). `None` when the body is not
/// those writes.
pub fn expected_settings(body: &Json) -> Option<(String, Object)> {
    let writes = body.as_array()?;
    let name = writes
        .iter()
        .find_map(|write| write.get("body")?.get("name")?.as_str())
        .filter(|name| !name.is_empty())?
        .to_owned();
    let mut settings = Object::new();
    for write in writes.iter().skip(1) {
        if let Some(Json::Object(members)) = write.get("body") {
            for (key, value) in members {
                settings.insert(key.clone(), value.clone());
            }
        }
    }
    Some((name, settings))
}

impl SavedSearch {
    /// The saved search a body of its settings is (`content`, one text per
    /// setting, as Splunk answers them): the shape the fixtures hold and
    /// [`SavedSearch::to_json`] writes. `None` when *held* is not an object.
    pub fn from_json(held: &Json) -> Option<Self> {
        let content: Vec<(String, String)> = held
            .as_object()?
            .iter()
            .map(|(key, value)| (key.clone(), value.to_text()))
            .collect();
        Some(Self {
            path: String::new(),
            search: content
                .iter()
                .find(|(key, _)| key == "search")
                .map(|(_, value)| value.clone()),
            content,
        })
    }

    /// The settings as an object of texts: the first of a name wins.
    pub fn to_json(&self) -> Json {
        let mut settings = Object::new();
        for (key, value) in &self.content {
            if !settings.contains_key(key) {
                settings.insert(key.clone(), Json::Str(value.clone()));
            }
        }
        Json::Object(settings)
    }
}

/// The settings *expected* names, with each placeholder of the dry run
/// replaced by what *held* has there ([`crate::drift::resolve_placeholders`]);
/// a `<send-time:…>` field of a cron stays, for [`SavedSearch::holds`].
fn resolved(expected: &Object, held: &Json) -> Object {
    match crate::drift::resolve_placeholders(&Json::Object(expected.clone()), held) {
        Json::Object(settings) => settings,
        _ => Object::new(),
    }
}

/// The fields where *saved* differs from the deploy of *settings*, in the
/// order of the settings: the verdict is [`SavedSearch::unchanged`]'s, and
/// this only lists what it would write ([`SavedSearch::wanted`] included: a
/// search disabled by hand differs at `disabled`). Values are compared as
/// Splunk answers them, a boolean as `1` or `0`.
pub fn explain(saved: &SavedSearch, settings: &Object) -> Vec<crate::drift::Difference> {
    explain_with(saved, settings, &Inherited::new())
}

/// [`explain`] of [`SavedSearch::wanted_with`].
pub fn explain_with(
    saved: &SavedSearch,
    settings: &Object,
    inherited: &Inherited,
) -> Vec<crate::drift::Difference> {
    let held = saved.to_json();
    let text = |value: &Json| match value {
        // A list and a null are never held ([`SavedSearch::holds`]): a text
        // no tenant answers.
        Json::Array(_) | Json::Null => format!("<{}>", value.to_compact()),
        other => match flag(&other.to_text()) {
            Some(on) => if on { "1" } else { "0" }.to_owned(),
            None => other.to_text(),
        },
    };
    let side = |settings: &Object, other: &Object| -> Json {
        Json::Object(
            settings
                .iter()
                .map(|(key, value)| {
                    let mut shown = text(value);
                    // A word Splunk stored as `1` or `0` is shown as the tenant
                    // holds it, not as a difference.
                    if let (Some(coerced), Some(Json::Str(there))) =
                        (coerced(&shown), other.get(key))
                        && there == coerced
                    {
                        shown = coerced.to_owned();
                    }
                    // The send's own minute is not the repository's.
                    if let (SEND_TIME_KEY, Some(Json::Str(there))) = (key.as_str(), other.get(key))
                        && shown.contains(SEND_TIME)
                        && matches_send_time(&shown, there)
                    {
                        shown.clone_from(there);
                    }
                    (key.clone(), Json::Str(normal(key, &shown)))
                })
                .collect(),
        )
    };
    let held_settings = held.as_object().cloned().unwrap_or_default();
    let wanted = saved.wanted_with(settings, inherited);
    let mut found = crate::drift::diff(
        &side(&wanted, &held_settings),
        &Json::Object(
            held_settings
                .iter()
                .map(|(key, value)| (key.clone(), Json::Str(normal(key, &text(value)))))
                .collect(),
        ),
        &DRIFT,
    );
    for difference in &mut found {
        let secret = crate::drift::path::split(&difference.path).is_some_and(|path| {
            matches!(path.first(), Some(crate::drift::path::Segment::Key(key)) if key.starts_with(SECRET_PREFIX))
        });
        if secret {
            difference.expected = difference
                .expected
                .is_some()
                .then(|| Json::Str(crate::drift::REDACTED.into()));
            difference.observed = difference
                .observed
                .is_some()
                .then(|| Json::Str(crate::drift::REDACTED.into()));
        }
    }
    found
}

/// The cron a `current` schedule's send-time field is in.
const SEND_TIME_KEY: &str = "cron_schedule";

/// The verdict on the saved search the tenant holds (*held*, its settings as
/// texts; `None` when it has none): [`SavedSearch::unchanged`], the check
/// deploy calls before it writes, decides; [`explain`] lists the fields.
pub fn audit_held(request: &AuditRequest, held: Option<&Json>) -> Audit {
    audit_held_with(request, held, &Inherited::new())
}

/// [`audit_held`], the parameters of the actions the rule turns on inherit
/// *inherited* ([`SavedSearch::wanted_with`]).
pub fn audit_held_with(
    request: &AuditRequest,
    held: Option<&Json>,
    inherited: &Inherited,
) -> Audit {
    // A body that is not the dry run's writes says nothing of what the
    // deploy would send: uncertain is changed, never in sync.
    let settings = expected_settings(&request.body).map(|(_, settings)| settings);
    Audit::of(
        request.expect,
        held,
        |held| {
            let (Some(settings), Some(saved)) = (&settings, SavedSearch::from_json(held)) else {
                return true;
            };
            !saved.unchanged_with(&resolved(settings, held), inherited)
        },
        |held| {
            let (Some(settings), Some(saved)) = (&settings, SavedSearch::from_json(held)) else {
                return Vec::new();
            };
            explain_with(&saved, &resolved(settings, held), inherited)
        },
    )
}

/// The saved searches the body of a delete's read-back names under `kept`:
/// the earlier names the run left on purpose ([`SAVED_SEARCH_KEPT`]).
fn kept_copies(body: &Json) -> Vec<&str> {
    match body.get("kept") {
        Some(Json::Array(names)) => names.iter().filter_map(Json::as_str).collect(),
        _ => Vec::new(),
    }
}

impl crate::connector::Auditor for Splunk {
    /// `GET saved/searches/<name>`, the read a deploy makes before it
    /// writes, and the verdict of the deploy's own check
    /// ([`SavedSearch::unchanged`]). A saved search the tenant answers 404
    /// for is missing. For a rule that should be gone, the saved searches that
    /// carry its UUID in their description: any is lingering.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        Box::pin(async move {
            // A rule that should be there is read with the parameters its
            // enabled actions inherit; one that should be gone needs none.
            let (held, inherited) = if request.expect == crate::connector::Expect::Absent {
                // A copy the run kept on purpose and reported is not the
                // deleted rule's (#4594; deployment 1.22, splunk-1.0 1.11):
                // the body names them (`kept`).
                let kept = kept_copies(&request.body);
                let mut left = self.other_saved_searches(cx, &request.rule_id, "").await?;
                left.retain(|name| !kept.contains(&name.as_str()));
                (
                    (!left.is_empty()).then(|| Json::Object(Object::new())),
                    Inherited::new(),
                )
            } else {
                let (name, settings) = expected_settings(&request.body)
                    .ok_or(AuditError::new(AuditFailure::Unreadable))?;
                // One that is not the rule's is not compared with it: the
                // rule is missing, and a person's search is never written
                // into its file (#4653).
                let uuid = rule_of(&settings);
                let held = self
                    .saved_search(cx, &name)
                    .await?
                    .filter(|saved| uuid.is_none() || owner_of(saved) == uuid.as_deref())
                    .map(|saved| saved.to_json());
                (held, self.inherited_for(cx, &settings).await)
            };
            Ok(audit_held_with(request, held.as_ref(), &inherited))
        })
    }
}

impl Splunk {
    /// [`Deployer::retire_staged`].
    async fn retire(
        cx: TenantContext<'_>,
        request: &crate::connector::StagedDelete,
    ) -> Result<crate::connector::Retired, crate::connector::DeployError> {
        use crate::connector::Retired;
        let tenant = cx.tenant.label.tenant.as_str();
        let name = request.id();
        let namespace = Self::namespace(cx)?;
        if name.trim().is_empty() {
            return Ok(Retired::Left(
                "an empty saved-search name is not a Splunk staging copy".to_owned(),
            ));
        }
        let path = format!("{namespace}{SAVED_SEARCHES}{}", entity_name(name));
        let read = Self::send(
            cx,
            crate::transport::Method::GET,
            &format!("{path}?output_mode=json"),
            None,
        )
        .await?;
        if read.names_missing(name) {
            return Ok(Retired::Gone);
        }
        read.log_failure();
        if read.failed() {
            return Err(retire_failed(cx, &read, name, &namespace));
        }
        // A `200` that is not this saved search (a proxy's `{}`, another
        // name, no `content`) proves nothing: nothing is deleted on it.
        let Some(description) = retired_description(&read.answer, name) else {
            return Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(read.answer.status),
                format!(
                    "Splunk's answer for the saved search {name:?} in {namespace} of tenant \
                     {tenant:?} is not that saved search; it is left for the next run"
                ),
                None,
            )
            .into());
        };
        // Every entry needs the marker, a `displaced` one too: the spec
        // makes the check mandatory, and no fold writes a Splunk `displaced`
        // (splunk 1.7, ownership before delete).
        let marker = format!(
            "{}{}",
            opentide_compile::splunk::RULE_MARKER,
            request.uuid()
        );
        let last = description
            .lines()
            .rev()
            .map(str::trim)
            .find(|line| !line.is_empty());
        if last != Some(marker.as_str()) {
            return Ok(Retired::Left(format!(
                "the saved search {name:?} in {namespace} of tenant {tenant:?} does not carry \
                 its rule's marker, {marker:?}, as its description's last line: not proven \
                 opentide's"
            )));
        }
        let what = format!("the saved search {name:?} in {namespace}");
        let permit = match request.permit(&what, tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let deleted = Self::send_delete(cx, permit).await?;
        if deleted.names_missing(name) {
            return Ok(Retired::Gone.deleted_if(deleted.answer.earlier_copy_may_have_run));
        }
        deleted.log_failure();
        // A `200` is deleted; any other answer, another `2xx` included,
        // fails the copy (splunk 1.7, step 3).
        if deleted.answer.status != 200 {
            return Err(retire_failed(cx, &deleted, name, &namespace));
        }
        Ok(Retired::Deleted)
    }
}

/// The error a failed retire read or `DELETE` is: [`refused_call`]'s scope
/// (a `401` the tenant's), its message naming the saved search, the app and
/// the tenant.
fn retire_failed(
    cx: TenantContext<'_>,
    reply: &Reply,
    name: &str,
    namespace: &str,
) -> crate::connector::DeployError {
    let tenant = &cx.tenant.label.tenant;
    let message = format!(
        "{}; the saved search {name:?} in {namespace} of tenant {tenant:?} is left for the \
         next run",
        reply.http_error()
    );
    let status = Some(reply.answer.status);
    if reply.answer.status == 401 {
        return ConnectorError::authentication(PLATFORM, tenant, status, message).into();
    }
    ConnectorError::refused(PLATFORM, tenant, status, message, None).into()
}

/// The description of the saved search *name* that *answer*
/// (`output_mode=json`) holds, empty when it has none (which carries no
/// marker); `None` when the
/// answer is not that saved search (not an object whose `entry` holds
/// exactly one item, named *name* exactly, with a `content` object).
fn retired_description(answer: &Answer, name: &str) -> Option<String> {
    let body = answer.json()?;
    let Some(Json::Array(entries)) = body.get("entry") else {
        return None;
    };
    let [entry] = entries.as_slice() else {
        return None;
    };
    if entry.get("name").and_then(Json::as_str) != Some(name) {
        return None;
    }
    let Some(Json::Object(content)) = entry.get("content") else {
        return None;
    };
    Some(
        content
            .get("description")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Splunk reads a saved search back for `opentide drift`: it has an
    /// auditor, where the trait's default has none.
    #[test]
    fn splunk_has_an_auditor() {
        use crate::connector::Platform;
        assert!(Splunk::default().auditor().is_some());
    }

    /// A saved search the tenant has with every setting a deploy sends is
    /// not written again (#1711): Splunk's `1` and `0` are booleans, and
    /// only the settings sent are compared, since an update writes no other.
    /// A changed value, a list or a setting the tenant does not answer is a
    /// change.
    #[test]
    fn a_saved_search_is_held_when_every_setting_sent_is_the_same() {
        let saved = SavedSearch {
            path: "saved/searches/r".into(),
            search: Some("index=main".into()),
            content: [
                ("search", "index=main"),
                ("is_scheduled", "1"),
                ("alert.suppress", "0"),
                ("alert.severity", "5"),
                ("cron_schedule", "7 * * * *"),
                ("dispatch.earliest_time", "-1h"),
            ]
            .map(|(key, value)| (key.to_owned(), value.to_owned()))
            .to_vec(),
        };
        let settings = |pairs: &[(&str, Json)]| -> Object {
            pairs
                .iter()
                .map(|(key, value)| ((*key).to_owned(), value.clone()))
                .collect()
        };
        let sent = settings(&[
            ("search", Json::Str("index=main".into())),
            ("is_scheduled", Json::Bool(true)),
            ("alert.suppress", Json::Str("false".into())),
            ("alert.severity", Json::Int(5)),
            ("cron_schedule", Json::Str("7 * * * *".into())),
        ]);
        assert!(saved.holds(&sent));
        let mut changed = sent.clone();
        changed.insert("cron_schedule".into(), Json::Str("8 * * * *".into()));
        assert!(!saved.holds(&changed));
        let mut unknown = sent.clone();
        unknown.insert("action.email".into(), Json::Str("1".into()));
        assert!(!saved.holds(&unknown));
        // A setting sent empty (cleared) is held by a tenant that does not
        // answer it, and by one that answers it empty; not by a value.
        let mut cleared = sent.clone();
        cleared.insert("alert.managedBy".into(), Json::Str(String::new()));
        assert!(saved.holds(&cleared));
        let mut answered = saved.clone();
        answered
            .content
            .push(("alert.managedBy".into(), String::new()));
        assert!(answered.holds(&cleared));
        answered.content[6].1 = "mdr".into();
        assert!(!answered.holds(&cleared));
        let mut listed = sent;
        listed.insert("alert.severity".into(), Json::Array(vec![Json::Int(5)]));
        assert!(!saved.holds(&listed));
    }

    /// Splunk stores the words it reads as booleans in any text setting as `1`
    /// or `0` (a description `Yes` comes back `1`), so a deploy of it is held
    /// and drift sees no difference. Recorded on Splunk Enterprise 10.6.1.1;
    /// every other word is kept as sent, so it differs from `1` and `0`.
    #[test]
    fn a_word_splunk_stored_as_a_boolean_is_held() {
        let held = |value: &str| SavedSearch {
            path: "saved/searches/r".into(),
            search: Some("index=main".into()),
            content: vec![
                ("search".into(), "index=main".into()),
                ("description".into(), value.into()),
            ],
        };
        let sent = |word: &str| -> Object {
            [
                ("search".to_owned(), Json::Str("index=main".into())),
                ("description".to_owned(), Json::Str(word.into())),
            ]
            .into_iter()
            .collect()
        };
        let on = ["t", "T", "true", "True", "TRUE", "yes", "Yes", "YES"];
        let off = ["f", "F", "false", "False", "FALSE", "no", "No", "NO"];
        for word in on {
            assert!(held("1").holds(&sent(word)), "{word} is stored as 1");
            assert!(!held("0").holds(&sent(word)), "{word} is not 0");
            assert!(
                explain(&held("1"), &sent(word)).is_empty(),
                "{word} explained"
            );
        }
        for word in off {
            assert!(held("0").holds(&sent(word)), "{word} is stored as 0");
            assert!(!held("1").holds(&sent(word)), "{word} is not 1");
            assert!(
                explain(&held("0"), &sent(word)).is_empty(),
                "{word} explained"
            );
        }
        // Kept as sent by Splunk: not a boolean, so not `1` or `0`.
        for word in [
            "y", "Y", "on", "On", "ON", "n", "N", "off", "Off", "OFF", " yes", "yes ", "truee",
            "2", "enabled",
        ] {
            assert!(!held("1").holds(&sent(word)), "{word} stays as sent");
            assert!(!held("0").holds(&sent(word)), "{word} stays as sent");
            assert!(held(word).holds(&sent(word)), "{word} is held as sent");
        }
        assert!(!explain(&held("1"), &sent("on")).is_empty());
    }

    /// The tenant answers a saved search as disabled when its `disabled` is
    /// a true Splunk boolean; no answer, `0` and `false` are not.
    #[test]
    fn a_saved_search_is_disabled_when_the_tenant_answers_it_true() {
        let with = |held: &[(&str, &str)]| SavedSearch {
            path: "saved/searches/r".into(),
            search: None,
            content: held
                .iter()
                .map(|(key, value)| ((*key).to_owned(), (*value).to_owned()))
                .collect(),
        };
        assert!(with(&[("disabled", "1")]).disabled());
        assert!(with(&[("disabled", "True")]).disabled());
        assert!(!with(&[("disabled", "0")]).disabled());
        assert!(!with(&[("disabled", "false")]).disabled());
        assert!(!with(&[("disabled", "")]).disabled());
        assert!(!with(&[("is_scheduled", "1")]).disabled());
        assert!(!with(&[]).disabled());
    }

    /// A typed setting the request omits and the tenant holds at another
    /// value is cleared by the deploy, and is not unchanged (#3610); one held
    /// at its default, empty or not at all is left alone, and so is every
    /// setting outside the typed set.
    #[test]
    fn a_removed_typed_setting_is_restored_to_its_default() {
        let held = |pairs: &[(&str, &str)]| SavedSearch {
            path: "saved/searches/x".into(),
            search: None,
            content: pairs
                .iter()
                .map(|(key, value)| ((*key).to_owned(), (*value).to_owned()))
                .collect(),
        };
        let sent: Object = [("search".to_owned(), Json::Str("index=main".into()))]
            .into_iter()
            .collect();
        let with = |pairs: &[(&str, &str)]| held(&[&[("search", "index=main")], pairs].concat());
        // `scheduling.expires` removed, still `48h` on the tenant.
        let stale = with(&[("alert.expires", "48h")]);
        assert!(!stale.unchanged(&sent));
        assert_eq!(
            stale.wanted(&sent).get("alert.expires"),
            Some(&Json::Str("24h".into()))
        );
        // At its default, empty, or not answered: nothing to write.
        for pairs in [
            &[("alert.expires", "24h")][..],
            &[("alert.expires", "")],
            &[],
        ] {
            let saved = with(pairs);
            assert!(saved.unchanged(&sent), "{pairs:?}");
            assert_eq!(saved.wanted(&sent), sent, "{pairs:?}");
        }
        // A boolean is `1` or `0`, however Splunk answers it.
        assert!(with(&[("alert.digest_mode", "true")]).unchanged(&sent));
        assert!(with(&[("alert.digest_mode", "1")]).unchanged(&sent));
        let off = with(&[("alert.digest_mode", "0")]);
        assert!(!off.unchanged(&sent));
        assert_eq!(
            off.wanted(&sent).get("alert.digest_mode"),
            Some(&Json::Str("1".into()))
        );
        // A default that is empty clears a value left behind.
        let period = with(&[("alert.suppress.period", "1h")]);
        assert_eq!(
            period.wanted(&sent).get("alert.suppress.period"),
            Some(&Json::Str(String::new()))
        );
        assert!(!period.unchanged(&sent));
        // A setting the request sends is its own, not the default.
        let mut sets = sent.clone();
        sets.insert("alert.expires".into(), Json::Str("48h".into()));
        assert!(stale.unchanged(&sets));
        assert_eq!(stale.wanted(&sets), sets);
        // The tenant's: an `advanced` key and a setting the compile never emits.
        let theirs = with(&[
            ("request.ui_dispatch_view", "search"),
            ("alert.track", "1"),
            ("display.general.type", "statistics"),
        ]);
        assert!(theirs.unchanged(&sent));
        assert_eq!(theirs.wanted(&sent), sent);
        // Every default is one the table's source states, once.
        let mut keys: Vec<&str> = TYPED_DEFAULTS.iter().map(|(key, _)| *key).collect();
        keys.sort_unstable();
        keys.dedup();
        assert_eq!(keys.len(), TYPED_DEFAULTS.len());
    }

    /// A saved search holding *pairs*, with the search a request names.
    fn holding(pairs: &[(&str, &str)]) -> SavedSearch {
        SavedSearch {
            path: "saved/searches/x".into(),
            search: None,
            content: std::iter::once(("search", "index=main"))
                .chain(pairs.iter().copied())
                .map(|(key, value)| (key.to_owned(), value.to_owned()))
                .collect(),
        }
    }

    /// The request of a block that sends *pairs* besides the search.
    fn sending(pairs: &[(&str, &str)]) -> Object {
        std::iter::once(("search", "index=main"))
            .chain(pairs.iter().copied())
            .map(|(key, value)| (key.to_owned(), Json::Str(value.into())))
            .collect()
    }

    /// A setting the compile emits, that the block stopped setting and the
    /// tenant still holds, is restored to what Splunk holds when nothing sets
    /// it, so the next deploy writes it back and drift reports it (#3610):
    /// the schedule, the trigger condition, the actions and their switches,
    /// and the correlation search's switch. The held values and the defaults
    /// are the ones a Splunk Enterprise 10.6.1.1 answered
    /// (`tests/fixtures/splunk/`).
    #[test]
    fn a_removed_emitted_setting_is_restored_to_what_splunk_holds_unset() {
        let sent = sending(&[]);
        for (key, held, restored) in [
            ("cron_schedule", "7 * * * *", ""),
            ("is_scheduled", "1", "0"),
            ("alert_type", "number of events", "always"),
            ("alert_comparator", "greater than", ""),
            ("alert_threshold", "3", ""),
            ("actions", "email, notable, risk", ""),
            ("action.notable", "1", "0"),
            ("action.risk", "1", "0"),
            ("action.email", "1", "0"),
            ("action.correlationsearch.enabled", "1", "0"),
        ] {
            let saved = holding(&[(key, held)]);
            assert!(!saved.unchanged(&sent), "{key} held as {held:?}");
            assert_eq!(
                saved.wanted(&sent).get(key),
                Some(&Json::Str(restored.into())),
                "{key}"
            );
            // What Splunk holds when nothing sets it, empty, or not at all.
            assert!(holding(&[(key, restored)]).unchanged(&sent), "{key}");
            assert!(holding(&[(key, "")]).unchanged(&sent), "{key} empty");
            assert!(holding(&[]).unchanged(&sent), "{key} absent");
            // A block that sets it is its own.
            let mut sets = sent.clone();
            sets.insert(key.into(), Json::Str(held.into()));
            assert!(saved.unchanged(&sets), "{key} set by the block");
        }
    }

    /// An action's parameter the block omits is the tenant's, whether the
    /// action is on or off: it is inherited from `alert_actions.conf`, which an
    /// organisation customises and Enterprise Security ships its own values
    /// for, so it is never compared, explained or written.
    #[test]
    fn an_omitted_action_parameter_is_the_tenants_whether_the_action_is_on_or_off() {
        for (action, key, held) in [
            ("action.notable", "action.notable.param.rule_title", "x"),
            ("action.notable", "action.notable.param.severity", "high"),
            ("action.risk", "action.risk.param._risk_message", "m"),
            ("action.email", "action.email.to", "a@example.com"),
            ("action.email", "action.email.priority", "1"),
            ("action.email", "action.email.subject", "ACME alert: $name$"),
            ("action.email", "action.email.content_type", "plain"),
            ("action.email", "action.email.sendcsv", "1"),
            ("action.email", "action.email.include.results_link", "0"),
            (
                "action.correlationsearch.enabled",
                "action.correlationsearch.label",
                "L",
            ),
            (
                "action.correlationsearch.enabled",
                "action.correlationsearch.annotations.mitre_attack",
                "T1059",
            ),
        ] {
            let on = if action == "action.correlationsearch.enabled" {
                "true"
            } else {
                "1"
            };
            // On in the request, the tenant holds it on and the parameter.
            let sent = sending(&[(action, on)]);
            let saved = holding(&[(action, "1"), (key, held)]);
            assert!(saved.unchanged(&sent), "{key}, {action} on");
            assert!(explain(&saved, &sent).is_empty(), "{key}, {action} on");
            assert!(!saved.wanted(&sent).contains_key(key), "{key}");
            // The action listed in `actions` is on too.
            if let Some(name) = action.strip_prefix("action.")
                && name != "correlationsearch.enabled"
            {
                let listed = holding(&[("actions", name), (key, held)]);
                assert!(listed.unchanged(&sending(&[("actions", name)])), "{key}");
            }
            // Off in the request.
            let off = holding(&[(key, held)]);
            assert!(off.unchanged(&sending(&[])), "{key}, {action} off");
            assert!(
                explain(&off, &sending(&[])).is_empty(),
                "{key}, {action} off"
            );
            // A block that sets it is its own.
            let mut sets = sent.clone();
            sets.insert(key.into(), Json::Str("other".into()));
            assert!(!saved.unchanged(&sets), "{key} set by the block");
        }
    }

    /// A tenant whose `alert_actions.conf` is customised (the email subject)
    /// holds that value in its saved searches, with email off or on: it is
    /// unchanged, and drift lists no difference.
    #[test]
    fn a_customised_email_subject_is_the_tenants_while_email_is_off() {
        let saved = holding(&[
            ("actions", ""),
            ("action.email", "0"),
            ("action.email.subject", "ACME alert: $name$"),
        ]);
        assert!(saved.unchanged(&sending(&[])));
        assert!(explain(&saved, &sending(&[])).is_empty());
        assert!(saved.unchanged(&sending(&[("action.email", "0"), ("actions", "")])));
        // Email on in the request, the block silent about the subject: the
        // tenant's subject is still the tenant's.
        let enabled = holding(&[
            ("actions", "email"),
            ("action.email", "1"),
            ("action.email.subject", "ACME alert: $name$"),
        ]);
        let on = sending(&[("action.email", "1"), ("actions", "email")]);
        assert!(enabled.unchanged(&on));
        assert!(explain(&enabled, &on).is_empty());
        // The block sets another subject: its own.
        let mut sets = on.clone();
        sets.insert("action.email.subject".into(), Json::Str("Hit".into()));
        assert!(!enabled.unchanged(&sets));
        assert_eq!(explain(&enabled, &sets)[0].path, "action\\.email\\.subject");
    }

    /// The configured default of an enabled action's parameter (read from
    /// `alerts/alert_actions/<name>`) is what an omitted parameter must hold: a
    /// saved search holding its own subject is drifted and restored to the
    /// configured one; one holding the configured one is unchanged; where the
    /// tenant did not answer, the parameter stays the tenant's.
    #[test]
    fn an_omitted_parameter_of_an_enabled_action_is_the_configured_default() {
        let inherited: Inherited = [
            ("action.email.subject", "ACME default: $name$"),
            ("action.email.priority", "2"),
        ]
        .into_iter()
        .map(|(key, value)| (key.to_owned(), value.to_owned()))
        .collect();
        let sent = sending(&[("action.email", "1"), ("actions", "email")]);
        let held = |subject: &str, priority: &str| {
            holding(&[
                ("actions", "email"),
                ("action.email", "1"),
                ("action.email.subject", subject),
                ("action.email.priority", priority),
            ])
        };
        // Holding the configured values: unchanged, nothing to explain.
        let same = held("ACME default: $name$", "2");
        assert!(same.unchanged_with(&sent, &inherited));
        assert!(explain_with(&same, &sent, &inherited).is_empty());
        // Its own subject, set by hand: drifted, and restored to the default.
        let own = held("by hand", "2");
        assert!(!own.unchanged_with(&sent, &inherited));
        let found = explain_with(&own, &sent, &inherited);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].path, "action\\.email\\.subject");
        assert_eq!(
            own.wanted_with(&sent, &inherited)
                .get("action.email.subject"),
            Some(&Json::Str("ACME default: $name$".into()))
        );
        // Not answered: the tenant's, no guess.
        assert!(own.unchanged_with(&sent, &Inherited::new()));
        // A block that sets the subject is its own.
        let mut sets = sent.clone();
        sets.insert("action.email.subject".into(), Json::Str("Hit".into()));
        assert!(!same.unchanged_with(&sets, &inherited));
        // A parameter the tenant holds empty or not at all is left alone.
        assert!(
            holding(&[("actions", "email"), ("action.email", "1")])
                .unchanged_with(&sent, &inherited)
        );
    }

    /// The actions the request turns on, by their switch or `actions`.
    #[test]
    fn an_action_is_requested_by_its_switch_or_by_actions() {
        let sends = |pairs: &[(&str, &str)]| sending(pairs);
        assert!(action_requested(&sends(&[("action.email", "1")]), "email"));
        assert!(action_requested(
            &sends(&[("action.email", "true")]),
            "email"
        ));
        assert!(action_requested(
            &sends(&[("actions", "notable, email")]),
            "email"
        ));
        assert!(!action_requested(&sends(&[("action.email", "0")]), "email"));
        assert!(!action_requested(
            &sends(&[("actions", "notable")]),
            "email"
        ));
        assert!(!action_requested(&sends(&[]), "email"));
    }

    /// The Enterprise Security case: `action.notable.param.security_domain`
    /// held `threat` (a value ES, or a person, set) while notable is off is
    /// unchanged.
    #[test]
    fn a_notable_parameter_is_the_tenants_while_notable_is_off() {
        let saved = holding(&[
            ("actions", ""),
            ("action.notable.param.security_domain", "threat"),
        ]);
        assert!(saved.unchanged(&sending(&[])));
        assert!(explain(&saved, &sending(&[])).is_empty());
    }

    /// Removing an action from a block still works: `actions` loses the name
    /// and `action.<name>` goes to `0`, in the first update, and drift
    /// reports both; its parameters stay as the tenant holds them.
    #[test]
    fn removing_an_action_clears_actions_and_its_switch_only() {
        let saved = holding(&[
            ("actions", "email, notable"),
            ("action.email", "1"),
            ("action.email.to", "a@example.com"),
            ("action.email.subject", "ACME alert: $name$"),
            ("action.notable", "1"),
            ("action.notable.param.rule_title", "x"),
        ]);
        let sent = sending(&[
            ("actions", "notable"),
            ("action.notable", "1"),
            ("action.notable.param.rule_title", "x"),
        ]);
        assert!(!saved.unchanged(&sent));
        let paths: Vec<String> = explain(&saved, &sent).into_iter().map(|d| d.path).collect();
        assert_eq!(paths, ["actions", "action\\.email"]);
        let (first, second) = saved.stages(&sent);
        assert_eq!(first.get("actions"), Some(&Json::Str("notable".into())));
        assert_eq!(first.get("action.email"), Some(&Json::Str("0".into())));
        assert!(!first.contains_key("action.email.to"));
        assert!(!first.contains_key("action.email.subject"));
        assert!(!second.contains_key("actions"));
    }

    /// An action dropped from `actions` leaves it in the first update (before
    /// anything else is written); one added waits for the second, after its
    /// parameters. A tenant holding `email, notable` and a block now sending
    /// `notable, risk` drops `email` first and lists `risk` after.
    #[test]
    fn an_action_leaves_actions_before_its_parameters_and_joins_after_them() {
        let held = |actions: &str| holding(&[("actions", actions)]);
        let text = |stage: &Object, key: &str| stage.get(key).map(Json::to_text);
        // Dropped: `email` leaves in the first update.
        let (first, second) = held("email, notable").stages(&sending(&[("actions", "notable")]));
        assert_eq!(text(&first, "actions").as_deref(), Some("notable"));
        assert!(!second.contains_key("actions"));
        // Every action dropped: `actions` is emptied in the first update.
        let (first, second) = held("email, notable").stages(&sending(&[("actions", "")]));
        assert_eq!(text(&first, "actions").as_deref(), Some(""));
        assert!(!second.contains_key("actions"));
        // Dropped and added: the kept ones first, the whole list after.
        let (first, second) =
            held("email, notable").stages(&sending(&[("actions", "notable, risk")]));
        assert_eq!(text(&first, "actions").as_deref(), Some("notable"));
        assert_eq!(text(&second, "actions").as_deref(), Some("notable, risk"));
        // Only added: after the parameters, as before.
        let (first, second) = held("notable").stages(&sending(&[("actions", "notable, risk")]));
        assert!(!first.contains_key("actions"));
        assert_eq!(text(&second, "actions").as_deref(), Some("notable, risk"));
        // Unchanged: after the parameters, as before.
        let (first, second) = held("notable").stages(&sending(&[("actions", "notable")]));
        assert!(!first.contains_key("actions"));
        assert_eq!(text(&second, "actions").as_deref(), Some("notable"));
    }

    /// Splunk's booleans are `1`/`0` or `true`/`false`, a switch included.
    #[test]
    fn a_switch_held_as_a_word_is_held_as_its_number() {
        let saved = SavedSearch {
            path: "saved/searches/x".into(),
            search: None,
            content: vec![
                ("search".into(), "index=main".into()),
                ("action.email".into(), "false".into()),
                ("is_scheduled".into(), "false".into()),
            ],
        };
        let sent: Object = [("search".to_owned(), Json::Str("index=main".into()))]
            .into_iter()
            .collect();
        assert!(saved.unchanged(&sent));
    }

    /// Splunk answers `actions` sorted, so a request listing the same actions
    /// in another order (the compile writes the tenant's `actions_enabled`
    /// order) is held, and drift lists no difference for it.
    #[test]
    fn actions_are_a_set_whatever_order_they_are_sent_in() {
        let saved = SavedSearch {
            path: "saved/searches/x".into(),
            search: None,
            content: vec![
                ("search".into(), "index=main".into()),
                ("actions".into(), "email, notable, risk".into()),
            ],
        };
        let sends = |actions: &str| -> Object {
            [
                ("search".to_owned(), Json::Str("index=main".into())),
                ("actions".to_owned(), Json::Str(actions.into())),
            ]
            .into_iter()
            .collect()
        };
        assert!(saved.unchanged(&sends("notable, risk, email")));
        assert!(explain(&saved, &sends("notable, risk, email")).is_empty());
        assert!(!saved.unchanged(&sends("notable, risk")));
        assert_eq!(explain(&saved, &sends("notable, risk")).len(), 1);
    }

    /// A body that is not the dry run's writes is never in sync, whatever
    /// the tenant holds: uncertain is changed (drift 1.3).
    #[test]
    fn a_body_that_is_not_the_dry_runs_writes_is_never_in_sync() {
        use crate::connector::{AuditState, Expect};
        let held: Json = serde_json::from_str(r#"{"search": "index=main", "disabled": "0"}"#)
            .unwrap_or(Json::Null);
        for body in [
            Json::Null,
            Json::Object(Object::new()),
            Json::Array(Vec::new()),
            Json::Str("writes".into()),
            serde_json::from_str(r#"[{"body": {"search": "x"}}]"#).unwrap_or(Json::Null),
        ] {
            let request = AuditRequest {
                uuid: None,
                rule_id: "id".into(),
                expect: Expect::Present,
                disabled: false,
                body: body.clone(),
                compiled: None,
            };
            let audited = audit_held(&request, Some(&held));
            assert_eq!(audited.state, AuditState::Drifted, "{body:?}");
            assert!(audited.differences.is_empty(), "{body:?}");
        }
    }

    /// A `<send-time:…>` field of a `current` schedule's cron matches any
    /// field the tenant holds, and the rest of the cron is compared (#3606).
    #[test]
    fn a_send_time_field_of_the_cron_matches_any_field() {
        let held = |cron: &str| SavedSearch {
            path: "saved/searches/x".into(),
            search: None,
            content: vec![("cron_schedule".into(), cron.into())],
        };
        let sent = |cron: &str| -> Object {
            [("cron_schedule".to_owned(), Json::Str(cron.into()))]
                .into_iter()
                .collect()
        };
        let minute = sent("<send-time:minute> */2 * * *");
        assert!(held("07 */2 * * *").holds(&minute));
        assert!(held("59 */2 * * *").holds(&minute));
        assert!(!held("07 */3 * * *").holds(&minute), "the rest is compared");
        assert!(!held("07 */2 * *").holds(&minute), "a field is missing");
        assert!(!held("07 */2 * * * *").holds(&minute), "a field too many");
        let both = sent("<send-time:minute> <send-time:hour> */1 * *");
        assert!(held("5 13 */1 * *").holds(&both));
        assert!(!held("5 13 */2 * *").holds(&both));
        // A tenant that holds no cron does not hold it; a send-time cron is
        // not a text to match elsewhere.
        let none = SavedSearch {
            content: Vec::new(),
            ..held("")
        };
        assert!(!none.holds(&minute));
        let other: Object = [(
            "search".to_owned(),
            Json::Str("<send-time:minute> x".into()),
        )]
        .into_iter()
        .collect();
        let searching = SavedSearch {
            content: vec![("search".into(), "7 x".into())],
            ..held("")
        };
        assert!(!searching.holds(&other), "only cron_schedule has the rule");
        // A cron with no placeholder is the exact text it was: a `custom`
        // or `random` schedule at another minute is a change.
        assert!(!held("08 */2 * * *").holds(&sent("07 */2 * * *")));
        assert!(!held("7  */2 * * *").holds(&sent("7 */2 * * *")));
        assert!(!is_send_time("<send-time:>"));
        assert!(!is_send_time("<send-time:Minute>"));
        assert!(!is_send_time("<send-time:minute>/5"));
        assert!(is_send_time("<send-time:hour>"));
    }

    /// `unchanged` and `wanted` read `disabled` even when the request sends
    /// none: held `1` or `0` or unanswered, against sent nothing or `true`.
    #[test]
    fn a_deploy_is_unchanged_when_the_disabled_the_tenant_holds_is_the_one_wanted() {
        let with = |disabled: Option<&str>| SavedSearch {
            path: "saved/searches/r".into(),
            search: None,
            content: disabled
                .map(|value| ("disabled".to_owned(), value.to_owned()))
                .into_iter()
                .chain([("cron_schedule".to_owned(), "7 * * * *".to_owned())])
                .collect(),
        };
        let none: Object = [("cron_schedule".to_owned(), Json::Str("7 * * * *".into()))]
            .into_iter()
            .collect();
        let mut disabling = none.clone();
        disabling.insert("disabled".into(), Json::Str("true".into()));

        // Nothing sent: only a tenant that holds it disabled differs.
        assert!(!with(Some("1")).unchanged(&none));
        assert!(with(Some("0")).unchanged(&none));
        assert!(with(None).unchanged(&none));
        // `true` sent: only a tenant that holds it disabled is the same.
        assert!(with(Some("1")).unchanged(&disabling));
        assert!(!with(Some("0")).unchanged(&disabling));
        assert!(!with(None).unchanged(&disabling));

        // The body written is the one checked.
        let mut enabling = none.clone();
        enabling.insert("disabled".into(), Json::Str("false".into()));
        assert_eq!(with(Some("1")).wanted(&none), enabling);
        assert_eq!(with(Some("0")).wanted(&none), none);
        assert_eq!(with(None).wanted(&none), none);
        assert_eq!(with(Some("1")).wanted(&disabling), disabling);
        assert_eq!(with(Some("0")).wanted(&disabling), disabling);
    }

    /// A JSON null is sent as the text `null` (`form`), so it is never held,
    /// not even by a tenant that holds the setting empty or does not answer it.
    #[test]
    fn a_null_setting_is_never_held() {
        let mut saved = SavedSearch {
            path: "saved/searches/r".into(),
            search: None,
            content: vec![("alert.managedBy".into(), String::new())],
        };
        let mut sent = Object::new();
        sent.insert("alert.managedBy".into(), Json::Null);
        assert!(!saved.holds(&sent));
        saved.content.clear();
        assert!(!saved.holds(&sent));
        let pairs = [("alert.managedBy".to_owned(), Json::Null)];
        assert_eq!(form(&pairs), "alert.managedBy=null");
    }

    #[test]
    fn a_name_is_one_form_encoded_segment() {
        assert_eq!(entity_name("Splunk SPL Rule"), "Splunk+SPL+Rule");
        assert_eq!(entity_name("a/b&c"), "a%2Fb%26c");
    }

    #[test]
    fn a_list_is_one_field_per_item() {
        let pairs = vec![
            ("search".to_owned(), Json::Str("index=* a&b".to_owned())),
            (
                "action".to_owned(),
                Json::Array(vec![Json::Str("x".to_owned()), Json::Bool(true)]),
            ),
        ];
        assert_eq!(form(&pairs), "search=index%3D*+a%26b&action=x&action=true");
    }

    #[test]
    fn queries_search_unless_they_start_with_a_command() {
        assert_eq!(spl_search(" index=main "), "search index=main");
        assert_eq!(spl_search("| tstats count"), "| tstats count");
        assert_eq!(spl_search("SEARCH x"), "SEARCH x");
        // `search` then a line break or a tab is the command, not a term.
        assert_eq!(spl_search("search\nindex=x"), "search\nindex=x");
        assert_eq!(spl_search("search\tindex=x"), "search\tindex=x");
        assert_eq!(spl_search("searching"), "search searching");
        // A comment ahead of the command is not the first token (#2813).
        assert_eq!(
            spl_search("```header```\n| tstats count"),
            "```header```\n| tstats count"
        );
        assert_eq!(
            spl_search("```c``` search\nindex=x"),
            "```c``` search\nindex=x"
        );
        assert_eq!(spl_search("```c``` index=x"), "search ```c``` index=x");
    }

    #[test]
    fn atom_entries_yield_the_path_search_and_content() {
        let feed = br#"<feed xmlns="http://www.w3.org/2005/Atom" xmlns:s="http://dev.splunk.com/ns/rest"><entry><title>a b</title><link href="/servicesNS/nobody/search/saved/searches/a%20b" rel="alternate"/><content type="text/xml"><s:dict><s:key name="search">index=x &amp; y &lt;z&gt;</s:key></s:dict></content></entry></feed>"#;
        let found = entries(feed);
        assert_eq!(
            SavedSearch::from_entry(&found[0]),
            Some(SavedSearch {
                path: "saved/searches/a b".into(),
                search: Some("index=x & y <z>".into()),
                content: vec![("search".into(), "index=x & y <z>".into())],
            })
        );
        assert!(entries(b"not xml at all").is_empty());
    }

    #[test]
    fn an_error_body_gives_its_first_message_unescaped() {
        let message = |body: &str| match xml_message(body.as_bytes()) {
            XmlDetail::Message(text) => format!("message: {text}"),
            XmlDetail::None => "none".to_owned(),
            XmlDetail::NotXml => "not xml".to_owned(),
        };
        let wrapped = |inner: &str| {
            format!("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<response>{inner}</response>\n")
        };
        assert_eq!(
            message(&wrapped(
                "\n  <messages>\n    <msg type=\"FATAL\">Unknown &quot;x&quot; &amp; &#233;&#xe9; &lt;</msg>\n    <msg>second</msg>\n  </messages>\n"
            )),
            "message: Unknown \"x\" & éé <"
        );
        // No messages, a messages list that is empty, or one not first.
        assert_eq!(message(&wrapped("<other/>")), "none");
        assert_eq!(message(&wrapped("<messages/>")), "none");
        assert_eq!(
            message(&wrapped("<a/><messages><msg>late</msg></messages>")),
            "none"
        );
        // A page of HTML is no message; plain text is not XML. A body cut
        // off after a whole `msg` is no message either: the old regex read
        // one there, and the parser does not (Splunk sends whole documents).
        // One cut before a closing `>` is not XML, as before.
        assert_eq!(message("<html><body><br></body></html>"), "none");
        assert_eq!(message("<response><messages><msg>cut</msg>"), "none");
        assert_eq!(message("<response><messages><msg>cut"), "not xml");
        assert_eq!(message("Network Error"), "not xml");
        assert_eq!(message(""), "not xml");
    }

    #[test]
    fn a_feed_reads_its_links_and_keys_whatever_the_prefix() {
        let feed = br#"<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom" xmlns:s="http://dev.splunk.com/ns/rest" xmlns:opensearch="http://a9.com/-/spec/opensearch/1.1/">
  <entry>
    <link href="/services/server/info/server-info" rel="alternate"/>
    <link href="/services/server/info/server-info/other" rel="list"/>
    <content type="text/xml"><s:dict>
      <s:key name="instance_type">cloud</s:key>
      <s:key name="version">9.0.2209</s:key>
      <s:key name="version">ignored</s:key>
    </s:dict></content>
  </entry>
  <entry><title>second</title></entry>
</feed>"#;
        let found = entries(feed);
        assert_eq!(found.len(), 2);
        assert_eq!(found[0].key("instance_type").as_deref(), Some("cloud"));
        assert_eq!(found[0].key("version").as_deref(), Some("9.0.2209"));
        assert_eq!(found[0].key("absent"), None);
        assert_eq!(
            found[0].alternate.as_deref(),
            Some("/services/server/info/server-info")
        );
        assert_eq!(SavedSearch::from_entry(&found[1]), None);
    }

    fn body_of(text: &str) -> Body {
        parse(text.as_bytes())
    }

    #[test]
    fn a_body_that_is_not_json_is_one_error_message_holding_its_text() {
        let plain = body_of("boom: no JSON here");
        assert_eq!(messages(&plain, &["ERROR"]), "boom: no JSON here");
        assert_eq!(messages(&plain, &["WARN", "FATAL"]), "");
        assert_eq!(all_messages(&plain), "boom: no JSON here");
        assert_eq!(
            messages(&body_of("bad \u{fffd}\u{e9} {"), &["ERROR"]),
            "bad \u{fffd}\u{e9} {"
        );
        assert_eq!(
            messages(&parse(b"bad \xff byte"), &["ERROR"]),
            "bad \u{fffd} byte"
        );
        for text in [
            "",
            "{}",
            "[]",
            "null",
            "7",
            r#""x""#,
            "true",
            r#"[{"messages":[]}]"#,
        ] {
            let body = body_of(text);
            assert_eq!(messages(&body, &["ERROR"]), "", "{text}");
            assert_eq!(all_messages(&body), "", "{text}");
        }
    }

    #[test]
    fn the_messages_are_the_objects_of_a_list_read_by_their_kind() {
        let body = body_of(
            r#"{"messages":[
                {"type":"ERROR","text":"e1"}, {"type":"error","text":"e2"}, {"type":"FATAL","text":"f"},
                {"type":"WARN","text":"w"}, {"type":"INFO","text":"i"}, {"type":null,"text":"n"},
                {"text":"no kind"}, {"type":["ERROR"],"text":"list kind"}, {"type":"ERROR"},
                {"type":"ERROR","text":""}, {"type":"ERROR","text":null}, {"type":"ERROR","text":7},
                {"type":"ERROR","text":["a",1]}, "ERROR", 3, null, ["ERROR"]
            ]}"#,
        );
        assert_eq!(
            messages(&body, &["ERROR", "FATAL"]),
            r#"e1; e2; f; null; 7; ["a",1]"#
        );
        assert_eq!(messages(&body, &["WARN"]), "w");
        assert_eq!(messages(&body, &["NULL"]), "n");
        assert_eq!(
            all_messages(&body),
            r#"e1; e2; f; w; i; n; no kind; list kind; null; 7; ["a",1]"#
        );
        for messages_member in ["{}", r#"{"a":1}"#, r#""x""#, "null", "7", "true"] {
            let body = body_of(&format!(r#"{{"messages":{messages_member}}}"#));
            assert_eq!(messages(&body, &["ERROR"]), "", "{messages_member}");
            assert_eq!(all_messages(&body), "", "{messages_member}");
        }
    }

    #[test]
    fn the_results_are_the_objects_of_a_list_and_the_fields_the_names_that_are_text() {
        let rows = |body: &str| {
            let (rows, names) = results(&body_of(body));
            (
                rows.iter()
                    .map(|row| Json::Object(row.clone()).to_compact())
                    .collect::<Vec<_>>(),
                names,
            )
        };
        assert_eq!(
            rows(
                r#"{"results":[{"b":1,"a":{"c":[2]}},3,null,"x",[1],{}],
                    "fields":[{"name":"b"},{"name":7},{"name":null},{"x":1},"a",null,{"name":"é"},[1],{"name":""}]}"#
            ),
            (
                vec![r#"{"b":1,"a":{"c":[2]}}"#.to_owned(), "{}".to_owned()],
                vec!["b".to_owned(), "é".to_owned(), String::new()]
            )
        );
        for member in ["{}", r#"{"a":1}"#, r#""x""#, "null", "7", "true"] {
            assert_eq!(
                rows(&format!(r#"{{"results":{member},"fields":{member}}}"#)),
                (Vec::new(), Vec::new()),
                "{member}"
            );
        }
        assert_eq!(rows("[1]"), (Vec::new(), Vec::new()));
        assert_eq!(rows("<html>").0, Vec::<String>::new());
    }

    #[test]
    fn every_quote_of_a_failed_answer_masks_the_token() {
        const TOKEN: &str = "splunk-token-never-shown";
        let mut request = crate::transport::Request::new(
            crate::transport::Method::POST,
            "https://splunk.invalid:8089/x".parse().unwrap(),
        );
        request.headers_mut().insert(
            http::header::AUTHORIZATION,
            format!("Bearer {TOKEN}").parse().unwrap(),
        );
        let credentials = crate::answer::Credentials::of(&request);
        let reply = |status, body: String| Reply {
            answer: Answer::new(
                status,
                None,
                body.into_bytes(),
                Duration::ZERO,
                &credentials,
            ),
        };
        let xml = format!(
            "<response><messages><msg type=\"ERROR\">bad {TOKEN}</msg></messages></response>"
        );
        let plain = format!("you sent Bearer {TOKEN}");
        let messages = format!(r#"{{"messages":[{{"type":"ERROR","text":"bad {TOKEN}"}}]}}"#);
        let mut shown = vec![
            reply(400, xml.clone()).http_error(),
            reply(400, xml).search_refusal(),
            reply(400, plain.clone()).search_refusal(),
            reply(200, plain.clone()).search_errors(&parse(plain.as_bytes())),
            reply(200, messages.clone()).search_errors(&parse(messages.as_bytes())),
        ];
        for (status, body) in [
            (503, plain.clone()),
            (400, plain),
            (401, messages.clone()),
            (400, messages),
        ] {
            let error = reply(status, body).check_failure("t").unwrap_err();
            shown.push(format!("{error} {}", error.text()));
        }
        for text in &shown {
            assert!(!text.contains(TOKEN), "{text}");
            assert!(text.contains("***"), "{text}");
        }
    }

    /// A parser check refused with HTTP 401 is the credential's, not the
    /// query's: the live check fails the tenant (#1658, E8).
    #[test]
    fn a_parser_check_refused_with_401_is_the_credentials() {
        let reply = |status, body: &[u8]| Reply {
            answer: Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: None,
                body: body.to_vec(),
                elapsed: Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            },
        };
        let body = br#"{"messages":[{"type":"WARN","text":"call not properly authenticated"}]}"#;
        let error = reply(401, body).check_failure("lab").unwrap_err();
        let ConnectorError::Authentication { message, .. } = &error else {
            panic!("{error:?}")
        };
        assert_eq!(
            message,
            "Splunk refused the credential (HTTP 401): call not properly authenticated"
        );
        // A role the parser refuses is the account's rights, not a query.
        let error = reply(403, body).check_failure("lab").unwrap_err();
        let ConnectorError::Authentication { status, .. } = &error else {
            panic!("{error:?}")
        };
        assert_eq!(*status, Some(403));
        let error = reply(400, body).check_failure("lab").unwrap_err();
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    }

    /// The server/info read that comes before every check and search refused
    /// with 401 or 403 is the credentials too, never a rejected query: the
    /// refused token of `validate query --live` is `authentication_failed`
    /// naming the tenant, as Graylog's is (#4014).
    #[test]
    fn a_refused_call_that_is_not_about_a_saved_search_is_the_credentials() {
        let reply = |status| {
            Reply {
            answer: Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: None,
                body: b"<response><messages><msg type=\"WARN\">call not properly authenticated</msg></messages></response>".to_vec(),
                elapsed: Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            },
        }
        };
        for status in [401, 403] {
            let error = reply(status).refusal("lab", "words".to_owned(), None);
            let ConnectorError::Authentication {
                platform,
                tenant,
                status: held,
                ..
            } = &error
            else {
                panic!("{status}: {error:?}")
            };
            assert_eq!(
                (platform.as_str(), tenant.as_str(), *held),
                ("splunk", "lab", Some(status))
            );
            assert!(
                error.text().contains(&format!("HTTP {status}")),
                "{error:?}"
            );
        }
        for status in [400, 404, 500] {
            let error = reply(status).refusal("lab", "words".to_owned(), Some("why".to_owned()));
            let ConnectorError::Refused {
                message, detail, ..
            } = &error
            else {
                panic!("{status}: {error:?}")
            };
            assert_eq!(message, "words");
            assert_eq!(detail.as_deref(), Some("why"));
        }
    }

    /// A parser check answered with a server error, or a 408 or 429 still
    /// there after the retries, is inconclusive, not a refusal (#3425); a
    /// gateway's page stays the gateway's.
    #[test]
    fn a_parser_check_answered_with_a_server_error_is_inconclusive() {
        let reply = |status, body: &[u8]| Reply {
            answer: Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: None,
                body: body.to_vec(),
                elapsed: Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            },
        };
        let body = br#"{"messages":[{"type":"ERROR","text":"Search head is busy"}]}"#;
        let error = reply(503, body).check_failure("lab").unwrap_err();
        assert_eq!(
            error.text(),
            "Splunk's parser answered HTTP 503 on lab: Search head is busy"
        );
        let ConnectorError::Inconclusive { status, .. } = error else {
            panic!("{error:?}")
        };
        assert_eq!(status, 503);
        let bare = reply(500, b"{}").check_failure("lab").unwrap_err();
        assert!(
            matches!(&bare, ConnectorError::Inconclusive { detail: None, .. }),
            "{bare:?}"
        );
        for (status, inconclusive) in [
            (400, false),
            (407, false),
            (408, true),
            (429, true),
            (499, false),
        ] {
            let error = reply(status, body).check_failure("lab").unwrap_err();
            assert_eq!(
                matches!(error, ConnectorError::Inconclusive { .. }),
                inconclusive,
                "{status}"
            );
        }
        let page = reply(504, b"<html>504</html>")
            .check_failure("lab")
            .unwrap_err();
        assert!(matches!(page, ConnectorError::Gateway { .. }), "{page:?}");
    }

    /// A saved search call refused with HTTP 401 refuses the token: the
    /// tenant's failure, so its other rules are not sent (#1701); any other
    /// refusal is the rule's.
    #[test]
    fn a_saved_search_call_refused_with_401_is_the_credentials() {
        let reply = |status, body: &[u8]| Reply {
            answer: Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: None,
                body: body.to_vec(),
                elapsed: Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            },
        };
        let body = b"<response><messages><msg type=\"WARN\">call not properly authenticated</msg></messages></response>";
        let error = call_refusal("lab", &reply(401, body));
        let ConnectorError::Authentication { message, .. } = &error else {
            panic!("{error:?}")
        };
        assert_eq!(
            message,
            "Splunk answered HTTP 401 Unauthorized: call not properly authenticated"
        );
        let error = call_refusal("lab", &reply(400, body));
        assert!(matches!(error, ConnectorError::Refused { .. }), "{error:?}");
    }

    #[test]
    fn errors_quote_the_first_message_else_the_bytes() {
        let reply = |status, body: &[u8]| Reply {
            answer: Answer {
                earlier_copy_may_have_run: false,
                status,
                content_type: None,
                body: body.to_vec(),
                elapsed: Duration::ZERO,
                credentials: crate::answer::Credentials::default(),
            },
        };
        assert_eq!(
            reply(404, b"").http_error(),
            "Splunk answered HTTP 404 Not Found"
        );
        assert_eq!(
            reply(
                400,
                b"<response><messages><msg type=\"ERROR\">Argument &quot;x&quot;</msg></messages></response>"
            )
            .http_error(),
            "Splunk answered HTTP 400 Bad Request: Argument \"x\""
        );
        assert_eq!(
            reply(400, b"{\"a\": 1}\n").http_error(),
            "Splunk answered HTTP 400 Bad Request: {\"a\": 1}"
        );
        assert_eq!(
            epoch("2026-10-27T08:00:00.25Z".parse().unwrap()),
            "1793088000.250"
        );
    }

    #[test]
    fn entity_paths_read_multi_byte_links() {
        assert_eq!(
            entity_path("/servicesNS/é/😀/saved/searches/é%F0%9F%98%80"),
            "saved/searches/é😀"
        );
        assert_eq!(entity_path("😀/services/saved/é"), "saved/é");
        assert_eq!(entity_path("é😀"), "é😀");
    }

    /// A body of settings read as a saved search: its search is the
    /// `search` setting, wherever it stands, each setting a text.
    #[test]
    fn a_saved_search_read_from_its_settings_has_their_search() {
        let held = Json::parse(
            r#"{"cron_schedule": "*/5 * * * *", "search": "index=main", "disabled": 1}"#,
        )
        .unwrap();
        assert_eq!(
            SavedSearch::from_json(&held),
            Some(SavedSearch {
                path: String::new(),
                search: Some("index=main".into()),
                content: vec![
                    ("cron_schedule".into(), "*/5 * * * *".into()),
                    ("search".into(), "index=main".into()),
                    ("disabled".into(), "1".into()),
                ],
            })
        );
        let none = Json::parse(r#"{"cron_schedule": "*/5 * * * *"}"#).unwrap();
        assert_eq!(SavedSearch::from_json(&none).unwrap().search, None);
        assert_eq!(SavedSearch::from_json(&Json::Array(Vec::new())), None);
    }

    /// A Splunk tenant's client reads for the caller's timeout, not the
    /// transport's default.
    #[test]
    fn a_splunk_client_reads_for_the_callers_timeout() {
        let timeout = Duration::from_secs(7);
        assert_ne!(timeout, HttpSettings::default().timeout);
        assert_eq!(http_settings(timeout).timeout, timeout);
    }
}
