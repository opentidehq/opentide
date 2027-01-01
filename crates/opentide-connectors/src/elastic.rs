//! Elastic Security: Kibana's detection engine and Elasticsearch (UC-4.2,
//! #832). A deploy runs a rule's pre-flight and mapping checks (RFC 0007
//! §6, [`Elastic::checks`]), then creates, replaces or deletes the rule
//! ([`Elastic::deploy_rule`]). A query runs ES|QL, EQL and Lucene on
//! Elasticsearch, and KQL through a rule preview, the one write, into the
//! preview index ([`Elastic::run`]). `validate query --live` runs a rule's
//! checks and previews the rule as deploy would create it
//! ([`Elastic::validate_rule`]), and reports the RFC 0007 advisories
//! ([`advisories`]).
//!
//! Every call carries the session's headers: `Accept` and `Content-Type`
//! `application/json`, `elastic-api-version: 2023-10-31` and, with a key,
//! `Authorization: ApiKey <api_key>`; Kibana's writes add `kbn-xsrf: true`.
//! The client retries as every connector does ([`RetryPolicy::standard`]):
//! a rule create or a preview (a Kibana `POST`) is never sent twice; a
//! search or a check on Elasticsearch only reads, so its transient answer is
//! sent again, as the Python client did (#3425).
//!
//! The tenant's `index` (a list) is not a [`crate::Tenant`] setup value:
//! the calls that fall back on it take it as an argument.
//!
//! Verus: proved in #2661

use crate::segment::seg;
use opentide_compile::deploy::texts;
use opentide_compile::duration::DurationError;
use opentide_compile::json::{Json, Object};
use opentide_workspace::state::delete::{self, Clearance, DeletePermit, Identity, Reason};
use serde::Deserialize;
use serde::de::{DeserializeOwned, IgnoredAny};

use crate::answer::Answer;
use crate::backtest::elastic::is_max_alerts_warning;
use crate::connector::{
    BoxFuture, LiveCheck, LiveValidator, Platform, Prober, QueryRunner, TenantContext,
    probe_verdict,
};
use crate::connector::{
    Completeness, QueryColumn, QueryOutcome, QueryRequest, Row, TimeWindow, columns_of, flatten,
    utc_z,
};
use crate::connector::{
    DeployError, DeployEvent, DeployFailure, DeployOutcome as ConnectorOutcome, DeployRequest,
    DeployWarning, Deployer, Operation, kept_undeleted,
};
use crate::error::ConnectorError;
use crate::reply::{Lenient, Member, Obj, lenient, object_or_none, read_json};
use crate::retry::RetryPolicy;
use crate::{Credential, HttpSettings};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Elastic.as_str();

/// The Kibana API version every call names.
pub const API_VERSION: &str = "2023-10-31";

/// Kibana caps the alerts one rule execution writes.
pub const MAX_PREVIEW_ALERTS: usize = 1000;

/// Fields deploy keeps from the remote rule when the authored block leaves
/// them out (`PRESERVED_FIELDS`).
pub const PRESERVED_FIELDS: [&str; 11] = [
    "actions",
    "exceptions_list",
    "response_actions",
    "timeline_id",
    "timeline_title",
    "concurrent_searches",
    "items_per_search",
    "meta",
    "output_index",
    "namespace",
    "throttle",
];

/// What Kibana writes itself on a rule: the fields its lookup answers that
/// no deploy sends, and that a replace leaves to Kibana ([`holds`]).
const KIBANA_WRITES: [&str; 10] = [
    "id",
    "created_at",
    "created_by",
    "updated_at",
    "updated_by",
    "revision",
    "version",
    "immutable",
    "rule_source",
    "execution_summary",
];

/// [`KIBANA_WRITES`], the `ecs` Kibana adds to each `required_fields` entry
/// and the `uuid` it gives each action on every write, as the paths
/// `opentide drift` ignores ([`DRIFT`]).
const SERVER_PATHS: [&str; 12] = [
    "id",
    "created_at",
    "created_by",
    "updated_at",
    "updated_by",
    "revision",
    "version",
    "immutable",
    "rule_source",
    "execution_summary",
    "required_fields[].ecs",
    "actions[].uuid",
];

/// The `frequency` Kibana gives an action the rule sends without one
/// (recorded from Kibana 9.3.0): a summary of the alerts, on every active
/// alert, with no throttle.
fn default_action_frequency() -> Json {
    let mut frequency = Object::new();
    frequency.insert("summary".into(), Json::Bool(true));
    frequency.insert("notifyWhen".into(), Json::Str("onActiveAlert".into()));
    frequency.insert("throttle".into(), Json::Null);
    Json::Object(frequency)
}

/// The body a replace sends for a rule the tenant holds (`remote`, as its
/// lookup answered), from the body the block compiles to (`compiled`) and
/// the rule's `elastic` block (`block`, `null` when the request had none):
/// `compiled` completed from the tenant. A field the block cannot set keeps
/// the tenant's value ([`PRESERVED_FIELDS`]), and so does one the block can
/// set when the block has no table for it (`actions`, `exceptions`), which a
/// person manages in Kibana. Where the block has the table (`block.actions`,
/// `block.exceptions`), it is the whole truth: a field it no longer sends is
/// not copied back: the update is a `PUT`, which replaces the rule, so the
/// body's omission clears it, and [`holds`] reports the tenant's non-empty
/// value as a difference. The deploy sends this body and skips the write when
/// [`holds`] accepts it, and so does drift.
pub fn update_body(remote: &Json, compiled: &Json, block: &Json) -> Json {
    let mut body = compiled.as_object().cloned().unwrap_or_default();
    let actions = block.get("actions").and_then(Json::as_object).is_some();
    let exceptions = block.get("exceptions").and_then(Json::as_object).is_some();
    let mut held = Vec::new();
    for key in PRESERVED_FIELDS {
        if body.contains_key(key) {
            continue;
        }
        let Some(value) = remote.get(key) else {
            continue;
        };
        let managed = match key {
            "actions" | "response_actions" | "timeline_id" | "timeline_title" => actions,
            "exceptions_list" => exceptions,
            _ => false,
        };
        if !managed {
            held.push((key.to_owned(), value.clone()));
        }
    }
    crate::deploy::body::complete(&mut body, held);
    Json::Object(body)
}

/// The keys the block can set: every key the compile crate's Elastic body
/// builder (`opentide-compile`, `src/elastic.rs`) can write, each of which
/// the block may also omit. A `PUT` returns a key the body leaves out to
/// Kibana's default, so [`holds`] accepts one the tenant holds only when
/// it is empty or `kibana_default`. The list is explicit: a key the
/// builder gains is added here, and until then a value held on it is a
/// difference.
pub const BLOCK_KEYS: [&str; 52] = [
    "rule_id",
    "type",
    "name",
    "description",
    "enabled",
    "severity",
    "risk_score",
    "interval",
    "from",
    "to",
    "max_signals",
    "language",
    "query",
    "filters",
    "data_view_id",
    "index",
    "threshold",
    "new_terms_fields",
    "history_window_start",
    "timestamp_field",
    "event_category_override",
    "tiebreaker_field",
    "threat_index",
    "threat_query",
    "threat_language",
    "threat_filters",
    "threat_indicator_path",
    "threat_mapping",
    "machine_learning_job_id",
    "anomaly_threshold",
    "severity_mapping",
    "risk_score_mapping",
    "rule_name_override",
    "timestamp_override",
    "timestamp_override_fallback_disabled",
    "actions",
    "response_actions",
    "timeline_id",
    "timeline_title",
    "alert_suppression",
    "investigation_fields",
    "required_fields",
    "related_integrations",
    "setup",
    "false_positives",
    "building_block_type",
    "exceptions_list",
    "tags",
    "author",
    "note",
    "references",
    "threat",
];

/// The value Kibana gives a block key (`BLOCK_KEYS`) when a rule leaves it
/// out, where it is not empty ([`holds`]). Only a default the Kibana
/// Detections API documents is listed; where one is uncertain the key has
/// none, and a value held on it is a difference.
///
/// Source: the Kibana Security Detections API reference, "Create a detection
/// rule" (`POST /api/detection_engine/rules`, API version `2023-10-31`),
/// whose request schema (`RuleCreateProps`) gives `interval` (default
/// `5m`), `from` (default `now-6m`), `to` (default `now`) and `max_signals`
/// (default `100`, the `DEFAULT_MAX_SIGNALS` of the `security_solution`
/// plugin). `threat_indicator_path` is the one default read from Kibana
/// itself, not from the reference: an indicator match rule created without
/// it is held with `threat.indicator` (the plugin's
/// `DEFAULT_INDICATOR_SOURCE_PATH`), recorded on Kibana 8.19.25 and 9.5.6
/// (#4010).
fn kibana_default(key: &str) -> Option<Json> {
    if !BLOCK_KEYS.contains(&key) {
        return None;
    }
    Some(match key {
        "max_signals" => Json::Int(100),
        "interval" => Json::Str("5m".into()),
        "from" => Json::Str("now-6m".into()),
        "to" => Json::Str("now".into()),
        "threat_indicator_path" => Json::Str("threat.indicator".into()),
        _ => return None,
    })
}

/// Whether the tenant's rule, as its lookup answered it (`remote`), is
/// already what a replace with `compiled` would leave (#1711, #3600; elastic-1.0
/// 1.4's Drift paragraph, drift 1.3's unchanged check). The three things it
/// compares:
///
/// - every key `compiled` sends has the same value on the tenant (`same`);
/// - every key a block can set (`BLOCK_KEYS`) that `compiled` omits is
///   empty on the tenant (`null`, `""`, `[]`, `{}`) or holds
///   `kibana_default`: the `PUT` returns it there, so a value set in
///   Kibana is a difference, and is reset by the replace;
/// - the preserved fields (`PRESERVED_FIELDS`) are in `compiled` as the
///   tenant's ([`update_body`] copies them unless the block's table owns
///   them), so they match by construction; one the table owns and omits is
///   an omitted key, held to the rule above.
///
/// It ignores what Kibana writes itself (`KIBANA_WRITES`) and each
/// `required_fields` entry's `ecs`, which Kibana adds. Any other key the
/// tenant holds that `compiled` omits must be empty: uncertain is changed.
/// A key opentide sent once and no longer sends keeps its value on the
/// tenant until a replace drops it: the rule is then not held, and is
/// replaced.
pub fn holds(remote: &Json, compiled: &Json) -> bool {
    let (Some(remote), Some(compiled)) = (remote.as_object(), compiled.as_object()) else {
        return false;
    };
    let sent = compiled.iter().all(|(key, value)| match remote.get(key) {
        // Both sides lose what Kibana writes: a member copied back from the
        // tenant (`update_body`) carries it as well.
        Some(held) => same(&as_sent(key, value, value), &as_sent(key, value, held)),
        None => is_empty(value),
    });
    sent && remote.iter().all(|(key, held)| {
        compiled.contains_key(key)
            || KIBANA_WRITES.contains(&key.as_str())
            || is_blank(held)
            || kibana_default(key).is_some_and(|default| same(&default, held))
    })
}

/// The job a machine learning rule names, in the form Kibana holds it: a rule
/// sent with one job as a string (`"job"`) is answered with a list of that
/// job (`["job"]`), on Kibana 8.19 and 9.5 (#4012). The one item of a list
/// of one string, `None` for any other value.
fn only_job(value: &Json) -> Option<&Json> {
    match value {
        Json::Array(jobs) => match jobs.as_slice() {
            [job @ Json::Str(_)] => Some(job),
            _ => None,
        },
        _ => None,
    }
}

/// `expected`, the body a replace sends, with a machine learning rule's job
/// in the form `remote` holds it ([`only_job`]): a drift report then names a
/// job that differs, not the string a list of one was sent as.
fn in_held_form(expected: Json, remote: &Json) -> Json {
    let Json::Object(mut members) = expected else {
        return expected;
    };
    let key = "machine_learning_job_id";
    if let (Some(sent @ Json::Str(_)), Some(held)) = (members.get(key), remote.get(key))
        && only_job(held) == Some(sent)
    {
        members.insert(key.into(), held.clone());
    }
    Json::Object(members)
}

/// The tenant's value for `key` (`held`) without what Kibana adds to the
/// form the deploy sends (`sent`): each `required_fields` entry's `ecs`, each
/// action's `uuid`, the default `frequency` of an action sent without one,
/// and the list a single machine learning job is held as ([`only_job`]).
fn as_sent(key: &str, sent: &Json, held: &Json) -> Json {
    match (key, held) {
        ("machine_learning_job_id", held) if matches!(sent, Json::Str(_)) => {
            only_job(held).unwrap_or(held).clone()
        }
        ("required_fields", Json::Array(entries)) => Json::Array(
            entries
                .iter()
                .map(|entry| match entry {
                    Json::Object(members) => {
                        let mut members = members.clone();
                        members.shift_remove("ecs");
                        Json::Object(members)
                    }
                    other => other.clone(),
                })
                .collect(),
        ),
        ("actions", Json::Array(entries)) => {
            let sent = sent.as_array();
            Json::Array(
                entries
                    .iter()
                    .enumerate()
                    .map(|(index, entry)| match entry {
                        Json::Object(members) => {
                            let mut members = members.clone();
                            members.shift_remove("uuid");
                            let omitted = sent
                                .and_then(|sent| sent.get(index))
                                .is_some_and(|sent| sent.get("frequency").is_none());
                            if omitted
                                && members
                                    .get("frequency")
                                    .is_some_and(|held| same(&default_action_frequency(), held))
                            {
                                members.shift_remove("frequency");
                            }
                            Json::Object(members)
                        }
                        other => other.clone(),
                    })
                    .collect(),
            )
        }
        _ => held.clone(),
    }
}

/// Whether a key the `PUT` leaves out holds what Kibana returns for it with
/// no value: `null`, `""`, `[]` or `{}`. A `false` is not: a key set to it
/// by hand is a difference.
fn is_blank(value: &Json) -> bool {
    match value {
        Json::Null => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

/// Whether the value a deploy sends (`sent`) is the one the tenant holds
/// (`held`): the same scalar (a number by its value, `5` and `5.0` alike),
/// the same items in the same order, and an object whose every member
/// sent is the same on the tenant, the tenant's other members empty (a
/// default Kibana adds, as a technique's `subtechnique: []`).
fn same(sent: &Json, held: &Json) -> bool {
    match (sent, held) {
        (Json::Object(sent), Json::Object(held)) => {
            sent.iter().all(|(key, value)| match held.get(key) {
                Some(held) => same(value, held),
                None => is_empty(value),
            }) && held
                .iter()
                .all(|(key, value)| sent.contains_key(key) || is_empty(value))
        }
        (Json::Array(sent), Json::Array(held)) => {
            sent.len() == held.len() && sent.iter().zip(held).all(|(sent, held)| same(sent, held))
        }
        (
            Json::Int(_) | Json::UInt(_) | Json::Float(_),
            Json::Int(_) | Json::UInt(_) | Json::Float(_),
        ) => number(sent) == number(held),
        _ => sent == held,
    }
}

/// A number's value, for [`same`].
#[expect(
    clippy::cast_precision_loss,
    reason = "Kibana's numbers (a risk score, a threshold) are small; equal values stay equal"
)]
fn number(value: &Json) -> Option<f64> {
    match value {
        Json::Int(number) => Some(*number as f64),
        Json::UInt(number) => Some(*number as f64),
        Json::Float(number) => Some(*number),
        _ => None,
    }
}

/// Whether a value is what Kibana answers for a field nobody set: `null`,
/// `false`, an empty string, list or object.
fn is_empty(value: &Json) -> bool {
    match value {
        Json::Null | Json::Bool(false) => true,
        Json::Str(text) => text.is_empty(),
        Json::Array(items) => items.is_empty(),
        Json::Object(members) => members.is_empty(),
        _ => false,
    }
}

/// The read timeout of a deploy (it takes no `--timeout`).
pub const DEPLOY_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);

/// The HTTP settings of an Elastic tenant: the connectors' retries and
/// *timeout* (whole seconds, at least one).
pub fn http_settings(timeout: std::time::Duration) -> HttpSettings {
    HttpSettings {
        timeout: std::time::Duration::from_secs(timeout.as_secs().max(1)),
        retry: RetryPolicy::standard(),
        ..HttpSettings::default()
    }
}

/// Why an Elasticsearch check, a preview or a deploy stopped.
#[derive(Debug, thiserror::Error)]
pub enum ElasticError {
    /// The rule itself failed: the other rules go on.
    #[error("{0}")]
    Rule(String),
    /// The tenant cannot check or take any rule (auth, a missing preview
    /// privilege): the rest of its batch is not sent.
    #[error("{0}")]
    Tenant(String),
    /// The tenant could not be reached, or the run was cancelled.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
}

/// What a rule's deploy should do (its status' strategy).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// `PREVIEW` or `RELEASE`: the rule is created or updated, enabled.
    Active,
    /// `DISABLEMENT`: the rule is created or updated, disabled.
    Disablement,
    /// `DELETION`: the rule is deleted.
    Deletion,
}

/// One rule as deploy and the live check take it.
#[derive(Clone, Debug, PartialEq)]
pub struct ElasticRule {
    /// Its UUID, Kibana's `rule_id`.
    pub rule_id: String,
    /// Its name.
    pub name: String,
    /// What its deploy does: create or update it, enabled or disabled, or
    /// delete it.
    pub strategy: Strategy,
    /// Its `elastic` block, as the model dumps it (`by_alias`, nulls kept).
    pub block: Json,
    /// The rule deploy creates (`compile_rule`), from `opentide-compile`.
    pub payload: Json,
}

/// What deploying one rule did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Deployed {
    /// It was not there and was created (`POST`).
    Created,
    /// It was there and was replaced (`PUT`), the remote's fields kept.
    Updated,
    /// It was there as the rule has it ([`holds`]): nothing was written
    /// (#1711).
    Unchanged,
    /// Its type changed: it was deleted and created again.
    Recreated,
    /// It was deleted.
    Deleted,
    /// A delete found the rule gone already: Kibana's own "rule not found"
    /// (`RULE_GONE`).
    Gone,
    /// Nothing was sent: it had to be deleted, to go or to change its type,
    /// and must stay (#4756).
    Kept(delete::Refusal),
    /// It failed; the rest of the batch goes on.
    Failed {
        /// The log event (`create_elastic_rule_failed`).
        event: String,
        /// The answer's status, when there was one.
        status: Option<u16>,
        /// Why.
        error: String,
    },
}

/// A deployed rule and the Elasticsearch checks' warnings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeployOutcome {
    /// What happened.
    pub deployed: Deployed,
    /// The checks' warnings (`elasticsearch_check_warning`).
    pub warnings: Vec<String>,
}

/// The Elastic connector.
#[derive(Clone, Copy, Debug, Default)]
pub struct Elastic;

/// Why `find_rules` stopped (UC-4.4b).
#[derive(Debug, thiserror::Error)]
pub enum FindError {
    /// An error status: `Elastic answered HTTP <status> <reason> for <url>`.
    #[error("{0}")]
    Status(String),
    /// A body that is not JSON.
    #[error("{0}")]
    NotJson(String),
    /// The tenant could not be reached.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
}

impl Elastic {
    /// One page of the space's rules:
    /// `GET <kibana>[/s/<space>]/api/detection_engine/rules/_find`.
    ///
    /// # Errors
    ///
    /// An error status, a body that is not JSON, or no answer.
    pub async fn find_rules(
        &self,
        cx: TenantContext<'_>,
        page: i64,
        per_page: i64,
    ) -> Result<Json, FindError> {
        let client = client(cx)?;
        let url = format!(
            "{}/api/detection_engine/rules/_find?{}",
            client.kibana_base,
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs([
                    ("page", page.to_string().as_str()),
                    ("per_page", per_page.to_string().as_str()),
                ])
                .finish()
        );
        let answer = client
            .call(cx, crate::transport::Method::GET, &url, None, false)
            .await?;
        // A 3xx is an error too: a redirect the client could not follow.
        if !(200..300).contains(&answer.status) {
            return Err(FindError::Status(http_error_text(&answer, &url)));
        }
        serde_json::from_slice(&answer.body)
            .map_err(|error| FindError::NotJson(format!("the response is not JSON: {error}")))
    }
}

/// The tenant's addresses and key.
pub(crate) struct Client {
    pub(crate) kibana_base: String,
    pub(crate) elasticsearch: String,
    pub(crate) space: String,
    api_key: Option<String>,
}

pub(crate) fn client(cx: TenantContext<'_>) -> Result<Client, ConnectorError> {
    let text = |key: &str| -> Result<String, ConnectorError> {
        match cx.tenant.setup.get(key) {
            Some(Credential::Value(secret)) => Ok(secret.expose().to_owned()),
            Some(Credential::Placeholder { .. }) => cx.tenant.secret(key).map(|_| String::new()),
            None => Ok(String::new()),
        }
    };
    let kibana = text("url")?.trim_end_matches('/').to_owned();
    let elasticsearch = text("elasticsearch_url")?.trim_end_matches('/').to_owned();
    let space = Some(text("space")?)
        .filter(|space| !space.is_empty())
        .unwrap_or_else(|| "default".to_owned());
    let api_key = Some(text("api_key")?).filter(|key| !key.is_empty());
    let kibana_base = if space == "default" {
        kibana
    } else {
        format!("{kibana}/s/{}", seg(&cx.tenant.label, &space)?)
    };
    Ok(Client {
        kibana_base,
        elasticsearch,
        space,
        api_key,
    })
}

impl Client {
    async fn call(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        url: &str,
        body: Option<&Json>,
        xsrf: bool,
    ) -> Result<Answer, ConnectorError> {
        self.call_for(cx, method, url, body, xsrf, None, !xsrf)
            .await
    }

    /// [`Client::call`], with the request's own *timeout* when it has one (a
    /// rule preview outlives the tenant's, `backtest::elastic`), and with
    /// *retries* naming whether the transport may send a read again on a 408,
    /// 429 or gateway answer (a backtest leaves that to its pacer).
    #[expect(
        clippy::too_many_arguments,
        reason = "`call` plus the two options only a backtest sets"
    )]
    pub(crate) async fn call_for(
        &self,
        cx: TenantContext<'_>,
        method: crate::transport::Method,
        url: &str,
        body: Option<&Json>,
        xsrf: bool,
        timeout: Option<std::time::Duration>,
        retries: bool,
    ) -> Result<Answer, ConnectorError> {
        let mut builder = cx
            .http
            .request(method, url)
            .header("Accept", "application/json")
            .header("Content-Type", "application/json")
            .header("elastic-api-version", API_VERSION);
        if let Some(key) = &self.api_key {
            builder = builder.secret_header("Authorization", format!("ApiKey {key}"));
        }
        if xsrf {
            builder = builder.header("kbn-xsrf", "true");
        } else {
            // Elasticsearch is only read: its checks and searches (`POST
            // /_query`, `_search`, `_eql/search` among them) write no rule
            // (`HttpClient::writes_taken`), so sending one twice is safe: a
            // 408, a 429 or a gateway's 502, 503 or 504 is sent again
            // (`crate::retry`, #3425).
            builder = builder.read_only();
            builder = if retries {
                builder.idempotent()
            } else {
                // Not even a `GET` is sent again by the transport: the caller
                // owns the resends.
                builder.not_idempotent()
            };
        }
        if let Some(timeout) = timeout {
            builder = builder.timeout(timeout);
        }
        if let Some(body) = body {
            builder =
                builder.body(
                    serde_json::to_vec(body).map_err(|error| ConnectorError::Setup {
                        platform: PLATFORM.into(),
                        tenant: cx.tenant.label.tenant.clone(),
                        message: format!("the request body cannot be written: {error}"),
                    })?,
                );
        }
        crate::answer::exchange(cx, builder).await
    }

    fn rules(&self) -> String {
        format!("{}/api/detection_engine/rules", self.kibana_base)
    }

    fn rule_query(&self, rule_id: &str) -> String {
        format!(
            "{}?{}",
            self.rules(),
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs([("rule_id", rule_id)])
                .finish()
        )
    }

    /// `get_rule`: `GET` the rule by its `rule_id`.
    async fn get_rule(
        &self,
        cx: TenantContext<'_>,
        rule_id: &str,
    ) -> Result<Answer, ConnectorError> {
        self.call(
            cx,
            crate::transport::Method::GET,
            &self.rule_query(rule_id),
            None,
            false,
        )
        .await
    }

    /// `create_rule`: `POST` the payload to the rules endpoint.
    async fn create_rule(
        &self,
        cx: TenantContext<'_>,
        payload: &Json,
    ) -> Result<Answer, ConnectorError> {
        self.call(
            cx,
            crate::transport::Method::POST,
            &self.rules(),
            Some(payload),
            true,
        )
        .await
    }

    /// `update_rule`: `PUT`, with `rule_id` in the query when the payload has one.
    async fn update_rule(
        &self,
        cx: TenantContext<'_>,
        payload: &Json,
    ) -> Result<Answer, ConnectorError> {
        let url = match payload.get("rule_id").filter(|id| id.is_filled()) {
            Some(id) => self.rule_query(&Json::to_text(id)),
            None => self.rules(),
        };
        self.call(cx, crate::transport::Method::PUT, &url, Some(payload), true)
            .await
    }

    /// `delete_rule`: `DELETE` the rule *permit* is for, by its `rule_id`.
    async fn delete_rule(
        &self,
        cx: TenantContext<'_>,
        permit: DeletePermit,
    ) -> Result<Answer, ConnectorError> {
        self.call(
            cx,
            crate::transport::Method::DELETE,
            &self.rule_query(&permit.spend()),
            None,
            true,
        )
        .await
    }

    /// Where `preview_rule` posts: the space's prefix included.
    pub(crate) fn preview_url(&self) -> String {
        format!("{}/api/detection_engine/rules/preview", self.kibana_base)
    }

    /// *text*, said by *answer*, as a refusal may quote it: the request's
    /// credentials and this tenant's API key masked by `***`.
    pub(crate) fn quotable(&self, answer: &Answer, text: &str) -> String {
        let keyed = match &self.api_key {
            Some(key) => opentide_core::mask::mask_secrets(text, &[key.as_str()], "***"),
            None => text.to_owned(),
        };
        answer.credentials.mask_text(&keyed)
    }

    /// `preview_rule`: the payload with `invocationCount` and `timeframeEnd`.
    pub(crate) async fn preview_rule(
        &self,
        cx: TenantContext<'_>,
        payload: &Json,
        invocation_count: i64,
        timeframe_end: &str,
        timeout: Option<std::time::Duration>,
    ) -> Result<Answer, ConnectorError> {
        let mut body = payload.as_object().cloned().unwrap_or_default();
        body.insert("invocationCount".into(), Json::Int(invocation_count));
        body.insert("timeframeEnd".into(), Json::Str(timeframe_end.to_owned()));
        let url = self.preview_url();
        self.call_for(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&Json::Object(body)),
            true,
            timeout,
            false,
        )
        .await
    }

    /// The data view *id* from Kibana.
    pub(crate) async fn data_view(
        &self,
        cx: TenantContext<'_>,
        id: &str,
    ) -> Result<Answer, ConnectorError> {
        let url = format!(
            "{}/api/data_views/data_view/{}",
            self.kibana_base,
            seg(&cx.tenant.label, id)?
        );
        self.call(cx, crate::transport::Method::GET, &url, None, false)
            .await
    }

    /// [`Client::data_view`] for a backtest: sent once. The transport does not
    /// resend it on a 408, 429 or gateway answer, which the executor's pacer
    /// would not count; the answer is the caller's to read.
    pub(crate) async fn data_view_once(
        &self,
        cx: TenantContext<'_>,
        id: &str,
    ) -> Result<Answer, ConnectorError> {
        let url = format!(
            "{}/api/data_views/data_view/{}",
            self.kibana_base,
            seg(&cx.tenant.label, id)?
        );
        self.call_for(
            cx,
            crate::transport::Method::GET,
            &url,
            None,
            false,
            None,
            false,
        )
        .await
    }

    pub(crate) fn es(&self, endpoint: &str) -> String {
        format!("{}{endpoint}", self.elasticsearch)
    }

    /// `esql_query`: `POST` *query* to Elasticsearch's `/_query`.
    async fn esql_query(
        &self,
        cx: TenantContext<'_>,
        query: &str,
    ) -> Result<Answer, ConnectorError> {
        let mut body = Object::new();
        body.insert("query".into(), Json::Str(query.to_owned()));
        self.call(
            cx,
            crate::transport::Method::POST,
            &self.es("/_query"),
            Some(&Json::Object(body)),
            false,
        )
        .await
    }

    /// `resolve_index`: `GET /_resolve/index/<pattern>`; a pattern that matches
    /// nothing is not an error.
    async fn resolve_index(
        &self,
        cx: TenantContext<'_>,
        pattern: &str,
    ) -> Result<Answer, ConnectorError> {
        let url = self.es(&format!(
            "/_resolve/index/{}?ignore_unavailable=true&allow_no_indices=true",
            seg(&cx.tenant.label, pattern)?
        ));
        self.call(cx, crate::transport::Method::GET, &url, None, false)
            .await
    }

    /// `field_caps`: `GET /<sources>/_field_caps` for *fields*; missing indices
    /// are not an error.
    async fn field_caps(
        &self,
        cx: TenantContext<'_>,
        sources: &str,
        fields: &[String],
    ) -> Result<Answer, ConnectorError> {
        let query = url::form_urlencoded::Serializer::new(String::new())
            .append_pair("fields", &fields.join(","))
            .append_pair("ignore_unavailable", "true")
            .append_pair("allow_no_indices", "true")
            .finish();
        let url = self.es(&format!(
            "/{}/_field_caps?{query}",
            seg(&cx.tenant.label, sources)?
        ));
        self.call(cx, crate::transport::Method::GET, &url, None, false)
            .await
    }
}

// ---- small readers of a block ----

/// The block's *key*, or *default* only when the key is missing.
fn get_or<'j>(block: &'j Json, key: &str, default: &'j Json) -> &'j Json {
    block.get(key).unwrap_or(default)
}

/// `block`'s object at `key`, when it is a non-empty object.
fn object_or_empty<'j>(block: &'j Json, key: &str) -> Option<&'j Object> {
    block
        .get(key)
        .filter(|value| value.is_filled())
        .and_then(Json::as_object)
}

/// The non-empty items, each once, in their first order.
fn distinct_non_empty(items: Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for item in items {
        if !item.is_empty() && !out.contains(&item) {
            out.push(item);
        }
    }
    out
}

/// The first line of an Elasticsearch error's text, shortened: the rest is a
/// stack trace.
fn first_line(text: &str) -> String {
    crate::drift::shorten(text.lines().next().unwrap_or_default().trim())
}

fn tenant_error(action: &str, status: u16) -> ElasticError {
    ElasticError::Tenant(format!("Elasticsearch {action} failed: HTTP {status}"))
}

/// The query of the filter a compiled body holds its exclusions in, the last
/// of its `filters` with the alias the compiler gives it.
fn exclusion_query(payload: &Json) -> Option<&Json> {
    let Some(Json::Array(filters)) = payload.get("filters") else {
        return None;
    };
    filters
        .iter()
        .rev()
        .find(|filter| {
            filter
                .get("meta")
                .and_then(|meta| meta.get("alias"))
                .and_then(Json::as_str)
                == Some("opentide exclusions")
        })?
        .get("query")
}

/// Whether an index pattern is a remote cluster's (`cluster:index`, also
/// excluded): a `:` that is not the `::` of `index::selector`, before any date
/// math, which may hold one.
fn is_remote(pattern: &str) -> bool {
    let name = pattern.split('<').next().unwrap_or_default();
    name.split("::").next().unwrap_or_default().contains(':')
}

/// A count of the answer's `_shards`.
fn shards_of(data: &Json, count: &str) -> Option<i64> {
    data.get("_shards")
        .and_then(|shards| shards.get(count))
        .and_then(Json::as_i64)
}

/// The failure of an exclusion filter Elasticsearch answered `valid: false`:
/// the indices that refuse it, the first reason, and what to write instead.
fn exclusions_refused(data: &Json) -> String {
    let explanations = match data.get("explanations") {
        Some(Json::Array(explanations)) => explanations.as_slice(),
        _ => &[],
    };
    let refused: Vec<&Json> = explanations
        .iter()
        .filter(|explanation| explanation.get("valid").and_then(Json::as_bool) == Some(false))
        .collect();
    // One explanation a shard: an index is named once.
    let indices = distinct_non_empty(
        refused
            .iter()
            .filter_map(|explanation| explanation.get("index").and_then(Json::as_str))
            .map(str::to_owned)
            .collect(),
    );
    let named = match indices.as_slice() {
        [] => String::new(),
        [one] => format!(" on index {one}"),
        several => {
            let (named, more) = several.split_at(several.len().min(3));
            let more = match more.len() {
                0 => String::new(),
                count => format!(" and {count} more"),
            };
            format!(" on indices {}{more}", named.join(", "))
        }
    };
    let reason = refused
        .iter()
        .find_map(|explanation| explanation.get("error"))
        .or_else(|| data.get("error"))
        .and_then(Json::as_str)
        .map(|error| first_line(without_class(error)))
        .filter(|reason| !reason.is_empty())
        .unwrap_or_else(|| "it refused the filter".into());
    format!(
        "Elasticsearch cannot run the rule's exclusions{named}: {}. On a field that isn't a \
         keyword, `is` takes a value of the field's type (a number or boolean without quotes, an \
         IPv4 address, a date without a time), and contains, starts_with and ends_with need a \
         keyword field.",
        reason.trim_end_matches('.')
    )
}

/// An error without the Java class name it starts with.
fn without_class(error: &str) -> &str {
    match error.split_once(": ") {
        Some((class, rest))
            if class.contains('.') && class.ends_with("Exception") && !class.contains(' ') =>
        {
            rest
        }
        _ => error,
    }
}

/// The error's type, its reason and its text.
fn error_payload(answer: &Answer) -> (String, String, String) {
    let text = answer.text();
    let json_type = answer
        .content_type
        .as_deref()
        .is_some_and(|kind| kind.starts_with("application/json"));
    if !json_type {
        return (String::new(), text.clone(), text);
    }
    let Some(data) = answer.quotable_json() else {
        return (String::new(), text.clone(), text);
    };
    let empty = Json::Object(Object::new());
    let error = match &data {
        Json::Object(_) => get_or(&data, "error", &empty),
        _ => &empty,
    };
    if error.as_object().is_none() {
        return (String::new(), text.clone(), text);
    }
    let kind = error
        .get("type")
        .filter(|value| value.is_filled())
        .map(Json::to_text)
        .unwrap_or_default();
    let reason = error
        .get("reason")
        .filter(|value| value.is_filled())
        .map_or_else(|| text.clone(), Json::to_text);
    (kind, reason, error.to_compact())
}

/// The fields' capabilities, or the warning that the sources hold nothing.
enum Caps {
    Fields(Fields),
    NotOnboarded,
}

/// What the ES|QL pre-flight answers: its `columns`, as the JSON they are
/// (the checks read their `name`).
#[derive(Default, Deserialize)]
struct PreflightAnswer {
    #[serde(default, deserialize_with = "lenient")]
    columns: Vec<Json>,
}

/// What `_resolve/index` answers: what the sources match.
#[derive(Default, Deserialize)]
struct ResolvedAnswer {
    #[serde(default)]
    indices: Member,
    #[serde(default)]
    aliases: Member,
    #[serde(default)]
    data_streams: Member,
}

impl ResolvedAnswer {
    /// Whether the sources match an index, an alias or a data stream.
    fn holds_any(&self) -> bool {
        [&self.indices, &self.aliases, &self.data_streams]
            .into_iter()
            .any(|found| found.get().is_some_and(Json::is_filled))
    }
}

/// What `_field_caps` answers: the `indices` it covers and the `fields` it
/// found.
#[derive(Default, Deserialize)]
struct FieldCapsAnswer {
    /// A list of indices, empty when the sources hold none.
    #[serde(default, deserialize_with = "lenient")]
    indices: Option<Vec<IgnoredAny>>,
    #[serde(default, deserialize_with = "crate::reply::object")]
    fields: Fields,
}

/// The capabilities of each field, by field name.
type Fields = std::collections::BTreeMap<String, TypeCaps>;

/// One field's capabilities, by the type it has (`keyword`, `date`).
#[derive(Deserialize)]
#[serde(untagged)]
enum TypeCaps {
    /// An object: a capability object for each type.
    Kinds(std::collections::BTreeMap<String, Lenient<Obj<Capability>>>),
    /// Anything else: the field is found, with no type.
    Other(IgnoredAny),
}

/// What a field can do as one type.
#[derive(Default, Deserialize)]
struct Capability {
    #[serde(default, rename = "type", deserialize_with = "lenient")]
    kind: Option<String>,
    #[serde(default, deserialize_with = "lenient")]
    searchable: bool,
    #[serde(default, deserialize_with = "lenient")]
    aggregatable: bool,
}

impl TypeCaps {
    /// Whether the field is `searchable` as any type.
    fn searchable(&self) -> bool {
        self.any(|cap| cap.searchable)
    }

    /// Whether the field is `aggregatable` as any type.
    fn aggregatable(&self) -> bool {
        self.any(|cap| cap.aggregatable)
    }

    /// Whether the field is a date: a type named `date` or `date_nanos`, or a
    /// capability whose `type` is one.
    fn is_date(&self) -> bool {
        const DATES: [&str; 2] = ["date", "date_nanos"];
        match self {
            Self::Kinds(kinds) => kinds.iter().any(|(kind, cap)| {
                DATES.contains(&kind.as_str())
                    || cap
                        .0
                        .0
                        .kind
                        .as_deref()
                        .is_some_and(|kind| DATES.contains(&kind))
            }),
            Self::Other(_) => false,
        }
    }

    /// The types it has, in order of their names; `unknown` when it has none.
    fn found(&self) -> String {
        match self {
            Self::Kinds(kinds) if !kinds.is_empty() => kinds
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>()
                .join(", "),
            _ => "unknown".to_owned(),
        }
    }

    fn any(&self, flag: impl Fn(&Capability) -> bool) -> bool {
        match self {
            Self::Kinds(kinds) => kinds.values().any(|cap| flag(&cap.0.0)),
            Self::Other(_) => false,
        }
    }
}

async fn read_caps(
    client: &Client,
    cx: TenantContext<'_>,
    sources: &str,
    fields: &[String],
    failed: impl FnOnce(u16, String) -> String,
) -> Result<Caps, ElasticError> {
    let answer = client.field_caps(cx, sources, fields).await?;
    if matches!(answer.status, 401 | 403) {
        return Err(tenant_error("_field_caps", answer.status));
    }
    if answer.status != 200 {
        return Err(ElasticError::Rule(failed(answer.status, answer.text())));
    }
    let data: FieldCapsAnswer = read_answer(&answer, cx, "_field_caps")?;
    if matches!(data.indices, Some(indices) if indices.is_empty()) {
        return Ok(Caps::NotOnboarded);
    }
    Ok(Caps::Fields(data.fields))
}

/// The answer of a 200 to *what* read as the object type `T`; a body that is
/// not JSON (a proxy's page, a truncated answer) is the tenant's refusal,
/// never an empty answer (#1936).
fn read_answer<T>(answer: &Answer, cx: TenantContext<'_>, what: &str) -> Result<T, ConnectorError>
where
    T: DeserializeOwned + Default,
{
    answer.read::<T>().ok_or_else(|| {
        let tenant = &cx.tenant.label.tenant;
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!("Elastic answered {what} on {tenant} with a body that is not JSON"),
            answer.not_json_detail(),
        )
    })
}

impl Elastic {
    /// `resolve_rule_sources`: the index patterns of a rule, and whether it
    /// names them itself (a data view is looked up in Kibana).
    async fn resolve_rule_sources(
        client: &Client,
        cx: TenantContext<'_>,
        block: &Json,
        setup_index: &[String],
    ) -> Result<(Option<String>, bool), ElasticError> {
        let query_type = Json::Str("query".into());
        let rule_type = get_or(block, "type", &query_type);
        if rule_type.as_str() == Some("machine_learning") {
            return Ok((None, false));
        }
        if rule_type.as_str() == Some("esql") {
            let query = block
                .get("query")
                .filter(|q| q.is_filled())
                .map(Json::to_text)
                .unwrap_or_default();
            let sources = esql_sources(&query);
            let explicit = !sources.is_empty();
            return Ok((explicit.then_some(sources), explicit));
        }
        if let Some(view) = block.get("data_view_id").filter(|id| id.is_filled()) {
            let view = Json::to_text(view);
            let answer = client.data_view(cx, &view).await?;
            if matches!(answer.status, 401 | 403) {
                return Err(ElasticError::Tenant(format!(
                    "Kibana data_view '{view}' lookup failed: HTTP {}",
                    answer.status
                )));
            }
            if answer.status != 200 {
                return Err(ElasticError::Rule(format!(
                    "Data view '{view}' lookup failed (HTTP {})",
                    answer.status
                )));
            }
            let data: DataViewAnswer = read_answer(&answer, cx, "the data view lookup")?;
            return Ok((data.title(), true));
        }
        if block.get("index").is_some_and(Json::is_filled) {
            return Ok((Some(texts(block.get("index")).join(",")), true));
        }
        if !setup_index.is_empty() {
            return Ok((Some(setup_index.join(",")), true));
        }
        Ok((None, false))
    }

    /// The query with `| LIMIT 0`; its columns.
    async fn esql_preflight(
        client: &Client,
        cx: TenantContext<'_>,
        query: &str,
        warnings: &mut Vec<String>,
    ) -> Result<Vec<Json>, ElasticError> {
        let preflight = format!("{}\n| LIMIT 0", query.trim_end());
        let answer = client.esql_query(cx, &preflight).await?;
        if matches!(answer.status, 401 | 403) {
            return Err(tenant_error("_query", answer.status));
        }
        if answer.status == 200 {
            let data: PreflightAnswer = read_answer(&answer, cx, "the ES|QL pre-flight")?;
            return Ok(data.columns);
        }
        let (kind, reason, blob) = error_payload(&answer);
        if kind == "parsing_exception" || blob.contains("parsing_exception") {
            return Err(ElasticError::Rule(format!(
                "ES|QL parsing exception: {reason}"
            )));
        }
        if kind == "verification_exception" || blob.contains("verification_exception") {
            let sources = esql_sources(query);
            if !sources.is_empty() {
                let resolved = client.resolve_index(cx, &sources).await?;
                if matches!(resolved.status, 401 | 403) {
                    return Err(tenant_error("_resolve/index", resolved.status));
                }
                if resolved.status == 200 {
                    let data: ResolvedAnswer = read_answer(&resolved, cx, "_resolve/index")?;
                    if !data.holds_any() {
                        warnings.push(format!("ES|QL sources not onboarded yet: {sources}"));
                        return Ok(Vec::new());
                    }
                }
            }
            return Err(ElasticError::Rule(format!(
                "ES|QL verification exception: {reason}"
            )));
        }
        Err(ElasticError::Rule(format!(
            "ES|QL pre-flight failed (HTTP {}): {reason}",
            answer.status
        )))
    }

    /// The pre-flight and mapping checks of a rule block, and the check that
    /// Elasticsearch runs the exclusion filter of *payload*, the compiled body
    /// that is sent; returns the warnings, fails on the rule or the tenant.
    pub async fn checks(
        &self,
        cx: TenantContext<'_>,
        block: &Json,
        payload: &Json,
        setup_index: &[String],
    ) -> Result<Vec<String>, ElasticError> {
        self.checks_of(cx, block, payload, setup_index, false).await
    }

    /// [`Elastic::checks`] and the syntax check of the rule's Lucene queries
    /// (`validate query --live`): Kibana's preview raises no error for a
    /// Lucene query Elasticsearch refuses (#4011), so Elasticsearch is asked.
    /// A deploy does not send it.
    pub async fn live_checks(
        &self,
        cx: TenantContext<'_>,
        block: &Json,
        payload: &Json,
        setup_index: &[String],
    ) -> Result<Vec<String>, ElasticError> {
        self.checks_of(cx, block, payload, setup_index, true).await
    }

    async fn checks_of(
        &self,
        cx: TenantContext<'_>,
        block: &Json,
        payload: &Json,
        setup_index: &[String],
        lucene: bool,
    ) -> Result<Vec<String>, ElasticError> {
        let client = client(cx)?;
        let mut warnings = Vec::new();
        let query_type = Json::Str("query".into());
        let rule_type = get_or(block, "type", &query_type).clone();
        let mut esql_columns: Option<Vec<Json>> = None;
        if rule_type.as_str() == Some("esql") && block.get("query").is_some_and(Json::is_filled) {
            let query = block.get("query").map(Json::to_text).unwrap_or_default();
            esql_columns = Some(Self::esql_preflight(&client, cx, &query, &mut warnings).await?);
        }
        let resolved = Self::resolve_rule_sources(&client, cx, block, setup_index).await?;
        if lucene {
            Self::lucene_syntax(&client, cx, block, &mut warnings, &resolved).await?;
        }
        Self::aggregation_fields(
            &client,
            cx,
            block,
            esql_columns.as_deref(),
            &mut warnings,
            &resolved,
        )
        .await?;
        Self::timestamp_fields(&client, cx, block, &mut warnings, &resolved).await?;
        Self::threat_match_fields(&client, cx, block, &mut warnings, &resolved).await?;
        Self::exclusion_filter(&client, cx, payload, &mut warnings, &resolved).await?;
        Ok(warnings)
    }

    /// The check that Elasticsearch parses each Lucene query of the rule: its
    /// event query (`language: lucene`, on a `query`, `threshold`, `new_terms`
    /// or `threat_match` rule) and an indicator match's `threat.query`
    /// (`threat.language: lucene`). `POST <sources>/_validate/query` with a
    /// `query_string` query, which is what Kibana sends a Lucene query as.
    async fn lucene_syntax(
        client: &Client,
        cx: TenantContext<'_>,
        block: &Json,
        warnings: &mut Vec<String>,
        resolved: &(Option<String>, bool),
    ) -> Result<(), ElasticError> {
        let query_type = Json::Str("query".into());
        let rule_type = get_or(block, "type", &query_type)
            .as_str()
            .unwrap_or("query");
        if !matches!(
            rule_type,
            "query" | "threshold" | "new_terms" | "threat_match"
        ) {
            return Ok(());
        }
        let lucene_of = |holder: &Json| -> Option<String> {
            (holder.get("language").and_then(Json::as_str) == Some("lucene"))
                .then(|| holder.get("query").filter(|query| query.is_filled()))
                .flatten()
                .map(Json::to_text)
        };
        let sources_of = |sources: Option<&str>| -> String {
            sources
                .filter(|sources| !sources.is_empty())
                .unwrap_or("*")
                .to_owned()
        };
        let mut queries: Vec<(&str, String, String)> = Vec::new();
        if let Some(query) = lucene_of(block) {
            queries.push(("Lucene query", query, sources_of(resolved.0.as_deref())));
        }
        if rule_type == "threat_match"
            && let Some(threat) = block.get("threat").filter(|threat| threat.is_filled())
            && let Some(query) = lucene_of(threat)
        {
            let index = texts(threat.get("index")).join(",");
            queries.push((
                "Threat indicator Lucene query",
                query,
                sources_of(Some(&index)),
            ));
        }
        for (label, query, sources) in queries {
            Self::validate_lucene(client, cx, label, query, &sources, warnings).await?;
        }
        Ok(())
    }

    /// One Lucene query of a rule, `label`led, parsed by Elasticsearch on
    /// `sources` ([`Elastic::lucene_syntax`]).
    async fn validate_lucene(
        client: &Client,
        cx: TenantContext<'_>,
        label: &str,
        query: String,
        sources: &str,
        warnings: &mut Vec<String>,
    ) -> Result<(), ElasticError> {
        let payload = object(vec![(
            "query",
            object(vec![(
                "query_string",
                object(vec![
                    ("query", Json::Str(query)),
                    ("analyze_wildcard", Json::Bool(true)),
                ]),
            )]),
        )]);
        let data = Self::validate_query(client, cx, label, sources, "", &payload).await?;
        if data.get("valid").and_then(Json::as_bool) == Some(false) {
            let reason = match data.get("explanations") {
                Some(Json::Array(explanations)) => explanations
                    .iter()
                    .find_map(|explanation| explanation.get("error").and_then(Json::as_str))
                    .map(first_line)
                    .unwrap_or_default(),
                _ => String::new(),
            };
            return Err(ElasticError::Rule(format!(
                "{label} is not valid for sources {sources}: {}",
                if reason.is_empty() {
                    "Elasticsearch refused it".to_owned()
                } else {
                    reason
                }
            )));
        }
        if shards_of(&data, "total") == Some(0) {
            warnings.push(format!(
                "{label} syntax not checked: sources not onboarded yet: {sources}"
            ));
        }
        Ok(())
    }

    /// `POST <sources>/_validate/query?explain=true` with *body*, *flags*
    /// added to the URL: the answer of a 200. *label* names what was checked.
    async fn validate_query(
        client: &Client,
        cx: TenantContext<'_>,
        label: &str,
        sources: &str,
        flags: &str,
        body: &Json,
    ) -> Result<Json, ElasticError> {
        let url = client.es(&format!(
            "/{}/_validate/query?explain=true&ignore_unavailable=true&allow_no_indices=true{flags}",
            seg(&cx.tenant.label, sources)?
        ));
        let answer = client
            .call(cx, crate::transport::Method::POST, &url, Some(body), false)
            .await?;
        match answer.status {
            401 | 403 => return Err(tenant_error("_validate/query", answer.status)),
            // A query Elasticsearch cannot parse is answered `valid: false`
            // (with `explain`, why); an answer of 400 is the same refusal.
            400 => {
                let (_, reason, _) = error_payload(&answer);
                return Err(ElasticError::Rule(format!(
                    "{label} is not valid: {}",
                    first_line(&reason)
                )));
            }
            200 => {}
            status => {
                return Err(ElasticError::Rule(format!(
                    "{label} check failed (HTTP {status}): {}",
                    answer.text()
                )));
            }
        }
        Ok(read_answer(&answer, cx, "_validate/query")?)
    }

    /// The check that Elasticsearch runs the rule's exclusions: the query of
    /// the filter deploy sends, on every shard of the rule's sources. Kibana
    /// creates a rule whose search then fails on the index that cannot run it.
    /// An `esql` rule has none: the pre-flight covers its query.
    async fn exclusion_filter(
        client: &Client,
        cx: TenantContext<'_>,
        payload: &Json,
        warnings: &mut Vec<String>,
        resolved: &(Option<String>, bool),
    ) -> Result<(), ElasticError> {
        let Some(query) = exclusion_query(payload) else {
            return Ok(());
        };
        let Some(sources) = resolved.0.as_deref().filter(|s| !s.is_empty()) else {
            warnings.push(
                "exclusions check skipped: rule has no explicit index, data_view_id, or tenant index"
                    .into(),
            );
            return Ok(());
        };
        // `_validate/query` does not answer for a remote cluster.
        let (remote, local): (Vec<&str>, Vec<&str>) = sources
            .split(',')
            .map(str::trim)
            .filter(|source| !source.is_empty())
            .partition(|source| is_remote(source));
        if !remote.is_empty() {
            warnings.push(format!(
                "exclusions not checked on remote clusters: {}",
                remote.join(",")
            ));
        }
        // Exclusion patterns alone name no index.
        if local.iter().all(|source| source.starts_with('-')) {
            return Ok(());
        }
        let local = local.join(",");
        let body = object(vec![("query", query.clone())]);
        let data = Self::validate_query(
            client,
            cx,
            "Exclusion filter",
            &local,
            "&all_shards=true",
            &body,
        )
        .await?;
        match data.get("valid").and_then(Json::as_bool) {
            Some(false) => return Err(ElasticError::Rule(exclusions_refused(&data))),
            Some(true) => {}
            None => warnings.push(format!(
                "exclusions not checked: Elasticsearch did not say whether they run on sources: {local}"
            )),
        }
        if shards_of(&data, "total") == Some(0) {
            warnings.push(format!(
                "exclusions not checked: sources not onboarded yet: {local}"
            ));
        }
        if let Some(failed @ 1..) = shards_of(&data, "failed") {
            warnings.push(format!(
                "exclusions not checked on {failed} shards that did not answer, sources: {local}"
            ));
        }
        Ok(())
    }

    /// The check that the fields a rule aggregates on exist and can be aggregated.
    async fn aggregation_fields(
        client: &Client,
        cx: TenantContext<'_>,
        block: &Json,
        esql_columns: Option<&[Json]>,
        warnings: &mut Vec<String>,
        resolved: &(Option<String>, bool),
    ) -> Result<(), ElasticError> {
        let mut fields: Vec<String> = Vec::new();
        let suppression = object_or_empty(block, "suppression");
        let group_by = suppression
            .and_then(|s| s.get("group_by"))
            .filter(|g| g.is_filled());
        fields.extend(texts(group_by));
        if let Some(threshold) = object_or_empty(block, "threshold") {
            match threshold.get("field").filter(|f| f.is_filled()) {
                Some(Json::Array(items)) => fields.extend(items.iter().map(Json::to_text)),
                Some(other) => fields.push(Json::to_text(other)),
                None => {}
            }
            if let Some(cardinality) = threshold.get("cardinality").and_then(Json::as_object)
                && let Some(field) = cardinality.get("field").filter(|f| f.is_filled())
            {
                fields.push(Json::to_text(field));
            }
        }
        if let Some(new_terms) = object_or_empty(block, "new_terms") {
            fields.extend(texts(new_terms.get("fields").filter(|f| f.is_filled())));
        }
        let fields = distinct_non_empty(fields);
        if fields.is_empty() {
            return Ok(());
        }
        if block.get("type").and_then(Json::as_str) == Some("esql") {
            let group_by = texts(group_by);
            if let (false, Some(columns)) = (group_by.is_empty(), esql_columns) {
                let mut names: Vec<String> = columns
                    .iter()
                    .filter_map(|column| column.get("name").map(Json::to_text))
                    .collect();
                if names.is_empty() {
                    return Ok(());
                }
                names.sort();
                names.dedup();
                for field in &group_by {
                    if !names.contains(field) {
                        return Err(ElasticError::Rule(format!(
                            "ES|QL suppression group_by field '{field}' not in query columns: {}",
                            names.join(", ")
                        )));
                    }
                }
            }
            return Ok(());
        }
        let (sources, explicit) = resolved;
        if !explicit {
            warnings.push(
                "aggregation field check skipped: rule has no explicit index, data_view_id, or tenant index"
                    .into(),
            );
            return Ok(());
        }
        let Some(sources) = sources.as_deref().filter(|s| !s.is_empty()) else {
            return Ok(());
        };
        let caps = read_caps(client, cx, sources, &fields, |status, text| {
            format!("Aggregation field check failed (HTTP {status}): {text}")
        })
        .await?;
        let Caps::Fields(caps) = caps else {
            warnings.push(format!("aggregation sources not onboarded yet: {sources}"));
            return Ok(());
        };
        for field in &fields {
            let Some(type_caps) = caps.get(field) else {
                return Err(ElasticError::Rule(format!(
                    "Field '{field}' not found in mappings for sources: {sources}"
                )));
            };
            if !type_caps.aggregatable() {
                return Err(ElasticError::Rule(format!(
                    "Field '{field}' is not aggregatable in sources: {sources}"
                )));
            }
        }
        Ok(())
    }

    /// The check that the rule's timestamp field exists and is a date.
    async fn timestamp_fields(
        client: &Client,
        cx: TenantContext<'_>,
        block: &Json,
        warnings: &mut Vec<String>,
        resolved: &(Option<String>, bool),
    ) -> Result<(), ElasticError> {
        let overrides = object_or_empty(block, "overrides").and_then(|o| o.get("timestamp"));
        let eql = object_or_empty(block, "eql").and_then(|e| e.get("timestamp_field"));
        let fields = distinct_non_empty(
            [overrides, eql]
                .into_iter()
                .flatten()
                .filter(|field| field.is_filled())
                .map(Json::to_text)
                .filter(|field| field != "@timestamp")
                .collect(),
        );
        if fields.is_empty() {
            return Ok(());
        }
        let Some(sources) = resolved.0.as_deref().filter(|s| !s.is_empty()) else {
            return Ok(());
        };
        let caps = read_caps(client, cx, sources, &fields, |status, text| {
            format!("Timestamp field check failed (HTTP {status}): {text}")
        })
        .await?;
        let Caps::Fields(caps) = caps else {
            warnings.push(format!("timestamp sources not onboarded yet: {sources}"));
            return Ok(());
        };
        for field in &fields {
            let Some(type_caps) = caps.get(field) else {
                warnings.push(format!(
                    "Timestamp field '{field}' not found in mappings yet for sources: {sources}"
                ));
                continue;
            };
            if !type_caps.is_date() {
                let found = type_caps.found();
                return Err(ElasticError::Rule(format!(
                    "Timestamp field '{field}' is not a date/date_nanos field (found: {found}) in sources: {sources}"
                )));
            }
        }
        Ok(())
    }

    /// The check that a rule's fields are searchable on the tenant.
    async fn searchable_fields(
        client: &Client,
        cx: TenantContext<'_>,
        sources: &str,
        fields: &[String],
        label: &str,
        warnings: &mut Vec<String>,
    ) -> Result<(), ElasticError> {
        let caps = read_caps(client, cx, sources, fields, |status, text| {
            format!("{label} field check failed (HTTP {status}): {text}")
        })
        .await?;
        let Caps::Fields(caps) = caps else {
            warnings.push(format!("{label} sources not onboarded yet: {sources}"));
            return Ok(());
        };
        for field in fields {
            let Some(type_caps) = caps.get(field) else {
                warnings.push(format!(
                    "{label} field '{field}' not found in mappings yet for sources: {sources}"
                ));
                continue;
            };
            if !type_caps.searchable() {
                return Err(ElasticError::Rule(format!(
                    "{label} field '{field}' is not searchable in sources: {sources}"
                )));
            }
        }
        Ok(())
    }

    /// The check that the fields an indicator match rule compares exist.
    async fn threat_match_fields(
        client: &Client,
        cx: TenantContext<'_>,
        block: &Json,
        warnings: &mut Vec<String>,
        resolved: &(Option<String>, bool),
    ) -> Result<(), ElasticError> {
        if block.get("type").and_then(Json::as_str) != Some("threat_match") {
            return Ok(());
        }
        let Some(threat) = block.get("threat").and_then(Json::as_object) else {
            return Ok(());
        };
        let mut event_fields = Vec::new();
        let mut indicator_fields = Vec::new();
        if let Some(Json::Array(groups)) = threat.get("mapping") {
            for group in groups {
                if let Some(Json::Array(entries)) = group.get("entries") {
                    for entry in entries.iter().filter(|e| e.as_object().is_some()) {
                        if let Some(field) = entry.get("field").filter(|f| f.is_filled()) {
                            event_fields.push(Json::to_text(field));
                        }
                        if let Some(value) = entry.get("value").filter(|v| v.is_filled()) {
                            indicator_fields.push(Json::to_text(value));
                        }
                    }
                }
            }
        }
        let event_fields = distinct_non_empty(event_fields);
        let indicator_fields = distinct_non_empty(indicator_fields);
        let threat_sources = match threat.get("index") {
            Some(Json::Array(items)) => items
                .iter()
                .filter(|item| item.is_filled())
                .map(Json::to_text)
                .collect::<Vec<_>>()
                .join(","),
            _ => String::new(),
        };
        if !threat_sources.is_empty() && !indicator_fields.is_empty() {
            Self::searchable_fields(
                client,
                cx,
                &threat_sources,
                &indicator_fields,
                "Threat indicator",
                warnings,
            )
            .await?;
        }
        if !event_fields.is_empty()
            && let Some(sources) = resolved.0.as_deref().filter(|s| !s.is_empty())
        {
            Self::searchable_fields(
                client,
                cx,
                sources,
                &event_fields,
                "Threat match event",
                warnings,
            )
            .await?;
        }
        Ok(())
    }

    /// Deploys one rule: deletes it, or runs
    /// its Elasticsearch checks, then creates it, replaces it (keeping the
    /// remote's fields the block leaves out) or, when its type changes,
    /// deletes and creates it. A prebuilt rule is never modified. A 401 or
    /// 403 fails the tenant ([`ElasticError::Tenant`]), and so does a
    /// connection that failed ([`ConnectorError::Unreachable`]: refused, DNS,
    /// TLS, a proxy, or dropped mid-request) on any step, and a gateway's 502,
    /// 503 or 504 in front of Kibana on the lookup or a delete
    /// ([`ConnectorError::Gateway`]): the other rules would only wait on the
    /// same failure. Any other refusal fails the rule ([`Deployed::Failed`]).
    ///
    /// The caller answers for the rule deleted, asked for or to change its
    /// type ([`Clearance::by_caller`]); [`Deployer::deploy`] decides it on
    /// the request's clearance.
    pub async fn deploy_rule(
        &self,
        cx: TenantContext<'_>,
        rule: &ElasticRule,
        setup_index: &[String],
    ) -> Result<DeployOutcome, ElasticError> {
        self.deploy_cleared(cx, rule, setup_index, &Clearance::by_caller())
            .await
    }

    /// [`deploy_rule`](Self::deploy_rule), its deletes decided on
    /// *clearance*: without a permit nothing is sent ([`Deployed::Kept`]).
    /// The rule's `rule_id` is its uuid, the address opentide derives.
    async fn deploy_cleared(
        &self,
        cx: TenantContext<'_>,
        rule: &ElasticRule,
        setup_index: &[String],
        clearance: &Clearance,
    ) -> Result<DeployOutcome, ElasticError> {
        let client = client(cx)?;
        let rule_id = rule.rule_id.as_str();
        let failed = |event: &str, status: Option<u16>, error: String| DeployOutcome {
            deployed: Deployed::Failed {
                event: event.to_owned(),
                status,
                error,
            },
            warnings: Vec::new(),
        };
        if rule.strategy == Strategy::Deletion {
            let permit = match clearance.permit(rule_id, Identity::Proven) {
                Ok(permit) => permit,
                Err(why) => {
                    return Ok(DeployOutcome {
                        deployed: Deployed::Kept(why),
                        warnings: Vec::new(),
                    });
                }
            };
            let answer = match client.delete_rule(cx, permit).await {
                Ok(answer) => answer,
                Err(error @ (ConnectorError::Cancelled | ConnectorError::Unreachable { .. })) => {
                    return Err(error.into());
                }
                Err(error) => {
                    return Ok(failed(
                        "delete_elastic_rule_failed",
                        None,
                        error.to_string(),
                    ));
                }
            };
            return match answer.status {
                200 => Ok(DeployOutcome {
                    deployed: Deployed::Deleted,
                    warnings: Vec::new(),
                }),
                // Kibana's own "rule not found" means the rule is gone
                // already: nothing was deleted, so the sender reports it
                // skipped, not a delete. Any other 404 is the route's (a
                // space that does not exist, a proxy page), and fails the
                // rule below.
                404 if is_rule_not_found(&answer) => Ok(DeployOutcome {
                    // After a copy of the `DELETE` that may have run, that
                    // copy deleted it (#5153).
                    deployed: if answer.earlier_copy_may_have_run {
                        Deployed::Deleted
                    } else {
                        Deployed::Gone
                    },
                    warnings: Vec::new(),
                }),
                401 | 403 => Err(ElasticError::Tenant(http_error_text(
                    &answer,
                    &client.rule_query(rule_id),
                ))),
                status @ 502..=504 => Err(gateway(cx, &answer, status, "a delete")),
                status if !(200..300).contains(&status) => Ok(failed(
                    "delete_elastic_rule_failed",
                    None,
                    http_error_text(&answer, &client.rule_query(rule_id)),
                )),
                _ => Ok(DeployOutcome {
                    deployed: Deployed::Deleted,
                    warnings: Vec::new(),
                }),
            };
        }
        // A disabled rule searches nothing, so its exclusions must not keep it
        // enabled: the check runs when a deploy enables it.
        let searched = match rule.strategy {
            Strategy::Disablement => &Json::Null,
            _ => &rule.payload,
        };
        let warnings = match self.checks(cx, &rule.block, searched, setup_index).await {
            Ok(warnings) => warnings,
            Err(ElasticError::Rule(error)) => {
                return Ok(failed("elasticsearch_checks_failed", None, error));
            }
            Err(other) => return Err(other),
        };
        self.write_rule(cx, &client, (rule, clearance), warnings)
            .await
    }

    /// Creates, replaces or recreates `rule` after its checks raised
    /// `warnings`; one it may not delete (*clearance*) is not recreated.
    async fn write_rule(
        &self,
        cx: TenantContext<'_>,
        client: &Client,
        (rule, clearance): (&ElasticRule, &Clearance),
        warnings: Vec<String>,
    ) -> Result<DeployOutcome, ElasticError> {
        let tenant = cx.tenant.label.tenant.clone();
        let rule_id = rule.rule_id.as_str();
        let with = |deployed: Deployed| DeployOutcome {
            deployed,
            warnings: warnings.clone(),
        };
        let disabled = rule.strategy == Strategy::Disablement;
        let compiled = replaced(&rule.payload, disabled);
        let get = match client.get_rule(cx, rule_id).await {
            Ok(answer) => answer,
            Err(error @ (ConnectorError::Cancelled | ConnectorError::Unreachable { .. })) => {
                return Err(error.into());
            }
            Err(error) => {
                return Ok(with(Deployed::Failed {
                    event: "get_elastic_rule_failed".into(),
                    status: None,
                    error: error.to_string(),
                }));
            }
        };
        tenant_refused_lookup(cx, &get)?;
        if get.status == 404 {
            let answer = match client.create_rule(cx, &compiled).await {
                Ok(answer) => answer,
                Err(error @ (ConnectorError::Cancelled | ConnectorError::Unreachable { .. })) => {
                    return Err(error.into());
                }
                Err(error) => {
                    return Ok(with(Deployed::Failed {
                        event: "create_elastic_rule_failed".into(),
                        status: None,
                        error: error.to_string(),
                    }));
                }
            };
            return Ok(with(
                write_failed(&answer, "create_elastic_rule_failed", &tenant)?
                    .unwrap_or(Deployed::Created),
            ));
        }
        if get.status != 200 {
            return Ok(with(Deployed::Failed {
                event: "get_elastic_rule_failed".into(),
                status: Some(get.status),
                error: kibana_error(&get),
            }));
        }
        let remote = get.json().ok_or_else(|| {
            ElasticError::Connector(ConnectorError::Answer {
                platform: PLATFORM.into(),
                tenant: tenant.clone(),
                address: client.kibana_base.clone(),
                reason: "Kibana answered the rule lookup with a body that is not JSON".into(),
                status: Some(get.status),
            })
        })?;
        if let Some(refused) = refused_origin(&remote) {
            return Ok(with(refused));
        }
        // The tenant holds the rule as a replace would write it: nothing to
        // send (#1711). `opentide drift` asks the same function.
        if unchanged(&remote, &rule.payload, disabled, &rule.block) {
            return Ok(with(Deployed::Unchanged));
        }
        // What a replace sends: the compiled body completed from the tenant.
        let compiled = update_body(&remote, &compiled, &rule.block);
        if remote.get("type") != compiled.get("type") {
            // Made again for every change that uses it, disabled or not.
            let replacing = clearance.clone().on_account_of(Reason::Replaced);
            let permit = match replacing.permit(rule_id, Identity::Proven) {
                Ok(permit) => permit,
                Err(why) => return Ok(with(Deployed::Kept(why))),
            };
            let deleted = client.delete_rule(cx, permit).await?;
            if deleted.status != 404
                && let Some(failed) =
                    write_failed(&deleted, "recreate_elastic_rule_delete_failed", &tenant)?
            {
                return Ok(with(failed));
            }
            let created = client.create_rule(cx, &compiled).await?;
            return Ok(with(
                write_failed(&created, "recreate_elastic_rule_failed", &tenant)?
                    .unwrap_or(Deployed::Recreated),
            ));
        }
        let updated = client.update_rule(cx, &compiled).await?;
        Ok(with(
            write_failed(&updated, "update_elastic_rule_failed", &tenant)?
                .unwrap_or(Deployed::Updated),
        ))
    }

    /// Kibana's preview of the rule *payload*, once, ending at *end*.
    /// Creates no rule.
    pub async fn preview_rule(
        &self,
        cx: TenantContext<'_>,
        payload: &Json,
        end: jiff::Timestamp,
    ) -> Result<Preview, ConnectorError> {
        let client = client(cx)?;
        let tenant = &cx.tenant.label.tenant;
        let answer = client
            .preview_rule(cx, payload, 1, &utc_ms(end), None)
            .await?;
        match answer.status {
            400 => {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    tenant,
                    Some(answer.status),
                    format!("Rule schema error on preview: {}", answer.text()),
                    None,
                ));
            }
            401 | 403 => {
                return Err(ConnectorError::authentication(
                    PLATFORM,
                    tenant,
                    Some(answer.status),
                    format!(
                        "Tenant authentication/authorization failed: HTTP {}",
                        answer.status
                    ),
                ));
            }
            200 => {}
            status => {
                let detail = answer.not_json_detail().unwrap_or_else(|| answer.text());
                return Err(ConnectorError::refused(
                    PLATFORM,
                    tenant,
                    Some(answer.status),
                    format!("Preview failed (HTTP {status}): {detail}"),
                    None,
                ));
            }
        }
        answer.read::<Preview>().ok_or_else(|| {
            ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(answer.status),
                format!("Kibana answered the preview on {tenant} with a body that is not JSON"),
                answer.not_json_detail(),
            )
        })
    }

    /// `validate query --live`'s check of one rule (`ElasticValidator.
    /// _validate_rule`, after the advisories): its Elasticsearch checks, then
    /// a preview of the rule deploy would create, ending at *now*. Returns
    /// the warnings.
    pub async fn validate_rule(
        &self,
        cx: TenantContext<'_>,
        rule: &ElasticRule,
        setup_index: &[String],
        now: jiff::Timestamp,
    ) -> Result<Vec<String>, ElasticError> {
        let mut warnings = self
            .live_checks(cx, &rule.block, &rule.payload, setup_index)
            .await?;
        let preview = match self.preview_rule(cx, &rule.payload, now).await {
            Ok(preview) => preview,
            Err(ConnectorError::Authentication { message, .. }) => {
                return Err(ElasticError::Tenant(message));
            }
            Err(
                refused @ (ConnectorError::Refused { .. } | ConnectorError::QueryTimedOut { .. }),
            ) => return Err(ElasticError::Rule(refused.text())),
            Err(error) => return Err(error.into()),
        };
        if preview.is_aborted() {
            warnings.push("Kibana aborted the preview before it finished".into());
        }
        let mut errors: Vec<String> = Vec::new();
        for log in preview.logs() {
            warnings.extend(log.warnings());
            for error in log.errors() {
                if error.contains("preview-index") || error.contains("preview.alerts") {
                    return Err(ElasticError::Tenant(format!(
                        "Tenant configuration error: missing preview-index privilege ({error})"
                    )));
                }
                errors.push(error);
            }
        }
        if !errors.is_empty() {
            return Err(ElasticError::Rule(format!(
                "Preview validation failed for rule '{}': {}",
                rule.name,
                errors.join("; ")
            )));
        }
        Ok(warnings)
    }

    /// Runs a query: ES|QL, EQL and Lucene on
    /// Elasticsearch; KQL (`kuery`) as a rule preview, whose alerts are the
    /// rows. *setup_index* is the tenant's `index`.
    pub async fn run(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
        setup_index: &[String],
    ) -> Result<QueryOutcome, ConnectorError> {
        let client = client(cx)?;
        let tenant = cx.tenant.label.tenant.as_str();
        let language = if request.language.is_empty() {
            "esql"
        } else {
            request.language.as_str()
        };
        if language == "esql" {
            return esql(&client, cx, request, tenant).await;
        }
        if language == "kuery" && request.data_view.is_some() && request.index.is_empty() {
            return kuery_preview(&client, cx, request, "", tenant).await;
        }
        let indices = indices(&client, cx, request, tenant, setup_index).await?;
        match language {
            "eql" => eql(&client, cx, request, &indices, tenant).await,
            "lucene" => lucene(&client, cx, request, &indices, tenant).await,
            _ => kuery_preview(&client, cx, request, &indices, tenant).await,
        }
    }

    /// `validate query --live`'s check of one query: [`Elastic::run`] for one row.
    pub async fn check(
        &self,
        cx: TenantContext<'_>,
        request: &QueryRequest,
        setup_index: &[String],
    ) -> Result<QueryOutcome, ConnectorError> {
        self.run(cx, &request.for_check(), setup_index).await
    }
}

impl QueryRunner for Elastic {
    /// ES|QL, EQL, Lucene or KQL (a rule preview) over the request's
    /// window; the tenant's `index` is read when the request names none.
    fn run<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<QueryOutcome, ConnectorError>> {
        Box::pin(async move { Elastic::run(self, cx, request, cx.tenant.list("index")).await })
    }
}

impl LiveValidator for Elastic {
    /// The runner's check of one query: one row over the request's window.
    /// (`validate query --live` checks a rule as a whole with
    /// [`Elastic::validate_rule`]: its Elasticsearch checks and a preview.)
    fn validate<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a QueryRequest,
    ) -> BoxFuture<'a, Result<LiveCheck, ConnectorError>> {
        Box::pin(async move {
            let result = self.check(cx, request, cx.tenant.list("index")).await?;
            Ok(LiveCheck {
                result: Some(result),
                errors: Vec::new(),
                warnings: Vec::new(),
            })
        })
    }
}

/// The events a rule's failed deploy is logged with,
/// each its [`DeployFailure`]'s code.
pub const FAILURE_EVENTS: [&str; 8] = [
    "elasticsearch_checks_failed",
    "refusing_to_modify_prebuilt_rule",
    "delete_elastic_rule_failed",
    "get_elastic_rule_failed",
    "create_elastic_rule_failed",
    "recreate_elastic_rule_delete_failed",
    "recreate_elastic_rule_failed",
    "update_elastic_rule_failed",
];

/// The warning a deploy without the rule's block raises: the Elasticsearch
/// checks, which read the block, did not run.
pub const CHECKS_SKIPPED: &str = "elastic_checks_skipped";

/// The warning each Elasticsearch check raises (`elasticsearch_check_warning`).
pub const CHECK_WARNING: &str = "elasticsearch_check_warning";

/// A deploy request's body: the Kibana rule (`payload`) and the rule's
/// `elastic` block (`block`), as `deploy_plan` and `opentide deploy` write
/// it; or the Kibana rule alone, with no block. The rule's `rule_id` must be
/// `rule_id`, the one the deploy looks the rule up by.
fn deploy_body(body: &[u8], rule_id: &str) -> Result<(Json, Option<Json>), BodyError> {
    let body: Json = serde_json::from_slice(body).map_err(BodyError::NotJson)?;
    let (payload, block) = match (body.get("payload"), body.get("block")) {
        (Some(payload @ Json::Object(_)), None) => (payload.clone(), None),
        (Some(payload @ Json::Object(_)), Some(block @ Json::Object(_))) => {
            (payload.clone(), Some(block.clone()))
        }
        (Some(Json::Object(_)), Some(_)) => return Err(BodyError::BlockNotElastic),
        (Some(_), _) => return Err(BodyError::PayloadNotRule),
        (None, Some(_)) => return Err(BodyError::BlockWithoutPayload),
        (None, None) if body.as_object().is_some() => (body, None),
        (None, None) => return Err(BodyError::NotRule),
    };
    match payload.get("rule_id").and_then(Json::as_str) {
        Some(id) if id == rule_id => Ok((payload, block)),
        Some(id) => Err(BodyError::OtherRuleId {
            found: id.to_owned(),
            wanted: rule_id.to_owned(),
        }),
        None => Err(BodyError::NoRuleId {
            wanted: rule_id.to_owned(),
        }),
    }
}

/// Why a deploy request's body is not the rule it names: its text is the
/// refusal the deploy reports.
#[derive(Debug, thiserror::Error)]
enum BodyError {
    /// The body is not JSON.
    #[error("the compiled body is not JSON: {0}")]
    NotJson(serde_json::Error),
    /// `block` is not an object.
    #[error("the body's block is not an elastic block")]
    BlockNotElastic,
    /// `payload` is not an object.
    #[error("the body's payload is not a Kibana rule")]
    PayloadNotRule,
    /// `block` with no `payload`.
    #[error("the body has a block but no payload")]
    BlockWithoutPayload,
    /// Neither a wrapped body nor a Kibana rule.
    #[error("the compiled body is not a Kibana rule")]
    NotRule,
    /// The rule's `rule_id` is not the request's.
    #[error("the Kibana rule's rule_id is {found:?}, not the request's {wanted:?}")]
    OtherRuleId {
        /// The rule's.
        found: String,
        /// The request's.
        wanted: String,
    },
    /// The rule has no `rule_id`.
    #[error("the Kibana rule has no rule_id; the request's is {wanted:?}")]
    NoRuleId {
        /// The request's.
        wanted: String,
    },
}

impl BodyError {
    /// The tenant's refusal of the rule, in this error's words.
    fn refusal(&self, tenant: &str) -> DeployError {
        DeployError::from(ConnectorError::refused(
            PLATFORM,
            tenant,
            None,
            self.to_string(),
            None,
        ))
    }
}

impl Prober for Elastic {
    /// Opens the tenant as a deploy does (its addresses, space and key
    /// resolved), then reads one page of one rule from Kibana: `GET
    /// .../api/detection_engine/rules/_find?page=1&per_page=1`, which writes
    /// nothing and needs the API key.
    fn probe<'a>(&'a self, cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        crate::connector::probing(async move {
            let client = client(cx)?;
            let url = format!(
                "{}/api/detection_engine/rules/_find?page=1&per_page=1",
                client.kibana_base
            );
            let answer = client
                .call(cx, crate::transport::Method::GET, &url, None, false)
                .await?;
            probe_verdict(
                PLATFORM,
                &cx.tenant.label.tenant,
                "reading the detection rules",
                answer.status,
            )
        })
    }
}

impl Deployer for Elastic {
    /// The tenant's addresses, space and key: nothing is sent.
    fn open<'a>(
        &'a self,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<(), crate::connector::DeployError>> {
        crate::connector::opening(async move { client(cx).map(|_| ()) })
    }

    /// One rule, Kibana's `rule_id` the request's: deleted, or checked
    /// against Elasticsearch, then created when Kibana has no such rule,
    /// replaced (keeping the remote's fields the rule leaves out) or, when
    /// its type changes, deleted and created again. [`Operation::Create`]
    /// and [`Operation::Update`] do the same; a [`Operation::Disable`]
    /// writes the rule disabled. The body is `{"payload": <Kibana rule>,
    /// "block": <elastic block>}`, as `deploy_plan` holds it and `opentide
    /// deploy` sends it, the rule's
    /// `rule_id` the request's (else the rule fails, nothing sent); a bare
    /// Kibana rule
    /// deploys without the checks, which read the block, and says so with
    /// the unraised warning [`CHECKS_SKIPPED`]. The checks' findings are
    /// [`CHECK_WARNING`]s; what was done is the outcome's event
    /// (`elastic_rule_created`, `_updated`, `_recreated`, `_deleted`, with
    /// its `rule_id`). The tenant's `index` is the checks' fallback source.
    ///
    /// A rule Kibana or the checks refuse fails with its event's code
    /// ([`FAILURE_EVENTS`]) and the answer's status, the checks' warnings in
    /// [`DeployError::partial`] (and, when a rule whose type changed was
    /// deleted but not created again, its `elastic_rule_deleted` event). A
    /// key Kibana or Elasticsearch refuses (401, 403) fails the tenant
    /// (`tenant_refused`), and so does a connection that failed (refused,
    /// DNS, TLS, a proxy, or dropped mid-request) on any step, a gateway's
    /// 502, 503 or 504 on the lookup or a delete (`tenant_gateway`), and any
    /// connector error during the checks, a replace or a type change (a read
    /// timeout included); a read timeout or an answer that cannot be read on
    /// the lookup, a create or a delete fails the rule with that step's code,
    /// as `opentide deploy` reports it.
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<ConnectorOutcome, DeployError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.as_str();
            let located = |failure: DeployFailure| {
                failure
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", tenant)
            };
            let (payload, block) = if request.operation == Operation::Delete {
                (Json::Null, None)
            } else {
                deploy_body(&request.body, &request.rule_id)
                    .map_err(|error| error.refusal(tenant))?
            };
            let rule = ElasticRule {
                rule_id: request.rule_id.clone(),
                name: payload
                    .get("name")
                    .and_then(Json::as_str)
                    .unwrap_or_default()
                    .to_owned(),
                strategy: match request.operation {
                    Operation::Delete => Strategy::Deletion,
                    Operation::Disable => Strategy::Disablement,
                    Operation::Create | Operation::Update => Strategy::Active,
                },
                block: block.clone().unwrap_or(Json::Null),
                payload,
            };
            let deployed = self
                .sent(cx, &rule, block.is_some(), &request.cleared())
                .await;
            let outcome = deployed.map_err(|error| elastic_tenant_failure(error, tenant))?;
            let mut warnings: Vec<DeployWarning> = Vec::new();
            if block.is_none() && rule.strategy != Strategy::Deletion {
                warnings.push(
                    DeployWarning::new(
                        CHECKS_SKIPPED,
                        "the body carries no elastic block, so the Elasticsearch checks did \
                         not run",
                    )
                    .unraised(),
                );
            }
            warnings.extend(
                outcome
                    .warnings
                    .into_iter()
                    .map(|warning| DeployWarning::new(CHECK_WARNING, warning)),
            );
            let event = match &outcome.deployed {
                Deployed::Created => "elastic_rule_created",
                Deployed::Updated => "elastic_rule_updated",
                Deployed::Unchanged => crate::connector::RULE_UNCHANGED,
                Deployed::Recreated => "elastic_rule_recreated",
                Deployed::Deleted => "elastic_rule_deleted",
                Deployed::Gone => crate::connector::RULE_GONE,
                Deployed::Kept(why) => {
                    warnings.push(kept_rule(request, tenant, *why));
                    crate::connector::RULE_KEPT
                }
                Deployed::Failed {
                    event,
                    status,
                    error,
                } => {
                    let code = FAILURE_EVENTS
                        .into_iter()
                        .find(|known| known == event)
                        .unwrap_or("tenant_refused");
                    let mut failure = located(DeployFailure::new(code, error.clone()));
                    if let Some(status) = status {
                        failure = failure.with_status(*status);
                    }
                    let mut partial =
                        ConnectorOutcome::new(None, request.operation).with_warnings(warnings);
                    if code == "recreate_elastic_rule_failed" {
                        // Deleted for its type change, not created again.
                        partial.events = vec![
                            DeployEvent::new("elastic_rule_deleted")
                                .with_field("rule_id", request.rule_id.as_str()),
                        ];
                    }
                    return Err(DeployError::rule(failure).with_partial(partial));
                }
            };
            let written = request.operation != Operation::Delete
                && !matches!(outcome.deployed, Deployed::Deleted | Deployed::Kept(_));
            let mut done =
                ConnectorOutcome::new(written.then(|| request.rule_id.clone()), request.operation)
                    .with_warnings(warnings);
            done.events =
                vec![DeployEvent::new(event).with_field("rule_id", request.rule_id.as_str())];
            Ok(done)
        })
    }

    /// A closed change's staging copy (elastic 1.9, retiring a closed pull
    /// request): `GET <base>?rule_id=<id>`, then `DELETE` on the same URL,
    /// only for the rule whose `rule_id` is the rule's uuid, that carries
    /// the whole tag `opentide` and that is not an Elastic prebuilt rule.
    /// Kibana's own rule-not-found, to the read or the delete, is gone.
    ///
    /// # Errors
    ///
    /// A read that fails or is not that rule, or a `DELETE` Kibana refuses
    /// (the rule's failure: the caller keeps the binding); a refused key, a
    /// gateway or a connection that fails (the tenant's).
    fn retire_staged<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::StagedDelete,
    ) -> BoxFuture<'a, Result<crate::connector::Retired, DeployError>> {
        Box::pin(self.retire(cx, request))
    }

    fn retires_staged(&self) -> bool {
        true
    }
}

/// The marker tag deploy writes first in every rule's `tags`, exactly.
const RETIRE_MARKER_TAG: &str = "opentide";

/// The warning of the rule of *request* that stays on *tenant* as it is, for
/// *why* ([`Deployed::Kept`]): a type change held for production's run says so
/// (platform-elastic 1.11).
fn kept_rule(request: &DeployRequest, tenant: &str, why: delete::Refusal) -> DeployWarning {
    let id = request.rule_id.as_str();
    if request.operation == Operation::Delete {
        return kept_undeleted(&format!("nothing was sent: rule {id}"), tenant, why);
    }
    if why == delete::Refusal::Production {
        return DeployWarning::new(
            opentide_compile::state_plan::SHARD_KEPT,
            format!(
                "the type change of rule {id} on tenant {:?} is held until the merge: Kibana \
                 changes a rule's type only by deleting the rule and creating it again, the rule \
                 is production's, or may be, and this run cannot persist state, so nothing was \
                 sent. The production run (--strategy RELEASE on the default branch) makes the \
                 change after the merge.",
                tenant.trim()
            ),
        );
    }
    let what = format!(
        "nothing was sent: Kibana changes a rule's type only by deleting the rule and creating it \
         again, and rule {id}"
    );
    kept_undeleted(&what, tenant, why)
}

impl Elastic {
    /// What sending *rule* came to: with its Elasticsearch checks when its
    /// body has the *block* they read.
    async fn sent(
        &self,
        cx: TenantContext<'_>,
        rule: &ElasticRule,
        block: bool,
        clearance: &Clearance,
    ) -> Result<DeployOutcome, ElasticError> {
        if block {
            let index = cx.tenant.list("index");
            return self.deploy_cleared(cx, rule, index, clearance).await;
        }
        if rule.strategy == Strategy::Deletion {
            return self.deploy_cleared(cx, rule, &[], clearance).await;
        }
        self.write_rule(cx, &client(cx)?, (rule, clearance), Vec::new())
            .await
    }

    /// [`Deployer::retire_staged`].
    async fn retire(
        &self,
        cx: TenantContext<'_>,
        request: &crate::connector::StagedDelete,
    ) -> Result<crate::connector::Retired, DeployError> {
        use crate::connector::Retired;
        let tenant = cx.tenant.label.tenant.as_str();
        let id = request.id();
        if id != request.uuid() {
            return Ok(Retired::Left(format!(
                "Elastic rule_id {id:?} is not proven opentide's: retire deletes only the \
                 rule_id {:?}, the rule's own uuid",
                request.uuid()
            )));
        }
        let tenant_failure = |error: ElasticError| elastic_tenant_failure(error, tenant);
        let failed = |status: u16, message: String| {
            DeployError::rule(
                DeployFailure::new(
                    "tenant_refused",
                    format!("{message}; rule {id} of tenant {tenant:?} is left for the next run"),
                )
                .with_status(status)
                .with_field("platform", PLATFORM)
                .with_field("tenant", tenant),
            )
        };
        // A connector error keeps its own scope, as a deploy's does: an
        // answer that does not read fails the rule, a connection the tenant.
        let client = client(cx).map_err(DeployError::from)?;
        let url = client.rule_query(id);
        let get = client.get_rule(cx, id).await.map_err(DeployError::from)?;
        tenant_refused_lookup(cx, &get).map_err(tenant_failure)?;
        let remote = match get.status {
            404 if is_rule_not_found(&get) => return Ok(Retired::Gone),
            200 => get.json(),
            status => return Err(failed(status, http_error_text(&get, &url))),
        };
        // A `200` that is not this rule (a proxy's `{}`) proves nothing:
        // nothing is deleted on it.
        let Some((remote, tags)) = remote.and_then(|remote| {
            let tags = match remote.get("rule_id").and_then(Json::as_str) {
                Some(rule_id) if rule_id == id => match remote.get("tags") {
                    Some(Json::Array(tags)) => tags.clone(),
                    _ => return None,
                },
                _ => return None,
            };
            Some((remote, tags))
        }) else {
            return Err(failed(
                200,
                format!("Kibana's answer for rule_id {id} is not that rule"),
            ));
        };
        if !tags
            .iter()
            .any(|tag| tag.as_str() == Some(RETIRE_MARKER_TAG))
        {
            return Ok(Retired::Left(format!(
                "Elastic rule {id} does not carry the marker tag {RETIRE_MARKER_TAG:?}: not \
                 proven opentide's"
            )));
        }
        match origin_of(&remote) {
            Origin::Own => {}
            Origin::Prebuilt => {
                return Ok(Retired::Left(format!(
                    "Elastic rule {id} is an Elastic prebuilt rule: not proven opentide's"
                )));
            }
            Origin::Unreadable(member) => return Err(failed(200, unreadable_origin(member))),
        }
        // The rule's own uuid, its marker tag read, and no prebuilt rule.
        let permit = match request.permit(&format!("Elastic rule {id}"), tenant) {
            Ok(permit) => permit,
            Err(left) => return Ok(left),
        };
        let deleted = client
            .delete_rule(cx, permit)
            .await
            .map_err(DeployError::from)?;
        match deleted.status {
            200..=299 => Ok(Retired::Deleted),
            404 if is_rule_not_found(&deleted) => {
                Ok(Retired::Gone.deleted_if(deleted.earlier_copy_may_have_run))
            }
            status @ (401 | 403) => Err(tenant_failure(ElasticError::Tenant(format!(
                "Tenant {tenant} auth error: HTTP {status} for {url}"
            )))),
            status @ 502..=504 => Err(tenant_failure(gateway(cx, &deleted, status, "the delete"))),
            status => Err(failed(status, http_error_text(&deleted, &url))),
        }
    }
}

/// A deploy's failure that is not a rule's answer: the tenant's. A refused
/// key or privilege ([`ElasticError::Tenant`], an HTTP `401` or `403`) keeps
/// no connector error and is `authentication_failed`, as every other
/// platform's refused credential is; every connection failure keeps its own;
/// [`ElasticError::Rule`], which
/// the checks' own failure never is (that is `elasticsearch_checks_failed`),
/// is the rule's `tenant_refused`.
fn elastic_tenant_failure(error: ElasticError, tenant: &str) -> DeployError {
    match error {
        ElasticError::Rule(message) => DeployError::rule(
            DeployFailure::new("tenant_refused", message)
                .with_field("platform", PLATFORM)
                .with_field("tenant", tenant),
        ),
        ElasticError::Tenant(message) => DeployError::tenant(
            DeployFailure::new("authentication_failed", message)
                .with_field("platform", PLATFORM)
                .with_field("tenant", tenant),
        ),
        ElasticError::Connector(error) => {
            let mut failed = DeployError::from(error);
            failed.scope = crate::connector::DeployScope::Tenant;
            failed
        }
    }
}

/// What Kibana does to a rule between the write and the lookup, as
/// [`holds`] reads it (`opentide drift`): the members Kibana writes itself
/// (`KIBANA_WRITES`) and the defaults it gives a member the rule leaves out
/// (`kibana_default`). A replace writes the whole rule, so a member set by
/// hand in Kibana is a difference.
pub const DRIFT: crate::drift::Profile = crate::drift::Profile {
    owned: None,
    server: &SERVER_PATHS,
    report_added: true,
    default: drift_default,
    durations: &[],
    seconds: crate::drift::no_seconds,
    sets: &[],
    trim_end: false,
    final_newlines: &[],
    kept: &[],
    // What an action or a response action carries (a webhook body, an email,
    // a command) is the tenant's; a report says only that it changed.
    secrets: &["actions[].params", "response_actions[].params"],
    omitted: crate::drift::no_default,
    required: &[],
    null_is_absent: false,
    empties_equal: false,
    false_is_empty: false,
};

/// [`DRIFT`]'s defaults: Kibana's, at the top of the rule.
fn drift_default(pattern: &str, value: &Json) -> bool {
    kibana_default(pattern).is_some_and(|default| same(&default, value))
        || is_action_frequency(pattern) && same(&default_action_frequency(), value)
}

/// Whether *pattern* is an action's `frequency` (`actions[0].frequency`).
fn is_action_frequency(pattern: &str) -> bool {
    pattern
        .strip_prefix("actions[")
        .and_then(|rest| rest.strip_suffix("].frequency"))
        .is_some_and(|index| !index.is_empty() && index.bytes().all(|byte| byte.is_ascii_digit()))
}

/// Whether the tenant's rule (`remote`) is already what a deploy of `payload`
/// (the Detection Engine body, `block` the rule's `elastic` block, `null`
/// when it has none) would leave, so that the deploy writes nothing: [`holds`]
/// of the body a replace sends ([`update_body`] of [`replaced`]). The deploy's
/// own check, which `opentide drift` calls for its verdict.
pub fn unchanged(remote: &Json, payload: &Json, disabled: bool, block: &Json) -> bool {
    holds(
        remote,
        &update_body(remote, &replaced(payload, disabled), block),
    )
}

/// The Detection Engine body the deploy builds first: the payload with its
/// `enabled` from the status, before it is completed from the tenant's rule
/// ([`update_body`]).
pub fn replaced(payload: &Json, disabled: bool) -> Json {
    let mut compiled = payload.as_object().cloned().unwrap_or_default();
    crate::deploy::body::set(&mut compiled, "enabled", Json::Bool(!disabled));
    Json::Object(compiled)
}

/// The payload and the `elastic` block of a dry run's body (`{"payload",
/// "block"}`, or a bare Kibana rule, which has no block).
pub fn parts(body: &Json) -> (&Json, &Json) {
    static NONE: Json = Json::Null;
    (
        body.get("payload").unwrap_or(body),
        body.get("block").unwrap_or(&NONE),
    )
}

impl crate::connector::Auditor for Elastic {
    /// The rule lookup a deploy makes before it writes (`GET
    /// .../api/detection_engine/rules?rule_id=`), and the verdict of the
    /// deploy's own check ([`unchanged`]): the rule is in sync when a deploy
    /// would not replace it. [`DRIFT`] lists the fields that differ, against
    /// the rule a replace would write ([`replaced`]). A `404` is a missing
    /// rule.
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a crate::connector::AuditRequest,
    ) -> BoxFuture<'a, Result<crate::connector::Audit, crate::connector::AuditError>> {
        Box::pin(async move {
            use crate::connector::AuditError;
            let client = client(cx)?;
            let get = client.get_rule(cx, &request.rule_id).await?;
            // A refused lookup is the tenant's (`401`, `403`) or a gateway's
            // (`502` to `504`): `answered` classes each as `of` would class the
            // gateway's `ConnectorError`.
            if tenant_refused_lookup(cx, &get).is_err() {
                return Err(AuditError::answered(get.status));
            }
            let remote = match get.status {
                // Kibana's "rule not found" is a missing rule; any other 404
                // is the route's (a space that does not exist), and every
                // rule of the tenant would read alike.
                404 if is_rule_not_found(&get) => None,
                404 => {
                    return Err(AuditError::with_status(
                        crate::connector::AuditFailure::Route,
                        404,
                    ));
                }
                200 => Some(
                    get.json()
                        .ok_or(AuditError::new(crate::connector::AuditFailure::Unreadable))?,
                ),
                status => return Err(AuditError::answered(status)),
            };
            Ok(audit_held(request, remote.as_ref()))
        })
    }
}

/// The verdict on the rule the tenant holds (`remote`, `None` when it has
/// none): [`unchanged`] decides, [`DRIFT`] explains, against the rule a replace
/// would write ([`replaced`]).
pub fn audit_held(
    request: &crate::connector::AuditRequest,
    remote: Option<&Json>,
) -> crate::connector::Audit {
    crate::connector::Audit::of(
        request.expect,
        remote,
        |remote| {
            let body = with_held_placeholders(&request.body, remote);
            let (payload, block) = parts(&body);
            !unchanged(remote, payload, request.disabled, block)
        },
        |remote| {
            let body = with_held_placeholders(&request.body, remote);
            let (payload, block) = parts(&body);
            let expected = update_body(remote, &replaced(payload, request.disabled), block);
            crate::drift::diff(&in_held_form(expected, remote), remote, &DRIFT)
        },
    )
}

/// The dry run's body (`{"payload", "block"}`, or a bare Kibana rule) with the
/// payload's placeholders replaced by what the tenant holds
/// ([`crate::drift::resolve_placeholders`]).
pub fn with_held_placeholders(body: &Json, remote: &Json) -> Json {
    match (body.as_object(), body.get("payload")) {
        (Some(members), Some(payload)) => {
            let mut members = members.clone();
            members.insert(
                "payload".into(),
                crate::drift::resolve_placeholders(payload, remote),
            );
            Json::Object(members)
        }
        _ => crate::drift::resolve_placeholders(body, remote),
    }
}

impl Platform for Elastic {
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

    fn backtester(&self) -> Option<&dyn crate::backtest::Backtester> {
        Some(self)
    }

    fn alert_store(&self) -> Option<&dyn crate::backtest::AlertStore> {
        Some(self)
    }
}

/// Whether a `404` to a rule lookup is Kibana's answer for a rule that does
/// not exist: the Detection Engine's `{"message": "rule_id: \"x\" not
/// found", "status_code": 404}`. A missing space or route answers another
/// shape (`statusCode`, `error`).
fn is_rule_not_found(answer: &Answer) -> bool {
    answer.json().is_some_and(|body| {
        body.get("status_code").and_then(Json::as_i64) == Some(404)
            && body
                .get("message")
                .and_then(Json::as_str)
                .is_some_and(|message| message.contains("not found"))
    })
}

/// An error status of *answer* to *url*.
fn http_error_text(answer: &Answer, url: &str) -> String {
    let reason = crate::transport::StatusCode::from_u16(answer.status)
        .ok()
        .and_then(|status| status.canonical_reason())
        .map(|reason| format!(" {reason}"))
        .unwrap_or_default();
    format!("Elastic answered HTTP {}{reason} for {url}", answer.status)
}

/// A 401 or 403 fails the tenant; any other error fails
/// the rule.
fn write_failed(
    answer: &Answer,
    event: &str,
    tenant: &str,
) -> Result<Option<Deployed>, ElasticError> {
    if matches!(answer.status, 401 | 403) {
        return Err(ElasticError::Tenant(format!(
            "Tenant {tenant} auth error: HTTP {}: {}",
            answer.status,
            kibana_error(answer)
        )));
    }
    // A 3xx is a failure: a redirect the client could not follow is no
    // rule written (#1142).
    if !(200..300).contains(&answer.status) {
        return Ok(Some(Deployed::Failed {
            event: event.to_owned(),
            status: Some(answer.status),
            error: kibana_error(answer),
        }));
    }
    Ok(None)
}

/// What Kibana answers to a call it refuses: a `message`.
#[derive(Default, Deserialize)]
struct KibanaError {
    #[serde(default)]
    message: Member,
}

/// Kibana's `message`, else the body's text.
fn kibana_error(answer: &Answer) -> String {
    answer
        .read::<KibanaError>()
        .and_then(|error| {
            error
                .message
                .get()
                .filter(|message| message.is_filled())
                .map(|message| Json::to_text(&answer.quoted(message)))
        })
        .unwrap_or_else(|| answer.text())
}

/// The rule lookup's answer when it fails the tenant: a 401 or 403 (the
/// key), or a gateway's 502, 503 or 504.
fn tenant_refused_lookup(cx: TenantContext<'_>, get: &Answer) -> Result<(), ElasticError> {
    match get.status {
        status @ (401 | 403) => Err(ElasticError::Tenant(format!(
            "Tenant {} auth error: HTTP {status}",
            cx.tenant.label.tenant
        ))),
        status @ 502..=504 => Err(gateway(cx, get, status, "the rule lookup")),
        _ => Ok(()),
    }
}

/// A gateway's 502, 503 or 504 in front of Kibana (a proxy, or Elastic
/// Cloud's front end with Kibana down), already retried by the client: the
/// tenant's failure, not the rule's.
fn gateway(cx: TenantContext<'_>, answer: &Answer, status: u16, step: &str) -> ElasticError {
    let tenant = &cx.tenant.label.tenant;
    let detail = answer
        .not_json_detail()
        .unwrap_or_else(|| kibana_error(answer));
    ElasticError::Connector(ConnectorError::Gateway {
        platform: PLATFORM.into(),
        tenant: tenant.clone(),
        message: format!(
            "Kibana of elastic tenant '{tenant}' answered {step} with HTTP {status}: {detail}"
        ),
        status,
    })
}

/// Why a rule whose origin does not read is left as it is.
fn unreadable_origin(member: &str) -> String {
    format!(
        "Kibana answered the rule with a {member} that can't be read, so it may be an Elastic \
         prebuilt rule: nothing was changed"
    )
}

/// Whose rule a rule of the tenant is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    /// Written by the tenant's users, opentide included.
    Own,
    /// One of Elastic's prebuilt rules, customised or not.
    Prebuilt,
    /// Kibana's answer says it in a form that does not read, in the member
    /// named: the rule may be a prebuilt one, so nothing may change it.
    Unreadable(&'static str),
}

/// Whose rule *remote* is: a prebuilt one when `immutable` is `true` or
/// `rule_source.type` is `external`, whatever the other member holds. A member
/// that is absent or `null` says nothing (`rule_source` is not in every
/// version); one of another type is unreadable, never "not prebuilt" (#4803).
fn origin_of(remote: &Json) -> Origin {
    let given = |key| remote.get(key).filter(|value: &&Json| !value.is_null());
    let immutable = given("immutable");
    let source = given("rule_source");
    let kind = source.and_then(|source| source.get("type"));
    if immutable == Some(&Json::Bool(true)) || kind.and_then(Json::as_str) == Some("external") {
        Origin::Prebuilt
    } else if immutable.is_some_and(|value| value.as_bool().is_none()) {
        Origin::Unreadable("immutable")
    } else if source.is_some() && kind.and_then(Json::as_str).is_none() {
        Origin::Unreadable("rule_source")
    } else {
        Origin::Own
    }
}

/// Why a deploy leaves the tenant's rule *remote* as it is: Elastic made it, or
/// may have. `None` when it is the tenant's own.
fn refused_origin(remote: &Json) -> Option<Deployed> {
    let (event, error) = match origin_of(remote) {
        Origin::Own => return None,
        Origin::Prebuilt => (
            "refusing_to_modify_prebuilt_rule",
            "refusing to modify prebuilt rule".to_owned(),
        ),
        Origin::Unreadable(member) => ("get_elastic_rule_failed", unreadable_origin(member)),
    };
    Some(Deployed::Failed {
        event: event.into(),
        status: None,
        error,
    })
}

/// What Kibana answers to a data view lookup.
#[derive(Default, Deserialize)]
struct DataViewAnswer {
    #[serde(default)]
    data_view: Member,
    #[serde(default)]
    title: Member,
}

/// A data view, as far as its title.
#[derive(Default, Deserialize)]
struct Titled {
    #[serde(default)]
    title: Member,
}

impl DataViewAnswer {
    /// The data view's title: the `title` of the answer's `data_view`, else of
    /// the answer itself.
    fn title(&self) -> Option<String> {
        let title = match self.data_view.get().filter(|view| view.is_filled()) {
            Some(view) => read_json::<Titled>(view).title,
            None => self.title.clone(),
        };
        title
            .get()
            .filter(|title| title.is_filled())
            .map(Json::to_text)
    }
}

/// UTC to the second, `.000Z`.
pub fn utc_ms(moment: jiff::Timestamp) -> String {
    let civil = jiff::tz::Offset::UTC.to_datetime(moment);
    format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.000Z",
        civil.year(),
        civil.month(),
        civil.day(),
        civil.hour(),
        civil.minute(),
        civil.second()
    )
}

/// The window on `@timestamp`.
fn range(window: &TimeWindow) -> Json {
    let mut bounds = Object::new();
    bounds.insert("gte".into(), Json::Str(utc_z(window.start)));
    bounds.insert("lte".into(), Json::Str(utc_z(window.end)));
    bounds.insert("format".into(), "strict_date_optional_time".into());
    let mut field = Object::new();
    field.insert("@timestamp".into(), Json::Object(bounds));
    let mut range = Object::new();
    range.insert("range".into(), Json::Object(field));
    Json::Object(range)
}

/// `{"@timestamp": {"order": "desc", "unmapped_type": "date"}}`, in a list.
fn newest_first() -> Json {
    let mut order = Object::new();
    order.insert("order".into(), "desc".into());
    order.insert("unmapped_type".into(), "date".into());
    let mut sort = Object::new();
    sort.insert("@timestamp".into(), Json::Object(order));
    Json::Array(vec![Json::Object(sort)])
}

fn object(pairs: Vec<(&str, Json)>) -> Json {
    Json::Object(
        pairs
            .into_iter()
            .map(|(key, value)| (key.to_owned(), value))
            .collect(),
    )
}

fn int(value: usize) -> Json {
    Json::Int(i64::try_from(value).unwrap_or(i64::MAX))
}

/// The largest number `LIMIT` takes: Elasticsearch reads it as a 32-bit integer and refuses a
/// larger one.
const LARGEST_ESQL_LIMIT: usize = i32::MAX as usize;

/// `esql_with_limit`: `| LIMIT limit+1` appended unless the query's own
/// pipeline has a `LIMIT` command, which the tree says: a string, a comment or
/// a `FORK` branch that mentions one is not it (#2813).
// unproved(library): the result is the text `format!` writes, which Verus states nothing about
pub fn esql_with_limit(query: &str, limit: usize) -> String {
    let text = query.trim();
    if opentide_esql::has_top_level_limit(text) {
        return text.to_owned();
    }
    let rows = limit.saturating_add(1).min(LARGEST_ESQL_LIMIT);
    format!("{text}\n| LIMIT {rows}")
}

/// What an answer that refuses a query says: an `error` (an object that
/// names a `root_cause` and a `reason`, or any other value), or a `message`.
#[derive(Default, Deserialize)]
struct Refusal {
    #[serde(default)]
    error: Option<RefusalError>,
    #[serde(default)]
    message: Member,
}

/// A refusal's `error`.
#[derive(Deserialize)]
#[serde(untagged)]
enum RefusalError {
    /// An object.
    Object(Obj<ErrorObject>),
    /// Anything else, said as it is when it is filled.
    Other(Json),
}

/// The `error` object of a [`Refusal`].
#[derive(Default, Deserialize)]
struct ErrorObject {
    #[serde(default)]
    root_cause: Option<Causes>,
    #[serde(default)]
    reason: Member,
}

/// An error's `root_cause`: one cause, or a list of them (the first is read).
#[derive(Deserialize)]
#[serde(untagged)]
enum Causes {
    One(Obj<Cause>),
    Many(Vec<Lenient<Option<Obj<Cause>>>>),
    Other(IgnoredAny),
}

/// A root cause: its `reason`.
#[derive(Default, Deserialize)]
struct Cause {
    #[serde(default)]
    reason: Member,
}

impl Causes {
    /// The cause that is read: the only one, or the first of the list when it
    /// is an object.
    fn first(&self) -> Option<&Cause> {
        match self {
            Self::One(Obj(cause)) => Some(cause),
            Self::Many(causes) => causes.first()?.0.as_ref().map(|Obj(cause)| cause),
            Self::Other(_) => None,
        }
    }
}

impl Refusal {
    /// What the answer says of why it refused, masked.
    fn reason(&self, answer: &Answer) -> Option<String> {
        let said = |value: &Json| Json::to_text(&answer.quoted(value));
        let filled = |member: &Member| member.get().filter(|value| value.is_filled()).map(said);
        let mut reason = match &self.error {
            Some(RefusalError::Object(Obj(error))) => error
                .root_cause
                .as_ref()
                .and_then(Causes::first)
                .and_then(|cause| filled(&cause.reason))
                .or_else(|| filled(&error.reason)),
            Some(RefusalError::Other(error)) if error.is_filled() => Some(said(error)),
            _ => None,
        };
        if reason.is_none() {
            reason = filled(&self.message);
        }
        reason
    }
}

/// The answer read as the object type `T` it is, or the refusal it is.
fn body<T>(answer: &Answer, tenant: &str, what: &str) -> Result<T, ConnectorError>
where
    T: DeserializeOwned + Default,
{
    if crate::error::refuses_credential(answer.status) {
        let reason = answer
            .read::<Refusal>()
            .and_then(|refusal| refusal.reason(answer))
            .unwrap_or_else(|| answer.text().chars().take(500).collect());
        return Err(ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!(
                "Elastic refused the credential for the {what} query on {tenant} (HTTP {}): \
                 {reason}",
                answer.status
            ),
        ));
    }
    let Some(read) = answer.read::<T>() else {
        if answer.status == 200 {
            return Err(crate::completeness::not_understood(
                PLATFORM,
                tenant,
                format!("Elastic did not answer the {what} query on {tenant} with JSON"),
                answer.not_json_detail(),
            ));
        }
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!("Elastic did not answer the {what} query on {tenant} with JSON"),
            answer.not_json_detail(),
        ));
    };
    if answer.status != 200 {
        let reason = answer
            .read::<Refusal>()
            .and_then(|refusal| refusal.reason(answer));
        let detail = reason.unwrap_or_else(|| answer.text().chars().take(500).collect());
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!(
                "Elastic refused the {what} query on {tenant} (HTTP {})",
                answer.status
            ),
            (!detail.is_empty()).then_some(detail),
        ));
    }
    Ok(read)
}

/// What a search answer holds: its `hits`.
#[derive(Default, Deserialize)]
struct SearchAnswer {
    #[serde(default, deserialize_with = "crate::reply::object")]
    hits: Hits,
}

/// The `hits` of a [`SearchAnswer`]: an EQL search's `events` and
/// `sequences`, and a search's `hits` and `total`.
#[derive(Default, Deserialize)]
struct Hits {
    #[serde(default, deserialize_with = "lenient")]
    events: Vec<Json>,
    #[serde(default, deserialize_with = "lenient")]
    sequences: Vec<Lenient<Obj<Sequence>>>,
    #[serde(default, rename = "hits", deserialize_with = "lenient")]
    found: Vec<Json>,
    #[serde(default)]
    total: Member,
}

/// One sequence of an EQL answer: its `events`.
#[derive(Default, Deserialize)]
struct Sequence {
    #[serde(default, deserialize_with = "lenient")]
    events: Vec<Json>,
}

/// What an ES|QL answer holds: its `columns` that are objects, the lists of
/// `values` (anything else is no row).
#[derive(Default, Deserialize)]
struct EsqlAnswer {
    #[serde(default, deserialize_with = "lenient")]
    columns: Vec<Lenient<Option<Obj<EsqlColumn>>>>,
    #[serde(default, deserialize_with = "lenient")]
    values: Vec<Lenient<Option<Vec<Json>>>>,
}

/// One column of an ES|QL answer.
#[derive(Default, Deserialize)]
struct EsqlColumn {
    #[serde(default)]
    name: Member,
    #[serde(default, rename = "type")]
    kind: Member,
}

/// What a rule preview answers: the `warnings` and `errors` of its `logs`,
/// its `previewId`, and whether it `isAborted`.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct Preview {
    #[serde(default, deserialize_with = "lenient")]
    logs: Vec<Lenient<Option<Obj<PreviewLog>>>>,
    #[serde(default, rename = "previewId")]
    id: Member,
    #[serde(default, rename = "isAborted")]
    is_aborted: Member,
}

/// One entry of a [`Preview`]'s `logs`.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct PreviewLog {
    #[serde(default, deserialize_with = "lenient")]
    errors: Vec<Json>,
    #[serde(default, deserialize_with = "lenient")]
    warnings: Vec<Json>,
}

impl Preview {
    /// Whether Kibana aborted the preview before it finished.
    pub fn is_aborted(&self) -> bool {
        self.is_aborted.get().is_some_and(Json::is_true)
    }

    /// The entries of the log that are objects, in order.
    pub fn logs(&self) -> impl Iterator<Item = &PreviewLog> {
        self.logs
            .iter()
            .filter_map(|log| log.0.as_ref())
            .map(|Obj(log)| log)
    }
}

impl PreviewLog {
    /// What Kibana warned of, as text.
    pub fn warnings(&self) -> impl Iterator<Item = String> {
        self.warnings.iter().map(Json::to_text)
    }

    /// What Kibana refused, as text.
    pub fn errors(&self) -> impl Iterator<Item = String> {
        self.errors.iter().map(Json::to_text)
    }
}

/// The `total` of a search's `hits`: an integer, or the `value` of an object.
fn total(hits: &Hits) -> i64 {
    let total = match hits.total.get() {
        Some(Json::Object(members)) => members.get("value"),
        other => other,
    };
    match total {
        Some(Json::Int(value)) => *value,
        _ => 0,
    }
}

/// The answer of a search, which holds the list *member*.
fn searched(
    answer: &Answer,
    tenant: &str,
    member: &str,
    row: fn(&serde_json::Value) -> bool,
) -> Result<serde_json::Value, ConnectorError> {
    crate::completeness::listing(&answer.body, member, row)
        .ok_or_else(|| crate::completeness::unanswered(PLATFORM, tenant, "Elastic"))
}

/// What Elasticsearch answers to a call that names a missing index: an
/// `error`, and the `root_cause` it may wrap.
#[derive(Default, Deserialize)]
struct NotFound {
    #[serde(default, deserialize_with = "object_or_none")]
    error: Option<MissingIndex>,
}

/// The `error` of a [`NotFound`], or one of its `root_cause`: a `type`, and the
/// `index` and `resource.id` it names (those that are text).
#[derive(Default, Deserialize)]
struct MissingIndex {
    #[serde(default, rename = "type", deserialize_with = "lenient")]
    kind: Option<String>,
    #[serde(default, deserialize_with = "lenient")]
    index: Option<String>,
    #[serde(default, rename = "resource.id", deserialize_with = "lenient")]
    resource: Option<String>,
    #[serde(default, deserialize_with = "lenient")]
    root_cause: Vec<Lenient<Obj<MissingIndex>>>,
}

impl MissingIndex {
    /// Whether it is the `index_not_found_exception` of `index`: of no other
    /// index it names.
    fn is_missing(&self, index: &str) -> bool {
        self.kind.as_deref() == Some("index_not_found_exception")
            && self
                .index
                .iter()
                .chain(&self.resource)
                .all(|name| name == index)
    }
}

/// Whether `answer` is Elasticsearch's 404 for `index`, an index that does not
/// exist (`index_not_found_exception`, at the error or in its root cause). When
/// the error names the index (`index`, or `resource.id`), it must be `index`: a
/// missing index the request did not name is a refusal. A 404 for any other
/// reason, and every other status, is not.
fn is_index_not_found(answer: &Answer, index: &str) -> bool {
    if answer.status != 404 {
        return false;
    }
    let Some(NotFound { error: Some(error) }) = answer.read::<NotFound>() else {
        return false;
    };
    error.is_missing(index)
        || error
            .root_cause
            .iter()
            .any(|Lenient(Obj(cause))| cause.is_missing(index))
}

fn exceeds(total: i64, limit: usize) -> bool {
    usize::try_from(total).is_ok_and(|total| total > limit)
}

/// The hit's `_source` flattened, after `_sequence` and `_index`.
fn event_row(hit: &Json) -> Json {
    let mut row = match hit.get("_source") {
        Some(Json::Object(source)) => flatten(source),
        _ => Object::new(),
    };
    if let Some(index) = hit.get("_index").filter(|index| !index.is_null()) {
        let mut front = Object::new();
        front.insert("_index".into(), index.clone());
        front.extend(row);
        row = front;
    }
    if let Some(sequence) = hit.get("_sequence") {
        let mut front = Object::new();
        front.insert("_sequence".into(), sequence.clone());
        front.extend(row);
        row = front;
    }
    Json::Object(row)
}

/// The rows of a search answer's `hits`: each hit that is an object,
/// flattened.
fn hit_rows(hits: &Hits) -> Vec<Json> {
    hits.found
        .iter()
        .filter(|hit| hit.as_object().is_some())
        .map(event_row)
        .collect()
}

/// The first *limit* rows, each an object.
fn objects(rows: &[Json], limit: usize) -> Vec<Row> {
    rows.iter()
        .take(limit)
        .filter_map(Json::as_object)
        .cloned()
        .collect()
}

/// An ES|QL answer's columns (the entries of `columns` that are objects) and
/// its rows: each list of `values`, as an object by the columns' names.
fn esql_answer(answer: &EsqlAnswer) -> (Vec<QueryColumn>, Vec<Json>) {
    let columns: Vec<QueryColumn> = answer
        .columns
        .iter()
        .filter_map(|column| column.0.as_ref())
        .map(|Obj(column)| QueryColumn {
            name: column
                .name
                .get()
                .map_or_else(|| "null".into(), Json::to_text),
            kind: column
                .kind
                .get()
                .filter(|kind| !kind.is_null())
                .map(Json::to_text),
        })
        .collect();
    let rows: Vec<Json> = answer
        .values
        .iter()
        .filter_map(|values| values.0.as_ref())
        .map(|values| {
            Json::Object(
                columns
                    .iter()
                    .map(|column| column.name.clone())
                    .zip(values.iter().cloned())
                    .collect(),
            )
        })
        .collect();
    (columns, rows)
}

async fn esql(
    client: &Client,
    cx: TenantContext<'_>,
    request: &QueryRequest,
    tenant: &str,
) -> Result<QueryOutcome, ConnectorError> {
    let sent = esql_with_limit(&request.text, request.limit);
    let payload = object(vec![
        ("query", Json::Str(sent.clone())),
        ("filter", range(&request.window)),
    ]);
    let answer = client
        .call(
            cx,
            crate::transport::Method::POST,
            &client.es("/_query"),
            Some(&payload),
            false,
        )
        .await?;
    // `body` first: a refusal keeps the vendor's reason.
    let body: EsqlAnswer = body(&answer, tenant, "ES|QL")?;
    let said = searched(&answer, tenant, "/values", serde_json::Value::is_array)?;
    let (columns, rows) = esql_answer(&body);
    let truncated = rows.len() > request.limit;
    let mut warnings = Vec::new();
    Ok(QueryOutcome {
        columns,
        rows: objects(&rows, request.limit),
        truncated,
        completeness: crate::completeness::elastic(&said).warn(&mut warnings),
        warnings,
        vendor_query_id: None,
        sent: (sent != request.text.trim()).then_some(sent),
        language: Some("esql".into()),
    })
}

async fn eql(
    client: &Client,
    cx: TenantContext<'_>,
    request: &QueryRequest,
    indices: &str,
    tenant: &str,
) -> Result<QueryOutcome, ConnectorError> {
    let payload = object(vec![
        ("query", Json::Str(request.text.clone())),
        ("size", int(request.limit.saturating_add(1))),
        ("filter", range(&request.window)),
    ]);
    let url = client.es(&format!("/{}/_eql/search", seg(&cx.tenant.label, indices)?));
    let answer = client
        .call(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&payload),
            false,
        )
        .await?;
    let SearchAnswer { hits } = body(&answer, tenant, "EQL")?;
    let said = searched(
        &answer,
        tenant,
        "/hits/events",
        serde_json::Value::is_object,
    )
    .or_else(|_| {
        searched(
            &answer,
            tenant,
            "/hits/sequences",
            serde_json::Value::is_object,
        )
    })?;
    let rows = eql_rows(&hits);
    let mut warnings = Vec::new();
    let kept = objects(&rows, request.limit);
    Ok(QueryOutcome {
        columns: columns_of(&kept),
        truncated: rows.len() > request.limit || exceeds(total(&hits), request.limit),
        rows: kept,
        completeness: crate::completeness::elastic(&said).warn(&mut warnings),
        warnings,
        vendor_query_id: None,
        sent: None,
        language: Some("eql".into()),
    })
}

/// An EQL answer's rows: its `events`, then the events of each sequence
/// (numbered from 1 in `_sequence`), each flattened.
fn eql_rows(hits: &Hits) -> Vec<Json> {
    let mut events = hits.events.clone();
    for (number, Lenient(Obj(sequence))) in hits.sequences.iter().enumerate() {
        for event in sequence.events.iter().cloned() {
            if let Json::Object(mut event) = event {
                event.insert("_sequence".into(), int(number + 1));
                events.push(Json::Object(event));
            } else {
                events.push(event);
            }
        }
    }
    events
        .iter()
        .filter(|event| event.as_object().is_some())
        .map(event_row)
        .collect()
}

async fn lucene(
    client: &Client,
    cx: TenantContext<'_>,
    request: &QueryRequest,
    indices: &str,
    tenant: &str,
) -> Result<QueryOutcome, ConnectorError> {
    let query_string = object(vec![(
        "query_string",
        object(vec![("query", Json::Str(request.text.clone()))]),
    )]);
    let payload = object(vec![
        ("size", int(request.limit.saturating_add(1))),
        (
            "query",
            object(vec![(
                "bool",
                object(vec![
                    ("must", Json::Array(vec![query_string])),
                    ("filter", Json::Array(vec![range(&request.window)])),
                ]),
            )]),
        ),
        ("sort", newest_first()),
    ]);
    let url = client.es(&format!("/{}/_search", seg(&cx.tenant.label, indices)?));
    let answer = client
        .call(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&payload),
            false,
        )
        .await?;
    let SearchAnswer { hits } = body(&answer, tenant, "Lucene")?;
    let said = searched(&answer, tenant, "/hits/hits", serde_json::Value::is_object)?;
    let rows = hit_rows(&hits);
    let mut warnings = Vec::new();
    let kept = objects(&rows, request.limit);
    Ok(QueryOutcome {
        columns: columns_of(&kept),
        truncated: rows.len() > request.limit || exceeds(total(&hits), request.limit),
        rows: kept,
        completeness: crate::completeness::elastic(&said).warn(&mut warnings),
        warnings,
        vendor_query_id: None,
        sent: None,
        language: Some("lucene".into()),
    })
}

/// What a rule preview answers: the errors of its `logs` (each as text), and
/// its `previewId` as text (empty when it has none).
fn preview_answer(preview: &Preview) -> (Vec<String>, String) {
    let errors: Vec<String> = preview
        .logs
        .iter()
        .filter_map(|entry| entry.0.as_ref())
        .flat_map(|Obj(entry)| entry.errors.iter())
        .map(Json::to_text)
        .collect();
    let preview_id = preview
        .id
        .get()
        .filter(|id| id.is_filled())
        .map(Json::to_text)
        .unwrap_or_default();
    (errors, preview_id)
}

/// The rule a KQL preview runs: *request*'s query over *indices* (or its
/// data view), for the *seconds* of its window, raising at most *alerts*.
fn preview_payload(request: &QueryRequest, indices: &str, alerts: usize, seconds: i64) -> Object {
    let mut payload = Object::new();
    payload.insert("type".into(), "query".into());
    payload.insert("language".into(), "kuery".into());
    payload.insert("query".into(), Json::Str(request.text.clone()));
    payload.insert("name".into(), "opentide query preview".into());
    payload.insert(
        "description".into(),
        "Read-only preview run by opentide query".into(),
    );
    payload.insert("risk_score".into(), Json::Int(21));
    payload.insert("severity".into(), "low".into());
    payload.insert("interval".into(), Json::Str(format!("{seconds}s")));
    payload.insert("from".into(), Json::Str(format!("now-{seconds}s")));
    payload.insert("max_signals".into(), int(alerts));
    match (&request.data_view, request.index.is_empty()) {
        (Some(view), true) => {
            payload.insert("data_view_id".into(), Json::Str(view.clone()));
        }
        _ => {
            payload.insert(
                "index".into(),
                Json::Array(
                    indices
                        .split(',')
                        .map(|i| Json::Str(i.to_owned()))
                        .collect(),
                ),
            );
        }
    }
    payload
}

/// The rows of the alerts a preview raised: each without its `kibana.` and
/// `signal.` fields.
fn preview_rows(raised: &Hits) -> Vec<Json> {
    hit_rows(raised)
        .into_iter()
        .map(|row| match row {
            Json::Object(row) => Json::Object(
                row.into_iter()
                    .filter(|(key, _)| !key.starts_with("kibana.") && !key.starts_with("signal."))
                    .collect(),
            ),
            other => other,
        })
        .collect()
}

/// Whether a preview's alerts, searched as *searched*, may miss matches, and
/// whether Kibana stopped it at the alert cap, which is `truncated`. Any other
/// warning in its log makes the answer partial, as the backtest refuses it.
fn preview_completeness(preview: &Preview, searched: Completeness) -> (Completeness, bool) {
    let (capped, other): (Vec<String>, Vec<String>) = preview
        .logs()
        .flat_map(PreviewLog::warnings)
        .partition(|said| is_max_alerts_warning(said));
    let mut why = Vec::new();
    if preview.is_aborted() {
        why.push("Kibana aborted the preview before it finished".to_owned());
    }
    if !other.is_empty() {
        why.push(format!(
            "the rule preview reported warnings: {}",
            other.join("; ")
        ));
    }
    let completeness = if why.is_empty() {
        searched
    } else {
        if let Completeness::Partial(said) = searched {
            why.push(said);
        }
        Completeness::Partial(why.join("; "))
    };
    (completeness, !capped.is_empty())
}

async fn kuery_preview(
    client: &Client,
    cx: TenantContext<'_>,
    request: &QueryRequest,
    indices: &str,
    tenant: &str,
) -> Result<QueryOutcome, ConnectorError> {
    let alerts = (request.limit.saturating_add(1)).min(MAX_PREVIEW_ALERTS);
    let seconds = request.window.seconds();
    let payload = preview_payload(request, indices, alerts, seconds);
    let answer = client
        .preview_rule(
            cx,
            &Json::Object(payload),
            1,
            &utc_z(request.window.end),
            None,
        )
        .await?;
    let preview: Preview = body(&answer, tenant, "KQL preview")?;
    let (errors, preview_id) = preview_answer(&preview);
    if !errors.is_empty() {
        return Err(ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(answer.status),
            format!("Kibana refused the KQL query on {tenant}"),
            Some(errors.join("; ")),
        ));
    }
    if preview_id.is_empty() {
        return Err(crate::completeness::not_understood(
            PLATFORM,
            tenant,
            format!("Kibana returned no preview id on {tenant}"),
            None,
        ));
    }
    let search = object(vec![
        ("size", int(alerts)),
        (
            "query",
            object(vec![(
                "term",
                object(vec![(
                    "kibana.alert.rule.uuid",
                    Json::Str(preview_id.clone()),
                )]),
            )]),
        ),
        ("sort", newest_first()),
    ]);
    let url = client.es(&format!(
        "/.preview.alerts-security.alerts-{}/_search",
        seg(&cx.tenant.label, &client.space)?
    ));
    let found = client
        .call(
            cx,
            crate::transport::Method::POST,
            &url,
            Some(&search),
            false,
        )
        .await?;
    // The preview alerts index is created by the first alert a preview raises:
    // a preview that raised none, on a Kibana that never raised one, has no
    // index to read, which is no alerts. Any other refusal stays an error.
    // Kibana writes the alerts to its own cluster, so an `elasticsearch_url`
    // that points at another cluster never holds the index: it reads as 0 rows
    // too.
    let alerts_index = format!(".preview.alerts-security.alerts-{}", client.space);
    let (raised, completeness) = if is_index_not_found(&found, &alerts_index) {
        (Hits::default(), Completeness::Complete)
    } else {
        let hits = body::<SearchAnswer>(&found, tenant, "preview alerts")?.hits;
        let said = searched(&found, tenant, "/hits/hits", serde_json::Value::is_object)?;
        (hits, crate::completeness::elastic(&said))
    };
    let rows = preview_rows(&raised);
    let mut warnings = vec![
        "KQL runs only inside Kibana rules: the rows are the alerts a rule preview raised"
            .to_owned(),
    ];
    if request.limit.saturating_add(1) > MAX_PREVIEW_ALERTS {
        warnings.push(format!(
            "a preview raises at most {MAX_PREVIEW_ALERTS} alerts"
        ));
    }
    let (completeness, capped) = preview_completeness(&preview, completeness);
    let completeness = completeness.warn(&mut warnings);
    let kept = objects(&rows, request.limit);
    Ok(QueryOutcome {
        columns: columns_of(&kept),
        truncated: capped
            || rows.len() > request.limit
            || (rows.len() >= alerts && alerts <= request.limit),
        rows: kept,
        completeness,
        warnings,
        vendor_query_id: Some(preview_id),
        sent: None,
        language: Some("kuery".into()),
    })
}

/// `--index`, the data view's title, or the tenant's index.
async fn indices(
    client: &Client,
    cx: TenantContext<'_>,
    request: &QueryRequest,
    tenant: &str,
    setup_index: &[String],
) -> Result<String, ConnectorError> {
    if !request.index.is_empty() {
        return Ok(request.index.join(","));
    }
    if let Some(view) = &request.data_view {
        let answer = client.data_view(cx, view).await?;
        if answer.status != 200 {
            return Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(answer.status),
                format!(
                    "cannot read data view {view:?} on {tenant} (HTTP {})",
                    answer.status
                ),
                answer.not_json_detail(),
            ));
        }
        let Some(body) = answer.read::<DataViewAnswer>() else {
            return Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                Some(answer.status),
                format!("cannot read data view {view:?} on {tenant}"),
                answer.not_json_detail(),
            ));
        };
        if let Some(title) = body.title() {
            return Ok(title);
        }
    }
    if !setup_index.is_empty() {
        return Ok(setup_index.join(","));
    }
    Err(ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("no index to search on {tenant}"),
        Some("pass --index, or set index in the tenant's [tenants.setup]".into()),
    ))
}

// ---- query text: masking, ES|QL sources and aggregates, EQL sequences ----

/// `mask_query`: comments, and the contents of string literals and
/// backquoted identifiers, blanked; newlines kept. Each blanked character
/// becomes as many spaces as its UTF-8 bytes, so a byte offset in the mask is
/// the same byte offset in the text.
///
/// Proved over bytes (`mask::mask_bytes`, #2661): the mask has the text's
/// length, each byte is kept or a space, a line break is never touched, and a
/// UTF-8 text gives a UTF-8 mask, so the conversion back changes nothing.
pub fn mask_query(text: &str, keep_strings: bool) -> String {
    let masked = mask::mask_bytes(text.as_bytes(), keep_strings);
    // `mask_bytes` ensures UTF-8: the fallback is never taken.
    String::from_utf8(masked)
        .unwrap_or_else(|error| String::from_utf8_lossy(error.as_bytes()).into_owned())
}

/// The masking kernel, proved with Verus (#2661, `.agents/skills/verus/SKILL.md`):
/// over the bytes of the query, so the contract holds for every input.
mod mask;

fn edge(character: Option<char>) -> bool {
    character.is_some_and(|c| c.is_alphanumeric() || "_.*:-".contains(c))
}

/// Where `METADATA` starts as a keyword, any case.
fn metadata_at(masked: &str) -> Option<usize> {
    metadata_keywords(masked).next()
}

/// Where each `METADATA` keyword starts in *masked*, any case. ASCII
/// lowercasing keeps every byte where it is, so a match in the lowered text
/// is one in *masked*, and its ends are char boundaries.
fn metadata_keywords(masked: &str) -> impl Iterator<Item = usize> + '_ {
    let lowered = masked.to_ascii_lowercase();
    let mut from = 0;
    std::iter::from_fn(move || {
        while let Some(offset) = crate::cut(&lowered, from, lowered.len()).find("metadata") {
            let at = from + offset;
            from = at + "metadata".len();
            let before = crate::cut(masked, 0, at).chars().next_back();
            let after = crate::cut(masked, from, masked.len()).chars().next();
            if !edge(before) && !edge(after) {
                return Some(at);
            }
        }
        None
    })
}

/// `esql_sources`: the index sources of the `FROM` or `TS` command, comma-joined.
pub fn esql_sources(query: &str) -> String {
    static SET: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    static SOURCE: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    let set = SET.get_or_init(|| regex::Regex::new(r"(?i)^\s*SET\b[^;|]*;").ok());
    let source = SOURCE.get_or_init(|| regex::Regex::new(r"(?i)^\s*(?:FROM|TS)\b").ok());
    let (Some(set), Some(source)) = (set, source) else {
        return String::new();
    };
    let masked = mask_query(query, false);
    let plain = mask_query(query, true);
    let mut start = 0;
    // `start` adds up match ends.
    while let Some(statement) = set.find(crate::cut(&masked, start, masked.len())) {
        if statement.end() == 0 {
            break;
        }
        start += statement.end();
    }
    let Some(command) = source.find(crate::cut(&masked, start, masked.len())) else {
        return String::new();
    };
    let begin = start + command.end();
    let (masked_bytes, plain_bytes) = (masked.as_bytes(), plain.as_bytes());
    let mut top_masked: Vec<u8> = Vec::new();
    let mut top_plain: Vec<u8> = Vec::new();
    let mut depth = 0usize;
    for (index, &byte) in masked_bytes.iter().enumerate().skip(begin) {
        match byte {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            byte if depth == 0 => {
                if byte == b'|' {
                    break;
                }
                top_masked.push(byte);
                top_plain.push(plain_bytes.get(index).copied().unwrap_or(b' '));
            }
            _ => {}
        }
    }
    let mut head = String::from_utf8_lossy(&top_plain).into_owned();
    if let Some(at) = metadata_at(&String::from_utf8_lossy(&top_masked))
        && head.is_char_boundary(at)
    {
        head.truncate(at);
    }
    head.split(',')
        .map(|raw| {
            raw.trim()
                .trim_matches(|c| c == '"' || c == '\'' || c == '`')
        })
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join(",")
}

/// `esql_aggregates`: a pipeline step is `STATS`.
pub fn esql_aggregates(query: &str) -> bool {
    static STATS: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    let Some(stats) = STATS
        .get_or_init(|| regex::Regex::new(r"(?i)^\s*STATS\b").ok())
        .as_ref()
    else {
        return false;
    };
    mask_query(query, false)
        .split('|')
        .any(|step| stats.is_match(step))
}

/// `esql_has_metadata_id`: `METADATA … _id` outside comments and strings.
pub fn esql_has_metadata_id(query: &str) -> bool {
    static ID: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    let Some(id) = ID
        .get_or_init(|| regex::Regex::new(r"\b_id\b").ok())
        .as_ref()
    else {
        return false;
    };
    let masked = mask_query(query, false);
    metadata_keywords(&masked).any(|at| {
        let rest = crate::cut(&masked, at + "metadata".len(), masked.len());
        let segment = rest.split('|').next().unwrap_or_default();
        id.is_match(segment)
    })
}

/// Whether the EQL *query*, comments and literals masked, starts with
/// `sequence` (`eql_is_sequence`).
pub fn eql_is_sequence(query: &str) -> bool {
    static SEQUENCE: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    SEQUENCE
        .get_or_init(|| regex::Regex::new(r"(?i)^\s*sequence\b").ok())
        .as_ref()
        .is_some_and(|sequence| sequence.is_match(&mask_query(query, false)))
}

/// `eql_maxspan`: the sequence's `maxspan=` as written and in milliseconds.
pub fn eql_maxspan(query: &str) -> Option<(String, u128)> {
    static MAXSPAN: std::sync::OnceLock<Option<regex::Regex>> = std::sync::OnceLock::new();
    let maxspan = MAXSPAN
        .get_or_init(|| regex::Regex::new(r"(?i)\bmaxspan\s*=\s*((\d+)\s*(ms|s|m|h|d))\b").ok())
        .as_ref()?;
    let masked = mask_query(query, false);
    let found = maxspan.captures(&masked)?;
    let amount: u128 = found.get(2)?.as_str().parse().ok()?;
    let unit = match found.get(3)?.as_str().to_ascii_lowercase().as_str() {
        "ms" => 1,
        "s" => 1000,
        "m" => 60_000,
        "h" => 3_600_000,
        _ => 86_400_000,
    };
    Some((
        found.get(1)?.as_str().to_owned(),
        amount.saturating_mul(unit),
    ))
}

// ---- advisories ----

/// Kibana severity bands of the explicit risk score (RFC 0007 §3).
const RISK_BANDS: [(&str, i64, i64); 4] = [
    ("low", 0, 21),
    ("medium", 22, 47),
    ("high", 48, 73),
    ("critical", 74, 100),
];

/// The Kibana severity band of an explicit risk score (RFC 0007 §3), as
/// `(low, high)`; `None` for a severity outside the four.
pub fn risk_band(severity: &str) -> Option<(i64, i64)> {
    RISK_BANDS
        .iter()
        .find(|(name, _, _)| *name == severity)
        .map(|(_, low, high)| (*low, *high))
}

/// The log event an advisory code replaced, which its log line carries as
/// `legacy_event`; empty for an unknown code.
pub fn legacy_event(code: &str) -> &'static str {
    match code {
        "lookback_zero" => "elastic_lookback_zero_warning",
        "lookback_long" | "threshold_lookback" => "elastic_lookback_long_warning",
        "esql_metadata_id" => "elastic_esql_metadata_id_warning",
        "eql_maxspan_window" | "eql_maxspan_lookback" => "elastic_eql_maxspan_window_warning",
        "risk_band" => "elastic_risk_score_band_warning",
        "technique_not_enterprise" => "skipping_non_enterprise_technique",
        _ => "",
    }
}

/// The advisories a live check reports about an Elastic rule, as the codes
/// `opentide validate` and the language server name them. *severity* is the compiled rule's Kibana
/// `severity`; *suppression* the tenant's `setup.suppression`;
/// *non_enterprise* whether the rule names a technique outside ATT&CK
/// Enterprise. An unreadable duration is a [`DurationError`], never a
/// skipped advisory.
pub fn advisories(
    block: &Json,
    severity: &str,
    suppression: bool,
    non_enterprise: bool,
) -> Result<Vec<String>, DurationError> {
    use opentide_compile::duration::elastic_seconds;
    let mut warnings = Vec::new();
    let scheduling = block.get("scheduling").filter(|s| s.is_filled());
    let text = |key: &str, default: &str| {
        scheduling
            .and_then(|s| s.get(key))
            .filter(|value| !value.is_null())
            .map_or_else(|| default.to_owned(), Json::to_text)
    };
    let interval = text("interval", "5m");
    let lookback = text("lookback", "1m");
    let interval_secs = elastic_seconds(&interval, false)?;
    let lookback_secs = elastic_seconds(&lookback, true)?;
    let rule_type = block.get("type").and_then(Json::as_str).unwrap_or_default();
    if scheduling.is_some() && lookback_secs == 0 {
        warnings.push(opentide_core::codes::LOOKBACK_ZERO.to_owned());
    }
    if lookback_secs > 3600 {
        warnings.push(opentide_core::codes::LOOKBACK_LONG.to_owned());
    }
    if rule_type == "threshold" && lookback_secs > interval_secs {
        warnings.push(opentide_core::codes::THRESHOLD_LOOKBACK.to_owned());
    }
    let query = block
        .get("query")
        .filter(|q| q.is_filled())
        .map(Json::to_text);
    if rule_type == "esql"
        && let Some(query) = &query
        && !esql_aggregates(query)
        && !esql_has_metadata_id(query)
    {
        warnings.push(opentide_core::codes::ESQL_METADATA_ID.to_owned());
    }
    let score = match block.get("risk") {
        Some(Json::Int(score)) => Some(*score),
        Some(risk @ Json::Object(_)) => match risk.get("score") {
            Some(Json::Int(score)) => Some(*score),
            _ => None,
        },
        _ => None,
    };
    if let Some(score) = score
        && let Some((_, low, high)) = RISK_BANDS.iter().find(|(name, _, _)| *name == severity)
        && !(*low..=*high).contains(&score)
    {
        warnings.push(opentide_core::codes::RISK_BAND.to_owned());
    }
    if rule_type == "eql"
        && let Some(query) = &query
        && eql_is_sequence(query)
        && let Some((_, maxspan_ms)) = eql_maxspan(query)
    {
        // `elastic_seconds` bounds a duration at `ELASTIC_MAX_SECONDS` (#1982), so
        // these stay exact in `u128`; the saturating arithmetic still keeps the
        // milliseconds from ever wrapping into a small window (#1928).
        let lookback_ms = lookback_secs.saturating_mul(1000);
        let window_ms = interval_secs
            .saturating_add(lookback_secs)
            .saturating_mul(1000);
        if maxspan_ms > window_ms {
            warnings.push(opentide_core::codes::EQL_MAXSPAN_WINDOW.to_owned());
        } else if maxspan_ms > lookback_ms {
            warnings.push(opentide_core::codes::EQL_MAXSPAN_LOOKBACK.to_owned());
        }
    }
    if !suppression && block.get("suppression").is_some_and(|s| !s.is_null()) {
        warnings.push("suppression_omitted_basic_license".to_owned());
    }
    if non_enterprise {
        warnings.push(opentide_core::codes::TECHNIQUE_NOT_ENTERPRISE.to_owned());
    }
    Ok(warnings)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The masking as it was written before it was proved (#2661): text
    /// functions, `str::find` and `from_utf8_lossy`.
    fn mask_reference(text: &str, keep_strings: bool) -> String {
        let bytes = text.as_bytes();
        let mut out = bytes.to_vec();
        let blank = |out: &mut Vec<u8>, start: usize, end: usize| {
            for byte in &mut out[start..end] {
                if *byte != b'\r' && *byte != b'\n' {
                    *byte = b' ';
                }
            }
        };
        let length = bytes.len();
        let mut i = 0;
        while i < length {
            if bytes[i..].starts_with(b"//") {
                let end = bytes[i..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(length, |offset| i + offset);
                blank(&mut out, i, end);
                i = end;
            } else if bytes[i..].starts_with(b"/*") {
                let mut depth = 1;
                let mut j = i + 2;
                while j < length && depth > 0 {
                    if bytes[j..].starts_with(b"/*") {
                        depth += 1;
                        j += 2;
                    } else if bytes[j..].starts_with(b"*/") {
                        depth -= 1;
                        j += 2;
                    } else {
                        j += 1;
                    }
                }
                let end = j.min(length);
                blank(&mut out, i, end);
                i = end;
            } else if bytes[i..].starts_with(b"\"\"\"") {
                // Past the ASCII `"""` at `i`.
                let close = crate::cut(text, i + 3, length)
                    .find("\"\"\"")
                    .map(|offset| i + 3 + offset);
                let content_end = close.unwrap_or(length);
                let mut end = length.min(content_end + 3);
                while end < length && end < content_end + 5 && bytes[end] == b'"' {
                    end += 1;
                }
                if !keep_strings {
                    blank(&mut out, i + 3, content_end);
                }
                i = end;
            } else if bytes[i] == b'"' || bytes[i] == b'`' {
                let quote = bytes[i];
                let mut j = i + 1;
                let mut closing = (length, length);
                while j < length {
                    let byte = bytes[j];
                    if quote == b'"' && byte == b'\\' {
                        j += 2;
                    } else if byte == quote {
                        if quote == b'`' && bytes[j..].starts_with(b"``") {
                            j += 2;
                            continue;
                        }
                        closing = (j, j + 1);
                        break;
                    } else {
                        j += 1;
                    }
                }
                if !keep_strings {
                    blank(&mut out, i + 1, closing.0.min(length));
                }
                i = closing.1;
            } else {
                i += 1;
            }
        }
        // Every byte replaced is a whole character's (ASCII delimiters bound
        // each blanked run), so the mask is UTF-8.
        String::from_utf8_lossy(&out).into_owned()
    }

    #[test]
    fn the_proved_mask_is_the_mask_it_replaced_and_keeps_every_length_and_line_break() {
        // A small alphabet of every byte the mask looks at, and a multi-byte
        // character after each, so a delimiter sits next to continuation bytes.
        const PIECES: [&str; 15] = [
            "/", "*", "\"", "`", "\\", "\n", "\r", "a", "é", "日", "😀", "\"\"\"", "//", "/*", "*/",
        ];
        let mut seed: u64 = 0x2661;
        let mut next = move |bound: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(seed >> 33).unwrap() % bound
        };
        for _ in 0..20_000 {
            let text: String = (0..next(24)).map(|_| PIECES[next(PIECES.len())]).collect();
            for keep_strings in [false, true] {
                let masked = mask_query(&text, keep_strings);
                assert_eq!(masked, mask_reference(&text, keep_strings), "{text:?}");
                assert_eq!(masked.len(), text.len(), "{text:?}");
                for (kept, original) in masked.bytes().zip(text.bytes()) {
                    assert!(kept == original || kept == b' ', "{text:?}");
                    assert!(
                        !matches!(original, b'\n' | b'\r') || kept == original,
                        "{text:?}"
                    );
                }
            }
        }
    }

    /// A body that is not the rule the request names is refused with the
    /// text the deploy has always reported, one variant for each.
    #[test]
    fn a_deploy_body_that_is_not_the_rule_is_refused_in_words() {
        let refused = |body: &str| deploy_body(body.as_bytes(), "r-1").unwrap_err().to_string();
        assert!(refused("{").starts_with("the compiled body is not JSON: "));
        assert_eq!(
            refused(r#"{"payload": {"rule_id": "r-1"}, "block": 1}"#),
            "the body's block is not an elastic block"
        );
        assert_eq!(
            refused(r#"{"payload": 1}"#),
            "the body's payload is not a Kibana rule"
        );
        assert_eq!(
            refused(r#"{"block": {}}"#),
            "the body has a block but no payload"
        );
        assert_eq!(refused("[]"), "the compiled body is not a Kibana rule");
        assert_eq!(
            refused(r#"{"payload": {"rule_id": "r-2"}}"#),
            "the Kibana rule's rule_id is \"r-2\", not the request's \"r-1\""
        );
        assert_eq!(
            refused(r#"{"payload": {}}"#),
            "the Kibana rule has no rule_id; the request's is \"r-1\""
        );
        // A bare Kibana rule and a wrapped one both pass.
        let (payload, block) = deploy_body(br#"{"rule_id": "r-1"}"#, "r-1").unwrap();
        assert_eq!(payload.get("rule_id").and_then(Json::as_str), Some("r-1"));
        assert!(block.is_none());
        let wrapped = br#"{"payload": {"rule_id": "r-1"}, "block": {"type": "query"}}"#;
        assert!(deploy_body(wrapped, "r-1").unwrap().1.is_some());
    }

    /// The JSON text `text` as a rule body.
    fn rule_json(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    /// The body a replace sends for `block`, `payload` and the tenant's rule
    /// `remote`, as `update_body` completes it.
    fn completed(payload: &str, remote: &str, block: &str) -> Json {
        update_body(&rule_json(remote), &rule_json(payload), &rule_json(block))
    }

    /// A field the block's `actions` or `exceptions` table no longer sends is
    /// left out of the body, not copied back from the tenant (RFC 0024
    /// section 11.2): the `PUT` replaces the rule, and `holds` reports the
    /// tenant's value as a difference. A field the block has no table for,
    /// or cannot set, keeps the tenant's value, and a rule the tenant holds
    /// as compiled is still skipped.
    #[test]
    fn a_field_a_block_table_no_longer_sends_is_dropped_not_kept() {
        let remote = r#"{"actions": [{"id": "c1"}], "response_actions": [{"action_type_id": ".endpoint"}],
            "timeline_id": "t1", "timeline_title": "T", "exceptions_list": [{"id": "e1"}],
            "throttle": "rule", "output_index": ".alerts"}"#;
        // Both tables are in the block and send nothing of these.
        let both = r#"{"actions": {"notify": null}, "exceptions": {"endpoint": false}}"#;
        let body = completed(r#"{"rule_id": "r"}"#, remote, both);
        assert_eq!(
            body,
            rule_json(r#"{"rule_id": "r", "throttle": "rule", "output_index": ".alerts"}"#)
        );
        assert!(!holds(&rule_json(remote), &body));
        // Each managed key, held non-empty and omitted, is a difference.
        for key in [
            "actions",
            "response_actions",
            "timeline_id",
            "timeline_title",
            "exceptions_list",
        ] {
            let held = rule_json(remote)
                .as_object()
                .unwrap()
                .get(key)
                .unwrap()
                .clone();
            let mut held_rule = Object::new();
            held_rule.insert("rule_id".into(), "r".into());
            held_rule.insert(key.into(), held);
            let body = completed(
                r#"{"rule_id": "r"}"#,
                &Json::Object(held_rule.clone()).to_text(),
                both,
            );
            assert_eq!(body, rule_json(r#"{"rule_id": "r"}"#), "{key}");
            assert!(!holds(&Json::Object(held_rule), &body), "{key}");
        }
        // No table in the block: the tenant's own stay.
        let body = completed(r#"{"rule_id": "r"}"#, remote, r#"{"actions": null}"#);
        let mut kept = rule_json(remote).as_object().cloned().unwrap();
        kept.insert("rule_id".into(), "r".into());
        assert_eq!(body, Json::Object(kept));
        // One the block still sends is kept; `respond` removed is dropped.
        let body = completed(
            r#"{"rule_id": "r", "actions": [{"id": "c2"}]}"#,
            r#"{"actions": [{"id": "c1"}], "response_actions": [{"a": 1}]}"#,
            r#"{"actions": {"notify": [{"id": "c2"}]}}"#,
        );
        assert_eq!(
            body,
            rule_json(r#"{"rule_id": "r", "actions": [{"id": "c2"}]}"#)
        );
        // A field the tenant holds empty is no difference, so an unchanged
        // read-back still skips.
        let held = r#"{"id": "k", "rule_id": "r", "actions": [], "exceptions_list": [],
            "timeline_id": "", "revision": 3, "max_signals": 100, "interval": "5m"}"#;
        let body = completed(
            r#"{"rule_id": "r"}"#,
            held,
            r#"{"actions": {}, "exceptions": {}}"#,
        );
        assert_eq!(body, rule_json(r#"{"rule_id": "r"}"#));
        assert!(holds(&rule_json(held), &body));
    }

    /// A rule Kibana holds as a replace would leave it is not written again
    /// (#1711): the fields Kibana writes itself, empty defaults, nested
    /// empties and a number's form are not differences; a changed value, a
    /// field opentide no longer sends that still holds a value, or a field
    /// the tenant lacks are.
    #[test]
    fn a_rule_is_held_when_a_replace_would_change_nothing() {
        let sent = r#"{"rule_id": "r", "type": "query", "name": "N", "risk_score": 73,
            "threat": [{"framework": "MITRE ATT&CK", "technique": [{"id": "T1059"}]}],
            "enabled": true}"#;
        let held = r#"{"id": "kb-1", "rule_id": "r", "type": "query", "name": "N",
            "risk_score": 73.0, "enabled": true, "revision": 4, "version": 2,
            "created_at": "x", "updated_at": "y", "immutable": false,
            "rule_source": {"type": "internal"}, "max_signals": 100, "interval": "5m",
            "references": [], "risk_score_mapping": [], "note": "",
            "threat": [{"framework": "MITRE ATT&CK", "technique": [{"id": "T1059", "subtechnique": []}]}]}"#;
        assert!(holds(&rule_json(held), &rule_json(sent)));
        let changed = held.replace(r#""name": "N""#, r#""name": "Old""#);
        assert!(!holds(&rule_json(&changed), &rule_json(sent)));
        // A field the rule no longer sends keeps its value until replaced.
        let stale = held.replace(r#""note": """#, r#""note": "old note""#);
        assert!(!holds(&rule_json(&stale), &rule_json(sent)));
        let raised = held.replace(r#""max_signals": 100"#, r#""max_signals": 500"#);
        assert!(!holds(&rule_json(&raised), &rule_json(sent)));
        let missing = held.replace(r#""risk_score": 73.0, "#, "");
        assert!(!holds(&rule_json(&missing), &rule_json(sent)));
        let more = held.replace(
            r#""technique": [{"id": "T1059", "subtechnique": []}]"#,
            r#""technique": [{"id": "T1059"}, {"id": "T1027"}]"#,
        );
        assert!(!holds(&rule_json(&more), &rule_json(sent)));
        // `opentide drift` agrees with the deploy on each of them.
        for held in [held, &*changed, &*stale, &*raised, &*missing, &*more] {
            let (held, sent) = (rule_json(held), rule_json(sent));
            assert_eq!(
                crate::drift::diff(&sent, &held, &DRIFT).is_empty(),
                holds(&held, &sent),
                "{held:?}"
            );
        }
    }

    /// The rule Kibana holds for the unchanged checks below: what a deploy of
    /// `BASE_SENT` leaves, plus what Kibana adds.
    const BASE_SENT: &str = r#"{"rule_id": "r", "type": "query", "name": "N", "enabled": true}"#;

    /// `BASE_SENT` held with `extra` members added (a JSON object's members,
    /// without braces).
    fn held_with(extra: &str) -> Json {
        rule_json(&format!(
            r#"{{"rule_id": "r", "type": "query", "name": "N", "enabled": true, {extra}}}"#
        ))
    }

    /// #3600, an omitted key at Kibana's default: the `PUT` returns it there,
    /// so the rule is held.
    #[test]
    fn an_omitted_key_at_its_default_is_held() {
        let held =
            held_with(r#""max_signals": 100, "interval": "5m", "from": "now-6m", "to": "now""#);
        assert!(holds(&held, &rule_json(BASE_SENT)));
        // `max_signals` as a float is the same number.
        assert!(holds(
            &held_with(r#""max_signals": 100.0"#),
            &rule_json(BASE_SENT)
        ));
    }

    /// #3600, an omitted key set by hand in Kibana: each is a difference,
    /// whether the block can set the key (a default exists for it or not).
    #[test]
    fn an_omitted_key_set_by_hand_is_a_difference() {
        for extra in [
            r#""max_signals": 500"#,
            r#""interval": "1h""#,
            r#""from": "now-1d""#,
            r#""to": "now-1m""#,
            r#""note": "by hand""#,
            r#""tags": ["by-hand"]"#,
            r#""risk_score_mapping": [{"field": "f", "operator": "equals", "value": "v"}]"#,
            r#""timestamp_override_fallback_disabled": true"#,
            // A key the block cannot set, and no default of Kibana's.
            r#""unknown_key": "x""#,
        ] {
            assert!(!holds(&held_with(extra), &rule_json(BASE_SENT)), "{extra}");
        }
        // A `false` is no empty value: where Kibana's default is uncertain,
        // the key is a difference.
        assert!(!holds(
            &held_with(r#""timestamp_override_fallback_disabled": false"#),
            &rule_json(BASE_SENT)
        ));
        // A default on a key it is not the default of is a difference.
        assert!(!holds(
            &held_with(r#""max_signals": 5"#),
            &rule_json(BASE_SENT)
        ));
        assert!(!holds(
            &held_with(r#""name_override": "5m""#),
            &rule_json(BASE_SENT)
        ));
    }

    /// #3600, an omitted key held empty: `null`, `""`, `[]` and `{}` are what
    /// the `PUT` returns, not differences.
    #[test]
    fn an_omitted_key_held_empty_is_held() {
        let held = held_with(
            r#""note": "", "setup": null, "tags": [], "references": [], "threat": [],
            "risk_score_mapping": [], "severity_mapping": [], "investigation_fields": {},
            "license": "", "false_positives": [], "author": []"#,
        );
        assert!(holds(&held, &rule_json(BASE_SENT)));
    }

    /// #3600, the preserved fields: without their table, a block keeps the
    /// tenant's (`actions`, `exceptions_list`, `throttle`, `meta`, …), so a
    /// value set in Kibana is no difference; with the table, the body omits
    /// the field and the tenant's value is one. The fields no block sets are
    /// always the tenant's.
    #[test]
    fn a_preserved_field_is_the_tenants_without_its_table() {
        let held = held_with(
            r#""actions": [{"id": "c1"}], "exceptions_list": [{"id": "e1"}],
            "response_actions": [{"action_type_id": ".endpoint"}], "timeline_id": "t1",
            "throttle": "rule", "meta": {"from": "1m"}, "output_index": ".alerts",
            "namespace": "default", "items_per_search": 9, "concurrent_searches": 2"#,
        );
        let payload = rule_json(BASE_SENT);
        for block in [r#"null"#, r#"{"type": "query"}"#, r#"{"actions": null}"#] {
            assert!(
                unchanged(&held, &payload, false, &rule_json(block)),
                "{block}"
            );
        }
        // The table is the whole truth for what it owns: `actions` and the
        // fields that go with it, `exceptions` and `exceptions_list`.
        for table in [
            r#"{"actions": {"notify": null}}"#,
            r#"{"exceptions": {"endpoint": false}}"#,
        ] {
            assert!(
                !unchanged(&held, &payload, false, &rule_json(table)),
                "{table}"
            );
        }
        // What no block sets stays the tenant's whatever the block holds.
        let only = held_with(r#""throttle": "rule", "output_index": ".alerts""#);
        let both = r#"{"actions": {}, "exceptions": {}}"#;
        assert!(unchanged(&only, &payload, false, &rule_json(both)));
    }

    /// #3600, the server-owned fields and `required_fields[].ecs`: Kibana
    /// writes them, so no value there is a difference.
    #[test]
    fn a_server_owned_field_is_no_difference() {
        let held = held_with(
            r#""id": "k", "revision": 9, "version": 4, "created_at": "x", "updated_at": "y",
            "created_by": "elastic", "updated_by": "someone", "immutable": false,
            "rule_source": {"type": "internal"}, "execution_summary": {"status": "failed"},
            "required_fields": [{"name": "a", "type": "keyword", "ecs": true}]"#,
        );
        let sent = rule_json(
            r#"{"rule_id": "r", "type": "query", "name": "N", "enabled": true,
            "required_fields": [{"name": "a", "type": "keyword"}]}"#,
        );
        assert!(holds(&held, &sent));
        // `ecs` is ignored, nothing else in the entry is.
        let renamed = rule_json(
            r#"{"rule_id": "r", "type": "query", "name": "N", "enabled": true,
            "required_fields": [{"name": "b", "type": "keyword", "ecs": true}]}"#,
        );
        assert!(!holds(&renamed, &sent));
        // `opentide drift` ignores the same, and so agrees.
        let (held_rule, sent_rule) = (&held, &sent);
        assert!(crate::drift::diff(sent_rule, held_rule, &DRIFT).is_empty());
        assert!(!crate::drift::diff(&sent, &renamed, &DRIFT).is_empty());
    }

    /// Every omitted-key class above gives the same verdict in `opentide
    /// drift`'s profile as in the deploy's check (drift 1.3: the profile only
    /// explains the check).
    #[test]
    fn drift_explains_each_omitted_key_class_as_the_check_decides() {
        let sent = rule_json(BASE_SENT);
        for extra in [
            r#""max_signals": 100"#,
            r#""max_signals": 500"#,
            r#""interval": "1h""#,
            r#""note": """#,
            r#""note": "x""#,
            r#""timestamp_override_fallback_disabled": false"#,
            r#""unknown_key": 1"#,
            r#""id": "k", "revision": 2"#,
        ] {
            let held = held_with(extra);
            assert_eq!(
                crate::drift::diff(&sent, &held, &DRIFT).is_empty(),
                holds(&held, &sent),
                "{extra}"
            );
        }
    }

    /// #1142: a rule write Kibana answers with a redirect the client could
    /// not follow fails the rule; a 2xx is written.
    #[test]
    fn a_redirect_answer_is_no_rule_written() {
        let answer = |status: u16| crate::answer::Answer {
            earlier_copy_may_have_run: false,
            status,
            content_type: None,
            body: br#"{"message": "moved"}"#.to_vec(),
            elapsed: std::time::Duration::ZERO,
            credentials: crate::answer::Credentials::default(),
        };
        assert!(matches!(
            write_failed(&answer(307), "create_elastic_rule_failed", "lab"),
            Ok(Some(Deployed::Failed {
                status: Some(307),
                ..
            }))
        ));
        assert!(matches!(
            write_failed(&answer(200), "create_elastic_rule_failed", "lab"),
            Ok(None)
        ));
    }

    /// A repeated key is its last value, and a body `Json` refuses is not an
    /// answer: the typed reads see what the `Json` chains saw (#2448).
    #[test]
    fn a_missing_index_is_read_as_json_reads_it() {
        let answer = |status: u16, body: &str| crate::answer::Answer {
            earlier_copy_may_have_run: false,
            status,
            content_type: None,
            body: body.as_bytes().to_vec(),
            elapsed: std::time::Duration::ZERO,
            credentials: crate::answer::Credentials::default(),
        };
        let found = |body: &str| is_index_not_found(&answer(404, body), "idx");
        assert!(found(
            r#"{"error":{"type":"x","type":"index_not_found_exception"}}"#
        ));
        assert!(found(
            r#"{"error":{"type":"index_not_found_exception","index":"a","index":"idx"}}"#
        ));
        assert!(found(
            r#"{"error":null,"error":{"type":"index_not_found_exception"}}"#
        ));
        assert!(!found(
            r#"{"error":{"type":"index_not_found_exception"},"error":null}"#
        ));
        for body in [
            r#"{"error":{"type":"index_not_found_exception"},"x":1e999}"#,
            r#"{"error":{"type":"index_not_found_exception"},"x":"\ud800"}"#,
        ] {
            assert!(!found(body), "{body}");
        }
        assert!(kibana_error(&answer(400, r#"{"message":"m","message":"n"}"#)).contains('n'));
    }

    /// RC2-3: only Elasticsearch's own 404 for the index read is no data.
    #[test]
    fn only_a_missing_index_answer_is_index_not_found() {
        let answer = |status: u16, body: &str| crate::answer::Answer {
            earlier_copy_may_have_run: false,
            status,
            content_type: None,
            body: body.as_bytes().to_vec(),
            elapsed: std::time::Duration::ZERO,
            credentials: crate::answer::Credentials::default(),
        };
        let found = |status: u16, body: &str| is_index_not_found(&answer(status, body), "idx");
        let missing = r#"{"error":{"root_cause":[{"type":"index_not_found_exception","reason":"no such index [idx]","resource.id":"idx","index":"idx"}],"type":"index_not_found_exception","index":"idx","resource.id":"idx"},"status":404}"#;
        assert!(found(404, missing));
        // The type only in the root cause, as a wrapped error has it, and an
        // error that names no index.
        let wrapped = r#"{"error":{"root_cause":[{"type":"index_not_found_exception"}],"type":"search_phase_execution_exception"}}"#;
        assert!(found(404, wrapped));
        assert!(found(
            404,
            r#"{"error":{"type":"index_not_found_exception","reason":"no such index [idx]"}}"#
        ));
        // The same body under another status, another 404, and no JSON.
        assert!(!found(200, missing));
        assert!(!found(400, missing));
        assert!(!found(
            404,
            r#"{"error":{"type":"resource_not_found_exception"}}"#
        ));
        assert!(!found(404, r#"{"message":"Not Found"}"#));
        assert!(!found(404, "<html>404</html>"));
        assert!(!found(404, r#"{"error":"index_not_found_exception"}"#));
        // A missing index the request did not name, by `index` or `resource.id`.
        let other = r#"{"error":{"type":"index_not_found_exception","index":"other","resource.id":"other"}}"#;
        assert!(!found(404, other));
        assert!(!found(
            404,
            r#"{"error":{"type":"index_not_found_exception","resource.id":"other"}}"#
        ));
        assert!(!found(
            404,
            r#"{"error":{"root_cause":[{"type":"index_not_found_exception","index":"other"}],"type":"x"}}"#
        ));
    }

    /// A body read as the object type `T`, as a query run reads an answer.
    fn read<T: DeserializeOwned + Default>(text: &str) -> T {
        crate::reply::read(text.as_bytes()).unwrap()
    }

    /// An answer's rows as compact JSON.
    fn compact(rows: Vec<Json>) -> Vec<String> {
        rows.iter().map(Json::to_compact).collect()
    }

    #[test]
    fn an_esql_answer_is_its_columns_and_the_rows_of_its_values() {
        let (columns, rows) = esql_answer(&read(
            r#"{"columns":[{"name":"a","type":"keyword"},{"name":7,"type":null},{"type":"long"},
                           3,null,"x",[1],{"name":null},{"name":["n"],"type":5}],
                "values":[["x",1,2,3,4,5,6,7,8],[],"y",null,{"a":1},["z"]],"is_partial":true}"#,
        ));
        let described: Vec<(String, Option<String>)> = columns
            .iter()
            .map(|column| (column.name.clone(), column.kind.clone()))
            .collect();
        assert_eq!(
            described,
            [
                ("a".to_owned(), Some("keyword".to_owned())),
                ("7".to_owned(), None),
                ("null".to_owned(), Some("long".to_owned())),
                ("null".to_owned(), None),
                (r#"["n"]"#.to_owned(), Some("5".to_owned())),
            ]
        );
        // A later column of the same name takes the value; a row has as many cells as columns.
        assert_eq!(
            compact(rows),
            [
                r#"{"a":"x","7":1,"null":3,"[\"n\"]":4}"#,
                "{}",
                r#"{"a":"z"}"#
            ]
        );
        for answer in [
            r#"{"columns":{},"values":{}}"#,
            r#"{"columns":"x","values":"y"}"#,
            r#"{"columns":null,"values":null}"#,
            "[]",
            "null",
            "7",
        ] {
            let (columns, rows) = esql_answer(&read(answer));
            assert!(columns.is_empty() && rows.is_empty(), "{answer}");
        }
        // Values without columns are rows of nothing.
        assert_eq!(
            compact(esql_answer(&read(r#"{"values":[[1],[2]]}"#)).1),
            ["{}", "{}"]
        );
    }

    #[test]
    fn eql_events_and_sequences_are_rows_in_order() {
        let hits: Hits = read(
            r#"{"events":[{"_index":"i1","_source":{"a":{"b":1}}},3,{"_source":5},{"_index":null}],
                "sequences":[
                  {"events":[{"_index":"i2","_source":{"c":2}},"x"]},
                  "not a sequence",
                  {"events":{"a":1}},
                  {"events":[{"_source":{"d":4}}]}
                ]}"#,
        );
        assert_eq!(
            compact(eql_rows(&hits)),
            [
                r#"{"_index":"i1","a.b":1}"#,
                "{}",
                "{}",
                r#"{"_sequence":1,"_index":"i2","c":2}"#,
                r#"{"_sequence":4,"d":4}"#,
            ]
        );
        for hits in [
            "{}",
            r#"{"events":"x","sequences":{}}"#,
            r#"{"events":null,"sequences":null}"#,
            "[]",
            "null",
        ] {
            assert!(eql_rows(&read(hits)).is_empty(), "{hits}");
        }
    }

    #[test]
    fn the_hits_of_a_search_are_the_objects_of_its_list_and_the_total_an_integer() {
        let found: Hits = read(
            r#"{"total":{"value":12,"relation":"eq"},"hits":[
                {"_index":"i","_sequence":null,"_source":{"x":[1]}},7,"y",null,[{"_source":{}}],{}]}"#,
        );
        assert_eq!(
            compact(hit_rows(&found)),
            [r#"{"_sequence":null,"_index":"i","x":[1]}"#, "{}"]
        );
        assert_eq!(total(&found), 12);
        for (total_member, expected) in [
            ("5", 5),
            (r#"{"value":3}"#, 3),
            (r#"{"value":"3"}"#, 0),
            (r#"{"value":null}"#, 0),
            (r#"{"relation":"eq"}"#, 0),
            ("1.5", 0),
            (r#""5""#, 0),
            ("null", 0),
            ("[5]", 0),
            ("18446744073709551615", 0),
        ] {
            assert_eq!(
                total(&read(&format!(r#"{{"total":{total_member}}}"#))),
                expected,
                "{total_member}"
            );
        }
        assert_eq!(total(&read("{}")), 0);
        for hits_member in ["{}", r#""x""#, "null", "7", "[1]"] {
            let body: SearchAnswer = read(&format!(r#"{{"hits":{hits_member}}}"#));
            assert!(hit_rows(&body.hits).is_empty(), "{hits_member}");
            assert_eq!(total(&body.hits), 0, "{hits_member}");
        }
    }

    #[test]
    fn a_preview_answer_is_its_log_errors_and_its_preview_id() {
        let preview = |text: &str| preview_answer(&read(text));
        assert_eq!(
            preview(
                r#"{"logs":[{"errors":["e1",2,null,["x"]]},{"errors":"not a list"},3,null,
                            {"warnings":["w"]},{"errors":[{"a":"b"}]}],"previewId":"p-1"}"#
            ),
            (
                vec![
                    "e1".to_owned(),
                    "2".to_owned(),
                    "null".to_owned(),
                    r#"["x"]"#.to_owned(),
                    r#"{"a":"b"}"#.to_owned()
                ],
                "p-1".to_owned()
            )
        );
        for (id, expected) in [
            (r#""p""#, "p"),
            ("7", "7"),
            (r#""""#, ""),
            ("null", ""),
            ("[]", ""),
            ("{}", ""),
            ("false", "false"),
            (r#"["p"]"#, r#"["p"]"#),
        ] {
            assert_eq!(
                preview(&format!(r#"{{"previewId":{id}}}"#)),
                (Vec::new(), expected.to_owned()),
                "{id}"
            );
        }
        for logs in ["{}", r#""x""#, "null", "7"] {
            assert!(
                preview(&format!(r#"{{"logs":{logs}}}"#)).0.is_empty(),
                "{logs}"
            );
        }
    }

    /// What a refused query's answer says, or `Ok` for one that is read.
    fn refused_with(status: u16, text: &str) -> Result<String, String> {
        let mut answer = crate::answer::answer_to_bearer(text);
        answer.status = status;
        match body::<Object>(&answer, "t", "ES|QL") {
            Ok(body) => Ok(Json::Object(body).to_compact()),
            Err(
                ConnectorError::Refused {
                    message, detail, ..
                }
                | ConnectorError::Inconclusive {
                    message, detail, ..
                },
            ) => Err(format!("{message} | {}", detail.unwrap_or_default())),
            Err(other) => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_query_answer_that_is_not_an_object_is_an_empty_one() {
        assert_eq!(
            refused_with(200, r#"{"a":[1,{"b":2}]}"#),
            Ok(r#"{"a":[1,{"b":2}]}"#.to_owned())
        );
        for text in ["[1]", "null", "7", r#""x""#, "true"] {
            assert_eq!(refused_with(200, text), Ok("{}".to_owned()), "{text}");
        }
        for text in ["", "<html>", r#"{"a":1} x"#] {
            let refused = refused_with(200, text).unwrap_err();
            assert!(
                refused.starts_with("Elastic did not answer the ES|QL query on t with JSON"),
                "{text}: {refused}"
            );
        }
    }

    #[test]
    fn a_refused_query_says_its_root_cause_then_its_reason_then_its_message() {
        for (text, expected) in [
            (
                r#"{"error":{"root_cause":[{"reason":"r"}],"reason":"e"}}"#,
                "r",
            ),
            (
                r#"{"error":{"root_cause":{"reason":"r"},"reason":"e"}}"#,
                "r",
            ),
            (
                r#"{"error":{"root_cause":[{"reason":""}],"reason":"e"}}"#,
                "e",
            ),
            (
                r#"{"error":{"root_cause":[{"type":"t"}],"reason":"e"}}"#,
                "e",
            ),
            (r#"{"error":{"root_cause":["x"],"reason":"e"}}"#, "e"),
            (r#"{"error":{"root_cause":[],"reason":"e"}}"#, "e"),
            (r#"{"error":{"root_cause":"x","reason":"e"}}"#, "e"),
            (r#"{"error":{"root_cause":[{"reason":7}]}}"#, "7"),
            (r#"{"error":{"root_cause":[{"reason":["a"]}]}}"#, r#"["a"]"#),
            (r#"{"error":{"reason":7},"message":"m"}"#, "7"),
            (r#"{"error":{"reason":""},"message":"m"}"#, "m"),
            (r#"{"error":{},"message":"m"}"#, "m"),
            (r#"{"error":"plain","message":"m"}"#, "plain"),
            (r#"{"error":7}"#, "7"),
            (r#"{"error":["a"]}"#, r#"["a"]"#),
            (r#"{"error":"","message":"m"}"#, "m"),
            (r#"{"error":null,"message":"m"}"#, "m"),
            (r#"{"message":"m"}"#, "m"),
            (r#"{"message":7}"#, "7"),
            (r#"{"message":["a"]}"#, r#"["a"]"#),
        ] {
            assert_eq!(
                refused_with(400, text),
                Err(format!(
                    "Elastic refused the ES|QL query on t (HTTP 400) | {expected}"
                )),
                "{text}"
            );
        }
        // Nothing to say: the body's own text, at most 500 characters.
        for text in [
            r#"{"error":{}}"#,
            r#"{"message":""}"#,
            "{}",
            "[1]",
            "null",
            "7",
            r#""x""#,
        ] {
            assert_eq!(
                refused_with(500, text),
                Err(format!(
                    "Elastic refused the ES|QL query on t (HTTP 500) | {text}"
                )),
                "{text}"
            );
        }
        let long = format!(r#"{{"x":"{}"}}"#, "é".repeat(600));
        let refused = refused_with(500, &long).unwrap_err();
        assert_eq!(
            refused.chars().count(),
            "Elastic refused the ES|QL query on t (HTTP 500) | "
                .chars()
                .count()
                + 500
        );
    }

    #[test]
    fn an_error_payload_does_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let answer = answer_to_bearer(&format!(
            r#"{{"error":{{"type":"t","reason":"bad {TEST_BEARER}"}}}}"#
        ));
        let (kind, reason, blob) = error_payload(&answer);
        assert_eq!((kind.as_str(), reason.as_str()), ("t", "bad ***"));
        assert!(!blob.contains(TEST_BEARER), "{blob}");
    }

    #[test]
    fn a_refused_query_does_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let refused = |body: &str| match body_of(body).unwrap_err() {
            ConnectorError::Refused { detail, .. } => detail.unwrap(),
            other => panic!("{other:?}"),
        };
        fn body_of(text: &str) -> Result<Object, ConnectorError> {
            body(&answer_to_bearer(text), "t", "ES|QL")
        }
        for (body, reason) in [
            (
                r#"{"error":{"root_cause":[{"reason":"r TOKEN"}]}}"#,
                "r ***",
            ),
            (r#"{"error":{"reason":"e TOKEN"}}"#, "e ***"),
            (r#"{"error":"plain TOKEN"}"#, "plain ***"),
            (r#"{"message":"m TOKEN"}"#, "m ***"),
        ] {
            assert_eq!(refused(&body.replace("TOKEN", TEST_BEARER)), reason);
        }
    }

    #[test]
    fn kibana_says_its_message_when_it_is_filled_else_the_body() {
        let said = |text: &str| kibana_error(&crate::answer::answer_to_bearer(text));
        for (body, expected) in [
            (r#"{"message":"m"}"#, "m"),
            (r#"{"message":7}"#, "7"),
            (r#"{"message":["a",1]}"#, r#"["a",1]"#),
            (r#"{"message":{"k":"v"}}"#, r#"{"k":"v"}"#),
            (r#"{"message":false}"#, "false"),
        ] {
            assert_eq!(said(body), expected, "{body}");
        }
        for body in [
            r#"{"message":""}"#,
            r#"{"message":null}"#,
            r#"{"message":[]}"#,
            r#"{"message":{}}"#,
            "{}",
            "[1]",
            r#"[{"message":"m"}]"#,
            "null",
            "7",
            r#""x""#,
            "<html>",
            "",
        ] {
            assert_eq!(said(body), body, "{body}");
        }
    }

    #[test]
    fn a_missing_index_is_told_by_the_types_it_names_and_the_names_that_are_text() {
        let found = |body: &str| {
            let mut answer = crate::answer::answer_to_bearer(body);
            answer.status = 404;
            is_index_not_found(&answer, "idx")
        };
        for (body, expected) in [
            (
                r#"{"error":{"type":"index_not_found_exception","index":7}}"#,
                true,
            ),
            (
                r#"{"error":{"type":"index_not_found_exception","index":null,"resource.id":["idx"]}}"#,
                true,
            ),
            (
                r#"{"error":{"type":"index_not_found_exception","index":"idx","resource.id":"idx"}}"#,
                true,
            ),
            (
                r#"{"error":{"type":"index_not_found_exception","index":"idx","resource.id":"other"}}"#,
                false,
            ),
            (r#"{"error":{"type":["index_not_found_exception"]}}"#, false),
            (
                r#"{"error":{"type":null,"root_cause":[{"type":"index_not_found_exception"}]}}"#,
                true,
            ),
            (
                r#"{"error":{"root_cause":[1,"x",null,{"type":"index_not_found_exception","index":"other"},{"type":"index_not_found_exception","index":"idx"}]}}"#,
                true,
            ),
            (
                r#"{"error":{"root_cause":{"type":"index_not_found_exception"}}}"#,
                false,
            ),
            (
                r#"{"error":{"root_cause":[[{"type":"index_not_found_exception"}]]}}"#,
                false,
            ),
            (
                r#"{"error":{"root_cause":"index_not_found_exception"}}"#,
                false,
            ),
            (r#"{"error":[{"type":"index_not_found_exception"}]}"#, false),
            (
                r#"{"error":{"root_cause":[{"root_cause":[{"type":"index_not_found_exception"}]}]}}"#,
                false,
            ),
            (r#"{"error":null}"#, false),
            ("[1]", false),
            ("null", false),
        ] {
            assert_eq!(found(body), expected, "{body}");
        }
    }

    #[test]
    fn kibana_errors_do_not_quote_the_bearer() {
        use crate::answer::{TEST_BEARER, answer_to_bearer};
        let answer = answer_to_bearer(&format!(r#"{{"message":"no access for {TEST_BEARER}"}}"#));
        assert_eq!(kibana_error(&answer), "no access for ***");
    }

    #[test]
    fn query_text_is_read_past_comments_and_strings() {
        assert_eq!(
            esql_sources("FROM logs-* METADATA _id, _version | LIMIT 1"),
            "logs-*"
        );
        assert_eq!(
            esql_sources("SET a = 1; FROM \"l1\", `l2` // x\n| WHERE 1"),
            "l1,l2"
        );
        assert_eq!(
            esql_sources("FROM logs-metadata-*, (FROM x) | x"),
            "logs-metadata-*"
        );
        assert_eq!(esql_sources("ROW 1"), "");
        assert_eq!(
            esql_with_limit("FROM a // | LIMIT 3", 1),
            "FROM a // | LIMIT 3\n| LIMIT 2"
        );
        assert_eq!(esql_with_limit("FROM a | limit 3", 1), "FROM a | limit 3");
        // Elasticsearch refuses a `LIMIT` past a 32-bit integer (#5359).
        assert_eq!(
            esql_with_limit("FROM a", usize::MAX),
            "FROM a\n| LIMIT 2147483647"
        );
        // A `LIMIT` in a `FORK` branch limits the branch, not the answer (#2813).
        assert_eq!(
            esql_with_limit("FROM a | FORK (WHERE x | LIMIT 3) (WHERE y)", 1),
            "FROM a | FORK (WHERE x | LIMIT 3) (WHERE y)\n| LIMIT 2"
        );
        assert!(esql_has_metadata_id("FROM a METADATA _index, _id | x"));
        assert!(!esql_has_metadata_id(
            "FROM a | WHERE m == \"METADATA _id\""
        ));
        assert!(esql_aggregates("FROM a | STATS c = COUNT(*)"));
        assert_eq!(
            eql_maxspan("sequence with maxspan=5m [a] [b]"),
            Some(("5m".into(), 300_000))
        );
        assert!(eql_is_sequence(" /* c */ sequence [a] [b]"));
        assert_eq!(mask_query("a \"é\" b", false), "a \"  \" b");
    }

    #[test]
    fn advisory_bands_and_legacy_events() {
        assert_eq!(risk_band("high"), Some((48, 73)));
        assert_eq!(risk_band("none"), None);
        assert_eq!(
            legacy_event("threshold_lookback"),
            "elastic_lookback_long_warning"
        );
        assert_eq!(legacy_event("risk_band"), "elastic_risk_score_band_warning");
        assert_eq!(legacy_event("other"), "");
    }

    #[test]
    fn advisories_name_the_codes() {
        let block: Json = serde_json::from_str(
            r#"{"type": "eql", "query": "sequence with maxspan=1h [a] [b]", "scheduling": {"interval": "5m", "lookback": "0m"}, "risk": 90, "suppression": {"group_by": ["a"]}}"#,
        )
        .unwrap_or(Json::Null);
        assert_eq!(
            advisories(&block, "high", false, true).unwrap_or_default(),
            [
                "lookback_zero",
                "risk_band",
                "eql_maxspan_window",
                "suppression_omitted_basic_license",
                "technique_not_enterprise"
            ]
        );
    }

    /// A lookback too long for its milliseconds saturates instead of
    /// wrapping into a small window that a short maxspan exceeds (#1928).
    #[test]
    fn advisories_saturate_a_huge_lookback() {
        // #1928: a lookback's milliseconds never wrap into a small window, at the
        // largest lookback the bound allows (#1982).
        let block = |lookback: &str| -> Json {
            serde_json::from_str(&format!(
                r#"{{"type": "eql", "query": "sequence with maxspan=1h [a] [b]", "scheduling": {{"interval": "5m", "lookback": "{lookback}"}}}}"#
            ))
            .unwrap_or(Json::Null)
        };
        assert_eq!(
            advisories(&block("9223372036854775807s"), "high", true, false).unwrap_or_default(),
            ["lookback_long"]
        );
        // Past the bound the lookback cannot be deployed: an error, not advisories.
        let huge = "9".repeat(40) + "d";
        let error = advisories(&block(&huge), "high", true, false).unwrap_err();
        assert_eq!(error, DurationError::ElasticTooLong(huge));
        assert!(
            error
                .to_string()
                .contains("longer than a rule can be deployed with"),
            "{error}"
        );
    }

    #[test]
    fn a_huge_maxspan_saturates_instead_of_overflowing() {
        // The multiplication panicked in debug and wrapped in release.
        let span = format!("{}d", "9".repeat(36));
        let query = format!("sequence with maxspan={span} [a] [b]");
        assert_eq!(eql_maxspan(&query), Some((span, u128::MAX)));
        let block: Json = serde_json::from_str(&format!(
            r#"{{"type": "eql", "query": "{query}", "scheduling": {{"interval": "5m", "lookback": "1h"}}}}"#
        ))
        .unwrap_or(Json::Null);
        assert_eq!(
            advisories(&block, "high", true, false).unwrap_or_default(),
            ["eql_maxspan_window"]
        );
    }

    /// The query scanners read multi-byte text whole: strings, comments,
    /// `METADATA` next to `é` and `😀`, every prefix of each query.
    #[test]
    fn query_scanners_read_multi_byte_text() {
        let queries = [
            "SET é = \"😀\"; FROM é😀-*, \"😀\" METADATA _id // é\n| WHERE é😀 == \"\"\"é😀\"\"\"\" | STATS é",
            "FROM logs-é METADATAé _id | é METADATA😀 _id /* é😀",
            "FROM \"é😀 METADATA _id `é``😀` \"\"\"😀",
            "sequence by é😀 [process where é == \"😀\"]",
        ];
        for query in queries {
            for (offset, _) in query.char_indices().chain([(query.len(), ' ')]) {
                let prefix = query.get(..offset).unwrap();
                assert_eq!(mask_query(prefix, false).len(), prefix.len());
                let _ = esql_sources(prefix);
                let _ = esql_aggregates(prefix);
                let _ = esql_has_metadata_id(prefix);
                let _ = eql_is_sequence(prefix);
            }
        }
        assert!(esql_has_metadata_id("FROM é😀 METADATA _id"));
        assert!(!esql_has_metadata_id(
            "FROM é METADATAé _id | 😀éMETADATA _id"
        ));
        assert!(esql_has_metadata_id(
            "FROM é METADATAé _id | é😀 METADATA _id"
        ));
        assert_eq!(metadata_at("é😀 metadata"), Some(7));
        assert_eq!(esql_sources("FROM é😀-* METADATA _id"), "é😀-*");
    }

    // ---- the reads of the answers, against what they were ----

    /// The reads these answers had as `.get` chains over `Json`, kept as the
    /// oracle the typed reads are compared with.
    mod before {
        use super::*;

        /// A log entry's warnings and errors.
        pub(in super::super) type Logged = (Vec<String>, Vec<String>);

        pub(super) fn data_view_title(body: &Json) -> Option<String> {
            let view = body
                .get("data_view")
                .filter(|view| view.is_filled())
                .unwrap_or(body);
            view.get("title")
                .filter(|t| t.is_filled())
                .map(Json::to_text)
        }

        pub(super) fn any_cap(caps: &Json, flag: &str) -> bool {
            caps.as_object().is_some_and(|caps| {
                caps.values()
                    .any(|cap| matches!(cap.get(flag), Some(Json::Bool(true))))
            })
        }

        pub(super) fn is_date(type_caps: &Json) -> bool {
            let dates = ["date", "date_nanos"];
            type_caps.as_object().is_some_and(|caps| {
                caps.iter().any(|(kind, cap)| {
                    dates.contains(&kind.as_str())
                        || cap
                            .get("type")
                            .and_then(Json::as_str)
                            .is_some_and(|kind| dates.contains(&kind))
                })
            })
        }

        pub(super) fn found(type_caps: &Json) -> String {
            match type_caps.as_object() {
                Some(caps) if !caps.is_empty() => {
                    let mut kinds: Vec<&str> = caps.keys().map(String::as_str).collect();
                    kinds.sort_unstable();
                    kinds.join(", ")
                }
                _ => "unknown".to_owned(),
            }
        }

        /// `(aborted, [(warnings, errors)])` of a preview.
        pub(super) fn preview(preview: &Json) -> (bool, Vec<Logged>) {
            let mut logs = Vec::new();
            if let Some(Json::Array(entries)) = preview.get("logs") {
                for entry in entries.iter().filter(|entry| entry.as_object().is_some()) {
                    let texts = |key: &str| match entry.get(key) {
                        Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
                        _ => Vec::new(),
                    };
                    logs.push((texts("warnings"), texts("errors")));
                }
            }
            (
                matches!(preview.get("isAborted"), Some(Json::Bool(true))),
                logs,
            )
        }
    }

    const ODD: &[&str] = &[
        "null",
        "true",
        "false",
        "0",
        "1",
        "1.5",
        r#""""#,
        r#""x""#,
        r#""external""#,
        r#""date""#,
        r#""keyword""#,
        r#""date_nanos""#,
        "[]",
        "{}",
        r#"[1,"a"]"#,
        r#"{"a":1}"#,
        r#"{"type":"external"}"#,
        r#"{"title":"T"}"#,
        r#"{"title":""}"#,
        r#"{"title":5}"#,
        r#"{"title":null}"#,
    ];

    /// Only `true` and `external` make a rule prebuilt, whatever the other
    /// member holds. A member of another type is never "not prebuilt" (#4803).
    #[test]
    fn a_rule_whose_origin_does_not_read_is_not_the_tenants_own() {
        for (text, origin) in [
            ("{}", Origin::Own),
            (r#"{"immutable":null,"rule_source":null}"#, Origin::Own),
            (
                r#"{"immutable":false,"rule_source":{"type":"internal"}}"#,
                Origin::Own,
            ),
            (r#"{"immutable":true}"#, Origin::Prebuilt),
            (r#"{"immutable":true,"rule_source":7}"#, Origin::Prebuilt),
            (
                r#"{"immutable":"no","rule_source":{"type":"external"}}"#,
                Origin::Prebuilt,
            ),
            (r#"{"immutable":"true"}"#, Origin::Unreadable("immutable")),
            (r#"{"immutable":1}"#, Origin::Unreadable("immutable")),
            (
                r#"{"immutable":false,"rule_source":"external"}"#,
                Origin::Unreadable("rule_source"),
            ),
            (r#"{"rule_source":{}}"#, Origin::Unreadable("rule_source")),
            (
                r#"{"rule_source":{"type":["external"]}}"#,
                Origin::Unreadable("rule_source"),
            ),
        ] {
            assert_eq!(origin_of(&Json::parse(text).unwrap()), origin, "{text}");
        }
    }

    /// A seeded stream of odd answers: members at the keys the reads use,
    /// each a well-formed value or one of the odd ones.
    fn answers() -> impl Iterator<Item = String> {
        let mut state = 0x00C0_FFEE_u64;
        let mut next = move |limit: usize| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(state >> 33).unwrap_or(0) % limit
        };
        let value = move |good: &str, next: &mut dyn FnMut(usize) -> usize| {
            if next(4) == 0 {
                ODD[next(ODD.len())].to_owned()
            } else {
                good.to_owned()
            }
        };
        (0..20_000).map(move |_| {
            let mut members: Vec<String> = Vec::new();
            for (key, good) in [
                ("immutable", "true"),
                ("rule_source", r#"{"type":"external"}"#),
                ("data_view", r#"{"title":"logs-*"}"#),
                ("title", r#""logs-*""#),
                ("isAborted", "true"),
                (
                    "logs",
                    r#"[{"warnings":["w"],"errors":["e",1]},"x",{"warnings":"w"}]"#,
                ),
                ("searchable", "true"),
                ("aggregatable", "true"),
                ("type", r#""date""#),
                ("date", r#"{"type":"date","searchable":true}"#),
                ("keyword", r#"{"type":"keyword","aggregatable":false}"#),
            ] {
                if next(3) != 0 {
                    members.push(format!("\"{key}\":{}", value(good, &mut next)));
                }
            }
            format!("{{{}}}", members.join(","))
        })
    }

    #[test]
    fn the_typed_reads_of_answers_read_what_the_chains_read() {
        let mut checked = 0;
        for text in answers() {
            let json = Json::parse(&text).unwrap();
            let view: DataViewAnswer = read_json(&json);
            assert_eq!(view.title(), before::data_view_title(&json), "{text}");
            // The same value as one field's capabilities.
            let caps: TypeCaps = json.deserialize_as().unwrap();
            assert_eq!(
                caps.searchable(),
                before::any_cap(&json, "searchable"),
                "{text}"
            );
            assert_eq!(
                caps.aggregatable(),
                before::any_cap(&json, "aggregatable"),
                "{text}"
            );
            assert_eq!(caps.is_date(), before::is_date(&json), "{text}");
            assert_eq!(caps.found(), before::found(&json), "{text}");
            let preview: Preview = read_json(&json);
            let (aborted, logs) = before::preview(&json);
            assert_eq!(preview.is_aborted(), aborted, "{text}");
            let typed: Vec<before::Logged> = preview
                .logs()
                .map(|log| (log.warnings().collect(), log.errors().collect()))
                .collect();
            assert_eq!(typed, logs, "{text}");
            checked += 1;
        }
        assert_eq!(checked, 20_000);
    }

    /// `_field_caps`: no indices is "not onboarded", and the fields are read
    /// as they were, whatever a field's value is.
    #[test]
    fn field_caps_read_odd_shapes() {
        let read = |text: &str| -> FieldCapsAnswer { read_json(&Json::parse(text).unwrap()) };
        assert!(matches!(read(r#"{"indices":[]}"#).indices, Some(indices) if indices.is_empty()));
        assert!(
            read(r#"{"indices":["a"]}"#)
                .indices
                .is_some_and(|i| i.len() == 1)
        );
        for text in [
            r#"{}"#,
            r#"{"indices":null}"#,
            r#"{"indices":"a"}"#,
            "[]",
            "7",
        ] {
            assert!(read(text).indices.is_none(), "{text}");
        }
        let answer = read(
            r#"{"fields":{"a":{"keyword":{"type":"keyword","searchable":true,"aggregatable":"yes"}},
                "b":5,"c":[1],"d":{"date":7,"text":{"type":["date"]}}}}"#,
        );
        let (a, b, c, d) = (
            &answer.fields["a"],
            &answer.fields["b"],
            &answer.fields["c"],
            &answer.fields["d"],
        );
        assert!(a.searchable() && !a.aggregatable() && !a.is_date());
        assert_eq!((b.found(), c.found()), ("unknown".into(), "unknown".into()));
        assert!(d.is_date() && !d.searchable());
        assert_eq!(d.found(), "date, text");
        assert!(read(r#"{"fields":[1]}"#).fields.is_empty());
    }

    /// Only an action's own `frequency`, at an index, is an action's
    /// frequency: not one without an index, nor a response action's.
    #[test]
    fn an_action_frequency_is_the_frequency_of_an_indexed_action() {
        assert!(is_action_frequency("actions[0].frequency"));
        assert!(is_action_frequency("actions[12].frequency"));
        assert!(!is_action_frequency("actions[].frequency"));
        assert!(!is_action_frequency("actions[x].frequency"));
        assert!(!is_action_frequency("actions[0].frequency.summary"));
        assert!(!is_action_frequency("response_actions[0].frequency"));
    }

    /// The audit of a rule sent as `sent` (a dry run's payload) against the
    /// rule Kibana holds (`held`): its state, and the paths it names.
    fn audited(sent: &str, held: &str) -> (crate::connector::AuditState, Vec<String>) {
        let request = crate::connector::AuditRequest {
            uuid: None,
            rule_id: "r".into(),
            expect: crate::connector::Expect::Present,
            disabled: false,
            body: rule_json(sent),
            compiled: None,
        };
        let audit = audit_held(&request, Some(&rule_json(held)));
        let paths = audit.differences.iter().map(|d| d.path.clone()).collect();
        (audit.state, paths)
    }

    /// #4010: Kibana holds an indicator match rule sent without
    /// `threat_indicator_path` with its default, `threat.indicator`: the
    /// deploy and drift take it as sent. Another path, held for a rule that
    /// sent none, is a difference, and so is the default held for a rule that
    /// sent another path.
    #[test]
    fn an_indicator_match_without_an_indicator_path_is_held_with_kibanas_default() {
        use crate::connector::AuditState::{Drifted, InSync};
        const SENT: &str =
            r#"{"rule_id": "r", "type": "threat_match", "name": "N", "enabled": true}"#;
        let held = |path: &str| {
            format!(
                r#"{{"rule_id": "r", "type": "threat_match", "name": "N", "enabled": true,
                    "threat_indicator_path": "{path}"}}"#
            )
        };
        assert_eq!(audited(SENT, &held("threat.indicator")), (InSync, vec![]));
        assert!(holds(
            &rule_json(&held("threat.indicator")),
            &rule_json(SENT)
        ));
        assert_eq!(
            audited(SENT, &held("custom.path")),
            (Drifted, vec!["threat_indicator_path".to_owned()])
        );
        let named = SENT.replace(
            r#""enabled": true"#,
            r#""enabled": true, "threat_indicator_path": "custom.path""#,
        );
        assert_eq!(
            audited(&named, &held("threat.indicator")),
            (Drifted, vec!["threat_indicator_path".to_owned()])
        );
        assert_eq!(audited(&named, &held("custom.path")), (InSync, vec![]));
    }

    /// #4012: Kibana answers a machine learning rule's one job as a list,
    /// `["job"]`, for the string a deploy sends: the same job. A different
    /// job, more than one, or a list sent for a string are differences.
    #[test]
    fn a_machine_learning_job_held_as_a_list_of_one_is_the_job_sent() {
        use crate::connector::AuditState::{Drifted, InSync};
        let sent = |job: &str| {
            format!(
                r#"{{"rule_id": "r", "type": "machine_learning", "name": "N", "enabled": true,
                    "machine_learning_job_id": {job}, "anomaly_threshold": 50}}"#
            )
        };
        let job = r#"["auth_rare_user"]"#;
        assert_eq!(
            audited(&sent(r#""auth_rare_user""#), &sent(job)),
            (InSync, vec![])
        );
        assert!(holds(
            &rule_json(&sent(job)),
            &rule_json(&sent(r#""auth_rare_user""#))
        ));
        // A list sent and held is as before, and so is a string held.
        assert_eq!(audited(&sent(job), &sent(job)), (InSync, vec![]));
        assert_eq!(
            audited(&sent(r#""auth_rare_user""#), &sent(r#""auth_rare_user""#)),
            (InSync, vec![])
        );
        let differs = (Drifted, vec!["machine_learning_job_id".to_owned()]);
        assert_eq!(
            audited(&sent(r#""auth_rare_user""#), &sent(r#"["other"]"#)),
            differs
        );
        assert_eq!(
            audited(
                &sent(r#""auth_rare_user""#),
                &sent(r#"["auth_rare_user", "other"]"#)
            ),
            differs
        );
        assert_eq!(
            audited(&sent(r#""auth_rare_user""#), &sent(r#"[]"#)),
            differs
        );
        assert!(!holds(
            &rule_json(&sent(r#"["other"]"#)),
            &rule_json(&sent(r#""auth_rare_user""#))
        ));
        assert!(!holds(
            &rule_json(&sent(r#"["auth_rare_user", "other"]"#)),
            &rule_json(&sent(r#""auth_rare_user""#))
        ));
    }

    /// Drift reads Kibana's default `frequency` on an action sent without
    /// one as Kibana's, not a difference; any other is one.
    #[test]
    fn drift_takes_kibanas_default_frequency_for_none_sent() {
        let sent = Json::parse(r#"{"actions": [{"id": "a"}, {"id": "b"}]}"#).unwrap();
        let held = |summary: bool| {
            Json::parse(&format!(
                r#"{{"actions": [{{"id": "a"}}, {{"id": "b", "frequency":
                    {{"summary": {summary}, "notifyWhen": "onActiveAlert", "throttle": null}}}}]}}"#
            ))
            .unwrap()
        };
        let found = |summary: bool| -> Vec<String> {
            crate::drift::diff(&sent, &held(summary), &DRIFT)
                .into_iter()
                .map(|difference| difference.path)
                .collect()
        };
        assert_eq!(found(true), Vec::<String>::new());
        assert_eq!(found(false), ["actions[1].frequency"]);
    }

    /// What a type change that may not delete says: a delete's own refusal,
    /// production's "held until the merge", or the change's other refusals.
    #[test]
    fn a_kept_rule_says_why_in_its_operations_words() {
        let warned = |operation, why| {
            let request = DeployRequest::new("r-1".to_owned(), operation, Vec::new());
            kept_rule(&request, "lab", why).message
        };
        let delete = warned(Operation::Delete, delete::Refusal::Production);
        assert!(delete.starts_with("nothing was sent: rule r-1"), "{delete}");
        let held = warned(Operation::Update, delete::Refusal::Production);
        assert!(
            held.starts_with("the type change of rule r-1 on tenant \"lab\" is held"),
            "{held}"
        );
        let other = warned(Operation::Update, delete::Refusal::Shared);
        assert!(
            other.starts_with("nothing was sent: Kibana changes a rule's type"),
            "{other}"
        );
    }
}
