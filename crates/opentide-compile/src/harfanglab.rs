//! HarfangLab: the Sigma rule or YARA file a deploy sends to one tenant to
//! create, update or delete it. The rule's UUID is its id on the platform:
//! no deployment state.
//!
//! The text of both, the Sigma document and the decomposed YARA rule, is
//! built by `opentide-schema`'s [`document`], which `validate` and the editor
//! read too; a block deploy cannot write as its author meant is refused here,
//! before it is built.

pub mod live_check;

use opentide_schema::objects::platform::harfanglab::document::{self, groups};
use opentide_schema::objects::platform::harfanglab::{
    self, HarfangLabConfig, HarfangLabSigma, HarfangLabYara, HarfangLabYaraScore, group_issues,
    yara as yara_meta,
};
use opentide_schema::platforms::PlatformId;
use std::collections::HashMap;

use crate::Context;
use crate::config::Tenant;
use crate::deploy::{self, Write};
use crate::json::{Json, Object};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed;
use opentide_schema::configuration::models::{SigmaSourceId, YaraSourceId};

/// The platform's key under `configurations`.
pub const PLATFORM: &str = PlatformId::Harfanglab.as_str();

/// The platform's display name, in messages.
pub const DISPLAY: &str = "HarfangLab";

/// `global_state` of an opentide `action`.
fn global_state(action: &str) -> &'static str {
    match action {
        "Alert & Block" => "block",
        "Alert, Block & Quarantine" => "quarantine",
        _ => "alert",
    }
}

/// `hl_status` of an opentide `maturity`.
fn hl_status(maturity: &str) -> &'static str {
    match maturity {
        "Stable" => "stable",
        "Testing" => "testing",
        _ => "experimental",
    }
}

/// What the agent does on a match, as a create and an update of a Sigma rule or a YARA file both
/// ask the tenant for it: `enabled`, `global_state` and the two agent flags, decided together so
/// that no path sends an active action for a retired rule (#4195).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct AgentResponse {
    /// `enabled`: a Sigma rule's member. The tenant keeps a YARA file enabled whatever it is sent,
    /// so its body leaves it out and `global_state: disabled` alone disables it.
    enabled: bool,
    /// `global_state`: `disabled`, `alert`, `block` or `quarantine`.
    global_state: &'static str,
    /// `block_on_agent`: on for `block` and `quarantine` alone.
    block_on_agent: bool,
    /// `quarantine_on_agent`: on for `quarantine` alone.
    quarantine_on_agent: bool,
}

/// The [`AgentResponse`] of a rule whose block's `action` is `action` and whose status deploys
/// with `strategy`, for both kinds: a `DISABLEMENT` (or `DELETION`) rule is disabled with both
/// flags off whatever its action; any other is enabled, its `global_state` the action's, block on
/// for `Alert & Block` and `Alert, Block & Quarantine`, quarantine on for the latter alone.
fn agent_response(action: &str, strategy: StatusStrategy) -> AgentResponse {
    if crate::strategy::retiring(strategy) {
        return AgentResponse {
            enabled: false,
            global_state: "disabled",
            block_on_agent: false,
            quarantine_on_agent: false,
        };
    }
    let global_state = global_state(action);
    AgentResponse {
        enabled: true,
        global_state,
        block_on_agent: matches!(global_state, "block" | "quarantine"),
        quarantine_on_agent: global_state == "quarantine",
    }
}

/// The settings a Sigma rule and a YARA file share. The two overrides are the author's alone
/// (#4210): `None` when the rule leaves its `response.alert_severity`, or the block its
/// `confidence`, unset, so that the tenant keeps the score and confidence the rule's own text
/// gives (a YARA signature's `meta`, the Sigma document's `level`).
struct Common {
    status: &'static str,
    response: AgentResponse,
    confidence_override: Option<&'static str>,
    level_override: Option<&'static str>,
}

fn common(block: &HarfangLabConfig, rule: &Rule, strategy: StatusStrategy) -> Common {
    Common {
        status: hl_status(&block.maturity),
        response: agent_response(&block.action, strategy),
        confidence_override: authored_confidence(rule).map(document::confidence),
        level_override: authored_severity(rule).map(document::level),
    }
}

/// The block's `confidence` as the author wrote it, `None` when it is unset: the model reads an
/// unset one as `Moderate`, which is no override the author asked for.
fn authored_confidence(rule: &Rule) -> Option<&str> {
    rule.block(PLATFORM)?
        .get("confidence")
        .and_then(Json::as_str)
        .filter(|text| !text.is_empty())
}

/// The rule's `response.alert_severity` as the author wrote it, `None` when it is unset:
/// [`Rule::alert_severity`] reads an unset one as its default, which is no override.
fn authored_severity(rule: &Rule) -> Option<&str> {
    deploy::rule_text(rule, &["response", "alert_severity"])
}

/// The members of a body both kinds send: `global_state`, `hl_status`, the agent flags and the
/// overrides the author set (`enabled` is the Sigma body's own).
fn insert_settings(body: &mut Object, settings: &Common) {
    body.insert("global_state".into(), settings.response.global_state.into());
    body.insert("hl_status".into(), settings.status.into());
    body.insert(
        "block_on_agent".into(),
        Json::Bool(settings.response.block_on_agent),
    );
    body.insert(
        "quarantine_on_agent".into(),
        Json::Bool(settings.response.quarantine_on_agent),
    );
    // An override the rule does not set is sent `null`, which clears one an earlier deploy set;
    // left out, the tenant keeps it, and `""` is stored as an empty override (#4297, recorded on
    // a HarfangLab 6.3.25 tenant for both kinds).
    body.insert(
        "rule_confidence_override".into(),
        settings.confidence_override.map_or(Json::Null, Json::from),
    );
    body.insert(
        "rule_level_override".into(),
        settings.level_override.map_or(Json::Null, Json::from),
    );
}

/// The tenant's setup value at `key` as a source id: a string, or any other
/// scalar as its text; `None` when absent or `null`.
fn source_text(tenant: &Tenant, key: &str) -> Option<String> {
    deploy::setup(tenant, key)
        .map(|value| match value {
            Json::Str(text) => text.clone(),
            other => other.to_text(),
        })
        // An empty or blank key is not set: HarfangLab files no rule under it.
        .filter(|text| !text.trim().is_empty())
}

/// A kind's source, or the error naming the key that is missing: a tenant
/// that takes a rule of a kind needs that kind's source (#4207).
fn kind_source<T>(found: Option<T>, kind: &str, key: &str) -> Result<T, CompileError> {
    found.ok_or_else(|| {
        CompileError::new(
            CompileCode::MissingField,
            format!("the tenant has no source for {kind}: neither `{key}` nor the deprecated `source_id` is set"),
            Some(&format!("set `{key}` in the tenant's setup")),
        )
    })
}

/// The source Sigma rules go to: the tenant's `sigma_source_id`, else the
/// deprecated `source_id`. Never `yara_source_id`: HarfangLab answers 404 for a
/// source of the other kind.
fn sigma_source(tenant: &Tenant) -> Option<SigmaSourceId> {
    source_text(tenant, "sigma_source_id")
        .or_else(|| source_text(tenant, "source_id"))
        .map(SigmaSourceId::new)
}

/// The source YARA files go to: the tenant's `yara_source_id`, else the
/// deprecated `source_id`. Never `sigma_source_id`.
fn yara_source(tenant: &Tenant) -> Option<YaraSourceId> {
    source_text(tenant, "yara_source_id")
        .or_else(|| source_text(tenant, "source_id"))
        .map(YaraSourceId::new)
}

/// The Sigma rule body (`SigmaRule`): one body for a create and an update, with no `overwrite`
/// (#4192: a create that sends it drops every setting the body asks for). Its `content` is the
/// rule's own document: [`written_exclusions`] adds what applies on a tenant.
fn sigma(
    rule: &Rule,
    block: &HarfangLabConfig,
    sigma: &HarfangLabSigma,
    tenant: &Tenant,
    strategy: StatusStrategy,
) -> Result<Json, CompileError> {
    let settings = common(block, rule, strategy);
    refuse_selections(sigma)?;
    let mut content = String::new();
    document::sigma::write(rule.node.node(), Some(settings.status), &mut content)
        .ok_or_else(|| CompileError::failed(DISPLAY, "the block's Sigma rule cannot be written"))?;
    let mut body = Object::new();
    body.insert("name".into(), rule.name.clone().into());
    body.insert("content".into(), content.into());
    // `compile` refuses a Sigma rule with no source first ([`kind_source`]); a body without one
    // leaves the member out. The overrides are the one `null` a Sigma body sends (#4297).
    if let Some(id) = sigma_source(tenant) {
        body.insert("source_id".into(), id.as_str().into());
    }
    body.insert("enabled".into(), Json::Bool(settings.response.enabled));
    insert_settings(&mut body, &settings);
    Ok(Json::Object(body))
}

/// The Sigma `body` of `rule` with the exclusions that apply on `tenant` in its document.
fn excluded(
    cx: &Context<'_>,
    rule: &Rule,
    mut body: Json,
    tenant: &Tenant,
) -> Result<Json, CompileError> {
    if let Json::Object(members) = &mut body
        && let Some(Json::Str(content)) = members.get_mut("content")
    {
        *content = written_exclusions(cx, rule, content, &tenant.name)?.query;
    }
    Ok(body)
}

/// `document`, the Sigma document of `rule`, with the exclusions that apply on
/// `tenant` (harfanglab-1.0, "Exclusions"), and whose each part of it is.
///
/// # Errors
///
/// What is wrong with the entries that apply.
pub fn written_exclusions(
    cx: &Context<'_>,
    rule: &Rule,
    document: &str,
    tenant: &str,
) -> Result<crate::exclusions::Written, CompileError> {
    crate::exclusions::written_block(cx, rule, document, PlatformId::Harfanglab, tenant)
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))
}

/// A block whose selections deploy cannot write as the author meant, refused before it is sent:
/// a selection named `condition`, which the condition's own key would overwrite, and the
/// model's group findings ([`group_issues`]): a name whose entries disagree on having a `group`
/// would turn an AND of its fields into an OR, and an empty `group` names no map. The model
/// reports both on a file; this holds a block that reaches deploy without that check.
fn refuse_selection_names(sigma: &HarfangLabSigma) -> Result<(), CompileError> {
    let at = |index: usize, key: &str| {
        let index = index.to_string();
        [
            "configurations",
            "harfanglab",
            "sigma",
            "selections",
            index.as_str(),
            key,
        ]
        .map(str::to_owned)
        .to_vec()
    };
    if let Some(index) = sigma
        .selections
        .iter()
        .position(|selection| selection.name == "condition")
    {
        let mut error = CompileError::new(
            CompileCode::InvalidValue,
            format!(
                "selections[{index}] is named `condition`, the key of the detection's condition, \
                 which would overwrite it"
            ),
            Some("rename the selection, and its use in the condition"),
        );
        error.field = at(index, "name");
        return Err(error);
    }
    if let Some(issue) = group_issues(&sigma.selections).into_iter().next() {
        let key = if sigma.selections[issue.index].group.is_some() {
            "group"
        } else {
            "name"
        };
        let mut error = CompileError::new(
            CompileCode::InvalidValue,
            format!(
                "selections[{}]: {} ({})",
                issue.index, issue.message, issue.code
            ),
            Some("run `opentide validate`, which reports it on the block"),
        );
        error.field = at(issue.index, key);
        return Err(error);
    }
    Ok(())
}

/// The selections deploy refuses: [`refuse_selection_names`]'s, and one key twice in one map
/// of the detection (harfanglab-1.0 1.14, #4204), which holds it once, so deploy would drop a
/// test. The maps are [`groups::group_selections`]'s classes, the ones the document is written
/// from ([`document::sigma`]).
fn refuse_selections(sigma: &HarfangLabSigma) -> Result<(), CompileError> {
    refuse_selection_names(sigma)?;
    let entries: Vec<groups::Entry> = sigma
        .selections
        .iter()
        .map(|selection| {
            let mut key = vec![selection.field.as_str()];
            key.extend(selection.modifiers.iter().flatten().map(String::as_str));
            groups::Entry {
                name: selection.name.clone(),
                grouped: selection.group.is_some(),
                group: selection.group.clone().unwrap_or_default(),
                key: key.join("|"),
            }
        })
        .collect();
    let Some((first, repeat)) = groups::group_selections(&entries).repeat else {
        return Ok(());
    };
    let entry = &entries[repeat];
    let index = repeat.to_string();
    let group = sigma.selections[repeat]
        .group
        .as_deref()
        .map_or_else(String::new, |group| format!(", group `{group}`"));
    Err(CompileError::new(
        CompileCode::InvalidValue,
        format!(
            "selections[{repeat}] repeats the key `{}` of selections[{first}] in the \
             selection `{}`{group}; a Sigma map holds a key once, so one test would be lost",
            entry.key, entry.name
        ),
        Some(
            "merge the two values into one list, or put the second entry in another group \
             or selection",
        ),
    )
    .at(&[
        "configurations",
        "harfanglab",
        "sigma",
        "selections",
        &index,
        "field",
    ]))
}

/// The YARA rule name `rule` is deployed under, when it is deployed as a YARA
/// rule the decomposed form builds: a rule with a signature carries its own
/// name, a Sigma rule has none, and a deletion sends none.
fn assembled_yara_name(cx: &Context<'_>, rule: &Rule) -> Option<String> {
    let block = rule.block(PLATFORM).filter(|block| block.is_filled())?;
    let status = deploy::status(block).unwrap_or_default();
    if deploy::strategy(cx, DISPLAY, &status).ok()? == StatusStrategy::Deletion {
        return None;
    }
    // A block that does not read is its own compile's error.
    let config: HarfangLabConfig = typed::read_block(block, PLATFORM, DISPLAY).ok()?;
    let yara = config.yara.as_ref().filter(|_| config.sigma.is_none())?;
    yara.signature
        .is_none()
        .then(|| yara_meta::yara_name(&rule.name, &rule.uuid))
}

/// The rules of `rules` that share a [`yara_meta::yara_name`] with another of them, by
/// uuid, each with the error its compile gives (#3267): YARA refuses two
/// rules of one name, so the deploy would fail on the platform or one rule
/// would replace the other. Nothing is renamed: a suffix would change a
/// deployed rule's name whenever another rule is added. One pass over `rules`.
pub fn yara_name_clashes<'a>(
    cx: &Context<'_>,
    rules: impl IntoIterator<Item = &'a Rule>,
) -> HashMap<String, CompileError> {
    let mut by_name: HashMap<String, Vec<&Rule>> = HashMap::new();
    for rule in rules {
        if let Some(name) = assembled_yara_name(cx, rule) {
            let holders = by_name.entry(name).or_default();
            if holders.iter().all(|held| held.uuid != rule.uuid) {
                holders.push(rule);
            }
        }
    }
    let mut clashes = HashMap::new();
    for (name, holders) in by_name.iter().filter(|(_, holders)| holders.len() > 1) {
        for rule in holders {
            let others: Vec<String> = holders
                .iter()
                .filter(|other| other.uuid != rule.uuid)
                .map(|other| format!("\"{}\" ({})", other.name, other.uuid))
                .collect();
            clashes.insert(
                rule.uuid.clone(),
                CompileError::new(
                    CompileCode::Failed,
                    format!(
                        "{DISPLAY} cannot compile this rule: \"{}\" ({}) and {} are both the \
                         YARA rule `{name}`, and YARA refuses two rules of one name",
                        rule.name,
                        rule.uuid,
                        others.join(", "),
                    ),
                    Some(
                        "rename one of them so the names differ in more than case and \
                         punctuation (`a b` and `a-b` are one YARA name)",
                    ),
                )
                .at(&["name"]),
            );
        }
    }
    clashes
}

/// The YARA file body (`YaraRule`, its `id` the rule's uuid): one body for a create and an
/// update, with no `overwrite` (#4192), and the agent response of [`agent_response`], so that a
/// new file is not stored enabled with block and quarantine on whatever the rule says (#4195).
fn yara(
    rule: &Rule,
    block: &HarfangLabConfig,
    yara: &HarfangLabYara,
    tenant: &Tenant,
    strategy: StatusStrategy,
) -> Json {
    let settings = common(block, rule, strategy);
    // The signature form: the author's YARA text, verbatim (harfanglab-1.0
    // 1.2, Deploy), with `\n` line endings and one trailing newline.
    let content = match yara.signature.as_deref() {
        Some(signature) => {
            opentide_schema::objects::platform::harfanglab::yara::deployed_signature(signature)
        }
        None => {
            let mut content = String::new();
            document::yara::write(rule.node.node(), &mut content);
            content
        }
    };
    let mut body = Object::new();
    // The file's id on the tenant is the rule's uuid, as a Sigma rule's is: the update and the
    // delete address it by that id, so a create must give it (RFC 0024 §11.2, #3574).
    body.insert("id".into(), rule.uuid.clone().into());
    body.insert("name".into(), rule.name.clone().into());
    body.insert("content".into(), content.into());
    // `compile` refuses a YARA file with no source first ([`kind_source`]).
    body.insert(
        "source_id".into(),
        yara_source(tenant).map_or(Json::Null, |id| id.as_str().into()),
    );
    insert_settings(&mut body, &settings);
    Json::Object(body)
}

/// The decomposed form's `meta.os` (harfanglab-1.0 1.21) or `meta.score` (1.14) that is refused
/// (`harfanglab_yara_os`, `harfanglab_yara_score`): such a rule has no body, so a dry run fails
/// as the deploy does (harfanglab-1.0 1.42, #4222).
fn yara_meta_refused(yara: &HarfangLabYara) -> Option<CompileError> {
    use opentide_schema::objects::platform::harfanglab::HarfangLabYaraOs;
    let meta = yara.meta.as_ref().filter(|_| yara.signature.is_none())?;
    // Each value names the systems it joins with commas (harfanglab-1.0 1.33, #4600).
    let empty_list = matches!(&meta.os, HarfangLabYaraOs::Several(names) if names.is_empty());
    if let Some(problem) = yara_meta::os_problem(&meta.os.names(), empty_list) {
        return Some(
            CompileError::new(
                CompileCode::InvalidValue,
                format!(
                    "{DISPLAY} cannot compile this rule: {}: {problem}",
                    yara_meta::codes::YARA_OS,
                ),
                Some("write os as Windows, MacOS or Linux, or a list of them, each once"),
            )
            .at(&["configurations", PLATFORM, "yara", "meta", "os"]),
        );
    }
    if let Some(HarfangLabYaraScore::Number(number)) = &meta.score
        && !yara_meta::SCORE_RANGE.contains(number)
    {
        return Some(
            CompileError::new(
                CompileCode::InvalidValue,
                format!(
                    "{DISPLAY} cannot compile this rule: {}: meta.score {number} is outside 0 \
                     to 100",
                    yara_meta::codes::YARA_SCORE
                ),
                Some("write a score from 0 to 100, or a severity word"),
            )
            .at(&["configurations", PLATFORM, "yara", "meta", "score"]),
        );
    }
    None
}

/// The kind of a HarfangLab rule, which its block's `sigma` or `yara` key
/// names: it picks the compiler and the endpoint (`SigmaRule` or
/// `YaraFile`) of a create, an update and a delete. Every tenant takes both.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A Sigma rule.
    Sigma,
    /// A YARA file.
    Yara,
}

impl Kind {
    /// `Sigma` or `YARA`, as a deploy request names it.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Sigma => "Sigma",
            Self::Yara => "YARA",
        }
    }

    /// The kind `Sigma` or `YARA` names.
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "Sigma" => Some(Self::Sigma),
            "YARA" => Some(Self::Yara),
            _ => None,
        }
    }

    /// The kind of `rule`'s HarfangLab block: `sigma` first, then `yara`;
    /// `None` when it has neither.
    pub fn of(rule: &Rule) -> Option<Self> {
        let block = rule.block(PLATFORM).filter(|block| block.is_filled())?;
        if block.get("sigma").is_some_and(|value| !value.is_null()) {
            Some(Self::Sigma)
        } else if block.get("yara").is_some_and(|value| !value.is_null()) {
            Some(Self::Yara)
        } else {
            None
        }
    }
}

/// The body of a HarfangLab deploy request: the rule's `kind` and, unless it
/// is a delete, the compiled `rule` (`{"kind": "Sigma", "rule": {...}}`). The
/// `Deployer` sends `rule` to the endpoint of `kind`.
pub fn request_body(kind: Kind, rule: Option<&Json>) -> Json {
    let mut body = Object::new();
    body.insert("kind".into(), kind.as_str().into());
    if let Some(rule) = rule {
        body.insert("rule".into(), rule.clone());
    }
    Json::Object(body)
}

/// The writes a deploy sends for `rule` to `tenant`: the Sigma rule
/// (`PUT .../SigmaRule/<uuid>/`) or the YARA file (`PUT .../YaraFile/<uuid>/`), by
/// the block's own kind, a delete for a DELETION status, or none when the
/// block has neither kind.
pub fn compile(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Vec<Write>, CompileError> {
    let Some(block) = rule.block(PLATFORM).filter(|block| block.is_filled()) else {
        return Ok(Vec::new());
    };
    let Some(kind) = Kind::of(rule) else {
        return Ok(Vec::new());
    };
    let kind = kind.as_str();
    let base = deploy::setup_text(tenant, "url");
    let base = base.trim_end_matches('/');
    let endpoint = if kind == "Sigma" {
        format!("{base}/api/data/threat_intelligence/SigmaRule/")
    } else {
        format!("{base}/api/data/threat_intelligence/YaraFile/")
    };
    let status = deploy::status(block).unwrap_or_default();
    let strategy = deploy::strategy(cx, DISPLAY, &status)?;
    if strategy == StatusStrategy::Deletion {
        return Ok(vec![Write::new(
            "DELETE",
            format!("{endpoint}{}/", rule.uuid),
            Json::Null,
        )]);
    }
    let block: HarfangLabConfig = typed::read_block(block, PLATFORM, DISPLAY)?;
    refuse_sigma_name(rule, &block)?;
    Ok(vec![match (&block.sigma, &block.yara) {
        (Some(sigma_block), _) => {
            kind_source(sigma_source(tenant), "Sigma rules", "sigma_source_id")?;
            Write::new(
                "PUT",
                format!("{endpoint}{}/", rule.uuid),
                excluded(
                    cx,
                    rule,
                    sigma(rule, &block, sigma_block, tenant, strategy)?,
                    tenant,
                )?,
            )
        }
        (None, Some(yara_block)) => {
            kind_source(yara_source(tenant), "YARA files", "yara_source_id")?;
            if let Some(refused) = yara_meta_refused(yara_block) {
                return Err(refused);
            }
            Write::new(
                "PUT",
                format!("{endpoint}{}/", rule.uuid),
                yara(rule, &block, yara_block, tenant, strategy),
            )
        }
        (None, None) => return Ok(Vec::new()),
    }])
}

/// A YARA file's *writes* as the dry run shows them (harfanglab-1.0 1.18,
/// "YARA files"): at *id*, the one deployment state records, else, for a rule
/// with none, the create a lookup by marker that finds no file sends. A delete
/// with no id sends nothing until that lookup.
pub(crate) fn addressed(writes: &mut Vec<Write>, uuid: &str, id: Option<&str>) {
    // A recorded id that is no path segment addresses nothing: the deploy refuses it.
    let id = id.and_then(|id| crate::path::seg(id).ok());
    if id.is_none() {
        writes.retain(|write| write.method != "DELETE");
    }
    let suffix = format!("{uuid}/");
    for write in writes {
        let Some(endpoint) = write.url.strip_suffix(&suffix).map(str::to_owned) else {
            continue;
        };
        match &id {
            Some(id) => write.url = format!("{endpoint}{id}/"),
            None => {
                write.method = "POST";
                write.url = endpoint;
            }
        }
    }
}

/// A Sigma rule whose `name` the tenant would refuse (`harfanglab_sigma_name`, over
/// [`harfanglab::MAX_SIGMA_NAME`] characters): the rule has no body, and fails the dry run as it
/// fails the deploy, at `name` (harfanglab-1.0 1.42, "Constraints"). `validate` reports the same
/// finding, from the rule's model; compile reads only the block, so it checks the name itself.
fn refuse_sigma_name(rule: &Rule, block: &HarfangLabConfig) -> Result<(), CompileError> {
    match harfanglab::sigma_name(&rule.name, Some(block)) {
        Some(problem) => {
            let mut error = CompileError::failed(DISPLAY, &problem);
            error.hint = Some(format!(
                "shorten the rule's `name` to at most {} characters",
                harfanglab::MAX_SIGMA_NAME
            ));
            Err(error.at(&["name"]))
        }
        None => Ok(()),
    }
}

/// A rule compiled for one tenant ([`crate::compiler::Harfanglab`]): the
/// block's kind (`None` when it has neither) and the writes the dry run
/// shows ([`compile`]).
#[derive(Debug, Clone, PartialEq)]
pub struct Compiled {
    /// The block's own kind, which picks the endpoint ([`Kind::of`]).
    pub kind: Option<Kind>,
    /// The Sigma rule's or YARA file's write, a delete, or none.
    pub writes: Vec<Write>,
}

/// The deploy request's body for the rule `compiled` holds
/// ([`request_body`]): its kind and the first write's body, which a delete
/// leaves out (its body is `null`). `null` for a block with neither kind.
pub fn deploy_body(compiled: &Compiled) -> Json {
    let Some(kind) = compiled.kind else {
        return Json::Null;
    };
    let rule = compiled
        .writes
        .first()
        .map(|write| &write.body)
        .filter(|body| !body.is_null());
    request_body(kind, rule)
}

#[cfg(test)]
mod tests {
    /// The schema's `harfanglab_unknown_setting` names what deploy sends for
    /// a word it doesn't know, and knows exactly the words deploy maps
    /// (#4824).
    #[test]
    fn the_settings_of_the_advisory_are_the_words_deploy_maps() {
        use opentide_schema::objects::platform::harfanglab::{SETTINGS, document::confidence};
        let [action, maturity, level] = SETTINGS;
        assert_eq!(
            [action.key, maturity.key, level.key],
            ["action", "maturity", "confidence"]
        );
        assert_eq!(
            action.values.map(global_state),
            ["alert", "block", "quarantine"]
        );
        assert_eq!(
            maturity.values.map(hl_status),
            ["stable", "testing", "experimental"]
        );
        assert_eq!(level.values.map(confidence), ["weak", "moderate", "strong"]);
        assert_eq!(global_state(action.fallback), global_state("another word"));
        assert_eq!(hl_status(maturity.fallback), hl_status("another word"));
        assert_eq!(confidence(level.fallback), confidence("another word"));
    }

    /// The schema's `harfanglab_block_not_stable` advisory reads `action` and `maturity` with
    /// its own predicates (the schema crate cannot see this one); they agree with what deploy
    /// sends, on every word of the vocabularies and on words outside them (#4215).
    #[test]
    fn the_advisory_agrees_with_the_global_state_and_hl_status_deploy_sends() {
        use opentide_schema::objects::platform::harfanglab::{deploys_blocking, deploys_stable};
        for action in [
            "Alert",
            "Alert & Block",
            "Alert, Block & Quarantine",
            "alert & block",
            "Block",
            "",
        ] {
            assert_eq!(
                deploys_blocking(action),
                matches!(global_state(action), "block" | "quarantine"),
                "{action:?}"
            );
        }
        for maturity in ["Stable", "Testing", "Experimental", "stable", "Retired", ""] {
            assert_eq!(
                deploys_stable(maturity),
                hl_status(maturity) == "stable",
                "{maturity:?}"
            );
        }
    }

    use super::*;
    use opentide_core::yara::escape_string;

    /// The YARA file body of `rule`, its block read by the model.
    fn yara_body(rule: &Rule) -> Json {
        let block: HarfangLabConfig =
            typed::read_block(rule.block(PLATFORM).unwrap(), PLATFORM, DISPLAY).unwrap();
        yara(
            rule,
            &block,
            block.yara.as_ref().unwrap(),
            &Tenant::default(),
            StatusStrategy::Release,
        )
    }

    #[test]
    fn the_deploy_body_is_the_kind_and_the_first_writes_body() {
        let mut rule = Object::new();
        rule.insert("name".into(), "é😀".into());
        let compiled = Compiled {
            kind: Some(Kind::Sigma),
            writes: vec![Write::new("PUT", "u", Json::Object(rule.clone()))],
        };
        assert_eq!(
            deploy_body(&compiled),
            request_body(Kind::Sigma, Some(&Json::Object(rule)))
        );
        // A delete names the kind alone.
        let deletion = Compiled {
            kind: Some(Kind::Yara),
            writes: vec![Write::new("DELETE", "u", Json::Null)],
        };
        assert_eq!(deploy_body(&deletion), request_body(Kind::Yara, None));
        let neither = Compiled {
            kind: None,
            writes: Vec::new(),
        };
        assert_eq!(deploy_body(&neither), Json::Null);
    }

    #[test]
    fn unknown_values_map_to_their_defaults() {
        assert_eq!(global_state("Alert & Block"), "block");
        assert_eq!(global_state("other"), "alert");
        assert_eq!(hl_status("Testing"), "testing");
        assert_eq!(document::confidence("Weak"), "weak");
        assert_eq!(document::level("Unknown"), "medium");
        assert_eq!(document::score("Critical"), Some(90));
        assert_eq!(document::score("x"), None);
        assert_eq!(escape_string("a\"b\\c\nd\r"), "a\\\"b\\\\c\\nd");
        // No raw tab or control character in a meta value (#1939).
        assert_eq!(escape_string("é\t😀\u{7}"), "é\\t😀\\x07");
    }

    /// The YARA content of a rule whose `meta.arch` is written `arch`.
    /// harfanglab-1.0 1.2: a `signature` is the YaraFile `content`, verbatim
    /// but for `\n` line endings and one trailing newline; the payload's
    /// other keys are the decomposed form's.
    #[test]
    fn a_signature_is_sent_as_written() {
        let text = "name: Loader\nmetadata:\n  uuid: 00000000-0000-4000-8005-000000000699\n\
                    description: d\nconfigurations:\n  harfanglab:\n    status: STAGING\n    \
                    yara:\n      signature: \"import \\\"pe\\\"\\r\\nrule a {\\r\\n  condition: \\
                    pe.is_dll()\\r\\n}\"\n";
        let document = opentide_schema::node::load(text).unwrap();
        let rule = Rule::new(document.root_node().unwrap(), None);
        let body = yara_body(&rule);
        assert_eq!(
            body.get("content").and_then(Json::as_str),
            Some("import \"pe\"\nrule a {\n  condition: pe.is_dll()\n}\n")
        );
        assert_eq!(body.get("name").and_then(Json::as_str), Some("Loader"));
        // The file's id is the rule's uuid, the address an update and a delete use (#3574).
        assert_eq!(
            body.get("id").and_then(Json::as_str),
            Some("00000000-0000-4000-8005-000000000699")
        );
        // A create sends no `overwrite`: with it, the tenant drops the settings (#4192).
        assert_eq!(body.get("overwrite"), None);
    }

    /// A rule of kind `kind` (the minimal Sigma or decomposed YARA block) whose block adds
    /// `settings` (each line indented four spaces) and whose top level adds `top`.
    fn settings_rule(kind: Kind, top: &str, settings: &str) -> Rule {
        let form = match kind {
            Kind::Sigma => {
                "    sigma:\n      logsource:\n        category: process_creation\n        \
                 product: windows\n      selections:\n        - name: s\n          field: Image\n          \
                 value: x.exe\n      condition: s\n"
            }
            Kind::Yara => {
                "    yara:\n      meta:\n        context: [file]\n        os: Linux\n      \
                 strings: '$a = \"x\"'\n      condition: $a\n"
            }
        };
        let text = format!(
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8005-000000000699\ndescription: d\n\
             {top}configurations:\n  harfanglab:\n    status: STAGING\n{settings}{form}"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    /// The body `kind`'s compile sends for `rule` under `strategy`.
    fn settings_body(kind: Kind, rule: &Rule, strategy: StatusStrategy) -> Json {
        let block: HarfangLabConfig =
            typed::read_block(rule.block(PLATFORM).unwrap(), PLATFORM, DISPLAY).unwrap();
        match kind {
            Kind::Sigma => sigma(
                rule,
                &block,
                block.sigma.as_ref().unwrap(),
                &Tenant::default(),
                strategy,
            )
            .unwrap(),
            Kind::Yara => yara(
                rule,
                &block,
                block.yara.as_ref().unwrap(),
                &Tenant::default(),
                strategy,
            ),
        }
    }

    /// Each strategy, and whether it retires the rule: written out, not derived.
    const STRATEGIES: [(StatusStrategy, bool); 6] = [
        (StatusStrategy::Inert, false),
        (StatusStrategy::Release, false),
        (StatusStrategy::Preview, false),
        (StatusStrategy::Disablement, true),
        (StatusStrategy::Deletion, true),
        (StatusStrategy::Universal, false),
    ];

    /// Each action, and the `global_state`, block and quarantine a live rule asks for.
    const ACTIONS: [(&str, &str, bool, bool); 3] = [
        ("Alert", "alert", false, false),
        ("Alert & Block", "block", true, false),
        ("Alert, Block & Quarantine", "quarantine", true, true),
    ];

    /// #4195: every row of 2 kinds x 6 strategies x 3 actions. A retired rule (DISABLEMENT,
    /// DELETION) is `disabled` with both flags off whatever its action; any other asks for its
    /// action's state, block only for block and quarantine, quarantine only for quarantine. Both
    /// kinds send the flags (a YARA create without them is stored with both on); `enabled` is the
    /// Sigma body's alone, and no body sends `overwrite` (#4192).
    #[test]
    fn every_kind_strategy_and_action_asks_for_its_agent_response() {
        assert_eq!(
            STRATEGIES.map(|(strategy, _)| strategy),
            StatusStrategy::ALL
        );
        for kind in [Kind::Sigma, Kind::Yara] {
            for (strategy, retired) in STRATEGIES {
                for (action, state, block, quarantine) in ACTIONS {
                    let row = format!("{kind:?} {strategy:?} {action}");
                    let expected = if retired {
                        AgentResponse {
                            enabled: false,
                            global_state: "disabled",
                            block_on_agent: false,
                            quarantine_on_agent: false,
                        }
                    } else {
                        AgentResponse {
                            enabled: true,
                            global_state: state,
                            block_on_agent: block,
                            quarantine_on_agent: quarantine,
                        }
                    };
                    assert_eq!(agent_response(action, strategy), expected, "{row}");
                    let rule = settings_rule(kind, "", &format!("    action: {action}\n"));
                    let body = settings_body(kind, &rule, strategy);
                    let member = |key: &str| body.get(key).cloned();
                    assert_eq!(
                        member("global_state"),
                        Some(expected.global_state.into()),
                        "{row}"
                    );
                    assert_eq!(
                        member("block_on_agent"),
                        Some(Json::Bool(expected.block_on_agent)),
                        "{row}"
                    );
                    assert_eq!(
                        member("quarantine_on_agent"),
                        Some(Json::Bool(expected.quarantine_on_agent)),
                        "{row}"
                    );
                    let enabled = (kind == Kind::Sigma).then_some(Json::Bool(!retired));
                    assert_eq!(member("enabled"), enabled, "{row}");
                    assert_eq!(member("overwrite"), None, "{row}");
                }
            }
        }
    }

    /// #4210, #4297: an override carries the author's value, for each kind: the block's
    /// `confidence` for `rule_confidence_override`, `response.alert_severity` for
    /// `rule_level_override`. One the author did not set is sent `null`, which clears it on the
    /// tenant: never left out, which keeps the old one, and never `""`, which the tenant stores
    /// as an empty override (recorded on a HarfangLab 6.3.25 tenant). The rule's own text keeps
    /// its defaults either way.
    #[test]
    fn an_override_the_author_did_not_set_is_sent_null() {
        for kind in [Kind::Sigma, Kind::Yara] {
            for (top, level) in [
                ("", None),
                ("response:\n  alert_severity: Critical\n", Some("critical")),
                ("response:\n  alert_severity: Low\n", Some("low")),
            ] {
                for (settings, confidence) in [
                    ("", None),
                    ("    confidence: Strong\n", Some("strong")),
                    ("    confidence: Moderate\n", Some("moderate")),
                ] {
                    let row = format!("{kind:?} {top:?} {settings:?}");
                    let rule = settings_rule(kind, top, settings);
                    let body = settings_body(kind, &rule, StatusStrategy::Release);
                    let sent = |value: Option<&str>| Some(value.map_or(Json::Null, Json::from));
                    assert_eq!(
                        body.get("rule_level_override").cloned(),
                        sent(level),
                        "{row}"
                    );
                    assert_eq!(
                        body.get("rule_confidence_override").cloned(),
                        sent(confidence),
                        "{row}"
                    );
                    let content = body.get("content").and_then(Json::as_str).unwrap();
                    match kind {
                        // The Sigma document's level is the severity's, its default unset.
                        Kind::Sigma => assert!(
                            content.ends_with(&format!(
                                "\nlevel: {}\n",
                                level.unwrap_or("informational")
                            )),
                            "{row}: {content}"
                        ),
                        // The decomposed form's meta keeps its confidence, `moderate` unset.
                        Kind::Yara => assert!(
                            content.contains(&format!(
                                "\n        confidence = \"{}\"\n",
                                confidence.unwrap_or("moderate")
                            )),
                            "{row}: {content}"
                        ),
                    }
                }
            }
        }
    }

    /// The Sigma document of a rule whose metadata is `metadata` (indented under `metadata:`)
    /// and whose top level adds `top`.
    fn sigma_document(metadata: &str, top: &str) -> String {
        let text = format!(
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8005-000000000699\n{metadata}\
             description: d\n{top}configurations:\n  harfanglab:\n    status: STAGING\n    \
             sigma:\n      logsource:\n        category: process_creation\n        \
             product: windows\n      selections:\n        - name: s\n          field: Image\n          \
             value: x.exe\n      condition: s\n"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        let rule = Rule::new(document.root_node().unwrap(), None);
        settings_body(Kind::Sigma, &rule, StatusStrategy::Release)
            .get("content")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    }

    /// #4218: the Sigma document carries the rule's public references, in order, and its
    /// `created` and `modified` dates as `date` and `modified`; a rule without them sends none.
    #[test]
    fn a_sigma_document_carries_references_and_dates() {
        let content = sigma_document(
            "  author: Team\n  created: 2026-01-01\n  modified: 2026-02-03\n",
            "references:\n  public:\n    1: https://example.org/b\n    2: https://example.org/a\n",
        );
        assert_eq!(
            content,
            "title: R\nid: 00000000-0000-4000-8005-000000000699\ndescription: d\nreferences:\n    \
             - https://example.org/b\n    - https://example.org/a\nauthor: Team\n\
             date: \"2026-01-01\"\nmodified: \"2026-02-03\"\nstatus: experimental\nlogsource:\n    \
             category: process_creation\n    product: windows\ndetection:\n    s:\n        \
             Image: x.exe\n    condition: s\nlevel: informational\n"
        );
        // Neither references nor dates: none of the three keys.
        let bare = sigma_document("", "");
        for key in ["references:", "date:", "modified:"] {
            assert!(!bare.contains(key), "{key}: {bare}");
        }
        // Empty public references, or a created date alone.
        let partial = sigma_document("  created: 2026-01-01\n", "references:\n  public: {}\n");
        assert!(!partial.contains("references:"), "{partial}");
        assert!(partial.contains("\ndate: \"2026-01-01\"\n"), "{partial}");
        assert!(!partial.contains("modified:"), "{partial}");
        // A datetime is sent as its day (#4286's review), with or without its offset.
        let datetime = sigma_document(
            "  created: 2026-01-01T10:00:00Z\n  modified: 2026-02-03 04:05:06\n",
            "",
        );
        assert!(
            datetime.contains("\ndate: \"2026-01-01\"\nmodified: \"2026-02-03\"\n"),
            "{datetime}"
        );
        // An empty date is none.
        let empty = sigma_document("  created: ''\n", "");
        assert!(!empty.contains("date:"), "{empty}");
    }

    /// An override the author wrote empty is none.
    #[test]
    fn an_empty_authored_value_is_no_override() {
        let rule = settings_rule(
            Kind::Yara,
            "response:\n  alert_severity: ''\n",
            "    confidence: ''\n",
        );
        assert_eq!(authored_confidence(&rule), None);
        assert_eq!(authored_severity(&rule), None);
        let rule = settings_rule(
            Kind::Yara,
            "response:\n  alert_severity: High\n",
            "    confidence: Weak\n",
        );
        assert_eq!(authored_confidence(&rule), Some("Weak"));
        assert_eq!(authored_severity(&rule), Some("High"));
    }

    fn yara_content(arch: &str) -> String {
        let text = format!(
            "name: Loader\nmetadata:\n  uuid: 00000000-0000-4000-8005-000000000699\n\
             description: d\nconfigurations:\n  harfanglab:\n    status: STAGING\n    \
             yara:\n      meta:\n        context: [file]\n        os: Linux\n        arch: {arch}\n      \
             strings: '$a = \"x\"'\n      condition: $a\n"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        let rule = Rule::new(document.root_node().unwrap(), None);
        let body = yara_body(&rule);
        body.get("content")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    }

    #[test]
    fn a_yara_architecture_is_written_from_a_list() {
        let os_then = |arch: &str| format!("\n        os = \"Linux\"\n        arch = \"{arch}\"\n");
        let content = yara_content("[x64, arm64]");
        assert!(content.contains(&os_then("x64,arm64")), "{content}");
        // Empty: no `arch` line.
        let content = yara_content("[]");
        assert!(!content.contains("arch ="), "{content}");
        assert!(
            content.contains("\n        os = \"Linux\"\n        score = 10\n"),
            "{content}"
        );
    }

    /// The YARA file content of a decomposed block whose `yara` mapping is `yara`
    /// (indented six spaces), with `response` set to `response`.
    fn decomposed_content(yara: &str, response: &str) -> String {
        let text = format!(
            "name: Loader\nmetadata:\n  uuid: 00000000-0000-4000-8005-000000000699\n\
             description: d\n{response}configurations:\n  harfanglab:\n    status: STAGING\n    \
             yara:\n{yara}"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        let rule = Rule::new(document.root_node().unwrap(), None);
        let body = yara_body(&rule);
        body.get("content")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned()
    }

    #[test]
    fn several_systems_are_joined_and_each_writes_its_file_context() {
        // #4222: `os: [Windows, Linux]` writes `os = "Windows,Linux"`, and `file`
        // each system's file context in the order written.
        let content = decomposed_content(
            "      meta:\n        context: [memory, file]\n        os: [Windows, Linux]\n      \
             condition: 'true'\n",
            "",
        );
        assert!(
            content.contains(
                "\n        context = \"memory,file.pe,file.elf\"\n        os = \"Windows,Linux\"\n"
            ),
            "{content}"
        );
        let one = decomposed_content(
            "      meta:\n        context: [file]\n        os: [MacOS]\n      condition: 'true'\n",
            "",
        );
        assert!(
            one.contains("\n        context = \"file.macho\"\n        os = \"MacOS\"\n"),
            "{one}"
        );
    }

    /// harfanglab-1.0 1.33 (#4600): a HarfangLab 6.3.25 tenant reads a comma-joined meta `os` as
    /// several systems, so `os: 'Windows,Linux'` deploys what `os: [Windows, Linux]` does, `file`
    /// rewritten to each system's file context; 1.21 refused it, and before that it left `file`.
    #[test]
    fn a_comma_joined_os_deploys_as_the_list_of_its_systems() {
        let content = |os: &str| {
            decomposed_content(
                &format!(
                    "      meta:\n        context: [memory, file]\n        os: {os}\n      \
                     condition: 'true'\n"
                ),
                "",
            )
        };
        let list = content("[Windows, Linux]");
        assert!(
            list.contains(
                "\n        context = \"memory,file.pe,file.elf\"\n        os = \"Windows,Linux\"\n"
            ),
            "{list}"
        );
        for os in [
            "'Windows,Linux'",
            "Windows,Linux",
            "['Windows,Linux']",
            "[Windows, Linux]",
        ] {
            assert_eq!(content(os), list, "{os}");
        }
        assert!(
            content("[MacOS, 'Linux,Windows']")
                .contains("context = \"memory,file.macho,file.elf,file.pe\"\n        os = \"MacOS,Linux,Windows\"\n")
        );
    }

    #[test]
    fn a_numeric_score_is_written_as_it_is_and_a_word_by_the_table() {
        // #4222: a number is the meta score; a known word overrides the severity's;
        // an unknown word falls back to the severity, then to 50.
        let score = |score: &str, response: &str| {
            let content = decomposed_content(
                &format!(
                    "      meta:\n        context: [file]\n        os: Linux\n{score}      \
                     condition: 'true'\n"
                ),
                response,
            );
            content
                .lines()
                .find_map(|line| line.trim().strip_prefix("score = ").map(str::to_owned))
                .unwrap()
        };
        let high = "response:\n  alert_severity: High\n";
        assert_eq!(score("        score: 0\n", high), "0");
        assert_eq!(score("        score: 85\n", high), "85");
        assert_eq!(score("        score: 100\n", ""), "100");
        assert_eq!(score("        score: Critical\n", high), "90");
        assert_eq!(score("        score: Low\n", high), "30");
        assert_eq!(score("        score: Severe\n", high), "70");
        assert_eq!(score("        score: Severe\n", ""), "10");
        assert_eq!(score("", high), "70");
        assert_eq!(score("", "response:\n  alert_severity: Odd\n"), "50");
    }

    #[test]
    fn a_refused_os_or_score_has_no_body() {
        // #4222 review: harfanglab-1.0 1.42, a rule a new code refuses fails the dry run and the deploy.
        let refused = |meta: &str| {
            let text = format!(
                "name: Loader\nmetadata:\n  uuid: 00000000-0000-4000-8005-000000000699\n\
                 description: d\nconfigurations:\n  harfanglab:\n    status: STAGING\n    \
                 yara:\n      meta:\n        context: [file]\n{meta}      condition: 'true'\n"
            );
            let document = opentide_schema::node::load(&text).unwrap();
            let rule = Rule::new(document.root_node().unwrap(), None);
            let block: HarfangLabConfig =
                typed::read_block(rule.block(PLATFORM).unwrap(), PLATFORM, DISPLAY).unwrap();
            yara_meta_refused(block.yara.as_ref().unwrap())
        };
        for (meta, code, field) in [
            ("        os: []\n", "harfanglab_yara_os", "os"),
            ("        os: [Linux, Linux]\n", "harfanglab_yara_os", "os"),
            // #4372, harfanglab-1.0 1.21: a value that is not one of the three systems.
            ("        os: Plan9\n", "harfanglab_yara_os", "os"),
            ("        os: ''\n", "harfanglab_yara_os", "os"),
            ("        os: windows\n", "harfanglab_yara_os", "os"),
            // harfanglab-1.0 1.33 (#4600): each system a comma-joined value names is checked.
            (
                "        os: 'Windows,Plan9'\n",
                r#""Plan9" is not Windows"#,
                "os",
            ),
            (
                "        os: 'Windows,Windows'\n",
                "names Windows twice",
                "os",
            ),
            (
                "        os: 'Windows, Linux'\n",
                "with commas and no blanks",
                "os",
            ),
            (
                "        os: [Windows, Plan9]\n",
                r#""Plan9" is not Windows"#,
                "os",
            ),
            (
                "        os: Linux\n        score: 101\n",
                "harfanglab_yara_score",
                "score",
            ),
            (
                "        os: Linux\n        score: -1\n",
                "harfanglab_yara_score",
                "score",
            ),
        ] {
            let error = refused(meta).expect(meta);
            assert_eq!(error.code, CompileCode::InvalidValue, "{meta}");
            assert!(error.reason.contains(code), "{meta}: {}", error.reason);
            assert_eq!(
                error.field,
                ["configurations", "harfanglab", "yara", "meta", field],
                "{meta}"
            );
        }
        for meta in [
            "        os: Linux\n",
            "        os: Windows\n",
            "        os: MacOS\n",
            "        os: [Windows, MacOS, Linux]\n",
            "        os: [Windows, Linux]\n        score: 0\n",
            "        os: [MacOS]\n        score: 100\n",
            "        os: Linux\n        score: Severe\n",
        ] {
            assert!(refused(meta).is_none(), "{meta}");
        }
    }

    #[test]
    fn a_rule_without_strings_has_no_strings_section() {
        // #4222: `strings` is optional.
        let content = decomposed_content(
            "      meta:\n        context: [file]\n        os: Linux\n      \
             condition: filesize < 10\n",
            "",
        );
        assert!(!content.contains("strings:"), "{content}");
        assert!(
            content.ends_with("    condition:\n        filesize < 10\n}"),
            "{content}"
        );
        let with = decomposed_content(
            "      meta:\n        context: [file]\n        os: Linux\n      \
             strings: '$a = \"x\"'\n      condition: $a\n",
            "",
        );
        assert!(
            with.contains("    strings:\n        $a = \"x\"\n    condition:\n        $a\n}"),
            "{with}"
        );
    }

    /// A tenant whose setup is `setup` (a JSON object).
    fn tenant(setup: &str) -> Tenant {
        Tenant {
            setup: serde_json::from_str::<Json>(setup).unwrap(),
            ..Tenant::default()
        }
    }

    #[test]
    fn a_kinds_own_source_wins_over_the_deprecated_one() {
        let all = tenant(r#"{"sigma_source_id":"s","yara_source_id":"y","source_id":"old"}"#);
        assert_eq!(sigma_source(&all), Some(SigmaSourceId::new("s")));
        assert_eq!(yara_source(&all), Some(YaraSourceId::new("y")));
    }

    #[test]
    fn the_deprecated_source_serves_a_kind_with_no_key_of_its_own() {
        let old = tenant(r#"{"source_id":"old"}"#);
        assert_eq!(sigma_source(&old).unwrap().as_str(), "old");
        assert_eq!(yara_source(&old).unwrap().as_str(), "old");
        let sigma_only = tenant(r#"{"sigma_source_id":"s","source_id":"old"}"#);
        assert_eq!(sigma_source(&sigma_only).unwrap().as_str(), "s");
        assert_eq!(yara_source(&sigma_only).unwrap().as_str(), "old");
    }

    #[test]
    fn no_source_is_none_and_a_null_counts_as_none() {
        assert_eq!(sigma_source(&Tenant::default()), None);
        assert_eq!(yara_source(&Tenant::default()), None);
        let null = tenant(r#"{"sigma_source_id":null,"yara_source_id":null,"source_id":null}"#);
        assert_eq!(sigma_source(&null), None);
        assert_eq!(yara_source(&null), None);
    }

    #[test]
    fn a_kind_never_reads_the_other_kinds_key() {
        let only_yara = tenant(r#"{"yara_source_id":"y"}"#);
        assert_eq!(sigma_source(&only_yara), None);
        assert_eq!(yara_source(&only_yara), Some(YaraSourceId::new("y")));
        let only_sigma = tenant(r#"{"sigma_source_id":"s"}"#);
        assert_eq!(sigma_source(&only_sigma), Some(SigmaSourceId::new("s")));
        assert_eq!(yara_source(&only_sigma), None);
    }
}
