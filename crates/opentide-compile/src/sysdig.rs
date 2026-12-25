//! The Sysdig Secure body (sysdig-1.0): the Falco rule a block deploys, with
//! the block's own macros and lists written in as Falco's rule loader would
//! expand them, and the `/api/secure/rules` payload (`api_body`).
//!
//! Falco's loader rules (`resolve_list`, `compile_list_infos`, the value-list
//! passes) are `opentide_core::falco`'s; the scan for the macros a condition
//! uses and `join_lines` are opentide-schema's (`falco_text`), the ones the
//! model's `sysdig_rule_shape` check reads the block with.

use opentide_core::falco::{
    flatten_lists, is_list_comparison, list_inside, normalize_comp, resolve_list, upsert,
};
use opentide_schema::objects::platform::SysdigConfig;
use opentide_schema::objects::platform::falco_text::{
    check_position_names, join_lines, substitute_macros,
};

use crate::config::Tenant;
use crate::deploy;
use crate::elastic::rule_techniques;
use crate::json::{Json, Object};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::set;
use crate::{Context, attack, typed};
use opentide_lower::falco::{Exception, Item, Strs};
use opentide_schema::platforms::PlatformId;
use opentide_schema::tree::{Node, Value};

/// The platform's display name, in a failure's message.
pub const DISPLAY: &str = "Sysdig";

/// The platform's key under `configurations`.
const PLATFORM: &str = PlatformId::Sysdig.as_str();

/// The keys Falco reads as the file writes them ([`falco_block`]): the
/// compile reads them from the rule's node, not from the model, which reads
/// the rule's JSON and would lose a scalar's text (`1.50` would be `1.5`).
const FALCO_KEYS: [&str; 3] = ["macros", "lists", "exceptions"];

/// The priority of a rule with no `response`, or an unknown severity.
pub const DEFAULT_PRIORITY: &str = "WARNING";

/// The event source of a block that names none.
pub const DEFAULT_SOURCE: &str = "syscall";

/// The maturity tag of a status strategy that is neither released nor in
/// preview.
pub const SANDBOX_TAG: &str = "maturity_sandbox";

/// `response.alert_severity` -> Falco priority.
fn severity_priority(severity: &str) -> Option<&'static str> {
    Some(match severity {
        "critical" => "CRITICAL",
        "high" => "ERROR",
        "medium" => "WARNING",
        "low" => "NOTICE",
        "informational" => "INFORMATIONAL",
        _ => return None,
    })
}

/// Falco priority -> the API's `priority` value.
fn api_priority(priority: &str) -> Option<&'static str> {
    Some(match priority {
        "EMERGENCY" => "emergency",
        "ALERT" => "alert",
        "CRITICAL" => "critical",
        "ERROR" => "error",
        "WARNING" => "warning",
        "NOTICE" => "notice",
        "INFORMATIONAL" => "info",
        "DEBUG" => "debug",
        _ => return None,
    })
}

/// The fields written after the rule name when `output` is omitted: the
/// source's own in Sysdig's source registry (`opentide_core::sysdig`), none
/// for a source it does not run.
fn default_output_fields(source: &str) -> &'static str {
    opentide_core::sysdig::source(source).map_or("", |source| source.output_fields)
}

/// The Falco maturity tag of a status strategy.
pub fn maturity_tag(strategy: StatusStrategy) -> &'static str {
    match strategy {
        StatusStrategy::Release | StatusStrategy::Universal => "maturity_stable",
        StatusStrategy::Preview => "maturity_incubating",
        _ => SANDBOX_TAG,
    }
}

/// The Falco rule a block deploys, after derivation and expansion
/// (`FalcoRule`).
#[derive(Debug, Clone, PartialEq)]
pub struct FalcoRule {
    /// The rule's UUID.
    pub uuid: String,
    /// The Falco rule's name: the tuned rule's for a tuning.
    pub name: String,
    /// Whether the block tunes an existing rule (`append_to_rule`).
    pub tuning: bool,
    /// The condition, expanded, on one line.
    pub condition: Option<String>,
    /// The exceptions, comparisons normalised and block lists expanded.
    pub exceptions: Vec<Json>,
    /// The description, on one line.
    pub desc: String,
    /// The output template.
    pub output: String,
    /// The Falco priority.
    pub priority: String,
    /// The event source.
    pub source: String,
    /// The block's tags, then ATT&CK, maturity and tenant tags, each once, and
    /// the marker tag ([`marker_tag`]) last (none on a tuning);
    /// empty when the block appends to another rule.
    pub tags: Vec<String>,
    /// The block's `minimum_engine_version`, sent as `minimumEngineVersion`.
    pub minimum_engine_version: Option<i64>,
}

/// The rule's Sysdig block as Falco reads its definitions and exceptions:
/// in `macros`, `lists` and `exceptions`, a scalar that is not a string is
/// its text as written in the file (`1.50`, `True`), which is what Falco's
/// YAML loader makes of a list item or an exception value. A tenant's
/// `[[modifiers]]` reach the node too ([`crate::modifiers::rule_for_tenant`]),
/// so a key one sets is read as set.
fn falco_block(rule: &Rule) -> Result<Json, CompileError> {
    let json = block_of(rule)?;
    let node = rule
        .node
        .node()
        .get("configurations")
        .and_then(|configurations| configurations.get("sysdig"));
    let (Some(node), Json::Object(object)) = (node, json) else {
        return Ok(json.clone());
    };
    let mut object = object.clone();
    for key in ["macros", "lists", "exceptions"] {
        if let Some(child) = node.get(key) {
            object.insert(key.into(), falco_json(child));
        }
    }
    Ok(Json::Object(object))
}

/// `node` with every scalar but null as Falco's text.
fn falco_json(node: Node<'_>) -> Json {
    match node.value() {
        Value::Null => Json::Null,
        Value::Seq(items) => Json::Array(items.iter().map(falco_json).collect()),
        Value::Map(entries) => Json::Object(
            entries
                .iter()
                .map(|entry| {
                    (
                        opentide_schema::objects::platform::sysdig::item_text(entry.key),
                        falco_json(entry.value),
                    )
                })
                .collect(),
        ),
        _ => Json::Str(opentide_schema::objects::platform::sysdig::item_text(node)),
    }
}

/// A null list item or exception value: Falco has no text for it.
fn null_value(place: &str) -> CompileError {
    CompileError::invalid_rule(format!(
        "{place}: a value is null, and Falco reads each value as text: write the text it \
         should match (quote it, \"null\", to match that word)"
    ))
}

/// Why a block's definitions cannot be expanded: it is
/// reported as any other failure, its text being the message.
fn expansion_error(message: String) -> CompileError {
    CompileError::failed(DISPLAY, &message)
}

fn list_in_value(name: &str, place: &str) -> CompileError {
    expansion_error(format!(
        "{place}: the block list {name:?} appears in a value where Falco's expansion would \
         not produce a value list"
    ))
}

/// The most bytes of macro text one expansion writes in. Each macro is
/// written in whole, so a chain where every macro uses the one before it
/// twice doubles at each step (#2955); past this the block is refused.
/// shortcut: a flat cap, not a shared expansion; Falco's own rules expand to
/// a few kilobytes, so raise it only for a real rule that reaches it.
const MAX_EXPANDED_BYTES: usize = 1 << 20;

/// The block's macros expand to more than [`MAX_EXPANDED_BYTES`].
fn too_large(place: &str) -> CompileError {
    expansion_error(format!(
        "{place} expands to more than {MAX_EXPANDED_BYTES} bytes of macro text: a macro that \
         uses an earlier macro more than once copies it each time, so a chain of them grows \
         exponentially"
    ))
}

/// One block's macros and lists, expanded in block order (`Expander`).
struct Expander {
    /// The lists, flattened (`compile_list_infos`), in block order.
    lists: Vec<(String, Vec<String>)>,
    /// The macros, expanded, in block order.
    macros: Vec<(String, String)>,
}

impl Expander {
    fn new(
        macros: &[(String, String)],
        lists: &[(String, Vec<String>)],
    ) -> Result<Self, CompileError> {
        let mut expander = Self {
            lists: flatten_lists(lists),
            macros: Vec::with_capacity(macros.len()),
        };
        let order: Vec<&str> = macros.iter().map(|(name, _)| name.as_str()).collect();
        for (index, (name, condition)) in macros.iter().enumerate() {
            let visible = &order[..index];
            let text = expander.resolve_lists(join_lines(condition));
            let mut later: Vec<String> = Vec::new();
            for used in check_position_names(&text) {
                if order.contains(&used.as_str())
                    && !visible.contains(&used.as_str())
                    && !later.contains(&used)
                {
                    later.push(used);
                }
            }
            if !later.is_empty() {
                return Err(expansion_error(format!(
                    "macro {name:?} uses the block macro {}, which is itself or defined after \
                     it: Falco refuses it as an undefined macro",
                    later
                        .iter()
                        .map(|name| format!("{name:?}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )));
            }
            let written = expander.substitute(&text, visible, &format!("macro {name:?}"))?;
            upsert(&mut expander.macros, name, written);
        }
        Ok(expander)
    }

    /// Every block list resolved in `text`, in block order.
    fn resolve_lists(&self, mut text: String) -> String {
        for (name, items) in &self.lists {
            text = resolve_list(&text, name, items);
        }
        text
    }

    /// `text` with each visible block macro written in, in parentheses; an
    /// error when the macros written in come to more than
    /// [`MAX_EXPANDED_BYTES`] (the writing stops there, so the refusal costs
    /// no more than the cap).
    fn substitute(
        &self,
        text: &str,
        visible: &[&str],
        place: &str,
    ) -> Result<String, CompileError> {
        let mut written = 0usize;
        let out = substitute_macros(text, |name| {
            if !visible.contains(&name) {
                return None;
            }
            let (_, condition) = self.macros.iter().find(|(known, _)| known == name)?;
            written += condition.len() + 2;
            // Past the cap every later macro is refused too, as `written`
            // only grows.
            (written <= MAX_EXPANDED_BYTES).then(|| format!("({condition})"))
        });
        if written > MAX_EXPANDED_BYTES {
            Err(too_large(place))
        } else {
            Ok(out)
        }
    }

    /// `condition` on one line, with the block's lists and macros written in.
    fn expand(&self, condition: &str) -> Result<String, CompileError> {
        let all: Vec<&str> = self.macros.iter().map(|(name, _)| name.as_str()).collect();
        self.substitute(
            &self.resolve_lists(join_lines(condition)),
            &all,
            "the rule's condition",
        )
    }

    fn items(&self, name: &str) -> Option<&[String]> {
        self.lists
            .iter()
            .find(|(known, _)| known == name)
            .map(|(_, items)| items.as_slice())
    }

    /// A block list whose name occurs inside a value, not as all
    /// of it.
    fn list_in(&self, value: &Json) -> Option<&str> {
        list_inside(&self.lists, &Json::to_text(value))
    }

    /// A member equal to a list's name becomes its items, one pass
    /// per list in block order.
    fn passes(&self, values: Vec<Json>) -> Vec<Json> {
        let mut out = values;
        for (name, items) in &self.lists {
            let mut current = Vec::with_capacity(out.len());
            for value in out {
                if !matches!(value, Json::Array(_) | Json::Object(_))
                    && Json::to_text(&value) == *name
                {
                    current.extend(items.iter().cloned().map(Json::Str));
                } else {
                    current.push(value);
                }
            }
            out = current;
        }
        out
    }

    /// A value list with block list names expanded.
    fn members(&self, values: Vec<Json>, place: &str) -> Result<Json, CompileError> {
        if values.iter().any(Json::is_null) {
            return Err(null_value(place));
        }
        let out = self.passes(values);
        for value in &out {
            if let Some(name) = self.list_in(value) {
                return Err(list_in_value(name, place));
            }
        }
        Ok(Json::Array(out))
    }

    /// An exception as Sysdig receives it (`exception`).
    fn exception(&self, entry: &Json) -> Result<Json, CompileError> {
        let set = |key: &str| entry.get(key).filter(|value| !value.is_null());
        let name = Json::to_text(set("name").unwrap_or(&Json::Null));
        let fields = set("fields");
        let comps = set("comps");
        let values = set("values");
        let mut out = Object::new();
        out.insert("name".into(), name.clone().into());
        out.insert("fields".into(), fields.cloned().unwrap_or(Json::Null));
        let place = format!("exception {name:?}");
        let as_list = |value: &Json| match value {
            Json::Array(items) => items.clone(),
            other => vec![other.clone()],
        };
        if let Some(Json::Str(_)) = fields {
            if let Some(comps) = comps {
                out.insert(
                    "comps".into(),
                    normalize_comp(&Json::to_text(comps)).to_owned().into(),
                );
            }
            if let Some(values) = values {
                out.insert("values".into(), self.members(as_list(values), &place)?);
            }
            return Ok(Json::Object(out));
        }
        let comp_list: Vec<String> = match comps {
            Some(Json::Array(items)) => items
                .iter()
                .map(|comp| normalize_comp(&Json::to_text(comp)).to_owned())
                .collect(),
            _ => {
                let count = match fields {
                    Some(Json::Array(items)) => items.len(),
                    _ => 0,
                };
                vec!["=".to_owned(); count]
            }
        };
        if comps.is_some() {
            out.insert("comps".into(), comp_list.clone().into());
        }
        let Some(values) = values else {
            return Ok(Json::Object(out));
        };
        let mut rows = Vec::new();
        for row in as_list(values) {
            let Json::Array(row) = row else {
                rows.push(row);
                continue;
            };
            let mut new_row = Vec::new();
            for (comp, item) in comp_list.iter().zip(row) {
                if item.is_null() {
                    return Err(null_value(&place));
                }
                if let Json::Array(items) = item {
                    new_row.push(self.members(items, &place)?);
                    continue;
                }
                if let Some(found) = self.list_in(&item) {
                    return Err(list_in_value(found, &place));
                }
                let text = Json::to_text(&item);
                if self.items(&text).is_none() {
                    new_row.push(item);
                } else if !is_list_comparison(comp) {
                    return Err(list_in_value(&text, &place));
                } else {
                    new_row.push(self.members(vec![item], &place)?);
                }
            }
            rows.push(Json::Array(new_row));
        }
        out.insert("values".into(), Json::Array(rows));
        Ok(Json::Object(out))
    }
}

/// The `name` and `key` entries of a block's `macros` or `lists`, a later
/// entry of the same name replacing the earlier one in place.
fn definitions(block: &Json, list: &str, key: &str) -> Vec<(String, Json)> {
    let mut out: Vec<(String, Json)> = Vec::new();
    if let Some(Json::Array(entries)) = block.get(list) {
        for entry in entries {
            let name = Json::to_text(entry.get("name").unwrap_or(&Json::Null));
            let value = entry.get(key).cloned().unwrap_or(Json::Null);
            upsert(&mut out, &name, value);
        }
    }
    out
}

/// The block's priority, else `response.alert_severity`'s, else `WARNING`
/// (`derive_priority`).
fn derive_priority(rule: &Rule, block: &SysdigConfig) -> String {
    if let Some(priority) = set(block.priority.as_ref()) {
        let value = priority.trim().to_uppercase();
        return if value == "INFO" {
            "INFORMATIONAL".to_owned()
        } else {
            value
        };
    }
    if rule.response().is_none() {
        return DEFAULT_PRIORITY.to_owned();
    }
    severity_priority(&rule.alert_severity().trim().to_lowercase())
        .unwrap_or(DEFAULT_PRIORITY)
        .to_owned()
}

/// Technique ids, then a `mitre_<tactic>` tag per tactic, in matrix order
/// (`attack_tags`).
pub fn attack_tags(cx: &Context<'_>, techniques: &[String]) -> Vec<String> {
    let mut tactics: Vec<&str> = Vec::new();
    for technique in techniques {
        let Some(name) = cx.attack.name(technique) else {
            continue;
        };
        if attack::non_enterprise(name) {
            continue;
        }
        for stage in cx.attack.stages(technique) {
            if let Some((tactic, _)) = attack::tactic(&stage)
                && !tactics.contains(&tactic)
            {
                tactics.push(tactic);
            }
        }
    }
    let mut tags = techniques.to_vec();
    tags.extend(
        attack::TACTIC_ORDER
            .iter()
            .filter(|(stage, _)| tactics.contains(stage))
            .map(|(stage, _)| format!("mitre_{}", stage.to_lowercase().replace([' ', '-'], "_"))),
    );
    tags
}

/// The Falco rule `rule`'s Sysdig block deploys under `strategy`, with a
/// tenant's `tenant_tags` (`compile_rule`).
pub fn compile(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant_tags: &[String],
) -> Result<FalcoRule, CompileError> {
    compile_config(cx, rule, &config_of(rule)?, strategy, tenant_tags)
}

/// [`compile`], of `config`, the rule's block read by the model.
fn compile_config(
    cx: &Context<'_>,
    rule: &Rule,
    config: &SysdigConfig,
    strategy: StatusStrategy,
    tenant_tags: &[String],
) -> Result<FalcoRule, CompileError> {
    let block = &falco_block(rule)?;
    let macros: Vec<(String, String)> = definitions(block, "macros", "condition")
        .into_iter()
        .map(|(name, condition)| (name, Json::to_text(&condition)))
        .collect();
    let lists: Vec<(String, Vec<String>)> = definitions(block, "lists", "items")
        .into_iter()
        .map(|(name, items)| {
            let items = match items {
                Json::Array(items) if items.iter().any(Json::is_null) => {
                    return Err(null_value(&format!("list {name:?}")));
                }
                Json::Array(items) => items.iter().map(Json::to_text).collect(),
                _ => Vec::new(),
            };
            Ok((name, items))
        })
        .collect::<Result<_, CompileError>>()?;
    let expander = Expander::new(&macros, &lists)?;
    let condition = set(config.condition.as_ref())
        .map(|condition| expander.expand(condition))
        .transpose()?;
    let mut exceptions = Vec::new();
    if let Some(Json::Array(entries)) = block.get("exceptions") {
        for entry in entries {
            exceptions.push(expander.exception(entry)?);
        }
    }
    let minimum_engine_version = config.minimum_engine_version;
    if let Some(tuned) = set(config.append_to_rule.as_ref()) {
        return Ok(FalcoRule {
            uuid: rule.uuid.clone(),
            name: tuned.to_owned(),
            tuning: true,
            condition,
            exceptions,
            desc: String::new(),
            output: String::new(),
            priority: DEFAULT_PRIORITY.to_owned(),
            source: DEFAULT_SOURCE.to_owned(),
            tags: Vec::new(),
            minimum_engine_version,
        });
    }
    let name = set(Some(&config.name)).unwrap_or(&rule.name).to_owned();
    let source = set(config.source.as_ref())
        .unwrap_or(DEFAULT_SOURCE)
        .to_owned();
    let output = match set(config.output.as_ref()) {
        Some(output) => join_lines(output),
        None => format!("{name}{}", default_output_fields(&source)),
    };
    let mut tags = config.tags.clone().unwrap_or_default();
    tags.extend(attack_tags(cx, &rule_techniques(cx, rule)));
    tags.push(maturity_tag(strategy).to_owned());
    tags.extend(tenant_tags.iter().cloned());
    // The marker is last, so no block or tenant tag can move it; it is
    // written even when the block sets `tags` (sysdig-1.1, Tags).
    let marker = marker_tag(&rule.uuid);
    tags.retain(|tag| *tag != marker);
    tags.push(marker);
    let mut unique: Vec<String> = Vec::with_capacity(tags.len());
    for tag in tags {
        if !unique.contains(&tag) {
            unique.push(tag);
        }
    }
    Ok(FalcoRule {
        uuid: rule.uuid.clone(),
        name,
        tuning: false,
        condition,
        exceptions,
        desc: rule
            .description()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
        output,
        priority: derive_priority(rule, config),
        source,
        tags: unique,
        minimum_engine_version,
    })
}

/// The prefix of the marker tag a rule carries (`opentide_uuid:<uuid>`).
pub const MARKER_PREFIX: &str = "opentide_uuid:";

/// The marker tag of the rule *uuid*: `opentide_uuid:` and the lowercase
/// canonical uuid (sysdig-1.1, Pull-request staging). A tuning carries none.
pub fn marker_tag(uuid: &str) -> String {
    format!("{MARKER_PREFIX}{}", uuid.to_ascii_lowercase())
}

/// The rule's Sysdig block, or the error naming the rule (`block_of`).
fn block_of(rule: &Rule) -> Result<&Json, CompileError> {
    rule.block("sysdig").ok_or_else(|| {
        CompileError::failed(
            DISPLAY,
            &format!("Rule {} ({}) has no sysdig block", rule.uuid, rule.name),
        )
    })
}

/// The rule's Sysdig block read by the model `validate` checks it with
/// (`SysdigConfig`, #1951; [`typed::read_block`]), or the error naming the
/// rule or the fields whose shape the model refuses.
///
/// [`FALCO_KEYS`] are left out of the read: the compile takes them from the
/// rule's node ([`falco_block`]), and refuses their faults with its own
/// messages, as it always has.
fn config_of(rule: &Rule) -> Result<SysdigConfig, CompileError> {
    let block = match block_of(rule)? {
        Json::Object(object) => {
            let mut object = object.clone();
            for key in FALCO_KEYS {
                object.shift_remove(key);
            }
            Json::Object(object)
        }
        other => other.clone(),
    };
    typed::read_block(&block, PLATFORM, DISPLAY)
}

/// The strategy `block`'s status maps to.
fn status_strategy(cx: &Context<'_>, block: &SysdigConfig) -> Result<StatusStrategy, CompileError> {
    cx.statuses
        .strategy(&block.status)
        .map_err(|error| CompileError::failed(DISPLAY, &error.to_string()))
}

/// The strategy the block's status maps to.
pub fn strategy(cx: &Context<'_>, rule: &Rule) -> Result<StatusStrategy, CompileError> {
    status_strategy(cx, &config_of(rule)?)
}

/// The tags a tenant's `setup` adds.
pub fn tenant_tags(tenant: &Tenant) -> Vec<String> {
    deploy::texts(tenant.setup.get("tags"))
}

/// The Sysdig policy ids the rule's block names (`policies`, sysdig-1.1),
/// which a deploy takes instead of the tenant's; `None` when it names none.
pub fn block_policies(rule: &Rule) -> Result<Option<Vec<i64>>, CompileError> {
    Ok(config_of(rule)?.policies)
}

/// The name `rule` has on Sysdig, and whether its block tunes the rule of
/// that name.
///
/// # Errors
///
/// The block's own fault (its model).
pub fn deployed_name(rule: &Rule) -> Result<(String, bool), CompileError> {
    let config = config_of(rule)?;
    Ok(match set(config.append_to_rule.as_ref()) {
        Some(tuned) => (tuned.to_owned(), true),
        None => (
            set(Some(&config.name)).unwrap_or(&rule.name).to_owned(),
            false,
        ),
    })
}

/// The body `rule` deploys on `tenant` (none for a dry run), under its
/// block's status (`api_body(SysdigDeploy().compile_deployment(rule, tenant))`).
pub fn compile_body(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    body_of(cx, rule, &config_of(rule)?, tenant)
}

/// [`compile_body`], of `config`, the rule's block read by the model.
fn body_of(
    cx: &Context<'_>,
    rule: &Rule,
    config: &SysdigConfig,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    let tags = tenant.map(tenant_tags).unwrap_or_default();
    let strategy = status_strategy(cx, config)?;
    let mut compiled = compile_config(cx, rule, config, strategy, &tags)?;
    let name = tenant.map(deploy::tenant_name).unwrap_or_default();
    compiled.exceptions.extend(exclusions(cx, rule, name)?);
    api_body(&compiled)
}

/// An exception as deploy writes it.
pub fn exception(of: &Json) -> Exception {
    fn item(of: &Json) -> Item {
        match of {
            Json::Array(all) => Item::List(all.iter().map(item).collect()),
            other => Item::Scalar(other.to_text()),
        }
    }
    let texts = |key: &str| {
        of.get(key)
            .filter(|value| !value.is_null())
            .map(|value| match value {
                Json::Array(all) => Strs::Many(all.iter().map(Json::to_text).collect()),
                other => Strs::One(other.to_text()),
            })
    };
    Exception {
        name: of.get("name").map(Json::to_text).unwrap_or_default(),
        fields: texts("fields"),
        comps: texts("comps"),
        values: of
            .get("values")
            .and_then(Json::as_array)
            .into_iter()
            .flatten()
            .map(item)
            .collect(),
    }
}

/// The exclusions of `rule` that apply on `tenant`: the exceptions that deploy adds to
/// the block's own, as a JSON list, with whose each is.
///
/// # Errors
///
/// What the exclusions cannot be compiled for.
pub fn written_exclusions(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
) -> Result<crate::exclusions::Written, CompileError> {
    crate::exclusions::written_block(cx, rule, "", PlatformId::Sysdig, tenant)
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))
}

/// The exceptions of the entries that apply on `tenant` (sysdig-1.1,
/// "Exclusions"), which go after the block's own.
fn exclusions(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Result<Vec<Json>, CompileError> {
    let written = written_exclusions(cx, rule, tenant)?.query;
    // With no entry that applies, the text comes back as it was.
    if written.is_empty() {
        return Ok(Vec::new());
    }
    match Json::parse(&written) {
        Ok(Json::Array(exceptions)) => Ok(exceptions),
        Ok(_) => Ok(Vec::new()),
        Err(error) => Err(CompileError::failed(DISPLAY, &error.to_string())),
    }
}

/// What a deploy sends for `rule` on `tenant` (none for a dry run): the body
/// ([`compile_body`]) and the policies the block names ([`block_policies`]),
/// from one read of the block. On a tenant, a rule whose status joins
/// policies (every strategy but `DISABLEMENT`) and that is not a tuning
/// must join one: the block's, else the tenant's listed policies whose type
/// is the one its source joins ([`policies_required`]); with neither it is
/// `sysdig_policy_required` (sysdig-1.1, Policy resolution), reported here
/// only where the snapshot gives the types, as a live deploy reads them from
/// the tenant at the first request.
pub fn compile_deployment(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
) -> Result<SysdigRule, CompileError> {
    let config = config_of(rule)?;
    if let Some(tenant) = tenant {
        joins_a_policy(cx, &config, tenant)?;
    }
    Ok(SysdigRule {
        body: body_of(cx, rule, &config, tenant)?,
        policies: config.policies,
    })
}

/// sysdig-1.1, Policy resolution: whether the rule would join a policy on
/// `tenant`, its block's or else the tenant's listed policies whose type is
/// the one its source joins, the type read from the tenant's snapshot
/// ([`Context::sysdig_policy_types`]); a tuning and a rule to disable join
/// none and pass. `sysdig_policy_required` when it would join none: a tenant
/// that lists no policy at all, certain without a snapshot, or none of whose
/// listed policies has the type. Without a snapshot of the tenant the types
/// are not guessed, and it passes: the types are the tenant's to say, and
/// are never guessed. `validate` asks it of each tenant a rule reaches.
///
/// # Errors
///
/// `sysdig_policy_required`, or the block's own fault (its model, its
/// status).
pub fn policies_required(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
) -> Result<(), CompileError> {
    joins_a_policy(cx, &config_of(rule)?, tenant)
}

/// [`policies_required`], of `config`, the rule's block read by the model.
fn joins_a_policy(
    cx: &Context<'_>,
    config: &SysdigConfig,
    tenant: &Tenant,
) -> Result<(), CompileError> {
    if config.append_to_rule.is_some()
        || config.policies.is_some()
        || status_strategy(cx, config)? == StatusStrategy::Disablement
    {
        return Ok(());
    }
    let source = config.source.as_deref().unwrap_or(DEFAULT_SOURCE);
    let Some(kind) = opentide_core::sysdig::policy_type(source) else {
        // A source Sysdig does not run is the model's finding.
        return Ok(());
    };
    let listed = listed_policies(tenant);
    // A tenant that lists no policy at all is the certain case: no rule
    // joins one, with no snapshot to say.
    if listed.is_empty() {
        return Err(policy_required(tenant, source, kind, false));
    }
    let Some(types) = cx.sysdig_policy_types.get(deploy::tenant_name(tenant)) else {
        return Ok(());
    };
    let joined = listed
        .into_iter()
        .any(|id| types.get(&id).is_some_and(|held| held == kind));
    if joined {
        Ok(())
    } else {
        Err(policy_required(tenant, source, kind, true))
    }
}

/// The policies a rule is to join on a tenant, as a dry run can say them
/// ([`bound_policies`]).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Bound {
    /// The ids the dry run can name: the block's own `policies`, else the
    /// tenant's listed ones whose type, read from its snapshot, is the one the
    /// rule's source joins.
    pub named: Vec<i64>,
    /// The tenant's listed ids a deploy resolves by type from the tenant,
    /// which a dry run does not read: with no snapshot of the tenant they
    /// are not guessed.
    pub unresolved: Vec<i64>,
}

/// The policies `rule` is to join on `tenant` (sysdig-1.1, Policy
/// resolution): the block's `policies`, else the tenant's listed ones of the
/// type its source joins, named only where the tenant's snapshot gives the
/// types ([`Context::sysdig_policy_types`]) and otherwise left
/// [`unresolved`](Bound::unresolved). A tuning joins none. Whether the rule
/// is to run or to be disabled is the caller's: a disable leaves these.
///
/// # Errors
///
/// The block's own fault (its model, its status).
pub fn bound_policies(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
) -> Result<Bound, CompileError> {
    let config = config_of(rule)?;
    status_strategy(cx, &config)?;
    if config.append_to_rule.is_some() {
        return Ok(Bound::default());
    }
    if let Some(named) = config.policies {
        return Ok(Bound {
            named,
            unresolved: Vec::new(),
        });
    }
    let listed = listed_policies(tenant);
    let source = config.source.as_deref().unwrap_or(DEFAULT_SOURCE);
    let (Some(kind), Some(types)) = (
        opentide_core::sysdig::policy_type(source),
        cx.sysdig_policy_types.get(deploy::tenant_name(tenant)),
    ) else {
        return Ok(Bound {
            named: Vec::new(),
            unresolved: listed,
        });
    };
    Ok(Bound {
        named: listed
            .into_iter()
            .filter(|id| types.get(id).is_some_and(|held| held == kind))
            .collect(),
        unresolved: Vec::new(),
    })
}

/// The event sources of the workspace's Sysdig rules that join the tenant's
/// listed policies by type (sysdig-1.1, Policy resolution): the sources of
/// each rule whose block names no `policies`, is no tuning and has a status
/// a deploy puts in policies. Sorted, each once; a rule whose block does not
/// read adds none (`validate` reports it). `opentide doctor --live` asks
/// each tenant for a policy of the type of each (`sysdig_policy_required`).
pub fn policy_sources(cx: &Context<'_>, rules: &[Rule]) -> Vec<String> {
    let sources: std::collections::BTreeSet<String> = rules
        .iter()
        .filter(|rule| rule.block(PLATFORM).is_some())
        .filter_map(|rule| {
            let config = config_of(rule).ok()?;
            let deploys = matches!(
                status_strategy(cx, &config).ok()?,
                StatusStrategy::Preview | StatusStrategy::Release | StatusStrategy::Universal
            );
            let joins = deploys && config.append_to_rule.is_none() && config.policies.is_none();
            joins.then(|| config.source.unwrap_or_else(|| DEFAULT_SOURCE.to_owned()))
        })
        .collect();
    sources.into_iter().collect()
}

/// The Sysdig policy ids the tenant setup lists (`[[tenants.setup.policies]]`,
/// sysdig-1.1), in file order: the policies a rule whose block names no
/// `policies` joins, those of them whose type on the tenant is its source's.
pub fn listed_policies(tenant: &Tenant) -> Vec<i64> {
    deploy::setup(tenant, "policies")
        .and_then(Json::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(|item| item.get("id").and_then(Json::as_i64))
                .collect()
        })
        .unwrap_or_default()
}

/// `sysdig_policy_required`: a rule of `source` that would join no policy
/// on `tenant`, none of whose listed policies has the type `kind`.
fn policy_required(tenant: &Tenant, source: &str, kind: &str, typed: bool) -> CompileError {
    let why = if typed {
        format!("the tenant lists none of type {kind} (its source is {source}) in its snapshot")
    } else {
        "the tenant lists no policy".to_owned()
    };
    CompileError::new(
        CompileCode::SysdigPolicyRequired,
        format!(
            "tenant {:?}: the rule joins no Sysdig policy: its block names no policies, and \
             {why}; Sysdig runs only the rules a policy holds",
            deploy::tenant_name(tenant)
        ),
        Some(
            "name a policy id in the block's policies, or list a policy of that type in the \
             tenant's [[tenants.setup.policies]] (opentide sync sysdig refreshes the snapshot)",
        ),
    )
    .at(&["configurations", PLATFORM, "policies"])
}

/// What a Sysdig deploy sends for a rule on one tenant
/// ([`crate::compiler::Sysdig`]).
#[derive(Debug, Clone, PartialEq)]
pub struct SysdigRule {
    /// The `/api/secure/rules` body ([`compile_body`]).
    pub body: Json,
    /// The Sysdig policy ids the block names ([`block_policies`]), which the
    /// deploy adds the rule to instead of the tenant's; `None` when it names
    /// none, and the tenant's `policies` are taken.
    pub policies: Option<Vec<i64>>,
}

/// The `/api/secure/rules` payload (`api_body`, sysdig-1.0 "Deploy: api").
pub fn api_body(compiled: &FalcoRule) -> Result<Json, CompileError> {
    let mut details = Object::new();
    details.insert("ruleType".into(), "FALCO".into());
    details.insert("append".into(), Json::Bool(compiled.tuning));
    let condition = |text: &str| {
        let mut condition = Object::new();
        condition.insert("condition".into(), text.into());
        condition.insert("components".into(), Json::Array(Vec::new()));
        Json::Object(condition)
    };
    let mut body = Object::new();
    body.insert("name".into(), compiled.name.clone().into());
    if compiled.tuning {
        if let Some(text) = &compiled.condition {
            details.insert("condition".into(), condition(text));
        }
        if !compiled.exceptions.is_empty() {
            details.insert(
                "exceptions".into(),
                Json::Array(compiled.exceptions.clone()),
            );
        }
        if let Some(version) = compiled.minimum_engine_version {
            details.insert("minimumEngineVersion".into(), Json::Int(version));
        }
        body.insert("description".into(), "".into());
        body.insert("tags".into(), Json::Array(Vec::new()));
        body.insert("details".into(), Json::Object(details));
        return Ok(Json::Object(body));
    }
    let Some(priority) = api_priority(&compiled.priority) else {
        return Err(CompileError::failed(
            DISPLAY,
            &format!(
                "unknown priority {:?} (expected EMERGENCY, ALERT, CRITICAL, ERROR, WARNING, \
                 NOTICE, INFORMATIONAL or DEBUG)",
                compiled.priority
            ),
        ));
    };
    details.insert("source".into(), compiled.source.clone().into());
    details.insert(
        "condition".into(),
        condition(compiled.condition.as_deref().unwrap_or_default()),
    );
    details.insert("output".into(), compiled.output.clone().into());
    details.insert("priority".into(), priority.into());
    if !compiled.exceptions.is_empty() {
        details.insert(
            "exceptions".into(),
            Json::Array(compiled.exceptions.clone()),
        );
    }
    if let Some(version) = compiled.minimum_engine_version {
        details.insert("minimumEngineVersion".into(), Json::Int(version));
    }
    body.insert("description".into(), compiled.desc.clone().into());
    body.insert("tags".into(), compiled.tags.clone().into());
    body.insert("details".into(), Json::Object(details));
    Ok(Json::Object(body))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_severity_has_its_falco_priority() {
        for (severity, priority) in [
            ("critical", "CRITICAL"),
            ("high", "ERROR"),
            ("medium", "WARNING"),
            ("low", "NOTICE"),
            ("informational", "INFORMATIONAL"),
        ] {
            assert_eq!(severity_priority(severity), Some(priority), "{severity}");
        }
        assert_eq!(severity_priority("severe"), None);
    }

    #[test]
    fn every_falco_priority_has_its_api_value() {
        for (priority, api) in [
            ("EMERGENCY", "emergency"),
            ("ALERT", "alert"),
            ("CRITICAL", "critical"),
            ("ERROR", "error"),
            ("WARNING", "warning"),
            ("NOTICE", "notice"),
            ("INFORMATIONAL", "info"),
            ("DEBUG", "debug"),
        ] {
            assert_eq!(api_priority(priority), Some(api), "{priority}");
        }
        assert_eq!(api_priority("PANIC"), None);
    }
}
