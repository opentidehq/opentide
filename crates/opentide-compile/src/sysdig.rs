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
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::sysdig::{SysdigException, SysdigList, SysdigMacro};

use crate::config::Tenant;
use crate::deploy;
use crate::elastic::rule_techniques;
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::request::{
    as_set, filled_or, members_at, only, text_at, text_set, texts_at, value_of, views, whole_at,
};
use crate::request::{copies, put, put_members, put_text, put_texts, put_whole};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::set;
use crate::{Context, attack, typed};
use opentide_lower::falco::{Exception, Item, Strs};
use opentide_schema::platforms::PlatformId;
use opentide_schema::tree::{Node, Value};
use vstd::prelude::*;

/// The platform's display name, in a failure's message.
pub const DISPLAY: &str = "Sysdig";

/// The platform's key under `configurations`.
const PLATFORM: &str = PlatformId::Sysdig.as_str();

/// The keys Falco reads as the file writes them ([`falco_block`]): the
/// compile reads them from the rule's node, not from the model, which reads
/// the rule's JSON and would lose a scalar's text (`1.50` would be `1.5`).
const FALCO_KEYS: [&str; 3] = ["macros", "lists", "exceptions"];

/// The priority of a rule with no `response`, or an unknown severity.
#[verus_verify]
pub const DEFAULT_PRIORITY: &str = "WARNING";

/// The event source of a block that names none.
#[verus_verify]
pub const DEFAULT_SOURCE: &str = "syscall";

/// The maturity tag of a status strategy that is neither released nor in
/// preview.
#[verus_verify]
pub const SANDBOX_TAG: &str = "maturity_sandbox";

/// `response.alert_severity` -> Falco priority.
#[verus_spec(r =>
    ensures
        match falco_priority_of(severity@) {
            Some(priority) => r matches Some(is) && is@ == priority,
            None => r is None,
        },
)]
fn severity_priority(severity: &str) -> Option<&'static str> {
    if severity == "critical" {
        Some("CRITICAL")
    } else if severity == "high" {
        Some("ERROR")
    } else if severity == "medium" {
        Some("WARNING")
    } else if severity == "low" {
        Some("NOTICE")
    } else if severity == "informational" {
        Some("INFORMATIONAL")
    } else {
        None
    }
}

/// Falco priority -> the API's `priority` value.
#[verus_spec(r =>
    ensures
        match api_priority_of(priority@) {
            Some(value) => r matches Some(is) && is@ == value,
            None => r is None,
        },
)]
fn api_priority(priority: &str) -> Option<&'static str> {
    if priority == "EMERGENCY" {
        Some("emergency")
    } else if priority == "ALERT" {
        Some("alert")
    } else if priority == "CRITICAL" {
        Some("critical")
    } else if priority == "ERROR" {
        Some("error")
    } else if priority == "WARNING" {
        Some("warning")
    } else if priority == "NOTICE" {
        Some("notice")
    } else if priority == "INFORMATIONAL" {
        Some("info")
    } else if priority == "DEBUG" {
        Some("debug")
    } else {
        None
    }
}

/// The fields written after the rule name when `output` is omitted: the
/// source's own in Sysdig's source registry (`opentide_core::sysdig`), none
/// for a source it does not run.
// unproved(library): the table is `opentide_core::sysdig`'s source registry
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == output_fields_of(source@))]
fn default_output_fields(source: &str) -> &'static str {
    opentide_core::sysdig::source(source).map_or("", |source| source.output_fields)
}

/// The Falco maturity tag of a status strategy.
#[verus_spec(r => ensures r@ == maturity_of(strategy))]
pub fn maturity_tag(strategy: StatusStrategy) -> &'static str {
    match strategy {
        StatusStrategy::Release | StatusStrategy::Universal => "maturity_stable",
        StatusStrategy::Preview => "maturity_incubating",
        _ => SANDBOX_TAG,
    }
}

/// The Falco rule a block deploys, after derivation and expansion
/// (`FalcoRule`).
#[verus_verify(external_derive)]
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
#[verus_spec(r =>
    ensures
        r@ == priority_of(
            match written {
                Some(text) => Some(text@),
                None => None,
            },
            responds,
            severity@,
        ),
)]
fn derive_priority(written: Option<&str>, responds: bool, severity: &str) -> String {
    if let Some(priority) = written {
        let value = upper_trimmed(priority);
        return if value.as_str() == "INFO" {
            "INFORMATIONAL".to_owned()
        } else {
            value
        };
    }
    if !responds {
        return DEFAULT_PRIORITY.to_owned();
    }
    match severity_priority(&lower_trimmed(severity)) {
        Some(priority) => priority.to_owned(),
        None => DEFAULT_PRIORITY.to_owned(),
    }
}

/// `text` without the blanks around it, in upper case.
// unproved(library): `str::trim` and `str::to_uppercase`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == upper_trimmed_of(text@))]
fn upper_trimmed(text: &str) -> String {
    text.trim().to_uppercase()
}

/// `text` without the blanks around it, in lower case.
// unproved(library): `str::trim` and `str::to_lowercase`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == lower_trimmed_of(text@))]
fn lower_trimmed(text: &str) -> String {
    text.trim().to_lowercase()
}

/// `text` on one line (`join_lines`).
// unproved(library): `opentide-schema`'s `join_lines`, which is not verified
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == one_line_of(text@))]
fn one_line(text: &str) -> String {
    join_lines(text)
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
    let facts = facts_of(cx, rule, config, strategy, tenant_tags)?;
    Ok(falco_rule(config, &facts))
}

/// What the request says that the block, as the model reads it, does not: the
/// rule's own values, the tenant's, and the block's `macros`, `lists` and
/// `exceptions`, which are read from the rule's node and expanded.
#[verus_verify]
struct Facts<'a> {
    uuid: &'a str,
    /// The rule's name, which a block with no `name` takes.
    rule_name: &'a str,
    /// The rule's description on one line.
    description: String,
    /// Whether the rule has a `response`.
    responds: bool,
    /// Its `response.alert_severity`.
    severity: &'a str,
    /// The block's condition on one line, its macros and lists written in.
    condition: Option<String>,
    /// The block's exceptions as Sysdig takes them, then those of the
    /// exclusions that apply on the tenant.
    exceptions: Vec<Json>,
    /// The rule's technique and tactic tags.
    attack: Vec<String>,
    strategy: StatusStrategy,
    tenant_tags: &'a [String],
}

/// The [`Facts`] of `rule`, the exceptions without the exclusions'.
// unproved(vendor): which names Falco expands, and how, is Falco's loader's;
// the corpus and `tests/sysdig.rs` hold it
fn facts_of<'a>(
    cx: &Context<'_>,
    rule: &'a Rule,
    config: &SysdigConfig,
    strategy: StatusStrategy,
    tenant_tags: &'a [String],
) -> Result<Facts<'a>, CompileError> {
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
    Ok(Facts {
        uuid: &rule.uuid,
        rule_name: &rule.name,
        description: rule
            .description()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
        responds: rule.response().is_some(),
        severity: rule.alert_severity(),
        condition,
        exceptions,
        attack: attack_tags(cx, &rule_techniques(cx, rule)),
        strategy,
        tenant_tags,
    })
}

/// The Falco rule of `block`.
///
/// The block is taken apart field by field, so a field the model gains does not
/// compile until this says what becomes of it.
#[verus_spec(r => ensures derives(r, *block, *facts))]
fn falco_rule(block: &SysdigConfig, facts: &Facts<'_>) -> FalcoRule {
    let SysdigConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // A Sysdig rule has no field that credits people.
        contributors: _,
        name: block_name,
        // In `facts`: the strategy, the exclusions' exceptions, the condition
        // with the macros and lists written in, and the exceptions.
        status: _,
        exclusions: _,
        condition: _,
        macros: _,
        lists: _,
        exceptions: _,
        // Not in the rule: the deploy adds the rule to these policies
        // ([`SysdigRule::policies`]).
        policies: _,
        append_to_rule,
        source,
        output,
        priority,
        tags,
        minimum_engine_version,
    } = block;
    let exceptions = copies(&facts.exceptions);
    let condition = facts.condition.clone();
    if let Some(tuned) = set(append_to_rule.as_ref()) {
        // A tuning appends to the tuned rule: the model refuses `name`,
        // `output`, `priority` and `source` beside `append_to_rule`
        // (`sysdig_tuning_keys`), and its tags stay the tuned rule's.
        return FalcoRule {
            uuid: facts.uuid.to_owned(),
            name: tuned.to_owned(),
            tuning: true,
            condition,
            exceptions,
            desc: String::new(),
            output: String::new(),
            priority: DEFAULT_PRIORITY.to_owned(),
            source: DEFAULT_SOURCE.to_owned(),
            tags: Vec::new(),
            minimum_engine_version: *minimum_engine_version,
        };
    }
    let name = match set(Some(block_name)) {
        Some(name) => name,
        None => facts.rule_name,
    }
    .to_owned();
    let source = match set(source.as_ref()) {
        Some(source) => source,
        None => DEFAULT_SOURCE,
    }
    .to_owned();
    let output = match set(output.as_ref()) {
        Some(output) => one_line(output),
        None => {
            let mut output = name.as_str().to_owned();
            output.push_str(default_output_fields(&source));
            output
        }
    };
    // The marker is last, so no block or tenant tag can move it; it is
    // written even when the block sets `tags` (sysdig-1.1, Tags).
    let marker = marker_tag(facts.uuid);
    let mut unique: Vec<String> = Vec::new();
    proof! { assert(views(unique@) =~= once(but(Seq::empty(), marker@))); }
    proof_decl! { let ghost mut done: Seq<Seq<char>> = Seq::empty(); }
    if let Some(tags) = tags {
        proof_with! { Ghost(done) }
        add_once(&mut unique, tags, &marker);
        proof! { done = done + views(tags@); }
    }
    proof! { assert(done =~= listed(*tags)); }
    proof_with! { Ghost(done) }
    add_once(&mut unique, &facts.attack, &marker);
    proof! { done = done + views(facts.attack@); }
    let maturity = vec![maturity_tag(facts.strategy).to_owned()];
    proof! { assert(views(maturity@) =~= seq![maturity_of(facts.strategy)]); }
    proof_with! { Ghost(done) }
    add_once(&mut unique, &maturity, &marker);
    proof! { done = done + views(maturity@); }
    proof_with! { Ghost(done) }
    add_once(&mut unique, facts.tenant_tags, &marker);
    proof! { done = done + views(facts.tenant_tags@); }
    proof_decl! { let ghost held = unique@; }
    unique.push(marker);
    proof! { assert(views(unique@) =~= views(held).push(marker_of(facts.uuid@))); }
    FalcoRule {
        uuid: facts.uuid.to_owned(),
        name,
        tuning: false,
        condition,
        exceptions,
        desc: facts.description.as_str().to_owned(),
        output,
        priority: derive_priority(set(priority.as_ref()), facts.responds, facts.severity),
        source,
        tags: unique,
        minimum_engine_version: *minimum_engine_version,
    }
}

/// Each of `tags` added to `unique`, but `marker` and any it holds already.
#[verus_spec(
    with Ghost(done): Ghost<Seq<Seq<char>>>
    requires
        views(old(unique)@) == once(but(done, marker@)),
    ensures
        views(final(unique)@) == once(but(done + views(tags@), marker@)),
)]
fn add_once(unique: &mut Vec<String>, tags: &[String], marker: &str) {
    let mut at = 0;
    proof! { assert(done + views(tags@).take(0) =~= done); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= tags@.len(),
            views(unique@) == once(but(done + views(tags@).take(at as int), marker@)),
        decreases tags@.len() - at,
    ))]
    while at < tags.len() {
        let tag = tags[at].as_str();
        proof! {
            let next = done + views(tags@).take(at + 1);
            assert(next.drop_last() =~= done + views(tags@).take(at as int));
            assert(next.last() == tag@);
            lemma_once_next(next, marker@);
        }
        if tag != marker && !holds(unique, tag) {
            proof_decl! { let ghost held = unique@; }
            unique.push(tag.to_owned());
            proof! { assert(views(unique@) =~= views(held).push(tag@)); }
        }
        at += 1;
    }
    proof! { assert(views(tags@).take(at as int) =~= views(tags@)); }
}

/// Whether `list` holds `text`.
#[verus_spec(r => ensures r == views(list@).contains(text@))]
fn holds(list: &[String], text: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= list@.len(),
            forall|i: int| 0 <= i < at ==> #[trigger] list@[i]@ != text@,
        decreases list@.len() - at,
    ))]
    while at < list.len() {
        if list[at].as_str() == text {
            proof! { assert(views(list@)[at as int] == text@); }
            return true;
        }
        at += 1;
    }
    false
}

/// The prefix of the marker tag a rule carries (`opentide_uuid:<uuid>`).
#[verus_verify]
pub const MARKER_PREFIX: &str = "opentide_uuid:";

/// The marker tag of the rule *uuid*: `opentide_uuid:` and the lowercase
/// canonical uuid (sysdig-1.1, Pull-request staging). A tuning carries none.
#[verus_spec(r => ensures r@ == marker_of(uuid@))]
pub fn marker_tag(uuid: &str) -> String {
    proof! { reveal_strlit("opentide_uuid:"); }
    let mut tag = MARKER_PREFIX.to_owned();
    tag.push_str(&ascii_lowered(uuid));
    tag
}

/// `text` with its ASCII letters in lower case.
// unproved(library): `str::to_ascii_lowercase`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == ascii_lower_of(text@))]
fn ascii_lowered(text: &str) -> String {
    text.to_ascii_lowercase()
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
    let mut facts = facts_of(cx, rule, config, strategy, &tags)?;
    let name = tenant.map(deploy::tenant_name).unwrap_or_default();
    facts.exceptions.extend(exclusions(cx, rule, name)?);
    request(config, &facts)
}

/// The request of `block`: each value the block sets is under the key Sysdig
/// reads ([`requests`]), or the rule is refused.
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => body matches Json::Object(body) && requests(body@, *block, *facts),
            Err(_) => !takes(*block, *facts),
        },
)]
fn request(block: &SysdigConfig, facts: &Facts<'_>) -> Result<Json, CompileError> {
    api_body(&falco_rule(block, facts))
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
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => body matches Json::Object(body) && sends(body@, *compiled),
            Err(_) => !compiled.tuning && api_priority_of(compiled.priority@) is None,
        },
)]
pub fn api_body(compiled: &FalcoRule) -> Result<Json, CompileError> {
    let FalcoRule {
        // Sent as the marker tag, in `tags`.
        uuid: _,
        name,
        tuning,
        condition,
        exceptions,
        desc,
        output,
        priority,
        source,
        tags,
        minimum_engine_version,
    } = compiled;
    // Which keys differ.
    proof! {
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("tags");
        reveal_strlit("details");
        reveal_strlit("ruleType");
        reveal_strlit("append");
        reveal_strlit("condition");
        reveal_strlit("source");
        reveal_strlit("output");
        reveal_strlit("priority");
        reveal_strlit("exceptions");
        reveal_strlit("minimumEngineVersion");
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    let mut details = Object::new();
    put_text(&mut details, "ruleType", "FALCO");
    put(&mut details, "append", Json::Bool(*tuning));
    let mut body = Object::new();
    put_text(&mut body, "name", name);
    if *tuning {
        if let Some(text) = condition {
            put_members(&mut details, "condition", condition_of(text));
        }
        put_additions(&mut details, exceptions, *minimum_engine_version);
        put_text(&mut body, "description", "");
        let none: Vec<String> = Vec::new();
        put_texts(&mut body, "tags", &none);
        proof! { assert(views(none@) =~= Seq::<Seq<char>>::empty()); }
        put_members(&mut body, "details", details);
        return Ok(Json::Object(body));
    }
    let Some(priority) = api_priority(priority) else {
        return Err(unknown_priority(&compiled.priority));
    };
    let text = match condition {
        Some(text) => text.as_str(),
        None => "",
    };
    put_text(&mut details, "source", source);
    put_members(&mut details, "condition", condition_of(text));
    put_text(&mut details, "output", output);
    put_text(&mut details, "priority", priority);
    put_additions(&mut details, exceptions, *minimum_engine_version);
    put_text(&mut body, "description", desc);
    put_texts(&mut body, "tags", tags);
    put_members(&mut body, "details", details);
    Ok(Json::Object(body))
}

/// A condition as the API takes it.
#[verus_spec(r => ensures conditions(r@, text@))]
fn condition_of(text: &str) -> Object {
    proof! {
        reveal_strlit("condition");
        reveal_strlit("components");
    }
    let mut condition = Object::new();
    put_text(&mut condition, "condition", text);
    put(&mut condition, "components", Json::Array(Vec::new()));
    condition
}

/// The exceptions and the engine version, each sent only when there is one.
#[verus_spec(
    requires
        value_of(old(details)@, "exceptions"@) is None,
        value_of(old(details)@, "minimumEngineVersion"@) is None,
    ensures
        adds(old(details)@, final(details)@, exceptions@, minimum_engine_version),
)]
fn put_additions(details: &mut Object, exceptions: &[Json], minimum_engine_version: Option<i64>) {
    proof! {
        reveal_strlit("exceptions");
        reveal_strlit("minimumEngineVersion");
    }
    if !exceptions.is_empty() {
        put(details, "exceptions", Json::Array(copies(exceptions)));
    }
    if let Some(version) = minimum_engine_version {
        put_whole(details, "minimumEngineVersion", version);
    }
}

/// `compile_failed` for a priority Sysdig has no value for.
// unproved(no-promise): the wording of a refusal
#[verus_verify(external_body)]
fn unknown_priority(priority: &str) -> CompileError {
    CompileError::failed(
        DISPLAY,
        &format!(
            "unknown priority {priority:?} (expected EMERGENCY, ALERT, CRITICAL, ERROR, WARNING, \
             NOTICE, INFORMATIONAL or DEBUG)"
        ),
    )
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSysdigConfig(SysdigConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSysdigException(SysdigException);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSysdigMacro(SysdigMacro);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSysdigList(SysdigList);

/// What `str::trim` and `str::to_uppercase` make of `text`.
pub uninterp spec fn upper_trimmed_of(text: Seq<char>) -> Seq<char>;

/// What `str::trim` and `str::to_lowercase` make of `text`.
pub uninterp spec fn lower_trimmed_of(text: Seq<char>) -> Seq<char>;

/// What `str::to_ascii_lowercase` makes of `text`.
pub uninterp spec fn ascii_lower_of(text: Seq<char>) -> Seq<char>;

/// `text` on one line.
pub uninterp spec fn one_line_of(text: Seq<char>) -> Seq<char>;

/// The output fields Sysdig's source registry has for `source`.
pub uninterp spec fn output_fields_of(source: Seq<char>) -> Seq<char>;

/// The Falco priority of an opentide severity.
pub open spec fn falco_priority_of(severity: Seq<char>) -> Option<Seq<char>> {
    if severity == "critical"@ {
        Some("CRITICAL"@)
    } else if severity == "high"@ {
        Some("ERROR"@)
    } else if severity == "medium"@ {
        Some("WARNING"@)
    } else if severity == "low"@ {
        Some("NOTICE"@)
    } else if severity == "informational"@ {
        Some("INFORMATIONAL"@)
    } else {
        None
    }
}

/// The API's `priority` of a Falco priority.
pub open spec fn api_priority_of(priority: Seq<char>) -> Option<Seq<char>> {
    if priority == "EMERGENCY"@ {
        Some("emergency"@)
    } else if priority == "ALERT"@ {
        Some("alert"@)
    } else if priority == "CRITICAL"@ {
        Some("critical"@)
    } else if priority == "ERROR"@ {
        Some("error"@)
    } else if priority == "WARNING"@ {
        Some("warning"@)
    } else if priority == "NOTICE"@ {
        Some("notice"@)
    } else if priority == "INFORMATIONAL"@ {
        Some("info"@)
    } else if priority == "DEBUG"@ {
        Some("debug"@)
    } else {
        None
    }
}

/// The maturity tag of a strategy.
pub open spec fn maturity_of(strategy: StatusStrategy) -> Seq<char> {
    match strategy {
        StatusStrategy::Release | StatusStrategy::Universal => "maturity_stable"@,
        StatusStrategy::Preview => "maturity_incubating"@,
        _ => "maturity_sandbox"@,
    }
}

/// The marker tag of the rule `uuid`.
pub open spec fn marker_of(uuid: Seq<char>) -> Seq<char> {
    "opentide_uuid:"@ + ascii_lower_of(uuid)
}

/// The priority of a rule: the block's, else its severity's, else `WARNING`.
pub open spec fn priority_of(
    written: Option<Seq<char>>,
    responds: bool,
    severity: Seq<char>,
) -> Seq<char> {
    match written {
        Some(text) => if upper_trimmed_of(text) == "INFO"@ {
            "INFORMATIONAL"@
        } else {
            upper_trimmed_of(text)
        },
        None => if !responds {
            "WARNING"@
        } else {
            match falco_priority_of(lower_trimmed_of(severity)) {
                Some(priority) => priority,
                None => "WARNING"@,
            }
        },
    }
}

/// The tags the block writes.
pub open spec fn listed(tags: Option<Vec<String>>) -> Seq<Seq<char>> {
    match tags {
        Some(tags) => views(tags@),
        None => Seq::empty(),
    }
}

/// `tags` without `marker`.
pub open spec fn but(tags: Seq<Seq<char>>, marker: Seq<char>) -> Seq<Seq<char>>
    decreases tags.len(),
{
    if tags.len() == 0 {
        Seq::empty()
    } else if tags.last() == marker {
        but(tags.drop_last(), marker)
    } else {
        but(tags.drop_last(), marker).push(tags.last())
    }
}

/// `tags`, each once, where it first stands.
pub open spec fn once(tags: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases tags.len(),
{
    if tags.len() == 0 {
        Seq::empty()
    } else {
        let before = once(tags.drop_last());
        if before.contains(tags.last()) {
            before
        } else {
            before.push(tags.last())
        }
    }
}

/// What one more tag does to [`once`] of [`but`].
proof fn lemma_once_next(tags: Seq<Seq<char>>, marker: Seq<char>)
    requires
        tags.len() > 0,
    ensures
        ({
            let before = once(but(tags.drop_last(), marker));
            once(but(tags, marker)) == if tags.last() == marker || before.contains(tags.last()) {
                before
            } else {
                before.push(tags.last())
            }
        }),
{
    if tags.last() != marker {
        let kept = but(tags.drop_last(), marker);
        assert(kept.push(tags.last()).drop_last() =~= kept);
    }
}

/// The name of the rule a block tunes, or of the rule it is.
spec fn name_of(block: SysdigConfig, facts: Facts<'_>) -> Seq<char> {
    match text_set(block.append_to_rule) {
        Some(tuned) => tuned,
        None => filled_or(Some(block.name), facts.rule_name@),
    }
}

/// The event source of a new rule.
pub open spec fn source_of(block: SysdigConfig) -> Seq<char> {
    filled_or(block.source, "syscall"@)
}

/// The output template of a new rule.
spec fn output_of(block: SysdigConfig, facts: Facts<'_>) -> Seq<char> {
    match text_set(block.output) {
        Some(output) => one_line_of(output),
        None => name_of(block, facts) + output_fields_of(source_of(block)),
    }
}

/// The tags of a new rule: the block's, the ATT&CK ones, the maturity's and
/// the tenant's, each once, and the marker last.
spec fn tags_of(block: SysdigConfig, facts: Facts<'_>) -> Seq<Seq<char>> {
    let marker = marker_of(facts.uuid@);
    once(
        but(
            listed(block.tags) + views(facts.attack@) + seq![maturity_of(facts.strategy)] + views(
                facts.tenant_tags@,
            ),
            marker,
        ),
    ).push(marker)
}

/// `rule` is the Falco rule of `block`.
spec fn derives(rule: FalcoRule, block: SysdigConfig, facts: Facts<'_>) -> bool {
    let tuning = text_set(block.append_to_rule) is Some;
    &&& rule.uuid@ == facts.uuid@
    &&& rule.tuning == tuning
    &&& rule.name@ == name_of(block, facts)
    &&& as_set(rule.condition) == as_set(facts.condition)
    &&& rule.exceptions@ == facts.exceptions@
    &&& rule.minimum_engine_version == block.minimum_engine_version
    &&& !tuning ==> {
        &&& rule.desc@ == facts.description@
        &&& rule.source@ == source_of(block)
        &&& rule.output@ == output_of(block, facts)
        &&& rule.priority@ == priority_of(text_set(block.priority), facts.responds, facts.severity@)
        &&& views(rule.tags@) == tags_of(block, facts)
    }
}

/// `condition` is `text` as the API takes a condition.
pub open spec fn conditions(condition: Seq<(String, Json)>, text: Seq<char>) -> bool {
    &&& text_at(condition, "condition"@) == Some(text)
    &&& value_of(condition, "components"@) matches Some(Json::Array(components))
        && components@.len() == 0
    &&& only(condition, set!["condition"@, "components"@])
}

/// `after` is `before` with the exceptions and the engine version, each only
/// when there is one.
pub open spec fn adds(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    exceptions: Seq<Json>,
    minimum_engine_version: Option<i64>,
) -> bool {
    &&& value_of(after, "exceptions"@) is Some == (exceptions.len() > 0)
    &&& exceptions.len() > 0 ==> (value_of(after, "exceptions"@) matches Some(Json::Array(sent))
        && sent@ == exceptions)
    &&& value_of(after, "minimumEngineVersion"@) is Some == minimum_engine_version is Some
    &&& minimum_engine_version matches Some(version) ==> whole_at(after, "minimumEngineVersion"@)
        == Some(version as int)
    &&& forall|key: Seq<char>|
        key != "exceptions"@ && key != "minimumEngineVersion"@ ==> #[trigger] value_of(after, key)
            == value_of(before, key)
}

/// `body` is the request of `rule`.
pub open spec fn sends(body: Seq<(String, Json)>, rule: FalcoRule) -> bool {
    &&& text_at(body, "name"@) == Some(rule.name@)
    &&& text_at(body, "description"@) == Some(
        if rule.tuning {
            Seq::empty()
        } else {
            rule.desc@
        },
    )
    &&& texts_at(body, "tags"@) == Some(
        if rule.tuning {
            Seq::empty()
        } else {
            views(rule.tags@)
        },
    )
    &&& members_at(body, "details"@) matches Some(details) && details_of(
        details,
        rule.tuning,
        as_set(rule.condition),
        rule.source@,
        rule.output@,
        rule.priority@,
        rule.exceptions@,
        rule.minimum_engine_version,
    )
    &&& only(body, set!["name"@, "description"@, "tags"@, "details"@])
}

/// `details` is the `details` of a request.
pub open spec fn details_of(
    details: Seq<(String, Json)>,
    tuning: bool,
    condition: Option<Seq<char>>,
    source: Seq<char>,
    output: Seq<char>,
    priority: Seq<char>,
    exceptions: Seq<Json>,
    minimum_engine_version: Option<i64>,
) -> bool {
    &&& text_at(details, "ruleType"@) == Some("FALCO"@)
    &&& value_of(details, "append"@) == Some(Json::Bool(tuning))
    &&& value_of(details, "condition"@) is Some == (!tuning || condition is Some)
    &&& value_of(details, "condition"@) is Some ==> (members_at(details, "condition"@) matches Some(
        sent,
    ) && conditions(
        sent,
        match condition {
            Some(text) => text,
            None => Seq::empty(),
        },
    ))
    &&& value_of(details, "source"@) is Some == !tuning
    &&& value_of(details, "output"@) is Some == !tuning
    &&& value_of(details, "priority"@) is Some == !tuning
    &&& !tuning ==> {
        &&& text_at(details, "source"@) == Some(source)
        &&& text_at(details, "output"@) == Some(output)
        &&& api_priority_of(priority) is Some
        &&& text_at(details, "priority"@) == api_priority_of(priority)
    }
    &&& value_of(details, "exceptions"@) is Some == (exceptions.len() > 0)
    &&& exceptions.len() > 0 ==> (value_of(details, "exceptions"@) matches Some(Json::Array(sent))
        && sent@ == exceptions)
    &&& value_of(details, "minimumEngineVersion"@) is Some == minimum_engine_version is Some
    &&& minimum_engine_version matches Some(version) ==> whole_at(details, "minimumEngineVersion"@)
        == Some(version as int)
    &&& only(
        details,
        set![
            "ruleType"@,
            "append"@,
            "condition"@,
            "source"@,
            "output"@,
            "priority"@,
            "exceptions"@,
            "minimumEngineVersion"@,
        ],
    )
}

/// Sysdig takes the rule: a tuning, or a priority it has.
spec fn takes(block: SysdigConfig, facts: Facts<'_>) -> bool {
    text_set(block.append_to_rule) is Some || api_priority_of(
        priority_of(text_set(block.priority), facts.responds, facts.severity@),
    ) is Some
}

/// `body` is the request of `block`: each value under its key, and nothing else.
spec fn requests(body: Seq<(String, Json)>, block: SysdigConfig, facts: Facts<'_>) -> bool {
    let tuning = text_set(block.append_to_rule) is Some;
    &&& takes(block, facts)
    &&& text_at(body, "name"@) == Some(name_of(block, facts))
    &&& text_at(body, "description"@) == Some(
        if tuning {
            Seq::empty()
        } else {
            facts.description@
        },
    )
    &&& texts_at(body, "tags"@) == Some(
        if tuning {
            Seq::empty()
        } else {
            tags_of(block, facts)
        },
    )
    &&& members_at(body, "details"@) matches Some(details) && details_of(
        details,
        tuning,
        as_set(facts.condition),
        source_of(block),
        output_of(block, facts),
        priority_of(text_set(block.priority), facts.responds, facts.severity@),
        facts.exceptions@,
        block.minimum_engine_version,
    )
    &&& only(body, set!["name"@, "description"@, "tags"@, "details"@])
}

} // verus!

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
