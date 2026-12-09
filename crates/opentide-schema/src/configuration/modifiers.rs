//! A platform file's `[[modifiers]]`: read once, checked against the
//! platform block's model, and applied to a block as typed edits.
//!
//! A modifier is a guard (`conditions`) and a set of edits, each an
//! operation on one path of the platform block:
//!
//! ```toml
//! [[modifiers]]
//! name = "staging"
//! conditions = { status = ["STAGING"] }
//! [modifiers.set]
//! alert.severity = "Informational"
//! [modifiers.prefix]
//! alert.title = "Staging "
//! [modifiers.unset]
//! template = true
//! ```
//!
//! The operation is the table, never something read out of a value: a
//! string is written as it is, whatever it holds (`::`, `NONE`). The path is
//! TOML's own nesting, resolved against the block's model: through a struct
//! by its fields, through a map (Splunk's `advanced`) by one key, and ending
//! at anything else, whose value is written whole.
//!
//! [`read`] is the one reader: `opentide validate`, the language server and
//! the deploy (`opentide-compile`'s configuration) report the same faults
//! from it. [`apply`] is the edit, a total function of the block and the
//! edits.

use std::sync::OnceLock;

use opentide_core::json::{Json, Object};
use schemars::JsonSchema;
use serde_json::Value;

use super::{Finding, Severity};
use crate::generate::schema::model_schema;
use crate::objects::platform::{
    BitdefenderConfig, CarbonBlackConfig, CrowdstrikeConfig, DatadogConfig, ElasticConfig,
    ExabeamConfig, GoogleSecopsConfig, GraylogConfig, HarfangLabConfig, MicrosoftDefenderConfig,
    SentinelConfig, SentinelOneConfig, SplunkConfig, SysdigConfig,
};
use crate::platforms::PlatformId;

/// The codes of the findings [`read`] returns.
pub mod codes {
    /// A `modifications` table: the syntax opentide no longer reads.
    pub const MODIFIER_LEGACY_SYNTAX: &str = "modifier_legacy_syntax";
    /// Any other modifier that cannot apply as written.
    pub const MODIFIER_INVALID: &str = "modifier_invalid";
}

/// The top-level fields of a platform block that route and gate a rule: a
/// modifier is chosen by them, so it never edits them.
pub const PROTECTED_FIELDS: [&str; 5] = ["status", "enabled", "flags", "tenants", "schema"];

/// The operation tables of a modifier, in the order their edits are listed.
pub const OPERATIONS: [&str; 5] = ["set", "fill", "prefix", "suffix", "unset"];

/// What an edit does at its path.
#[derive(Debug, Clone, PartialEq)]
pub enum Op {
    /// The value replaces the field.
    Set(Json),
    /// The value is written only where the block leaves the field unset
    /// (absent or `null`).
    Fill(Json),
    /// The field is removed.
    Unset,
    /// The text is written before the field's string (an unset field reads
    /// as empty).
    Prefix(String),
    /// The text is written after the field's string (an unset field reads
    /// as empty).
    Suffix(String),
}

/// One operation on one path of a platform block.
#[derive(Debug, Clone, PartialEq)]
pub struct Edit {
    /// The keys from the block's root to the field: never empty.
    pub path: Vec<String>,
    /// What the edit does there.
    pub op: Op,
}

/// When a modifier applies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Guard {
    /// `default = true`: every rule.
    Always,
    /// Every condition set holds; at least one is set, and none is empty.
    When {
        /// The block's `status` is one of these.
        status: Option<Vec<String>>,
        /// The tenant is one of these.
        tenants: Option<Vec<String>>,
        /// The block's `flags` share one of these.
        flags: Option<Vec<String>>,
    },
}

impl Guard {
    /// Whether a rule whose block has `status` and `flags`, sent to
    /// `tenant`, meets the guard.
    pub fn holds(&self, status: &str, tenant: &str, flags: &[String]) -> bool {
        match self {
            Guard::Always => true,
            Guard::When {
                status: statuses,
                tenants,
                flags: wanted,
            } => {
                statuses
                    .as_ref()
                    .is_none_or(|statuses| statuses.iter().any(|item| item == status))
                    && tenants
                        .as_ref()
                        .is_none_or(|tenants| tenants.iter().any(|item| item == tenant))
                    && wanted
                        .as_ref()
                        .is_none_or(|wanted| flags.iter().any(|flag| wanted.contains(flag)))
            }
        }
    }

    /// Whether the guard can hold for `tenant` at all, whatever the rule.
    pub fn admits_tenant(&self, tenant: &str) -> bool {
        match self {
            Guard::Always | Guard::When { tenants: None, .. } => true,
            Guard::When {
                tenants: Some(tenants),
                ..
            } => tenants.iter().any(|item| item == tenant),
        }
    }
}

/// One `[[modifiers]]` entry, checked.
#[derive(Debug, Clone, PartialEq)]
pub struct Modifier {
    /// `name`, when set.
    pub name: Option<String>,
    /// `conditions`.
    pub guard: Guard,
    /// The edits, by operation ([`OPERATIONS`]) then in file order. Their
    /// paths are disjoint: none is another's prefix.
    pub edits: Vec<Edit>,
}

/// What a modifier is checked against besides its block's model.
#[derive(Debug, Clone, Copy, Default)]
pub struct Scope<'a> {
    /// The built-in platform, or `None` for a plugin's, which has no model
    /// here: its paths are not resolved, only their shape is checked.
    pub platform: Option<PlatformId>,
    /// The `deployment.toml` statuses a `status` condition must name;
    /// `None` when they are not known.
    pub statuses: Option<&'a [String]>,
    /// The file's `[[tenants]]` names a `tenants` condition must name;
    /// `None` when they are not known.
    pub tenants: Option<&'a [String]>,
}

/// The file's `modifiers` value read as modifiers, with a finding for every
/// fault. A modifier with an error is left out: the caller that deploys
/// refuses the file on the first error, so none is applied half-read.
///
/// Each finding's `field_path` starts at the file's root
/// (`["modifiers", "0", "set", "alert", "title"]`), and its context names the
/// modifier (`modifier`) when it has a name.
pub fn read(modifiers: &Json, scope: Scope<'_>) -> (Vec<Modifier>, Vec<Finding>) {
    let mut out = Vec::new();
    let mut findings = Vec::new();
    let Json::Array(items) = modifiers else {
        findings.push(invalid(
            vec!["modifiers".to_owned()],
            "`modifiers` must be an array of tables (`[[modifiers]]`).".to_owned(),
        ));
        return (out, findings);
    };
    for (index, item) in items.iter().enumerate() {
        let mut reader = Reader {
            scope,
            at: vec!["modifiers".to_owned(), index.to_string()],
            findings: Vec::new(),
        };
        let modifier = reader.modifier(item);
        let name = item.get("name").and_then(Json::as_str);
        let failed = reader
            .findings
            .iter()
            .any(|f| f.severity == Severity::Error);
        findings.extend(reader.findings.into_iter().map(|finding| match name {
            Some(name) => finding.with("modifier", name),
            None => finding,
        }));
        if let (Some(modifier), false) = (modifier, failed) {
            out.push(modifier);
        }
    }
    (out, findings)
}

/// `block` with `edits` applied, in order.
///
/// Total: a path through a value that is not a table makes that value a
/// table (the block's model has a table there, so the block was not valid
/// before); a prefix or suffix on a value that is not a string, which the
/// model refuses on any block [`read`] accepted the edit for, leaves it as
/// it is and is returned, so the caller reports it rather than send a value
/// no one wrote.
pub fn apply(block: &mut Object, edits: &[Edit]) -> Vec<Vec<String>> {
    let mut refused = Vec::new();
    for edit in edits {
        let Some((last, parents)) = edit.path.split_last() else {
            continue;
        };
        if matches!(edit.op, Op::Unset) {
            if let Some(parent) = existing_parent(block, parents) {
                parent.shift_remove(last);
            }
            continue;
        }
        let applied = with_parent(block, parents, |parent| match &edit.op {
            Op::Set(value) => {
                parent.insert(last.clone(), value.clone());
                true
            }
            Op::Fill(value) => {
                if parent.get(last).is_none_or(Json::is_null) {
                    parent.insert(last.clone(), value.clone());
                }
                true
            }
            Op::Prefix(text) | Op::Suffix(text) => {
                let current = match parent.get(last) {
                    None | Some(Json::Null) => "",
                    Some(Json::Str(current)) => current.as_str(),
                    Some(_) => return false,
                };
                let joined = if matches!(edit.op, Op::Prefix(_)) {
                    format!("{text}{current}")
                } else {
                    format!("{current}{text}")
                };
                parent.insert(last.clone(), Json::Str(joined));
                true
            }
            Op::Unset => true,
        });
        if !applied {
            refused.push(edit.path.clone());
        }
    }
    refused
}

/// The table at `path` under `block`, when every key on the way holds one.
fn existing_parent<'b>(block: &'b mut Object, path: &[String]) -> Option<&'b mut Object> {
    let mut current = block;
    for key in path {
        current = current.get_mut(key)?.as_object_mut()?;
    }
    Some(current)
}

/// `write` run on the table at `path` under `table`, each missing or
/// non-table value on the way replaced by an empty table.
fn with_parent<R>(table: &mut Object, path: &[String], write: impl FnOnce(&mut Object) -> R) -> R {
    let Some((key, rest)) = path.split_first() else {
        return write(table);
    };
    let slot = table.entry(key.clone()).or_insert(Json::Null);
    if let Json::Object(inner) = slot {
        return with_parent(inner, rest, write);
    }
    let mut inner = Object::new();
    let out = with_parent(&mut inner, rest, write);
    *slot = Json::Object(inner);
    out
}

/// A modifier fault, as an error finding.
fn invalid(field_path: Vec<String>, message: String) -> Finding {
    Finding::new(
        codes::MODIFIER_INVALID,
        Severity::Error,
        field_path,
        message,
        None,
    )
}

/// The path written as TOML keys, for a message (`alert.title`,
/// `advanced."dispatch.latest_time"`).
pub fn display_path(path: &[String]) -> String {
    path.iter()
        .map(|key| {
            if !key.is_empty()
                && key
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_' || ch == '-')
            {
                key.clone()
            } else {
                format!("{key:?}")
            }
        })
        .collect::<Vec<_>>()
        .join(".")
}

struct Reader<'a> {
    scope: Scope<'a>,
    /// The modifier's own path in the file.
    at: Vec<String>,
    findings: Vec<Finding>,
}

impl Reader<'_> {
    fn path(&self, keys: &[&str]) -> Vec<String> {
        let mut path = self.at.clone();
        path.extend(keys.iter().map(|key| (*key).to_owned()));
        path
    }

    fn error(&mut self, field_path: Vec<String>, message: String) {
        self.findings.push(invalid(field_path, message));
    }

    fn modifier(&mut self, item: &Json) -> Option<Modifier> {
        let Json::Object(table) = item else {
            self.error(self.at.clone(), "A modifier must be a table.".to_owned());
            return None;
        };
        if table.contains_key("modifications") {
            self.findings.push(Finding::new(
                codes::MODIFIER_LEGACY_SYNTAX,
                Severity::Error,
                self.path(&["modifications"]),
                "`modifications` is no longer read, and nothing in it is applied. Write each \
                 value under `[modifiers.set]` as it should be sent; a `prefix::` value's text \
                 under `[modifiers.prefix]`, a `suffix::` value's under `[modifiers.suffix]`; \
                 and a `NONE` or `NULL` value as `<key> = true` under `[modifiers.unset]`. On \
                 Splunk, a `savedsearches.conf` key goes under `advanced` \
                 (`advanced.\"dispatch.latest_time\"`), and `allowed_actions` is \
                 `actions.allowed`."
                    .to_owned(),
                None,
            ));
        }
        for key in table.keys() {
            let known = ["name", "description", "conditions", "modifications"]
                .contains(&key.as_str())
                || OPERATIONS.contains(&key.as_str());
            if !known {
                self.error(
                    self.path(&[key]),
                    format!(
                        "A modifier has no `{key}`: it takes `name`, `description`, \
                         `conditions` and the tables `set`, `fill`, `prefix`, `suffix` and \
                         `unset`."
                    ),
                );
            }
        }
        for key in ["name", "description"] {
            if table.get(key).is_some_and(|value| value.as_str().is_none()) {
                self.error(self.path(&[key]), format!("`{key}` must be a string."));
            }
        }
        let guard = self.guard(table.get("conditions"));
        let shape = self.scope.platform.map(Shape::of);
        let mut edits = Vec::new();
        for operation in OPERATIONS {
            let Some(value) = table.get(operation) else {
                continue;
            };
            let Json::Object(entries) = value else {
                self.error(
                    self.path(&[operation]),
                    format!("`{operation}` must be a table of the block's fields."),
                );
                continue;
            };
            let mut keys = Vec::new();
            let node = shape.map(Shape::root);
            self.edits(operation, entries, &mut keys, node, shape, &mut edits);
        }
        let operations = OPERATIONS
            .iter()
            .any(|operation| table.contains_key(*operation));
        if !operations && !table.contains_key("modifications") {
            self.error(
                self.at.clone(),
                "The modifier changes nothing: give it a `set`, `fill`, `prefix`, `suffix` or \
                 `unset` table."
                    .to_owned(),
            );
        }
        self.overlaps(&edits);
        Some(Modifier {
            name: table.get("name").and_then(Json::as_str).map(str::to_owned),
            guard: guard?,
            edits,
        })
    }

    fn guard(&mut self, conditions: Option<&Json>) -> Option<Guard> {
        let Some(conditions) = conditions else {
            self.error(
                self.at.clone(),
                "A modifier needs `conditions`: `status`, `tenants` or `flags`, or \
                 `default = true` for every rule."
                    .to_owned(),
            );
            return None;
        };
        let Json::Object(conditions) = conditions else {
            self.error(
                self.path(&["conditions"]),
                "`conditions` must be a table.".to_owned(),
            );
            return None;
        };
        let mut ok = true;
        for key in conditions.keys() {
            if !["status", "tenants", "flags", "default"].contains(&key.as_str()) {
                self.error(
                    self.path(&["conditions", key]),
                    format!(
                        "`conditions` has no `{key}`: it takes `status`, `tenants`, `flags` or \
                         `default`."
                    ),
                );
                ok = false;
            }
        }
        let statuses = self.list(
            conditions,
            "status",
            self.scope.statuses,
            ("status", "statuses"),
        );
        let tenants = self.list(
            conditions,
            "tenants",
            self.scope.tenants,
            ("tenant", "tenants"),
        );
        let flags = self.list(conditions, "flags", None, ("flag", "flags"));
        let mut set = false;
        for list in [&statuses, &tenants, &flags] {
            match list {
                Err(()) => ok = false,
                Ok(Some(_)) => set = true,
                Ok(None) => {}
            }
        }
        match conditions.get("default") {
            None => {}
            Some(Json::Bool(true)) if !set => return ok.then_some(Guard::Always),
            Some(Json::Bool(true)) => {
                self.error(
                    self.path(&["conditions", "default"]),
                    "`default = true` applies to every rule, so it cannot stand beside \
                     `status`, `tenants` or `flags`: remove it, or the other conditions."
                        .to_owned(),
                );
                return None;
            }
            Some(Json::Bool(false)) => {
                self.error(
                    self.path(&["conditions", "default"]),
                    "`default = false` is not a condition: remove it.".to_owned(),
                );
                return None;
            }
            Some(_) => {
                self.error(
                    self.path(&["conditions", "default"]),
                    "`default` must be `true`.".to_owned(),
                );
                return None;
            }
        }
        if !set {
            if ok {
                self.error(
                    self.path(&["conditions"]),
                    "The modifier applies to no rule: set `status`, `tenants` or `flags`, or \
                     `default = true` for every rule."
                        .to_owned(),
                );
            }
            return None;
        }
        match (ok, statuses, tenants, flags) {
            (true, Ok(status), Ok(tenants), Ok(flags)) => Some(Guard::When {
                status,
                tenants,
                flags,
            }),
            _ => None,
        }
    }

    /// The condition `key`, whose items name a `noun` (`nouns`, several) of
    /// `known`: `Ok(None)` when unset, `Err` after a finding.
    fn list(
        &mut self,
        conditions: &Object,
        key: &str,
        known: Option<&[String]>,
        (noun, nouns): (&str, &str),
    ) -> Result<Option<Vec<String>>, ()> {
        let Some(value) = conditions.get(key) else {
            return Ok(None);
        };
        let items: Option<Vec<String>> = value.as_array().and_then(|items| {
            items
                .iter()
                .map(|item| item.as_str().map(str::to_owned))
                .collect()
        });
        let Some(items) = items else {
            self.error(
                self.path(&["conditions", key]),
                format!("`{key}` must be a list of strings."),
            );
            return Err(());
        };
        if items.is_empty() {
            self.error(
                self.path(&["conditions", key]),
                format!("An empty `{key}` list matches nothing: remove it, or name a {noun}."),
            );
            return Err(());
        }
        let mut ok = true;
        if let Some(known) = known {
            for (position, item) in items.iter().enumerate() {
                if !known.contains(item) {
                    self.error(
                        self.path(&["conditions", key, &position.to_string()]),
                        format!(
                            "No {noun} is named `{item}`, so this condition never holds: \
                             the {nouns} are {}.",
                            quoted(known)
                        ),
                    );
                    ok = false;
                }
            }
        }
        if ok { Ok(Some(items)) } else { Err(()) }
    }

    /// The edits of the `operation` table's `entries`, at `keys` under the
    /// block, `node` the model there (`None`: a plugin's platform, or below a
    /// value the model does not describe).
    fn edits(
        &mut self,
        operation: &str,
        entries: &Object,
        keys: &mut Vec<String>,
        node: Option<Kind<'_>>,
        shape: Option<Shape<'_>>,
        edits: &mut Vec<Edit>,
    ) {
        if entries.is_empty() {
            let mut path = self.path(&[operation]);
            path.extend(keys.iter().cloned());
            self.error(
                path,
                format!(
                    "An empty table under `{operation}` changes nothing: name the fields to \
                     change."
                ),
            );
            return;
        }
        for (key, value) in entries {
            keys.push(key.clone());
            self.entry(operation, key, value, keys, node, shape, edits);
            keys.pop();
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "one step of the walk: the walk's state is these arguments"
    )]
    fn entry(
        &mut self,
        operation: &str,
        key: &str,
        value: &Json,
        keys: &mut Vec<String>,
        parent: Option<Kind<'_>>,
        shape: Option<Shape<'_>>,
        edits: &mut Vec<Edit>,
    ) {
        let mut file_path = self.path(&[operation]);
        file_path.extend(keys.iter().cloned());
        if keys.len() == 1 && PROTECTED_FIELDS.contains(&key) {
            self.error(
                file_path,
                format!(
                    "A modifier cannot change `{key}`: its conditions are read from the \
                     block's `status`, `flags` and `tenants`, and `{key}` decides where and \
                     whether the rule is sent."
                ),
            );
            return;
        }
        let node = match (parent, shape) {
            (Some(parent), Some(shape)) => match parent.child(key, shape) {
                Some(node) => Some(node),
                None => {
                    let fields = parent.field_names();
                    self.error(
                        file_path,
                        format!(
                            "`{}` is not a field of the {} block{}.",
                            display_path(keys),
                            shape.platform.spec().label,
                            if fields.is_empty() {
                                String::new()
                            } else {
                                format!(": the fields here are {}", quoted(&fields))
                            }
                        ),
                    );
                    return;
                }
            },
            _ => None,
        };
        // A table descends where the model has fields or keys; anywhere else
        // (a plugin's block descends always) it is the value.
        let descends = match node {
            Some(Kind::Struct { .. } | Kind::Map { .. }) => true,
            Some(Kind::Leaf { .. }) => false,
            None => shape.is_none(),
        };
        if let (Json::Object(entries), true) = (value, descends) {
            self.edits(operation, entries, keys, node, shape, edits);
            return;
        }
        let op = match operation {
            "set" | "fill" => self.written(operation, value, keys, file_path, node.zip(shape)),
            "prefix" | "suffix" => self.added(operation, value, keys, file_path, node.zip(shape)),
            _ => self.unset(value, key, keys, file_path, parent.zip(shape)),
        };
        if let Some(op) = op {
            edits.push(Edit {
                path: keys.clone(),
                op,
            });
        }
    }

    /// A `set` or `fill` of `value` at `keys`, checked against the field
    /// `node` when the block has a model.
    fn written(
        &mut self,
        operation: &str,
        value: &Json,
        keys: &[String],
        file_path: Vec<String>,
        node: Option<(Kind<'_>, Shape<'_>)>,
    ) -> Option<Op> {
        if let Some((node, shape)) = node
            && let Err(message) = node.admits(value, shape)
        {
            self.error(file_path, format!("`{}` {message}.", display_path(keys)));
            return None;
        }
        Some(if operation == "set" {
            Op::Set(value.clone())
        } else {
            Op::Fill(value.clone())
        })
    }

    /// A `prefix` or `suffix` of `value` at `keys`: text, on a free-text
    /// field `node` when the block has a model.
    fn added(
        &mut self,
        operation: &str,
        value: &Json,
        keys: &[String],
        file_path: Vec<String>,
        node: Option<(Kind<'_>, Shape<'_>)>,
    ) -> Option<Op> {
        let Json::Str(text) = value else {
            self.error(
                file_path,
                format!("A `{operation}` is the text to add: a string."),
            );
            return None;
        };
        if let Some((node, shape)) = node
            && !node.is_text(shape)
        {
            self.error(
                file_path,
                format!(
                    "`{}` is not a free-text field, so a `{operation}` cannot apply to \
                     it: use `set`.",
                    display_path(keys)
                ),
            );
            return None;
        }
        Some(if operation == "prefix" {
            Op::Prefix(text.clone())
        } else {
            Op::Suffix(text.clone())
        })
    }

    /// An `unset` of `key` (at `keys`), which `parent` must not require
    /// when the block has a model.
    fn unset(
        &mut self,
        value: &Json,
        key: &str,
        keys: &[String],
        file_path: Vec<String>,
        parent: Option<(Kind<'_>, Shape<'_>)>,
    ) -> Option<Op> {
        if !matches!(value, Json::Bool(true)) {
            self.error(file_path, "An `unset` entry is `<key> = true`.".to_owned());
            return None;
        }
        if let Some((parent, shape)) = parent
            && parent.requires(key)
        {
            self.error(
                file_path,
                format!(
                    "`{}` is required by the {} block, so it cannot be unset.",
                    display_path(keys),
                    shape.platform.spec().label
                ),
            );
            return None;
        }
        Some(Op::Unset)
    }

    /// One error for each pair of edits where one path is, or is under,
    /// the other.
    fn overlaps(&mut self, edits: &[Edit]) {
        for (index, edit) in edits.iter().enumerate() {
            for earlier in &edits[..index] {
                let (short, long) = if earlier.path.len() <= edit.path.len() {
                    (&earlier.path, &edit.path)
                } else {
                    (&edit.path, &earlier.path)
                };
                if long.starts_with(short) {
                    self.error(
                        self.at.clone(),
                        format!(
                            "Two edits of this modifier reach `{}`: one edit per field.",
                            display_path(short)
                        ),
                    );
                }
            }
        }
    }
}

/// `items` as a message lists them: `` `a`, `b` ``.
fn quoted(items: &[String]) -> String {
    items
        .iter()
        .map(|item| format!("`{item}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A platform block's model, as its JSON Schema states it.
#[derive(Clone, Copy)]
struct Shape<'s> {
    platform: PlatformId,
    schema: &'s Value,
}

/// The model at one place of a block.
#[derive(Clone, Copy)]
enum Kind<'s> {
    /// A table with named fields.
    Struct {
        properties: &'s serde_json::Map<String, Value>,
        required: &'s [Value],
    },
    /// A table of any keys, each value `values`.
    Map { values: &'s Value },
    /// A value written whole, of this schema.
    Leaf { schema: &'s Value },
}

impl<'s> Shape<'s> {
    /// The cached shape of `platform`'s block.
    fn of(platform: PlatformId) -> Shape<'static> {
        static SCHEMAS: OnceLock<Vec<Value>> = OnceLock::new();
        let schemas =
            SCHEMAS.get_or_init(|| PlatformId::ALL.iter().map(|id| block_schema(*id)).collect());
        let index = PlatformId::ALL
            .iter()
            .position(|id| *id == platform)
            .unwrap_or_default();
        Shape {
            platform,
            schema: schemas.get(index).unwrap_or(&Value::Null),
        }
    }

    fn root(self) -> Kind<'s> {
        self.kind(self.schema)
    }

    /// `schema` with `$ref`s followed, as its non-null alternatives.
    fn alternatives(self, schema: &'s Value, out: &mut Vec<&'s Value>) {
        if let Some(reference) = schema.get("$ref").and_then(Value::as_str) {
            if let Some(target) = reference
                .strip_prefix("#/$defs/")
                .and_then(|name| self.schema.get("$defs")?.get(name))
            {
                self.alternatives(target, out);
            }
            return;
        }
        for key in ["anyOf", "oneOf"] {
            if let Some(Value::Array(options)) = schema.get(key) {
                for option in options {
                    self.alternatives(option, out);
                }
                return;
            }
        }
        if schema.get("type").and_then(Value::as_str) == Some("null") {
            return;
        }
        out.push(schema);
    }

    fn kind(self, schema: &'s Value) -> Kind<'s> {
        let mut alternatives = Vec::new();
        self.alternatives(schema, &mut alternatives);
        if let [only] = alternatives.as_slice() {
            if let Some(Value::Object(properties)) = only.get("properties") {
                let required = only
                    .get("required")
                    .and_then(Value::as_array)
                    .map_or(&[][..], Vec::as_slice);
                return Kind::Struct {
                    properties,
                    required,
                };
            }
            if let Some(values @ Value::Object(_)) = only.get("additionalProperties") {
                return Kind::Map { values };
            }
        }
        Kind::Leaf { schema }
    }
}

impl<'s> Kind<'s> {
    fn child(self, key: &str, shape: Shape<'s>) -> Option<Kind<'s>> {
        match self {
            Kind::Struct { properties, .. } => properties.get(key).map(|field| shape.kind(field)),
            Kind::Map { values } => Some(shape.kind(values)),
            Kind::Leaf { .. } => None,
        }
    }

    fn field_names(self) -> Vec<String> {
        match self {
            Kind::Struct { properties, .. } => properties
                .keys()
                .filter(|key| !PROTECTED_FIELDS.contains(&key.as_str()))
                .cloned()
                .collect(),
            _ => Vec::new(),
        }
    }

    fn requires(self, key: &str) -> bool {
        match self {
            Kind::Struct { required, .. } => required.iter().any(|name| name.as_str() == Some(key)),
            _ => false,
        }
    }

    /// Whether the field holds free text: a string, with no closed set of
    /// values.
    fn is_text(self, shape: Shape<'s>) -> bool {
        let Kind::Leaf { schema } = self else {
            return false;
        };
        let mut alternatives = Vec::new();
        shape.alternatives(schema, &mut alternatives);
        !alternatives.is_empty()
            && alternatives.iter().all(|alternative| {
                alternative.get("enum").is_none()
                    && alternative.get("const").is_none()
                    && types_of(alternative).is_some_and(|types| types == ["string"])
            })
    }

    /// Whether `value` can be the field's value, as far as the field's
    /// type and closed set of values say; the error says why not.
    fn admits(self, value: &Json, shape: Shape<'s>) -> Result<(), String> {
        let kind = json_kind(value);
        let alternatives: Vec<&Value> = match self {
            Kind::Struct { .. } | Kind::Map { .. } => {
                return if kind == "object" {
                    Ok(())
                } else {
                    Err(format!("is a table, not {}", article(kind)))
                };
            }
            Kind::Leaf { schema } => {
                let mut out = Vec::new();
                shape.alternatives(schema, &mut out);
                out
            }
        };
        if alternatives.is_empty() {
            return Ok(());
        }
        let mut expected: Vec<&str> = Vec::new();
        for alternative in &alternatives {
            if let Some(Value::Array(values)) = alternative.get("enum") {
                if values.iter().any(|allowed| same(allowed, value)) {
                    return Ok(());
                }
                expected.push("one of its values");
                continue;
            }
            if let Some(constant) = alternative.get("const") {
                if same(constant, value) {
                    return Ok(());
                }
                expected.push("its one value");
                continue;
            }
            match types_of(alternative) {
                None => return Ok(()),
                Some(types) => {
                    if types
                        .iter()
                        .any(|ty| *ty == kind || (*ty == "number" && kind == "integer"))
                    {
                        return Ok(());
                    }
                    expected.extend(types.iter().copied().filter(|ty| *ty != "null"));
                }
            }
        }
        let mut unique: Vec<&str> = Vec::new();
        for item in expected {
            if !unique.contains(&item) {
                unique.push(item);
            }
        }
        let expected = unique;
        Err(format!(
            "takes {}, not {}",
            expected
                .iter()
                .map(|ty| article(ty))
                .collect::<Vec<_>>()
                .join(" or "),
            article(kind)
        ))
    }
}

/// The JSON Schema `type`s of `schema`, `null` left out; `None` when it
/// states none.
fn types_of(schema: &Value) -> Option<Vec<&str>> {
    match schema.get("type")? {
        Value::String(ty) => Some(vec![ty.as_str()]),
        Value::Array(types) => Some(
            types
                .iter()
                .filter_map(Value::as_str)
                .filter(|ty| *ty != "null")
                .collect(),
        ),
        _ => None,
    }
}

/// Whether the schema's `allowed` value is `value`.
fn same(allowed: &Value, value: &Json) -> bool {
    match (allowed, value) {
        (Value::String(allowed), Json::Str(value)) => allowed == value,
        (Value::Bool(allowed), Json::Bool(value)) => allowed == value,
        (Value::Number(allowed), Json::Int(value)) => allowed.as_i64() == Some(*value),
        _ => false,
    }
}

/// The JSON Schema type a value is.
fn json_kind(value: &Json) -> &'static str {
    match value {
        Json::Null => "null",
        Json::Bool(_) => "boolean",
        Json::Int(_) | Json::UInt(_) => "integer",
        Json::Float(_) => "number",
        Json::Str(_) => "string",
        Json::Array(_) => "array",
        Json::Object(_) => "object",
    }
}

/// A type named in a message.
fn article(kind: &str) -> &'static str {
    match kind {
        "boolean" => "a boolean",
        "integer" => "an integer",
        "number" => "a number",
        "string" => "a string",
        "array" => "a list",
        "object" => "a table",
        "null" => "nothing",
        "one of its values" => "one of its values",
        "its one value" => "its one value",
        _ => "another value",
    }
}

/// The JSON Schema of `platform`'s block model.
fn block_schema(platform: PlatformId) -> Value {
    fn schema<T: JsonSchema>() -> Value {
        serde_json::to_value(model_schema::<T>()).unwrap_or(Value::Null)
    }
    match platform {
        PlatformId::Sentinel => schema::<SentinelConfig>(),
        PlatformId::MicrosoftDefender => schema::<MicrosoftDefenderConfig>(),
        PlatformId::Splunk => schema::<SplunkConfig>(),
        PlatformId::SentinelOne => schema::<SentinelOneConfig>(),
        PlatformId::Crowdstrike => schema::<CrowdstrikeConfig>(),
        PlatformId::Harfanglab => schema::<HarfangLabConfig>(),
        PlatformId::CarbonBlackCloud => schema::<CarbonBlackConfig>(),
        PlatformId::Elastic => schema::<ElasticConfig>(),
        PlatformId::Sysdig => schema::<SysdigConfig>(),
        PlatformId::Bitdefender => schema::<BitdefenderConfig>(),
        PlatformId::Exabeam => schema::<ExabeamConfig>(),
        PlatformId::GoogleSecops => schema::<GoogleSecopsConfig>(),
        PlatformId::Graylog => schema::<GraylogConfig>(),
        PlatformId::Datadog => schema::<DatadogConfig>(),
    }
}

#[cfg(test)]
mod tests;
