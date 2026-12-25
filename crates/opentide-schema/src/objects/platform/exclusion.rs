//! The exclusion entry every platform block takes as `exclusions` (RFC 0025,
//! "The entry"): a predicate that removes a rule's matches on some tenants,
//! for a stated reason, until a date.
//!
//! [`read`] is the one reader of an entry: the block models and the compiler
//! both call it, so a shape `validate` refuses is one a deploy refuses. It
//! reports what one entry alone gets wrong (`exclusion_invalid`, and
//! `exclusion_field` for a KQL field that is no name); what takes the whole
//! block, the configuration or a date into account (a repeated name, an
//! unknown tenant, a missing or distant expiry, a `let`) is `validate`'s and
//! the compiler's.
//!
//! The form before exclusions 1.0 (`query`, `tenant`) is not read: an entry
//! that writes either key is one `exclusion_invalid` with the rewrite.
//!
//! Verus: out of scope (rule 3): a finite table of keys and operators, each tested

use std::borrow::Cow;
use std::fmt;

use indexmap::IndexMap;
use schemars::{JsonSchema, Schema, SchemaGenerator, json_schema};
use serde::ser::{SerializeMap, Serializer};
use serde::{Deserialize, Deserializer, Serialize, de};

use crate::FromNode;
use crate::error::{ErrorKind, PathSegment};
use crate::from_node::{Context, Shape};
use crate::objects::any::Any;
use crate::tree::{Entries, Node, Value};

/// The code of an entry whose shape is wrong.
pub const INVALID: &str = opentide_core::codes::EXCLUSION_INVALID;

/// The pattern of an entry's `name`.
pub const NAME_PATTERN: &str = "^[a-z0-9][a-z0-9-]{0,62}$";

/// The keys an entry may hold, in the order the generators read them.
const FIELDS: [&str; 11] = [
    "name",
    "reason",
    "owner",
    "expires",
    "ticket",
    "false_positive",
    "enabled",
    "tenants",
    "match",
    "raw",
    "let",
];

/// A condition's fields, in the same way.
const CONDITION_FIELDS: [&str; 6] = [
    "field",
    "is",
    "contains",
    "starts_with",
    "ends_with",
    "cidr",
];

/// The operators of a condition, in the order a message lists them.
const OPERATORS: [&str; 5] = ["is", "contains", "starts_with", "ends_with", "cidr"];

/// What an entry written before exclusions 1.0 is told: the rewrite.
const LEGACY: &str = "`query` and `tenant` are the form before exclusions 1.0, which is not \
                      read: write `query` as `raw`, `tenant: a` as `tenants: [a]`, and add \
                      `name`, `owner` and, with `tenants`, `expires`; or run `opentide migrate \
                      --exclusions-owner <team> --exclusions-expire-in <n>d`";

/// What `false_positive` is told: the key names an entry of a list that only
/// a `rule::2.0` has (`exclusions.md`, "The entry").
const NO_FALSE_POSITIVES: &str = "`false_positive` names an entry of the rule's `fidelity.false_positives`, a list a \
     rule::1.x does not have: remove the key, and say in `reason` why the matches are expected";

/// One exclusion of a block.
#[derive(Debug, Clone, PartialEq, Serialize, JsonSchema, FromNode)]
#[serde(deny_unknown_fields)]
#[schemars(rename = "Exclusion", description = "")]
#[from_node(model = "Exclusion")]
pub struct Exclusion {
    /// Unique among the block's exclusions: it names the exclusion in plans, findings and
    /// deployment records.
    #[schemars(extend("pattern" = NAME_PATTERN))]
    pub name: String,
    /// Why the matches are expected. Never sent to the platform.
    pub reason: String,
    /// The team or person accountable for the exclusion.
    pub owner: String,
    /// The last day it applies (`YYYY-MM-DD`, inclusive, UTC). Required when `tenants` is set.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("format" = "date"))]
    pub expires: Option<String>,
    /// A reference (URL or key) to the decision.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ticket: Option<String>,
    /// The `name` of the entry of the rule's `fidelity.false_positives` that explains these
    /// matches. A `rule::1.x` has no such list. Never sent to the platform.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.template.hide" = true))]
    pub false_positive: Option<String>,
    /// `false` keeps the entry without applying it.
    #[serde(default = "enabled_default")]
    pub enabled: bool,
    /// The tenants it applies to; every tenant the block reaches when left out.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tenants: Option<Vec<String>>,
    /// The conditions that must all hold. Exactly one of `match` and `raw`.
    #[serde(rename = "match", default, skip_serializing_if = "Option::is_none")]
    pub r#match: Option<Vec<Condition>>,
    /// A filter in the block's language, appended to the query (KQL: `| where`, `filter`,
    /// `search` or `join kind=leftanti` stages).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[schemars(extend("tide.template.multiline" = true))]
    pub raw: Option<String>,
    /// KQL `let` bindings, with `raw` only. Values are strings, numbers or booleans.
    #[serde(rename = "let", default, skip_serializing_if = "Option::is_none")]
    pub r#let: Option<IndexMap<String, Any>>,
}

fn enabled_default() -> bool {
    true
}

/// A scalar a condition compares with.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Literal {
    /// `true` or `false`.
    Bool(bool),
    /// An integer.
    Int(i64),
    /// A finite number.
    Float(f64),
    /// A string.
    Str(String),
}

/// The operator of a condition and its value.
#[derive(Debug, Clone, PartialEq)]
pub enum Operator {
    /// `is`: the field equals the value, or one of them (never empty).
    Is(Vec<Literal>),
    /// `contains`.
    Contains(String),
    /// `starts_with`.
    StartsWith(String),
    /// `ends_with`.
    EndsWith(String),
    /// `cidr`: the field is an address within one of the ranges.
    Cidr(Vec<String>),
}

impl Operator {
    /// The operator's key.
    pub fn key(&self) -> &'static str {
        match self {
            Self::Is(_) => "is",
            Self::Contains(_) => "contains",
            Self::StartsWith(_) => "starts_with",
            Self::EndsWith(_) => "ends_with",
            Self::Cidr(_) => "cidr",
        }
    }
}

/// One condition of `match`: a field and exactly one operator.
#[derive(Debug, Clone, PartialEq)]
pub struct Condition {
    /// The field, as the block's language names it.
    pub field: String,
    /// What must hold of it.
    pub operator: Operator,
}

impl Serialize for Condition {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(2))?;
        map.serialize_entry("field", &self.field)?;
        let key = self.operator.key();
        match &self.operator {
            Operator::Is(values) => match values.as_slice() {
                [one] => map.serialize_entry(key, one)?,
                many => map.serialize_entry(key, many)?,
            },
            Operator::Cidr(ranges) => match ranges.as_slice() {
                [one] => map.serialize_entry(key, one)?,
                many => map.serialize_entry(key, many)?,
            },
            Operator::Contains(text) | Operator::StartsWith(text) | Operator::EndsWith(text) => {
                map.serialize_entry(key, text)?;
            }
        }
        map.end()
    }
}

/// The mapping a struct named `name` is written as, asked for as a struct so
/// that the generators see its `fields`.
fn mapping<'de, D: Deserializer<'de>>(
    deserializer: D,
    name: &'static str,
    fields: &'static [&'static str],
) -> Result<serde_json::Value, D::Error> {
    struct Mapping;
    impl<'de> de::Visitor<'de> for Mapping {
        type Value = serde_json::Value;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a mapping")
        }

        fn visit_map<A: de::MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
            serde_json::Value::deserialize(de::value::MapAccessDeserializer::new(map))
        }
    }
    deserializer.deserialize_struct(name, fields, Mapping)
}

impl<'de> Deserialize<'de> for Condition {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = mapping(deserializer, "ExclusionCondition", &CONDITION_FIELDS)?;
        let node = super::json_node(&value);
        let mut faults = Vec::new();
        condition(node.node(), &[], &mut faults).ok_or_else(|| de::Error::custom(Faults(&faults)))
    }
}

struct Faults<'a>(&'a [Fault]);

impl fmt::Display for Faults<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (at, fault) in self.0.iter().enumerate() {
            if at > 0 {
                f.write_str("; ")?;
            }
            f.write_str(&fault.message)?;
        }
        Ok(())
    }
}

impl FromNode for Condition {
    fn from_node(node: Node<'_>, cx: &mut Context) -> Option<Self> {
        let mut faults = Vec::new();
        let read = condition(node, &[], &mut faults);
        report(cx, node, &faults);
        read
    }

    fn shape() -> Shape {
        Shape::Mapping
    }
}

impl JsonSchema for Condition {
    fn schema_name() -> Cow<'static, str> {
        "ExclusionCondition".into()
    }

    fn json_schema(_: &mut SchemaGenerator) -> Schema {
        let text = || serde_json::json!({"type": "string", "minLength": 1});
        let scalar = serde_json::json!({"type": ["string", "number", "boolean"]});
        json_schema!({
            "type": "object",
            "properties": {
                "field": {
                    "type": "string",
                    "description": "The field, as the block's language names it."
                },
                "is": {
                    "anyOf": [scalar, {"type": "array", "items": scalar, "minItems": 1}],
                    "description": "Equals the value, or one of them."
                },
                "contains": text(),
                "starts_with": text(),
                "ends_with": text(),
                "cidr": {
                    "anyOf": [text(), {"type": "array", "items": text(), "minItems": 1}],
                    "description": "An IP address within one of the ranges."
                }
            },
            "required": ["field"],
            "oneOf": OPERATORS.map(|key| serde_json::json!({"required": [key]})),
            "additionalProperties": false
        })
    }
}

/// One fault: where, from the entry or the list it is read in, and what.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fault {
    /// [`INVALID`], or `exclusion_field`.
    pub code: &'static str,
    /// The path below what was read.
    pub path: Vec<PathSegment>,
    /// The sentence.
    pub message: String,
}

/// An entry that read, and its place in the list it was read from.
#[derive(Debug, Clone, PartialEq)]
pub struct Entry {
    /// Its index in `exclusions`.
    pub index: usize,
    /// The entry.
    pub exclusion: Exclusion,
}

/// What [`read`] found in an `exclusions` value.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Read {
    /// The entries with no fault, in the list's order.
    pub entries: Vec<Entry>,
    /// Every fault, in the list's order.
    pub faults: Vec<Fault>,
}

/// Whether a block of `platform` is written in KQL (the registry's query
/// language), the one language `raw` bindings (`let`) and the field names are
/// read by today.
pub fn is_kql(platform: &str) -> bool {
    crate::platforms::get(platform).is_some_and(|row| row.runner_languages == ["kql"])
}

/// The entries of an `exclusions` value of a block of `platform`: `null`
/// holds none; anything but a list is one fault.
pub fn read(node: Node<'_>, platform: &str) -> Read {
    let mut read = Read::default();
    let Some(items) = node.items() else {
        if !matches!(node.value(), Value::Null) {
            read.faults.push(fault(&[], "`exclusions` is a list"));
        }
        return read;
    };
    for (index, item) in items.into_iter().enumerate() {
        let at = [PathSegment::Index(index)];
        let before = read.faults.len();
        let exclusion = entry(item, &at, platform, &mut read.faults);
        if let Some(exclusion) = exclusion
            && read.faults.len() == before
        {
            read.entries.push(Entry { index, exclusion });
        }
    }
    read
}

fn fault(path: &[PathSegment], message: impl Into<String>) -> Fault {
    Fault {
        code: INVALID,
        path: path.to_vec(),
        message: message.into(),
    }
}

fn below(path: &[PathSegment], segment: PathSegment) -> Vec<PathSegment> {
    let mut path = path.to_vec();
    path.push(segment);
    path
}

fn key(path: &[PathSegment], name: &str) -> Vec<PathSegment> {
    below(path, PathSegment::Key(name.to_owned()))
}

fn entry_keys(entries: Entries<'_>) -> Vec<(&str, Node<'_>)> {
    entries
        .iter()
        .filter_map(|pair| Some((pair.key.as_str()?, pair.value)))
        .collect()
}

/// An entry's keys, as written.
struct Keys<'n>(Vec<(&'n str, Node<'n>)>);

impl<'n> Keys<'n> {
    fn get(&self, name: &str) -> Option<Node<'n>> {
        self.0
            .iter()
            .find(|(known, _)| *known == name)
            .map(|(_, value)| *value)
    }

    /// A key that is `null` is a key that is not set.
    fn set(&self, name: &str) -> Option<Node<'n>> {
        self.get(name)
            .filter(|value| !matches!(value.value(), Value::Null))
    }

    fn required(&self, name: &str, at: &[PathSegment], faults: &mut Vec<Fault>) -> Option<String> {
        match self.set(name).map(Node::value) {
            Some(Value::Str(text)) if !text.trim().is_empty() => Some(text.to_owned()),
            Some(_) => {
                faults.push(fault(&key(at, name), format!("`{name}` is non-blank text")));
                None
            }
            None => {
                faults.push(fault(at, format!("`{name}` is required")));
                None
            }
        }
    }
}

/// The keys no entry has.
fn key_faults(pairs: Entries<'_>, at: &[PathSegment], faults: &mut Vec<Fault>) {
    for pair in pairs {
        let name = pair.key.to_string();
        if !FIELDS.contains(&name.as_str()) {
            faults.push(fault(&key(at, &name), format!("unknown key `{name}`")));
        }
    }
}

fn entry(
    node: Node<'_>,
    at: &[PathSegment],
    platform: &str,
    faults: &mut Vec<Fault>,
) -> Option<Exclusion> {
    let Value::Map(pairs) = node.value() else {
        faults.push(fault(at, "an exclusion is a mapping"));
        return None;
    };
    let keys = Keys(entry_keys(pairs));
    if let Some(legacy) = ["query", "tenant"]
        .into_iter()
        .find(|name| keys.get(name).is_some())
    {
        faults.push(fault(&key(at, legacy), LEGACY));
        return None;
    }
    key_faults(pairs, at, faults);
    let name = keys.required("name", at, faults);
    if let Some(name) = &name
        && !is_name(name)
    {
        faults.push(fault(
            &key(at, "name"),
            format!("`name` must match {NAME_PATTERN}"),
        ));
    }
    let reason = keys.required("reason", at, faults);
    let owner = keys.required("owner", at, faults);
    let expires = keys.set("expires").and_then(|value| {
        let text = value.as_str().filter(|text| date(text).is_some());
        if text.is_none() {
            faults.push(fault(
                &key(at, "expires"),
                "`expires` is a date, `YYYY-MM-DD`",
            ));
        }
        text.map(str::to_owned)
    });
    let ticket = keys.set("ticket").and_then(|value| {
        let text = value.as_str();
        if text.is_none() {
            faults.push(fault(&key(at, "ticket"), "`ticket` is text"));
        }
        text.map(str::to_owned)
    });
    // No rule this reads has the list the key names an entry of.
    if keys.set("false_positive").is_some() {
        faults.push(fault(&key(at, "false_positive"), NO_FALSE_POSITIVES));
    }
    let enabled = match keys.get("enabled").map(Node::value) {
        None => true,
        Some(Value::Bool(flag)) => flag,
        Some(_) => {
            faults.push(fault(&key(at, "enabled"), "`enabled` is `true` or `false`"));
            true
        }
    };
    let tenants = keys
        .set("tenants")
        .and_then(|value| tenants(value, at, faults));
    let raw = raw(&keys, at, faults);
    let has_raw = keys.set("raw").is_some();
    let conditions = keys
        .set("match")
        .and_then(|value| conditions(value, &key(at, "match"), faults));
    match (keys.set("match").is_some(), has_raw) {
        (true, true) => faults.push(fault(at, "write `match` or `raw`, not both")),
        (false, false) => faults.push(fault(at, "`match` or `raw` is required")),
        _ => {}
    }
    let bindings = keys
        .set("let")
        .and_then(|value| bindings(value, &key(at, "let"), platform, has_raw, faults));
    for (index, condition) in conditions.iter().flatten().enumerate() {
        if let Some(why) = field_fault(platform, condition) {
            let at = below(&key(at, "match"), PathSegment::Index(index));
            faults.push(Fault {
                code: opentide_core::codes::EXCLUSION_FIELD,
                ..fault(&key(&at, "field"), why)
            });
        }
    }
    Some(Exclusion {
        name: name?,
        reason: reason?,
        owner: owner?,
        expires,
        ticket,
        false_positive: None,
        enabled,
        tenants,
        r#match: conditions,
        raw,
        r#let: bindings,
    })
}

fn raw(keys: &Keys<'_>, at: &[PathSegment], faults: &mut Vec<Fault>) -> Option<String> {
    let value = keys.set("raw")?;
    let text = value.as_str().filter(|text| !text.trim().is_empty());
    if text.is_none() {
        faults.push(fault(&key(at, "raw"), "`raw` is non-blank text"));
    }
    text.map(str::to_owned)
}

/// The `let` of an entry, at `at`.
fn bindings(
    value: Node<'_>,
    at: &[PathSegment],
    platform: &str,
    has_raw: bool,
    faults: &mut Vec<Fault>,
) -> Option<IndexMap<String, Any>> {
    if !platform.is_empty() && !is_kql(platform) {
        faults.push(fault(at, "`let` is KQL: it is not read on this platform"));
    } else if !has_raw {
        faults.push(fault(at, "`let` is read with `raw` only"));
    }
    let Value::Map(pairs) = value.value() else {
        faults.push(fault(at, "`let` is a mapping of names to values"));
        return None;
    };
    Some(
        entry_keys(pairs)
            .into_iter()
            .map(|(name, value)| (name.to_owned(), Any(value.to_ref())))
            .collect(),
    )
}

/// `name` against [`NAME_PATTERN`].
pub(crate) fn is_name(name: &str) -> bool {
    let word = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit();
    name.len() <= 63
        && name.chars().next().is_some_and(word)
        && name.chars().all(|c| word(c) || c == '-')
}

/// `YYYY-MM-DD` as a date.
pub fn date(text: &str) -> Option<jiff::civil::Date> {
    (text.len() == 10 && text.bytes().filter(|byte| *byte == b'-').count() == 2)
        .then(|| text.parse().ok())
        .flatten()
}

fn tenants(tenants: Node<'_>, at: &[PathSegment], faults: &mut Vec<Fault>) -> Option<Vec<String>> {
    let names: Option<Vec<String>> = tenants.items().map(|items| {
        items
            .into_iter()
            .filter_map(|item| item.as_str().filter(|name| !name.is_empty()))
            .map(str::to_owned)
            .collect()
    });
    let count = tenants.items().map_or(0, |items| items.len());
    match names {
        Some(names) if !names.is_empty() && names.len() == count => Some(names),
        _ => {
            faults.push(fault(
                &key(at, "tenants"),
                "`tenants` is a non-empty list of tenant names",
            ));
            None
        }
    }
}

fn conditions(
    node: Node<'_>,
    at: &[PathSegment],
    faults: &mut Vec<Fault>,
) -> Option<Vec<Condition>> {
    let Some(items) = node.items() else {
        faults.push(fault(at, "`match` is a list of conditions"));
        return None;
    };
    let mut found = Vec::new();
    let mut count = 0_usize;
    for (index, item) in items.into_iter().enumerate() {
        count += 1;
        found.extend(condition(
            item,
            &below(at, PathSegment::Index(index)),
            faults,
        ));
    }
    if count == 0 {
        faults.push(fault(at, "`match` needs at least one condition"));
    }
    Some(found)
}

fn condition(node: Node<'_>, at: &[PathSegment], faults: &mut Vec<Fault>) -> Option<Condition> {
    let Value::Map(pairs) = node.value() else {
        faults.push(fault(
            at,
            "a condition is a mapping of `field` and one operator",
        ));
        return None;
    };
    let mut field = None;
    let mut operators = Vec::new();
    for pair in pairs {
        match pair.key.as_str() {
            Some("field") => field = Some(pair.value),
            Some(name) if OPERATORS.contains(&name) => operators.push((name, pair.value)),
            _ => {
                let name = pair.key.to_string();
                faults.push(fault(&key(at, &name), format!("unknown key `{name}`")));
            }
        }
    }
    let field = field
        .and_then(Node::as_str)
        .filter(|field| !field.trim().is_empty() && !field.chars().any(char::is_control));
    if field.is_none() {
        faults.push(fault(at, "`field` is required: a field name on one line"));
    }
    let [(name, value)] = operators.as_slice() else {
        faults.push(fault(
            at,
            format!(
                "a condition has exactly one operator ({}), found {}",
                OPERATORS.join(", "),
                operators.len()
            ),
        ));
        return None;
    };
    let at = key(at, name);
    let operator = operator(name, *value, &at, faults)?;
    Some(Condition {
        field: field?.to_owned(),
        operator,
    })
}

fn operator(
    name: &str,
    value: Node<'_>,
    at: &[PathSegment],
    faults: &mut Vec<Fault>,
) -> Option<Operator> {
    let mut text = |value: Node<'_>| match value.as_str() {
        Some(text) if is_value(text) => Some(text.to_owned()),
        _ => {
            faults.push(fault(
                at,
                format!("`{name}` takes non-empty text with no control character"),
            ));
            None
        }
    };
    match name {
        "contains" => text(value).map(Operator::Contains),
        "starts_with" => text(value).map(Operator::StartsWith),
        "ends_with" => text(value).map(Operator::EndsWith),
        "cidr" => {
            let ranges: Vec<Option<String>> = match value.items() {
                Some(items) => items.into_iter().map(&mut text).collect(),
                None => vec![text(value)],
            };
            if ranges.is_empty() {
                faults.push(fault(at, "`cidr` needs at least one range"));
                return None;
            }
            let ranges: Vec<String> = ranges.into_iter().collect::<Option<_>>()?;
            let before = faults.len();
            for range in ranges.iter().filter(|range| !is_network(range)) {
                faults.push(fault(
                    at,
                    format!(
                        "{range:?} is not an IPv4 or IPv6 network (`10.0.0.0/24`) with no host \
                         bits set and a prefix above 0"
                    ),
                ));
            }
            (faults.len() == before).then_some(Operator::Cidr(ranges))
        }
        _ => {
            let values: Vec<Node<'_>> = match value.items() {
                Some(items) => items.into_iter().collect(),
                None => vec![value],
            };
            if values.is_empty() {
                faults.push(fault(at, "`is` needs at least one value"));
                return None;
            }
            let literals: Option<Vec<Literal>> = values.into_iter().map(literal).collect();
            if literals.is_none() {
                faults.push(fault(
                    at,
                    "`is` takes a string (not empty, no control character), a finite number or \
                     a boolean, or a list of them",
                ));
            }
            literals.map(Operator::Is)
        }
    }
}

/// Whether `text` can be compared with: an empty string is in every string.
fn is_value(text: &str) -> bool {
    !text.is_empty() && !text.chars().any(char::is_control)
}

fn literal(value: Node<'_>) -> Option<Literal> {
    match value.value() {
        Value::Bool(flag) => Some(Literal::Bool(flag)),
        Value::Int(integer) => Some(Literal::Int(integer)),
        Value::Float(float) if float.is_finite() => Some(Literal::Float(float)),
        Value::Str(text) if is_value(text) => Some(Literal::Str(text.to_owned())),
        _ => None,
    }
}

/// Whether `field` is a KQL column, or a property of one (`a.b`).
pub(crate) fn is_kql_field(field: &str) -> bool {
    field.split('.').all(is_kql_name)
}

/// Whether a condition of a `platform` block may be on `field`, as its
/// language names fields; `true` for a platform whose names are not judged.
pub fn is_field_name(platform: &str, field: &str) -> bool {
    let condition = Condition {
        field: field.to_owned(),
        operator: Operator::Is(Vec::new()),
    };
    field_fault(platform, &condition).is_none()
}

/// Why `condition`'s field is no field name of the language a `platform`
/// block is written in (`exclusions.md`, "Conditions"), or `None`: a platform
/// whose exclusions opentide compiles writes the name into the query as it
/// is. The others' fields are not judged.
pub(crate) fn field_fault(platform: &str, condition: &Condition) -> Option<String> {
    let field = condition.field.as_str();
    let (language, name) = match platform {
        _ if is_kql(platform) => ("a KQL", is_kql_field(field)),
        "splunk" => ("an SPL", is_spl_field(field)),
        "graylog" | "carbon_black_cloud" => ("a Lucene", is_lucene_field(field)),
        // One form for the ES|QL text and the `filters` of the other rules.
        "elastic" => ("an ES|QL", is_esql_field(field)),
        "datadog" => {
            if matches!(condition.operator, Operator::Cidr(_)) && !field.starts_with('@') {
                return Some(format!(
                    "{field:?} is not an @attribute, which `cidr` needs"
                ));
            }
            ("a Datadog", is_datadog_field(field))
        }
        "crowdstrike" => ("a CQL", is_cql_field(field)),
        "sentinel_one" => ("an S1QL", is_s1ql_field(field)),
        "exabeam" => ("an Exabeam", is_exabeam_field(field)),
        "google_secops" => ("a YARA-L event", is_udm_field(field)),
        "sysdig" => ("a Falco", is_falco_field(field)),
        "harfanglab" => ("a Sigma", is_sigma_field(field)),
        _ => return None,
    };
    (!name).then(|| format!("{field:?} is not {language} field"))
}

/// `[A-Za-z_][\w.:]*(\{\}[\w.:]*)*`: a name, `a.b` and `a{}.b` included.
fn is_spl_field(field: &str) -> bool {
    starts_as_a_name(field)
        && field.split("{}").all(|part| {
            part.chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':'))
        })
}

/// `[A-Za-z_][\w.-]*`.
fn is_sigma_field(field: &str) -> bool {
    starts_as_a_name(field)
        && field
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
}

/// `[A-Za-z_][\w.@-]*`.
fn is_lucene_field(field: &str) -> bool {
    starts_as_a_name(field)
        && field
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '@' | '-'))
}

/// `[A-Za-z_@][\w@]*(\.[A-Za-z_@][\w@]*)*`.
fn is_esql_field(field: &str) -> bool {
    field.split('.').all(|part| {
        part.starts_with(|c: char| c.is_ascii_alphabetic() || matches!(c, '_' | '@'))
            && part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '@'))
    })
}

/// `@?[A-Za-z_][\w-]*(\.[\w-]+)*`: a tag, or an `@` attribute.
fn is_datadog_field(field: &str) -> bool {
    let name = field.strip_prefix('@').unwrap_or(field);
    starts_as_a_name(name)
        && name.split('.').all(|part| {
            !part.is_empty()
                && part
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
        })
}

/// `#?[A-Za-z_@][\w.@]*(\[\d+\][\w.@]*)*`: a name, a tag (`#repo`), or an
/// element of an array (`users[0].name`).
fn is_cql_field(field: &str) -> bool {
    let named = |text: &str| {
        text.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '@'))
    };
    let mut parts = field.strip_prefix('#').unwrap_or(field).split('[');
    let first = parts.next().unwrap_or_default();
    first.starts_with(|c: char| c.is_ascii_alphabetic() || matches!(c, '_' | '@'))
        && named(first)
        && parts.all(|part| {
            part.split_once(']').is_some_and(|(index, rest)| {
                !index.is_empty() && index.chars().all(|c| c.is_ascii_digit()) && named(rest)
            })
        })
}

/// `[A-Za-z_][\w.:-]*(\[\*\][\w.:-]*)*`: a name, or one in any element of an
/// array (`resources[*].name`).
fn is_s1ql_field(field: &str) -> bool {
    starts_as_a_name(field)
        && field.split("[*]").all(|part| {
            part.chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '-'))
        })
}

/// `[A-Za-z]\w*(\.\w+)+(\[[^\s"'()\[\]]+\])?`: a field, and the argument one takes.
fn is_falco_field(field: &str) -> bool {
    let (name, argument) = match field.split_once('[') {
        Some((name, rest)) => (name, rest.strip_suffix(']')),
        None => (field, Some("0")),
    };
    name.contains('.')
        && name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.split('.').all(|part| {
            !part.is_empty() && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
        && argument.is_some_and(|argument| {
            !argument.is_empty()
                && !argument.contains(|c: char| {
                    c.is_whitespace() || matches!(c, '"' | '\'' | '(' | ')' | '[' | ']')
                })
        })
}

/// `[A-Za-z_][\w-]*(\.[A-Za-z_][\w-]*)*`.
fn is_exabeam_field(field: &str) -> bool {
    field.split('.').all(|part| {
        starts_as_a_name(part)
            && part
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
    })
}

/// `(any )?\$[A-Za-z_]\w*(\.[A-Za-z_]\w*(\["[^"\\]+"\])?)+`: a field of an
/// event variable, `any` before a repeated one.
fn is_udm_field(field: &str) -> bool {
    let Some(mut rest) = field
        .strip_prefix("any ")
        .unwrap_or(field)
        .strip_prefix('$')
        .and_then(after_name)
    else {
        return false;
    };
    let mut fields = 0;
    while let Some(after) = rest.strip_prefix('.').and_then(after_name) {
        fields += 1;
        rest = after;
        if let Some(key) = rest.strip_prefix("[\"") {
            let Some((key, after)) = key.split_once("\"]") else {
                return false;
            };
            if key.is_empty() || key.contains(['"', '\\']) {
                return false;
            }
            rest = after;
        }
    }
    fields > 0 && rest.is_empty()
}

/// What follows the `[A-Za-z_]\w*` that `text` starts with.
fn after_name(text: &str) -> Option<&str> {
    starts_as_a_name(text)
        .then(|| text.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_'))
}

fn starts_as_a_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

fn is_kql_name(part: &str) -> bool {
    part.chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && part.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Whether `text` is an address, or a network with no host bits set and a
/// prefix above 0 (`/0` holds every address).
fn is_network(text: &str) -> bool {
    let (address, prefix) = match text.split_once('/') {
        Some((address, prefix)) => (address, Some(prefix)),
        None => (text, None),
    };
    let (bits, width) = match address.parse::<std::net::IpAddr>() {
        Ok(std::net::IpAddr::V4(address)) => (u128::from(u32::from(address)), 32_u32),
        Ok(std::net::IpAddr::V6(address)) => (u128::from(address), 128),
        Err(_) => return false,
    };
    let Some(prefix) = prefix else { return true };
    !prefix.starts_with('+')
        && prefix.parse::<u32>().is_ok_and(|length| {
            (1..=width).contains(&length) && bits.trailing_zeros().min(width) >= width - length
        })
}

/// Reports `faults`, found below `input`, at their paths.
fn report(cx: &mut Context, input: Node<'_>, faults: &[Fault]) {
    fn at(cx: &mut Context, path: &[PathSegment], found: &Fault, input: Node<'_>) {
        match path.split_first() {
            None => cx.error(ErrorKind::Constraint(found.code), &found.message, input),
            Some((head, rest)) => cx.at(head.clone(), |cx| at(cx, rest, found, input)),
        }
    }
    for found in faults {
        at(cx, &found.path, found, input);
    }
}

/// A block's `exclusions` field, for the model's conversion.
#[expect(
    clippy::option_option,
    reason = "a derived field's reader: the outer `None` is a refused value"
)]
pub(crate) fn from_block(
    node: Node<'_>,
    cx: &mut Context,
    platform: &str,
) -> Option<Option<Vec<Exclusion>>> {
    if matches!(node.value(), Value::Null) {
        return Some(None);
    }
    let found = read(node, platform);
    report(cx, node, &found.faults);
    found.faults.is_empty().then(|| {
        Some(
            found
                .entries
                .into_iter()
                .map(|entry| entry.exclusion)
                .collect(),
        )
    })
}

/// Serde's reading of one entry is [`read`]'s. The
/// platform is not known here, so no KQL-only check runs.
impl<'de> Deserialize<'de> for Exclusion {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = mapping(deserializer, "Exclusion", &FIELDS)?;
        let node = super::json_node(&value);
        let mut faults = Vec::new();
        entry(node.node(), &[], "", &mut faults)
            .filter(|_| faults.is_empty())
            .ok_or_else(|| de::Error::custom(Faults(&faults)))
    }
}

#[cfg(test)]
mod tests;
