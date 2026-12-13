//! The constraints of `configurations.microsoft_defender`
//! (microsoft-defender-1.0, Constraints): each code at the path the
//! specification fixes for it, relative to the block. A key the block does
//! not define is the model's (`unknown_key`), not a finding here, except
//! inside `entities`, `actions`, `scope` and `incident`, whose keys the
//! specification checks under its own codes.

use std::collections::BTreeSet;

use crate::configuration::repr;
use crate::error::PathSegment;
use crate::tree::{Node, Value};

use super::{
    ACTIONS, DEVICE_GROUPS, Duration, ENTITY_KINDS, Evidence, GROUPINGS, ISOLATION_TYPE,
    ISOLATION_TYPES, Kind, MAX_CUSTOM_DETAILS, MAX_CUSTOM_DETAILS_BYTES, MAX_ENTITY_IDENTIFIERS,
    MAX_LOOKBACK_HOURS, MAX_PLACEHOLDER_COLUMNS, SCHEMA, SEVERITIES, entity_identifiers,
    placeholder_columns,
};

/// `schema`, when set, is `platform::microsoft_defender::1.0`.
pub const SCHEMA_CODE: &str = opentide_core::codes::MICROSOFT_DEFENDER_SCHEMA;
/// `schedule.frequency` is `NRT`, `<n>H`, or `<n>D`.
pub const FREQUENCY: &str = opentide_core::codes::MICROSOFT_DEFENDER_FREQUENCY;
/// `schedule.lookback` is `<n>H` or `<n>D`, not with `NRT`, not shorter than
/// `frequency`, not over 30 days ([`MAX_LOOKBACK_HOURS`]).
pub const LOOKBACK: &str = opentide_core::codes::MICROSOFT_DEFENDER_LOOKBACK;
/// `alert.severity` is one of the five severities.
pub const SEVERITY: &str = opentide_core::codes::MICROSOFT_DEFENDER_SEVERITY;
/// `alert.grouping` is `alert_per_event` or `single_alert`.
pub const GROUPING: &str = opentide_core::codes::MICROSOFT_DEFENDER_GROUPING;
/// `alert.custom_details` is a map of non-blank names to strings.
pub const CUSTOM_DETAILS: &str = opentide_core::codes::MICROSOFT_DEFENDER_CUSTOM_DETAILS;
/// `alert.custom_details` has at most [`MAX_CUSTOM_DETAILS`] details, and its
/// names take at most [`MAX_CUSTOM_DETAILS_BYTES`].
pub const CUSTOM_DETAILS_LIMIT: &str =
    opentide_core::codes::MICROSOFT_DEFENDER_CUSTOM_DETAILS_LIMIT;
/// `alert.title` and `alert.description` each reference at most
/// [`MAX_PLACEHOLDER_COLUMNS`] distinct columns as `{{Column}}`.
pub const PLACEHOLDER_LIMIT: &str = opentide_core::codes::MICROSOFT_DEFENDER_PLACEHOLDER_LIMIT;
/// Every key of `entities` is an entity kind.
pub const ENTITY_KIND: &str = opentide_core::codes::MICROSOFT_DEFENDER_ENTITY_KIND;
/// Every kind holds a list of mappings, each with at least one field and
/// only its kind's fields.
pub const ENTITY_MAPPING: &str = opentide_core::codes::MICROSOFT_DEFENDER_ENTITY_MAPPING;
/// Every mapping sets at most [`MAX_ENTITY_IDENTIFIERS`] fields, and each
/// field Graph requires of its kind ([`super::ENTITY_IDENTIFIERS`]).
pub const ENTITY_IDENTIFIER: &str = opentide_core::codes::MICROSOFT_DEFENDER_ENTITY_IDENTIFIER;
/// Every key of `actions` is an automated action.
pub const ACTION_KIND: &str = opentide_core::codes::MICROSOFT_DEFENDER_ACTION_KIND;
/// Every action holds a non-empty list of targets, each with at least one
/// field and only its action's fields.
pub const ACTION_TARGET: &str = opentide_core::codes::MICROSOFT_DEFENDER_ACTION_TARGET;
/// `isolation_type` is `full` or `selective`.
pub const ISOLATION: &str = opentide_core::codes::MICROSOFT_DEFENDER_ISOLATION_TYPE;
/// Every column name is a non-blank string.
pub const COLUMN: &str = opentide_core::codes::MICROSOFT_DEFENDER_COLUMN;
/// `scope` is `{device_groups: [...]}`, a non-empty list of non-blank names.
pub const SCOPE: &str = opentide_core::codes::MICROSOFT_DEFENDER_SCOPE;
/// `incident` is `{exclude_from_correlation: <boolean>}`.
pub const INCIDENT: &str = opentide_core::codes::MICROSOFT_DEFENDER_INCIDENT;

/// Every code [`block_findings`] reports, in the specification's order.
pub const CONSTRAINT_CODES: [&str; 17] = [
    SCHEMA_CODE,
    FREQUENCY,
    LOOKBACK,
    SEVERITY,
    GROUPING,
    CUSTOM_DETAILS,
    CUSTOM_DETAILS_LIMIT,
    PLACEHOLDER_LIMIT,
    ENTITY_KIND,
    ENTITY_MAPPING,
    ENTITY_IDENTIFIER,
    ACTION_KIND,
    ACTION_TARGET,
    ISOLATION,
    COLUMN,
    SCOPE,
    INCIDENT,
];

/// One broken constraint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// The constraint code (`microsoft_defender_lookback`).
    pub code: &'static str,
    /// Where, relative to the block.
    pub path: Vec<PathSegment>,
    /// What is wrong.
    pub message: String,
}

fn key(name: &str) -> PathSegment {
    PathSegment::Key(name.to_owned())
}

fn at(path: &[PathSegment], next: PathSegment) -> Vec<PathSegment> {
    let mut out = path.to_vec();
    out.push(next);
    out
}

/// The codes of [`block_findings`], each once.
pub fn block_codes(block: Node<'_>) -> BTreeSet<&'static str> {
    block_findings(block)
        .into_iter()
        .map(|finding| finding.code)
        .collect()
}

/// A value's text in a message: `'x'` for a string, its YAML for anything
/// else.
fn shown(node: Node<'_>) -> String {
    repr::node(node)
}

/// The text of a non-blank string.
fn non_blank(node: Node<'_>) -> Option<&str> {
    node.as_str().filter(|text| !text.trim().is_empty())
}

fn entries(node: Node<'_>) -> Option<crate::tree::Entries<'_>> {
    match node.value() {
        Value::Map(entries) => Some(entries),
        _ => None,
    }
}

/// The key of an entry as text (a non-string key is shown as YAML).
fn key_text(entry: crate::tree::Entry<'_>) -> String {
    match entry.key.value() {
        Value::Str(text) => text.to_string(),
        _ => shown(entry.key),
    }
}

/// Every broken constraint of the block `block`, in the order of its keys.
pub fn block_findings(block: Node<'_>) -> Vec<Finding> {
    let mut found = Vec::new();
    let Some(fields) = entries(block) else {
        return found;
    };
    for entry in fields {
        let value = entry.value;
        match entry.key.as_str() {
            Some("schema") => schema(value, &mut found),
            Some("schedule") => schedule(value, &mut found),
            Some("alert") => alert(value, &mut found),
            Some("entities") => entities(value, &mut found),
            Some("actions") => actions(value, &mut found),
            Some("scope") => scope(value, &mut found),
            Some("incident") => incident(value, &mut found),
            _ => {}
        }
    }
    found
}

fn schema(value: Node<'_>, found: &mut Vec<Finding>) {
    if matches!(value.value(), Value::Null) || value.as_str() == Some(SCHEMA) {
        return;
    }
    found.push(Finding {
        code: SCHEMA_CODE,
        path: vec![key("schema")],
        message: format!(
            "unknown platform schema {}: this block's schema is '{SCHEMA}'",
            shown(value)
        ),
    });
}

fn schedule(value: Node<'_>, found: &mut Vec<Finding>) {
    // A schedule that is not a mapping, or has no frequency, is the
    // model's to report (a mapping with a required `frequency`).
    let Some(fields) = entries(value) else {
        return;
    };
    let field = |name: &str| {
        fields
            .iter()
            .find(|entry| entry.key.as_str() == Some(name))
            .map(|entry| entry.value)
    };
    let frequency = field("frequency").filter(|node| !matches!(node.value(), Value::Null));
    let parsed_frequency = frequency.and_then(|node| node.as_str().and_then(Duration::parse));
    if let (Some(node), None) = (frequency, parsed_frequency) {
        found.push(Finding {
            code: FREQUENCY,
            path: vec![key("schedule"), key("frequency")],
            message: format!(
                "schedule.frequency {} is not NRT, <n>H or <n>D (n a positive whole number \
                 without a leading zero: 1H, 24H, 1D)",
                shown(node)
            ),
        });
    }
    let Some(lookback) = field("lookback").filter(|node| !matches!(node.value(), Value::Null))
    else {
        return;
    };
    let path = vec![key("schedule"), key("lookback")];
    let parsed = lookback.as_str().and_then(Duration::parse);
    let message = match parsed {
        None | Some(Duration::NearRealTime) => Some(format!(
            "schedule.lookback {} is not <n>H or <n>D (n a positive whole number without a \
             leading zero: 4H, 1D)",
            shown(lookback)
        )),
        Some(_) if parsed_frequency == Some(Duration::NearRealTime) => Some(
            "schedule.lookback is not supported with frequency NRT: a near-real-time rule \
             reads each event as it arrives"
                .to_owned(),
        ),
        // Past `u64` hours is past 30 days.
        Some(window)
            if window
                .hours()
                .is_none_or(|hours| hours > MAX_LOOKBACK_HOURS) =>
        {
            Some(format!(
                "schedule.lookback {} is over 30 days (720H): Graph refuses a lookback of more \
                 than 43,200 minutes when it enables the rule",
                shown(lookback)
            ))
        }
        Some(window) => match (window.hours(), parsed_frequency.and_then(Duration::hours)) {
            (Some(window), Some(every)) if window < every => Some(format!(
                "schedule.lookback {} is shorter than frequency {}: Graph requires the lookback \
                 to be at least the frequency",
                shown(lookback),
                frequency.map(shown).unwrap_or_default()
            )),
            _ => None,
        },
    };
    if let Some(message) = message {
        found.push(Finding {
            code: LOOKBACK,
            path,
            message,
        });
    }
}

fn alert(value: Node<'_>, found: &mut Vec<Finding>) {
    let Some(fields) = entries(value) else {
        return;
    };
    for entry in fields {
        let node = entry.value;
        if matches!(node.value(), Value::Null) {
            continue;
        }
        match entry.key.as_str() {
            // An empty severity is unset, as `null` is: deploy uses the
            // rule's `response.alert_severity`, else Medium.
            Some("severity")
                if !node
                    .as_str()
                    .is_some_and(|s| s.is_empty() || SEVERITIES.contains(&s)) =>
            {
                let meant = node
                    .as_str()
                    .and_then(|text| {
                        SEVERITIES
                            .iter()
                            .find(|severity| severity.eq_ignore_ascii_case(text))
                    })
                    .map(|severity| format!("; did you mean '{severity}'?"))
                    .unwrap_or_default();
                found.push(Finding {
                    code: SEVERITY,
                    path: vec![key("alert"), key("severity")],
                    message: format!(
                        "alert.severity {} is not Informational, Low, Medium, High or Critical \
                         (exact case){meant}",
                        shown(node)
                    ),
                });
            }
            Some("grouping")
                if !node
                    .as_str()
                    .is_some_and(|text| GROUPINGS.iter().any(|(name, _)| *name == text)) =>
            {
                found.push(Finding {
                    code: GROUPING,
                    path: vec![key("alert"), key("grouping")],
                    message: format!(
                        "alert.grouping {} is not alert_per_event or single_alert",
                        shown(node)
                    ),
                });
            }
            Some("custom_details") => custom_details(node, found),
            Some(field @ ("title" | "description")) => placeholders(field, node, found),
            _ => {}
        }
    }
}

fn custom_details(value: Node<'_>, found: &mut Vec<Finding>) {
    let base = [key("alert"), key("custom_details")];
    let Some(details) = entries(value) else {
        found.push(Finding {
            code: CUSTOM_DETAILS,
            path: base.to_vec(),
            message: format!(
                "alert.custom_details is a mapping of detail name to result column, not {}",
                shown(value)
            ),
        });
        return;
    };
    custom_details_limit(details, &base, found);
    for detail in details {
        let name = key_text(detail);
        let blank_name = detail
            .key
            .as_str()
            .is_none_or(|text| text.trim().is_empty());
        if blank_name {
            found.push(Finding {
                code: CUSTOM_DETAILS,
                path: base.to_vec(),
                message: format!("alert.custom_details has a blank or non-string name {name:?}"),
            });
            continue;
        }
        let path = at(&base, key(&name));
        match detail.value.value() {
            Value::Str(text) if text.trim().is_empty() => found.push(Finding {
                code: COLUMN,
                path,
                message: format!("custom detail {name:?} names no column: the value is blank"),
            }),
            Value::Str(_) => {}
            _ => found.push(Finding {
                code: CUSTOM_DETAILS,
                path,
                message: format!(
                    "custom detail {name:?} is a result column's name (a string), not {}",
                    shown(detail.value)
                ),
            }),
        }
    }
}

/// `microsoft_defender_custom_details_limit`: more than
/// [`MAX_CUSTOM_DETAILS`] details (Graph refuses a 21st when it creates the
/// rule), or names that alone take more than [`MAX_CUSTOM_DETAILS_BYTES`]
/// (Defender drops every detail from an alert whose details and values
/// exceed 4 KB; the values are known only when the rule runs).
fn custom_details_limit(
    details: crate::tree::Entries<'_>,
    base: &[PathSegment],
    found: &mut Vec<Finding>,
) {
    let names: usize = details
        .iter()
        .filter_map(|entry| entry.key.as_str())
        .map(str::len)
        .sum();
    let message = if details.len() > MAX_CUSTOM_DETAILS {
        format!(
            "alert.custom_details has {} details; Graph refuses more than {MAX_CUSTOM_DETAILS} \
             per rule",
            details.len()
        )
    } else if names > MAX_CUSTOM_DETAILS_BYTES {
        format!(
            "alert.custom_details' names alone are {names} bytes; Defender drops every custom \
             detail from an alert whose details and values exceed 4 KB"
        )
    } else {
        return;
    };
    found.push(Finding {
        code: CUSTOM_DETAILS_LIMIT,
        path: base.to_vec(),
        message,
    });
}

/// `microsoft_defender_placeholder_limit`: `alert.title` or
/// `alert.description` referencing more than [`MAX_PLACEHOLDER_COLUMNS`]
/// distinct columns as `{{Column}}`; Graph refuses it when it enables the
/// rule. A value that is not a string is the model's to report.
fn placeholders(field: &str, value: Node<'_>, found: &mut Vec<Finding>) {
    let Some(text) = value.as_str() else {
        return;
    };
    let columns = placeholder_columns(text);
    if columns.len() > MAX_PLACEHOLDER_COLUMNS {
        found.push(Finding {
            code: PLACEHOLDER_LIMIT,
            path: vec![key("alert"), key(field)],
            message: format!(
                "alert.{field} references {} columns ({}); Graph refuses more than \
                 {MAX_PLACEHOLDER_COLUMNS} per field",
                columns.len(),
                columns
                    .iter()
                    .map(|column| format!("{{{{{column}}}}}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        });
    }
}

/// A column name at `path`: a non-blank string.
fn column(value: Node<'_>, path: Vec<PathSegment>, label: &str, found: &mut Vec<Finding>) {
    if non_blank(value).is_none() {
        found.push(Finding {
            code: COLUMN,
            path,
            message: format!(
                "{label} is a result column's name, a non-blank string, not {}",
                shown(value)
            ),
        });
    }
}

fn kind_names(kinds: &[Kind]) -> String {
    kinds
        .iter()
        .map(|kind| kind.key)
        .collect::<Vec<_>>()
        .join(", ")
}

fn field_names(kind: &Kind) -> String {
    kind.fields
        .iter()
        .map(|(field, _)| *field)
        .collect::<Vec<_>>()
        .join(", ")
}

fn entities(value: Node<'_>, found: &mut Vec<Finding>) {
    if matches!(value.value(), Value::Null) {
        return;
    }
    let base = [key("entities")];
    let Some(kinds) = entries(value) else {
        found.push(Finding {
            code: ENTITY_KIND,
            path: base.to_vec(),
            message: format!(
                "entities is a mapping of entity kind to mappings, not {}",
                shown(value)
            ),
        });
        return;
    };
    for entry in kinds {
        let name = key_text(entry);
        let path = at(&base, key(&name));
        let Some(kind) = ENTITY_KINDS.iter().find(|kind| kind.key == name) else {
            found.push(Finding {
                code: ENTITY_KIND,
                path,
                message: format!(
                    "{name:?} is not an entity kind; the kinds are {}",
                    kind_names(&ENTITY_KINDS)
                ),
            });
            continue;
        };
        let mappings = match entry.value.value() {
            Value::Null => continue,
            Value::Seq(items) => items,
            _ => {
                found.push(Finding {
                    code: ENTITY_MAPPING,
                    path,
                    message: format!(
                        "entities.{name} is a list of mappings, not {}",
                        shown(entry.value)
                    ),
                });
                continue;
            }
        };
        for (index, mapping) in mappings.iter().enumerate() {
            let path = at(&path, PathSegment::Index(index));
            let label = format!("entities.{name}[{index}]");
            let fields = match entries(mapping) {
                Some(fields) if !fields.is_empty() => fields,
                _ => {
                    found.push(Finding {
                        code: ENTITY_MAPPING,
                        path,
                        message: format!(
                            "{label} maps no column: a mapping is a mapping with at least one of \
                             {}",
                            field_names(kind)
                        ),
                    });
                    continue;
                }
            };
            let mut shaped = true;
            for field in fields {
                let field_name = key_text(field);
                if kind.graph_field(&field_name).is_none() {
                    shaped = false;
                    found.push(Finding {
                        code: ENTITY_MAPPING,
                        path: path.clone(),
                        message: format!(
                            "{label}: {name} has no field {field_name:?}; its fields are {}",
                            field_names(kind)
                        ),
                    });
                    continue;
                }
                column(
                    field.value,
                    at(&path, key(&field_name)),
                    &format!("{label}.{field_name}"),
                    found,
                );
            }
            // A mapping that names a field its kind lacks is the shape's
            // finding: its author meant another field, or another kind.
            if shaped {
                identifiers(kind, fields, &label, &path, found);
            }
        }
    }
}

/// `microsoft_defender_entity_identifier`: a mapping that sets more than
/// [`MAX_ENTITY_IDENTIFIERS`] fields (Graph refuses it when it enables the
/// rule), and each field Graph requires of the kind's mappings
/// ([`super::ENTITY_IDENTIFIERS`]) that the mapping `fields` does not set. A
/// field set to a blank column is `microsoft_defender_column`'s, not a
/// missing one.
fn identifiers(
    kind: &Kind,
    fields: crate::tree::Entries<'_>,
    label: &str,
    path: &[PathSegment],
    found: &mut Vec<Finding>,
) {
    if fields.len() > MAX_ENTITY_IDENTIFIERS {
        found.push(Finding {
            code: ENTITY_IDENTIFIER,
            path: path.to_vec(),
            message: format!(
                "{label} sets {} fields: Graph maps between 1 and {MAX_ENTITY_IDENTIFIERS} \
                 identifiers to an entity and refuses more when it enables the rule; split the \
                 {} mapping in two",
                fields.len(),
                kind.key
            ),
        });
    }
    let Some(rules) = entity_identifiers(kind.key) else {
        return;
    };
    if !matches!(
        rules.source.evidence,
        Evidence::Observed | Evidence::Documented
    ) {
        return;
    }
    let set = |name: &str| fields.iter().any(|field| field.key.as_str() == Some(name));
    for (required, identifier) in rules.required {
        if set(required) {
            continue;
        }
        let graph = kind.graph_field(required).unwrap_or(required);
        found.push(Finding {
            code: ENTITY_IDENTIFIER,
            path: path.to_vec(),
            message: format!(
                "{label} does not set {required}: Graph refuses a {} mapping without it \
                 (identifier {identifier}, sent as {graph}); map {required} to the result \
                 column that holds it",
                kind.key
            ),
        });
    }
}

fn actions(value: Node<'_>, found: &mut Vec<Finding>) {
    if matches!(value.value(), Value::Null) {
        return;
    }
    let base = [key("actions")];
    let Some(actions) = entries(value) else {
        found.push(Finding {
            code: ACTION_KIND,
            path: base.to_vec(),
            message: format!(
                "actions is a mapping of automated action to targets, not {}",
                shown(value)
            ),
        });
        return;
    };
    for entry in actions {
        let name = key_text(entry);
        let path = at(&base, key(&name));
        let Some(action) = ACTIONS.iter().find(|action| action.key == name) else {
            found.push(Finding {
                code: ACTION_KIND,
                path,
                message: format!(
                    "{name:?} is not an automated action; the actions are {}",
                    kind_names(&ACTIONS)
                ),
            });
            continue;
        };
        let targets = match entry.value.value() {
            Value::Seq(items) if !items.is_empty() => items,
            _ => {
                found.push(Finding {
                    code: ACTION_TARGET,
                    path,
                    message: format!(
                        "actions.{name} is a non-empty list of targets, not {}",
                        shown(entry.value)
                    ),
                });
                continue;
            }
        };
        for (index, target) in targets.iter().enumerate() {
            let path = at(&path, PathSegment::Index(index));
            let label = format!("actions.{name}[{index}]");
            let fields = match entries(target) {
                Some(fields) if !fields.is_empty() => fields,
                _ => {
                    found.push(Finding {
                        code: ACTION_TARGET,
                        path,
                        message: format!(
                            "{label} names no target: a target is a mapping with at least one of \
                             {}",
                            field_names(action)
                        ),
                    });
                    continue;
                }
            };
            for field in fields {
                action_field(action, &label, &path, field, found);
            }
        }
    }
}

/// One field of the automated action `action`'s target at `path`.
fn action_field(
    action: &Kind,
    label: &str,
    path: &[PathSegment],
    field: crate::tree::Entry<'_>,
    found: &mut Vec<Finding>,
) {
    let name = action.key;
    let field_name = key_text(field);
    let field_path = at(path, key(&field_name));
    if action.graph_field(&field_name).is_none() {
        found.push(Finding {
            code: ACTION_TARGET,
            path: path.to_vec(),
            message: format!(
                "{label}: {name} takes no field {field_name:?}; its fields are {}",
                field_names(action)
            ),
        });
        return;
    }
    match field_name.as_str() {
        ISOLATION_TYPE => {
            if !field
                .value
                .as_str()
                .is_some_and(|text| ISOLATION_TYPES.contains(&text))
            {
                found.push(Finding {
                    code: ISOLATION,
                    path: field_path,
                    message: format!(
                        "{label}.isolation_type {} is not full or selective",
                        shown(field.value)
                    ),
                });
            }
        }
        DEVICE_GROUPS => {
            if !names(field.value) {
                found.push(Finding {
                    code: ACTION_TARGET,
                    path: field_path,
                    message: format!(
                        "{label}.device_groups is a non-empty list of device group names, not {}",
                        shown(field.value)
                    ),
                });
            }
        }
        _ => column(
            field.value,
            field_path,
            &format!("{label}.{field_name}"),
            found,
        ),
    }
}

/// Whether `value` is a non-empty list of non-blank strings.
fn names(value: Node<'_>) -> bool {
    match value.value() {
        Value::Seq(items) => {
            !items.is_empty() && items.iter().all(|item| non_blank(item).is_some())
        }
        _ => false,
    }
}

fn scope(value: Node<'_>, found: &mut Vec<Finding>) {
    if matches!(value.value(), Value::Null) {
        return;
    }
    let shaped = entries(value).is_some_and(|fields| {
        fields.len() == 1
            && fields.first().is_some_and(|field| {
                field.key.as_str() == Some(DEVICE_GROUPS) && names(field.value)
            })
    });
    if !shaped {
        found.push(Finding {
            code: SCOPE,
            path: vec![key("scope")],
            message: format!(
                "scope is {{device_groups: [...]}}, a non-empty list of device group names, \
                 not {}",
                shown(value)
            ),
        });
    }
}

fn incident(value: Node<'_>, found: &mut Vec<Finding>) {
    if matches!(value.value(), Value::Null) {
        return;
    }
    let shaped = entries(value).is_some_and(|fields| {
        fields.len() == 1
            && fields.first().is_some_and(|field| {
                field.key.as_str() == Some("exclude_from_correlation")
                    && matches!(field.value.value(), Value::Bool(_))
            })
    });
    if !shaped {
        found.push(Finding {
            code: INCIDENT,
            path: vec![key("incident")],
            message: format!(
                "incident is {{exclude_from_correlation: true or false}}, not {}",
                shown(value)
            ),
        });
    }
}
