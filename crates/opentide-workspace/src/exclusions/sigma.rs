//! Sigma for HarfangLab: a selection `opentide_exclusion_<name>` per entry in
//! the document deploy sends, and `condition` becomes `(<condition>) and not
//! 1 of opentide_exclusion_*` (harfanglab-1.0, "Exclusions").
//!
//! The base is the whole document that [`document::sigma`] writes of the
//! rule. That one writer writes the added selections and the condition too,
//! so a value is quoted here as it is in the rule's own selections.
//!
//! Verus: out of scope (rule 5): writes each value as Sigma reads it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::codes;
use opentide_core::json::Json;
use opentide_core::stitched::Stitched;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};
use opentide_schema::objects::platform::harfanglab::document;
use opentide_schema::tree::{Node, Value};
use opentide_sigma::Dialect;
use opentide_sigma::rule::{self, What};

use super::{Refusal, Term};

/// What the names of the selections opentide writes start with.
const PREFIX: &str = "opentide_exclusion_";

/// The line the detection starts with. No scalar of the document holds it at
/// the start of a line: the writer indents every line of one.
const DETECTION: &str = "\ndetection:\n";

/// The key of the condition, one level in, where no line of a selection is.
const CONDITION: &str = "    condition: ";

/// The parts of a document: what is before the condition's line, that line
/// (with the lines of a block scalar), and what follows it.
struct Parts {
    condition: usize,
    tail: usize,
}

impl Parts {
    /// `None` when `text` is no document of the writer's.
    fn of(text: &str) -> Option<Self> {
        let detection = text.find(DETECTION)? + DETECTION.len();
        let mut at = detection;
        let mut condition = None;
        for line in text.get(detection..)?.split_inclusive('\n') {
            if condition.is_none() && line.starts_with(CONDITION) {
                condition = Some(at);
            } else if !line.starts_with([' ', '\n']) {
                break;
            }
            at += line.len();
        }
        Some(Self {
            condition: condition?,
            tail: at,
        })
    }
}

/// The lines the writer writes for `selections` and `condition` under
/// `detection`: the selections, and the condition.
fn written(selections: Vec<Json>, condition: &str) -> Option<(String, String)> {
    let sigma = Json::object([
        (
            "logsource",
            Json::object([("product", Json::str("windows"))]),
        ),
        ("selections", Json::Array(selections)),
        ("condition", Json::str(condition)),
    ]);
    let root = Json::object([(
        "configurations",
        Json::object([("harfanglab", Json::object([("sigma", sigma)]))]),
    )]);
    let root = crate::json_node::json_node(&root).ok()?;
    let mut text = String::new();
    document::sigma::write(root.node(), None, &mut text)?;
    let start = text.find(DETECTION)? + DETECTION.len();
    let parts = Parts::of(&text)?;
    Some((
        text.get(start..parts.condition)?.to_owned(),
        text.get(parts.condition..parts.tail)?.to_owned(),
    ))
}

/// The selection of `entry`, one map: `None` when it has no `match`.
pub(super) fn selection(entry: &Exclusion) -> Result<Option<String>, (usize, Refusal)> {
    let Some(conditions) = entry.r#match.as_deref() else {
        return Ok(None);
    };
    let name = format!("{PREFIX}{}", entry.name.replace('-', "_"));
    let mut keys: Vec<(&str, Option<&str>)> = Vec::new();
    let mut fields = Vec::new();
    for (at, condition) in conditions.iter().enumerate() {
        let (modifier, value) = value(condition).map_err(|why| (at, why))?;
        let key = (condition.field.as_str(), modifier);
        if keys.contains(&key) {
            let refusal = Refusal {
                code: codes::EXCLUSION_INVALID,
                why: format!(
                    "`{}` with one operator twice in an entry: a Sigma selection holds a field \
                     and its modifier once",
                    condition.field
                ),
            };
            return Err((at, refusal));
        }
        keys.push(key);
        fields.push(Json::object([
            ("name", Json::str(&name)),
            ("field", Json::str(&condition.field)),
            (
                "modifiers",
                Json::Array(modifier.into_iter().map(Json::str).collect()),
            ),
            ("value", value),
        ]));
    }
    let (text, _) = written(fields, "x").ok_or_else(|| {
        let why = "a value that no Sigma selection holds".to_owned();
        (0, Refusal::operator(why))
    })?;
    Ok(Some(text))
}

/// The modifier of `condition` and its value.
fn value(condition: &Condition) -> Result<(Option<&'static str>, Json), Refusal> {
    let text = |value: &str| Json::Str(literal(value));
    Ok(match &condition.operator {
        Operator::Is(values) => {
            // The writer refuses a boolean in a list, as the block's model does.
            if values.len() > 1 && values.iter().any(|value| matches!(value, Literal::Bool(_))) {
                return Err(Refusal::operator(format!(
                    "a boolean in the list of `{}`: a Sigma list holds texts and numbers",
                    condition.field
                )));
            }
            let values = values.iter().map(|value| match value {
                Literal::Str(value) => text(value),
                Literal::Int(value) => Json::Int(*value),
                Literal::Float(value) => Json::Float(*value),
                Literal::Bool(value) => Json::Bool(*value),
            });
            (None, one_or_all(values.collect()))
        }
        Operator::Contains(value) => (Some("contains"), text(value)),
        Operator::StartsWith(value) => (Some("startswith"), text(value)),
        Operator::EndsWith(value) => (Some("endswith"), text(value)),
        Operator::Cidr(ranges) => {
            let ranges = ranges.iter().map(|range| Json::Str(super::network(range)));
            (Some("cidr"), one_or_all(ranges.collect()))
        }
    })
}

fn one_or_all(mut values: Vec<Json>) -> Json {
    match values.len() {
        1 => values.remove(0),
        _ => Json::Array(values),
    }
}

/// `value` with what Sigma reads as a wildcard or an escape escaped.
fn literal(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    for c in value.chars() {
        if matches!(c, '\\' | '*' | '?') {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let whole = || Stitched::around(base).query(0, base.len());
    let Some(parts) = Parts::of(base) else {
        return whole();
    };
    let own = base.get(parts.condition..parts.tail).unwrap_or_default();
    let Some((_, line)) = condition_of(own)
        .and_then(|own| written(Vec::new(), &format!("({own}) and not 1 of {PREFIX}*")))
    else {
        return whole();
    };
    let mut document = Stitched::around(base).query(0, parts.condition);
    for (at, term) in terms.iter().enumerate() {
        if let Term::Matched(selection) = term {
            document = document.entry(at, selection);
        }
    }
    // Each line of the author's condition that the new one has as it is.
    let mut done = CONDITION.len().min(line.len());
    document = document.glue(line.get(..done).unwrap_or_default());
    let mut at = parts.condition;
    for own in own.split_inclusive('\n') {
        let text = own
            .strip_prefix(CONDITION)
            .unwrap_or(own)
            .trim()
            .trim_matches(['"', '\'']);
        let header = own.starts_with(CONDITION) && text.starts_with('|');
        let found = (!text.is_empty() && !header)
            .then(|| Some((own.find(text)?, line.get(done..)?.find(text)?)))
            .flatten();
        if let Some((from, to)) = found {
            document = document
                .glue(line.get(done..done + to).unwrap_or_default())
                .query(at + from, at + from + text.len());
            done += to + text.len();
        }
        at += own.len();
    }
    document
        .glue(line.get(done..).unwrap_or_default())
        .query(parts.tail, base.len())
}

/// The condition that `lines`, the document's line of it, holds.
fn condition_of(lines: &str) -> Option<String> {
    let loaded = opentide_schema::node::load(lines).ok()?;
    Some(Json::from_node(loaded.root_node()?.get("condition")?).to_text())
}

/// The first of the rule's own selections named as opentide names the ones it
/// writes, as the sentence of `exclusion_duplicate`.
pub(super) fn reserved(base: &str) -> Option<String> {
    let loaded = opentide_schema::node::load(base).ok()?;
    let detection = loaded.root_node().and_then(|root| root.get("detection"));
    let Value::Map(selections) = detection.map(Node::value)? else {
        return None;
    };
    let name = selections
        .iter()
        .filter_map(|entry| entry.key.as_str())
        .find(|name| name.starts_with(PREFIX))?;
    Some(format!(
        "the rule's selection {name:?} starts with `{PREFIX}`, which names the selections \
         opentide writes for exclusions: rename it"
    ))
}

/// Why no `raw` is taken.
pub(super) fn raw_fault() -> (&'static str, String) {
    (
        codes::EXCLUSION_OPERATOR_UNSUPPORTED,
        "is not taken by harfanglab, whose exclusions are Sigma selections: write `match`"
            .to_owned(),
    )
}

/// The errors the language check finds in `document`, by code and message, and
/// an `all of` that asks for the selections of exclusions.
pub(super) fn errors(document: &str) -> Vec<(String, String)> {
    let mut found: Vec<(String, String)> = opentide_sigma::analyze(document, Dialect::HarfangLab)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect();
    found.extend(every_selection(document).map(|selector| {
        (
            codes::EXCLUSION_QUERY.to_owned(),
            format!(
                "`{selector}` in the rule's condition would ask for the exclusion's selection \
                 too, and no longer say what the rule means: name the rule's own selections, \
                 `all of selection*`"
            ),
        )
    }));
    found
}

/// The first `all of` of the condition that takes the selection of an
/// exclusion.
fn every_selection(document: &str) -> Option<String> {
    let file = rule::read(document, Dialect::HarfangLab).ok()?;
    let What::Detection(detection) = &file.documents.first()?.what else {
        return None;
    };
    let mut added = detection
        .searches
        .iter()
        .map(|search| search.name.text.as_str())
        .filter(|name| name.starts_with(PREFIX));
    added.find_map(|name| {
        detection
            .conditions
            .of
            .iter()
            .find_map(|condition| condition.expr.every_with(name))
    })
}
