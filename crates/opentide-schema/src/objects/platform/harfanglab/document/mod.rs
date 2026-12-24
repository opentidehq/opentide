//! The two documents HarfangLab's deploy builds from a rule's `sigma` or `yara` block: the
//! Sigma rule ([`sigma`]) and the decomposed YARA rule ([`yara`]).
//!
//! Each form has this one builder. `opentide-compile` writes it into a `String`, which is what
//! a deploy sends; `opentide-analysis` writes it into a source map, so that `validate` and the
//! editor check that same text and put each finding on the field it comes from. A builder reads
//! the rule as it is loaded and hands the text to a [`Sink`] run by run, each with its
//! [`Origin`].
//!
//! It refuses nothing: what deploy refuses (a block that does not read, a key written twice in
//! one Sigma map, a name the tenant cannot take) is `opentide-compile`'s, before it calls a
//! builder.
//!
//! The `signature` form is not built here: deploy sends the author's text
//! ([`super::yara::deployed_signature`]) with `\n` line endings and a final line break, and
//! `validate` and the editor check the text as the author wrote it, so the two differ by those
//! line endings alone.
//!
//! Verus: out of scope (rule 3): finite tables of words and a few lookups, tested row by row

pub mod groups;
pub mod sigma;
pub mod yaml_write;
pub mod yara;

use crate::tree::{Node, Value};
use opentide_core::json::Json;

/// How a field's value is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Form {
    /// As the value reads: a string, or a number or boolean spelled as deploy spells it.
    Own,
    /// The whole value another way (`1.50` as `1.5`, `True` as `true`, the context `file` as
    /// `file.pe`, a uuid in its canonical form).
    Respelled,
    /// Deploy's own word for the value (the severity `Informational` as the level
    /// `informational`, an unknown one as `medium`).
    Translated,
}

/// What deploy writes for one field of the rule.
#[derive(Debug, Clone, Copy)]
pub struct FieldText<'a> {
    /// The field's path in the document (`["references", "public", "1"]`).
    pub field: &'a [String],
    /// All the text written for it, of which a run is a part.
    pub text: &'a str,
    /// How that text relates to the value.
    pub form: Form,
}

/// What a run of text deploy writes itself points at.
#[derive(Debug, Clone, Copy)]
pub enum At<'a> {
    /// The field: its value, or its key.
    Field(&'a [String]),
    /// The byte at this offset of a field's written text.
    Byte(FieldText<'a>, usize),
}

/// Where a run of a document comes from.
#[derive(Debug, Clone, Copy)]
pub enum Origin<'a> {
    /// Text deploy writes itself (a header, a key, a quote, an indent), about `field`.
    Generated {
        /// The field the text is about.
        field: &'a [String],
        /// Where it points.
        at: At<'a>,
    },
    /// The bytes of a field's written text from `from` on, as they are.
    Copied {
        /// The field and its text.
        value: FieldText<'a>,
        /// The offset of the run in that text.
        from: usize,
    },
    /// An escape: every byte of the run stands for the one character at `at`.
    Escape {
        /// The field and its text.
        value: FieldText<'a>,
        /// The offset of the character in that text.
        at: usize,
    },
}

/// What a builder writes a document into.
pub trait Sink {
    /// The next run of the document, never empty.
    fn run(&mut self, text: &str, origin: Origin<'_>);
}

impl Sink for String {
    fn run(&mut self, text: &str, _: Origin<'_>) {
        self.push_str(text);
    }
}

/// `rule_confidence_override` of a Sigma rule or a YARA file, and the meta `confidence` of the
/// decomposed rule, of an opentide `confidence`.
#[must_use]
pub fn confidence(confidence: &str) -> &'static str {
    match confidence {
        "Weak" => "weak",
        "Strong" => "strong",
        _ => "moderate",
    }
}

/// The Sigma document's `level`, and `rule_level_override`, of an alert severity.
#[must_use]
pub fn level(severity: &str) -> &'static str {
    match severity {
        "Informational" => "informational",
        "Low" => "low",
        "High" => "high",
        "Critical" => "critical",
        _ => "medium",
    }
}

/// The YARA score of a severity, `None` for a word that is none.
#[must_use]
pub fn score(severity: &str) -> Option<i64> {
    Some(match severity {
        "Informational" => 10,
        "Low" => 30,
        "Medium" => 50,
        "High" => 70,
        "Critical" => 90,
        _ => return None,
    })
}

/// The path `parts`, owned.
fn path(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

/// `base` and one step more.
fn child(base: &[String], step: impl Into<String>) -> Vec<String> {
    let mut path = base.to_vec();
    path.push(step.into());
    path
}

/// Whether `node` is `null`.
fn is_null(node: Node<'_>) -> bool {
    matches!(node.value(), Value::Null)
}

/// The node at `path` of `root`, `null` or not.
fn node_at<'a>(root: Node<'a>, path: &[&str]) -> Option<Node<'a>> {
    path.iter().try_fold(root, |node, step| match node.value() {
        Value::Map(_) => node.get(step),
        _ => None,
    })
}

/// The value at `path` of `root`, unless absent or `null`.
fn value_at<'a>(root: Node<'a>, path: &[&str]) -> Option<Node<'a>> {
    node_at(root, path).filter(|node| !is_null(*node))
}

/// The string at `path`, empty when it is absent or no string.
fn str_at<'a>(root: Node<'a>, path: &[&str]) -> &'a str {
    value_at(root, path)
        .and_then(Node::as_str)
        .unwrap_or_default()
}

/// `node` as deploy writes it where it writes text ([`Json::to_text`]), with its form: `text`
/// is how deploy spells it there, which the file may spell otherwise.
fn spelled(node: Node<'_>, text: String) -> (String, Form) {
    let own = match node.value() {
        Value::Str(value) | Value::Datetime(value) => value == text,
        Value::Int(_) | Value::Float(_) | Value::Bool(_) | Value::Null => {
            node.text() == Some(text.as_str())
        }
        Value::Seq(_) | Value::Map(_) => false,
    };
    (text, if own { Form::Own } else { Form::Respelled })
}

/// [`spelled`] as [`Json::to_text`] spells it.
fn as_text(node: Node<'_>) -> (String, Form) {
    spelled(node, Json::from_node(node).to_text())
}

/// `metadata.uuid` as the rule's id: a UUID in its canonical form, any other string as written,
/// any other value as compact JSON, and nothing when it is absent.
fn uuid(root: Node<'_>) -> (String, Form) {
    let Some(node) = node_at(root, &["metadata", "uuid"]) else {
        return (String::new(), Form::Own);
    };
    match node.as_str() {
        Some(text) => spelled(
            node,
            opentide_core::ids::canonical(text).unwrap_or_else(|| text.to_owned()),
        ),
        None => spelled(node, Json::from_node(node).to_compact()),
    }
}

/// `response.alert_severity`, or its default.
fn severity(root: Node<'_>) -> &str {
    value_at(root, &["response", "alert_severity"])
        .and_then(Node::as_str)
        .unwrap_or(crate::objects::response::DEFAULT_ALERT_SEVERITY)
}

/// The values of `references.public`, in order, each with its path: what the Sigma document's
/// `references` and the YARA meta's `references` hold.
fn public_references(root: Node<'_>) -> Vec<(Vec<String>, String, Form)> {
    let Some(Value::Map(entries)) = value_at(root, &["references", "public"]).map(Node::value)
    else {
        return Vec::new();
    };
    // By the key as the JSON of the rule names it: `1` and `"1"` are one member.
    let mut members: indexmap::IndexMap<String, Node<'_>> = indexmap::IndexMap::new();
    for entry in entries {
        members.insert(as_text(entry.key).0, entry.value);
    }
    let public = path(&["references", "public"]);
    members
        .into_iter()
        .map(|(key, node)| {
            let (text, form) = as_text(node);
            (child(&public, key), text, form)
        })
        .collect()
}
