//! The signal binding codes of an `objective::1.1` (RFC 0011, `validation.md` "Signal bindings"):
//! the `schema` check's step 4, which resolves against the full workspace index in every scope.
//!
//! A binding entry gets at most one code, the first that applies: `binding_requires_1_1` and
//! `signal_entry_mixed` come from the model, `invalid_uuid` from the model's read of `reuse`, and
//! this module gives the rest in order: `invalid_ref`, `self_signal`, `duplicate_signal`,
//! `signal_tlp`. An entry the model already refused (a `reuse` that is no UUIDv4, another key
//! beside it) gets none of them, whatever checks a run selects, so `--check` changes which codes
//! are reported and never which one an entry gets. A definition's `parent` is checked on its own.

use opentide_schema::tree::Node;

use super::{Graph, Subject, new_issue};
use crate::diagnostic::{ContextValue, Diagnostic};
use crate::index::fold_uuid;
use crate::signals::{Entry, entries, takes_bindings, tlp_of};

/// What an entry of `objective.signals` is called in a message: its `name`, else its UUID.
fn name_of(node: Node<'_>, uuid: &str) -> String {
    node.get("name")
        .and_then(Node::as_str)
        .filter(|name| !name.is_empty())
        .unwrap_or(uuid)
        .to_owned()
}

/// `objective.signals[position].<key>`.
fn at(position: usize, key: &str) -> Vec<String> {
    ["objective", "signals"]
        .into_iter()
        .map(str::to_owned)
        .chain([position.to_string(), key.to_owned()])
        .collect()
}

/// A position as a context value.
fn number(position: usize) -> ContextValue {
    ContextValue::Number(position.into())
}

/// `invalid_ref`: `value` is no definition of the signal library.
fn dangling(
    subject: &Subject<'_>,
    graph: &Graph<'_>,
    position: usize,
    key: &str,
    value: &str,
) -> Diagnostic {
    new_issue(
        subject,
        "invalid_ref",
        format!(
            "no signal definition {} in the workspace",
            opentide_schema::vocab::quote(value)
        ),
    )
    .at(at(position, key))
    .suggest(
        graph
            .suggest_ref("signal", value)
            .map(|uuid| fold_uuid(&uuid).into_owned()),
    )
    .with("value", fold_uuid(value).into_owned())
    .with("family", "signal")
}

/// The findings of one objective's signal entries: the codes of its bindings, in list order, and
/// those of its definitions' `parent`. None unless the document is an `objective::1.1`.
pub(super) fn signal_issues(
    subject: &Subject<'_>,
    root: Node<'_>,
    graph: &Graph<'_>,
) -> Vec<Diagnostic> {
    if !takes_bindings(root) {
        return Vec::new();
    }
    let entries = entries(root);
    // The definition entries of this objective, as (UUID, position, name): `self_signal` is a
    // binding of one of them, whoever owns the UUID.
    let defined: Vec<(&str, usize, String)> = entries
        .iter()
        .filter_map(|entry| match entry {
            Entry::Definition {
                position,
                node,
                uuid: Some(uuid),
            } => Some((*uuid, *position, name_of(*node, uuid))),
            _ => None,
        })
        .collect();
    let consumer = tlp_of(root);
    // The bindings that resolved so far, by UUID in lower case, with their position.
    let mut named: Vec<(String, usize)> = Vec::new();
    let mut out = Vec::new();
    for entry in &entries {
        match *entry {
            Entry::Definition { position, node, .. } => {
                let Some(parent) = node.get("parent").and_then(Node::as_str) else {
                    continue;
                };
                if graph.index.signal(parent).is_none() {
                    out.push(dangling(subject, graph, position, "parent", parent));
                }
            }
            Entry::Binding {
                position,
                reuse: Some(reuse),
                alone: true,
            } if opentide_core::ids::is_v4(reuse) => {
                let Some(signal) = graph.index.signal(reuse) else {
                    out.push(dangling(subject, graph, position, "reuse", reuse));
                    continue;
                };
                let lower = fold_uuid(reuse).into_owned();
                let issue = |code: &str, message: String| {
                    new_issue(subject, code, message)
                        .at(at(position, "reuse"))
                        .with("value", lower.as_str())
                };
                let name = name_of(signal.node.node(), &signal.uuid);
                let owner_root = signal.owner_node.node();
                let earlier = named
                    .iter()
                    .find(|(uuid, _)| *uuid == lower)
                    .map(|(_, at)| *at);
                if !named.iter().any(|(uuid, _)| *uuid == lower) {
                    named.push((lower.clone(), position));
                }
                if let Some((_, entry, own)) = defined
                    .iter()
                    .find(|(uuid, _, _)| uuid.eq_ignore_ascii_case(reuse))
                {
                    out.push(
                        issue(
                            "self_signal",
                            format!("{own} is defined in this objective; list it once"),
                        )
                        .with("entry", number(*entry)),
                    );
                } else if let Some(entry) = earlier {
                    out.push(
                        issue(
                            "duplicate_signal",
                            format!("{name} is already entry {entry} of this objective"),
                        )
                        .with("entry", number(entry)),
                    );
                } else if let Some((tlp, rank)) = consumer
                    && let Some((owner_tlp, owner_rank)) = tlp_of(owner_root)
                    && rank < owner_rank
                {
                    let owner_name = name_of(owner_root, &signal.owner);
                    out.push(
                        issue(
                            "signal_tlp",
                            format!(
                                "this objective is `TLP:{}`; {owner_name} is `TLP:{}`: a binding \
                                 may not widen distribution",
                                tlp.to_uppercase(),
                                owner_tlp.to_uppercase()
                            ),
                        )
                        .with("owner", fold_uuid(&signal.owner).into_owned())
                        .with("tlp", tlp)
                        .with("owner_tlp", owner_tlp),
                    );
                }
            }
            _ => {}
        }
    }
    out
}
