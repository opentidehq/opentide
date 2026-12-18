//! The signal library and the signal bindings of `objective::1.1` (RFC 0011, opentide#587).
//!
//! The library is [`Index::signals`]: each signal definition that is the first occurrence of its
//! UUID in index order, found without regard to case by [`Index::signal`]. An objective's
//! [`effective_signals`] are the library UUIDs its entries name. `validate` reads the same
//! entries for the binding codes (`validate::signals`), so what counts toward an objective and
//! what is reported on it cannot disagree.

use opentide_schema::configuration::models::TLP_ORDER;
use opentide_schema::objects::objective::DEFINITION_KEYS;
use opentide_schema::tree::{Node, Value};

use crate::fields::{as_list, get, mapping, schema_id, str_at};
use crate::index::{Index, definition_uuid, fold_uuid, owner_uuid};

/// The revision a binding needs.
pub(crate) const BINDING_SCHEMA: &str = "objective::1.1";

/// One entry of an objective's `signals`, read as the spec reads it.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Entry<'i> {
    /// A definition: a mapping with a `uuid` and no `reuse`. `uuid` is its text when it is a
    /// string.
    Definition {
        /// Its place in the list, from 0.
        position: usize,
        /// The mapping.
        node: Node<'i>,
        /// Its `uuid`, when a string.
        uuid: Option<&'i str>,
    },
    /// A binding: `reuse`, with no definition field beside it.
    Binding {
        /// Its place in the list, from 0.
        position: usize,
        /// The `reuse` value, when a string.
        reuse: Option<&'i str>,
        /// Whether `reuse` is the only key: another key is the model's unknown-key error, and no
        /// later code is reported for the entry.
        alone: bool,
    },
    /// An entry that is no definition and no binding: `reuse` beside a definition field, an entry
    /// with neither, a value that is no mapping.
    Other,
}

/// The entries of `objective.signals`, in list order.
pub(crate) fn entries(root: Node<'_>) -> Vec<Entry<'_>> {
    let signals = mapping(root, "objective").map(|section| get(section, "signals"));
    as_list(signals.flatten())
        .into_iter()
        .enumerate()
        .map(|(position, node)| {
            let Value::Map(keys) = node.value() else {
                return Entry::Other;
            };
            let carries_definition_field = keys
                .iter()
                .filter_map(|entry| entry.key.as_str())
                .any(|key| DEFINITION_KEYS.contains(&key));
            if node.get("reuse").is_some() {
                if carries_definition_field {
                    return Entry::Other;
                }
                return Entry::Binding {
                    position,
                    reuse: str_at(node, "reuse"),
                    alone: keys.len() == 1,
                };
            }
            if definition_uuid(node).is_some() {
                return Entry::Definition {
                    position,
                    node,
                    uuid: str_at(node, "uuid"),
                };
            }
            Entry::Other
        })
        .collect()
}

/// Whether the document is an `objective::1.1`, the revision that takes bindings.
pub(crate) fn takes_bindings(root: Node<'_>) -> bool {
    schema_id(root).as_deref() == Some(BINDING_SCHEMA)
}

/// An objective's `metadata.tlp` and its rank, least restrictive first (`clear` < `green` <
/// `amber` < `amber+strict` < `red`); `None` for a value that is not a `tlp` vocabulary value.
pub(crate) fn tlp_of(root: Node<'_>) -> Option<(&str, usize)> {
    let tlp = mapping(root, "metadata").and_then(|metadata| str_at(metadata, "tlp"))?;
    let rank = TLP_ORDER.iter().position(|name| *name == tlp)?;
    Some((tlp, rank))
}

/// The signals an objective includes (`effective_signals(objective)`, RFC 0011): the library
/// UUIDs its entries name, in list order, each once, lower case.
///
/// A definition counts when it is the library definition of its `uuid`: the first occurrence in
/// index order, and this objective's (a later duplicate is neither a library signal nor included,
/// whether it is in this objective or another file that shares its UUID). A binding counts when
/// the document is an `objective::1.1` and its `reuse` resolves to the library, whatever code
/// `validate` gives it (`self_signal`, `duplicate_signal`, `signal_tlp`). A binding that does not
/// resolve, any binding on another revision (`objective::1.0`) and an entry that mixes `reuse`
/// with definition fields are left out.
///
/// `objective` is the objective's document root; `index` is the workspace's, the full one in
/// every scope.
pub fn effective_signals(objective: Node<'_>, index: &Index) -> Vec<String> {
    let me = owner_uuid(objective).map(|id| fold_uuid(&id).into_owned());
    let bindings = takes_bindings(objective);
    let mut found: Vec<String> = Vec::new();
    for entry in entries(objective) {
        let (uuid, included) = match entry {
            Entry::Definition {
                node,
                uuid: Some(uuid),
                ..
            } => (
                uuid,
                index.signal(uuid).is_some_and(|signal| {
                    Some(fold_uuid(&signal.owner).into_owned()) == me
                        && signal.node.node().same_value(node)
                }),
            ),
            Entry::Binding {
                reuse: Some(uuid), ..
            } => (uuid, bindings && index.signal(uuid).is_some()),
            _ => continue,
        };
        let uuid = fold_uuid(uuid.trim()).into_owned();
        if included && !found.contains(&uuid) {
            found.push(uuid);
        }
    }
    found
}

impl Index {
    /// [`effective_signals`] of the objective whose document root is `objective`.
    pub fn effective_signals(&self, objective: Node<'_>) -> Vec<String> {
        effective_signals(objective, self)
    }
}
