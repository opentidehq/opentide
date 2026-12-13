//! Which ATT&CK techniques each rule covers: those it lists, and those it
//! inherits from its objective or that objective's threats. `info catalog`
//! and `info coverage` read coverage from here, so they cannot disagree.
//!
//! Also which objectives a rule covers: the one it implements (direct), and
//! every other objective that includes a signal the rule implements
//! (indirect, RFC 0011): see [`effective_signals`] and [`rule_coverage`].
//! Indirect coverage never reaches the ATT&CK techniques above: those stay
//! on the direct objective.

use std::collections::BTreeSet;

use indexmap::IndexMap;
use opentide_schema::objects::FieldRole;
use opentide_schema::objects::objective::DEFINITION_KEYS;
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::technique;
use serde::Serialize;

use crate::fields::{as_list, get, mapping, role_values, schema_id, str_at};
use crate::index::Index;

/// The objects of `family` in the index, by UUID.
pub fn bucket<'i>(index: &'i Index, family: &str) -> Vec<(&'i str, Node<'i>)> {
    index
        .objects
        .get(family)
        .map(|objects| {
            objects
                .iter()
                .filter_map(|(uuid, object)| Some((uuid.as_str(), object.root()?)))
                .collect()
        })
        .unwrap_or_default()
}

fn lookup<'i>(index: &'i Index, family: &str, uuid: &str) -> Option<Node<'i>> {
    index.objects.get(family)?.get(uuid)?.root()
}

/// The techniques an object lists itself, in authored order.
pub fn own_techniques(root: Node<'_>) -> Vec<String> {
    role_values(root, FieldRole::Techniques)
        .into_iter()
        .map(|(_, technique)| technique)
        .collect()
}

/// An objective's techniques: its own, else those of each threat it covers
/// that exists, each once.
fn objective_techniques(objective: Node<'_>, index: &Index) -> Vec<String> {
    let own = own_techniques(objective);
    if !own.is_empty() {
        return own;
    }
    let mut found: Vec<String> = Vec::new();
    let covered = mapping(objective, "objective").map(|section| get(section, "threats"));
    for threat in as_list(covered.flatten()) {
        if let Value::Str(uuid) = threat.value()
            && let Some(parent) = lookup(index, "threat", uuid)
        {
            for technique in own_techniques(parent) {
                if !found.contains(&technique) {
                    found.push(technique);
                }
            }
        }
    }
    found
}

/// The objective a rule implements: its `detection_model`, or the owner of
/// the signal it names.
pub fn rule_objective<'i>(rule: Node<'_>, index: &'i Index) -> Option<Node<'i>> {
    lookup(index, "objective", rule_objective_uuid(rule, index)?)
}

/// The UUID of the objective a rule implements, as the index keys it: its
/// `detection_model`, or the owner of the signal it names. `None` when that
/// is no objective of the index.
pub fn rule_objective_uuid<'i>(rule: Node<'_>, index: &'i Index) -> Option<&'i str> {
    let Some(Value::Str(target)) = get(rule, "detection_model").map(Node::value) else {
        return None;
    };
    let owner = index
        .signal(target)
        .map_or(target, |signal| signal.owner.as_str());
    index
        .objects
        .get("objective")?
        .get_key_value(owner)
        .map(|(uuid, _)| uuid.as_str())
}

/// The UUID an objective is indexed under: `metadata.uuid`, else `uuid`.
fn own_uuid(objective: Node<'_>) -> Option<&str> {
    mapping(objective, "metadata")
        .and_then(|metadata| str_at(metadata, "uuid"))
        .or_else(|| str_at(objective, "uuid"))
}

/// One entry of an objective's `signals`, read as the spec reads it.
enum Entry<'i> {
    /// A definition: its `uuid`.
    Definition(&'i str),
    /// A binding: its `reuse`.
    Binding(&'i str),
}

/// The entries of an objective's `signals` that are a definition with a
/// `uuid` or a binding that stands alone, in list order. An entry that is
/// neither (no `reuse` and no `uuid`, a `reuse` beside definition fields) is
/// skipped, as is every binding on `objective::1.0`.
fn entries(objective: Node<'_>) -> Vec<Entry<'_>> {
    let bindings_allowed = schema_id(objective).as_deref() != Some("objective::1.0");
    let signals = mapping(objective, "objective").map(|section| get(section, "signals"));
    let mut found = Vec::new();
    for entry in as_list(signals.flatten()) {
        let Value::Map(_) = entry.value() else {
            continue;
        };
        if let Some(reuse) = entry.get("reuse") {
            let alone = DEFINITION_KEYS.iter().all(|key| entry.get(key).is_none());
            if let Some(uuid) = reuse.as_str().filter(|_| alone && bindings_allowed) {
                found.push(Entry::Binding(uuid));
            }
        } else if let Some(uuid) = str_at(entry, "uuid") {
            found.push(Entry::Definition(uuid));
        }
    }
    found
}

/// Whether an object of the index claims the signal's UUID before the signal's
/// definition does (RFC 0011, decision 13: the library holds the first
/// occurrence of a UUID, in index order, so a UUID a threat, or an objective,
/// has is no signal). Index order: the families in order, the files of a
/// family in order, and in a file the object's own UUID before its signals.
fn shadowed(index: &Index, signal: &crate::index::Signal) -> bool {
    let wanted = signal.uuid.to_lowercase();
    let rank = |family: &str| index.families.iter().position(|name| name == family);
    let objective_rank = rank("objective");
    index.objects.iter().any(|(family, objects)| {
        let Some(position) = objects.keys().position(|key| key.to_lowercase() == wanted) else {
            return false;
        };
        if family == "objective" {
            // An objective's own UUID comes before its signals: the owner's
            // included, and any objective met before the owner.
            return objects
                .get_index_of(&signal.owner)
                .is_none_or(|owner| position <= owner);
        }
        rank(family)
            .zip(objective_rank)
            .is_some_and(|(this, objective)| this < objective)
    })
}

/// The library signal `uuid` names, in any case: the first occurrence of
/// the UUID, when it is a definition.
///
/// The one definition of the signal library here. It mirrors the first-occurrence rule
/// (RFC 0011, decision 13) that the index is to apply itself (opentide#589): when the
/// index holds only first occurrences, case-folded, this becomes `Index::signal`.
pub fn library_signal<'i>(index: &'i Index, uuid: &str) -> Option<&'i crate::index::Signal> {
    index
        .signal(&uuid.trim().to_lowercase())
        .filter(|signal| !shadowed(index, signal))
}

/// The signals an objective includes: the library UUIDs its entries name, in
/// list order, each once, lower case (RFC 0011, "Library and import").
///
/// A definition counts only when it is the library definition of its UUID
/// (the first occurrence in the index; a later duplicate is neither a
/// library signal nor included). A binding counts when it resolves to the
/// library, whatever code `validate` gives it (`self_signal`,
/// `duplicate_signal`, `signal_tlp`). A binding that does not resolve, a
/// binding on `objective::1.0` and an entry that mixes `reuse` with
/// definition fields are left out.
pub fn effective_signals(objective: Node<'_>, index: &Index) -> Vec<String> {
    let me = own_uuid(objective).map(str::to_lowercase);
    let mut found: Vec<String> = Vec::new();
    for entry in entries(objective) {
        let (Entry::Definition(uuid) | Entry::Binding(uuid)) = entry;
        let included = match entry {
            Entry::Definition(_) => library_signal(index, uuid)
                .is_some_and(|signal| Some(signal.owner.to_lowercase()) == me),
            Entry::Binding(_) => library_signal(index, uuid).is_some(),
        };
        let uuid = uuid.trim().to_lowercase();
        if included && !found.contains(&uuid) {
            found.push(uuid);
        }
    }
    found
}

/// The signals an objective binds that resolve to the library, in entry
/// order, each once, lower case: its effective signals it does not define
/// itself, and any it also defines.
pub fn bound_signals(objective: Node<'_>, index: &Index) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for entry in entries(objective) {
        if let Entry::Binding(uuid) = entry
            && library_signal(index, uuid).is_some()
        {
            let uuid = uuid.trim().to_lowercase();
            if !found.contains(&uuid) {
                found.push(uuid);
            }
        }
    }
    found
}

/// The owners of the signals an objective binds, each once, lower case,
/// ascending, never the objective itself: its MISP relations to the objectives
/// whose signals it reuses (misp-1.0).
pub fn bound_owners(objective: Node<'_>, index: &Index) -> Vec<String> {
    let me = own_uuid(objective).map(str::to_lowercase);
    let owners: BTreeSet<String> = bound_signals(objective, index)
        .iter()
        .filter_map(|uuid| library_signal(index, uuid))
        .map(|signal| signal.owner.to_lowercase())
        .filter(|owner| Some(owner) != me.as_ref())
        .collect();
    owners.into_iter().collect()
}

/// The threats an objective lists (`objective.threats`), lower case, each
/// once, ascending.
pub fn objective_threats(objective: Node<'_>) -> Vec<String> {
    let covered = mapping(objective, "objective").map(|section| get(section, "threats"));
    let threats: BTreeSet<String> = as_list(covered.flatten())
        .into_iter()
        .filter_map(|threat| threat.as_str().map(|uuid| uuid.trim().to_lowercase()))
        .filter(|uuid| !uuid.is_empty())
        .collect();
    threats.into_iter().collect()
}

/// Why a rule covers an objective it does not implement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum IndirectReason {
    /// The objective owns a signal the rule implements.
    Owns,
    /// The objective only includes (binds) the signals the rule implements.
    Shares,
}

impl IndirectReason {
    /// The reason as the docs and the JSON write it.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Owns => "owns",
            Self::Shares => "shares",
        }
    }
}

/// An objective a rule covers indirectly, and partially: only through the
/// signals it shares with what the rule implements.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IndirectCoverage {
    /// The objective's UUID, lower case.
    pub objective: String,
    /// Why it is covered: exactly one reason.
    pub reason: IndirectReason,
    /// The signals the rule implements that the objective includes,
    /// ascending.
    pub via: Vec<String>,
}

/// What one rule covers: its objective (direct) and the others that include
/// the signals it implements (indirect).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RuleCoverage {
    /// The objective the rule implements (UUID, lower case).
    pub direct: String,
    /// The signal a signal-level `detection_model` narrows the direct cover
    /// to.
    pub scope: Option<String>,
    /// The signals the rule implements (S): the signal it names, or the
    /// effective signals of the objective it names, in that order.
    pub signals: Vec<String>,
    /// The other objectives that include a signal of S, ascending by UUID.
    pub indirect: Vec<IndirectCoverage>,
}

/// Every objective's effective signals, by lower-case UUID, in index order.
pub fn objective_signal_index(index: &Index) -> IndexMap<String, Vec<String>> {
    bucket(index, "objective")
        .into_iter()
        .map(|(uuid, objective)| (uuid.to_lowercase(), effective_signals(objective, index)))
        .collect()
}

/// The objective of `index` that `uuid` names in any case, as a lower-case UUID.
fn objective_named(index: &Index, uuid: &str) -> Option<String> {
    let wanted = uuid.trim().to_lowercase();
    index
        .objects
        .get("objective")?
        .keys()
        .find(|key| key.to_lowercase() == wanted)
        .map(|key| key.to_lowercase())
}

/// The coverage of one rule against `effective` (see [`objective_signal_index`]);
/// `None` when it has no `detection_model` or that names no objective or
/// signal of the index.
fn derive(
    rule: Node<'_>,
    index: &Index,
    effective: &IndexMap<String, Vec<String>>,
) -> Option<RuleCoverage> {
    let target = str_at(rule, "detection_model")?;
    let (direct, scope, signals) = if let Some(signal) = library_signal(index, target) {
        let uuid = signal.uuid.to_lowercase();
        (signal.owner.to_lowercase(), Some(uuid.clone()), vec![uuid])
    } else {
        let objective = objective_named(index, target)?;
        let signals = effective.get(&objective).cloned().unwrap_or_default();
        (objective, None, signals)
    };
    let mut indirect: Vec<IndirectCoverage> = Vec::new();
    for (objective, included) in effective {
        if *objective == direct {
            continue;
        }
        let via: BTreeSet<&String> = signals.iter().filter(|s| included.contains(s)).collect();
        if via.is_empty() {
            continue;
        }
        let owns = via.iter().any(|uuid| {
            library_signal(index, uuid)
                .is_some_and(|signal| signal.owner.to_lowercase() == *objective)
        });
        indirect.push(IndirectCoverage {
            objective: objective.clone(),
            reason: if owns {
                IndirectReason::Owns
            } else {
                IndirectReason::Shares
            },
            via: via.into_iter().cloned().collect(),
        });
    }
    indirect.sort_by(|a, b| a.objective.cmp(&b.objective));
    Some(RuleCoverage {
        direct,
        scope,
        signals,
        indirect,
    })
}

/// What one rule covers, directly and indirectly (RFC 0011, "Coverage").
pub fn rule_coverage(rule: Node<'_>, index: &Index) -> Option<RuleCoverage> {
    derive(rule, index, &objective_signal_index(index))
}

/// Every rule's coverage that has any, by the rule's UUID as the index keys
/// it, in index order.
pub fn rule_coverage_index(index: &Index) -> IndexMap<String, RuleCoverage> {
    let effective = objective_signal_index(index);
    bucket(index, "rule")
        .into_iter()
        .filter_map(|(uuid, rule)| Some((uuid.to_owned(), derive(rule, index, &effective)?)))
        .collect()
}

/// The rules that implement each library signal (lower-case UUID), by the
/// rule's UUID as the index keys it, ascending. A signal no rule implements
/// maps to none.
pub fn rules_by_signal(index: &Index) -> IndexMap<String, Vec<String>> {
    let mut found: IndexMap<String, Vec<String>> = index
        .signals
        .keys()
        .map(|uuid| (uuid.to_lowercase(), Vec::new()))
        .collect();
    for (rule, coverage) in rule_coverage_index(index) {
        for signal in coverage.signals {
            if let Some(rules) = found.get_mut(&signal) {
                rules.push(rule.clone());
            }
        }
    }
    for rules in found.values_mut() {
        rules.sort();
    }
    found
}

/// What an object gets from its parents: a rule its objective's
/// techniques, an objective its threats'. May repeat the object's own.
pub fn inherited_techniques(family: &str, root: Node<'_>, index: &Index) -> Vec<String> {
    match family {
        "objective" => objective_techniques(root, index),
        "rule" => rule_objective(root, index)
            .map(|objective| objective_techniques(objective, index))
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}

/// The techniques one rule covers, kept apart by where they come from.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RuleTechniques {
    /// Listed by the rule, in authored order.
    pub own: Vec<String>,
    /// From its objective or that objective's threats, without its own.
    pub inherited: Vec<String>,
}

/// Every rule's techniques, in index order.
pub fn rule_technique_index(index: &Index) -> IndexMap<String, RuleTechniques> {
    bucket(index, "rule")
        .into_iter()
        .map(|(uuid, rule)| {
            let own = own_techniques(rule);
            let mut inherited: Vec<String> = Vec::new();
            for technique in inherited_techniques("rule", rule, index) {
                if !own.contains(&technique) && !inherited.contains(&technique) {
                    inherited.push(technique);
                }
            }
            (uuid.to_owned(), RuleTechniques { own, inherited })
        })
        .collect()
}

/// Whether `candidate` answers a query for `requested`: case-insensitive,
/// and a parent technique covers its sub-techniques.
///
/// The one predicate coverage, the catalog filter and the generated docs share
/// ([`opentide_schema::vocab::technique::covers`], proved).
pub fn technique_covers(requested: &str, candidate: &str) -> bool {
    technique::covers(requested, candidate)
}

/// The rules that cover one technique (`info coverage`'s document).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[non_exhaustive]
pub struct TechniqueMatch {
    /// The technique asked for, trimmed.
    pub technique: String,
    /// Every covering rule: those that list it first.
    pub rules: Vec<String>,
    /// How many.
    pub count: usize,
    /// Rules whose own list covers it.
    pub own: Vec<String>,
    /// Rules that cover it only through their objective or its threats.
    pub inherited: Vec<String>,
    /// The technique ids that matched, sorted.
    pub matched_techniques: Vec<String>,
}

/// The rules of `index` that cover `technique`.
pub fn match_technique(
    technique: &str,
    index: &IndexMap<String, RuleTechniques>,
) -> TechniqueMatch {
    let needle = technique.trim();
    let wanted = technique::fold(needle);
    let covers =
        |candidate: &&String| technique::covers_folded(&wanted, &technique::fold(candidate));
    let mut own = Vec::new();
    let mut inherited = Vec::new();
    let mut matched = std::collections::BTreeSet::new();
    for (uuid, techniques) in index {
        let own_hits: Vec<&String> = techniques.own.iter().filter(covers).collect();
        let inherited_hits: Vec<&String> = techniques.inherited.iter().filter(covers).collect();
        matched.extend(own_hits.iter().map(|t| (*t).clone()));
        matched.extend(inherited_hits.iter().map(|t| (*t).clone()));
        if !own_hits.is_empty() {
            own.push(uuid.clone());
        } else if !inherited_hits.is_empty() {
            inherited.push(uuid.clone());
        }
    }
    let rules: Vec<String> = own.iter().chain(&inherited).cloned().collect();
    TechniqueMatch {
        technique: needle.to_owned(),
        count: rules.len(),
        rules,
        own,
        inherited,
        matched_techniques: matched.into_iter().collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_parent_covers_its_subtechniques_only() {
        assert!(technique_covers("T1059", "t1059.001"));
        assert!(technique_covers(" t1059 ", "T1059"));
        assert!(!technique_covers("T1059.001", "T1059"));
        assert!(!technique_covers("T105", "T1059"));
        assert!(!technique_covers(" ", "T1059"));
    }

    #[test]
    fn own_rules_come_first_and_matches_are_sorted() {
        let mut index = IndexMap::new();
        index.insert(
            "b".to_owned(),
            RuleTechniques {
                own: Vec::new(),
                inherited: vec!["T1059.003".into()],
            },
        );
        index.insert(
            "a".to_owned(),
            RuleTechniques {
                own: vec!["T1059.001".into()],
                inherited: vec!["T1059".into()],
            },
        );
        index.insert("c".to_owned(), RuleTechniques::default());
        let found = match_technique("T1059 ", &index);
        assert_eq!(found.technique, "T1059");
        assert_eq!(found.rules, ["a", "b"]);
        assert_eq!(found.own, ["a"]);
        assert_eq!(found.inherited, ["b"]);
        assert_eq!(found.count, 2);
        assert_eq!(
            found.matched_techniques,
            ["T1059", "T1059.001", "T1059.003"]
        );
    }
}
