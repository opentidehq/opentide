//! Which ATT&CK techniques each rule covers: those it lists, and those it
//! inherits from its objective or that objective's threats. `info catalog`
//! and `info coverage` read coverage from here, so they cannot disagree.
//!
//! Also which objectives a rule covers: the one it implements (direct), and
//! every other objective that includes a signal the rule implements
//! (indirect, RFC 0011): see [`crate::effective_signals`] and
//! [`rule_coverage`]. The signal library is [`Index::signals`]; this module
//! reads it, and keeps none of its own. Indirect coverage never reaches the
//! ATT&CK techniques above: those stay on the direct objective.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use indexmap::IndexMap;
use opentide_schema::objects::FieldRole;
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::technique;
use serde::Serialize;

use crate::fields::{as_list, get, mapping, role_values};
use crate::index::{Index, Signal, fold_uuid, holds_name, owner_uuid, scalar_text};
use crate::signals::{Entry, effective_signals, entries, takes_bindings};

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

/// The root of the object of `family` a reference names, in any case ([`Index::object`]).
fn lookup<'i>(index: &'i Index, family: &str, uuid: &str) -> Option<Node<'i>> {
    index.object(family, uuid)?.root()
}

/// The techniques an object lists itself, in authored order.
pub fn own_techniques(root: Node<'_>) -> Vec<String> {
    role_values(root, FieldRole::Techniques)
        .into_iter()
        .map(|(_, technique)| technique)
        .collect()
}

/// An objective's techniques: its own, else those of each threat it covers
/// that exists, each once. A threat is found in any case, as `validate` resolves
/// `objective.threats`.
fn objective_techniques(objective: Node<'_>, index: &Index) -> Vec<String> {
    let own = own_techniques(objective);
    if !own.is_empty() {
        return own;
    }
    let mut found: Vec<String> = Vec::new();
    let covered = mapping(objective, "objective").map(|section| get(section, "threats"));
    for threat in as_list(covered.flatten()) {
        if holds_name(threat)
            && let Some(parent) = lookup(index, "threat", &scalar_text(threat))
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

/// What a rule's `detection_model` names, as `validate` resolves it: the
/// objective it implements, as the index keys it, and the signal it narrows
/// that to, when it names one. A signal is found by [`Index::signal`], in any
/// case, and implemented through its owner; an objective is found in any case too
/// ([`Index::object`]). `None` when it names no objective of the index.
fn implemented<'i>(rule: Node<'_>, index: &'i Index) -> Option<(&'i str, Option<&'i Signal>)> {
    let Some(Value::Str(target)) = get(rule, "detection_model").map(Node::value) else {
        return None;
    };
    let signal = index.signal(target);
    let owner = signal.map_or(target, |signal| signal.owner.as_str());
    let objective = index.object("objective", owner)?;
    Some((objective.uuid.as_str(), signal))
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
    Some(implemented(rule, index)?.0)
}

/// A UUID as coverage reports it: in lower case, never trimmed (a padded UUID
/// is its own name, RFC 0011). Only what is written out is folded; an object
/// is found by [`Index::object`], which folds on its own.
fn fold(uuid: &str) -> String {
    fold_uuid(uuid).into_owned()
}

/// The library signals an objective's bindings (`reuse`) name, in entry
/// order, each once, lower case. A binding that resolves counts whatever code
/// `validate` gives it; one that does not, and any binding on a revision that
/// takes none, is left out.
pub fn bound_signals(objective: Node<'_>, index: &Index) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    if !takes_bindings(objective) {
        return found;
    }
    for entry in entries(objective) {
        if let Entry::Binding {
            reuse: Some(uuid), ..
        } = entry
            && index.signal(uuid).is_some()
        {
            let uuid = fold(uuid);
            if !found.contains(&uuid) {
                found.push(uuid);
            }
        }
    }
    found
}

/// The owners of the signals an objective binds, each once, lower case,
/// ascending, never the objective itself: its MISP relations to the
/// objectives whose signals it reuses (misp-1.0).
pub fn bound_owners(objective: Node<'_>, index: &Index) -> Vec<String> {
    let me = owner_uuid(objective).map(|uuid| fold(&uuid));
    let owners: BTreeSet<String> = bound_signals(objective, index)
        .iter()
        .filter_map(|uuid| index.signal(uuid))
        .map(|signal| fold(&signal.owner))
        .filter(|owner| Some(owner) != me.as_ref())
        .collect();
    owners.into_iter().collect()
}

/// Every objective's effective signals ([`effective_signals`]), by
/// lower-case UUID, in index order. An objective that repeats an earlier
/// one's UUID is not in it.
pub fn objective_signal_index(index: &Index) -> IndexMap<String, Vec<String>> {
    let mut found: IndexMap<String, Vec<String>> = IndexMap::new();
    for (uuid, objective) in bucket(index, "objective") {
        found
            .entry(fold(uuid))
            .or_insert_with(|| effective_signals(objective, index));
    }
    found
}

/// The threats an objective lists (`objective.threats`), lower case, each
/// once, ascending.
pub fn objective_threats(objective: Node<'_>) -> Vec<String> {
    let covered = mapping(objective, "objective").map(|section| get(section, "threats"));
    let threats: BTreeSet<String> = as_list(covered.flatten())
        .into_iter()
        // A number names a threat too (`threats: [5]`), by the text `validate` prints for it.
        .filter(|threat| holds_name(*threat))
        .map(|threat| fold(&scalar_text(threat)))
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

/// The objectives that include each signal, built once for a run over the
/// rules: signal (lower case) to objectives (lower case), in index order.
struct Includers(HashMap<String, Vec<String>>);

impl Includers {
    fn new(effective: &IndexMap<String, Vec<String>>) -> Self {
        let mut found: HashMap<String, Vec<String>> = HashMap::new();
        for (objective, signals) in effective {
            for signal in signals {
                found
                    .entry(signal.clone())
                    .or_default()
                    .push(objective.clone());
            }
        }
        Self(found)
    }
}

/// The coverage of one rule against `effective` ([`objective_signal_index`]);
/// `None` when it has no `detection_model` or that names no objective or
/// signal of the index.
fn derive(
    rule: Node<'_>,
    index: &Index,
    effective: &IndexMap<String, Vec<String>>,
    includers: &Includers,
) -> Option<RuleCoverage> {
    let (key, signal) = implemented(rule, index)?;
    let direct = fold(key);
    let (scope, signals) = match signal {
        Some(signal) => {
            let uuid = fold(&signal.uuid);
            (Some(uuid.clone()), vec![uuid])
        }
        None => (None, effective.get(&direct).cloned().unwrap_or_default()),
    };
    let mut via: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for signal in &signals {
        for objective in includers.0.get(signal).into_iter().flatten() {
            if *objective != direct {
                via.entry(objective).or_default().insert(signal);
            }
        }
    }
    let indirect = via
        .into_iter()
        .map(|(objective, via)| {
            let owns = via.iter().any(|uuid| {
                index
                    .signal(uuid)
                    .is_some_and(|signal| fold(&signal.owner) == objective)
            });
            IndirectCoverage {
                objective: objective.to_owned(),
                reason: if owns {
                    IndirectReason::Owns
                } else {
                    IndirectReason::Shares
                },
                via: via.into_iter().map(str::to_owned).collect(),
            }
        })
        .collect();
    Some(RuleCoverage {
        direct,
        scope,
        signals,
        indirect,
    })
}

/// What one rule covers, directly and indirectly (RFC 0011, "Coverage").
///
/// Reads the whole index for the call: for many rules, use
/// [`rule_coverage_index`].
pub fn rule_coverage(rule: Node<'_>, index: &Index) -> Option<RuleCoverage> {
    let effective = objective_signal_index(index);
    let includers = Includers::new(&effective);
    derive(rule, index, &effective, &includers)
}

/// Every rule's coverage that has any, by the rule's UUID as the index keys
/// it, in index order.
pub fn rule_coverage_index(index: &Index) -> IndexMap<String, RuleCoverage> {
    let effective = objective_signal_index(index);
    let includers = Includers::new(&effective);
    bucket(index, "rule")
        .into_iter()
        .filter_map(|(uuid, rule)| {
            Some((
                uuid.to_owned(),
                derive(rule, index, &effective, &includers)?,
            ))
        })
        .collect()
}

/// An objective a rule covers indirectly, as coverage output reports it
/// (`opentide info coverage`, the MCP `coverage` tool): [`IndirectCoverage`]
/// with the objective's threats.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IndirectObjective {
    /// The objective's UUID, lower case.
    pub objective: String,
    /// Why it is covered: `owns` or `shares`.
    pub reason: IndirectReason,
    /// Always true: the cover is of the shared signals, not of the
    /// objective's whole composition, and is not a second `detection_model`.
    pub partial: bool,
    /// The signals the rule implements that the objective includes,
    /// ascending.
    pub via: Vec<String>,
    /// The threats the objective lists (`objective.threats`), lower case,
    /// ascending. Their techniques are not the rule's.
    pub threats: Vec<String>,
}

/// What one rule covers, as coverage output reports it: the objective it
/// implements and the others it covers indirectly.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CoveredObjectives {
    /// The rule's UUID, as the index keys it (as `rules` lists it).
    pub rule: String,
    /// The objective the rule implements (UUID, lower case).
    pub direct: String,
    /// The signal a signal-level `detection_model` narrows the direct cover
    /// to, lower case.
    pub scope: Option<String>,
    /// The other objectives that include a signal the rule implements,
    /// ascending by UUID. Empty for a rule that shares none.
    pub indirect: Vec<IndirectObjective>,
}

/// What each of `rules` (UUIDs as the index keys them) covers, in the order
/// asked, for coverage output. A rule with no `detection_model`, or one that
/// names no objective or signal of the index, covers nothing and is left out.
///
/// The same derivation as [`rule_coverage_index`], run for the rules asked
/// alone: the objectives' signals and the includers of each signal are read
/// once, and each threat list once per objective.
pub fn covered_objectives<'r>(
    index: &Index,
    rules: impl IntoIterator<Item = &'r str>,
) -> Vec<CoveredObjectives> {
    let effective = objective_signal_index(index);
    let includers = Includers::new(&effective);
    let mut objectives: HashMap<String, Node<'_>> = HashMap::new();
    for (uuid, objective) in bucket(index, "objective") {
        objectives.entry(fold(uuid)).or_insert(objective);
    }
    let mut threats: HashMap<String, Vec<String>> = HashMap::new();
    let mut found = Vec::new();
    for uuid in rules {
        let Some(rule) = lookup(index, "rule", uuid) else {
            continue;
        };
        let Some(coverage) = derive(rule, index, &effective, &includers) else {
            continue;
        };
        let indirect = coverage
            .indirect
            .into_iter()
            .map(|covered| IndirectObjective {
                threats: threats
                    .entry(covered.objective.clone())
                    .or_insert_with(|| {
                        objectives
                            .get(&covered.objective)
                            .map(|objective| objective_threats(*objective))
                            .unwrap_or_default()
                    })
                    .clone(),
                objective: covered.objective,
                reason: covered.reason,
                partial: true,
                via: covered.via,
            })
            .collect();
        found.push(CoveredObjectives {
            rule: uuid.to_owned(),
            direct: coverage.direct,
            scope: coverage.scope,
            indirect,
        });
    }
    found
}

/// The rules that implement each library signal (lower-case UUID), by the
/// rule's UUID as the index keys it, ascending. A signal no rule implements
/// maps to none.
pub fn rules_by_signal(index: &Index) -> IndexMap<String, Vec<String>> {
    let mut found: IndexMap<String, Vec<String>> = index
        .signals
        .values()
        .map(|signal| (fold(&signal.uuid), Vec::new()))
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
