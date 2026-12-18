//! Which ATT&CK techniques each rule covers: those it lists, and those it
//! inherits from its objective or that objective's threats. `info catalog`
//! and `info coverage` read coverage from here, so they cannot disagree.
//!
//! Also which objectives a rule covers: the one it implements (direct), and
//! every other objective that includes a signal the rule implements
//! (indirect, RFC 0011): see [`effective_signals`] and [`rule_coverage`].
//! Indirect coverage never reaches the ATT&CK techniques above: those stay
//! on the direct objective.

use std::collections::{BTreeMap, BTreeSet, HashMap};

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
/// that exists (a UUID in any case), each once.
fn objective_techniques(objective: Node<'_>, index: &Index, library: &Library) -> Vec<String> {
    let own = own_techniques(objective);
    if !own.is_empty() {
        return own;
    }
    let mut found: Vec<String> = Vec::new();
    let covered = mapping(objective, "objective").map(|section| get(section, "threats"));
    for threat in as_list(covered.flatten()) {
        if let Value::Str(uuid) = threat.value()
            && let Some(parent) = library
                .object_key("threat", uuid)
                .and_then(|key| lookup(index, "threat", key))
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
///
/// Builds a [`Library`] for the call: to resolve many rules, build one and
/// use [`Library::rule_objective`].
pub fn rule_objective<'i>(rule: Node<'_>, index: &'i Index) -> Option<Node<'i>> {
    Library::new(index).rule_objective(rule, index)
}

/// The UUID of the objective a rule implements, as the index keys it: its
/// `detection_model`, or the owner of the signal it names. `None` when that
/// is no objective of the index.
///
/// Builds a [`Library`] for the call, as [`rule_objective`] does.
pub fn rule_objective_uuid<'i>(rule: Node<'_>, index: &'i Index) -> Option<&'i str> {
    let key = Library::new(index).rule_objective_key(rule)?.to_owned();
    index
        .objects
        .get("objective")?
        .get_key_value(&key)
        .map(|(uuid, _)| uuid.as_str())
}

/// The UUID an objective is indexed under, as the index reads it: `uuid`,
/// else `metadata.uuid`.
fn own_uuid(objective: Node<'_>) -> Option<&str> {
    str_at(objective, "uuid")
        .or_else(|| mapping(objective, "metadata").and_then(|metadata| str_at(metadata, "uuid")))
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

/// A UUID as every comparison reads it: without regard to case or the
/// whitespace around it.
fn fold(uuid: &str) -> String {
    uuid.trim().to_lowercase()
}

/// A definition of the signal library: the first occurrence of its UUID.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LibrarySignal {
    /// The signal's UUID, lower case.
    pub uuid: String,
    /// The UUID of the objective that defines it, lower case.
    pub owner: String,
    /// That objective as the index keys it.
    pub owner_key: String,
}

/// Who holds the first occurrence of a UUID.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Claim {
    /// An object of the index: its family and key.
    Object { family: String, key: String },
    /// A signal definition.
    Signal(LibrarySignal),
}

/// The identifiers of a workspace in index order, each claimed by its first
/// occurrence, case folded (RFC 0011, "Library and import", decisions 8, 10
/// and 13): the signal library, and what any other UUID names.
///
/// Index order is the families `threat`, `objective`, `rule`, the objects of
/// a family as the index met them (the workspace paths in byte order), and
/// in an objective its own UUID before its definitions in list order. A
/// definition is in the library only when it is the first occurrence of its
/// UUID, so a UUID a threat, a rule, another objective or an earlier
/// definition uses first is no signal, and a `detection_model` resolves to
/// whatever holds its first occurrence.
///
/// Build one per walk: it reads the whole index.
#[derive(Debug, Clone, Default)]
pub struct Library {
    claims: IndexMap<String, Claim>,
}

impl Library {
    /// The first occurrences of `index`.
    pub fn new(index: &Index) -> Self {
        let mut claims: IndexMap<String, Claim> = IndexMap::new();
        let first = ["threat", "objective", "rule"];
        let others = index
            .objects
            .keys()
            .map(String::as_str)
            .filter(|family| !first.contains(family));
        for family in first.iter().copied().chain(others) {
            let Some(objects) = index.objects.get(family) else {
                continue;
            };
            for (key, object) in objects {
                claims.entry(fold(key)).or_insert_with(|| Claim::Object {
                    family: family.to_owned(),
                    key: key.clone(),
                });
                if family != "objective" {
                    continue;
                }
                let Some(root) = object.root() else {
                    continue;
                };
                for entry in entries(root) {
                    if let Entry::Definition(uuid) = entry {
                        claims.entry(fold(uuid)).or_insert_with(|| {
                            Claim::Signal(LibrarySignal {
                                uuid: fold(uuid),
                                owner: fold(key),
                                owner_key: key.clone(),
                            })
                        });
                    }
                }
            }
        }
        Self { claims }
    }

    /// The library signal `uuid` names, in any case: the first occurrence of
    /// the UUID, when it is a definition.
    pub fn signal(&self, uuid: &str) -> Option<&LibrarySignal> {
        match self.claims.get(&fold(uuid))? {
            Claim::Signal(signal) => Some(signal),
            Claim::Object { .. } => None,
        }
    }

    /// Every signal of the library, in index order.
    pub fn signals(&self) -> impl Iterator<Item = &LibrarySignal> {
        self.claims.values().filter_map(|claim| match claim {
            Claim::Signal(signal) => Some(signal),
            Claim::Object { .. } => None,
        })
    }

    /// The key of the object of `family` that `uuid` names, in any case,
    /// when that object holds the first occurrence of the UUID.
    pub fn object_key(&self, family: &str, uuid: &str) -> Option<&str> {
        match self.claims.get(&fold(uuid))? {
            Claim::Object { family: of, key } if of == family => Some(key),
            _ => None,
        }
    }

    /// The key of the objective a rule implements: what its `detection_model`
    /// resolves to (its first occurrence, in any case), or the owner of that
    /// signal. `None` when it names no objective or signal.
    pub fn rule_objective_key(&self, rule: Node<'_>) -> Option<&str> {
        match self.claims.get(&fold(str_at(rule, "detection_model")?))? {
            Claim::Signal(signal) => Some(&signal.owner_key),
            Claim::Object { family, key } if family == "objective" => Some(key),
            Claim::Object { .. } => None,
        }
    }

    /// The objective a rule implements ([`Self::rule_objective_key`]), read
    /// from `index`.
    pub fn rule_objective<'i>(&self, rule: Node<'_>, index: &'i Index) -> Option<Node<'i>> {
        lookup(index, "objective", self.rule_objective_key(rule)?)
    }

    /// The signals an objective includes: the library UUIDs its entries name,
    /// in list order, each once, lower case (RFC 0011, "Library and import").
    ///
    /// A definition counts only when it is the library definition of its UUID
    /// (the first occurrence in the index; a later duplicate is neither a
    /// library signal nor included). A binding counts when it resolves to the
    /// library, whatever code `validate` gives it (`self_signal`,
    /// `duplicate_signal`, `signal_tlp`). A binding that does not resolve, a
    /// binding on `objective::1.0` and an entry that mixes `reuse` with
    /// definition fields are left out.
    pub fn effective_signals(&self, objective: Node<'_>) -> Vec<String> {
        let me = own_uuid(objective).map(fold);
        let mut found: Vec<String> = Vec::new();
        for entry in entries(objective) {
            let (Entry::Definition(uuid) | Entry::Binding(uuid)) = entry;
            let included = self.signal(uuid).is_some_and(|signal| match entry {
                Entry::Definition(_) => Some(&signal.owner) == me.as_ref(),
                Entry::Binding(_) => true,
            });
            let uuid = fold(uuid);
            if included && !found.contains(&uuid) {
                found.push(uuid);
            }
        }
        found
    }

    /// The signals an objective binds that resolve to the library, in entry
    /// order, each once, lower case: its effective signals it does not define
    /// itself, and any it also defines.
    pub fn bound_signals(&self, objective: Node<'_>) -> Vec<String> {
        let mut found: Vec<String> = Vec::new();
        for entry in entries(objective) {
            if let Entry::Binding(uuid) = entry
                && self.signal(uuid).is_some()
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
    pub fn bound_owners(&self, objective: Node<'_>) -> Vec<String> {
        let me = own_uuid(objective).map(fold);
        let owners: BTreeSet<String> = self
            .bound_signals(objective)
            .iter()
            .filter_map(|uuid| self.signal(uuid))
            .map(|signal| signal.owner.clone())
            .filter(|owner| Some(owner) != me.as_ref())
            .collect();
        owners.into_iter().collect()
    }

    /// Every objective's effective signals, by lower-case UUID, in index
    /// order. An objective that repeats an earlier one's UUID is not in it.
    pub fn objective_signals(&self, index: &Index) -> IndexMap<String, Vec<String>> {
        let mut found: IndexMap<String, Vec<String>> = IndexMap::new();
        for (uuid, objective) in bucket(index, "objective") {
            found
                .entry(fold(uuid))
                .or_insert_with(|| self.effective_signals(objective));
        }
        found
    }
}

/// The library signal `uuid` names, in any case. Builds a [`Library`] for the
/// call: look up many with one.
pub fn library_signal(index: &Index, uuid: &str) -> Option<LibrarySignal> {
    Library::new(index).signal(uuid).cloned()
}

/// The signals an objective includes ([`Library::effective_signals`]).
pub fn effective_signals(objective: Node<'_>, index: &Index) -> Vec<String> {
    Library::new(index).effective_signals(objective)
}

/// The signals an objective binds ([`Library::bound_signals`]).
pub fn bound_signals(objective: Node<'_>, index: &Index) -> Vec<String> {
    Library::new(index).bound_signals(objective)
}

/// The owners of the signals an objective binds ([`Library::bound_owners`]).
pub fn bound_owners(objective: Node<'_>, index: &Index) -> Vec<String> {
    Library::new(index).bound_owners(objective)
}

/// The threats an objective lists (`objective.threats`), lower case, each
/// once, ascending.
pub fn objective_threats(objective: Node<'_>) -> Vec<String> {
    let covered = mapping(objective, "objective").map(|section| get(section, "threats"));
    let threats: BTreeSet<String> = as_list(covered.flatten())
        .into_iter()
        .filter_map(|threat| threat.as_str().map(fold))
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
    Library::new(index).objective_signals(index)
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

/// The coverage of one rule against `effective` (see
/// [`Library::objective_signals`]); `None` when it has no `detection_model` or
/// that names no objective or signal of the index.
fn derive(
    rule: Node<'_>,
    library: &Library,
    effective: &IndexMap<String, Vec<String>>,
    includers: &Includers,
) -> Option<RuleCoverage> {
    let (direct, scope, signals) = match library
        .claims
        .get(&fold(str_at(rule, "detection_model")?))?
    {
        Claim::Signal(signal) => (
            signal.owner.clone(),
            Some(signal.uuid.clone()),
            vec![signal.uuid.clone()],
        ),
        Claim::Object { family, key } if family == "objective" => {
            let objective = fold(key);
            let signals = effective.get(&objective).cloned().unwrap_or_default();
            (objective, None, signals)
        }
        Claim::Object { .. } => return None,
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
                library
                    .signal(uuid)
                    .is_some_and(|signal| signal.owner == objective)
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
    let library = Library::new(index);
    let effective = library.objective_signals(index);
    let includers = Includers::new(&effective);
    derive(rule, &library, &effective, &includers)
}

/// Every rule's coverage that has any, by the rule's UUID as the index keys
/// it, in index order.
pub fn rule_coverage_index(index: &Index) -> IndexMap<String, RuleCoverage> {
    let library = Library::new(index);
    let effective = library.objective_signals(index);
    let includers = Includers::new(&effective);
    bucket(index, "rule")
        .into_iter()
        .filter_map(|(uuid, rule)| {
            Some((
                uuid.to_owned(),
                derive(rule, &library, &effective, &includers)?,
            ))
        })
        .collect()
}

/// The rules that implement each library signal (lower-case UUID), by the
/// rule's UUID as the index keys it, ascending. A signal no rule implements
/// maps to none.
pub fn rules_by_signal(index: &Index) -> IndexMap<String, Vec<String>> {
    let mut found: IndexMap<String, Vec<String>> = Library::new(index)
        .signals()
        .map(|signal| (signal.uuid.clone(), Vec::new()))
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
///
/// Builds a [`Library`] for the call: for many objects, build one and use
/// [`inherited_techniques_in`].
pub fn inherited_techniques(family: &str, root: Node<'_>, index: &Index) -> Vec<String> {
    inherited_techniques_in(family, root, index, &Library::new(index))
}

/// [`inherited_techniques`] against a [`Library`] built once.
pub fn inherited_techniques_in(
    family: &str,
    root: Node<'_>,
    index: &Index,
    library: &Library,
) -> Vec<String> {
    match family {
        "objective" => objective_techniques(root, index, library),
        "rule" => library
            .rule_objective(root, index)
            .map(|objective| objective_techniques(objective, index, library))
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
    let library = Library::new(index);
    bucket(index, "rule")
        .into_iter()
        .map(|(uuid, rule)| {
            let own = own_techniques(rule);
            let mut inherited: Vec<String> = Vec::new();
            for technique in inherited_techniques_in("rule", rule, index, &library) {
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
