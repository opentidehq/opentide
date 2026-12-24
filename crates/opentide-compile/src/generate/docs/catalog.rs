//! The objects a documentation run writes pages for, read into their models,
//! and the relations between them the pages show.

use std::collections::{BTreeSet, HashMap, HashSet};

use indexmap::IndexMap;
use opentide_schema::error::SchemaError;
use opentide_schema::from_node::{Invalid, validate};
use opentide_schema::objects::{
    ObjectiveBody, ObjectiveV1_0, ObjectiveV1_1, RuleV1_0, RuleV1_1, ThreatVector,
    threat::Killchain,
};
use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::technique;
use opentide_schema::{PinTable, Pins};
use opentide_workspace::Index;
use opentide_workspace::coverage::{
    IndirectCoverage, IndirectReason, RuleCoverage, RuleTechniques, rule_technique_index,
};
use opentide_workspace::index::fold_uuid;
use opentide_workspace::lint::stems::MAX_STEM_BYTES;

use super::vocab::Vocab;
use crate::generate::relations::Relations;
use crate::generate::{Cause, PhaseError};
use crate::strategy::{StatusError, StatusStrategy, Statuses};

/// A rule, in the revision its `metadata.schema` names.
#[derive(Debug, Clone)]
pub enum RuleModel {
    /// `rule::1.0`.
    V1_0(Box<RuleV1_0>),
    /// `rule::1.1`.
    V1_1(Box<RuleV1_1>),
}

/// The model of a catalogue object.
#[derive(Debug, Clone)]
pub enum Model {
    /// A detection rule.
    Rule(RuleModel),
    /// A detection objective.
    Objective(Box<ObjectiveV1_0>),
    /// A threat vector.
    Threat(Box<ThreatVector>),
}

/// An object family that has pages.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Scope {
    /// Rule pages, `rules/`.
    Rules,
    /// Objective pages, `objectives/`.
    Objectives,
    /// Threat pages, `threats/`.
    Threats,
}

impl Scope {
    /// Every object scope, in the order a full run writes them.
    pub const ALL: [Self; 3] = [Self::Rules, Self::Objectives, Self::Threats];

    /// The folder of its pages, and its name in a run's counts.
    pub fn folder(self) -> &'static str {
        match self {
            Self::Rules => "rules",
            Self::Objectives => "objectives",
            Self::Threats => "threats",
        }
    }

    /// The scope of an object type (`rule`).
    pub fn of_type(object_type: &str) -> Option<Self> {
        match object_type {
            "rule" => Some(Self::Rules),
            "objective" => Some(Self::Objectives),
            "threat" => Some(Self::Threats),
            _ => None,
        }
    }
}

/// One object of the catalogue.
#[derive(Debug, Clone)]
pub struct Record {
    /// Its family.
    pub scope: Scope,
    /// Its UUID.
    pub uuid: String,
    /// Its name.
    pub name: String,
    /// Its page's file name stem, unique in its folder.
    pub slug: String,
    /// Its document, read into its model's types.
    pub model: Model,
}

/// A signal, which lives on its objective's page.
#[derive(Debug, Clone)]
pub struct SignalRecord {
    /// The `uuid` its objective's `signals` entry gives.
    pub uuid: String,
    /// The `name` its objective's `signals` entry gives.
    pub name: String,
    /// Its objective.
    pub owner: String,
}

/// A rule that covers an objective only through signals it shares (RFC 0011): partial,
/// never a second `detection_model`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndirectRule {
    /// The rule.
    pub rule: String,
    /// `owns` or `shares`.
    pub reason: IndirectReason,
    /// The signals the rule implements that the objective includes, ascending (lower case).
    pub via: Vec<String>,
}

/// Relations walked one way.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    /// Parents, up to the threats.
    Upstream,
    /// Children, down to the rules.
    Downstream,
    /// Upstream and downstream.
    Both,
}

impl Direction {
    /// Its name in `documentation.toml`.
    pub fn name(self) -> &'static str {
        match self {
            Self::Upstream => "upstream",
            Self::Downstream => "downstream",
            Self::Both => "both",
        }
    }
}

/// Related objects by type, in the order the walk met each type.
pub type Flat = IndexMap<String, Vec<String>>;

/// A related object of a page's table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Related {
    /// Its UUID.
    pub uuid: String,
    /// Its type (`objective`).
    pub object_type: String,
    /// Which walk found it.
    pub direction: Direction,
    /// Its name.
    pub name: String,
}

/// A link of a threat's chain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChainEntry {
    /// The threat it names.
    pub uuid: String,
    /// The relation, if any.
    pub relation: Option<String>,
    /// The description, or the relation's.
    pub description: Option<String>,
    /// The threat's name.
    pub name: String,
}

/// A node of a coverage or chaining graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphNode {
    /// Its UUID.
    pub uuid: String,
    /// Its name.
    pub name: String,
    /// Its object type, such as `threat`.
    pub object_type: &'static str,
    /// A threat's first kill chain stage.
    pub killchain: Option<String>,
}

/// An edge of a coverage or chaining graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphEdge {
    /// From.
    pub source: String,
    /// To.
    pub target: String,
    /// The text drawn on the edge, if any.
    pub label: Option<String>,
    /// Drawn both ways.
    pub both_ways: bool,
}

/// A small typed graph.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Graph {
    /// Nodes, in order.
    pub nodes: Vec<GraphNode>,
    /// Edges, in order.
    pub edges: Vec<GraphEdge>,
}

impl Graph {
    /// Nothing worth drawing: no edge and at most one node.
    pub fn is_empty(&self) -> bool {
        self.edges.is_empty() && self.nodes.len() <= 1
    }

    fn add_node(&mut self, uuid: &str, name: &str, object_type: &'static str) {
        if !self.nodes.iter().any(|node| node.uuid == uuid) {
            self.nodes.push(GraphNode {
                uuid: uuid.to_owned(),
                name: name.to_owned(),
                object_type,
                killchain: None,
            });
        }
    }

    fn has(&self, uuid: &str) -> bool {
        self.nodes.iter().any(|node| node.uuid == uuid)
    }

    fn add_edge(&mut self, source: &str, target: &str, label: Option<&str>, both_ways: bool) {
        if !self.has(source) || !self.has(target) {
            return;
        }
        let duplicate = self.edges.iter().any(|edge| {
            edge.source == source
                && edge.target == target
                && edge.label.as_deref().unwrap_or_default() == label.unwrap_or_default()
        });
        if !duplicate {
            self.edges.push(GraphEdge {
                source: source.to_owned(),
                target: target.to_owned(),
                label: label.map(str::to_owned),
                both_ways,
            });
        }
    }
}

/// The catalogue: every rule, objective and threat, by name.
pub struct Catalog<'i> {
    /// Rules, by name.
    pub rules: Vec<Record>,
    /// Objectives, by name.
    pub objectives: Vec<Record>,
    /// Threats, by name.
    pub threats: Vec<Record>,
    /// Signals, objective by objective.
    pub signals: Vec<SignalRecord>,
    by_uuid: HashMap<String, (Scope, usize)>,
    /// The same by lower-case UUID, the first of each (a reference names an object in any case,
    /// RFC 0011).
    by_lower: HashMap<String, (Scope, usize)>,
    signal_by_uuid: HashMap<String, usize>,
    /// The library signals by lower-case UUID (the first occurrence of each, RFC 0011): a `reuse`
    /// and a `detection_model` match in any case.
    signal_by_lower: HashMap<String, usize>,
    /// The objectives by lower-case UUID, the first of each.
    objective_by_lower: HashMap<String, usize>,
    /// Each rule's direct and indirect coverage, by UUID.
    coverage: HashMap<String, RuleCoverage>,
    /// The rules that implement each signal (lower-case UUID), sorted: every rule whose signals S
    /// contain it.
    implementing: HashMap<String, Vec<String>>,
    /// The rules that cover each objective (lower-case UUID) indirectly, in catalogue order.
    indirect: HashMap<String, Vec<IndirectRule>>,
    /// The library signals each objective binds, by lower-case objective UUID, in entry order.
    bound: HashMap<String, Vec<String>>,
    relations: Relations<'i>,
    statuses: Statuses,
    /// Each rule's `configurations` as written, by UUID.
    written: HashMap<String, crate::json::Json>,
    /// Each rule's techniques, kept apart by where they come from, by UUID.
    techniques: HashMap<String, RuleTechniques>,
    /// The positions in `rules` of the rules that cover each technique, as `rule_techniques`
    /// lists it, by the technique's id folded (`technique::fold`).
    covering: HashMap<String, Vec<usize>>,
    /// The positions in `rules` of the rules whose `detection_model` names each objective
    /// itself, not a signal of it, by lower-case objective UUID.
    naming: HashMap<String, Vec<usize>>,
}

impl<'i> Catalog<'i> {
    /// The catalogue of `index`.
    ///
    /// # Errors
    ///
    /// The first object that does not read into its model, with its first
    /// error: rules are read first, then threats, then objectives.
    pub fn build(index: &'i Index, statuses: Statuses) -> Result<Self, PhaseError> {
        let mut rules = Vec::new();
        let mut written = HashMap::new();
        for object in index.family("rule") {
            let model = rule_model(&object.document)?;
            if let Some(configurations) = object
                .document
                .root_node()
                .and_then(|root| root.get("configurations"))
            {
                written
                    .entry(object.uuid.clone())
                    .or_insert_with(|| crate::json::Json::from_node(configurations));
            }
            let name = match &model {
                RuleModel::V1_0(rule) => rule.name.clone(),
                RuleModel::V1_1(rule) => rule.name.clone(),
            };
            rules.push((object.uuid.clone(), name, Model::Rule(model)));
        }
        let mut threats = Vec::new();
        for object in index.family("threat") {
            let threat: ThreatVector = typed(&object.document)?;
            threats.push((
                object.uuid.clone(),
                threat.name.clone(),
                Model::Threat(Box::new(threat)),
            ));
        }
        let mut objectives = Vec::new();
        for object in index.family("objective") {
            let objective = objective_model(&object.document)?;
            objectives.push((
                object.uuid.clone(),
                objective.name.clone(),
                Model::Objective(Box::new(objective)),
            ));
        }
        let rules = records(Scope::Rules, rules);
        let objectives = records(Scope::Objectives, objectives);
        let threats = records(Scope::Threats, threats);
        let mut signals = Vec::new();
        for record in &objectives {
            if let Model::Objective(objective) = &record.model {
                for signal in &objective.objective.signals {
                    signals.push(SignalRecord {
                        uuid: signal.uuid.clone(),
                        name: signal.name.clone(),
                        owner: record.uuid.clone(),
                    });
                }
            }
        }
        let mut by_uuid = HashMap::new();
        let mut by_lower = HashMap::new();
        for (scope, list) in [
            (Scope::Rules, &rules),
            (Scope::Objectives, &objectives),
            (Scope::Threats, &threats),
        ] {
            for (position, record) in list.iter().enumerate() {
                by_uuid
                    .entry(record.uuid.clone())
                    .or_insert((scope, position));
                by_lower
                    .entry(fold_uuid(&record.uuid).into_owned())
                    .or_insert((scope, position));
            }
        }
        let mut signal_by_uuid = HashMap::new();
        for (position, signal) in signals.iter().enumerate() {
            signal_by_uuid
                .entry(signal.uuid.clone())
                .or_insert(position);
        }
        let signal_by_lower = signals_by_lower(&signals, index);
        let (coverage, bound, mut implementing) = reuse(index);
        order_by_name(&mut implementing, &rules);
        let indirect = indirect_by_objective(&coverage, &rules);
        let techniques = rule_technique_index(index).into_iter().collect();
        Ok(Self {
            objective_by_lower: objectives_by_lower(&objectives),
            naming: rules_by_objective(&coverage, &rules),
            covering: rules_by_technique(&techniques, &rules),
            rules,
            objectives,
            threats,
            signals,
            by_uuid,
            by_lower,
            signal_by_uuid,
            signal_by_lower,
            coverage,
            implementing,
            indirect,
            bound,
            relations: Relations::new(index),
            statuses,
            written,
            techniques,
        })
    }

    /// The techniques a rule covers, as `info coverage` counts them: those it
    /// lists, then those it inherits through its detection model.
    pub fn rule_techniques(&self, uuid: &str) -> Vec<&String> {
        self.techniques.get(uuid).map_or_else(Vec::new, |found| {
            found.own.iter().chain(&found.inherited).collect()
        })
    }

    /// The rules that cover `technique` or a sub-technique of it, in catalogue order. Each id a
    /// rule covers is asked once, not each rule: a page asks for every technique it names.
    pub fn rules_covering(&self, technique: &str) -> Vec<&Record> {
        let wanted = technique::fold(technique);
        let positions: BTreeSet<usize> = self
            .covering
            .iter()
            .filter(|(id, _)| technique::covers_folded(&wanted, id))
            .flat_map(|(_, positions)| positions.iter().copied())
            .collect();
        positions
            .into_iter()
            .filter_map(|position| self.rules.get(position))
            .collect()
    }

    /// The techniques a rule covers only through its detection model.
    pub fn rule_inherited(&self, uuid: &str) -> &[String] {
        self.techniques
            .get(uuid)
            .map_or(&[], |found| found.inherited.as_slice())
    }

    /// A rule's `configurations` as its file writes them: what the author
    /// set, beside the defaults its model fills in.
    pub fn written_configurations(&self, uuid: &str) -> Option<&crate::json::Json> {
        self.written.get(uuid)
    }

    /// The records of `scope`.
    pub fn records(&self, scope: Scope) -> &[Record] {
        match scope {
            Scope::Rules => &self.rules,
            Scope::Objectives => &self.objectives,
            Scope::Threats => &self.threats,
        }
    }

    /// The record `uuid` names, in any case: the record keyed exactly `uuid`, else the first of
    /// those whose UUID folds to the same text.
    pub fn record(&self, uuid: &str) -> Option<&Record> {
        let (scope, position) = self
            .by_uuid
            .get(uuid)
            .or_else(|| self.by_lower.get(fold_uuid(uuid).as_ref()))?;
        self.records(*scope).get(*position)
    }

    /// `uuid` as the object or library signal it names writes its own UUID, which is what links,
    /// graph nodes and counts are keyed by; as written when it names none.
    pub fn own_uuid<'a>(&'a self, uuid: &'a str) -> &'a str {
        if let Some(record) = self.record(uuid) {
            return record.uuid.as_str();
        }
        self.signal_any_case(uuid)
            .map_or(uuid, |signal| signal.uuid.as_str())
    }

    /// The signal `uuid` names.
    pub fn signal(&self, uuid: &str) -> Option<&SignalRecord> {
        self.signal_by_uuid
            .get(uuid)
            .and_then(|position| self.signals.get(*position))
    }

    /// The library signal `uuid` names in any case: what a `reuse` and a rule's `detection_model`
    /// write. A later definition of a UUID is not it.
    pub fn signal_any_case(&self, uuid: &str) -> Option<&SignalRecord> {
        self.signal_by_lower
            .get(opentide_core::ids::fold_case(uuid).as_ref())
            .and_then(|position| self.signals.get(*position))
    }

    /// The library signals the objective `uuid` binds, lower case, in entry order.
    pub fn bound_signals(&self, uuid: &str) -> &[String] {
        self.bound
            .get(opentide_core::ids::fold_case(uuid).as_ref())
            .map_or(&[], Vec::as_slice)
    }

    /// The rules that cover the objective `uuid` indirectly, in catalogue order, each with its
    /// one reason and the signals it covers the objective through.
    pub fn indirect_rules(&self, uuid: &str) -> &[IndirectRule] {
        self.indirect
            .get(opentide_core::ids::fold_case(uuid).as_ref())
            .map_or(&[], Vec::as_slice)
    }

    /// The objectives the rule `rule` covers indirectly, ascending by UUID, each with its one
    /// reason and the signals it is covered through.
    pub fn indirect_objectives(&self, rule: &str) -> &[IndirectCoverage] {
        self.coverage
            .get(rule)
            .map_or(&[], |covered| covered.indirect.as_slice())
    }

    /// The threats the objective `uuid` lists, as written.
    pub fn objective_threats(&self, uuid: &str) -> Vec<String> {
        let Some(Model::Objective(body)) = self.objective_named(uuid).map(|record| &record.model)
        else {
            return Vec::new();
        };
        body.objective.threats.iter().flatten().cloned().collect()
    }

    /// The name of `uuid`, else the UUID itself.
    pub fn name(&self, uuid: &str) -> String {
        if let Some(record) = self.record(uuid) {
            return record.name.clone();
        }
        if let Some(signal) = self.signal(uuid).or_else(|| self.signal_any_case(uuid)) {
            return signal.name.clone();
        }
        uuid.to_owned()
    }

    /// The type of `uuid` (`get_type`).
    ///
    /// # Errors
    ///
    /// The object is not in the index or has no type.
    pub fn kind(&self, uuid: &str) -> Result<String, Cause> {
        self.relations.kind(uuid)
    }

    /// The related objects of `uuid` by type (`relations_list(…, "flat")`).
    ///
    /// # Errors
    ///
    /// An object of the walk the index cannot type, a broken detection
    /// model, or a rule status deployment.toml does not define.
    pub fn flat(&self, uuid: &str, direction: Direction) -> Result<Flat, Cause> {
        let mut flat = match direction {
            Direction::Both => {
                let mut flat = self.flat_one(uuid, Direction::Downstream)?;
                for (kind, ids) in self.flat_one(uuid, Direction::Upstream)? {
                    flat.insert(kind, ids);
                }
                flat
            }
            one => self.flat_one(uuid, one)?,
        };
        for ids in flat.values_mut() {
            let mut seen = HashSet::new();
            ids.retain(|id| seen.insert(id.clone()));
        }
        Ok(flat)
    }

    fn flat_one(&self, uuid: &str, direction: Direction) -> Result<Flat, Cause> {
        let tree = if direction == Direction::Upstream {
            self.upstream(uuid)?
        } else {
            self.downstream(uuid)?
        };
        let mut flat = Flat::new();
        match &tree {
            Tree::List(list) => {
                if let Some(first) = list.first() {
                    flat.insert(self.kind(first)?, list.clone());
                }
            }
            Tree::Map(entries) => self.flatten(entries, &mut flat)?,
            Tree::Leaf => {}
        }
        if let Some(rules) = flat.get("rule").cloned() {
            let active = self.active_rules(&rules)?;
            flat.insert("rule".to_owned(), active);
        }
        Ok(flat)
    }

    fn flatten(&self, entries: &[(String, Tree)], flat: &mut Flat) -> Result<(), Cause> {
        for (key, value) in entries {
            if !key.is_empty() {
                flat.entry(self.kind(key)?).or_default().push(key.clone());
            }
            match value {
                Tree::List(list) => {
                    if let Some(first) = list.first() {
                        flat.entry(self.kind(first)?)
                            .or_default()
                            .extend(list.iter().cloned());
                    }
                }
                Tree::Map(inner) => self.flatten(inner, flat)?,
                Tree::Leaf => {}
            }
        }
        Ok(())
    }

    /// `relations_downstream`.
    fn downstream(&self, uuid: &str) -> Result<Tree, Cause> {
        let kind = self.kind(uuid)?;
        if kind == "signal" {
            return Ok(Tree::List(
                self.active_rules(&self.relations.children(uuid)?)?,
            ));
        }
        let mut entries: Vec<(String, Tree)> = Vec::new();
        for child in self.relations.children(uuid)? {
            let value = if kind == "objective" {
                match self.kind(&child)?.as_str() {
                    "signal" => self.downstream(&child)?,
                    "rule" => Tree::Leaf,
                    _ => continue,
                }
            } else {
                self.downstream(&child)?
            };
            insert(&mut entries, child, value);
        }
        Ok(Tree::Map(entries))
    }

    /// `relations_upstream`.
    fn upstream(&self, uuid: &str) -> Result<Tree, Cause> {
        if self.kind(uuid)? == "threat" {
            return Ok(Tree::List(Vec::new()));
        }
        let mut entries: Vec<(String, Tree)> = Vec::new();
        for parent in self.relations.parents(uuid)? {
            let value = self.upstream(&parent)?;
            insert(&mut entries, parent, value);
        }
        Ok(Tree::Map(entries))
    }

    /// The rules of `rules` none of whose platform blocks has a status
    /// deploying to remove or disable it.
    fn active_rules(&self, rules: &[String]) -> Result<Vec<String>, Cause> {
        let mut active = Vec::new();
        for uuid in rules {
            let Some(body) = self
                .relations
                .index()
                .get("rule", uuid)
                .and_then(|object| object.root())
            else {
                continue;
            };
            let mut deprecated = false;
            if let Some(Value::Map(blocks)) = body.get("configurations").map(Node::value) {
                for block in blocks {
                    let status = match block.value.value() {
                        Value::Map(_) => block
                            .value
                            .get("status")
                            .ok_or_else(|| Cause::MissingKey("status".to_owned()))?,
                        _ => {
                            return Err(Cause::Other(
                                "a platform block is not a mapping".to_owned(),
                            ));
                        }
                    };
                    let status = crate::generate::relations::node_text(status);
                    let strategy =
                        self.statuses
                            .strategy(&status)
                            .map_err(|error| match error {
                                StatusError::Unknown(message) => Cause::MissingKey(message),
                                StatusError::Invalid(message) => Cause::Other(message),
                            })?;
                    if matches!(
                        strategy,
                        StatusStrategy::Deletion | StatusStrategy::Disablement
                    ) {
                        deprecated = true;
                    }
                }
            }
            if !deprecated {
                active.push(uuid.clone());
            }
        }
        Ok(active)
    }

    /// The related objects of `uuid`, upstream then downstream, each type's
    /// sorted by UUID. A walk that fails shows nothing.
    pub fn related(&self, uuid: &str, direction: Direction) -> Vec<Related> {
        let walks: &[Direction] = match direction {
            Direction::Both => &[Direction::Upstream, Direction::Downstream],
            Direction::Upstream => &[Direction::Upstream],
            Direction::Downstream => &[Direction::Downstream],
        };
        let mut out = Vec::new();
        for walk in walks {
            let Ok(flat) = self.flat(uuid, *walk) else {
                continue;
            };
            for (object_type, ids) in flat {
                let mut ids = ids;
                ids.sort();
                ids.dedup();
                for id in ids {
                    if id == uuid {
                        continue;
                    }
                    let name = self.name(&id);
                    out.push(Related {
                        uuid: id,
                        object_type: object_type.clone(),
                        direction: *walk,
                        name,
                    });
                }
            }
        }
        out
    }

    /// How many objects `uuid` relates to, for the index.
    ///
    /// # Errors
    ///
    /// [`Self::flat`]'s.
    pub fn relation_count(&self, uuid: &str, direction: Direction) -> Result<usize, Cause> {
        let flat = self.flat(uuid, direction)?;
        let unique: HashSet<&String> = flat.values().flatten().collect();
        Ok(unique.len())
    }

    /// The rules implementing the signal `uuid`, by rule name (ties by UUID: the catalogue's
    /// order, `rules_for_signal`): every rule whose
    /// signals S contain it (RFC 0011, "Coverage"). A rule that names the signal implements it
    /// alone; one that names an objective implements each of that objective's effective signals,
    /// reused ones included.
    pub fn rules_for_signal(&self, uuid: &str) -> Vec<String> {
        self.signal_any_case(uuid)
            .and_then(|signal| {
                self.implementing
                    .get(opentide_core::ids::fold_case(&signal.uuid).as_ref())
            })
            .cloned()
            .unwrap_or_default()
    }

    /// The links of the threat `uuid`'s own `chaining` (`chaining_entries`).
    pub fn chaining_entries(&self, uuid: &str, vocab: &Vocab<'_>) -> Vec<ChainEntry> {
        let Some(Model::Threat(threat)) = self.record(uuid).map(|record| &record.model) else {
            return Vec::new();
        };
        let mut chain = Vec::new();
        for entry in threat.threat.chaining.iter().flatten() {
            let Some(target) = chain_target(entry) else {
                continue;
            };
            let relation = entry
                .get("relation")
                .map(|text| text.trim().to_owned())
                .filter(|text| !text.is_empty());
            let mut description = entry
                .get("description")
                .map(|text| text.trim().to_owned())
                .filter(|text| !text.is_empty());
            if let Some(relation) = &relation
                && description.is_none()
            {
                description = Some(vocab.description("chaining_relations", relation))
                    .map(|text| text.trim().to_owned())
                    .filter(|text| !text.is_empty());
            }
            chain.push(ChainEntry {
                uuid: self.own_uuid(target).to_owned(),
                relation,
                description,
                name: self.name(target),
            });
        }
        chain
    }

    /// The threats chained to and from the threat `uuid` (`chaining_network`).
    pub fn chaining_network(&self, uuid: &str, vocab: &Vocab<'_>) -> Graph {
        let index = &self.relations.index().chaining;
        let mut chain: IndexMap<String, IndexMap<String, Vec<String>>> = IndexMap::new();
        for (vector, links) in index {
            for (relation, targets) in links {
                if !targets.iter().any(|target| self.own_uuid(target) == uuid) {
                    continue;
                }
                let list = chain
                    .entry(vector.clone())
                    .or_default()
                    .entry(relation.clone())
                    .or_default();
                if !list.iter().any(|target| target == uuid) {
                    list.push(uuid.to_owned());
                }
            }
        }
        let vectors: Vec<String> = chain.keys().cloned().collect();
        for vector in vectors {
            self.resolve_chain(index, &vector, &mut chain);
        }
        self.resolve_chain(index, uuid, &mut chain);
        for entry in self.chaining_entries(uuid, vocab) {
            let relation = entry.relation.unwrap_or_else(|| "related".to_owned());
            let list = chain
                .entry(uuid.to_owned())
                .or_default()
                .entry(relation)
                .or_default();
            if !list.contains(&entry.uuid) {
                list.push(entry.uuid);
            }
        }
        let mut graph = Graph::default();
        let add_threat = |graph: &mut Graph, id: &str| {
            if id.is_empty() || graph.has(id) {
                return;
            }
            let record = self.record(id);
            let name = record.map_or_else(|| self.name(id), |record| record.name.clone());
            let killchain = record.and_then(|record| match &record.model {
                Model::Threat(threat) => match &threat.threat.killchain {
                    Some(Killchain::One(stage)) if !stage.is_empty() => Some(stage.clone()),
                    Some(Killchain::Many(stages)) => stages.first().cloned(),
                    _ => None,
                },
                _ => None,
            });
            graph.nodes.push(GraphNode {
                uuid: id.to_owned(),
                name,
                object_type: "threat",
                killchain,
            });
        };
        add_threat(&mut graph, uuid);
        for (source, links) in &chain {
            add_threat(&mut graph, source);
            for (relation, targets) in links {
                // `sequence::precedes`, `precedes` and the deprecated `preceeds` are one relation.
                let key = vocab.chaining_key(relation.rsplit("::").next().unwrap_or_default());
                let key = key.as_str();
                let both_ways = vocab
                    .extra("chaining_relations", key, "tide.vocab.relation.type")
                    .trim()
                    == "bidirectional";
                for target in targets {
                    add_threat(&mut graph, target);
                    graph.add_edge(source, target, Some(key), both_ways);
                }
            }
        }
        graph
    }

    /// The threat → objective → signal → rule graph around `uuid`
    /// (`coverage_graph`).
    pub fn coverage_graph(&self, uuid: &str) -> Graph {
        let mut graph = Graph::default();
        let Some(record) = self.record(uuid) else {
            return graph;
        };
        match record.scope {
            Scope::Threats => {
                graph.add_node(uuid, &record.name, "threat");
                for objective in &self.objectives {
                    if let Model::Objective(model) = &objective.model
                        && model
                            .objective
                            .threats
                            .iter()
                            .flatten()
                            // Its own UUID is `threat` in some case: compared before it is
                            // looked up, each threat's page reads every objective.
                            .filter(|threat| opentide_core::ids::same_case(threat, uuid))
                            .any(|threat| self.own_uuid(threat) == uuid)
                    {
                        self.add_objective(&mut graph, &objective.uuid);
                    }
                }
            }
            Scope::Objectives => self.add_objective(&mut graph, uuid),
            Scope::Rules => {
                graph.add_node(uuid, &record.name, "rule");
                self.add_rule_lineage(&mut graph, uuid);
            }
        }
        graph
    }

    /// A rule page's own path: the threats, its objective, the signals it implements (S), the
    /// rule; and the other objectives that include one of those signals, with their threats
    /// marked partial (RFC 0011, "Coverage"). Sibling rules of the objective are left out: they
    /// belong on the objective's page, and on a rule page they buried the rule itself.
    fn add_rule_lineage(&self, graph: &mut Graph, rule: &str) {
        let Some(covered) = self.coverage.get(rule) else {
            return;
        };
        let Some(direct) = self.objective_named(&covered.direct) else {
            return;
        };
        graph.add_node(&direct.uuid, &direct.name, "objective");
        self.add_threats(graph, direct, None);
        let mut implemented = false;
        for signal in &covered.signals {
            let Some(signal) = self.signal_any_case(signal) else {
                continue;
            };
            graph.add_node(&signal.uuid, &signal.name, "signal");
            graph.add_edge(
                &direct.uuid,
                &signal.uuid,
                self.owner_label(&direct.uuid, signal),
                false,
            );
            graph.add_edge(&signal.uuid, rule, Some("implements"), false);
            implemented = true;
        }
        if !implemented {
            graph.add_edge(&direct.uuid, rule, Some("implements"), false);
        }
        for entry in &covered.indirect {
            let Some(other) = self.objective_named(&entry.objective) else {
                continue;
            };
            graph.add_node(&other.uuid, &other.name, "objective");
            self.add_threats(graph, other, Some("partial"));
            for via in &entry.via {
                let Some(signal) = self.signal_any_case(via) else {
                    continue;
                };
                graph.add_node(&signal.uuid, &signal.name, "signal");
                graph.add_edge(
                    &other.uuid,
                    &signal.uuid,
                    self.owner_label(&other.uuid, signal),
                    false,
                );
            }
        }
    }

    /// The rules whose `detection_model` names the objective `objective` (a UUID in any case),
    /// not a signal of it, in catalogue order.
    pub fn rules_naming(&self, objective: &str) -> impl Iterator<Item = &Record> {
        self.naming
            .get(opentide_core::ids::fold_case(objective).as_ref())
            .into_iter()
            .flatten()
            .filter_map(|position| self.rules.get(*position))
    }

    /// The objective `uuid` names in any case, the first of its UUID.
    pub fn objective_named(&self, uuid: &str) -> Option<&Record> {
        self.objective_by_lower
            .get(opentide_core::ids::fold_case(uuid).as_ref())
            .and_then(|position| self.objectives.get(*position))
    }

    /// The label of the edge from `objective` to `signal`: `reuse` when another objective owns
    /// the signal, none when the objective defines it.
    fn owner_label(&self, objective: &str, signal: &SignalRecord) -> Option<&'static str> {
        (!opentide_core::ids::same_case(&signal.owner, objective)).then_some("reuse")
    }

    /// The threats the objective lists, each an edge into it (`covers`, or `label`).
    fn add_threats(&self, graph: &mut Graph, objective: &Record, label: Option<&'static str>) {
        let Model::Objective(body) = &objective.model else {
            return;
        };
        for threat in body.objective.threats.iter().flatten() {
            let Some(threat_record) = self.record(threat) else {
                continue;
            };
            let threat = threat_record.uuid.as_str();
            graph.add_node(threat, &threat_record.name, "threat");
            graph.add_edge(
                threat,
                &objective.uuid,
                Some(label.unwrap_or("covers")),
                false,
            );
        }
    }

    fn add_objective(&self, graph: &mut Graph, uuid: &str) {
        let uuid = self
            .signal(uuid)
            .map_or(uuid, |signal| signal.owner.as_str());
        let Some(record) = self.record(uuid).filter(|r| r.scope == Scope::Objectives) else {
            return;
        };
        let Model::Objective(objective) = &record.model else {
            return;
        };
        graph.add_node(uuid, &record.name, "objective");
        for threat in objective.objective.threats.iter().flatten() {
            let Some(threat_record) = self.record(threat) else {
                continue;
            };
            let threat = threat_record.uuid.as_str();
            graph.add_node(threat, &threat_record.name, "threat");
            graph.add_edge(threat, uuid, Some("covers"), false);
        }
        // A signal another objective owns, bound here: drawn beside the objective's own, its edge
        // labelled `reuse` as the specification's diagram does.
        let mut linked: HashSet<String> = HashSet::new();
        for bound in self.bound_signals(uuid) {
            let Some(signal) = self
                .signal_any_case(bound)
                .filter(|signal| !opentide_core::ids::same_case(&signal.owner, uuid))
            else {
                continue;
            };
            graph.add_node(&signal.uuid, &signal.name, "signal");
            graph.add_edge(uuid, &signal.uuid, Some("reuse"), false);
            for rule in self.rules_for_signal(&signal.uuid) {
                let Some(rule_record) = self.record(&rule) else {
                    continue;
                };
                graph.add_node(&rule, &rule_record.name, "rule");
                graph.add_edge(&signal.uuid, &rule, Some("implements"), false);
                linked.insert(rule);
            }
        }
        for signal in &objective.objective.signals {
            graph.add_node(&signal.uuid, &signal.name, "signal");
            graph.add_edge(uuid, &signal.uuid, None, false);
            for rule in self.rules_for_signal(&signal.uuid) {
                let Some(rule_record) = self.record(&rule) else {
                    continue;
                };
                graph.add_node(&rule, &rule_record.name, "rule");
                graph.add_edge(&signal.uuid, &rule, Some("implements"), false);
                linked.insert(rule);
            }
        }
        for rule in self.rules_naming(uuid) {
            graph.add_node(&rule.uuid, &rule.name, "rule");
            if !linked.contains(&rule.uuid) {
                graph.add_edge(uuid, &rule.uuid, Some("implements"), false);
            }
        }
    }
}

/// The threat a `chaining` entry names: `vector`, `target`, `uuid` or `id`.
pub fn chain_target(entry: &indexmap::IndexMap<String, String>) -> Option<&str> {
    ["vector", "target", "uuid", "id"].iter().find_map(|key| {
        entry
            .get(*key)
            .map(String::as_str)
            .filter(|v| !v.is_empty())
    })
}

/// A rule's `detection_model`, in either rule model version; `None` when it
/// is unset or `model` is not a rule's.
pub fn rule_detection_model(model: &Model) -> Option<&str> {
    match model {
        Model::Rule(RuleModel::V1_0(rule)) => rule.detection_model.as_deref(),
        Model::Rule(RuleModel::V1_1(rule)) => rule.detection_model.as_deref(),
        _ => None,
    }
}

impl Catalog<'_> {
    /// Every chain reachable from `entry`, depth first; a vector is followed by the threat it
    /// names in any case, and listed by that threat's own UUID.
    fn resolve_chain(
        &self,
        index: &IndexMap<String, IndexMap<String, Vec<String>>>,
        entry: &str,
        chain: &mut IndexMap<String, IndexMap<String, Vec<String>>>,
    ) {
        let Some(links) = index.get(entry) else {
            return;
        };
        for (link, targets) in links {
            chain
                .entry(entry.to_owned())
                .or_default()
                .entry(link.clone())
                .or_default();
            for target in targets {
                let target = self.own_uuid(target);
                let list = chain
                    .entry(entry.to_owned())
                    .or_default()
                    .entry(link.clone())
                    .or_default();
                if !list.iter().any(|known| known == target) {
                    list.push(target.to_owned());
                    self.resolve_chain(index, target, chain);
                }
            }
        }
    }
}

/// A walk's result before it is flattened: a mapping keyed by UUID, a list
/// of UUIDs, or nothing.
enum Tree {
    Map(Vec<(String, Tree)>),
    List(Vec<String>),
    Leaf,
}

/// Sets `key` as an insertion-ordered map does: a key met again keeps its
/// place, its value replaced.
fn insert(entries: &mut Vec<(String, Tree)>, key: String, value: Tree) {
    if let Some(slot) = entries.iter_mut().find(|(existing, _)| *existing == key) {
        slot.1 = value;
    } else {
        entries.push((key, value));
    }
}

/// Page stems the generator writes itself in each folder, lower-cased
/// (`README.md`): an object's page never takes one, since Windows and macOS
/// do not tell `readme.md` from `README.md`. Slugs are lower case ASCII, so
/// comparing with these is comparing without regard to case.
const RESERVED_SLUGS: [&str; 1] = ["readme"];

/// `slug`, `-` and `suffix` in at most [`MAX_STEM_BYTES`]: a long slug is cut,
/// never the suffix that tells its page from another's. A slug is ASCII, so
/// its chars are its bytes.
fn suffixed(slug: &str, suffix: &str) -> String {
    let room = MAX_STEM_BYTES.saturating_sub(suffix.len() + 1);
    let kept: String = slug.chars().take(room).collect();
    format!("{}-{suffix}", kept.trim_end_matches('-'))
}

/// Records sorted by name (case-insensitive, stable), each with a slug no
/// other record of the folder shares: the lowest UUID keeps the plain slug,
/// the others get the first 8 characters of their UUID.
fn records(scope: Scope, mut objects: Vec<(String, String, Model)>) -> Vec<Record> {
    objects.sort_by_cached_key(|(_, name, _)| name.to_lowercase());
    let mut groups: IndexMap<String, Vec<usize>> = IndexMap::new();
    for (position, (_, name, _)) in objects.iter().enumerate() {
        // The lint's stem: one a file system holds, however long the name,
        // and never a Windows device's (`con.md` cannot be made there).
        groups
            .entry(opentide_workspace::lint::slugify(name))
            .or_default()
            .push(position);
    }
    let mut taken: HashSet<String> = groups.keys().cloned().collect();
    taken.extend(RESERVED_SLUGS.iter().map(|slug| (*slug).to_owned()));
    let mut slugs = vec![String::new(); objects.len()];
    for (slug, positions) in &groups {
        let mut positions = positions.clone();
        positions.sort_by(|a, b| objects[*a].0.cmp(&objects[*b].0));
        let mut positions = positions.into_iter();
        // A slug the generator's own files take (`readme`, beside the
        // folder's `README.md`, one file where case does not count) is no
        // object's: each gets the UUID suffix.
        if !RESERVED_SLUGS.contains(&slug.as_str())
            && let Some(first) = positions.next()
        {
            slugs[first].clone_from(slug);
        }
        for position in positions {
            let uuid = &objects[position].0;
            let suffix: String = if uuid.is_empty() {
                "object".to_owned()
            } else {
                uuid.chars().take(8).collect()
            };
            let mut candidate = suffixed(slug, &suffix);
            let mut counter = 1;
            while taken.contains(&candidate) {
                candidate = suffixed(slug, &format!("{suffix}-{counter}"));
                counter += 1;
            }
            taken.insert(candidate.clone());
            slugs[position] = candidate;
        }
    }
    objects
        .into_iter()
        .zip(slugs)
        .map(|((uuid, name, model), slug)| Record {
            scope,
            uuid,
            name,
            slug,
            model,
        })
        .collect()
}

/// Whether the object `document` of `family` reads into its model, as
/// [`Catalog::build`] reads it: the check an inflight preview passes before
/// it is laid over the index, and before its shard is written. Families
/// without a model here pass.
///
/// # Errors
///
/// The first error, worded as [`Catalog::build`] words it.
pub fn check_model(
    family: &str,
    document: &opentide_schema::node::Document,
) -> Result<(), PhaseError> {
    match family {
        "rule" => rule_model(document).map(drop),
        "threat" => typed::<ThreatVector>(document).map(drop),
        "objective" => objective_model(document).map(drop),
        _ => Ok(()),
    }
}

/// The rule's model, by the revision `metadata.schema` names.
fn rule_model(document: &opentide_schema::node::Document) -> Result<RuleModel, PhaseError> {
    let schema = document
        .root_node()
        .and_then(|root| root.get("metadata"))
        .and_then(|metadata| metadata.get("schema"))
        .and_then(Node::as_str)
        .unwrap_or_default();
    if schema == "rule::1.0" {
        typed::<RuleV1_0>(document).map(|rule| RuleModel::V1_0(Box::new(rule)))
    } else {
        typed::<RuleV1_1>(document).map(|rule| RuleModel::V1_1(Box::new(rule)))
    }
}

/// The rules that cover each technique, by its id folded for the coverage checks, each list in
/// the catalogue's order.
fn rules_by_technique(
    techniques: &HashMap<String, RuleTechniques>,
    rules: &[Record],
) -> HashMap<String, Vec<usize>> {
    let mut covering: HashMap<String, Vec<usize>> = HashMap::new();
    for (position, rule) in rules.iter().enumerate() {
        let Some(found) = techniques.get(&rule.uuid) else {
            continue;
        };
        for id in found.own.iter().chain(&found.inherited) {
            covering
                .entry(technique::fold(id))
                .or_default()
                .push(position);
        }
    }
    covering
}

/// The rules whose `detection_model` is each objective itself, by lower-case objective UUID,
/// each list in the catalogue's order.
fn rules_by_objective(
    coverage: &HashMap<String, RuleCoverage>,
    rules: &[Record],
) -> HashMap<String, Vec<usize>> {
    let mut naming: HashMap<String, Vec<usize>> = HashMap::new();
    for (position, rule) in rules.iter().enumerate() {
        if let Some(covered) = coverage.get(&rule.uuid)
            && covered.scope.is_none()
        {
            naming
                .entry(covered.direct.clone())
                .or_default()
                .push(position);
        }
    }
    naming
}

/// The library signals by lower-case UUID: the record of the definition that is the first
/// occurrence of its UUID (a later definition, in this objective or another, is not).
fn signals_by_lower(signals: &[SignalRecord], index: &Index) -> HashMap<String, usize> {
    let mut found = HashMap::new();
    for (position, signal) in signals.iter().enumerate() {
        if index
            .signal(&signal.uuid)
            .is_some_and(|first| opentide_core::ids::same_case(&first.owner, &signal.owner))
        {
            found
                .entry(opentide_core::ids::fold_case(&signal.uuid).into_owned())
                .or_insert(position);
        }
    }
    found
}

/// The objectives by lower-case UUID, the first of each.
fn objectives_by_lower(objectives: &[Record]) -> HashMap<String, usize> {
    let mut found = HashMap::new();
    for (position, objective) in objectives.iter().enumerate() {
        found
            .entry(opentide_core::ids::fold_case(&objective.uuid).into_owned())
            .or_insert(position);
    }
    found
}

/// What coverage says: each rule's coverage, the library signals each objective binds (by
/// lower-case UUID), and the rules that implement each signal (sorted).
type Reuse = (
    HashMap<String, RuleCoverage>,
    HashMap<String, Vec<String>>,
    HashMap<String, Vec<String>>,
);

/// Each rule's coverage, the library signals each objective binds and the rules that implement
/// each signal, from one pass over the index.
fn reuse(index: &Index) -> Reuse {
    use opentide_workspace::coverage;
    let covered = coverage::rule_coverage_index(index);
    let mut implementing: HashMap<String, Vec<String>> = HashMap::new();
    for (rule, coverage) in &covered {
        for signal in &coverage.signals {
            implementing
                .entry(signal.clone())
                .or_default()
                .push(rule.clone());
        }
    }
    // The first objective of a UUID in any case, as `objectives_by_lower` keeps it.
    let mut bound: HashMap<String, Vec<String>> = HashMap::new();
    for (uuid, root) in coverage::bucket(index, "objective") {
        bound
            .entry(opentide_core::ids::fold_case(uuid).into_owned())
            .or_insert_with(|| coverage::bound_signals(root, index));
    }
    (covered.into_iter().collect(), bound, implementing)
}

/// The rules of each signal in the catalogue's order: by name, ties by UUID.
fn order_by_name(implementing: &mut HashMap<String, Vec<String>>, rules: &[Record]) {
    let names: HashMap<&str, String> = rules
        .iter()
        .map(|rule| (rule.uuid.as_str(), rule.name.to_lowercase()))
        .collect();
    for list in implementing.values_mut() {
        list.sort_by(|a, b| {
            let key = |uuid: &String| {
                (
                    names.get(uuid.as_str()).cloned().unwrap_or_default(),
                    uuid.clone(),
                )
            };
            key(a).cmp(&key(b))
        });
    }
}

/// The rules that cover each objective indirectly, by lower-case objective UUID, each list in
/// the catalogue's order: one pass over the rules.
fn indirect_by_objective(
    coverage: &HashMap<String, RuleCoverage>,
    rules: &[Record],
) -> HashMap<String, Vec<IndirectRule>> {
    let mut found: HashMap<String, Vec<IndirectRule>> = HashMap::new();
    for record in rules {
        let Some(covered) = coverage.get(&record.uuid) else {
            continue;
        };
        for entry in &covered.indirect {
            found
                .entry(entry.objective.clone())
                .or_default()
                .push(IndirectRule {
                    rule: record.uuid.clone(),
                    reason: entry.reason,
                    via: entry.via.clone(),
                });
        }
    }
    found
}

/// The objective's model, read as the pages show it: an `objective::1.0` as written, any other
/// revision (as `rule_model` reads a rule) as the newest, `objective::1.1`, shown as its
/// definitions ([`definitions_only`]).
fn objective_model(
    document: &opentide_schema::node::Document,
) -> Result<ObjectiveV1_0, PhaseError> {
    let schema = document
        .root_node()
        .and_then(|root| root.get("metadata"))
        .and_then(|metadata| metadata.get("schema"))
        .and_then(Node::as_str)
        .unwrap_or_default();
    if schema == ObjectiveV1_0::SCHEMA_IDENTIFIER {
        typed::<ObjectiveV1_0>(document)
    } else {
        typed::<ObjectiveV1_1>(document).map(definitions_only)
    }
}

/// An `objective::1.1` as the pages read an objective: its definitions, in order, with every
/// binding left out (a page shows what the objective defines). `metadata` is kept as written.
fn definitions_only(objective: ObjectiveV1_1) -> ObjectiveV1_0 {
    let ObjectiveV1_1 {
        name,
        metadata,
        objective,
        references,
    } = objective;
    let opentide_schema::objects::ObjectiveBodyV1_1 {
        priority,
        r#type,
        description,
        signals,
        composition,
        investment,
        threats,
        mitre_attack,
    } = objective;
    ObjectiveV1_0 {
        name,
        metadata,
        objective: ObjectiveBody {
            priority,
            r#type,
            description,
            signals: signals
                .into_iter()
                .filter_map(|entry| match entry {
                    opentide_schema::objects::SignalEntry::Definition(signal) => Some(signal),
                    opentide_schema::objects::SignalEntry::Binding(_) => None,
                })
                .collect(),
            composition,
            investment,
            threats,
            mitre_attack,
        },
        references,
    }
}

/// The document's model, read and then checked against the model's
/// constraints (garde, with the pins of the revision `metadata.schema`
/// names): an object must pass both to be documented.
fn typed<T>(document: &opentide_schema::node::Document) -> Result<T, PhaseError>
where
    T: opentide_schema::FromNode + garde::Validate<Context = Pins>,
{
    let root = document.root_node();
    let revision = root
        .and_then(|root| root.get("metadata"))
        .and_then(|metadata| metadata.get("schema"))
        .and_then(Node::as_str)
        .unwrap_or_default();
    let pins = PinTable::bundled()
        .get(revision)
        .cloned()
        .unwrap_or_default();
    validate::<T>(document, &pins).map_err(|invalid| {
        PhaseError::new(match invalid {
            Invalid::Structure(errors) => describe(&errors, root),
            Invalid::Constraints(report) => describe_constraints(&report, root),
        })
    })
}

/// One line for a model's failed constraints, worded as [`describe`] words
/// a structure error: the first, where and what, and how many more.
fn describe_constraints(report: &garde::Report, root: Option<Node<'_>>) -> String {
    let errors: Vec<_> = report.iter().collect();
    let Some((path, error)) = errors.first() else {
        return NO_DETAIL.to_owned();
    };
    sentence(root, &path.to_string(), error.message(), errors.len())
}

/// One line for a model's errors: the first error, where and what, the
/// object's name, and how many more.
fn describe(errors: &[SchemaError], root: Option<Node<'_>>) -> String {
    let Some(first) = errors.first() else {
        return NO_DETAIL.to_owned();
    };
    let location = first
        .path
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(".");
    sentence(root, &location, &first.message, errors.len())
}

const NO_DETAIL: &str = "an object does not validate; opentide validate shows each finding";

/// `<name> does not validate: <location>: <message> (and N more)`, the
/// name the root's `name`.
fn sentence(root: Option<Node<'_>>, location: &str, message: &str, count: usize) -> String {
    let subject = root
        .and_then(|root| root.get("name"))
        .and_then(Node::as_str)
        .filter(|name| !name.is_empty())
        .map_or_else(|| "an object".to_owned(), |name| format!("{name:?}"));
    let location = if location.is_empty() {
        "the object"
    } else {
        location
    };
    let mut rest = message.chars();
    let message = match rest.next() {
        Some(head) => head.to_lowercase().collect::<String>() + rest.as_str(),
        None => String::new(),
    };
    let more = if count > 1 {
        format!(" (and {} more)", count - 1)
    } else {
        String::new()
    };
    format!(
        "{subject} does not validate: {location}: {message}{more}; opentide validate shows each finding"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(uuid: &str, name: &str) -> (String, String, Model) {
        let threat: ThreatVector = opentide_schema::from_node::from_document(
            &opentide_schema::node::load(&format!(
                "name: {name}\ncriticality: High\nmetadata:\n  uuid: {uuid}\n  schema: threat::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-01\n  tlp: clear\nthreat:\n  description: d\n  severity: s\n  impact: [i]\n  leverage: [l]\n  viability: v\n  terrain: t\n  surface: [s]\n  mitre_attack: [T1059]\n"
            ))
            .unwrap(),
        )
        .unwrap();
        (
            uuid.to_owned(),
            name.to_owned(),
            Model::Threat(Box::new(threat)),
        )
    }

    /// The model check reads each family by its own model: a threat that lacks its `threat`
    /// block is refused, a valid one and a family it does not know are not.
    #[test]
    fn the_model_check_reads_a_threat_by_its_model() {
        let load = |text: &str| opentide_schema::node::load(text).unwrap();
        let valid = load(
            "name: T\ncriticality: High\nmetadata:\n  uuid: t1\n  schema: threat::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-01\n  tlp: clear\nthreat:\n  description: d\n  severity: s\n  impact: [i]\n  leverage: [l]\n  viability: v\n  terrain: t\n  surface: [s]\n  mitre_attack: [T1059]\n",
        );
        let invalid = load("name: T\nmetadata:\n  uuid: t1\n  schema: threat::1.0\n  version: 1\n");
        assert!(check_model("threat", &valid).is_ok());
        assert!(check_model("threat", &invalid).is_err());
        assert!(check_model("widget", &invalid).is_ok());
    }

    /// An objective with one definition and one binding, under `schema`.
    fn objective_text(schema: &str) -> String {
        format!(
            "name: O\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: {schema}\n  \
             version: 1\n  created: '2026-01-01'\n  modified: '2026-01-02'\n  tlp: clear\n\
             objective:\n  priority: High\n  type: Threat\n  description: d\n  composition:\n    \
             strategy: Combined\n    description: c\n  signals:\n    - reuse: \
             00000000-0000-4000-8000-0000000000a1\n    - name: S\n      \
             uuid: 00000000-0000-4000-8000-0000000000d4\n      description: d\n      \
             severity: Medium\n      methodology: Artifacts\n      entities: [Host::Process]\n      \
             data:\n        availability: Complete\n        requirements: logs\n"
        )
    }

    #[test]
    fn an_objective_1_1_is_shown_as_its_definitions_and_an_objective_1_0_as_written() {
        let model = |schema: &str| {
            objective_model(&opentide_schema::node::load(&objective_text(schema)).unwrap())
        };
        let objective = model("objective::1.1").unwrap();
        assert_eq!(objective.objective.signals.len(), 1);
        assert_eq!(objective.objective.signals[0].name, "S");
        // `objective::1.0` has no bindings: its model reads the binding as written.
        assert!(model("objective::1.0").is_err());
    }

    #[test]
    fn no_page_takes_the_folder_index_name() {
        let list = records(
            Scope::Rules,
            vec![
                record("bbbbbbbb-2", "readme"),
                record("aaaaaaaa-1", "README"),
                record("cccccccc-3", "Read me"),
            ],
        );
        let slugs: Vec<&str> = list.iter().map(|r| r.slug.as_str()).collect();
        assert_eq!(slugs, ["read-me", "readme-bbbbbbbb", "readme-aaaaaaaa"]);
        assert!(
            list.iter()
                .all(|record| !record.slug.eq_ignore_ascii_case("readme")),
            "{slugs:?}"
        );
    }

    #[test]
    fn a_windows_device_name_never_names_a_page() {
        let list = records(
            Scope::Rules,
            vec![
                record("aaaaaaaa-1", "CON"),
                record("bbbbbbbb-2", "nul"),
                record("cccccccc-3", "Com1"),
                record("dddddddd-4", "LPT1"),
                record("eeeeeeee-5", "PRN"),
                record("ffffffff-6", "aux"),
                record("abababab-7", "con.txt"),
                record("cdcdcdcd-8", "Console"),
            ],
        );
        let slugs: Vec<&str> = list.iter().map(|r| r.slug.as_str()).collect();
        assert_eq!(
            slugs,
            [
                "_aux", "_com1", "_con", "con-txt", "console", "_lpt1", "_nul", "_prn"
            ]
        );
    }

    /// A name of any length gives a page a file name file systems take, and
    /// two that are cut alike still get a page each (#4686).
    #[test]
    fn a_long_name_gives_a_page_name_that_fits() {
        let long = "a".repeat(305);
        let list = records(
            Scope::Rules,
            vec![
                record("aaaaaaaa-1", &long),
                record("bbbbbbbb-2", &format!("{long}b")),
                record("bbbbbbbb-3", &format!("{long}c")),
                record("cccccccc-4", &format!("{} {long}", "d".repeat(234))),
                record("dddddddd-5", &format!("{} {long}", "d".repeat(234))),
            ],
        );
        let slugs: Vec<&str> = list.iter().map(|r| r.slug.as_str()).collect();
        assert_eq!(
            slugs,
            [
                "a".repeat(243),
                format!("{}-bbbbbbbb", "a".repeat(235)),
                format!("{}-bbbbbbbb-1", "a".repeat(233)),
                format!("{}-aaaaaaaa", "d".repeat(234)),
                format!("{}-dddddddd", "d".repeat(234)),
            ]
        );
        assert!(slugs.iter().all(|slug| slug.len() <= MAX_STEM_BYTES));
    }

    #[test]
    fn records_sort_by_name_and_get_unique_slugs() {
        let list = records(
            Scope::Threats,
            vec![
                record("bbbbbbbb-2", "Sentinel-KQL rule"),
                record("aaaaaaaa-1", "sentinel KQL Rule"),
                record("cccccccc-3", "Alpha"),
            ],
        );
        let slugs: Vec<(&str, &str)> = list
            .iter()
            .map(|r| (r.uuid.as_str(), r.slug.as_str()))
            .collect();
        assert_eq!(
            slugs,
            [
                ("cccccccc-3", "alpha"),
                ("aaaaaaaa-1", "sentinel-kql-rule"),
                ("bbbbbbbb-2", "sentinel-kql-rule-bbbbbbbb"),
            ]
        );
    }

    #[test]
    fn a_model_error_names_the_rule_its_first_error_and_how_many_more() {
        let document = opentide_schema::node::load(
            "name: R\nmetadata:\n  uuid: u\n  schema: rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\nconfigurations:\n  sentinel:\n    query: q\n",
        )
        .unwrap();
        let error = typed::<RuleV1_1>(&document).unwrap_err().detail;
        assert_eq!(
            error,
            "\"R\" does not validate: description: missing required field (and 3 more); opentide \
             validate shows each finding"
        );
        let document = opentide_schema::node::load(
            "name: R\nmetadata:\n  uuid: u\n  schema: rule::1.1\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n",
        )
        .unwrap();
        let error = typed::<RuleV1_1>(&document).unwrap_err().detail;
        assert_eq!(
            error,
            "\"R\" does not validate: description: missing required field; opentide validate shows each finding"
        );
    }

    /// A document that reads into its model but breaks one of the model's
    /// constraints fails the catalogue, naming the rule and the full path.
    #[test]
    fn a_failed_constraint_fails_the_catalogue() {
        let rule = |version: &str| {
            opentide_schema::node::load(&format!(
                "name: Sysdig rule\nmetadata:\n  uuid: u\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d\nstatus: STAGING\nseverity: Medium\ntechniques: [T1059.004]\ndetection_model: m\nresponse:\n  alert_severity: Medium\nconfigurations:\n  sysdig:\n    enabled: true\n    schema: platform::sysdig::1.0\n    status: STAGING\n    condition: spawned_process\n    minimum_engine_version: {version}\n"
            ))
            .unwrap()
        };
        assert!(typed::<RuleV1_0>(&rule("1")).is_ok());
        let error = typed::<RuleV1_0>(&rule("-1")).unwrap_err().detail;
        assert_eq!(
            error,
            "\"Sysdig rule\" does not validate: configurations.sysdig.minimum_engine_version: \
             must be 0 or more; opentide validate shows each finding"
        );
    }

    /// garde's report of a model is worded as a structure error is: the
    /// first failed constraint, where, and how many more.
    #[test]
    fn a_constraint_report_names_the_first_failure() {
        use garde::Validate as _;
        let (_, _, model) = record("u-1", "Threat");
        let Model::Threat(mut threat) = model else {
            unreachable!("a threat record");
        };
        threat.threat.impact = vec!["a; b".to_owned()];
        threat.threat.leverage = Vec::new();
        let report = threat.validate_with(&Pins::default()).unwrap_err();
        let root = opentide_schema::node::load("name: Threat\n").unwrap();
        let line = describe_constraints(&report, root.root_node());
        assert!(
            line.starts_with(
                "\"Threat\" does not validate: threat.impact[0]: \"a; b\" packs several"
            ),
            "{line}"
        );
        assert!(
            line.ends_with(" (and 1 more); opentide validate shows each finding"),
            "{line}"
        );
    }

    /// A `chaining` entry (an insertion-ordered map since the models moved to
    /// `IndexMap`) names its threat by the first non-empty key of `vector`,
    /// `target`, `uuid` and `id`, in that order, whatever order its keys were
    /// written in.
    #[test]
    fn a_chaining_entry_names_its_threat_by_key_priority() {
        let entry = |pairs: &[(&str, &str)]| -> indexmap::IndexMap<String, String> {
            pairs
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect()
        };
        assert_eq!(
            chain_target(&entry(&[
                ("id", "i"),
                ("uuid", "u"),
                ("target", "t"),
                ("vector", "v")
            ])),
            Some("v")
        );
        assert_eq!(
            chain_target(&entry(&[("id", "i"), ("uuid", "u"), ("target", "t")])),
            Some("t")
        );
        assert_eq!(
            chain_target(&entry(&[("id", "i"), ("uuid", "u")])),
            Some("u")
        );
        assert_eq!(
            chain_target(&entry(&[("vector", ""), ("relation", "r"), ("id", "i")])),
            Some("i")
        );
        assert_eq!(
            chain_target(&entry(&[("vector", ""), ("relation", "r")])),
            None
        );
    }

    #[test]
    fn the_sentence_lowers_a_multi_byte_first_letter() {
        // #1946: the first character is split off whole.
        assert_eq!(
            sentence(None, "", "École 😀", 2),
            "an object does not validate: the object: école 😀 (and 1 more); \
             opentide validate shows each finding"
        );
        assert!(sentence(None, "x", "😀 é", 1).contains(": x: 😀 é;"));
        assert!(sentence(None, "x", "", 1).contains(": x: ;"));
    }
}
