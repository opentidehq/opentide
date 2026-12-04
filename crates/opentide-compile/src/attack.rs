//! MITRE ATT&CK for the compilers: the techniques a rule inherits through its
//! detection model, and the `att&ck` vocabulary's names, links and stages.

use std::collections::HashSet;

use opentide_schema::tree::{Node, Value};
use opentide_schema::vocab::{Entry, Vocabularies, Vocabulary};
use opentide_workspace::Index;

/// The vocabulary field of ATT&CK techniques.
pub const ATTACK: &str = "att&ck";

/// Why the resolver could not finish: an object it walked lacks a key the walk
/// requires (an objective's `objective`, a threat's `threat` or
/// `threat.mitre_attack`). The string is the missing key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MissingKey(pub String);

/// The family the index files `uuid` under (`get_type`): an object family, or
/// `signal`.
fn family_of<'i>(index: &'i Index, uuid: &str) -> Option<(&'i str, Node<'i>)> {
    for (family, objects) in &index.objects {
        if let Some(object) = objects.get(uuid) {
            return object.root().map(|root| (family.as_str(), root));
        }
    }
    index
        .signals
        .get(uuid)
        .map(|signal| ("signal", signal.node.node()))
}

/// The strings of a sequence node; anything else is no strings.
fn strings(node: Option<Node<'_>>) -> Vec<String> {
    match node.map(Node::value) {
        Some(Value::Seq(items)) => items
            .iter()
            .filter_map(|item| match item.value() {
                Value::Str(text) => Some(text.to_string()),
                Value::Int(integer) => Some(integer.to_string()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The techniques `uuid` resolves to: a rule's through its detection model, a
/// signal's through its objective, an objective's own `mitre_attack` or else
/// its threats', a threat's `mitre_attack`; each list de-duplicated in order.
/// An object the index does not hold resolves to none.
pub fn techniques(index: &Index, uuid: &str) -> Result<Vec<String>, MissingKey> {
    resolve(index, uuid, 0, &mut HashSet::new())
}

/// Objects link at most this deep: a link past it adds no techniques.
const MAX_DEPTH: usize = 64;

/// The techniques of `uuid`, entering each object once (`entered`): an
/// object reached again, through a cycle or a second link, adds nothing the
/// first visit did not already add before it, so the walk is linear in the
/// links (#2593) and the de-duplicated result the same.
fn resolve(
    index: &Index,
    uuid: &str,
    depth: usize,
    entered: &mut HashSet<String>,
) -> Result<Vec<String>, MissingKey> {
    if depth > MAX_DEPTH || !entered.insert(uuid.to_owned()) {
        return Ok(Vec::new());
    }
    let Some((family, body)) = family_of(index, uuid) else {
        return Ok(Vec::new());
    };
    let mut found: Vec<String> = Vec::new();
    match family {
        "rule" => {
            let Some(parent) = body
                .get("detection_model")
                .filter(|node| opentide_workspace::index::holds_name(*node))
            else {
                return Ok(Vec::new());
            };
            if let Some(parent) = parent.as_str() {
                found.extend(resolve(index, parent, depth + 1, entered)?);
            }
        }
        "objective" => {
            let objective = body
                .get("objective")
                .ok_or_else(|| MissingKey("objective".to_owned()))?;
            let attack = objective.get("mitre_attack");
            if attack.is_some_and(
                |attack| matches!(attack.value(), Value::Seq(items) if !items.is_empty()),
            ) {
                found = strings(attack);
            } else if let Some(Value::Seq(threats)) = objective.get("threats").map(Node::value) {
                for threat in threats {
                    if let Some(threat) = threat.as_str() {
                        found.extend(resolve(index, threat, depth + 1, entered)?);
                    }
                }
            }
        }
        "signal" => {
            let Some(owner) = index.signals.get(uuid).map(|signal| signal.owner.as_str()) else {
                return Ok(Vec::new());
            };
            found.extend(resolve(index, owner, depth + 1, entered)?);
        }
        "threat" => {
            let threat = body
                .get("threat")
                .ok_or_else(|| MissingKey("threat".to_owned()))?;
            let attack = threat
                .get("mitre_attack")
                .ok_or_else(|| MissingKey("mitre_attack".to_owned()))?;
            found = strings(Some(attack));
        }
        _ => {}
    }
    Ok(opentide_core::text::unique(found))
}

/// The vocabulary entries the compilers read.
pub struct Attack {
    vocabulary: Option<std::sync::Arc<Vocabulary>>,
    vocabularies: Vocabularies,
}

impl Attack {
    /// The `att&ck` vocabulary of `vocabularies`.
    pub fn new(vocabularies: &Vocabularies) -> Self {
        Self {
            vocabulary: vocabularies.get(ATTACK),
            vocabularies: vocabularies.clone(),
        }
    }

    /// The entry `id` names: by key after the stage prefix
    /// is resolved, else the entry whose `legacy` is `id`.
    pub fn entry(&self, id: &str) -> Option<&Entry> {
        let vocabulary = self.vocabulary.as_deref()?;
        let key = self.vocabularies.identifier(ATTACK, id);
        if let Some(entry) = vocabulary.entries.get(key) {
            return Some(entry);
        }
        vocabulary.entries.values().find(|entry| {
            entry
                .extra
                .get("legacy")
                .and_then(|value| value.as_str())
                .is_some_and(|legacy| legacy == key)
        })
    }

    /// The entry's name.
    pub fn name(&self, id: &str) -> Option<&str> {
        self.entry(id).map(|entry| entry.name.as_str())
    }

    /// The entry's link, if it has one.
    pub fn link(&self, id: &str) -> Option<&str> {
        self.entry(id)
            .map(|entry| entry.link.as_str())
            .filter(|link| !link.is_empty())
    }

    /// The entry's stages (`tide.vocab.stages`).
    pub fn stages(&self, id: &str) -> Vec<String> {
        self.entry(id)
            .map(|entry| entry.stages.clone())
            .unwrap_or_default()
    }
}

/// The Enterprise ATT&CK tactics, in matrix order, with their ids.
pub const TACTIC_ORDER: [(&str, &str); 15] = [
    ("Reconnaissance", "TA0043"),
    ("Resource Development", "TA0042"),
    ("Initial Access", "TA0001"),
    ("Execution", "TA0002"),
    ("Persistence", "TA0003"),
    ("Privilege Escalation", "TA0004"),
    ("Stealth", "TA0005"),
    ("Defense Impairment", "TA0112"),
    ("Credential Access", "TA0006"),
    ("Discovery", "TA0007"),
    ("Lateral Movement", "TA0008"),
    ("Collection", "TA0009"),
    ("Command and Control", "TA0011"),
    ("Exfiltration", "TA0010"),
    ("Impact", "TA0040"),
];

/// The tactic a vocabulary stage maps to: its name in any case,
/// the misspelt `priviledge escalation`, and `defense evasion` as `Stealth`.
pub fn tactic(stage: &str) -> Option<(&'static str, &'static str)> {
    let key = stage.trim().to_lowercase();
    match key.as_str() {
        "priviledge escalation" => Some(("Privilege Escalation", "TA0004")),
        "defense evasion" => Some(("Stealth", "TA0005")),
        _ => TACTIC_ORDER
            .iter()
            .find(|(name, _)| name.to_lowercase() == key)
            .copied(),
    }
}

/// Name prefixes of the matrices other than Enterprise.
pub const NON_ENTERPRISE_PREFIXES: [&str; 2] = ["Mobile : ", "Industrial : "];

/// Whether a technique's name places it outside Enterprise ATT&CK.
pub fn non_enterprise(name: &str) -> bool {
    NON_ENTERPRISE_PREFIXES
        .iter()
        .any(|prefix| name.starts_with(prefix))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stages_map_to_tactics() {
        assert_eq!(tactic("execution"), Some(("Execution", "TA0002")));
        assert_eq!(tactic(" Defense Evasion "), Some(("Stealth", "TA0005")));
        assert_eq!(
            tactic("Priviledge Escalation"),
            Some(("Privilege Escalation", "TA0004"))
        );
        assert_eq!(tactic("Inhibit Response Function"), None);
    }

    #[test]
    fn bundled_entries_have_names_and_stages() {
        let attack = Attack::new(&Vocabularies::bundled());
        assert_eq!(
            attack.name("T1059"),
            Some("Command and Scripting Interpreter")
        );
        assert!(
            attack
                .stages("T1059")
                .iter()
                .any(|stage| stage == "Execution")
        );
        assert!(attack.entry("T0000000").is_none());
    }

    /// An index of `(family, uuid, document)`.
    fn index_of(objects: &[(&str, &str, &str)]) -> Index {
        let mut index = Index::default();
        for (family, uuid, text) in objects {
            index
                .objects
                .entry((*family).to_owned())
                .or_default()
                .insert(
                    (*uuid).to_owned(),
                    opentide_workspace::Object {
                        uuid: (*uuid).to_owned(),
                        family: (*family).to_owned(),
                        path: std::path::PathBuf::from(format!("{uuid}.yaml")),
                        document: std::sync::Arc::new(opentide_schema::node::load(text).unwrap()),
                    },
                );
        }
        index
    }

    fn threat(uuid: &str, techniques: &str) -> (String, String, String) {
        (
            "threat".to_owned(),
            uuid.to_owned(),
            format!("metadata: {{uuid: {uuid}}}\nthreat: {{mitre_attack: [{techniques}]}}\n"),
        )
    }

    fn objective(uuid: &str, threats: &str) -> (String, String, String) {
        (
            "objective".to_owned(),
            uuid.to_owned(),
            format!("metadata: {{uuid: {uuid}}}\nobjective: {{threats: [{threats}]}}\n"),
        )
    }

    fn index_from(objects: &[(String, String, String)]) -> Index {
        let borrowed: Vec<(&str, &str, &str)> = objects
            .iter()
            .map(|(family, uuid, text)| (family.as_str(), uuid.as_str(), text.as_str()))
            .collect();
        index_of(&borrowed)
    }

    /// #2593: an objective whose `threats` lists itself twice is entered
    /// once, not 2^65 times. The walk runs on its own thread, so the old
    /// one fails here after ten seconds instead of running for ever.
    #[test]
    fn an_object_linked_twice_is_entered_once() {
        let (sender, receiver) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let index = index_from(&[
                objective("o1", "o1, o1, t1, o2"),
                objective("o2", "o2, o2, o1, t2"),
                threat("t1", "T1059"),
                threat("t2", "T1003"),
            ]);
            let _ = sender.send(techniques(&index, "o1"));
        });
        let resolved = receiver
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("the walk finishes");
        assert_eq!(resolved.unwrap(), ["T1059", "T1003"]);
    }

    /// Objects reached twice without a cycle give what they did when each
    /// link was walked: their techniques in first-seen order, once.
    #[test]
    fn shared_links_keep_the_first_seen_order() {
        let index = index_from(&[
            objective("o1", "o2, o3, t2"),
            objective("o2", "t1, t2"),
            objective("o3", "t2, t1, t3, o2"),
            threat("t1", "T1"),
            threat("t2", "T2, T1"),
            threat("t3", "T3"),
        ]);
        assert_eq!(techniques(&index, "o1").unwrap(), ["T1", "T2", "T3"]);
        assert_eq!(techniques(&index, "o3").unwrap(), ["T2", "T1", "T3"]);
    }
}
