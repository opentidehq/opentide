//! `bitdefender_name_duplicate`: the enabled Bitdefender blocks of a workspace
//! that resolve to one GravityZone name. GravityZone refuses a second rule with
//! one name in a company, so the second deploy fails.
//!
//! Verus: out of scope (rule 1): a group-by, whose spec restates it, held by tests; the name is
//! [`gravityzone_name`]'s, proved.

use std::collections::{BTreeMap, BTreeSet};

use super::gravityzone_name;
use crate::tree::{Node, Value};

/// Two enabled blocks resolve to one GravityZone name, a workspace check.
pub const NAME_DUPLICATE: &str = "bitdefender_name_duplicate";

/// The GravityZone name of an enabled block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnabledName {
    /// The name, as deploy sends it.
    pub name: String,
    /// Whether the name is the block's own, not the rule's: it decides where
    /// a finding about it is.
    pub own: bool,
}

/// The GravityZone name of `rule`, as deploy sends it, when its `bitdefender`
/// block is enabled; `None` for a rule with no such block, no name, or a name
/// that is not text, which the schema check reports.
pub fn enabled_name(rule: Node<'_>) -> Option<EnabledName> {
    let block = rule.get("configurations")?.get("bitdefender")?;
    if !matches!(
        block.get("enabled").map(Node::value),
        Some(Value::Bool(true))
    ) {
        return None;
    }
    let own = match block.get("name").map(Node::value) {
        None | Some(Value::Null) => None,
        Some(Value::Str(name)) => Some(name).filter(|name| !name.is_empty()),
        Some(_) => return None,
    };
    // Without a title or a name of its own the name is empty: no name.
    let title = match rule.get("name").map(Node::value) {
        Some(Value::Str(title)) => title,
        _ => "",
    };
    let name = gravityzone_name(title, own);
    (!name.is_empty()).then_some(EnabledName {
        name,
        own: own.is_some(),
    })
}

/// A rule whose GravityZone name another enabled block resolves to too.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NameDuplicate {
    /// Its GravityZone name.
    pub name: String,
    /// The other rules' UUIDs, sorted.
    pub others: Vec<String>,
    /// Whether the name is the block's own, not the rule's.
    own: bool,
}

impl NameDuplicate {
    /// The issue's message.
    pub fn message(&self) -> String {
        format!(
            "GravityZone name {} is also the name of rule(s) {}; GravityZone refuses a second \
             rule with one name in a company",
            crate::configuration::repr::quote(&self.name),
            self.others.join(", ")
        )
    }

    /// The issue's suggestion.
    pub const SUGGESTION: &'static str =
        "Set a distinct configurations.bitdefender.name on one of the rules";

    /// Where the issue is, from the rule's root: the block's `name`, or the
    /// block when it has none.
    pub fn field_path(&self) -> Vec<String> {
        ["configurations", "bitdefender"]
            .into_iter()
            .chain(self.own.then_some("name"))
            .map(str::to_owned)
            .collect()
    }
}

/// The GravityZone names of a workspace's enabled `bitdefender` blocks, by
/// UUID, and the rules of each name. It owns what it holds, so a host can keep
/// it for as long as no rule's name, block or UUID changes.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct NameTable {
    names: BTreeMap<String, EnabledName>,
    by_name: BTreeMap<String, BTreeSet<String>>,
}

impl NameTable {
    /// Groups `rules` (UUID and document) by their enabled block's name.
    pub fn new<'a>(rules: impl IntoIterator<Item = (&'a str, Node<'a>)>) -> Self {
        let mut table = Self::default();
        for (uuid, rule) in rules {
            if let Some(enabled) = enabled_name(rule) {
                table
                    .by_name
                    .entry(enabled.name.clone())
                    .or_default()
                    .insert(uuid.to_owned());
                table.names.insert(uuid.to_owned(), enabled);
            }
        }
        table
    }

    /// The duplicate the rule `uuid` is part of, if its name is another's too.
    pub fn duplicate(&self, uuid: &str) -> Option<NameDuplicate> {
        let EnabledName { name, own } = self.names.get(uuid)?;
        let others: Vec<String> = self
            .by_name
            .get(name)?
            .iter()
            .filter(|other| *other != uuid)
            .cloned()
            .collect();
        (!others.is_empty()).then(|| NameDuplicate {
            name: name.clone(),
            others,
            own: *own,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree::NodeRef;

    fn rule(title: &str, block: &str) -> NodeRef {
        let yaml = format!("{title}\nconfigurations:\n  bitdefender: {block}\n");
        let document = crate::node::load(&yaml).unwrap_or_else(|error| panic!("{error:?}"));
        document.root_ref().unwrap_or_else(|| panic!("empty"))
    }

    fn table(rules: &[(&str, NodeRef)]) -> NameTable {
        NameTable::new(rules.iter().map(|(uuid, rule)| (*uuid, rule.node())))
    }

    #[test]
    fn the_name_is_the_one_deploy_sends() {
        for (title, block, name) in [
            ("name: A", "{enabled: true}", Some("A")),
            ("name: A", "{enabled: true, name: B}", Some("B")),
            ("name: A", "{enabled: true, name: null}", Some("A")),
            ("name: A", "{enabled: true, name: ''}", Some("A")),
            ("name: ' <A>'", "{enabled: true}", Some("‹A›")),
            ("x: 1", "{enabled: true, name: B}", Some("B")),
            ("x: 1", "{enabled: true}", None),
            ("name: 7", "{enabled: true}", None),
            ("name: ' '", "{enabled: true}", None),
            ("name: A", "{enabled: true, name: 7}", None),
            ("name: A", "{enabled: false}", None),
            ("name: A", "{name: B}", None),
            ("name: A", "7", None),
        ] {
            assert_eq!(
                enabled_name(rule(title, block).node())
                    .map(|enabled| enabled.name)
                    .as_deref(),
                name,
                "{title} {block}"
            );
        }
    }

    #[test]
    fn rules_of_one_name_are_each_others_duplicates() {
        let long = "é".repeat(200);
        let table = table(&[
            ("c", rule("name: One", "{enabled: true}")),
            ("a", rule("name: Two", "{enabled: true, name: One}")),
            ("b", rule("name: One", "{enabled: true}")),
            ("off", rule("name: One", "{enabled: false}")),
            ("case", rule("name: ONE", "{enabled: true}")),
            ("l1", rule(&format!("name: {long}1"), "{enabled: true}")),
            ("l2", rule(&format!("name: {long}2"), "{enabled: true}")),
        ]);
        let block = table.duplicate("c").unwrap_or_else(|| panic!("none"));
        assert_eq!((block.name.as_str(), block.own), ("One", false));
        assert_eq!(block.others, ["a", "b"]);
        assert_eq!(block.field_path(), ["configurations", "bitdefender"]);
        assert_eq!(
            block.message(),
            "GravityZone name \"One\" is also the name of rule(s) a, b; GravityZone refuses a \
             second rule with one name in a company"
        );
        let own = table.duplicate("a").unwrap_or_else(|| panic!("none"));
        assert_eq!(own.others, ["b", "c"]);
        assert_eq!(own.field_path(), ["configurations", "bitdefender", "name"]);
        // Compared as sent: cut at 128 characters, and with its case.
        assert!(table.duplicate("l1").is_some());
        for uuid in ["off", "case", "unknown"] {
            assert_eq!(table.duplicate(uuid), None, "{uuid}");
        }
    }
}
