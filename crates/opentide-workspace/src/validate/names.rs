//! The tables the cross-rule checks group every rule of the workspace into
//! (`graylog_title_duplicate`, `exabeam_name_duplicate`,
//! `exabeam_name_length`, `google_secops_name_duplicate`,
//! `bitdefender_name_duplicate`,
//! `carbon_black_report_collision`, `harfanglab_rule_name_duplicate`), which the
//! [`crate::Workspace`] keeps between runs. A keystroke's run narrowed to one
//! rule made all three again from every rule, about a third of its time at
//! 5,000 rules (#2122); a run now asks them about the rules it checks. They
//! are made of what [`facts`] reads of each file, so a kept table is the one
//! a fresh run makes while no file's facts change and the index holds the
//! same objects and sources.

use opentide_schema::objects::platform::google_secops::advisories;
use opentide_schema::objects::platform::{
    bitdefender, carbon_black, datadog, exabeam, graylog, harfanglab,
};
use opentide_schema::tree::{Node, Value};

use crate::index::{Index, Source};
use crate::load::Parsed;

/// The rules of the workspace grouped by the name each platform gives them.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(crate) struct NameGroups {
    /// The rule objects by their event definition title.
    pub(crate) titles: graylog::Titles,
    /// The rule sources by their Exabeam name.
    pub(crate) exabeam: exabeam::NameTable,
    /// Where each rule [`Self::exabeam`] was made from is in the index's
    /// sources, in the table's order.
    exabeam_sources: Vec<usize>,
    /// The rule objects by their Google SecOps rule name.
    pub(crate) google: advisories::NameTable,
    /// The rule objects by their GravityZone name.
    pub(crate) bitdefender: bitdefender::names::NameTable,
    /// The rule objects by their Carbon Black Cloud report's title.
    pub(crate) carbon_black: carbon_black::Reports,
    /// The rule objects by their HarfangLab kind and name.
    pub(crate) harfanglab: harfanglab::NameTable,
}

impl NameGroups {
    /// Groups the rules of `index`: the objects of the `rule` family for
    /// Graylog and Google SecOps, every rule file with a UUID for Exabeam (a
    /// file a later one displaced included), as each check grouped them.
    pub(crate) fn new(index: &Index) -> Self {
        let objects: Vec<(&str, Node<'_>)> = index
            .objects
            .get("rule")
            .into_iter()
            .flatten()
            .filter_map(|(uuid, object)| Some((uuid.as_str(), object.root()?)))
            .collect();
        let mut sources: Vec<(String, Node<'_>)> = Vec::new();
        let mut exabeam_sources = Vec::new();
        for (position, source) in index.sources.iter().enumerate() {
            if source.family != "rule" {
                continue;
            }
            let Some(root) = source.document.root_node() else {
                continue;
            };
            let Some(uuid) = source_uuid(root) else {
                continue;
            };
            sources.push((uuid.to_string(), root));
            exabeam_sources.push(position);
        }
        super::cross_rule_steps(objects.len() * 5 + sources.len());
        let pairs: Vec<(&str, Node<'_>)> = sources
            .iter()
            .map(|(uuid, root)| (uuid.as_str(), *root))
            .collect();
        Self {
            titles: graylog::Titles::new(&objects),
            exabeam: exabeam::NameTable::new(&pairs),
            exabeam_sources,
            google: advisories::NameTable::new(objects.iter().copied()),
            bitdefender: bitdefender::names::NameTable::new(objects.iter().copied()),
            carbon_black: carbon_black::Reports::new(objects.iter().copied()),
            harfanglab: harfanglab::NameTable::new(objects.iter().copied()),
        }
    }

    /// The first rule file whose UUID is `uuid`, as [`Self::exabeam`] knows
    /// it.
    pub(crate) fn exabeam_source<'i>(&self, index: &'i Index, uuid: &str) -> Option<&'i Source> {
        let position = *self.exabeam_sources.get(self.exabeam.first(uuid)?)?;
        index.sources.get(position)
    }
}

/// The UUID Exabeam's table keys a rule file by: its `metadata.uuid`, when
/// that holds a name.
fn source_uuid(root: Node<'_>) -> Option<Node<'_>> {
    root.get("metadata")
        .filter(|metadata| matches!(metadata.value(), Value::Map(_)))
        .and_then(|metadata| metadata.get("uuid"))
        .filter(|uuid| crate::index::holds_name(*uuid))
}

/// The key Exabeam's table holds a rule file under: its `metadata.uuid`, which
/// is not the UUID the index keys the object by when the file also has a
/// top-level `uuid`.
pub(crate) fn exabeam_key(document: &opentide_schema::node::Document) -> Option<String> {
    source_uuid(document.root_node()?).map(|uuid| uuid.to_string())
}

/// What the cross-rule checks read of one file's document. A check that reads
/// more of another rule adds it here: an edit that leaves these as they are
/// checks no other rule. [`NameGroups`] reads its Exabeam UUID, its
/// Graylog title, its enabled Exabeam name, its Google SecOps rule name, its
/// GravityZone name,
/// where its Carbon Black Cloud report lands, its HarfangLab kind and name,
/// each as the check resolves it. `datadog_rule_reference` reads whether the
/// rule has a Datadog block. Which files are rule objects and sources,
/// and under which UUID the index holds them, is what
/// [`crate::Invalidation::identity_changed`] compares.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Facts {
    uuid: Option<String>,
    title: Option<String>,
    exabeam: Option<String>,
    google: Option<String>,
    bitdefender: Option<bitdefender::names::EnabledName>,
    carbon_black: Option<carbon_black::ReportTarget>,
    harfanglab: Option<(harfanglab::Kind, String)>,
    datadog: bool,
}

impl Facts {
    /// Whether the findings of the rule `other` may read these: a platform
    /// gives both rules one name, compared as its table compares it.
    pub(crate) fn share_a_name(&self, other: &Self) -> bool {
        /// Whether both have a name and `key` makes them one.
        fn same<T, K: PartialEq>(a: Option<&T>, b: Option<&T>, key: impl Fn(&T) -> K) -> bool {
            a.zip(b).is_some_and(|(a, b)| key(a) == key(b))
        }
        // Every fact is named: one more has to be compared here, or said to
        // be no name.
        let Self {
            uuid: _,
            title,
            exabeam,
            google,
            bitdefender,
            carbon_black,
            harfanglab,
            datadog: _,
        } = self;
        same(title.as_ref(), other.title.as_ref(), String::clone)
            || same(exabeam.as_ref(), other.exabeam.as_ref(), |name| {
                exabeam::name_key(name)
            })
            || same(google.as_ref(), other.google.as_ref(), |name| {
                advisories::name_key(name)
            })
            || same(bitdefender.as_ref(), other.bitdefender.as_ref(), |rule| {
                rule.name.clone()
            })
            || same(carbon_black.as_ref(), other.carbon_black.as_ref(), |rule| {
                rule.title.clone()
            })
            || same(harfanglab.as_ref(), other.harfanglab.as_ref(), Clone::clone)
    }

    /// Whether a reference to the rule reads the same of both (its UUID,
    /// whether it has a Datadog block): they differ in names alone, and
    /// [`Self::share_a_name`] says whom that reaches.
    pub(crate) fn refer_alike(&self, other: &Self) -> bool {
        self.uuid == other.uuid && self.datadog == other.datadog
    }
}

/// [`Facts`] of a parse; `None` for one that did not load or has no root.
pub(crate) fn facts(parsed: &Parsed) -> Option<Facts> {
    let Parsed::Document(document) = parsed else {
        return None;
    };
    document_facts(document)
}

/// [`Facts`] of a document; `None` for one with no root.
pub(crate) fn document_facts(document: &opentide_schema::node::Document) -> Option<Facts> {
    let root = document.root_node()?;
    Some(Facts {
        uuid: source_uuid(root).map(|uuid| uuid.to_string()),
        title: graylog::definition_title(root).map(str::to_owned),
        exabeam: exabeam::rule_exabeam_name(root, true),
        google: advisories::enabled_rule_name(root),
        bitdefender: bitdefender::names::enabled_name(root),
        carbon_black: carbon_black::report_target(root),
        harfanglab: harfanglab::sent_name(root).map(|(kind, name)| (kind, name.to_owned())),
        datadog: datadog::has_block(root),
    })
}

#[cfg(test)]
mod tests {
    use super::{Facts, document_facts};

    /// The facts of a rule named `title` with `block` under `configurations`.
    fn facts(title: &str, block: &str) -> Facts {
        let yaml = format!("name: {title}\nconfigurations:\n  {block}\n");
        let document = opentide_schema::node::load(&yaml).unwrap_or_else(|e| panic!("{e:?}"));
        document_facts(&document).unwrap_or_else(|| panic!("no root"))
    }

    /// A reference reads a rule's UUID and whether it has a Datadog block,
    /// not its names.
    #[test]
    fn rules_are_referred_to_alike_by_uuid_and_datadog_block() {
        let rule = |uuid: &str, title: &str, block: &str| {
            facts(&format!("{title}\nmetadata:\n  uuid: {uuid}"), block)
        };
        let (one, two) = (
            "00000000-0000-4000-8000-000000000001",
            "00000000-0000-4000-8000-000000000002",
        );
        let first = rule(one, "One", "sentinel: {}");
        assert!(first.refer_alike(&rule(one, "Two", "graylog: {}")));
        assert!(!first.refer_alike(&rule(two, "One", "sentinel: {}")));
        assert!(!first.refer_alike(&rule(one, "One", "datadog: {}")));
    }

    /// Two rules share a name when one platform's table holds them under one:
    /// compared as that platform compares it, and never across platforms.
    #[test]
    fn rules_share_a_name_as_each_platform_compares_it() {
        let blocks = [
            ("graylog: {enabled: true}", false),
            ("exabeam: {enabled: true}", true),
            ("google_secops: {enabled: true}", true),
            ("bitdefender: {enabled: true}", false),
            ("carbon_black_cloud: {enabled: true, query: x}", false),
            ("harfanglab: {enabled: true, sigma: {}}", false),
        ];
        for (at, (block, folds)) in blocks.iter().enumerate() {
            let one = facts("One", block);
            assert!(one.share_a_name(&facts("One", block)), "{block}");
            assert!(!one.share_a_name(&facts("Two", block)), "{block}");
            assert_eq!(one.share_a_name(&facts("ONE", block)), *folds, "{block}");
            for (other, (another, _)) in blocks.iter().enumerate() {
                assert_eq!(
                    one.share_a_name(&facts("One", another)),
                    at == other,
                    "{block} and {another}"
                );
            }
        }
        assert!(!facts("One", "sentinel: {}").share_a_name(&facts("One", "sentinel: {}")));
    }
}
