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

/// [`Facts`] of a parse; `None` for one that did not load or has no root.
pub(crate) fn facts(parsed: &Parsed) -> Option<Facts> {
    let Parsed::Document(document) = parsed else {
        return None;
    };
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
