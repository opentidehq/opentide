//! The rules that run the same query (`query_copied`): two enabled blocks of
//! one platform, on a tenant in common, that find the same.
//!
//! What a block finds is the host's to say ([`SameQuery::runs`]), since the
//! query engines sit above this crate. Until a language lowers to the MIR it is
//! the block's text without its comments and spacing (#5148 compares plans).
//! This module puts the blocks together. Each block of a group of two or more
//! is a place of one finding on the workspace ([`super::places`]).
//!
//! Verus: pending #5382

use std::collections::BTreeSet;

use indexmap::IndexMap;
use opentide_schema::tree::Node;

use super::levels::TenantReach;
use super::{LintFinding, LintQueryCheck, Record, Subject};
use crate::fields;

/// What an enabled block of a rule finds, from [`LintQueryCheck::same_queries`].
#[derive(Debug, Clone)]
pub struct SameQuery {
    /// The block's platform.
    pub platform: String,
    /// What the block finds: two blocks of one platform with the same text find
    /// the same.
    pub runs: String,
    /// The finding on this block, should another one be the same.
    pub finding: LintFinding,
}

/// The tenants a block deploys to: `None` for one nothing narrows down.
type Tenants = Option<BTreeSet<String>>;

/// A block that may have a copy.
pub(super) struct Candidate {
    query: SameQuery,
    tenants: Tenants,
    /// Whether the run reports on its file.
    selected: bool,
}

impl Candidate {
    /// The block, in a file the run does not report on.
    pub(super) const fn elsewhere(mut self) -> Self {
        self.selected = false;
        self
    }
}

/// The blocks of `record` that may have a copy: the enabled ones that run
/// somewhere, as far as `reach` knows.
// unproved(pending #5382)
pub(super) fn candidates(
    check: &dyn LintQueryCheck,
    record: &Record,
    reach: Option<&dyn TenantReach>,
    selected: bool,
) -> Vec<Candidate> {
    let (None, Some(text), Some(document)) = (&record.parse_error, &record.text, &record.document)
    else {
        return Vec::new();
    };
    let Some(configurations) = document
        .root_node()
        .and_then(|root| fields::mapping(root, "configurations"))
    else {
        return Vec::new();
    };
    let uuid = record.uuid.as_deref();
    check
        .same_queries(&record.path, &record.relative, uuid, text, document)
        .into_iter()
        .filter_map(|query| {
            let block = configurations.get(&query.platform)?;
            if reach.is_some_and(|reach| !reach.runs(block)) {
                return None;
            }
            let tenants = tenants(reach, &query.platform, block)?;
            Some(Candidate {
                query,
                tenants,
                selected,
            })
        })
        .collect()
}

/// The tenants of `block`: the ones a deploy sends it to where the workspace
/// has tenants of `platform`, and the ones it names where it has none. The
/// outer `None` is for a block that no deploy sends anywhere.
// unproved(pending #5382)
fn tenants(reach: Option<&dyn TenantReach>, platform: &str, block: Node<'_>) -> Option<Tenants> {
    if let Some(reach) = reach.filter(|reach| reach.has_tenants(platform)) {
        let reached: BTreeSet<String> = reach.tenants(platform, block).into_iter().collect();
        return (!reached.is_empty()).then_some(Some(reached));
    }
    let named: BTreeSet<String> = fields::as_list(block.get("tenants"))
        .into_iter()
        .filter_map(|tenant| Some(tenant.as_str()?.to_owned()))
        .collect();
    Some((!named.is_empty()).then_some(named))
}

/// Whether two blocks may be on one tenant.
// unproved(pending #5382)
fn meet(a: &Tenants, b: &Tenants) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => !a.is_disjoint(b),
        _ => true,
    }
}

/// The findings of the blocks that have a copy: those in the files the run
/// reports on, then the others.
// unproved(pending #5382)
pub(super) fn findings(candidates: Vec<Candidate>) -> (Vec<LintFinding>, Vec<LintFinding>) {
    let mut same: IndexMap<(String, String), Vec<Candidate>> = IndexMap::new();
    for candidate in candidates {
        let key = (
            candidate.query.platform.clone(),
            candidate.query.runs.clone(),
        );
        same.entry(key).or_default().push(candidate);
    }
    let (mut shown, mut elsewhere) = (Vec::new(), Vec::new());
    for ((platform, runs), blocks) in same {
        for group in groups(blocks) {
            // Rules of one text on tenants apart are findings apart: the first
            // tenant tells them from each other.
            let on = group
                .iter()
                .filter_map(|block| block.tenants.as_ref()?.first())
                .min()
                .cloned()
                .unwrap_or_default();
            for block in group {
                let finding = block.query.finding.about(Subject {
                    key: format!("{platform}::{on}::{runs}"),
                    needs: 2,
                });
                if block.selected {
                    shown.push(finding);
                } else {
                    elsewhere.push(finding);
                }
            }
        }
    }
    (shown, elsewhere)
}

/// `blocks` in groups of two or more, each linked to another of its group by a
/// tenant they share. A block without such a link is in none.
// unproved(pending #5382)
fn groups(blocks: Vec<Candidate>) -> Vec<Vec<Candidate>> {
    let mut groups: Vec<Vec<Candidate>> = Vec::new();
    for block in blocks {
        let (linked, apart): (Vec<_>, Vec<_>) = groups.into_iter().partition(|group| {
            group
                .iter()
                .any(|other| meet(&other.tenants, &block.tenants))
        });
        groups = apart;
        let mut group: Vec<Candidate> = linked.into_iter().flatten().collect();
        group.push(block);
        groups.push(group);
    }
    groups.retain(|group| group.len() > 1);
    groups
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, Severity};

    /// An enabled block of Sentinel on `tenants`.
    fn on(tenants: &[&str]) -> Candidate {
        let found = Diagnostic::new("query_copied", Severity::Warning, "a copy");
        Candidate {
            query: SameQuery {
                platform: "sentinel".to_owned(),
                runs: "T".to_owned(),
                finding: LintFinding::from_engine("a.yaml", None, found),
            },
            tenants: Some(tenants.iter().map(|&name| name.to_owned()).collect()),
            selected: true,
        }
    }

    #[test]
    fn a_block_alone_on_its_tenants_is_in_no_group() {
        let sizes = |blocks: Vec<Candidate>| -> Vec<usize> {
            groups(blocks).iter().map(Vec::len).collect()
        };
        assert!(sizes(vec![on(&["a"])]).is_empty());
        assert_eq!(sizes(vec![on(&["a"]), on(&["b"]), on(&["a"])]), [2]);
        // The last links the two before it.
        assert_eq!(sizes(vec![on(&["a"]), on(&["b"]), on(&["a", "b"])]), [3]);
    }
}
