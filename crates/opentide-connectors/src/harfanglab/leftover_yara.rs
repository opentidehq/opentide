//! Verus: out of scope (rule 3): a filter over the files a tenant listed, held by unit tests
//!
//! A YARA file a Sigma rule left on the tenant (harfanglab-1.0 1.23, "A rule of the other kind
//! left on the tenant", #4369). A change of kind from `yara` to `sigma` writes the Sigma rule and
//! leaves the YARA file live. The file has no address by the rule's uuid (its id is the
//! tenant's), so only the run's listing ([`super::yara::listed`]) finds it, by its marker, the
//! meta entry `id = "<uuid>"`. The check never lists: with no complete listing in the run there
//! is nothing to report.

use super::RULE_LEFTOVER;
use super::yara::{self, YaraFile};
use crate::connector::{DeployEvent, DeployRequest, DeployWarning, TenantContext};

/// A YARA file that carries a Sigma rule's marker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeftYara {
    /// The file's id, `None` when the tenant listed it with none.
    pub id: Option<String>,
    /// Whether it is in the tenant's YARA source: the warning, else an information note.
    pub owned: bool,
}

/// The files of *files*, the run's complete listing, that carry the marker *uuid*, in listing
/// order. A file is owned when its source is *yara_source*, the tenant's YARA source; with none
/// configured, no file is.
#[must_use]
pub fn left_yara_files(files: &[YaraFile], uuid: &str, yara_source: Option<&str>) -> Vec<LeftYara> {
    files
        .iter()
        .filter(|file| file.markers.iter().any(|marker| marker == uuid))
        .map(|file| LeftYara {
            id: file.id.clone(),
            owned: yara_source.is_some() && file.source_id.as_deref() == yara_source,
        })
        .collect()
}

/// What a Sigma write or delete of *request* reports: for each YARA file of the run's complete listing
/// that carries the rule's marker, the warning [`RULE_LEFTOVER`] when it is in the tenant's YARA
/// source, else an information event of that name with the file's id. Nothing when the run has
/// no complete listing ([`yara::listed`] never lists), and nothing when the tenant's settings do
/// not read: the check never fails the rule.
// unproved(pending #5277)
#[must_use]
pub fn report(
    cx: TenantContext<'_>,
    request: &DeployRequest,
) -> (Vec<DeployWarning>, Vec<DeployEvent>) {
    let listed = yara::complete(&request.state, &cx.tenant.label.tenant);
    let Some(Ok(files)) = listed.as_deref() else {
        return (Vec::new(), Vec::new());
    };
    let Ok(source) = yara::yara_source(cx) else {
        return (Vec::new(), Vec::new());
    };
    let mut warnings = Vec::new();
    let mut events = Vec::new();
    for file in left_yara_files(files, &request.rule_id, source.as_deref()) {
        let id = file.id.unwrap_or_default();
        if file.owned {
            warnings.push(DeployWarning::new(
                RULE_LEFTOVER,
                format!(
                    "HarfangLab tenant {} still holds the YARA file {}, which carries this Sigma \
                     rule's uuid {}: {}",
                    cx.tenant.label.tenant,
                    if id.is_empty() { "with no id" } else { &id },
                    request.rule_id,
                    super::left_live(request.operation, "file", "Sigma rule")
                ),
            ));
        } else {
            events.push(DeployEvent::new(RULE_LEFTOVER).with_field("yara_file", id));
        }
    }
    (warnings, events)
}

#[cfg(test)]
mod tests {
    use super::*;

    const UUID: &str = "00000000-0000-4000-8003-000000000017";
    const OWN: &str = "66666666-7777-4888-9999-aaaaaaaaaaaa";
    const OTHER: &str = "99999999-9999-4999-8999-999999999999";

    fn file(id: Option<&str>, source: Option<&str>, markers: &[&str]) -> YaraFile {
        YaraFile {
            id: id.map(str::to_owned),
            source_id: source.map(str::to_owned),
            markers: markers.iter().map(|m| (*m).to_owned()).collect(),
        }
    }

    fn left(id: Option<&str>, owned: bool) -> LeftYara {
        LeftYara {
            id: id.map(str::to_owned),
            owned,
        }
    }

    /// The fixture's cases (specifications, fixtures/platforms/harfanglab/leftover-yara.json).
    #[test]
    fn each_file_gives_the_spec_s_finding() {
        let own = file(Some("f1"), Some(OWN), &[UUID]);
        assert_eq!(
            left_yara_files(std::slice::from_ref(&own), UUID, Some(OWN)),
            [left(Some("f1"), true)]
        );
        let other = file(Some("f2"), Some(OTHER), &[UUID]);
        assert_eq!(
            left_yara_files(std::slice::from_ref(&other), UUID, Some(OWN)),
            [left(Some("f2"), false)]
        );
        let none = file(Some("f3"), None, &[UUID]);
        assert_eq!(
            left_yara_files(&[none], UUID, Some(OWN)),
            [left(Some("f3"), false)]
        );
        assert_eq!(
            left_yara_files(&[own, other], UUID, Some(OWN)),
            [left(Some("f1"), true), left(Some("f2"), false)]
        );
        assert!(left_yara_files(&[], UUID, Some(OWN)).is_empty());
    }

    /// Only the marker counts: a file of another uuid, or with no marker, is not left by this rule.
    #[test]
    fn a_file_without_the_marker_is_not_reported() {
        let files = [
            file(Some("f1"), Some(OWN), &[]),
            file(
                Some("f2"),
                Some(OWN),
                &["00000000-0000-4000-8003-000000000018"],
            ),
            file(
                Some("f3"),
                Some(OWN),
                &["00000000-0000-4000-8003-000000000018", UUID],
            ),
        ];
        assert_eq!(
            left_yara_files(&files, UUID, Some(OWN)),
            [left(Some("f3"), true)]
        );
    }

    /// With no YARA source configured, no file is the tenant's own: every one is a note.
    #[test]
    fn with_no_yara_source_no_file_is_owned() {
        let files = [
            file(Some("f1"), None, &[UUID]),
            file(Some("f2"), Some(OWN), &[UUID]),
        ];
        assert_eq!(
            left_yara_files(&files, UUID, None),
            [left(Some("f1"), false), left(Some("f2"), false)]
        );
    }

    /// A file the tenant listed with no id is still reported, with none to name.
    #[test]
    fn a_file_with_no_id_is_reported() {
        assert_eq!(
            left_yara_files(&[file(None, Some(OWN), &[UUID])], UUID, Some(OWN)),
            [left(None, true)]
        );
    }
}
