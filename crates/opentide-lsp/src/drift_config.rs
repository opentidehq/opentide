//! The drift policy, `.opentide/configurations/drift.toml`, in the editor:
//! an open buffer reports what `opentide validate` reports of the file
//! (`drift_policy_invalid`), each fault at its key or value. The policy is read
//! with the connectors' path patterns, which sit above this crate and are not
//! built for every target the server is: the host that has them registers the
//! check ([`crate::server::set_drift_policy_check`]); without one a buffer has
//! no findings from here.

use opentide_core::{ByteSpan, Diagnostic, Severity, span_to_range};

/// The configuration key of the file.
const DRIFT_FILE_KEY: &str = "drift.toml";

/// Whether `path` is a workspace's `drift.toml`.
pub(crate) fn is_drift_configuration(path: &str) -> bool {
    opentide_analysis::configuration_path(path).as_deref() == Some(DRIFT_FILE_KEY)
}

/// Whether the host's drift policy check reads the file at `path`, so that the
/// generic configuration check is left out of it: a `drift.toml` with a check
/// registered.
pub(crate) fn reads_it(path: &str) -> bool {
    is_drift_configuration(path) && crate::server::drift_policy_check().is_some()
}

/// The faults of the policy in `text`, each at its place in the buffer.
pub(crate) fn diagnostics(text: &str) -> Vec<Diagnostic> {
    let Some(check) = crate::server::drift_policy_check() else {
        return Vec::new();
    };
    check
        .check_text(text, &[])
        .into_iter()
        .map(|fault| {
            let span = fault.span.unwrap_or(0..0);
            let start = span.start.min(text.len());
            let end = span.end.clamp(start, text.len());
            Diagnostic {
                code: opentide_workspace::validate::DRIFT_POLICY_INVALID.to_owned(),
                severity: Severity::Error,
                message: format!("drift.toml: {}", fault.message),
                range: span_to_range(text, ByteSpan::new(start, end)),
                field_path: None,
                suggestion: None,
                object_uuid: None,
                object_type: None,
                undeclared: None,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::FileSystem;
    use opentide_workspace::validate::{DriftPolicyCheck, DriftPolicyFault};
    use std::path::PathBuf;

    /// A check that finds `mode` an unknown key, as the connectors' does.
    struct Fake;

    impl DriftPolicyCheck for Fake {
        fn check(&self, _: &dyn FileSystem, _: &[PathBuf], _: &[String]) -> Vec<DriftPolicyFault> {
            Vec::new()
        }

        fn check_text(&self, text: &str, _: &[String]) -> Vec<DriftPolicyFault> {
            text.find("mode")
                .map(|start| DriftPolicyFault::new("unknown key `mode`").at(start..start + 4))
                .into_iter()
                .chain([DriftPolicyFault::new("the file as a whole")])
                .collect()
        }
    }

    #[test]
    fn only_a_workspaces_drift_toml_is_the_policy() {
        assert!(is_drift_configuration(
            "/ws/.opentide/configurations/drift.toml"
        ));
        assert!(!is_drift_configuration(
            "/ws/.opentide/configurations/paths.toml"
        ));
        assert!(!is_drift_configuration("/ws/drift.toml"));
        assert!(!is_drift_configuration(
            "/ws/.opentide/configurations/platforms/drift.toml"
        ));
    }

    #[test]
    fn a_drift_toml_is_read_by_the_host_only_with_a_check_registered() {
        const DRIFT: &str = "/ws/.opentide/configurations/drift.toml";
        const OTHER: &str = "/ws/.opentide/configurations/paths.toml";
        crate::server::with_drift_check(&Fake, || {
            assert!(reads_it(DRIFT));
            assert!(!reads_it(OTHER));
        });
        crate::server::without_drift_check(|| {
            assert!(!reads_it(DRIFT));
            assert!(!reads_it(OTHER));
        });
    }

    #[test]
    fn a_buffer_has_the_registered_checks_faults_at_their_places() {
        let found = crate::server::with_drift_check(&Fake, || diagnostics("# c\nmode = 1\n"));
        assert_eq!(found.len(), 2, "{found:?}");
        assert_eq!(found[0].code, "drift_policy_invalid");
        assert_eq!(found[0].message, "drift.toml: unknown key `mode`");
        assert_eq!(found[0].severity, Severity::Error);
        assert_eq!(
            (
                found[0].range.start.line,
                found[0].range.start.character,
                found[0].range.end.character
            ),
            (1, 0, 4)
        );
        // A fault with no position is at the start of the buffer.
        assert_eq!(
            (found[1].range.start.line, found[1].range.start.character),
            (0, 0)
        );
    }
}
