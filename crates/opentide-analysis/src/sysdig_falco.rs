//! What the editor needs of `.opentide/configurations/platforms/sysdig-falco.toml`
//! (an organisation's Falco macros and lists, #3493) that is not reading the
//! file: its path, the tenants `sysdig.toml` configures, and Falco's own
//! findings on a macro's condition. The file itself is read by one parser,
//! `opentide_workspace::sysdig_falco::read`, which the language server calls
//! (`opentide-lsp`'s `falco_config`).

use opentide_core::Diagnostic;
use toml_edit::{Document, Item};

/// The path of the file, under `.opentide/configurations/`.
pub const SYSDIG_FALCO_CONFIGURATION: &str = "platforms/sysdig-falco.toml";

/// Whether `path` is a workspace's Sysdig Falco configuration.
pub fn is_falco_configuration(path: &str) -> bool {
    path.replace('\\', "/").ends_with(&format!(
        ".opentide/configurations/{SYSDIG_FALCO_CONFIGURATION}"
    ))
}

/// The tenants `sysdig.toml` configures (`[[tenants]]`'s `name`), in file
/// order. A file that does not parse names none.
pub fn configured_tenants(sysdig_toml: &str) -> Vec<String> {
    let Ok(document) = Document::parse(sysdig_toml) else {
        return Vec::new();
    };
    document
        .get("tenants")
        .and_then(Item::as_array_of_tables)
        .map(|tenants| {
            tenants
                .iter()
                .filter_map(|tenant| tenant.get("name").and_then(Item::as_str))
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

/// Falco's findings on a macro's `condition`, as the engine checks a Sysdig
/// block's macro. An append's text is a fragment, which the engine accepts;
/// that it starts with `and` or `or` is the file's own constraint
/// (`falco_append_condition`), reported once there. A whole condition may not
/// start with one. The ranges are the condition's own.
pub fn condition_findings(condition: &str, append: bool) -> Vec<Diagnostic> {
    let context = opentide_falco::Context {
        sysdig: true,
        macro_condition: true,
        append: (!append).then_some(false),
        ..opentide_falco::Context::default()
    };
    opentide_falco::analyze_with(condition, &context).diagnostics
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_configured_tenants_are_read_in_file_order() {
        assert_eq!(
            configured_tenants(
                "[[tenants]]\nname = \"b\"\n[[tenants]]\nname = \"a\"\n[[tenants]]\n"
            ),
            ["b", "a"]
        );
        assert!(configured_tenants("not = [toml").is_empty());
        assert!(configured_tenants("[tenants]\nname = \"x\"\n").is_empty());
    }

    #[test]
    fn the_path_is_the_platforms_sysdig_falco_file() {
        assert!(is_falco_configuration(
            "/w/.opentide/configurations/platforms/sysdig-falco.toml"
        ));
        assert!(is_falco_configuration(
            "C:\\w\\.opentide\\configurations\\platforms\\sysdig-falco.toml"
        ));
        assert!(!is_falco_configuration(
            "/w/.opentide/configurations/platforms/sysdig.toml"
        ));
        assert!(!is_falco_configuration("/w/platforms/sysdig-falco.toml"));
    }

    fn codes(condition: &str, append: bool) -> Vec<String> {
        condition_findings(condition, append)
            .into_iter()
            .map(|d| d.code)
            .collect()
    }

    #[test]
    fn the_condition_is_checked_as_a_sysdig_macro() {
        // Sysdig takes an event type Falco does not know: a warning there,
        // an error in plain Falco.
        let found = condition_findings("evt.type = nosuchevent", false);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].code, "falco_unknown_event");
        assert_eq!(found[0].severity, opentide_core::Severity::Warning);
    }

    #[test]
    fn falco_checks_a_condition_whole_or_as_a_fragment() {
        assert_eq!(codes("container.nope = 1", false), ["falco_unknown_field"]);
        assert!(codes("container.id != host", false).is_empty());
        // A whole condition may not start with `and`; an append's does.
        assert_eq!(
            codes("and container.id != host", false),
            ["falco_append_condition"]
        );
        assert!(codes("and container.id != host", true).is_empty());
        // An append that is no fragment is the file's finding, not the engine's.
        assert!(codes("container.id != host", true).is_empty());
        assert_eq!(
            codes("and container.nope = 1", true),
            ["falco_unknown_field"]
        );
    }
}
