//! The Splunk search macros of `.opentide/configurations/platforms/splunk.toml`
//! in the editor (splunk-macros-1.0, #3554): its top-level `[[macros]]`, in an
//! open buffer or a closed file of a workspace pull, report what `opentide
//! validate` reports of them, because both call the one composition,
//! `opentide_analysis::splunk_macros::diagnostics`: the reader's findings
//! (`opentide_workspace::splunk_macros::parse`: shape, tenants, names,
//! arguments, duplicates, cycles) and the SPL engine's on each definition and
//! validation, each at its span in `splunk.toml`.
//!
//! - hover over an entry's `name` says what the macro is and where it
//!   deploys;
//! - a rule's call goes to the entry it resolves to ([`entry_location`]).
//!
//! The entries are read from the text the editor holds, and so are the
//! tenants they name: the `[[tenants]]` of the same text, read in an
//! in-memory workspace; a `splunk.toml` that cannot be used judges no
//! tenant, and one that is no TOML has its `config_parse` and nothing from
//! here.

use std::path::Path;

use opentide_core::splunk_macros::Tenant;
use opentide_core::{ByteSpan, Diagnostic, span_to_range};
use opentide_workspace::MemoryFs;
use opentide_workspace::config;
use opentide_workspace::root::Roots;
use opentide_workspace::splunk_macros::{self, Entry, configured_tenants};

/// The configuration key of the file that holds the entries.
const SPLUNK_FILE_KEY: &str = "platforms/splunk.toml";

/// Whether `path` is a workspace's Splunk platform file, which holds the
/// macros.
pub(crate) fn is_splunk_configuration(path: &str) -> bool {
    opentide_analysis::configuration_path(path).as_deref() == Some(SPLUNK_FILE_KEY)
}

/// The tenants the `splunk.toml` text configures, or `None` when it cannot
/// be used (a file being typed).
fn tenants_of(splunk_toml: &str) -> Option<Vec<Tenant>> {
    let root = Path::new("/workspace");
    let fs = MemoryFs::new();
    fs.write(root.join(splunk_macros::FILE), splunk_toml.as_bytes());
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    config::load(&fs, &roots)
        .ok()
        .map(|configuration| configured_tenants(configuration.resolved.tree.node()))
}

/// Every finding of the `[[macros]]` of `splunk.toml`'s `text`, each at its
/// span, against the tenants the same text configures. Without a
/// configuration to judge them by, the tenants are not wrong. Text that is
/// no TOML has none: the configuration checks report it (`config_parse`).
pub(crate) fn diagnostics(text: &str) -> Vec<Diagnostic> {
    if opentide_schema::configuration::toml::parse(text).is_err() {
        return Vec::new();
    }
    let tenants = tenants_of(text);
    let configured = tenants.is_some();
    opentide_analysis::splunk_macros::diagnostics(text, &tenants.unwrap_or_default())
        .into_iter()
        .filter(|found| configured || found.code != opentide_core::codes::SPLUNK_MACRO_TENANT)
        .map(|found| {
            let start = found.span.start.min(text.len());
            let end = found.span.end.clamp(start, text.len());
            Diagnostic {
                code: found.code.to_owned(),
                severity: found.severity,
                message: found.message,
                range: span_to_range(text, ByteSpan::new(start, end)),
                field_path: None,
                suggestion: None,
                object_uuid: None,
                object_type: None,
            }
        })
        .collect()
}

fn describe(entry: &Entry) -> String {
    let tenants = entry
        .tenants
        .iter()
        .map(|t| format!("`{t}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let app = entry.app.as_deref().map_or_else(
        || "each tenant's app".to_owned(),
        |app| format!("app `{app}`"),
    );
    let mut out = format!(
        "**`{}`** · Splunk search macro{}{}\n\nstanza `{}`, in {app}, shared `{}`; deploys to {tenants}",
        entry.name,
        if entry.iseval {
            ", an eval expression"
        } else {
            ""
        },
        if entry.enabled { "" } else { " (disabled)" },
        entry.stanza(),
        entry.sharing.as_str(),
    );
    if !entry.description.is_empty() {
        out.push_str("\n\n");
        out.push_str(&entry.description);
    }
    out
}

/// What hovering over the `name` of an entry says.
pub(crate) fn hover(text: &str, offset: usize) -> Option<String> {
    splunk_macros::parse(text, &[])
        .entries
        .iter()
        .find(|entry| entry.name_span.start <= offset && offset <= entry.name_span.end)
        .map(describe)
}

/// The bytes of the `name` of the entry at `index` among the entries of
/// `splunk.toml`'s `text`: where a rule's call to it goes.
pub(crate) fn entry_location(text: &str, index: usize) -> Option<std::ops::Range<usize>> {
    splunk_macros::parse(text, &[])
        .entries
        .get(index)
        .map(|entry| entry.name_span.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "[[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"https://s\"\nport = 8089\napp = \"search\"\ntoken = \"$T\"\n\n[[macros]]\nname = \"corp_a\"\nargs = [\"x\"]\ndefinition = \"index=a (\"\ndescription = \"Why.\"\ntenants = [\"prod\", \"dr\"]\n";

    #[test]
    fn the_files_findings_are_validates_at_their_place() {
        let found = diagnostics(FILE);
        let at: Vec<(&str, &str)> = found
            .iter()
            .map(|d| {
                let lines = opentide_core::LineIndex::new(FILE);
                let span = lines.offset(d.range.start)..lines.offset(d.range.end);
                (d.code.as_str(), FILE.get(span).unwrap_or("?"))
            })
            .collect();
        assert_eq!(
            at,
            [
                ("splunk_macro_tenant", "\"dr\""),
                ("splunk_macro_definition", "("),
            ]
        );
        assert!(
            diagnostics("[[macros\n").is_empty(),
            "no TOML: config_parse's"
        );
        assert!(diagnostics("").is_empty());
    }

    #[test]
    fn hover_names_the_entry_and_the_location_is_its_name() {
        let at = FILE.find("\"corp_a\"").unwrap_or_default();
        let md = hover(FILE, at + 2).unwrap_or_default();
        assert!(md.starts_with("**`corp_a`** · Splunk search macro"), "{md}");
        assert!(
            md.contains(
                "stanza `corp_a(1)`, in each tenant's app, shared `app`; deploys to `prod`, `dr`"
            ),
            "{md}"
        );
        assert!(md.ends_with("Why."), "{md}");
        assert!(hover(FILE, 0).is_none());
        assert_eq!(entry_location(FILE, 0), Some(at..at + 8));
        assert_eq!(entry_location(FILE, 1), None);
        assert!(is_splunk_configuration(
            "/r/.opentide/configurations/platforms/splunk.toml"
        ));
        assert!(!is_splunk_configuration(
            "/r/.opentide/configurations/platforms/sysdig.toml"
        ));
    }
}
