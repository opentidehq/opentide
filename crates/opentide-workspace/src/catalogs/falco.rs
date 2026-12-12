//! The workspace's Falco macros and lists for Sysdig, as name resolution
//! reads them (sysdig-1.1 1.13; opentidehq/opentide#3493): a Sysdig rule's
//! bare name resolves, for each tenant the rule deploys to, against its block,
//! then the enabled `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`
//! for that tenant, then the tenant's snapshot ([`super::sysdig`]).
//!
//! The entries are read only through [`crate::sysdig_falco::read`]: the one
//! parser of them, whose issues `opentide validate` and the editor report. A
//! disabled entry is left out. The entries stay in file order. A name has one
//! append per (kind, name, tenant), a second being `sysdig_falco_duplicate`,
//! so a name's text on a tenant is its base, then the snapshot's unrecorded
//! appends, then the file's append.

use std::path::Path;

use opentide_core::sysdig::{Definition, DefinitionKind, FalcoWorkspace};
use opentide_schema::configuration::checks::configured_sysdig_tenants;

use crate::fs::FileSystem;
use crate::root::Roots;
use crate::sysdig_falco::{self, Body, Entry};

/// The file that holds the entries (`platforms/sysdig.toml`), relative to the
/// workspace root.
pub const FILE: &str = sysdig_falco::FILE;

/// The workspace at `root`: its Falco entries, in file order, and the Sysdig
/// tenants its configuration names (which a rule that names none reaches).
///
/// # Errors
///
/// The workspace's configuration cannot be used ([`crate::config::ConfigError`]):
/// every command stops on it, and no name is then judged against entries or
/// tenants it could not read.
pub fn workspace(
    fs: &dyn FileSystem,
    root: &Path,
) -> Result<FalcoWorkspace, crate::config::ConfigError> {
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    let configuration = crate::config::load(fs, &roots)?;
    let tenants = configured_sysdig_tenants(configuration.resolved.tree.node());
    let read = sysdig_falco::read(fs, root, &tenants);
    let definitions: Vec<Definition> = read
        .entries
        .iter()
        .filter(|entry| entry.enabled)
        .map(definition)
        .collect();
    Ok(FalcoWorkspace {
        definitions: definitions.into(),
        tenants,
    })
}

/// An entry as name resolution reads it ([`opentide_core::sysdig::Definition`]).
pub fn definition(entry: &Entry) -> Definition {
    let (kind, condition, items) = match &entry.body {
        Body::Condition(text) => (DefinitionKind::Macro, text.clone(), Vec::new()),
        Body::Items(items) => (DefinitionKind::List, String::new(), items.clone()),
    };
    Definition {
        kind,
        name: entry.name.clone(),
        append: entry.append,
        condition,
        items,
        tenants: entry.tenants.clone(),
        path: FILE.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;
    use opentide_core::sysdig::DefinitionKind;

    const SYSDIG: &str = "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n[[tenants]]\nname = \"eu3\"\n";

    /// A workspace whose `sysdig.toml` holds [`SYSDIG`]'s tenants, then
    /// `falco`'s `[[macros]]` and `[[lists]]` (#3560).
    fn fs_with(falco: &str) -> MemoryFs {
        let fs = MemoryFs::new();
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            format!("{SYSDIG}{falco}"),
        );
        fs
    }

    /// #3493: the entries that are enabled, lists then macros, each
    /// in file order, with the tenants they are for; the configured tenants
    /// once each.
    #[test]
    fn entries_and_configured_tenants_are_read() {
        let fs = fs_with(
            r#"
[[macros]]
name = "m_one"
tenants = ["eu3"]
condition = """
proc.name = x
and evt.type = execve"""

[[lists]]
name = "l_one"
tenants = ["eu3", "us2"]
items = ["10.0.0.1", 7]

[[lists]]
name = "l_off"
tenants = ["eu3"]
items = ["a"]
enabled = false
"#,
        );
        let read = workspace(&fs, Path::new("/ws")).unwrap();
        assert_eq!(read.tenants, ["eu3", "us2"]);
        let shown: Vec<(&str, DefinitionKind, &[String])> = read
            .definitions
            .iter()
            .map(|d| (d.name.as_str(), d.kind, d.tenants.as_slice()))
            .collect();
        assert_eq!(
            shown,
            [
                (
                    "l_one",
                    DefinitionKind::List,
                    &["eu3".to_owned(), "us2".to_owned()][..]
                ),
                ("m_one", DefinitionKind::Macro, &["eu3".to_owned()][..]),
            ]
        );
        assert_eq!(read.definitions[0].items, ["10.0.0.1", "7"]);
        assert_eq!(
            read.definitions[1].condition,
            "proc.name = x and evt.type = execve"
        );
        assert_eq!(read.definitions[0].path, FILE);
    }

    #[test]
    fn no_file_no_definitions() {
        let fs = MemoryFs::new();
        fs.write("/ws/.opentide/configurations/platforms/sysdig.toml", SYSDIG);
        let read = workspace(&fs, Path::new("/ws")).unwrap();
        assert!(read.definitions.is_empty());
        assert_eq!(read.tenants, ["eu3", "us2"]);
        assert!(
            workspace(&MemoryFs::new(), Path::new("/ws"))
                .unwrap()
                .tenants
                .is_empty()
        );
    }

    /// A configuration that cannot be used is an error, not "no tenants":
    /// no name is then judged against what could not be read.
    #[test]
    fn a_configuration_that_cannot_be_used_is_an_error() {
        let fs = fs_with("");
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "[[statuses
",
        );
        assert!(workspace(&fs, Path::new("/ws")).is_err());
    }
}
