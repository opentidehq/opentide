//! `platforms/sysdig-falco.toml` in the configuration checks (#3493): it is
//! a configuration file of its own, read by `opentide_workspace::sysdig_falco`
//! with the Sysdig tenants of `platforms/sysdig.toml`.

use opentide_schema::configuration::checks::{
    Layers, configured_sysdig_tenants, file_key, text_issues, workspace_issues,
};
use opentide_schema::configuration::toml;

const PATH: &str = ".opentide/configurations/platforms/sysdig-falco.toml";

#[test]
fn the_configured_tenants_are_the_sysdig_tenants_once_each() {
    let tree = toml::parse(
        "[platforms.sysdig]\nenabled = true\n[[platforms.sysdig.tenants]]\nname = \"eu3\"\n[[platforms.sysdig.tenants]]\nname = \"us2\"\n[[platforms.sysdig.tenants]]\nname = \"eu3\"\n[[platforms.sysdig.tenants]]\nsetup = 1\n",
    )
    .unwrap();
    assert_eq!(configured_sysdig_tenants(tree.node()), ["eu3", "us2"]);
    let none = toml::parse("[platforms.sysdig]\nenabled = true\n").unwrap();
    assert!(configured_sysdig_tenants(none.node()).is_empty());
    let other =
        toml::parse("[platforms.splunk]\n[[platforms.splunk.tenants]]\nname = \"x\"\n").unwrap();
    assert!(configured_sysdig_tenants(other.node()).is_empty());
}

/// The file has its own key and no model: its tables are no unknown keys of
/// a platform's configuration, and the workspace's findings do not take it
/// for a platform.
#[test]
fn the_file_is_known_and_has_no_model_here() {
    assert_eq!(
        file_key(PATH).as_deref(),
        Some("platforms/sysdig-falco.toml")
    );
    let text = "[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n";
    assert!(text_issues(PATH, text, &Layers::default()).is_empty());
    let tree = toml::parse(
        "[platforms.sysdig]\nenabled = true\n[[platforms.sysdig.tenants]]\nname = \"eu3\"\n[[platforms.\"sysdig-falco\".lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n",
    )
    .unwrap();
    assert!(
        workspace_issues(tree.node())
            .iter()
            .all(|f| !f.message.contains("sysdig-falco")),
    );
}
