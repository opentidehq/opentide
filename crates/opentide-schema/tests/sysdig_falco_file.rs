//! The Sysdig tenants' Falco macros and lists in the configuration checks:
//! they are the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`
//! (#3560), read by `opentide_workspace::sysdig_falco` with the tenants of
//! the same file, and 1.3.0's `platforms/sysdig-falco.toml` is refused.

use opentide_schema::configuration::checks::{
    Layers, MOVED_FALCO_FILE_KEY, configured_sysdig_tenants, file_key, text_issues,
    workspace_issues,
};
use opentide_schema::configuration::toml;

const MOVED: &str = ".opentide/configurations/platforms/sysdig-falco.toml";
const SYSDIG: &str = ".opentide/configurations/platforms/sysdig.toml";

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

/// 1.3.0's file keeps its key, and whatever it holds, even text that is no
/// TOML, is one finding: `sysdig_falco_file_moved`, which says where its
/// entries go.
#[test]
fn the_moved_file_is_one_finding_whatever_it_holds() {
    assert_eq!(file_key(MOVED).as_deref(), Some(MOVED_FALCO_FILE_KEY));
    for text in [
        "[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n",
        "",
        "[[lists\n",
    ] {
        let found = text_issues(MOVED, text, &Layers::default());
        let codes: Vec<&str> = found.iter().map(|f| f.code.as_str()).collect();
        assert_eq!(codes, ["sysdig_falco_file_moved"], "{text:?}");
        assert!(
            found[0]
                .message
                .contains("move its `[[macros]]` and `[[lists]]` into `platforms/sysdig.toml`"),
            "{}",
            found[0].message
        );
        assert_eq!(found[0].file_path.as_deref(), Some(MOVED));
    }
}

const ENTRIES: &str = "[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\", 7, 1.5]\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\nappend = false\nenabled = true\ndescription = \"d\"\n";

/// `platforms/sysdig.toml` takes `[[macros]]` and `[[lists]]` beside its own
/// keys: no `unknown_key`, in the file or in the workspace's findings.
#[test]
fn the_platform_file_takes_macros_and_lists() {
    let text = format!(
        "[platform]\nenabled = true\n[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://eu3.invalid\"\napi_token = \"$T\"\n{ENTRIES}"
    );
    let found = text_issues(SYSDIG, &text, &Layers::default());
    assert!(found.is_empty(), "{found:?}");
    let tree = toml::parse(
        "[platforms.sysdig.platform]\nenabled = true\n[[platforms.sysdig.tenants]]\nname = \"eu3\"\n[platforms.sysdig.tenants.setup]\nurl = \"https://eu3.invalid\"\napi_token = \"$T\"\n[[platforms.sysdig.lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n[[platforms.sysdig.macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"x\"\n",
    )
    .unwrap();
    let found = workspace_issues(tree.node());
    assert!(found.is_empty(), "{found:?}");
}

/// What is wrong in an entry is its reader's (`sysdig_falco_config` and the
/// rest, from `opentide_workspace::sysdig_falco`): the model reports nothing
/// there, so a fault is never reported twice. A key beside them still is.
#[test]
fn the_models_findings_in_the_entries_are_left_to_their_reader() {
    let bad = "[[lists]]\nname = 7\nbogus = 1\n[[macros]]\ntenants = []\nitems = [true]\n";
    let found = text_issues(SYSDIG, bad, &Layers::default());
    assert!(found.is_empty(), "{found:?}");
    let tree =
        toml::parse("[platforms.sysdig]\nmacros = 1\n[[platforms.sysdig.lists]]\nname = 7\n")
            .unwrap();
    assert!(workspace_issues(tree.node()).is_empty());
    // Another platform's file has no `[[macros]]`.
    let found = text_issues(
        ".opentide/configurations/platforms/splunk.toml",
        ENTRIES,
        &Layers::default(),
    );
    assert!(found.iter().any(|f| f.code == "unknown_key"), "{found:?}");
    let found = text_issues(SYSDIG, "macro = 1\n", &Layers::default());
    assert!(found.iter().any(|f| f.code == "unknown_key"), "{found:?}");
}

/// `T` read from `text`, which must convert without an error.
#[expect(
    clippy::unwrap_used,
    reason = "a test helper: text that does not convert fails the test"
)]
fn converted<T: opentide_schema::FromNode>(text: &str) -> T {
    let tree = toml::parse(text).unwrap();
    let mut cx = opentide_schema::from_node::Context::new();
    let value = T::from_node(tree.node(), &mut cx);
    assert_eq!(cx.into_errors(), [], "{text}");
    value.unwrap()
}

/// A macro or a list without `enabled` is enabled, in the conversion and in
/// the editor's schema; `enabled = false` is read as written.
#[test]
fn an_entry_without_enabled_is_enabled() {
    use opentide_schema::configuration::models::{SysdigFalcoList, SysdigFalcoMacro};
    use opentide_schema::generate::configuration::model_schema;

    const MACRO: &str = "name = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n";
    const LIST: &str = "name = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n";
    assert!(converted::<SysdigFalcoMacro>(MACRO).enabled);
    assert!(!converted::<SysdigFalcoMacro>(&format!("{MACRO}enabled = false\n")).enabled);
    assert!(converted::<SysdigFalcoList>(LIST).enabled);
    assert!(!converted::<SysdigFalcoList>(&format!("{LIST}enabled = false\n")).enabled);
    for schema in [
        model_schema::<SysdigFalcoMacro>(),
        model_schema::<SysdigFalcoList>(),
    ] {
        let schema = serde_json::to_value(schema).unwrap();
        assert_eq!(
            schema["properties"]["enabled"]["default"],
            serde_json::json!(true),
            "{schema}"
        );
    }
}
