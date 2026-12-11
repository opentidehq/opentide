//! `platforms/sysdig-falco.toml` (sysdig-falco-1.0, #3493): the spec's
//! fixtures read, and what each way of getting the file wrong reports.

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::Path;

use opentide_schema::configuration::falco::{self, Read};
use opentide_schema::configuration::toml;

const TENANTS: [&str; 2] = ["sysdig-eu3", "sysdig-us2"];

fn read_text(text: &str, tenants: Option<&[&str]>) -> Read {
    let tree = toml::parse(text).expect("the text is TOML");
    let tenants: Option<Vec<String>> = tenants.map(|t| t.iter().map(|t| (*t).to_owned()).collect());
    falco::read(tree.node(), tenants.as_deref(), "sysdig-falco.toml")
}

fn codes(read: &Read) -> Vec<&str> {
    read.findings.iter().map(|f| f.code.as_str()).collect()
}

fn fixtures(folder: &str) -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-sysdig-falco")
        .join(folder);
    let mut out: Vec<(String, String)> = std::fs::read_dir(dir)
        .expect("the fixtures folder")
        .map(|entry| {
            let path = entry.expect("an entry").path();
            (
                path.file_name()
                    .expect("a name")
                    .to_string_lossy()
                    .into_owned(),
                std::fs::read_to_string(&path).expect("a fixture"),
            )
        })
        .collect();
    out.sort();
    out
}

/// Each valid fixture reads with no finding.
#[test]
fn the_specs_valid_fixtures_read() {
    let valid = fixtures("valid");
    assert_eq!(valid.len(), 4);
    for (name, text) in valid {
        let read = read_text(&text, Some(&TENANTS));
        assert!(read.findings.is_empty(), "{name}: {:?}", read.findings);
        assert!(!read.definitions.is_empty(), "{name}");
    }
    // The split fixture: two bases on disjoint tenants; the disabled entry
    // is absent.
    let split = &fixtures("valid")
        .into_iter()
        .find(|(name, _)| name == "sysdig-falco-split.toml")
        .expect("the split fixture")
        .1;
    let read = read_text(split, Some(&TENANTS));
    assert_eq!(read.definitions.len(), 2);
    assert_eq!(
        read.definitions[1].items,
        ["registry.example.com", "mirror.example.com"]
    );
}

/// Each invalid fixture raises the code its first comment names.
#[test]
fn the_specs_invalid_fixtures_raise_their_code() {
    let invalid = fixtures("invalid");
    assert_eq!(invalid.len(), 11);
    for (name, text) in invalid {
        let code = text
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("# "))
            .and_then(|line| line.split(':').next())
            .expect("a code in the first comment");
        let read = read_text(&text, Some(&TENANTS));
        assert_eq!(codes(&read), [code], "{name}: {:?}", read.findings);
    }
}

#[test]
fn an_appended_macro_joins_lines_with_single_spaces() {
    let text = "[[macros]]\nname = \"m\"\ntenants = [\"a\"]\nappend = true\ncondition = \"\"\"\nor (proc.pname in (x)\n  and evt.type = execve)\"\"\"\n";
    let read = read_text(text, None);
    assert!(read.findings.is_empty(), "{:?}", read.findings);
    assert_eq!(
        read.definitions[0].condition,
        "or (proc.pname in (x) and evt.type = execve)"
    );
    assert!(read.definitions[0].append);
}

#[test]
fn every_shape_error_is_sysdig_falco_config_at_its_key() {
    let cases: [(&str, &[&str]); 12] = [
        (
            "[[macros]]\ntenants = [\"a\"]\ncondition = \"x\"\n",
            &["macros", "0"],
        ),
        (
            "[[macros]]\nname = \"m\"\ncondition = \"x\"\n",
            &["macros", "0"],
        ),
        (
            "[[macros]]\nname = \"m\"\ntenants = []\ncondition = \"x\"\n",
            &["macros", "0", "tenants"],
        ),
        (
            "[[macros]]\nname = \"m\"\ntenants = [\"a\"]\n",
            &["macros", "0"],
        ),
        (
            "[[macros]]\nname = \"m\"\ntenants = [\"a\"]\ncondition = \" \"\n",
            &["macros", "0", "condition"],
        ),
        (
            "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\n",
            &["lists", "0"],
        ),
        (
            "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\nitems = [\"x\"]\ncondition = \"c\"\n",
            &["lists", "0", "condition"],
        ),
        (
            "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\nitems = []\nappend = true\n",
            &["lists", "0", "items"],
        ),
        (
            "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\nitems = [true]\n",
            &["lists", "0", "items", "0"],
        ),
        (
            "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\nitems = [\"x\"]\nappend = \"yes\"\n",
            &["lists", "0", "append"],
        ),
        (
            "[[lists]]\nname = 3\ntenants = [\"a\"]\nitems = [\"x\"]\n",
            &["lists", "0", "name"],
        ),
        ("other = 1\n", &["other"]),
    ];
    for (text, path) in cases {
        let read = read_text(text, None);
        assert_eq!(
            codes(&read),
            ["sysdig_falco_config"],
            "{text}: {:?}",
            read.findings
        );
        assert_eq!(read.findings[0].field_path, path, "{text}");
        assert!(read.definitions.is_empty(), "{text}");
    }
    // `lists` that is no array of tables.
    let read = read_text("lists = 3\n", None);
    assert_eq!(codes(&read), ["sysdig_falco_config"]);
}

#[test]
fn tenants_names_and_appends_have_their_own_codes() {
    // An unknown tenant at its position; the entry is left out.
    let read = read_text(
        "[[lists]]\nname = \"l\"\ntenants = [\"sysdig-eu3\", \"nope\"]\nitems = [\"x\"]\n",
        Some(&TENANTS),
    );
    assert_eq!(codes(&read), ["sysdig_falco_tenant"]);
    assert_eq!(read.findings[0].field_path, ["lists", "0", "tenants", "1"]);
    assert!(read.definitions.is_empty());
    // A name and a keyword.
    for name in ["a-b", "and", "1x"] {
        let read = read_text(
            &format!("[[lists]]\nname = \"{name}\"\ntenants = [\"a\"]\nitems = [\"x\"]\n"),
            None,
        );
        assert_eq!(codes(&read), ["falco_definition_name"], "{name}");
    }
    // `or` and `and` start an appended condition; a word that only begins so
    // does not.
    for (condition, ok) in [
        ("and x", true),
        ("or x", true),
        ("android = 1", false),
        ("x", false),
    ] {
        let read = read_text(
            &format!(
                "[[macros]]\nname = \"m\"\ntenants = [\"a\"]\nappend = true\ncondition = \"{condition}\"\n"
            ),
            None,
        );
        assert_eq!(read.findings.is_empty(), ok, "{condition}");
    }
}

#[test]
fn duplicates_are_per_kind_name_append_and_tenant() {
    let entry = |kind: &str, name: &str, tenants: &str, extra: &str| {
        let body = if kind == "lists" {
            "items = [\"x\"]\n"
        } else {
            "condition = \"and x\"\n"
        };
        format!("[[{kind}]]\nname = \"{name}\"\ntenants = [{tenants}]\n{body}{extra}\n")
    };
    let a = "\"a\"";
    let b = "\"b\"";
    let both = "\"a\", \"b\"";
    // Disjoint tenants; a base beside its append; a disabled twin.
    for text in [
        entry("lists", "l", a, "") + &entry("lists", "l", b, ""),
        entry("macros", "m", a, "") + &entry("macros", "m", a, "append = true\n"),
        entry("lists", "l", a, "") + &entry("lists", "l", a, "enabled = false\n"),
    ] {
        assert!(read_text(&text, None).findings.is_empty(), "{text}");
    }
    // Two bases, two appends on one tenant; a macro and a list of one name.
    for text in [
        entry("lists", "l", both, "") + &entry("lists", "l", b, ""),
        entry("macros", "m", a, "append = true\n") + &entry("macros", "m", a, "append = true\n"),
        entry("macros", "n", a, "") + &entry("lists", "n", both, ""),
    ] {
        let read = read_text(&text, None);
        assert_eq!(codes(&read), ["sysdig_falco_duplicate"], "{text}");
    }
}

#[test]
fn entries_that_name_each_other_are_a_cycle_on_their_tenant() {
    let macro_entry = |name: &str, tenants: &str, condition: &str| {
        format!(
            "[[macros]]\nname = \"{name}\"\ntenants = [{tenants}]\ncondition = \"{condition}\"\n"
        )
    };
    let cycle = macro_entry("m_a", "\"a\"", "m_b and x")
        + &macro_entry("m_b", "\"a\"", "evt.type = open and m_a");
    let read = read_text(&cycle, None);
    assert_eq!(codes(&read), ["falco_definition_cycle"]);
    assert_eq!(read.findings[0].field_path, ["macros", "0", "name"]);
    // On another tenant they do not name each other.
    let apart = macro_entry("m_a", "\"a\"", "m_b and x") + &macro_entry("m_b", "\"b\"", "m_a");
    assert!(read_text(&apart, None).findings.is_empty());
    // A list through its items; a field with a dot is no name.
    let list = "[[lists]]\nname = \"l_a\"\ntenants = [\"a\"]\nitems = [\"l_b\"]\n[[lists]]\nname = \"l_b\"\ntenants = [\"a\"]\nitems = [\"l_a\"]\n";
    assert_eq!(codes(&read_text(list, None)), ["falco_definition_cycle"]);
    let dotted = macro_entry("proc", "\"a\"", "proc.name = x");
    assert!(read_text(&dotted, None).findings.is_empty());
}

#[test]
fn a_finding_is_located_at_its_key() {
    let text = "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\nitems = [\"x\"]\nstatus = 1\n";
    let tree = toml::parse(text).expect("TOML");
    let read = falco::read(tree.node(), None, "f");
    let (start, end) = falco::locate(tree.node(), &read.findings[0].field_path);
    assert_eq!(start.line(), 5);
    assert!(end.column() >= start.column());
    // A path that leads nowhere stops at the deepest node it reaches.
    let missing = vec!["lists".to_owned(), "0".to_owned(), "condition".to_owned()];
    assert_eq!(falco::locate(tree.node(), &missing).0.line(), 1);
}

use opentide_schema::configuration::checks::{
    Layers, configured_sysdig_tenants, file_key, text_issues, workspace_issues,
};

/// The resolved configuration of a workspace with these Sysdig tenants and
/// this `sysdig-falco.toml`.
fn resolved(tenants: &[&str], falco_toml: &str) -> opentide_core::tree::NodeRef {
    let mut text = String::from("[platforms.sysdig]\nenabled = true\n");
    for tenant in tenants {
        text.push_str(&format!(
            "[[platforms.sysdig.tenants]]\nname = \"{tenant}\"\n"
        ));
    }
    // The file's own tables, under `platforms."sysdig-falco"`.
    for line in falco_toml.lines() {
        text.push_str(
            &line
                .replace("[[lists]]", "[[platforms.\"sysdig-falco\".lists]]")
                .replace("[[macros]]", "[[platforms.\"sysdig-falco\".macros]]"),
        );
        text.push('\n');
    }
    toml::parse(&text).expect("TOML")
}

#[test]
fn the_configured_tenants_are_the_sysdig_tenants_once_each() {
    let tree = resolved(&["eu3", "us2", "eu3"], "");
    assert_eq!(configured_sysdig_tenants(tree.node()), ["eu3", "us2"]);
    assert!(configured_sysdig_tenants(resolved(&[], "").node()).is_empty());
}

/// The workspace's findings read the file against the configured tenants,
/// each named after the file.
#[test]
fn the_workspace_checks_the_file_against_the_configured_tenants() {
    let entry = "[[lists]]\nname = \"l\"\ntenants = [\"eu3\", \"ap1\"]\nitems = [\"x\"]\n";
    let tree = resolved(&["eu3", "us2"], entry);
    let found = workspace_issues(tree.node());
    let ours: Vec<_> = found
        .iter()
        .filter(|f| f.code.starts_with("sysdig_falco"))
        .collect();
    assert_eq!(ours.len(), 1, "{found:?}");
    assert_eq!(ours[0].code, "sysdig_falco_tenant");
    assert_eq!(ours[0].field_path, ["lists", "0", "tenants", "1"]);
    assert!(
        ours[0]
            .message
            .starts_with("platforms/sysdig-falco.toml.lists.0.tenants.1: "),
        "{}",
        ours[0].message
    );
    // The same file against tenants that include ap1: nothing.
    let tree = resolved(&["eu3", "ap1"], entry);
    assert!(
        workspace_issues(tree.node())
            .iter()
            .all(|f| !f.code.starts_with("sysdig_falco")),
    );
    // No Sysdig tenants configured: every entry's tenant is unknown.
    let tree = resolved(&[], entry);
    assert!(
        workspace_issues(tree.node())
            .iter()
            .any(|f| f.code == "sysdig_falco_tenant")
    );
}

/// The file is its own configuration file: its key, and its shape findings
/// per file (the tenants are the workspace's to check).
#[test]
fn the_file_has_its_own_key_and_per_file_findings() {
    assert_eq!(
        file_key(".opentide/configurations/platforms/sysdig-falco.toml").as_deref(),
        Some("platforms/sysdig-falco.toml")
    );
    let layers = Layers::default();
    let path = ".opentide/configurations/platforms/sysdig-falco.toml";
    let ok = "[[lists]]\nname = \"l\"\ntenants = [\"anywhere\"]\nitems = [\"x\"]\n";
    assert!(text_issues(path, ok, &layers).is_empty());
    let bad = "[[lists]]\nname = \"l\"\ntenants = [\"a\"]\nitems = [\"x\"]\nstatus = 1\n";
    let found = text_issues(path, bad, &layers);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "sysdig_falco_config");
    assert_eq!(found[0].file_path.as_deref(), Some(path));
}
