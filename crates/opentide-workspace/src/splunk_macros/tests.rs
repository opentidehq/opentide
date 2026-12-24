use super::*;
use crate::MemoryFs;

fn tenants() -> Vec<Tenant> {
    vec![
        Tenant {
            name: "prod".into(),
            app: "search".into(),
        },
        Tenant {
            name: "es".into(),
            app: "ES".into(),
        },
    ]
}

fn codes(read: &Read) -> Vec<&'static str> {
    read.issues.iter().map(|issue| issue.code).collect()
}

fn at<'a>(text: &'a str, span: &Span) -> &'a str {
    text.get(span.clone()).unwrap_or("<out of range>")
}

#[test]
fn an_entry_reads_every_key_with_its_spans() {
    let text = "[[tenants]]\nname = \"prod\"\n\n[[macros]]\nname = \"m\"\nargs = [\"a\", \"b-c\"]\ndefinition = 'x=\"$a$\"'\niseval = true\nvalidation = \"isint($a$)\"\nerrormsg = \"no\"\ndescription = \"d\"\napp = \"soc\"\nsharing = \"global\"\ntenants = [\"prod\", \"es\"]\nenabled = false\n";
    let read = parse(text, &tenants());
    assert!(read.issues.is_empty(), "{:?}", read.issues);
    let entry = &read.entries[0];
    assert_eq!(entry.name, "m");
    assert_eq!(entry.args, ["a", "b-c"]);
    assert_eq!(entry.definition.value, "x=\"$a$\"");
    assert!(entry.definition.literal);
    assert_eq!(at(text, &entry.definition.span), "'x=\"$a$\"'");
    assert!(entry.iseval);
    assert_eq!(
        entry.validation.as_ref().map(|v| v.value.as_str()),
        Some("isint($a$)")
    );
    assert_eq!(entry.errormsg, "no");
    assert_eq!(entry.description, "d");
    assert_eq!(entry.app.as_deref(), Some("soc"));
    assert_eq!(entry.sharing, Sharing::Global);
    assert_eq!(entry.tenants, ["prod", "es"]);
    assert!(!entry.enabled);
    assert_eq!(at(text, &entry.span), "[[macros]]");
    assert_eq!(at(text, &entry.name_span), "\"m\"");
    assert_eq!(
        at(text, entry.args_span.as_ref().unwrap()),
        "[\"a\", \"b-c\"]"
    );
    let args: Vec<&str> = entry.arg_spans.iter().map(|s| at(text, s)).collect();
    assert_eq!(args, ["\"a\"", "\"b-c\""]);
    let named: Vec<&str> = entry.tenant_spans.iter().map(|s| at(text, s)).collect();
    assert_eq!(named, ["\"prod\"", "\"es\""]);
    assert_eq!(at(text, &entry.tenants_span), "[\"prod\", \"es\"]");
    assert_eq!(entry.stanza(), "m(2)");
    // Disabled: no macro to resolve.
    assert!(read.macros().is_empty());
}

#[test]
fn defaults_and_the_macro_resolution_reads() {
    let text = "[[macros]]\nname = \"m\"\ndefinition = \"x\"\ntenants = [\"prod\"]\n";
    let read = parse(text, &tenants());
    assert!(read.issues.is_empty());
    let entry = &read.entries[0];
    assert!(entry.args.is_empty() && !entry.iseval && entry.enabled);
    assert_eq!(entry.app, None);
    assert_eq!(entry.sharing, Sharing::App);
    assert!(entry.validation.is_none());
    let macros = read.macros();
    assert_eq!(macros.len(), 1);
    assert_eq!(macros[0].origin, Origin::File(0));
    assert_eq!(macros[0].stanza(), "m");
}

#[test]
fn every_shape_fault_is_its_own_issue_at_its_place() {
    let text = "[[macros]]\nname = 7\ndefinition = \" \"\ntenants = []\nsharing = \"private\"\napp = \"\"\niseval = \"yes\"\nargs = [1]\nbogus = 1\nerrormsg = \"e\"\n";
    let read = parse(text, &tenants());
    assert!(read.entries.is_empty());
    let found: Vec<(&str, &str)> = read
        .issues
        .iter()
        .map(|issue| (issue.code, at(text, &issue.span)))
        .collect();
    for expected in [
        ("splunk_macro_config", "7"),
        ("splunk_macro_config", "\" \""),
        ("splunk_macro_config", "[]"),
        ("splunk_macro_config", "\"private\""),
        ("splunk_macro_config", "\"\""),
        ("splunk_macro_config", "\"yes\""),
        ("splunk_macro_config", "1"),
        ("splunk_macro_config", "bogus"),
        ("splunk_macro_config", "\"e\""),
    ] {
        assert!(found.contains(&expected), "{expected:?}: {found:?}");
    }
    let missing = parse("[[macros]]\nname = \"m\"\n", &tenants());
    let messages: Vec<&str> = missing.issues.iter().map(|i| i.message.as_str()).collect();
    assert_eq!(
        messages,
        [
            "[[macros]] needs `definition`",
            "[[macros]] needs `tenants`"
        ]
    );
    assert_eq!(
        at("[[macros]]\nname", &missing.issues[0].span),
        "[[macros]]"
    );
}

#[test]
fn macros_that_are_no_tables_and_text_that_is_no_toml() {
    assert_eq!(codes(&parse("macros = 1\n", &[])), ["splunk_macro_config"]);
    assert_eq!(
        codes(&parse("macros = [1]\n", &[])),
        ["splunk_macro_config"]
    );
    let inline = parse(
        "macros = [{ name = \"m\", definition = \"x\", tenants = [\"prod\"] }]\n",
        &tenants(),
    );
    assert!(inline.issues.is_empty() && inline.entries.len() == 1);
    assert_eq!(codes(&parse("[[macros\n", &[])), ["splunk_macro_config"]);
    assert!(parse("", &[]).entries.is_empty());
}

#[test]
fn names_args_tenants_duplicates_and_cycles() {
    let one = |extra: &str| codes(&parse(extra, &tenants()));
    let entry = |name: &str, more: &str| {
        format!("[[macros]]\nname = \"{name}\"\ndefinition = \"x\"\ntenants = [\"prod\"]\n{more}")
    };
    assert_eq!(one(&entry("a b", "")), ["splunk_macro_name"]);
    assert_eq!(
        one(&entry("m(1)", "args = [\"a\"]\n")),
        ["splunk_macro_name"]
    );
    assert_eq!(
        one(&entry("m", "args = [\"a\", \"a\"]\n")),
        ["splunk_macro_args"]
    );
    assert_eq!(
        one(&entry("m", "args = [\"a b\"]\n")),
        ["splunk_macro_args"]
    );
    assert_eq!(
        one(
            "[[macros]]\nname = \"m\"\ndefinition = \"x\"\ntenants = [\"prod\", \"dr\", \"prod\"]\n"
        ),
        ["splunk_macro_config"]
    );
    assert_eq!(
        one("[[macros]]\nname = \"m\"\ndefinition = \"x\"\ntenants = [\"dr\"]\n"),
        ["splunk_macro_tenant"]
    );
    // One identity twice; the same name in another app or arity is not.
    assert_eq!(
        one(&(entry("m", "") + &entry("m", "app = \"search\"\n"))),
        ["splunk_macro_duplicate"]
    );
    assert!(one(&(entry("m", "") + &entry("m", "app = \"soc\"\n"))).is_empty());
    assert!(one(&(entry("m", "") + &entry("m", "args = [\"a\"]\n"))).is_empty());
    assert!(one(&(entry("m", "") + &entry("m", "enabled = false\n"))).is_empty());
    // Two globals of one (name, arity) in two apps.
    assert_eq!(
        one(&(entry("m", "sharing = \"global\"\n")
            + &entry("m", "sharing = \"global\"\napp = \"soc\"\n"))),
        ["splunk_macro_duplicate"]
    );
    let cyc = "[[macros]]\nname = \"a\"\ndefinition = \"`b`\"\ntenants = [\"prod\", \"es\"]\n[[macros]]\nname = \"b\"\ndefinition = \"`a`\"\ntenants = [\"prod\", \"es\"]\n";
    let read = parse(cyc, &tenants());
    assert_eq!(codes(&read), ["splunk_macro_cycle"], "once, not per tenant");
    assert!(
        read.issues[0].message.contains("`a` → `b` → `a`"),
        "{}",
        read.issues[0].message
    );
    assert_eq!(at(cyc, &read.issues[0].span), "\"a\"");
    let split = "[[macros]]\nname = \"a\"\ndefinition = \"`b`\"\ntenants = [\"prod\"]\n[[macros]]\nname = \"b\"\ndefinition = \"`a`\"\ntenants = [\"es\"]\n";
    assert!(one(split).is_empty());
}

/// The cycle is looked for in the tenant's own app: on `prod` (`search`), `a` has no `app` and
/// calls `b` of `search`; on `es` (`ES`) it does not see that `b`.
#[test]
fn a_cycle_is_found_in_the_app_of_the_tenant_it_is_on() {
    let on = |tenant: &str| {
        format!(
            "[[macros]]\nname = \"a\"\ndefinition = \"`b`\"\ntenants = [\"{tenant}\"]\n[[macros]]\nname = \"b\"\ndefinition = \"`a`\"\napp = \"search\"\ntenants = [\"{tenant}\"]\n"
        )
    };
    let read = parse(&on("prod"), &tenants());
    let messages: Vec<&str> = read.issues.iter().map(|i| i.message.as_str()).collect();
    assert_eq!(
        messages,
        ["the macros on tenant 'prod' call each other in a cycle: `a` → `b` → `a`"]
    );
    assert_eq!(codes(&parse(&on("es"), &tenants())), [] as [&str; 0]);
}

#[test]
fn the_duplicate_is_reported_at_the_second_entry() {
    let text = "[[macros]]\nname = \"one\"\ndefinition = \"x\"\ntenants = [\"prod\"]\n[[macros]]\nname = \"one\"\ndefinition = \"y\"\ntenants = [\"prod\"]\n";
    let read = parse(text, &tenants());
    assert_eq!(read.issues[0].span.start, text.rfind("\"one\"").unwrap());
    assert!(
        read.issues[0]
            .message
            .contains("app 'search' on tenant 'prod'")
    );
}

#[test]
fn the_workspace_reads_the_tenants_their_apps_the_entries_and_snapshots() {
    let fs = MemoryFs::new();
    fs.write(
        format!("/ws/{FILE}"),
        "[[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"https://s\"\nport = 8089\napp = \"search\"\ntoken = \"$T\"\n\n[[tenants]]\nname = \"es\"\n[tenants.setup]\nurl = \"https://e\"\nport = 8089\napp = \"$APP\"\ntoken = \"$T\"\n\n[[macros]]\nname = \"m\"\ndefinition = \"x\"\ntenants = [\"prod\"]\n[[macros]]\nname = \"off\"\ndefinition = \"x\"\ntenants = [\"prod\"]\nenabled = false\n",
    );
    fs.write(
        "/ws/.opentide/catalogs/splunk/prod/meta.json",
        "{\"taken\": \"t\", \"tenant\": \"prod\", \"url\": \"https://u:p@s:8089/?q\"}",
    );
    fs.write(
        "/ws/.opentide/catalogs/splunk/prod/macros.json",
        "{\"macros\": [{\"app\": \"search\", \"definition\": \"y\", \"name\": \"s\", \"sharing\": \"app\", \"stanza\": \"s\"}]}",
    );
    let ws = workspace(&fs, Path::new("/ws"), |_, _| panic!("reads")).unwrap();
    let apps: Vec<(&str, &str)> = ws
        .tenants
        .iter()
        .map(|t| (t.name.as_str(), t.app.as_str()))
        .collect();
    assert_eq!(apps, [("prod", "search"), ("es", "$APP")]);
    assert_eq!(ws.macros.len(), 1);
    assert_eq!(ws.macros[0].name, "m");
    assert_eq!(ws.path, FILE);
    assert_eq!(ws.snapshots.get("prod").map(|s| s.len()), Some(1));
    assert!(!ws.is_empty());
    // No file: nothing, and no issue.
    let empty = MemoryFs::new();
    assert_eq!(read(&empty, Path::new("/ws"), &[]), Read::default());
    // Not UTF-8: an issue.
    empty.write(format!("/ws/{FILE}"), vec![0xFF]);
    assert_eq!(
        codes(&read(&empty, Path::new("/ws"), &[])),
        ["splunk_macro_config"]
    );
}

/// Only a missing file defines nothing: one that is there and cannot be read
/// is an issue, or a deploy would take every macro the tenants hold as gone.
#[test]
fn a_file_that_is_there_and_cannot_be_read_is_an_issue_not_no_macros() {
    let fs = MemoryFs::new();
    // A folder in the file's place.
    fs.create_dir(format!("/ws/{FILE}"));
    let found = read(&fs, Path::new("/ws"), &[]);
    // With the platform's separators, as the error names it.
    let path: std::path::PathBuf = Path::new("/ws").join(FILE).components().collect();
    assert!(found.entries.is_empty());
    assert_eq!(
        found.issues,
        [Issue {
            code: "splunk_macro_config",
            message: format!("{FILE}: {} is a directory", path.display()),
            span: 0..0,
        }]
    );
}

#[test]
fn names_are_letters_digits_underscores_and_dashes() {
    for (name, ok) in [
        ("a", true),
        ("a-b_9", true),
        ("9", true),
        ("", false),
        ("a b", false),
        ("a(1)", false),
        ("a`", false),
        ("é", false),
    ] {
        assert_eq!(is_name(name), ok, "{name:?}");
    }
}
