//! The Sigma document the editor and `validate` check for a HarfangLab `sigma` block is the one
//! deploy sends (harfanglab-1.0, "The assembled document", #1561): `opentide-analysis` assembles
//! it from the block's YAML, with a map back to the file, and `opentide-compile` writes it with
//! its YAML serialiser. The two crates cannot depend on each other (one layer), so this test, at
//! the layer above both, holds them equal: the same text, line for line, for each rule, but
//! `status`, which deploy writes as HarfangLab's own word (`testing`) and the analysed document
//! leaves out (it is not a Sigma `status`).

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace and fixture here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_analysis::tide::extract_injections;
use opentide_compile::{Owned, Rule, harfanglab};
use opentide_core::LanguageId;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const TENANT: &str = r#"{"name":"t","setup":{"url":"https://hl.example/","source_id":"src-1"}}"#;

fn workspace(text: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/rules/r0.yaml", text.to_owned());
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// The `content` of the Sigma rule deploy writes for the rule `text`.
fn deployed(text: &str) -> String {
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    // The uuid after `uuid: `, in a block or a flow mapping.
    let uuid = text
        .split_once("uuid: ")
        .and_then(|(_, rest)| rest.split([',', '}', '\n']).next())
        .unwrap();
    let object = index
        .get("rule", &uuid.to_ascii_lowercase())
        .unwrap_or_else(|| panic!("the rule is not indexed: {text}"));
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(TENANT).unwrap())
            .unwrap();
    let writes = harfanglab::compile(&cx, &rule, &tenant).unwrap();
    assert_eq!(writes.len(), 1);
    writes[0]
        .body
        .get("content")
        .and_then(opentide_core::json::Json::as_str)
        .unwrap()
        .to_owned()
}

/// The refusal deploy gives for the rule `text`.
fn compile_error(text: &str) -> String {
    let workspace = workspace(text);
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index
        .get("rule", "00000000-0000-4000-8005-0000000007e1")
        .unwrap();
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(TENANT).unwrap())
            .unwrap();
    harfanglab::compile(&cx, &rule, &tenant)
        .err()
        .map(|error| error.to_string())
        .unwrap_or_default()
}

/// The document the editor checks for the rule `text`.
fn analysed(text: &str) -> String {
    let found = extract_injections(text);
    let sigma: Vec<_> = found
        .iter()
        .filter(|query| query.language == LanguageId::Sigma)
        .collect();
    assert_eq!(sigma.len(), 1, "{text}");
    sigma[0].inner.to_string()
}

/// A rule with the block `block` (under `harfanglab:`), the top-level text `top` and the
/// description `description`.
fn rule(top: &str, description: &str, block: &str) -> String {
    format!(
        "name: HL Rule\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: rule::1.0\n  \
         version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Team\n\
         {description}{top}configurations:\n  harfanglab:\n    status: STAGING\n{block}"
    )
}

const HEAD: &str = "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n";

fn sigma(selections: &str, condition: &str, tail: &str) -> String {
    format!("    sigma:\n{HEAD}{selections}      condition: {condition}\n{tail}")
}

/// Each rule: a name and its text.
fn rules() -> Vec<(&'static str, String)> {
    let plain = "        - name: s\n          field: Image\n          value: x.exe\n";
    let high = "response:\n  alert_severity: High\n";
    let references = "references:\n  public:\n    1: https://example.com/a\n    2: \"https://example.com/b?c=d\"\n";
    let desc = "description: A rule.\n";
    let mut rules = vec![
        ("minimal", rule("", desc, &sigma(plain, "s", ""))),
        (
            "full",
            rule(
                &format!("{high}{references}"),
                desc,
                &format!(
                    "    maturity: Testing\n    tags: [attack.execution, \"x y\"]\n{}",
                    sigma(
                        "        - name: a\n          field: Image\n          modifiers: [endswith]\n          value: x.exe\n        - name: a\n          field: Flag\n          value: true\n        - name: b\n          field: Count\n          value: 3\n        - name: b\n          field: Ratio\n          value: 1.50\n        - name: c\n          field: Cmd\n          modifiers: [contains, all]\n          value: [x, y]\n",
                        "a and b",
                        "      false_positives: [admins]\n"
                    )
                ),
            ),
        ),
        (
            "quoted values",
            rule(
                "",
                desc,
                &sigma(
                    "        - name: s\n          field: Image\n          modifiers: [endswith]\n          value: '*\\cmd.exe'\n        - name: s\n          field: CommandLine\n          modifiers: [contains, all]\n          value:\n            - ' -enc'\n            - 'yes'\n            - '5'\n            - 10.0.0.1\n            - 'a: b'\n            - 'a #b'\n            - \"tab\\there\"\n            - é\n            - ''\n        - name: s\n          field: User\n          value: ''\n        - name: s\n          field: Hash\n          value: 0x1F\n",
                    "s",
                    "",
                ),
            ),
        ),
        (
            "multi-line description and condition",
            rule(
                "",
                "description: |\n  First line.\n\n  Third: line.\n",
                &sigma(
                    "        - name: s\n          field: Image\n          value: x.exe\n        - name: t\n          field: Image\n          value: y.exe\n",
                    "|\n        s\n        and not t\n",
                    "",
                ),
            ),
        ),
        (
            "stripped and kept breaks",
            rule(
                "",
                "description: |-\n  One.\n",
                &sigma(
                    "        - name: s\n          field: Image\n          value: x.exe\n",
                    ">-\n        s\n",
                    "",
                ),
            ),
        ),
        (
            "names that need quotes",
            format!(
                "name: 'A: rule'\n{}",
                rule("", desc, &sigma(
                    "        - name: '1'\n          field: Image\n          value: x.exe\n        - name: a_b\n          field: 'F:ield'\n          value: y\n",
                    "1 and a_b",
                    "",
                ))
                .strip_prefix("name: HL Rule\n")
                .unwrap()
            ),
        ),
        (
            "no description and no author",
            rule("", "", &sigma(plain, "s", "")).replace("  author: Team\n", ""),
        ),
        (
            "severities",
            rule("response:\n  alert_severity: Weird\n", desc, &sigma(plain, "s", "")),
        ),
    ];
    rules.extend(value_rules());
    rules.extend(number_rules());
    rules.extend(logsource_rules(plain, desc));
    rules.extend(group_rules());
    rules
}

/// The rule whose selection `s` holds the key `Image` twice.
fn repeated_field() -> String {
    rule(
        "",
        "description: A rule.\n",
        &sigma(
            "        - name: s\n          field: Image\n          value: a\n        - name: s\n          field: Image\n          value: b\n",
            "s",
            "",
        ),
    )
}

/// #4204: OR groups, each a map of a list, with every kind of value and key in one.
fn group_rules() -> Vec<(&'static str, String)> {
    let desc = "description: A rule.\n";
    let entry = |name: &str, group: &str, field: &str, rest: &str| {
        format!(
            "        - name: {name}\n          group: {group}\n          field: {field}\n{rest}"
        )
    };
    vec![
        (
            "groups",
            rule(
                "",
                desc,
                &sigma(
                    &[
                        entry(
                            "s",
                            "b",
                            "Image",
                            "          modifiers: [endswith]\n          value: a.exe\n",
                        ),
                        "        - name: t\n          field: User\n          value: u\n".to_owned(),
                        entry(
                            "s",
                            "a",
                            "Image",
                            "          value: [a, 1, null, \"x\\ny\"]\n",
                        ),
                        entry("s", "b", "CommandLine", "          value: \"x\\ny\"\n"),
                        entry("s", "a", "'a: b'", "          value: []\n"),
                        entry("s", "c", "Count", "          value: 3\n"),
                        entry("u", "only", "Flag", "          value: true\n"),
                        entry("u", "only", "Path", "          value: \"C:\\\\x\"\n"),
                    ]
                    .concat(),
                    "s and t and u",
                    "",
                ),
            ),
        ),
        (
            "a group of one name",
            rule(
                "",
                desc,
                &sigma(
                    &entry("s", "g", "Image", "          value: x.exe\n"),
                    "s",
                    "",
                ),
            ),
        ),
    ]
}

/// The rules whose log source takes a `service` (harfanglab-1.0 1.14, #4205).
fn logsource_rules(plain: &str, desc: &str) -> Vec<(&'static str, String)> {
    vec![
        (
            "a service without a category",
            rule(
                "",
                desc,
                &format!(
                    "    sigma:\n      logsource:\n        product: windows\n        service: security\n      selections:\n{plain}      condition: s\n"
                ),
            ),
        ),
        (
            "a category and a service",
            rule(
                "",
                desc,
                &format!(
                    "    sigma:\n      logsource:\n        service: 'a: b'\n        category: process_creation\n        product: windows\n      selections:\n{plain}      condition: s\n"
                ),
            ),
        ),
        (
            "an empty category and a service",
            rule(
                "",
                desc,
                &format!(
                    "    sigma:\n      logsource:\n        category:\n        product: windows\n        service: security\n      selections:\n{plain}      condition: s\n"
                ),
            ),
        ),
        (
            "a category and a null service",
            rule(
                "",
                desc,
                &format!(
                    "    sigma:\n      logsource:\n        category: process_creation\n        product: windows\n        service: ~\n      selections:\n{plain}      condition: s\n"
                ),
            ),
        ),
    ]
}

/// #4220: `null`, however the file spells it, and lists of strings, numbers and `null`.
fn value_rules() -> Vec<(&'static str, String)> {
    let desc = "description: A rule.\n";
    vec![(
        "null values and number lists",
        rule(
            "",
            desc,
            &sigma(
                "        - name: s\n          field: Image\n          value: null\n        - name: s\n          field: CommandLine\n          value: ~\n        - name: s\n          field: User\n          value:\n        - name: t\n          field: EventID\n          value: [4624, 4625, 1.5, null, x, '7', ~]\n        - name: t\n          field: LogonType\n          value:\n            - 3\n            - Null\n            - -10\n",
                "s and t",
                "",
            ),
        ),
    )]
}

/// #4365: numbers in every spelling deploy's YAML writer distinguishes, as a scalar and in a list:
/// an exponent (either case, either sign, with and without a point), the shortest decimal, and the
/// smallest and largest floats.
const NUMBERS: &[&str] = &[
    "1e-7",
    "1e16",
    "-2.5E3",
    "1.5e+300",
    "2E-5",
    "1.0e+16",
    "1e15",
    "1e17",
    "0.0001",
    "1.50",
    "-0.0",
    "3.0",
    "123456789.0",
    "5e-324",
    "1.7976931348623157e308",
    "1e21",
    "0x1F",
    "-10",
];

/// One rule per spelling, the number as a scalar value, and one rule holding them all as a list.
fn number_rules() -> Vec<(&'static str, String)> {
    let desc = "description: A rule.\n";
    let scalar = |number: &str| {
        rule(
            "",
            desc,
            &sigma(
                &format!("        - name: s\n          field: Count\n          value: {number}\n"),
                "s",
                "",
            ),
        )
    };
    let mut all: Vec<(&'static str, String)> = NUMBERS
        .iter()
        .map(|number| (*number, scalar(number)))
        .collect();
    all.push((
        "numbers in a list",
        rule(
            "",
            desc,
            &sigma(
                &format!(
                    "        - name: s\n          field: Count\n          value: [{}]\n",
                    NUMBERS.join(", ")
                ),
                "s",
                "",
            ),
        ),
    ));
    all
}

/// #4346: rules whose references and metadata take other YAML forms (a flow mapping, an alias):
/// the document is deploy's.
fn forms() -> Vec<(&'static str, String)> {
    let plain = "        - name: s\n          field: Image\n          value: x.exe\n";
    let desc = "description: A rule.\n";
    vec![
        (
            "references as a flow mapping",
            rule(
                "references:\n  public: {1: https://example.com/a, 2: 'https://example.com/b'}\n",
                desc,
                &sigma(plain, "s", ""),
            ),
        ),
        (
            "references through aliases",
            rule(
                "x-links:\n  first: &a https://example.com/a\n  all: &p\n    1: *a\n    2: https://example.com/b\n\
                 references:\n  public: *p\n",
                desc,
                &sigma(plain, "s", ""),
            ),
        ),
        (
            "an aliased reference value",
            rule(
                "x-links:\n  first: &a https://example.com/a\nreferences:\n  public:\n    1: *a\n    2: https://example.com/b\n",
                desc,
                &sigma(plain, "s", ""),
            ),
        ),
        (
            "metadata in a flow mapping",
            rule("", desc, &sigma(plain, "s", "")).replace(
                "metadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: rule::1.0\n  \
                 version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: Team\n",
                "metadata: {uuid: 00000000-0000-4000-8005-0000000007e1, schema: 'rule::1.0', version: 1, \
                 created: 2026-01-01T10:00:00Z, modified: 2026-01-02, tlp: clear, author: Team}\n",
            ),
        ),
        (
            "a severity and a name through aliases",
            format!(
                "x-words:\n  n: &n 'HL: aliased'\n  sev: &s High\nname: *n\n{}",
                rule("response: {alert_severity: *s}\n", desc, &sigma(plain, "s", ""))
                    .strip_prefix("name: HL Rule\n")
                    .unwrap()
            ),
        ),
    ]
}

/// `content` without its `status:` line.
fn without_status(content: &str) -> String {
    content
        .split_inclusive('\n')
        .filter(|line| !line.starts_with("status: "))
        .collect()
}

#[test]
fn the_analysed_document_is_the_one_deploy_sends() {
    for (name, text) in rules().into_iter().chain(forms()) {
        let deployed = without_status(&deployed(&text));
        let analysed = analysed(&text);
        if name == "null values and number lists" {
            // Deploy writes `null` and the numbers as they are, and a numeric string quoted.
            assert!(
                deployed.contains(
                    "    s:\n        Image: null\n        CommandLine: null\n        User: null\n    \
                     t:\n        EventID:\n            - 4624\n            - 4625\n            - 1.5\n            \
                     - null\n            - x\n            - \"7\"\n            - null\n        LogonType:\n            \
                     - 3\n            - null\n            - -10\n"
                ),
                "{deployed}"
            );
        }
        if name == "groups" {
            assert!(
                deployed.contains(
                    "detection:\n    s:\n        - Image|endswith: a.exe\n          CommandLine: |-\n"
                ),
                "{deployed}"
            );
            assert!(!deployed.contains("group"), "{deployed}");
        }
        assert_eq!(analysed, deployed, "{name}");
    }
}

/// Deploy refuses one key twice in one map (#4204), where it used to keep the last; the
/// analysed document keeps both, so the engine reports `sigma_duplicate_key` on the second.
#[test]
fn a_repeated_field_is_refused_by_deploy_and_kept_by_the_analysis() {
    let text = repeated_field();
    let analysed = analysed(&text);
    assert!(
        analysed.contains("    s:\n        Image: a\n        Image: b\n"),
        "{analysed}"
    );
    let error = compile_error(&text);
    assert!(
        error.contains("selections[1] repeats the key `Image`"),
        "{error}"
    );
}

// The scalars: deploy's serialiser decides, for each string, whether it is plain, single- or
// double-quoted, or a block scalar (with an indentation indicator and a chomping one), and the
// analysed document must write each the same way. The strings are the ones a review brought,
// then every string of up to three characters from an alphabet of the characters that matter.

use opentide_core::json::{Json, Object};

/// `text` as a YAML double-quoted scalar, every character a YAML document may not hold written as
/// an escape.
fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push('\t'),
            '\u{0}'..='\u{1f}'
            | '\u{7f}'..='\u{9f}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{feff}'
            | '\u{fffe}'
            | '\u{ffff}' => {
                out.push_str(&format!("\\u{:04X}", u32::from(c)));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// What deploy writes for a rule whose pieces are the given ones (`harfanglab::sigma_yaml` over the
/// document `harfanglab::sigma` builds, without `status`).
fn deployed_pieces(
    description: &str,
    value: &Json,
    condition: &str,
    false_positives: &[&str],
    field: &str,
    name: &str,
) -> String {
    let mut document = Object::new();
    document.insert("title".into(), "T".into());
    document.insert("id".into(), "00000000-0000-4000-8005-0000000007e1".into());
    if !description.is_empty() {
        document.insert("description".into(), description.into());
    }
    document.insert("author".into(), "Team".into());
    let mut source = Object::new();
    source.insert("category".into(), "process_creation".into());
    source.insert("product".into(), "windows".into());
    document.insert("logsource".into(), Json::Object(source));
    let mut detection = Object::new();
    let mut fields = Object::new();
    fields.insert(field.into(), value.clone());
    detection.insert(name.into(), Json::Object(fields));
    detection.insert("condition".into(), condition.into());
    document.insert("detection".into(), Json::Object(detection));
    if !false_positives.is_empty() {
        document.insert(
            "falsepositives".into(),
            Json::Array(false_positives.iter().map(|s| (*s).into()).collect()),
        );
    }
    document.insert("level".into(), "informational".into());
    harfanglab::sigma_yaml(&Json::Object(document)).unwrap()
}

/// The rule's text, each piece written as a double-quoted scalar.
fn tide_pieces(
    description: &str,
    value: &str,
    condition: &str,
    false_positives: &[&str],
    field: &str,
    name: &str,
) -> String {
    let positives = if false_positives.is_empty() {
        String::new()
    } else {
        let items: Vec<String> = false_positives.iter().map(|s| quoted(s)).collect();
        format!("      false_positives: [{}]\n", items.join(", "))
    };
    let description = if description.is_empty() {
        String::new()
    } else {
        format!("description: {}\n", quoted(description))
    };
    format!(
        "name: T\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: rule::1.0\n  \
         author: Team\n{description}configurations:\n  harfanglab:\n    status: STAGING\n    sigma:\n      \
         logsource:\n        category: process_creation\n        product: windows\n      selections:\n        \
         - name: {}\n          field: {}\n          value: {value}\n      condition: {}\n{positives}",
        quoted(name),
        quoted(field),
        quoted(condition),
    )
}

/// Where a string is written: each place deploy's serialiser has a scalar.
fn places(text: &str) -> Vec<(String, String, String)> {
    let list = Json::Array(vec![text.into()]);
    let list_yaml = format!("[{}]", quoted(text));
    // (place, deployed, analysed)
    vec![
        (
            "value".to_owned(),
            deployed_pieces("", &text.into(), "s", &[], "Image", "s"),
            tide_pieces("", &quoted(text), "s", &[], "Image", "s"),
        ),
        (
            "description".to_owned(),
            deployed_pieces(text, &"x".into(), "s", &[], "Image", "s"),
            tide_pieces(text, &quoted("x"), "s", &[], "Image", "s"),
        ),
        (
            "condition".to_owned(),
            deployed_pieces("", &"x".into(), text, &[], "Image", "s"),
            tide_pieces("", &quoted("x"), text, &[], "Image", "s"),
        ),
        (
            "list items".to_owned(),
            deployed_pieces("", &list, "s", &[text], "Image", "s"),
            tide_pieces("", &list_yaml, "s", &[text], "Image", "s"),
        ),
        (
            "field".to_owned(),
            deployed_pieces("", &"x".into(), "s", &[], text, "s"),
            tide_pieces("", &quoted("x"), "s", &[], text, "s"),
        ),
        (
            "name".to_owned(),
            deployed_pieces("", &"x".into(), "s", &[], "Image", text),
            tide_pieces("", &quoted("x"), "s", &[], "Image", text),
        ),
    ]
}

/// The strings a review compared, and the ones the review's mismatches were found on.
const TRICKY: &[&str] = &[
    "a",
    "",
    " a",
    "a ",
    "a\nb",
    "a\n",
    "a\n\n",
    "\na",
    " a\nb",
    "a\n b",
    "a\tb",
    "a\r\nb",
    "é",
    "a: b",
    "a:",
    "-",
    "- a",
    "-a",
    "? a",
    "?a",
    "#a",
    "a #b",
    "a#b",
    "*a",
    "&a",
    "!a",
    "|a",
    ">a",
    "%a",
    "@a",
    "`a",
    "'a",
    "\"a",
    "[a",
    "]a",
    "{a",
    "}a",
    ",a",
    "a,b",
    "a[b]",
    "a{b}",
    "yes",
    "Yes",
    "y",
    "n",
    "Y",
    "N",
    "NULL",
    "~",
    "1",
    "1.0",
    "1e3",
    "1E3",
    "1_0",
    "0x1",
    "0o7",
    "0b1",
    "1:30",
    "10:61",
    "1:3:5",
    "2024-01-01",
    "2024-1-1",
    "2024-01-01 10:00:00",
    "2024-01-01x",
    ".inf",
    ".NaN",
    "nan",
    "inf",
    "+1",
    "-1",
    "+.5",
    ".5",
    "._5",
    "5.",
    "1.2.3",
    "10.0.0.1",
    "<<",
    "=",
    "--- a",
    "---",
    "...",
    "... a",
    "a\u{85}b",
    "a\u{2028}b",
    "a\u{feff}",
    "\u{feff}a",
    "a\u{7f}",
    "a\u{a0}",
    "\u{a0}a",
    "a\u{1}",
    "C:\\x",
    "\\\\server",
    "a\\b",
    "\"",
    "'",
    "''",
    "a'b",
    "a\"b",
    "a: ",
    "a :b",
    "a\n\nb",
    "a\n  \nb",
    "line1\nline2\n\n\n",
    "a\t",
    "\ta",
    "true\nfalse",
    "x\u{0}y",
    "😀",
    "a\u{2029}",
    "\u{c}",
    "a\u{b}b",
    "a\u{fffe}",
    "a\u{ffff}",
    "0",
    "00",
    "08",
    "09",
    "0_",
    "1__",
    "+",
    ".",
    "-.",
    "1e",
    "1.e5",
    "1.0e+5",
    "1.0e5",
    "0.",
    "+0x1",
    "-0b1",
    "1:0",
    "0:1",
    "01:30",
    "1:30.5",
    "190:20:30.15",
    "2001-12-14t21:59:43.10-05:00",
    "2024-13-45",
    "true ",
    "on",
    "OFF",
    "oN",
    "yES",
    "#",
    "\n",
    "\n\n",
    "\n \n",
    "\n\na",
    "\t\na",
    " \n",
    "a\n\t",
    "a\n\n\n",
    "2024-01-01 abc",
    "2024-01-01 1:2:3",
    "2024-01-01T1:2:3.5 +5",
    "1_000",
    "_1",
    "1_",
    "0x_1",
    "0b1_0",
    "1e_2",
    "a,",
    "a]",
    "a}",
    "a[",
    "a{",
    "a, b",
    "k: [x]",
    "- ",
    "-\t",
    "? ",
    "?",
    ":",
    ": a",
    ":a",
    "a:b",
    "a|b",
    "a>b",
    "a=b",
    "@",
    "`",
    "!",
    "&",
    "*",
    "%",
    ",",
    "[",
    "]",
    "{",
    "}",
    "|",
    ">",
    "\"a\"",
    "'a'",
    "a  b",
    "a\\nb",
];

/// Every string of up to three characters over the characters that decide a scalar's style.
fn generated() -> Vec<String> {
    const ALPHABET: &[char] = &[
        'a', '1', ' ', '\n', '-', '.', ':', '#', ',', '[', '?', '_', '\t', '"',
    ];
    let mut all = vec![String::new()];
    let mut frontier = vec![String::new()];
    for _ in 0..3 {
        let mut next = Vec::new();
        for base in &frontier {
            for c in ALPHABET {
                let mut text = base.clone();
                text.push(*c);
                next.push(text);
            }
        }
        all.extend(next.iter().cloned());
        frontier = next;
    }
    all
}

#[test]
fn every_scalar_is_written_in_the_style_deploy_writes_it() {
    let mut failures = Vec::new();
    for text in TRICKY.iter().map(|s| (*s).to_owned()).chain(generated()) {
        for (place, deployed, tide) in places(&text) {
            let analysed = analysed_or_none(&tide);
            if analysed.as_deref() != Some(deployed.as_str()) {
                failures.push(format!(
                    "{place} {text:?}\n--- deploy\n{deployed}--- analysed\n{}",
                    analysed.unwrap_or_else(|| "<none>\n".to_owned())
                ));
            }
        }
    }
    let shown = failures.len();
    assert!(
        failures.is_empty(),
        "{shown} scalars differ; the first ones:\n{}",
        failures.into_iter().take(6).collect::<Vec<_>>().join("\n")
    );
}

/// The document the editor checks for the rule `text`, if it assembles one.
fn analysed_or_none(text: &str) -> Option<String> {
    extract_injections(text)
        .into_iter()
        .find(|query| query.language == LanguageId::Sigma)
        .map(|query| query.inner.to_string())
}

/// Deploy writes `logsource` as `category`, `product`, then `service`, each when set, whatever
/// order the block writes them in (harfanglab-1.0 1.14, #4205).
#[test]
fn a_service_is_written_after_the_product() {
    let rules = rules();
    let text = |name: &str| &rules.iter().find(|(n, _)| *n == name).unwrap().1;
    for (name, lines) in [
        (
            "a service without a category",
            "logsource:\n    product: windows\n    service: security\ndetection:\n",
        ),
        (
            "a category and a service",
            "logsource:\n    category: process_creation\n    product: windows\n    service: \"a: b\"\ndetection:\n",
        ),
        (
            "minimal",
            "logsource:\n    category: process_creation\n    product: windows\ndetection:\n",
        ),
        // A `null` key is unset: deploy leaves it out.
        (
            "an empty category and a service",
            "logsource:\n    product: windows\n    service: security\ndetection:\n",
        ),
        (
            "a category and a null service",
            "logsource:\n    category: process_creation\n    product: windows\ndetection:\n",
        ),
    ] {
        let content = deployed(text(name));
        assert!(content.contains(lines), "{name}:\n{content}");
    }
}
