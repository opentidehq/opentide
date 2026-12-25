//! The Sigma document the editor and `validate` check for a HarfangLab `sigma` block is the one
//! deploy sends (harfanglab-1.0, "The assembled document", #1561): `opentide-analysis` assembles
//! it from the block's YAML, with a map back to the file, and `opentide-compile` sends it. Both
//! take its text from one builder (`opentide-schema`'s `harfanglab::document::sigma`), but each
//! hands it a rule of its own: the file as read, and the rule after the tenant's modifiers. This
//! test, at the layer above both, holds the two equal for each rule, but `status`, which deploy
//! writes as HarfangLab's own word (`testing`) and the analysed document leaves out (it is not a
//! Sigma `status`). It also holds the builder's text to the YAML serialiser it follows
//! (`serde-saphyr`), for each scalar and for whole documents.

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
use proptest::prelude::*;

mod harfanglab_styles;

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

/// A Sigma rule as the YAML serialiser writes it: four-space indents, lists indented under
/// their key, a multi-line string as a `|` block, one line per scalar. The document's text is
/// held to it.
fn sigma_yaml(rule: &Json) -> String {
    let options = serde_saphyr::ser_options! {
        indent_step: 4,
        compact_list_indent: false,
        folded_wrap_chars: usize::MAX,
        min_fold_chars: usize::MAX,
    };
    serde_saphyr::to_string_with_options(rule, options).unwrap()
}

/// What deploy writes for a rule whose pieces are the given ones, without `status`, as the
/// serialiser writes the document.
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
    sigma_yaml(&Json::Object(document))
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

/// How many tests share the scalars: together they are too slow for a pull request (#5329).
const PARTS: usize = 4;

#[test]
fn every_scalar_is_written_in_the_style_deploy_writes_it_part_0() {
    scalars_are_written_in_the_style_deploy_writes_them(0);
}

#[test]
fn every_scalar_is_written_in_the_style_deploy_writes_it_part_1() {
    scalars_are_written_in_the_style_deploy_writes_them(1);
}

#[test]
fn every_scalar_is_written_in_the_style_deploy_writes_it_part_2() {
    scalars_are_written_in_the_style_deploy_writes_them(2);
}

#[test]
fn every_scalar_is_written_in_the_style_deploy_writes_it_part_3() {
    scalars_are_written_in_the_style_deploy_writes_them(PARTS - 1);
}

fn scalars_are_written_in_the_style_deploy_writes_them(part: usize) {
    let mut failures = Vec::new();
    let texts = TRICKY.iter().map(|s| (*s).to_owned()).chain(generated());
    for text in texts.skip(part).step_by(PARTS) {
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

// Each field written each way YAML writes a scalar: whatever deploy sends is what is checked.

/// A rule with a mark at every field the document is built from.
const TEMPLATE: &str = "name: @name@
metadata:
  uuid: 00000000-0000-4000-8005-0000000007e1
  schema: rule::1.0
  version: 1
  created: @created@
  modified: 2026-01-02
  tlp: clear
  author: @author@
description: @desc@
references:
  public:
    1: @ref@
response:
  alert_severity: @severity@
configurations:
  harfanglab:
    status: STAGING
    tags:
      - @tag@
    sigma:
      logsource:
        category: @category@
        product: windows
      selections:
        - name: @selection@
          field: @field@
          value: @value@
        - name: t
          field: Image
          value:
            - @item@
      condition: @condition@
";

const DEFAULTS: &[(&str, &str)] = &[
    ("name", "HL Rule"),
    ("created", "2026-01-01"),
    ("author", "Team"),
    ("desc", "A rule."),
    ("ref", "https://e.example/a"),
    ("severity", "High"),
    ("tag", "attack.execution"),
    ("category", "process_creation"),
    ("selection", "s"),
    ("field", "Image"),
    ("value", "x.exe"),
    ("item", "y.exe"),
    ("condition", "any of them"),
];

/// The deployed content of `text`, or `None` when deploy refuses it.
fn sent(text: &str) -> Option<String> {
    compile_error(text).is_empty().then(|| deployed(text))
}

#[test]
fn every_way_of_writing_each_field_is_analysed_as_deploy_sends_it() {
    let (mut compared, mut failures) = (0, Vec::new());
    for (field, _) in DEFAULTS {
        for (name, text) in harfanglab_styles::written(TEMPLATE, field, DEFAULTS) {
            // A file that does not load, or a rule deploy refuses, has nothing to compare.
            if opentide_core::node::load(&text).is_err() {
                continue;
            }
            let Some(deployed) = sent(&text) else {
                continue;
            };
            compared += 1;
            let analysed = analysed_or_none(&text);
            let deployed = without_status(&deployed);
            if analysed.as_deref().map(str::trim_end) != Some(deployed.trim_end()) {
                failures.push(format!("{name}:\n{deployed}\n--- analysed\n{analysed:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(compared > 450, "{compared}");
}

// What deploy writes and the analysis used to leave out (#4757), each by name.

/// A rule with the metadata dates, references and log source given.
fn with(created: &str, references: &str, logsource: &str) -> String {
    format!(
        "name: HL Rule\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: \
         rule::1.0\n  version: 1\n  created: {created}\n  modified: {created}\n  tlp: clear\n\
         references:\n  public: {references}\nconfigurations:\n  harfanglab:\n    status: \
         STAGING\n    sigma:\n      logsource:\n{logsource}      selections:\n        - name: s\n  \
         \x20       field: Image\n          value: x\n      condition: s\n"
    )
}

const LOGSOURCE: &str = "        category: c\n        product: windows\n";

/// The analysed document, which is the deployed one.
fn same(text: &str) -> String {
    let deployed = without_status(&deployed(text));
    let analysed = analysed(text);
    assert_eq!(analysed.trim_end(), deployed.trim_end(), "{text}");
    analysed
}

#[test]
fn a_date_that_is_no_string_is_analysed_as_deploy_writes_it() {
    for (created, written) in [
        ("2026", "\"2026\""),
        ("1.50", "\"1.5\""),
        ("0x1F", "\"31\""),
        ("True", "\"true\""),
    ] {
        let document = same(&with(created, "{1: a}", LOGSOURCE));
        let lines = format!("date: {written}\nmodified: {written}\n");
        assert!(document.contains(&lines), "{created}:\n{document}");
    }
}

#[test]
fn a_reference_that_is_no_string_is_analysed_as_deploy_writes_it() {
    let document = same(&with(
        "2026-01-01",
        "{1: '', 2: null, 3: 7, 4: true, 5: a}",
        LOGSOURCE,
    ));
    assert!(
        document.contains(
            "references:\n    - \"\"\n    - \"null\"\n    - \"7\"\n    - \"true\"\n    - a\n"
        ),
        "{document}"
    );
}

#[test]
fn a_log_source_with_neither_category_nor_service_is_analysed_as_deploy_sends_it() {
    for category in ["", "        category:\n", "        category: ~\n"] {
        let document = same(&with(
            "2026-01-01",
            "{1: a}",
            &format!("{category}        product: windows\n"),
        ));
        assert!(
            document.contains("logsource:\n    product: windows\ndetection:\n"),
            "{document}"
        );
    }
    let document = same(&with(
        "2026-01-01",
        "{1: a}",
        "        category: ''\n        product: windows\n",
    ));
    assert!(document.contains("    category: \"\"\n"), "{document}");
}

// Whole documents against the serialiser: any texts, values and groups.

/// A selection's value, as the block writes it and as the document holds it.
#[derive(Clone, Debug)]
enum Value {
    Text(String),
    Int(i64),
    Float(f64),
    Bool(bool),
    Null,
    List(Vec<Value>),
}

impl Value {
    /// The value as the block writes it.
    fn block(&self) -> String {
        match self {
            Self::Text(text) => quoted(text),
            Self::Int(number) => number.to_string(),
            Self::Float(number) => format!("{number:?}"),
            Self::Bool(flag) => flag.to_string(),
            Self::Null => "~".into(),
            Self::List(items) => {
                let items: Vec<String> = items.iter().map(Self::block).collect();
                format!("[{}]", items.join(", "))
            }
        }
    }

    /// The value as the document holds it.
    fn document(&self) -> Json {
        match self {
            Self::Text(text) => text.as_str().into(),
            Self::Int(number) => Json::Int(*number),
            Self::Float(number) => Json::Float(*number),
            Self::Bool(flag) => Json::Bool(*flag),
            Self::Null => Json::Null,
            Self::List(items) => Json::Array(items.iter().map(Self::document).collect()),
        }
    }
}

fn text() -> impl Strategy<Value = String> {
    const ALPHABET: &[char] = &[
        'a',
        'e',
        'é',
        '1',
        '0',
        ' ',
        '\n',
        '-',
        '.',
        ':',
        '#',
        ',',
        '[',
        '{',
        '?',
        '_',
        '\t',
        '"',
        '\'',
        '\\',
        '|',
        '>',
        '*',
        '&',
        '\r',
        '\u{85}',
        '\u{1f600}',
    ];
    proptest::collection::vec(proptest::sample::select(ALPHABET), 0..7)
        .prop_map(|chars| chars.into_iter().collect())
}

fn value() -> impl Strategy<Value = Value> {
    let item = prop_oneof![
        text().prop_map(Value::Text),
        any::<i64>().prop_map(Value::Int),
        any::<f64>()
            .prop_filter("finite", |n| n.is_finite())
            .prop_map(Value::Float),
        Just(Value::Null),
    ];
    prop_oneof![
        item.clone(),
        any::<bool>().prop_map(Value::Bool),
        proptest::collection::vec(item, 0..3).prop_map(Value::List),
    ]
}

/// One selection: its name's number, its group when its name has groups, its field, its
/// modifiers and its value.
type Selection = (usize, usize, String, Vec<String>, Value);

/// The `detection` map of `selections` (harfanglab-1.0 1.14): the entries of one name are one
/// map, or, for a name with groups, one map per group, in the order each first appears.
fn detection(names: &[(String, bool)], selections: &[Selection]) -> Object {
    let mut detection = Object::new();
    for (index, ..) in selections {
        let (name, grouped) = &names[*index];
        let map = |group: Option<usize>| {
            let mut map = Object::new();
            for (of, its, field, modifiers, value) in selections {
                if of == index && group.is_none_or(|group| group == *its) {
                    let mut key = vec![field.as_str()];
                    key.extend(modifiers.iter().map(String::as_str));
                    map.insert(key.join("|"), value.document());
                }
            }
            Json::Object(map)
        };
        let value = if *grouped {
            let mut groups = Vec::new();
            for (of, group, ..) in selections {
                if of == index && !groups.contains(group) {
                    groups.push(*group);
                }
            }
            Json::Array(groups.into_iter().map(|group| map(Some(group))).collect())
        } else {
            map(None)
        };
        detection.insert(name.clone(), value);
    }
    detection
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 192, ..ProptestConfig::default() })]

    #[test]
    fn a_whole_document_is_the_one_the_serialiser_writes(
        title in text(),
        description in text(),
        author in text(),
        references in proptest::collection::vec(text(), 0..3),
        tags in proptest::collection::vec(text(), 0..3),
        positives in proptest::collection::vec(text(), 0..3),
        condition in text(),
        product in text(),
        names in proptest::collection::vec((text(), any::<bool>()), 3),
        selections in proptest::collection::vec(
            (0..3_usize, 0..2_usize, text(), proptest::collection::vec(text(), 0..3), value()),
            0..5,
        ),
    ) {
        // Three names, apart, and none the condition's key; no key twice in one map.
        let distinct: std::collections::BTreeSet<&str> =
            names.iter().map(|(name, _)| name.as_str()).collect();
        prop_assume!(distinct.len() == names.len() && !distinct.contains("condition"));
        let mut keys = std::collections::BTreeSet::new();
        for (name, group, field, modifiers, _) in &selections {
            let group = names[*name].1.then_some(*group);
            let mut key = vec![field.clone()];
            key.extend(modifiers.clone());
            prop_assume!(keys.insert((*name, group, key.join("|"))));
        }
        let list = |items: &[String]| {
            let items: Vec<String> = items.iter().map(|item| quoted(item)).collect();
            format!("[{}]", items.join(", "))
        };
        let public: Vec<String> = references
            .iter()
            .enumerate()
            .map(|(index, text)| format!("{}: {}", index + 1, quoted(text)))
            .collect();
        let mut block = String::new();
        for (name, group, field, modifiers, value) in &selections {
            block.push_str(&format!(
                "        - name: {}\n          field: {}\n          modifiers: {}\n          value: {}\n",
                quoted(&names[*name].0),
                quoted(field),
                list(modifiers),
                value.block(),
            ));
            if names[*name].1 {
                block.push_str(&format!("          group: g{group}\n"));
            }
        }
        let selections_key = if selections.is_empty() { " []" } else { "" };
        let rule = format!(
            "name: {}\nmetadata:\n  uuid: 00000000-0000-4000-8005-0000000007e1\n  schema: \
             rule::1.0\n  author: {}\ndescription: {}\nreferences:\n  public: {{{}}}\n\
             configurations:\n  harfanglab:\n    status: STAGING\n    tags: {}\n    sigma:\n      \
             logsource:\n        product: {}\n      selections:{selections_key}\n{block}      \
             condition: {}\n      false_positives: {}\n",
            quoted(&title),
            quoted(&author),
            quoted(&description),
            public.join(", "),
            list(&tags),
            quoted(&product),
            quoted(&condition),
            list(&positives),
        );

        let strings = |items: &[String]| {
            Json::Array(items.iter().map(|item| item.as_str().into()).collect())
        };
        let mut document = Object::new();
        document.insert("title".into(), title.as_str().into());
        document.insert("id".into(), "00000000-0000-4000-8005-0000000007e1".into());
        if !description.is_empty() {
            document.insert("description".into(), description.as_str().into());
        }
        if !references.is_empty() {
            document.insert("references".into(), strings(&references));
        }
        if !author.is_empty() {
            document.insert("author".into(), author.as_str().into());
        }
        if !tags.is_empty() {
            document.insert("tags".into(), strings(&tags));
        }
        let mut source = Object::new();
        source.insert("product".into(), product.as_str().into());
        document.insert("logsource".into(), Json::Object(source));
        let mut found = detection(&names, &selections);
        found.insert("condition".into(), condition.as_str().into());
        document.insert("detection".into(), Json::Object(found));
        if !positives.is_empty() {
            document.insert("falsepositives".into(), strings(&positives));
        }
        document.insert("level".into(), "informational".into());

        prop_assert_eq!(analysed(&rule), sigma_yaml(&Json::Object(document)), "{}", rule);
    }
}
