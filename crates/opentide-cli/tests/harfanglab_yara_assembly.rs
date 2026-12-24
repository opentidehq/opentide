//! The YARA rule the editor and `validate` check for a decomposed HarfangLab `yara` block is the
//! one deploy sends (harfanglab-1.0, "Decomposed YARA", #4721): `opentide-analysis` assembles it
//! from the block's YAML, with a map back to the file, and `opentide-compile` sends it. Both take
//! its text from one builder (`opentide-schema`'s `harfanglab::document::yara`), but each hands
//! it a rule of its own: the file as read, and the rule after the tenant's modifiers. The two
//! crates cannot depend on each other (one layer), so this test, at the layer above both, holds
//! them equal byte for byte, and holds each to be a rule YARA parses, whatever text the fields
//! hold.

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

const TENANT: &str = r#"{"name":"t","setup":{"url":"https://hl.invalid/","yara_source_id":"y-1"}}"#;
const UUID: &str = "00000000-0000-4000-8005-0000000007e1";

/// The `content` of the YARA file deploy sends for the rule `text`.
fn deployed(text: &str) -> String {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.create_dir("/ws/objects/objectives");
    fs.write("/ws/objects/rules/r0.yaml", text.to_owned());
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index
        .get("rule", UUID)
        .or_else(|| index.get("rule", &UUID.to_uppercase()))
        .unwrap_or_else(|| panic!("the rule is not indexed: {text}"));
    let rule = Rule::new(object.root().unwrap(), None);
    let tenant =
        opentide_compile::config::Tenant::from_json(&serde_json::from_str(TENANT).unwrap())
            .unwrap();
    let writes =
        harfanglab::compile(&cx, &rule, &tenant).unwrap_or_else(|error| panic!("{error}: {text}"));
    assert_eq!(writes.len(), 1);
    writes[0]
        .body
        .get("content")
        .and_then(opentide_core::json::Json::as_str)
        .unwrap()
        .to_owned()
}

/// The rule the editor checks for the rule `text`.
fn analysed(text: &str) -> String {
    let found: Vec<_> = extract_injections(text)
        .into_iter()
        .filter(|query| query.language == LanguageId::Yara)
        .collect();
    assert_eq!(found.len(), 1, "{text}");
    let query = &found[0];
    assert_eq!(query.host_map.len(), query.inner.len(), "{text}");
    query.inner.to_string()
}

/// The two texts are one, and it parses: no field breaks out of its string.
fn agree(name: &str, text: &str) -> String {
    let deployed = deployed(text);
    assert_eq!(analysed(text), deployed, "{name}: {text}");
    let findings = opentide_yara::analyze(&deployed);
    let errors: Vec<_> = findings
        .diagnostics
        .iter()
        .filter(|found| found.code == "yara_parse_error")
        .collect();
    assert!(errors.is_empty(), "{name}: {errors:?}\n{deployed}");
    deployed
}

/// What a rule writes in each place a text comes from.
#[derive(Clone, Debug)]
struct Fields {
    uuid: String,
    name: String,
    author: String,
    created: String,
    description: String,
    references: String,
    tags: String,
    arch: String,
    classification: String,
}

impl Fields {
    fn plain() -> Self {
        Self {
            uuid: UUID.into(),
            name: "HL Rule".into(),
            author: "Team".into(),
            created: "2026-01-01".into(),
            description: "A rule.".into(),
            references: "{1: 'https://example.org/a'}".into(),
            tags: "[loader]".into(),
            arch: "[x86, x64]".into(),
            classification: "trojan".into(),
        }
    }

    fn rule(&self) -> String {
        let Self {
            uuid,
            name,
            author,
            created,
            description,
            references,
            tags,
            arch,
            classification,
        } = self;
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
             created: {created}\n  modified: 2026-01-02\n  tlp: clear\n  author: {author}\n\
             description: {description}\nreferences:\n  public: {references}\n\
             configurations:\n  harfanglab:\n    status: STAGING\n    tags: {tags}\n    yara:\n      \
             imports: [pe]\n      meta:\n        context: [file, memory]\n        os: Windows\n        \
             arch: {arch}\n        classification: {classification}\n      \
             strings: '$a = \"x\"'\n      condition: pe.is_pe and $a\n"
        )
    }
}

/// #4721: the block scalar of the issue, and each field with a quote, a backslash, a line break.
#[test]
fn the_analysed_rule_is_the_deployed_one_and_parses() {
    let with = |change: &dyn Fn(&mut Fields)| {
        let mut fields = Fields::plain();
        change(&mut fields);
        fields.rule()
    };
    let reference = agree(
        "a reference that ends in a line break",
        &with(&|f| {
            f.references = "\n    1: |\n      https://example.org/report\n    2: b".into();
        }),
    );
    assert!(
        reference.contains("\n        references = \"https://example.org/report\\n\\nb\"\n"),
        "{reference}"
    );
    let hostile = r#""a\"b\\c\nd\te\rf\0g""#;
    let list = format!("[{hostile}, z]");
    let quoted = r#"a\"b\\c\nd\tef\x00g"#;
    let tags = agree("tags", &with(&|f| f.tags.clone_from(&list)));
    assert!(
        tags.contains(&format!("\n        tags = \"{quoted};z\"\n")),
        "{tags}"
    );
    let arch = agree("arch", &with(&|f| f.arch.clone_from(&list)));
    assert!(
        arch.contains(&format!("\n        arch = \"{quoted},z\"\n")),
        "{arch}"
    );
    let date = agree("created", &with(&|f| f.created = hostile.into()));
    assert!(
        date.contains(&format!("\n        date = \"{quoted}\"\n")),
        "{date}"
    );
    for (name, text) in [
        ("plain", with(&|_| {})),
        (
            "references",
            with(&|f| f.references = format!("{{a: {hostile}, b: ''}}")),
        ),
        ("author", with(&|f| f.author = hostile.into())),
        ("description", with(&|f| f.description = hostile.into())),
        (
            "classification",
            with(&|f| f.classification = hostile.into()),
        ),
        (
            "a reference that is no text",
            with(&|f| f.references = "{1: 42, 2: null, 3: true, 4: [a]}".into()),
        ),
        (
            "an aliased reference",
            with(&|f| f.references = "{1: &r 'a\"b', 2: *r}".into()),
        ),
        ("no reference", with(&|f| f.references = "{}".into())),
        (
            "kept line breaks",
            with(&|f| {
                f.references = "\n    1: |+\n      é\n\n\n    2: >\n      a\n      b\n".into();
            }),
        ),
        (
            "a datetime",
            with(&|f| f.created = "2026-01-01T10:00:00Z".into()),
        ),
        ("an empty date", with(&|f| f.created = "''".into())),
        (
            "a uuid in capitals",
            with(&|f| f.uuid = UUID.to_uppercase()),
        ),
        (
            "CRLF",
            with(&|f| f.references = "\n    1: |\n      a\n      b".into()).replace('\n', "\r\n"),
        ),
    ] {
        agree(name, &text);
    }
}

/// Texts of what a YARA string cannot hold raw, among plain ones, quoted as YAML.
fn text() -> impl Strategy<Value = String> {
    proptest::collection::vec(
        prop_oneof![
            Just('"'),
            Just('\\'),
            Just('\n'),
            Just('\r'),
            Just('\t'),
            Just('\u{1b}'),
            Just('é'),
            Just('😀'),
            Just('a'),
            Just(' '),
            Just('/'),
            Just('{'),
            Just('}'),
        ],
        1..8,
    )
    .prop_map(|chars| serde_json::to_string(&chars.into_iter().collect::<String>()).unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, ..ProptestConfig::default() })]

    /// Any text in any field: one document, which parses.
    #[test]
    fn any_text_deploys_a_rule_that_parses(
        (author, created, description, reference) in (text(), text(), text(), text()),
        (second, tag, arch, classification) in (text(), text(), text(), text()),
    ) {
        let fields = Fields {
            author,
            created,
            description,
            references: format!("{{1: {reference}, 2: {second}}}"),
            tags: format!("[{tag}, b]"),
            arch: format!("[{arch}, x64]"),
            classification,
            ..Fields::plain()
        };
        agree("generated", &fields.rule());
    }
}

// Each field written each way YAML writes a scalar: whatever deploy sends is what is checked.

/// A rule with a mark at every field the rule's text is built from.
const TEMPLATE: &str = "name: @name@
metadata:
  uuid: @uuid@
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
    confidence: @confidence@
    tags:
      - @tag@
    yara:
      imports:
        - @import@
      meta:
        os: @os@
        context: [file]
        classification: @classification@
        score: @score@
      strings: @strings@
      condition: @condition@
";

const DEFAULTS: &[(&str, &str)] = &[
    ("name", "HL Rule"),
    ("uuid", UUID),
    ("created", "2026-01-01"),
    ("author", "Team"),
    ("desc", "A rule."),
    ("ref", "https://e.example/a"),
    ("severity", "High"),
    ("confidence", "Strong"),
    ("tag", "attack.execution"),
    ("import", "pe"),
    ("os", "Windows"),
    ("classification", "Windows.Trojan.X"),
    ("score", "75"),
    ("strings", "$a = \"x\""),
    ("condition", "any of them"),
];

/// The content deploy sends for `text`, or `None` when it refuses or does not index it.
fn sent(text: &str) -> Option<String> {
    opentide_core::node::load(text).ok()?;
    std::panic::catch_unwind(|| deployed(text)).ok()
}

#[test]
fn every_way_of_writing_each_field_is_analysed_as_deploy_sends_it() {
    let (mut compared, mut failures) = (0, Vec::new());
    for (field, _) in DEFAULTS {
        for (name, text) in harfanglab_styles::written(TEMPLATE, field, DEFAULTS) {
            let Some(deployed) = sent(&text) else {
                continue;
            };
            compared += 1;
            let analysed = analysed(&text);
            if analysed != deployed {
                failures.push(format!("{name}:\n{deployed}\n--- analysed\n{analysed}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(compared > 500, "{compared}");
}

// What deploy writes and the analysis used to write otherwise (#4757), each by name.

/// The template's rule with `changes` for its defaults.
fn with(changes: &[(&str, &str)]) -> String {
    let mut text = TEMPLATE.to_owned();
    for (field, value) in changes.iter().chain(DEFAULTS) {
        text = text.replace(&format!("@{field}@"), value);
    }
    text
}

/// The analysed rule, which is the deployed one.
fn same(text: &str) -> String {
    let deployed = deployed(text);
    assert_eq!(analysed(text), deployed, "{text}");
    deployed
}

#[test]
fn the_analysed_rule_name_is_the_one_deploy_writes() {
    for (name, written) in [
        ("Détection", "d_tection_00000000"),
        ("''", "rule_00000000"),
        ("rule", "rule_00000000"),
        ("|\n  Loader\n", "loader_"),
        ("5", "rule_00000000"),
        ("Loader 😀", "loader__00000000"),
    ] {
        // A name that is no string has no text: deploy writes an empty name's rule.
        let rule = same(&with(&[("name", name)]));
        assert!(
            rule.contains(&format!("\nrule {written}")),
            "{name}: {rule}"
        );
    }
}

#[test]
fn a_block_scalar_confidence_is_moderate_in_both() {
    let rule = same(&with(&[("confidence", "|\n      Strong\n")]));
    assert!(rule.contains("confidence = \"moderate\""), "{rule}");
}

#[test]
fn an_empty_or_null_condition_is_an_empty_body_in_both() {
    for condition in ["''", "~", ""] {
        let rule = same(&with(&[("condition", condition)]));
        assert!(
            rule.ends_with("    condition:\n        \n}"),
            "{condition:?}: {rule}"
        );
    }
}

/// A block with no `condition`, no key at all, or a `signature` of `null` is still the rule
/// deploy assembles.
#[test]
fn a_block_deploy_assembles_is_analysed_whatever_it_leaves_out() {
    let base = with(&[]);
    let (head, _) = base.split_once("    yara:\n").unwrap();
    for block in [
        "    yara: {}\n",
        "    yara:\n      signature: ~\n",
        "    yara:\n      signature:\n      condition: any of them\n",
        "    yara:\n      strings: '$a = \"x\"'\n",
    ] {
        same(&format!("{head}{block}"));
    }
}
