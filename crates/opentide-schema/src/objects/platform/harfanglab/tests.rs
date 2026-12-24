//! The model checks of HarfangLab's blocks: the Sigma block's shape (its `condition` is the Sigma
//! engine's, #1561) and the YARA form's.

use garde::Validate;

use super::HarfangLabSigma;
use crate::FromNode;
use crate::from_node::Context;
use crate::pins::Pins;

fn sigma_block(selections: &str, condition: &str) -> String {
    format!(
        "logsource:\n  category: process_creation\n  product: windows\nselections:\n{selections}\
         condition: {condition}\n"
    )
}

/// The conversion's errors on a `sigma` block: `(kind, path)`.
fn conversion_errors(
    yaml: &str,
) -> (
    Option<HarfangLabSigma>,
    Vec<(crate::error::ErrorKind, Vec<crate::error::PathSegment>)>,
) {
    let document = crate::node::load(yaml).unwrap();
    let mut cx = Context::new();
    let built = HarfangLabSigma::from_node(document.root_node().unwrap(), &mut cx);
    let errors = cx
        .into_errors()
        .into_iter()
        .map(|error| (error.kind, error.path))
        .collect();
    (built, errors)
}

const TWO: &str = "  - name: selection\n    field: Image\n    value: cmd.exe\n    modifiers: [endswith]\n  - name: filter\n    field: ParentImage\n    value: explorer.exe\n";

#[test]
fn a_yara_os_names_each_system_its_values_join_in_the_order_written() {
    use super::HarfangLabYaraOs as Os;
    assert_eq!(
        Os::One("Windows,Linux".to_owned()).names(),
        ["Windows", "Linux"]
    );
    let several = Os::Several(vec!["MacOS".to_owned(), "Windows,Linux".to_owned()]);
    assert_eq!(several.names(), ["MacOS", "Windows", "Linux"]);
}

/// The block's `condition` is text to the model: one that names an undefined selection, a
/// modifier no list has and an aggregation all convert clean, in the conversion and in garde.
/// The Sigma engine reports them (`sigma_unknown_identifier`, `sigma_unknown_modifier`,
/// `sigma_aggregation`), on the document the block assembles into (#1561); the model's
/// `harfanglab_sigma_condition` and `harfanglab_sigma_modifier` checks are retired.
#[test]
fn the_condition_and_modifiers_are_the_engines_to_check() {
    for condition in [
        "selection and not filtr",
        "selection and not (filtr or 1 of other_*)",
        "selection | count() by User > 5",
        "1 of selection_*",
        "all of them",
    ] {
        let yaml = sigma_block(TWO, condition);
        let (built, errors) = conversion_errors(&yaml);
        assert!(errors.is_empty(), "{condition}: {errors:?}");
        let built = built.unwrap();
        assert!(built.validate_with(&Pins::default()).is_ok(), "{condition}");
        assert_eq!(built.condition, condition);
    }
    let misspelt = "  - name: a\n    field: Image\n    value: x\n    modifiers: [contians]\n";
    let (built, errors) = conversion_errors(&sigma_block(misspelt, "a"));
    assert!(errors.is_empty(), "{errors:?}");
    assert!(built.is_some());
}

/// A block with `yara`, built in memory.
fn yara_config(yara: &serde_json::Value) -> super::HarfangLabConfig {
    serde_json::from_value(serde_json::json!({
        "enabled": true,
        "schema": "platform::harfanglab::1.0",
        "status": "STAGING",
        "maturity": "stable",
        "confidence": "high",
        "action": "alert",
        "yara": yara,
    }))
    .unwrap()
}

/// #1614: garde runs the named check on a block built in memory, and the
/// decomposed form's rule-name finding names the code and the rule.
#[test]
fn garde_and_the_rule_name_check_hold_a_block_built_in_memory() {
    let both = yara_config(&serde_json::json!({
        "signature": "rule a { condition: true }",
        "strings": "$a = \"x\"",
    }));
    let report = both.validate_with(&Pins::default()).unwrap_err();
    assert!(
        report.to_string().contains(super::yara::codes::YARA_FORM),
        "{report}"
    );
    let decomposed = yara_config(&serde_json::json!({
        "strings": "$a = \"x\"",
        "condition": "$a",
    }));
    assert!(decomposed.validate_with(&Pins::default()).is_ok());
    let found = super::rule_name("Condition", UUID, Some(&decomposed)).unwrap();
    assert!(
        found.starts_with(
            "DetectionRule validation failed with code(s): harfanglab_yara_rule_name (rule \
             \"Condition\": "
        ),
        "{found}"
    );
    assert_eq!(super::rule_name("Loader", UUID, Some(&decomposed)), None);
    assert_eq!(super::rule_name("Condition", UUID, Some(&both)), None);
    assert_eq!(super::rule_name("Condition", UUID, None), None);
}

/// #4220: a selection's `value` takes `null` (a field that is empty or absent, however YAML
/// spells it) and a list of strings, numbers and `null`; a boolean, a list or a mapping inside a
/// list is refused.
#[test]
fn a_selection_value_takes_null_and_lists_of_numbers_and_null() {
    use super::{Null, SelectionItem, SelectionValue};
    let value_of = |value: &str| {
        let selection = format!("  - name: s\n    field: EventID\n    value: {value}\n");
        let (built, errors) = conversion_errors(&sigma_block(&selection, "s"));
        (built.map(|block| block.selections[0].value.clone()), errors)
    };
    for spelling in ["null", "~", "Null", ""] {
        let (value, errors) = value_of(spelling);
        assert!(errors.is_empty(), "{spelling:?}: {errors:?}");
        assert_eq!(value, Some(SelectionValue::Null(Null)), "{spelling:?}");
    }
    let (value, errors) = value_of("[4624, x, '7', 1.5, null, -3]");
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        value,
        Some(SelectionValue::List(vec![
            SelectionItem::Int(4624),
            SelectionItem::Text("x".into()),
            SelectionItem::Text("7".into()),
            SelectionItem::Float(1.5),
            SelectionItem::Null(Null),
            SelectionItem::Int(-3),
        ]))
    );
    // The scalars stay what they were.
    assert_eq!(value_of("3").0, Some(SelectionValue::Int(3)));
    assert_eq!(value_of("2.5").0, Some(SelectionValue::Float(2.5)));
    assert_eq!(value_of("true").0, Some(SelectionValue::Bool(true)));
    assert_eq!(value_of("x").0, Some(SelectionValue::Text("x".into())));
    for refused in ["[true]", "[[a]]", "[{a: b}]", "{a: b}"] {
        let (value, errors) = value_of(refused);
        assert_eq!(value, None, "{refused}");
        assert!(!errors.is_empty(), "{refused}");
    }
    // serde reads and writes the same values (a block built in memory, the SDK's dump).
    let json = serde_json::json!(["a", 1, 1.5, null]);
    let read: SelectionValue = serde_json::from_value(json.clone()).unwrap();
    assert_eq!(serde_json::to_value(&read).unwrap(), json);
    let null: SelectionValue = serde_json::from_value(serde_json::Value::Null).unwrap();
    assert_eq!(null, SelectionValue::Null(Null));
    assert_eq!(
        serde_json::to_value(&null).unwrap(),
        serde_json::Value::Null
    );
    assert!(serde_json::from_value::<Null>(serde_json::json!(0)).is_err());
    assert!(serde_json::from_value::<SelectionValue>(serde_json::json!([true])).is_err());
}

/// The JSON Schema of a selection's value names `null` and the list's item types.
#[test]
fn the_selection_values_schema_names_null_and_the_list_items() {
    let schema = schemars::schema_for!(super::SelectionValue);
    let text = serde_json::to_string(&schema).unwrap();
    assert!(text.contains(r#"{"type":"null"}"#), "{text}");
    let item = serde_json::to_string(&schemars::schema_for!(super::SelectionItem)).unwrap();
    for ty in ["string", "integer", "number", "null"] {
        assert!(item.contains(&format!(r#""type":"{ty}""#)), "{ty}: {item}");
    }
}

/// `group` (harfanglab-1.0 1.14, #4204): the entries of one name either all carry a group or
/// none does (`harfanglab_sigma_group_mixed`, once per name, at the first entry that differs
/// from the name's first), and a group is not empty (`harfanglab_sigma_empty`), each at the
/// entry's `group`, or at the entry when it has none. The conversion and garde agree.
#[test]
fn a_selection_group_is_on_every_entry_of_its_name_or_none() {
    use crate::error::{ErrorKind, PathSegment};
    let codes = |selections: &str| {
        let (built, errors) = conversion_errors(&sigma_block(selections, "s"));
        let errors: Vec<(&'static str, Vec<PathSegment>)> = errors
            .into_iter()
            .map(|(kind, path)| match kind {
                ErrorKind::Constraint(code) => (code, path),
                other => panic!("{other:?}"),
            })
            .collect();
        (built, errors)
    };
    let at = |index: usize, group: bool| {
        let mut path = vec![
            PathSegment::Key("selections".into()),
            PathSegment::Index(index),
        ];
        if group {
            path.push(PathSegment::Key("group".into()));
        }
        path
    };
    let grouped = "  - name: s\n    group: a\n    field: Image\n    value: x\n  - name: s\n    group: b\n    field: Image\n    value: y\n  - name: t\n    field: User\n    value: z\n";
    let (built, errors) = codes(grouped);
    assert_eq!(errors, []);
    let built = built.unwrap();
    assert_eq!(built.selections[0].group.as_deref(), Some("a"));
    assert_eq!(built.selections[2].group, None);
    assert!(built.validate_with(&Pins::default()).is_ok());

    // Mixed: reported once for `s`, at its second entry's group, and for `t`, at its second
    // entry, which has no group.
    let mixed = "  - name: s\n    field: Image\n    value: x\n  - name: s\n    group: b\n    field: Image\n    value: y\n  - name: s\n    group: c\n    field: User\n    value: z\n  - name: t\n    group: a\n    field: Image\n    value: x\n  - name: t\n    field: User\n    value: y\n";
    let (built, errors) = codes(mixed);
    assert_eq!(built, None);
    assert_eq!(
        errors,
        [
            ("harfanglab_sigma_group_mixed", at(1, true)),
            ("harfanglab_sigma_group_mixed", at(4, false)),
        ]
    );
    for empty in ["''", "'  '"] {
        let selection =
            format!("  - name: s\n    group: {empty}\n    field: Image\n    value: x\n");
        let (built, errors) = codes(&selection);
        assert_eq!(built, None, "{empty}");
        assert_eq!(errors, [("harfanglab_sigma_empty", at(0, true))], "{empty}");
    }

    // garde holds a block built in memory to the same rule.
    let mut block = built_from(grouped);
    assert!(block.validate_with(&Pins::default()).is_ok());
    block.selections[2].name = "s".into();
    let refused = block
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(
        refused.contains("harfanglab_sigma_group_mixed"),
        "{refused}"
    );
    let mut block = built_from(grouped);
    block.selections[1].group = Some(String::new());
    let refused = block
        .validate_with(&Pins::default())
        .unwrap_err()
        .to_string();
    assert!(refused.contains("harfanglab_sigma_empty"), "{refused}");
}

fn built_from(selections: &str) -> HarfangLabSigma {
    conversion_errors(&sigma_block(selections, "s")).0.unwrap()
}

/// [`super::group_issues`] reports each empty group, and a name's mismatch once, in entry order.
#[test]
fn group_issues_are_in_entry_order_and_once_per_name() {
    let entry = |name: &str, group: Option<&str>| super::HarfangLabSigmaSelection {
        name: name.into(),
        field: "Image".into(),
        value: super::SelectionValue::Text("x".into()),
        modifiers: None,
        group: group.map(Into::into),
    };
    let issues: Vec<(usize, &str)> = super::group_issues(&[
        entry("a", Some("1")),
        entry("b", None),
        entry("a", None),
        entry("a", None),
        entry("b", Some("")),
        entry("c", Some("")),
    ])
    .into_iter()
    .map(|issue| (issue.index, issue.code))
    .collect();
    assert_eq!(
        issues,
        [
            (2, "harfanglab_sigma_group_mixed"),
            (4, "harfanglab_sigma_empty"),
            (4, "harfanglab_sigma_group_mixed"),
            (5, "harfanglab_sigma_empty"),
        ]
    );
    assert_eq!(
        super::group_issues(&[entry("a", None), entry("a", None)]),
        []
    );
    assert_eq!(super::group_issues(&[]), []);
}

/// The messages the conversion reports on a `sigma` block whose `logsource` is `logsource`.
fn logsource_messages(logsource: &str) -> (Option<HarfangLabSigma>, Vec<String>) {
    let yaml = format!(
        "logsource:\n{logsource}selections:\n  - name: s\n    field: EventID\n    value: 4625\ncondition: s\n"
    );
    let document = crate::node::load(&yaml).unwrap();
    let mut cx = Context::new();
    let built = HarfangLabSigma::from_node(document.root_node().unwrap(), &mut cx);
    (
        built,
        cx.into_errors()
            .into_iter()
            .map(|error| error.message)
            .collect(),
    )
}

/// A log source names a `category`, a `service`, or both (harfanglab-1.0 1.13, #4205), and
/// the model keeps each as written; neither, or an empty `service`, is refused in the conversion
/// and in garde alike, the empty one with `harfanglab_sigma_empty`.
#[test]
fn a_logsource_takes_a_service_with_or_without_a_category() {
    for (logsource, category, service) in [
        (
            "  product: windows\n  service: security\n",
            None,
            Some("security"),
        ),
        (
            "  category: process_creation\n  product: windows\n  service: sysmon\n",
            Some("process_creation"),
            Some("sysmon"),
        ),
        (
            "  category: process_creation\n  product: windows\n",
            Some("process_creation"),
            None,
        ),
        // A `null` key (empty, `~`, `null`) is unset, as one left out is.
        (
            "  category:\n  product: windows\n  service: security\n",
            None,
            Some("security"),
        ),
        (
            "  category: ~\n  product: windows\n  service: security\n",
            None,
            Some("security"),
        ),
        (
            "  category: process_creation\n  product: windows\n  service: null\n",
            Some("process_creation"),
            None,
        ),
    ] {
        let (built, errors) = logsource_messages(logsource);
        assert!(errors.is_empty(), "{logsource}: {errors:?}");
        let built = built.unwrap();
        assert_eq!(built.logsource.category.as_deref(), category, "{logsource}");
        assert_eq!(built.logsource.service.as_deref(), service, "{logsource}");
        assert_eq!(built.logsource.product, "windows");
        assert!(built.validate_with(&Pins::default()).is_ok(), "{logsource}");
        assert!(
            built.logsource.validate_with(&Pins::default()).is_ok(),
            "{logsource}"
        );
        assert_eq!(super::logsource_problem(&built.logsource), None);
    }
    let neither = "a Sigma logsource sets category, service, or both";
    let empty = "HarfangLabSigmaLogSource validation failed with code(s): harfanglab_sigma_empty \
                 (logsource.service is empty: name the Windows event log, or remove the key)";
    for (logsource, message) in [
        ("  product: windows\n", neither),
        ("  product: windows\n  service: ''\n", empty),
        (
            "  category: process_creation\n  product: windows\n  service: \"\"\n",
            empty,
        ),
    ] {
        let (built, errors) = logsource_messages(logsource);
        assert!(built.is_none(), "{logsource}");
        assert_eq!(errors, [message], "{logsource}");
    }
    // garde holds a log source built in memory to the same rule.
    let source = |category: Option<&str>, service: Option<&str>| super::HarfangLabSigmaLogSource {
        category: category.map(str::to_owned),
        product: "windows".to_owned(),
        service: service.map(str::to_owned),
    };
    let garde = |value: &super::HarfangLabSigmaLogSource| {
        value
            .validate_with(&Pins::default())
            .map_err(|report| report.to_string())
    };
    assert!(garde(&source(None, Some("system"))).is_ok());
    assert!(garde(&source(Some("process_creation"), None)).is_ok());
    assert!(garde(&source(None, None)).unwrap_err().contains(neither));
    assert!(
        garde(&source(None, Some("")))
            .unwrap_err()
            .contains(super::SIGMA_EMPTY)
    );
    assert!(
        garde(&source(Some("c"), Some("")))
            .unwrap_err()
            .contains(super::SIGMA_EMPTY)
    );
    // A blank service is not empty: which services HarfangLab takes is the dialect's check.
    assert_eq!(super::logsource_problem(&source(None, Some(" "))), None);
}

/// A block with `sigma`, built in memory.
fn sigma_config() -> super::HarfangLabConfig {
    serde_json::from_value(serde_json::json!({
        "enabled": true,
        "schema": "platform::harfanglab::1.0",
        "status": "STAGING",
        "sigma": {
            "logsource": {"category": "process_creation", "product": "windows"},
            "selections": [{"name": "selection", "field": "Image", "value": "cmd.exe"}],
            "condition": "selection",
        },
    }))
    .unwrap()
}

/// #4219: a Sigma rule's name is sent as the `SigmaRule` name, and the tenant answers one of
/// more than 100 characters with an HTTP 500 page. 100 characters pass, 101 are refused with the
/// code, the rule and the count; characters, not bytes, are counted; a YARA block or no block
/// has no such limit here.
#[test]
fn a_sigma_rule_name_is_at_most_100_characters() {
    let sigma = sigma_config();
    assert_eq!(super::MAX_SIGMA_NAME, 100);
    assert_eq!(super::sigma_name(&"a".repeat(100), Some(&sigma)), None);
    assert_eq!(super::sigma_name(&"é".repeat(100), Some(&sigma)), None);
    assert_eq!(super::sigma_name("", Some(&sigma)), None);
    let long = "a".repeat(101);
    assert_eq!(
        super::sigma_name(&long, Some(&sigma)).unwrap(),
        format!(
            "DetectionRule validation failed with code(s): harfanglab_sigma_name (rule \"{long}\": \
             HarfangLab takes a Sigma rule name of at most 100 characters, and this one has 101; \
             shorten the rule's name)"
        )
    );
    let accented = "é".repeat(101);
    assert!(
        super::sigma_name(&accented, Some(&sigma))
            .unwrap()
            .contains("this one has 101;")
    );
    let decomposed = yara_config(&serde_json::json!({
        "strings": "$a = \"x\"",
        "condition": "$a",
    }));
    assert_eq!(super::sigma_name(&long, Some(&decomposed)), None);
    assert_eq!(super::sigma_name(&long, None), None);
    // `rule_problem`: the YARA rule-name finding for a YARA block, the Sigma one for a Sigma
    // block, and nothing for a name that fits either.
    assert_eq!(
        super::rule_problem(&long, UUID, Some(&sigma)),
        super::sigma_name(&long, Some(&sigma))
    );
    assert_eq!(
        super::rule_problem("Condition", UUID, Some(&decomposed)),
        super::rule_name("Condition", UUID, Some(&decomposed))
    );
    assert!(super::rule_problem("Condition", UUID, Some(&decomposed)).is_some());
    assert_eq!(super::rule_problem(&long, UUID, Some(&decomposed)), None);
    assert_eq!(super::rule_problem("Loader", UUID, Some(&sigma)), None);
}

/// The `harfanglab_block_not_stable` advisories of a rule whose HarfangLab
/// block is `block`.
fn block_advisories_of(block: &serde_json::Value) -> Vec<crate::objects::platform::Advisory> {
    let mut found = every_advisory_of(block);
    found.retain(|advisory| advisory.code == super::BLOCK_NOT_STABLE);
    found
}

/// Every block advisory of a rule whose HarfangLab block is `block`.
fn every_advisory_of(block: &serde_json::Value) -> Vec<crate::objects::platform::Advisory> {
    let rule = serde_json::json!({"name": "r", "configurations": {"harfanglab": block}});
    let node = crate::objects::platform::json_node(&rule);
    super::advisories(node.node())
}

fn not_stable_message(action: &str, maturity: &str, default: &str) -> String {
    format!(
        "HarfangLab blocks or quarantines only with a stable rule: this rule's action is \
         \"{action}\" and its maturity is \"{maturity}\"{default}, so, while it is not stable, the agent only alerts. \
         Set maturity: Stable, or action: Alert."
    )
}

#[test]
fn a_blocking_action_without_a_stable_rule_warns() {
    for (action, maturity) in [
        ("Alert & Block", "Experimental"),
        ("Alert & Block", "Testing"),
        ("Alert, Block & Quarantine", "Testing"),
        ("Alert, Block & Quarantine", "Experimental"),
        // Deploy maps any unknown maturity to experimental.
        ("Alert & Block", "Production"),
    ] {
        let found =
            block_advisories_of(&serde_json::json!({"action": action, "maturity": maturity}));
        assert_eq!(found.len(), 1, "{action} / {maturity}");
        assert_eq!(found[0].code, "harfanglab_block_not_stable");
        assert_eq!(
            found[0].field_path,
            ["configurations", "harfanglab", "action"]
        );
        assert_eq!(found[0].message, not_stable_message(action, maturity, ""));
    }
}

#[test]
fn a_blocking_action_with_the_default_maturity_warns_and_says_so() {
    for block in [
        serde_json::json!({"action": "Alert & Block"}),
        serde_json::json!({"action": "Alert & Block", "maturity": null}),
    ] {
        let found = block_advisories_of(&block);
        assert_eq!(found.len(), 1, "{block}");
        assert_eq!(found[0].code, super::BLOCK_NOT_STABLE);
        assert_eq!(
            found[0].field_path,
            ["configurations", "harfanglab", "action"]
        );
        assert_eq!(
            found[0].message,
            not_stable_message("Alert & Block", "Experimental", " (the default)")
        );
    }
}

#[test]
fn a_stable_rule_an_alert_or_the_defaults_earn_no_warning() {
    for block in [
        serde_json::json!({"action": "Alert & Block", "maturity": "Stable"}),
        serde_json::json!({"action": "Alert, Block & Quarantine", "maturity": "Stable"}),
        serde_json::json!({"action": "Alert", "maturity": "Experimental"}),
        serde_json::json!({"action": "Alert", "maturity": "Testing"}),
        // Deploy maps an unknown action to alert.
        serde_json::json!({"action": "Block", "maturity": "Experimental"}),
        serde_json::json!({"action": "alert & block", "maturity": "Experimental"}),
        serde_json::json!({}),
        serde_json::json!({"maturity": "Testing"}),
        serde_json::json!({"action": null, "maturity": null}),
        // Not a string: a type error the model reports.
        serde_json::json!({"action": 1, "maturity": "Testing"}),
        serde_json::json!({"action": "Alert & Block", "maturity": 1}),
    ] {
        assert!(block_advisories_of(&block).is_empty(), "{block}");
    }
}

#[test]
fn no_harfanglab_block_earns_no_warning() {
    for rule in [
        serde_json::json!({"name": "r"}),
        serde_json::json!({"name": "r", "configurations": {}}),
        serde_json::json!({"name": "r", "configurations": {"harfanglab": null}}),
        serde_json::json!({"name": "r", "configurations": {"harfanglab": "Alert & Block"}}),
        serde_json::json!({"name": "r", "configurations": {"splunk": {"action": "Alert & Block"}}}),
    ] {
        let node = crate::objects::platform::json_node(&rule);
        assert!(super::advisories(node.node()).is_empty(), "{rule}");
    }
}

#[test]
fn the_mapping_helpers_follow_deploy() {
    assert!(super::deploys_blocking("Alert & Block"));
    assert!(super::deploys_blocking("Alert, Block & Quarantine"));
    assert!(!super::deploys_blocking("Alert"));
    assert!(!super::deploys_blocking(""));
    assert!(super::deploys_stable("Stable"));
    assert!(!super::deploys_stable("Testing"));
    assert!(!super::deploys_stable("stable"));
}

#[test]
fn the_advisory_is_part_of_every_platform_block_advisory() {
    let rule = serde_json::json!({
        "name": "r",
        "configurations": {"harfanglab": {"action": "Alert & Block"}},
    });
    let node = crate::objects::platform::json_node(&rule);
    let found = crate::objects::platform::block_advisories(node.node(), &[]);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].code, "harfanglab_block_not_stable");
    assert_eq!(
        super::ADVISORY_CODES,
        ["harfanglab_unknown_setting", "harfanglab_block_not_stable"]
    );
}

#[test]
fn a_setting_deploy_does_not_know_warns_and_names_what_deploys() {
    for (key, written, fallback, words, meant) in [
        ("action", "Block", "Alert", ACTIONS, Some("Alert & Block")),
        ("action", "block", "Alert", ACTIONS, Some("Alert & Block")),
        (
            "action",
            "alert & block",
            "Alert",
            ACTIONS,
            Some("Alert & Block"),
        ),
        (
            "action",
            "Quarantine",
            "Alert",
            ACTIONS,
            Some("Alert, Block & Quarantine"),
        ),
        ("action", "alert", "Alert", ACTIONS, Some("Alert")),
        ("action", "Notify", "Alert", ACTIONS, None),
        ("action", "", "Alert", ACTIONS, None),
        ("action", "&", "Alert", ACTIONS, None),
        (
            "maturity",
            "stable",
            "Experimental",
            MATURITIES,
            Some("Stable"),
        ),
        ("maturity", "Production", "Experimental", MATURITIES, None),
        (
            "confidence",
            "strong",
            "Moderate",
            CONFIDENCES,
            Some("Strong"),
        ),
        (
            "confidence",
            "Strong\n",
            "Moderate",
            CONFIDENCES,
            Some("Strong"),
        ),
    ] {
        let found = every_advisory_of(&serde_json::json!({key: written}));
        assert_eq!(found.len(), 1, "{key}: {written:?}");
        assert_eq!(found[0].code, "harfanglab_unknown_setting");
        assert_eq!(found[0].field_path, ["configurations", "harfanglab", key]);
        let meant = meant.map_or_else(
            || ".".to_owned(),
            |word| format!("; did you mean \"{word}\"?"),
        );
        assert_eq!(
            found[0].message,
            format!(
                "HarfangLab has no {key} {}, so the rule deploys as \"{fallback}\". \
                 Write {words}, exactly{meant}",
                crate::vocab::quote(written)
            )
        );
    }
}

const ACTIONS: &str = r#""Alert", "Alert & Block" or "Alert, Block & Quarantine""#;
const MATURITIES: &str = r#""Stable", "Testing" or "Experimental""#;
const CONFIDENCES: &str = r#""Weak", "Moderate" or "Strong""#;

#[test]
fn a_setting_deploy_knows_or_no_string_earns_no_unknown_setting() {
    for setting in super::SETTINGS {
        assert!(setting.values.contains(&setting.fallback));
        for value in setting
            .values
            .map(serde_json::Value::from)
            .into_iter()
            .chain([serde_json::Value::Null, 1.into(), true.into()])
        {
            let block = serde_json::json!({setting.key: value});
            assert!(
                every_advisory_of(&block)
                    .iter()
                    .all(|advisory| advisory.code != super::UNKNOWN_SETTING),
                "{block}"
            );
        }
    }
    assert!(every_advisory_of(&serde_json::json!({})).is_empty());
    // Deploy sends no override for an empty `confidence`, as for none.
    assert!(every_advisory_of(&serde_json::json!({"confidence": ""})).is_empty());
}

#[test]
fn every_unknown_setting_is_reported_beside_the_block_that_is_not_stable() {
    let codes = |block: serde_json::Value| -> Vec<(&'static str, String)> {
        every_advisory_of(&block)
            .into_iter()
            .map(|advisory| (advisory.code, advisory.field_path[2].clone()))
            .collect()
    };
    let at = |key: &str| key.to_owned();
    assert_eq!(
        codes(serde_json::json!({"action": "Block", "maturity": "x", "confidence": "y"})),
        [
            (super::UNKNOWN_SETTING, at("action")),
            (super::UNKNOWN_SETTING, at("maturity")),
            (super::UNKNOWN_SETTING, at("confidence")),
        ]
    );
    assert_eq!(
        codes(serde_json::json!({"action": "Alert & Block", "maturity": "stable"})),
        [
            (super::UNKNOWN_SETTING, at("maturity")),
            (super::BLOCK_NOT_STABLE, at("action")),
        ]
    );
}

/// A rule named `name` whose HarfangLab block has the keys `keys` (each `{}`, or null).
fn named_rule(name: &str, keys: &str) -> crate::node::Document {
    crate::node::load(&format!(
        "name: {name}\nconfigurations:\n  harfanglab:\n    enabled: true\n{keys}"
    ))
    .unwrap()
}

/// [`super::NameTable`] over `rules` (UUID, document), each rule's duplicate as
/// `(uuid, kind, earlier)`.
fn name_duplicates(
    rules: &[(&str, &crate::node::Document)],
) -> Vec<(String, &'static str, String)> {
    let table = super::NameTable::new(
        rules
            .iter()
            .map(|(uuid, document)| (*uuid, document.root_node().unwrap())),
    );
    rules
        .iter()
        .filter_map(|(uuid, _)| {
            let found = table.duplicate(uuid)?;
            Some(((*uuid).to_owned(), found.kind.key(), found.earlier.clone()))
        })
        .collect()
}

#[test]
fn a_later_rule_of_the_same_kind_and_name_is_the_duplicate() {
    let sigma = "    sigma: {}\n";
    let yara = "    yara: {}\n";
    let (a, b, c) = (
        named_rule("Shell", sigma),
        named_rule("Shell", sigma),
        named_rule("Shell", sigma),
    );
    assert_eq!(
        name_duplicates(&[("a", &a), ("b", &b), ("c", &c)]),
        [
            ("b".to_owned(), "sigma", "a".to_owned()),
            ("c".to_owned(), "sigma", "a".to_owned()),
        ]
    );
    let (y1, y2) = (named_rule("Shell", yara), named_rule("Shell", yara));
    assert_eq!(
        name_duplicates(&[("a", &a), ("y1", &y1), ("y2", &y2)]),
        [("y2".to_owned(), "yara", "y1".to_owned())]
    );
}

#[test]
fn another_kind_another_case_or_a_blank_is_another_name() {
    let sigma = "    sigma: {}\n";
    let rules = [
        named_rule("Shell", sigma),
        named_rule("Shell", "    yara: {}\n"),
        named_rule("shell", sigma),
        named_rule("'Shell '", sigma),
        named_rule("Shell", "    sigma: null\n"),
    ];
    let pairs: Vec<(&str, &crate::node::Document)> =
        ["a", "b", "c", "d", "e"].into_iter().zip(&rules).collect();
    assert!(name_duplicates(&pairs).is_empty());
}

#[test]
fn one_rule_seen_twice_is_not_its_own_duplicate() {
    let a = named_rule("Shell", "    sigma: {}\n");
    assert!(name_duplicates(&[("a", &a), ("a", &a)]).is_empty());
}

#[test]
fn the_message_names_the_kind_the_name_and_the_earlier_file() {
    let found = super::NameDuplicate {
        name: "Shell".to_owned(),
        kind: super::Kind::Yara,
        earlier: "a".to_owned(),
    };
    assert_eq!(
        found.message("rules/a.yaml"),
        "HarfangLab: the yara rule name \"Shell\" is already the name of rules/a.yaml's yara rule; \
         the tenant keeps both and nothing tells them apart"
    );
}

const UUID: &str = "0a1b2c3d-0000-4000-8000-000000000001";

/// The length is the deployed name's (#4757): a name of 126 characters outside ASCII is
/// written as 126 `_` and eight digits of the uuid, past libyara's 128; one of 120 fits.
#[test]
fn a_yara_rule_name_is_measured_as_deploy_writes_it() {
    let name = "\u{1f600}".repeat(126);
    let problem = super::yara::rule_name_problem(&name, UUID).expect("too long");
    assert_eq!(super::yara::yara_name(&name, UUID).chars().count(), 134);
    assert!(problem.contains("is 134 characters long"), "{problem}");
    assert_eq!(
        super::yara::rule_name_problem(&"\u{1f600}".repeat(120), UUID),
        None
    );
}
