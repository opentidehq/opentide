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
    let found = super::rule_name("Condition", Some(&decomposed)).unwrap();
    assert!(
        found.starts_with(
            "DetectionRule validation failed with code(s): harfanglab_yara_rule_name (rule \
             \"Condition\": "
        ),
        "{found}"
    );
    assert_eq!(super::rule_name("Loader", Some(&decomposed)), None);
    assert_eq!(super::rule_name("Condition", Some(&both)), None);
    assert_eq!(super::rule_name("Condition", None), None);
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
