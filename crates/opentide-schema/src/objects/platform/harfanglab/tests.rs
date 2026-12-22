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
    // A blank service is not empty: which services HarfangLab knows is the dialect's warning.
    assert_eq!(super::logsource_problem(&source(None, Some(" "))), None);
}
