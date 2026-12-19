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
