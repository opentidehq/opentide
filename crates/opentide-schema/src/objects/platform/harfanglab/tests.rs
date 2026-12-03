//! The model checks of HarfangLab's Sigma form (#1703): `condition` against
//! `selections` in the conversion and in garde, and what valid blocks do not
//! report.

use garde::Validate;

use super::HarfangLabSigma;
use super::sigma::codes;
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

/// A condition that names an undefined selection is an error typed by
/// its code, at `condition`: in the conversion, and in garde on a value
/// built in memory.
#[test]
fn an_undefined_selection_fails_the_model() {
    let yaml = sigma_block(TWO, "selection and not filtr");
    let (built, errors) = conversion_errors(&yaml);
    assert!(built.is_none());
    assert_eq!(
        errors,
        [(
            crate::error::ErrorKind::Constraint(codes::CONDITION),
            vec![crate::error::PathSegment::Key("condition".into())]
        )]
    );
    let (built, _) = conversion_errors(&sigma_block(TWO, "selection and not filter"));
    let mut built = built.unwrap();
    assert!(built.validate_with(&Pins::default()).is_ok());
    built.condition = "selection and not filtr".to_owned();
    let error = built.validate_with(&Pins::default()).unwrap_err();
    assert!(error.to_string().contains(codes::CONDITION), "{error}");
    assert!(
        error.to_string().contains("did you mean \"filter\""),
        "{error}"
    );
}

/// One error for each problem, each at `condition`, so a rule with two
/// is told both.
#[test]
fn each_problem_is_its_own_error() {
    let yaml = sigma_block(TWO, "selection and not (filtr or 1 of other_*)");
    let (_, errors) = conversion_errors(&yaml);
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(errors.iter().all(|(kind, path)| {
        *kind == crate::error::ErrorKind::Constraint(codes::CONDITION)
            && *path == [crate::error::PathSegment::Key("condition".into())]
    }));
}

/// What HarfangLab accepts is not reported: a set of Sigma blocks that
/// are valid, with their conditions and modifiers, converts clean.
#[test]
fn valid_sigma_blocks_are_not_flagged() {
    let many = "  - name: selection_img\n    field: Image\n    value: a\n  - name: selection_cmd\n    field: CommandLine\n    value: b\n    modifiers: [contains, all]\n  - name: selection_cmd\n    field: CommandLine\n    value: [c, d]\n    modifiers: [contains]\n  - name: filter_main\n    field: User\n    value: SYSTEM\n  - name: filter_x\n    field: Hashes\n    value: 1\n    modifiers: [re, i]\n";
    for condition in [
        "selection_img",
        "selection_img and selection_cmd",
        "selection_img and not filter_main",
        "selection_img or (selection_cmd and not filter_main)",
        "1 of selection_*",
        "all of selection_*",
        "1 of them",
        "all of them",
        "any of selection_*",
        "any of them",
        "2 of selection_*",
        "selection_img and not 1 of filter_*",
        "selection_img and not all of filter_*",
        "1 of selection_* and not 1 of filter_*",
        "(1 of selection_*) and not (1 of filter_*)",
        "selection_img AND NOT filter_main",
        "selection_img\n  and not filter_main",
        "selection_img | count() by User > 5",
        "selection_img|count() > 1",
        "1 of selection_img",
    ] {
        let (built, errors) = conversion_errors(&sigma_block(many, condition));
        assert!(errors.is_empty(), "{condition}: {errors:?}");
        assert!(built.is_some(), "{condition}");
    }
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
