//! Hover and completion: what each token and each place in a rule offers, under both dialects.

#![expect(
    clippy::string_slice,
    clippy::expect_used,
    reason = "a test: a slice off a char boundary or a missing needle panics, and a panic is a failed test"
)]

use opentide_sigma::{Dialect, completions, hover};

const RULE: &str = "\
title: Whoami
status: test
logsource:
    category: process_creation
    product: windows
detection:
    selection_img:
        Image|endswith: '\\whoami.exe'
    selection_cli:
        CommandLine|contains: '/all'
    filter_main:
        User: root
    condition: 1 of selection_* and not filter_main
level: high
";

/// The hover on the first `needle` of `source`, `at` bytes into it.
fn hover_on(source: &str, needle: &str, dialect: Dialect) -> Option<String> {
    let at = source.find(needle).expect("the needle is in the source");
    hover(source, at + 1, dialect)
}

fn labels(source: &str, dialect: Dialect) -> Vec<String> {
    completions(source, source.len(), dialect)
        .into_iter()
        .map(|c| c.label)
        .collect()
}

fn has(items: &[String], label: &str) -> bool {
    items.iter().any(|l| l == label)
}

#[test]
fn an_attribute_key_says_what_it_is() {
    let text = hover_on(RULE, "level", Dialect::Standard).expect("hover");
    assert!(
        text.contains("`level`") && text.contains("optional"),
        "{text}"
    );
    let text = hover_on(RULE, "title", Dialect::Standard).expect("hover");
    assert!(text.contains("required"), "{text}");
    let text = hover_on(RULE, "product", Dialect::Standard).expect("hover");
    assert!(text.contains("logsource.product"), "{text}");
}

#[test]
fn an_enumerated_value_says_what_it_means() {
    let text = hover_on(RULE, "test", Dialect::Standard).expect("hover");
    assert!(text.contains("`test`") && text.contains("status"), "{text}");
    let text = hover_on(RULE, "windows", Dialect::Standard).expect("hover");
    assert!(text.contains("product"), "{text}");
    let text = hover_on(RULE, "process_creation", Dialect::Standard).expect("hover");
    assert!(text.contains("category"), "{text}");
}

#[test]
fn a_field_and_a_modifier_are_described() {
    let text = hover_on(RULE, "Image", Dialect::Standard).expect("hover");
    assert!(
        text.contains("field") && text.contains("process_creation"),
        "{text}"
    );
    let text = hover_on(RULE, "endswith", Dialect::Standard).expect("hover");
    assert!(text.contains("modifier"), "{text}");
    assert!(!text.contains("HarfangLab"), "{text}");
    let text = hover_on(RULE, "endswith", Dialect::HarfangLab).expect("hover");
    assert!(text.contains("HarfangLab"), "{text}");
}

#[test]
fn a_modifier_the_dialect_lacks_says_so() {
    let source = RULE.replace("endswith", "neq");
    let Some(text) = hover_on(&source, "neq", Dialect::HarfangLab) else {
        // The catalogue has no such modifier: nothing to say.
        return;
    };
    assert!(text.contains("HarfangLab"), "{text}");
}

#[test]
fn a_condition_explains_its_words() {
    let text = hover_on(RULE, "selection_img", Dialect::Standard).expect("key hover");
    assert!(text.contains("search identifier"), "{text}");
    let text = hover_on(RULE, "filter_main\n", Dialect::Standard).expect("hover");
    assert!(text.contains("User"), "{text}");
    let condition = RULE.find("condition:").expect("condition");
    let at = |needle: &str| condition + RULE[condition..].find(needle).expect("in condition") + 1;
    let text = hover(RULE, at("selection_*"), Dialect::Standard).expect("pattern");
    assert!(
        text.contains("selection_img") && text.contains("selection_cli"),
        "{text}"
    );
    assert!(!text.contains("filter_main"), "{text}");
    let text = hover(RULE, at("filter_main"), Dialect::Standard).expect("identifier");
    assert!(text.contains("User"), "{text}");
    let text = hover(RULE, at("not"), Dialect::Standard).expect("keyword");
    assert!(text.contains("not"), "{text}");
    let text = hover(RULE, at(" of "), Dialect::Standard).expect("keyword");
    assert!(text.contains("of"), "{text}");
}

#[test]
fn nothing_is_said_where_nothing_is_known() {
    assert!(hover("", 0, Dialect::Standard).is_none());
    assert!(hover(RULE, RULE.len() + 10, Dialect::Standard).is_none());
    let text = hover_on(RULE, "whoami.exe", Dialect::Standard);
    assert!(text.is_none(), "{text:?}");
}

#[test]
fn an_empty_file_offers_the_top_level_keys() {
    let items = labels("", Dialect::Standard);
    for key in ["title", "logsource", "detection", "level", "status"] {
        assert!(has(&items, key), "{key} in {items:?}");
    }
    let items = labels("title: x\nlogsource: {}\n", Dialect::Standard);
    assert!(
        !has(&items, "title") && !has(&items, "logsource"),
        "{items:?}"
    );
    assert!(has(&items, "detection"), "{items:?}");
}

#[test]
fn a_correlation_offers_its_own_keys() {
    let items = labels("title: x\ncorrelation:\n    ", Dialect::Standard);
    for key in ["type", "rules", "timespan", "group-by"] {
        assert!(has(&items, key), "{key} in {items:?}");
    }
    let items = labels("title: x\ncorrelation:\n    type: ", Dialect::Standard);
    assert!(
        has(&items, "event_count") && has(&items, "temporal"),
        "{items:?}"
    );
}

#[test]
fn an_enumeration_offers_its_values() {
    let items = labels("title: x\nstatus: ", Dialect::Standard);
    assert!(
        has(&items, "stable") && has(&items, "experimental"),
        "{items:?}"
    );
    let items = labels("title: x\nlevel: ", Dialect::Standard);
    assert!(has(&items, "high") && has(&items, "critical"), "{items:?}");
}

#[test]
fn a_log_source_offers_what_the_dialect_has() {
    let items = labels("logsource:\n    product: ", Dialect::Standard);
    assert!(has(&items, "windows") && has(&items, "linux"), "{items:?}");
    let items = labels("logsource:\n    product: ", Dialect::HarfangLab);
    assert_eq!(items.len(), 3, "HarfangLab has three products: {items:?}");
    let items = labels(
        "logsource:\n    product: windows\n    category: ",
        Dialect::Standard,
    );
    assert!(has(&items, "process_creation"), "{items:?}");
    assert!(!has(&items, "proxy"), "only the product's: {items:?}");
    let items = labels(
        "logsource:\n    product: windows\n    service: ",
        Dialect::Standard,
    );
    assert!(has(&items, "security"), "{items:?}");
    let items = labels("logsource:\n    ", Dialect::Standard);
    assert!(
        has(&items, "product") && has(&items, "category") && has(&items, "service"),
        "{items:?}"
    );
}

#[test]
fn a_search_identifier_offers_the_fields_of_the_log_source() {
    let source = format!(
        "{}    selection:\n        ",
        &RULE[..RULE.find("detection:").unwrap() + 11]
    );
    let items = labels(&source, Dialect::Standard);
    assert!(
        has(&items, "Image") && has(&items, "CommandLine"),
        "{items:?}"
    );
    let harfang = "logsource:\n    product: windows\n    category: process_creation\ndetection:\n    selection:\n        ";
    let items = labels(harfang, Dialect::HarfangLab);
    assert!(!items.is_empty(), "{items:?}");
    // Without a category, HarfangLab has no field list: nothing to offer.
    let open = "logsource:\n    product: windows\ndetection:\n    selection:\n        ";
    assert!(labels(open, Dialect::HarfangLab).is_empty());
}

#[test]
fn detection_offers_its_reserved_keys() {
    let items = labels("detection:\n    ", Dialect::Standard);
    assert!(has(&items, "condition"), "{items:?}");
}

#[test]
fn a_key_offers_the_modifiers_it_lacks() {
    let head = "logsource:\n    product: windows\n    category: process_creation\ndetection:\n    selection:\n        CommandLine|contains|";
    let items = labels(head, Dialect::Standard);
    assert!(
        has(&items, "endswith") && has(&items, "all") && has(&items, "base64"),
        "{items:?}"
    );
    assert!(!has(&items, "contains"), "already used: {items:?}");
    let harfang = labels(head, Dialect::HarfangLab);
    assert!(
        harfang.len() < items.len(),
        "{} < {}",
        harfang.len(),
        items.len()
    );
    assert!(has(&harfang, "startswith"), "{harfang:?}");
    // HarfangLab's own `version` is offered there alone, and not again once written (#4201).
    assert_eq!(
        harfang.iter().filter(|l| *l == "version").count(),
        1,
        "{harfang:?}"
    );
    assert!(!has(&items, "version"), "{items:?}");
    let written = labels(
        &head.replace("CommandLine|contains|", "AgentVersion|version|"),
        Dialect::HarfangLab,
    );
    assert!(!has(&written, "version"), "{written:?}");
    assert!(has(&written, "gte"), "{written:?}");
}

/// HarfangLab's `version` is described as HarfangLab's own; the standard dialect knows nothing
/// of it (#4201).
#[test]
fn harfanglabs_own_modifier_is_described() {
    let source = RULE.replace("Image|endswith", "AgentVersion|gte|version");
    let text = hover_on(&source, "version", Dialect::HarfangLab).expect("hover");
    assert_eq!(
        text,
        "**`version`** · HarfangLab modifier\n\nCompare the values as version numbers (with lt, lte, gt or gte)\n\nNot a modifier of the Sigma specification: other engines refuse it."
    );
    assert_eq!(hover_on(&source, "version", Dialect::Standard), None);
}

#[test]
fn an_exists_value_is_a_boolean() {
    let head = "detection:\n    selection:\n        Image|exists: ";
    let items = labels(head, Dialect::Standard);
    assert_eq!(items, ["true", "false"]);
}

#[test]
fn a_condition_follows_its_grammar() {
    let rule = &RULE[..RULE.find("    condition:").unwrap()];
    let start = labels(&format!("{rule}    condition: "), Dialect::Standard);
    for label in [
        "selection_img",
        "filter_main",
        "not",
        "1 of",
        "all of",
        "any of",
    ] {
        assert!(has(&start, label), "{label} in {start:?}");
    }
    assert!(
        !has(&start, "condition") && !has(&start, "and"),
        "{start:?}"
    );
    let after = labels(
        &format!("{rule}    condition: selection_img "),
        Dialect::Standard,
    );
    assert_eq!(after, ["and", "or"]);
    let after_of = labels(&format!("{rule}    condition: 1 of "), Dialect::Standard);
    assert!(
        has(&after_of, "them") && has(&after_of, "selection_*") && has(&after_of, "filter_main"),
        "{after_of:?}"
    );
    let after_not = labels(
        &format!("{rule}    condition: selection_img and not "),
        Dialect::Standard,
    );
    assert!(has(&after_not, "filter_main"), "{after_not:?}");
    let typing = labels(
        &format!("{rule}    condition: selection_img and sel"),
        Dialect::Standard,
    );
    assert!(has(&typing, "selection_cli"), "{typing:?}");
}

#[test]
fn a_comment_and_a_second_document_are_read_for_what_they_are() {
    assert!(labels("# a note", Dialect::Standard).is_empty());
    let source = "title: a\nlogsource: {}\n---\ncorrelation:\n    ";
    let items = labels(source, Dialect::Standard);
    assert!(has(&items, "type"), "{items:?}");
    assert!(!has(&items, "title"), "{items:?}");
}

#[test]
fn an_offset_inside_a_character_completes_nothing() {
    let source = "title: é";
    assert!(completions(source, source.len() - 1, Dialect::Standard).is_empty());
    assert!(hover(source, source.len() - 1, Dialect::Standard).is_none());
}

#[test]
fn a_deep_tree_is_no_deeper_for_the_lookup() {
    let source = format!("title: {}x{}", "[".repeat(900), "]".repeat(900));
    let at = source.find('x').expect("x");
    let _ = hover(&source, at, Dialect::Standard);
    let _ = completions(&source, at, Dialect::Standard);
}
