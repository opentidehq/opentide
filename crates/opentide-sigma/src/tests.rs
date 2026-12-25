//! Unit tests of the crate's API: the dialect, the parse and the one syntax diagnostic.

use opentide_core::{Severity, codes};

use crate::{Dialect, SyntaxKind as K, parse, parses, syntax_diagnostics};

const RULE: &str = "title: t\nlogsource:\n  category: process_creation\ndetection:\n  selection:\n    Image|endswith: '\\cmd.exe'\n  condition: selection\n";

#[test]
fn only_harfanglab_is_a_dialect_of_its_own() {
    assert_eq!(Dialect::for_platform("harfanglab"), Dialect::HarfangLab);
    for other in ["sentinel", "splunk", "elastic", "", "HarfangLab", "sigma"] {
        assert_eq!(Dialect::for_platform(other), Dialect::Standard, "{other}");
    }
    assert_eq!(Dialect::default(), Dialect::Standard);
}

#[test]
fn a_rule_parses_to_a_tree_of_its_text() {
    let parsed = parse(RULE);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert_eq!(parsed.root.kind(), K::SOURCE_FILE);
    assert_eq!(parsed.root.to_string(), RULE);
    assert!(parses(RULE));
    assert!(syntax_diagnostics(RULE).is_empty());
}

#[test]
fn an_empty_file_parses() {
    for source in ["", "\n", "# a comment\n", "---\n", "---\n...\n"] {
        assert!(parses(source), "{source:?}");
    }
}

#[test]
fn the_first_syntax_error_is_the_one_diagnostic() {
    let source =
        "title: t\ndetection:\n  selection:\n    a: b\n  condition: selection and\nx: 'open\n";
    let found = syntax_diagnostics(source);
    assert_eq!(found.len(), 1, "{found:?}");
    let d = &found[0];
    assert_eq!(d.code, codes::SIGMA_PARSE_ERROR);
    assert_eq!(d.severity, Severity::Error);
    assert!(d.message.starts_with("Sigma syntax error"), "{}", d.message);
    assert!(d.message.contains("after `and`"), "{}", d.message);
    // The condition is on line 5 (index 4), and the error is at its end.
    assert_eq!(d.range.start.line, 4);
}

#[test]
fn a_nesting_error_names_no_token() {
    let source = format!("a: {}", "[".repeat(5_000));
    let found = syntax_diagnostics(&source);
    assert_eq!(found.len(), 1);
    assert!(
        found[0].message.contains("nesting deeper than"),
        "{}",
        found[0].message
    );
}

#[test]
fn every_document_of_a_file_is_a_node() {
    let source = "title: a\n---\ntitle: b\n---\ntitle: c\n";
    let parsed = parse(source);
    assert!(parsed.errors.is_empty());
    let documents = parsed
        .root
        .children()
        .filter(|n| n.kind() == K::DOCUMENT)
        .count();
    assert_eq!(documents, 3);
}

#[test]
fn a_key_is_a_field_key_only_in_a_search() {
    let source = "title: a|b\ndetection:\n  s:\n    a|b: c\n  condition: s\n";
    let parsed = parse(source);
    let fields: Vec<String> = parsed
        .root
        .descendants()
        .filter(|n| n.kind() == K::FIELD_KEY)
        .map(|n| n.text().to_string())
        .collect();
    assert_eq!(fields, ["a|b"]);
    assert!(parsed.errors.is_empty());
}

// ---- The single walk -----------------------------------------------------------------------

/// The walk visits each element of the tree once (ADR 0014 §5a): the checks and the highlight
/// share it, and so do `analyze` and `highlight`.
#[test]
fn one_walk_visits_each_element_once() {
    let multi = format!(
        "{RULE}---\ntitle: b\nlogsource:\n  product: linux\ndetection:\n  s:\n    - a\n  condition: 1 of s*\n"
    );
    for source in [RULE, multi.as_str(), "title: [", "a: 'b"] {
        let (root, _) = crate::parser::parse(source);
        let elements = root.descendants_with_tokens().count();
        let before = crate::check::visits();
        let mut tokens = 0;
        crate::check::walk(&root, Some((Dialect::Standard, &[false])), |_, _| {
            tokens += 1;
        });
        assert_eq!(crate::check::visits() - before, elements, "{source:?}");
        assert!(tokens > 0);
        let before = crate::check::visits();
        let result = crate::analyze(source, Dialect::HarfangLab);
        assert_eq!(crate::check::visits() - before, elements, "{source:?}");
        assert!(!result.tokens.is_empty());
        let before = crate::check::visits();
        let _ = crate::highlight_captures(source);
        assert_eq!(crate::check::visits() - before, elements, "{source:?}");
    }
}

/// A syntax error is its document's one diagnostic: the documents after it are checked.
#[test]
fn each_broken_document_has_one_syntax_diagnostic() {
    let source = "title: a\ndetection:\n  s:\n    a: b\n  condition: s and\n---\ntitle: b\ndetection:\n  s:\n    a: b\n  condition: (s\n---\ntitle: c\n";
    let found = crate::analyze(source, Dialect::Standard).diagnostics;
    let errors: Vec<_> = found
        .iter()
        .filter(|d| d.code == codes::SIGMA_PARSE_ERROR)
        .map(|d| d.range.start.line)
        .collect();
    assert_eq!(errors, [4, 10], "{found:?}");
}

/// A rule with `count` search identifiers named `s<i>` and `condition`.
fn many(count: usize, condition: &str) -> String {
    let mut source = String::from("title: t\nlogsource:\n  product: linux\ndetection:\n");
    for i in 0..count {
        source.push_str(&format!("  s{i}:\n    - a{i}\n"));
    }
    source.push_str(&format!("  condition: {condition}\n"));
    source
}

fn codes_of(source: &str) -> Vec<&'static str> {
    crate::findings(source, Dialect::Standard)
        .iter()
        .map(|f| f.code)
        .collect()
}

/// A pattern with its one `*` last is a range of the sorted names: no identifier is scanned
/// (ADR 0014 §1).
#[test]
fn a_prefix_pattern_scans_no_identifier() {
    let before = crate::condition::scanned();
    let source = many(3000, "1 of s* and 1 of s1* and all of s2*");
    let found = codes_of(&source);
    assert_eq!(crate::condition::scanned() - before, 0);
    assert!(found.is_empty(), "{found:?}");
}

/// A pattern with a wildcard inside is scanned once, however often the condition writes it
/// (§2: a memo).
#[test]
fn a_repeated_pattern_is_scanned_once() {
    let condition = vec!["1 of s*9"; 60].join(" or ");
    let before = crate::condition::scanned();
    let found = codes_of(&many(300, &condition));
    assert_eq!(crate::condition::scanned() - before, 300);
    assert!(
        !found.contains(&codes::SIGMA_PATTERN_MATCHES_NONE),
        "{found:?}"
    );
}

/// A hostile condition (thousands of distinct patterns over thousands of identifiers) spends a
/// bounded budget and then says nothing it cannot know (§4).
#[test]
fn the_pattern_budget_bounds_the_work() {
    let condition = (0..3000)
        .map(|i| format!("1 of s*a{i}"))
        .collect::<Vec<_>>()
        .join(" or ");
    let before = crate::condition::scanned();
    let found = codes_of(&many(2000, &condition));
    let scanned = crate::condition::scanned() - before;
    assert!(
        scanned > 0 && scanned <= crate::condition::MATCH_BUDGET / 2,
        "{scanned}"
    );
    // The patterns scanned before the budget ran out match nothing, truly; the rest are not
    // judged, and neither is any identifier's use.
    let none = found
        .iter()
        .filter(|c| **c == codes::SIGMA_PATTERN_MATCHES_NONE)
        .count();
    assert!(none > 0 && none < 1000, "{none}");
    assert!(
        !found.contains(&codes::SIGMA_UNUSED_IDENTIFIER),
        "gave up quietly"
    );
}

/// The candidates of a name set are prepared once, not per finding (§3).
#[test]
fn suggestions_prepare_their_candidates_once() {
    let mut source = String::from(
        "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n",
    );
    for i in 0..500 {
        source.push_str(&format!("    Imagee{i}: x\n"));
    }
    source.push_str("  condition: selection\n");
    let first = crate::findings(&source, Dialect::Standard);
    let warm = crate::catalog::prepared();
    let second = crate::findings(&source, Dialect::Standard);
    assert_eq!(
        crate::catalog::prepared(),
        warm,
        "a second run prepares nothing"
    );
    let unknown: Vec<_> = second
        .iter()
        .filter(|f| f.code == codes::SIGMA_UNKNOWN_FIELD)
        .collect();
    assert_eq!(unknown.len(), 500);
    assert_eq!(unknown[0].suggestion.as_deref(), Some("Image"));
    assert_eq!(first.len(), second.len());
}

fn severity_of(source: &str, dialect: Dialect, code: &str) -> Option<Severity> {
    crate::findings(source, dialect)
        .iter()
        .find(|f| f.code == code)
        .map(|f| f.severity)
}

const UNKNOWN_FIELD: &str = "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    Imagee: x\n  condition: selection\n";

/// The same rule is a hint under the standard dialect and a warning under HarfangLab's.
#[test]
fn a_dialect_sets_the_severity_of_an_unknown_field() {
    let code = codes::SIGMA_UNKNOWN_FIELD;
    assert_eq!(
        severity_of(UNKNOWN_FIELD, Dialect::Standard, code),
        Some(Severity::Hint)
    );
    assert_eq!(
        severity_of(UNKNOWN_FIELD, Dialect::HarfangLab, code),
        Some(Severity::Warning)
    );
}

/// HarfangLab's field families are fields of the categories they are attached to, a field the
/// 6.3.25 tenant accepts is known, and a name outside them is reported, a made-up one with a
/// family's prefix included (#4197, #4198, #4199).
#[test]
fn harfanglab_judges_fields_by_its_6_3_catalogue() {
    let code = codes::SIGMA_UNKNOWN_FIELD;
    let rule = |category: &str, field: &str| {
        format!(
            "title: t\nlogsource:\n  category: {category}\n  product: windows\ndetection:\n  selection:\n    {field}: x\n  condition: selection\n"
        )
    };
    for field in [
        "ProcessParentImage",
        "ProcessGrandparentCommandLine",
        "ProcessImage",
        "SessionLogonType",
        "AgentVersion",
        "SignatureDetails",
    ] {
        assert_eq!(
            severity_of(&rule("process_creation", field), Dialect::HarfangLab, code),
            None,
            "{field}"
        );
    }
    assert_eq!(
        severity_of(
            &rule("network_connection", "AgentHostname"),
            Dialect::HarfangLab,
            code
        ),
        None
    );
    // Outside a family and the category's list, a field is still reported, and a family has
    // no prefix. No category has these names, or `EventID` was not tried: warnings.
    for field in ["ParentAgent", "ProcessMadeUp", "EventID", "queryname"] {
        assert_eq!(
            severity_of(&rule("process_creation", field), Dialect::HarfangLab, code),
            Some(Severity::Warning),
            "{field}"
        );
    }
    // The standard taxonomy knows no families.
    assert_eq!(
        severity_of(
            &rule("process_creation", "AgentVersion"),
            Dialect::Standard,
            code
        ),
        Some(Severity::Hint)
    );
    // A category added from 6.3's documentation lists the tenant's fields: the log source is
    // known, its field is, and another name is reported.
    let added = rule("wmi_event", "Query");
    assert_eq!(severity_of(&added, Dialect::HarfangLab, code), None);
    assert_eq!(
        severity_of(&added, Dialect::HarfangLab, codes::SIGMA_UNKNOWN_LOGSOURCE),
        None
    );
    assert_eq!(
        severity_of(&rule("wmi_event", "Anything"), Dialect::HarfangLab, code),
        Some(Severity::Warning)
    );
    // A field of another category was tried here, and the tenant refused it (#4196); so were the
    // event log fields it refuses everywhere (#4199).
    for (category, field) in [
        ("process_creation", "QueryName"),
        ("eventlog", "QueryName"),
        ("eventlog", "Provider"),
        ("process_creation", "Keywords"),
    ] {
        assert_eq!(
            severity_of(&rule(category, field), Dialect::HarfangLab, code),
            Some(Severity::Error),
            "{category} {field}"
        );
    }
    // Beside a service, a category's fields were not tried one by one.
    let beside = rule("process_creation", "QueryName").replace(
        "  product: windows\n",
        "  product: windows\n  service: security\n",
    );
    assert_eq!(
        severity_of(&beside, Dialect::HarfangLab, code),
        Some(Severity::Warning)
    );
    assert_eq!(
        severity_of(&rule("eventlog", "EventID"), Dialect::HarfangLab, code),
        None
    );
}

/// HarfangLab's `version` compares version strings: accepted in its dialect with a comparison
/// on a version value, an unknown modifier elsewhere (#4201).
#[test]
fn harfanglab_accepts_its_version_modifier() {
    let rule = |key: &str, value: &str| {
        format!(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    {key}: {value}\n  condition: selection\n"
        )
    };
    let codes_of = |source: &str, dialect: Dialect| -> Vec<&'static str> {
        crate::findings(source, dialect)
            .iter()
            .map(|f| f.code)
            .collect()
    };
    for (key, value) in [
        ("AgentVersion|gte|version", "'3.2.1'"),
        ("AgentVersion|version|lt", "3.2.1"),
        ("AgentVersion|version|gt", "'24.12'"),
        ("AgentVersion|lte|version", "'3'"),
        ("AgentVersion|gte|version", "'3.10'"),
    ] {
        let source = rule(key, value);
        assert_eq!(
            codes_of(&source, Dialect::HarfangLab),
            Vec::<&str>::new(),
            "{key}: {value}"
        );
        assert_eq!(
            severity_of(&source, Dialect::Standard, codes::SIGMA_UNKNOWN_MODIFIER),
            Some(Severity::Error),
            "{key}"
        );
    }
    // Without `version`, a comparison still takes a number.
    assert_eq!(
        severity_of(
            &rule("AgentVersion|gte", "'3.2.1'"),
            Dialect::HarfangLab,
            codes::SIGMA_MODIFIER_COMBINATION
        ),
        Some(Severity::Error)
    );
    // A misspelt `version` is no modifier.
    assert_eq!(
        severity_of(
            &rule("AgentVersion|gte|versoin", "'3.2.1'"),
            Dialect::HarfangLab,
            codes::SIGMA_UNKNOWN_MODIFIER
        ),
        Some(Severity::Error)
    );
}

/// A modifier of the specification outside HarfangLab's list is an error under HarfangLab, since
/// the tenant refuses the rule, and nothing under the standard dialect; one on the list passes
/// (#4196).
#[test]
fn harfanglab_refuses_a_modifier_outside_its_list() {
    let code = codes::SIGMA_MODIFIER_UNSUPPORTED;
    let rule = |chain: &str, value: &str| {
        format!(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    Image|{chain}: {value}\n  condition: selection\n"
        )
    };
    let refused = [
        ("neq", "x"),
        ("re|i", "x"),
        ("re|m", "x"),
        ("re|s", "x"),
        ("re|ignorecase", "x"),
        ("minute", "5"),
        ("hour", "5"),
        ("day", "5"),
        ("week", "5"),
        ("month", "5"),
        ("year", "5"),
        // Listed by HarfangLab's documentation, refused by a 6.3.25 tenant as unknown (#4196).
        ("exists", "true"),
        ("cased", "x"),
        ("windash|contains", "' -e'"),
        ("contains|windash", "' -e'"),
        ("wide|base64", "x"),
        ("utf16|base64", "x"),
        ("expand", "'%x%'"),
    ];
    for (chain, value) in refused {
        let source = rule(chain, value);
        let found = crate::findings(&source, Dialect::HarfangLab);
        let unsupported: Vec<_> = found.iter().filter(|f| f.code == code).collect();
        assert_eq!(unsupported.len(), 1, "{chain}: {found:?}");
        assert_eq!(unsupported[0].severity, Severity::Error, "{chain}");
        let last = chain
            .split('|')
            .find(|m| !matches!(*m, "re" | "contains" | "base64"))
            .unwrap_or(chain);
        assert!(
            unsupported[0].message.contains(&format!("`{last}`")),
            "{chain}: {}",
            unsupported[0].message
        );
        assert_eq!(
            severity_of(&source, Dialect::Standard, code),
            None,
            "{chain}"
        );
    }
    let message = crate::findings(&rule("re|i", "x"), Dialect::HarfangLab)
        .into_iter()
        .find(|f| f.code == code)
        .map(|f| f.message);
    assert_eq!(
        message.as_deref(),
        Some(
            "HarfangLab's Sigma engine does not accept the modifier `i`: the tenant refuses the rule"
        )
    );
    for (chain, value) in [
        ("contains", "x"),
        ("re", "x"),
        ("cidr", "'10.0.0.0/8'"),
        ("gte", "5"),
        ("base64offset|contains", "x"),
        ("utf16le|base64", "x"),
        ("utf16be|base64offset|contains", "x"),
        ("all|endswith", "['a', 'b']"),
        ("fieldref", "Image"),
        ("gte|version", "'3.2'"),
    ] {
        assert_eq!(
            severity_of(&rule(chain, value), Dialect::HarfangLab, code),
            None,
            "{chain}"
        );
    }
}

/// `count()` after a condition is an error under HarfangLab, which refuses it; another Sigma 1
/// aggregation stays a warning there; the standard dialect refuses every one (#4196).
#[test]
fn harfanglab_refuses_count_and_warns_on_other_aggregations() {
    let code = codes::SIGMA_AGGREGATION;
    let rule = |condition: &str| {
        format!(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    Image: x\n  condition: {condition}\n"
        )
    };
    for (condition, harfanglab) in [
        ("selection | count() > 5", Severity::Error),
        ("selection | count(Image) by User > 5", Severity::Error),
        ("selection |count ( Image ) > 5", Severity::Error),
        // YAML reads a quoted condition before the grammar does: a line break, an escape.
        ("\"selection |\n    count() > 5\"", Severity::Error),
        ("\"selection | \\x63ount() > 5\"", Severity::Error),
        ("'selection | count() > 5'", Severity::Error),
        (">-\n    selection | count() > 5", Severity::Error),
        // The word without its parenthesis is not `count()`.
        ("selection | count > 5", Severity::Warning),
        ("selection | max(Size) > 5", Severity::Warning),
        ("selection | sum(Size) by User > 5", Severity::Warning),
        ("selection | min(Size) > 5", Severity::Warning),
    ] {
        let source = rule(condition);
        assert_eq!(
            severity_of(&source, Dialect::HarfangLab, code),
            Some(harfanglab),
            "{condition}"
        );
        assert_eq!(
            severity_of(&source, Dialect::Standard, code),
            Some(Severity::Error),
            "{condition}"
        );
    }
    let message = |condition: &str| {
        crate::findings(&rule(condition), Dialect::HarfangLab)
            .into_iter()
            .find(|f| f.code == code)
            .map(|f| f.message)
    };
    assert_eq!(
        message("selection | count() > 5").as_deref(),
        Some(
            "an aggregation after a condition is Sigma 1 syntax: Sigma 2 removed it, and HarfangLab refuses `count()`"
        )
    );
    assert_eq!(
        message("selection | max(Size) > 5").as_deref(),
        Some(
            "an aggregation after a condition is Sigma 1 syntax: Sigma 2 removed it, and HarfangLab does not publish its support"
        )
    );
}

/// A tag with no namespace is an error pySigma refuses, and a warning under HarfangLab, whose
/// model takes free-form tags (`ransomware`).
#[test]
fn a_tag_without_a_namespace_is_a_warning_under_harfanglab_alone() {
    let source = "title: t\ntags:\n  - ransomware\n  - attack.t1059\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    Image: x\n  condition: selection\n";
    let code = codes::SIGMA_ATTRIBUTE_TYPE;
    assert_eq!(
        severity_of(source, Dialect::Standard, code),
        Some(Severity::Error)
    );
    assert_eq!(
        severity_of(source, Dialect::HarfangLab, code),
        Some(Severity::Warning)
    );
}

/// A rule of another taxonomy has its own log sources and fields.
#[test]
fn another_taxonomy_is_not_judged() {
    let source = format!("taxonomy: ecs\n{UNKNOWN_FIELD}");
    for dialect in [Dialect::Standard, Dialect::HarfangLab] {
        let found: Vec<_> = crate::findings(&source, dialect)
            .iter()
            .map(|f| f.code)
            .collect();
        assert!(!found.contains(&codes::SIGMA_UNKNOWN_FIELD), "{found:?}");
        assert!(
            !found.contains(&codes::SIGMA_UNKNOWN_LOGSOURCE),
            "{found:?}"
        );
    }
}

/// A regular expression that would compile to a program past the bound is not built, and not an
/// error either (it is large, not malformed); a value past 64 KiB is not compiled at all.
#[test]
fn a_regular_expression_is_bounded() {
    let code = codes::SIGMA_INVALID_REGEX;
    let rule = |pattern: &str| {
        format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  s:\n    A|re: '{pattern}'\n  condition: s\n"
        )
    };
    // Too big for `regex` to build is not the pattern's fault (RE2 would call it too large).
    let big = rule(r"\pL{1000}");
    assert_eq!(severity_of(&big, Dialect::Standard, code), None);
    let broken = rule("(unclosed");
    assert_eq!(
        severity_of(&broken, Dialect::Standard, code),
        Some(Severity::Error)
    );
    let long = rule(&"a".repeat(70_000));
    assert_eq!(severity_of(&long, Dialect::Standard, code), None);
}

/// Seen through a document: a repeated key is reported on a long mapping without a quadratic
/// scan.
#[test]
fn a_long_mapping_reports_its_one_duplicate() {
    let mut source = String::from("title: t\nlogsource:\n  product: linux\ndetection:\n  s:\n");
    for i in 0..20_000 {
        source.push_str(&format!("    F{i}: x\n"));
    }
    source.push_str("    F7: y\n  condition: s\n");
    let found = crate::findings(&source, Dialect::Standard);
    let duplicates = found
        .iter()
        .filter(|f| f.code == codes::SIGMA_DUPLICATE_KEY)
        .count();
    assert_eq!(duplicates, 1);
}

/// An anchor or a tag on a key's line is the properties of the collection on the next lines
/// (YAML, and PyYAML): the block mapping or sequence is in its place, not on the key's line,
/// in a search identifier as anywhere. Found by the tree a highlight golden showed (`s: &f`
/// and a mapping under it was an error); the same collection on the key's line stays one.
#[test]
fn properties_on_a_key_line_leave_the_collection_to_the_next_lines() {
    for source in [
        "detection:\n  s: &f\n    User: SYSTEM\n  condition: s\n",
        "detection:\n  s: &f\n    - User: SYSTEM\n  condition: s\n",
        "detection:\n  s: !!map\n    User: SYSTEM\n  condition: s\n",
        "detection:\n  s:\n    User: &f\n      - a\n  condition: s\n",
        "a: &f\n  - c\n",
        "a: !!seq\n  - c\n",
        "a: &f # note\n  b: c\n",
    ] {
        assert!(
            parses(source),
            "{source:?}: {:?}",
            syntax_diagnostics(source)
        );
    }
    for source in [
        "a: &f - c\n",
        "a: !!seq - c\n",
        "a: &f b: c\n",
        "detection:\n  s: &f User: SYSTEM\n",
    ] {
        assert!(!parses(source), "{source:?}");
    }
}

/// An alias takes no tag or anchor of its own, as a value or a key: YAML has none there, and
/// PyYAML refuses the file, so pySigma cannot load it. Found by the fuzz target's check of the
/// tree against its grammar.
#[test]
fn an_alias_has_no_properties() {
    for source in [
        "a: &x 1\nb: *x\n",
        "a: &x 1\nb: [*x]\n",
        "a: &x 1\n*x : 2\n",
        // The anchor and the tag are the mapping's, whose first key is an alias.
        "a: &x 1\nb: &y\n  *x : 2\n",
        "a: &x 1\nb: !!map\n  *x : 2\n",
    ] {
        assert!(parses(source), "{source:?}");
    }
    for source in [
        "a: &x 1\nb: !!str *x\n",
        "a: &x 1\nb: &y *x\n",
        "a: &x 1\nb: &y\n  *x\n",
        "a: &x 1\nb: [!foo *x]\n",
        "a: &x 1\nb: &y !!str *x\n",
        "a: &x 1\nb: {c: !!str *x}\n",
        "a: &x 1\nb: {&y *x : 2}\n",
        "a: &x 1\nb:\n  - &y *x\n",
        "a: &x 1\n&y *x : 2\n",
        "a: &x f\ndetection:\n  s:\n    !!str *x : 2\n    c: !!str *x\n  condition: s\n",
    ] {
        let found = syntax_diagnostics(source);
        assert_eq!(found.len(), 1, "{source:?}: {found:?}");
        assert!(
            format!("{found:?}").contains("an alias takes no tag"),
            "{found:?}"
        );
    }
}

/// The glob the selectors use, against the plain recursive definition of `*`, on every pattern
/// and name of up to five characters over `a`, `b` and `*` (names have no star).
#[test]
fn a_glob_matches_as_the_recursive_definition_does() {
    fn reference(pattern: &[u8], name: &[u8]) -> bool {
        match pattern.split_first() {
            None => name.is_empty(),
            Some((b'*', rest)) => (0..=name.len()).any(|n| reference(rest, &name[n..])),
            Some((c, rest)) => name.first() == Some(c) && reference(rest, &name[1..]),
        }
    }
    fn words(alphabet: &[u8], up_to: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..up_to {
            layer = layer
                .iter()
                .flat_map(|w| alphabet.iter().map(move |&c| format!("{w}{}", c as char)))
                .collect();
            all.extend(layer.iter().cloned());
        }
        all
    }
    let patterns = words(b"ab*", 5);
    let names = words(b"ab", 5);
    for pattern in &patterns {
        for name in &names {
            assert_eq!(
                crate::condition::glob(pattern, name),
                reference(pattern.as_bytes(), name.as_bytes()),
                "`{pattern}` against `{name}`"
            );
        }
    }
}

/// The glob's answer on each arm and boundary, by name (#4147): the empty pattern and name, no
/// star, stars leading, trailing and in a run, a first text that overlaps the last, middle texts
/// found leftmost, and the inputs a glob that backtracks takes quadratic time on.
#[test]
fn a_glob_answers_each_arm_and_boundary() {
    use crate::condition::glob;
    let long = "a".repeat(4096);
    let cases: &[(&str, &str, bool)] = &[
        // Empty pattern, empty name.
        ("", "", true),
        ("", "a", false),
        ("a", "", false),
        ("*", "", true),
        ("**", "", true),
        ("*a", "", false),
        // No star: the pattern is the name.
        ("sel", "sel", true),
        ("sel", "sel1", false),
        ("sel1", "sel", false),
        ("Sel", "sel", false),
        // Leading, trailing and consecutive stars.
        ("*", "selection", true),
        ("sel*", "selection", true),
        ("sel*", "sel", true),
        ("sel*", "se", false),
        ("*tion", "selection", true),
        ("*tion", "selectio", false),
        ("sel**tion", "selection", true),
        ("s***n", "sn", true),
        ("*sel*", "a_sel_b", true),
        ("*sel*", "a_se_l", false),
        // The first and the last text overlap in the name: both must fit.
        ("ab*ba", "aba", false),
        ("ab*ba", "abba", true),
        ("a*a", "a", false),
        ("a*a", "aa", true),
        // Middle texts, each found leftmost after the one before, in order.
        ("*a*b*", "xaxbx", true),
        ("*b*a*", "xaxbx", false),
        ("a*b*b*c", "abbc", true),
        ("a*b*b*c", "abc", false),
        ("x*ab*abc*y", "xabababcy", true),
        ("x*abc*ab*y", "xabababcy", false),
        // Characters past ASCII are matched by their bytes, which is by character.
        ("é*", "été", true),
        ("*é", "été", true),
        ("*t*", "été", true),
        ("é*é", "é", false),
    ];
    for &(pattern, name, expected) in cases {
        assert_eq!(
            glob(pattern, name),
            expected,
            "`{pattern}` against `{name}`"
        );
    }
    // Backtracking cases: a glob that retries each star is quadratic on these.
    assert!(!glob(&format!("a*{long}b"), &long));
    assert!(glob(&format!("a*{long}b"), &format!("a{long}b")));
    assert!(!glob("*a*a*a*a*a*b", &long));
    assert!(glob("*a*a*a*a*a*b", &format!("{long}b")));
    assert!(glob(&format!("*{}b*", "a".repeat(64)), &format!("{long}b")));
}

/// A name the conditions write often is suggested once, and the suggestions of a document are
/// bounded by a budget of candidate visits (ADR 0014 §3): thousands of unknown names over
/// thousands of identifiers are not quadratic, and each is still reported.
#[test]
fn suggestions_for_unknown_identifiers_are_memoised_and_bounded() {
    let repeated = vec!["selectionn"; 3000].join(" or ");
    let before = crate::condition::suggested();
    let found = crate::findings(&many(50, &format!("s1 or {repeated}")), Dialect::Standard);
    assert_eq!(crate::condition::suggested() - before, 1);
    let unknown: Vec<_> = found
        .iter()
        .filter(|f| f.code == codes::SIGMA_UNKNOWN_IDENTIFIER)
        .collect();
    assert_eq!(unknown.len(), 3000);

    let names = (0..4000)
        .map(|i| format!("u{i}"))
        .collect::<Vec<_>>()
        .join(" or ");
    let before = crate::condition::suggested();
    let found = crate::findings(&many(4000, &names), Dialect::Standard);
    let computed = crate::condition::suggested() - before;
    assert!(
        computed > 0 && computed <= crate::condition::SUGGEST_BUDGET / 4000,
        "{computed}"
    );
    let unknown = found
        .iter()
        .filter(|f| f.code == codes::SIGMA_UNKNOWN_IDENTIFIER)
        .count();
    assert_eq!(unknown, 4000, "each is reported, with or without advice");
}

/// The messages of the `sigma_modifier_combination` findings of a rule with this one field key.
fn combination(key: &str) -> Vec<String> {
    let source = format!("detection:\n  s:\n    {key}: a\n  condition: s\n");
    crate::findings(&source, Dialect::Standard)
        .into_iter()
        .filter(|f| f.code == codes::SIGMA_MODIFIER_COMBINATION)
        .map(|f| f.message)
        .collect()
}

/// What a modifier needs before it or after it is read from where each modifier first and last
/// stands, in a chain of any length.
#[test]
fn a_modifier_chain_is_read_by_position() {
    // `utf16le` is followed by a base64 modifier, anywhere after it.
    assert!(combination("Image|utf16le|base64").is_empty());
    assert!(combination("Image|wide|base64offset").is_empty());
    assert!(combination("Image|utf16le|wide|base64").is_empty());
    assert_eq!(combination("Image|utf16le").len(), 1);
    assert_eq!(combination("Image|base64|utf16le").len(), 1);
    // `i`, `m` and `s` are flags of a `re` that comes before them.
    assert!(combination("Image|re|i|m").is_empty());
    assert_eq!(
        combination("Image|i|re").len(),
        2,
        "`i` before `re`, and `re` not first"
    );
    assert_eq!(combination("Image|i").len(), 1);
    // A base64 modifier after a modifier that adds wildcards matches nothing.
    assert!(combination("Image|base64|contains").is_empty());
    assert_eq!(combination("Image|contains|base64").len(), 1);
    assert_eq!(combination("Image|startswith|base64offset").len(), 1);
    assert_eq!(combination("Image|endswith|base64|base64offset").len(), 2);
}

/// A rule with two search identifiers (`selection`, `filter`) and this condition.
fn with_condition(condition: &str) -> String {
    format!(
        "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    a: b\n  filter:\n    c: d\n  condition: {condition}\n"
    )
}

/// The codes of the diagnostics of a rule with this condition, in order.
fn condition_codes(condition: &str) -> Vec<String> {
    crate::analyze(&with_condition(condition), Dialect::Standard)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity != Severity::Hint)
        .map(|d| d.code.clone())
        .collect()
}

/// The condition's keywords are lower case and its quantifier is `1`, `any` or `all`, as
/// pySigma's grammar has them: anything else is one `sigma_parse_error`, and no check runs on a
/// document that did not parse.
#[test]
fn a_condition_keyword_is_lower_case_and_a_quantifier_is_one_any_or_all() {
    for condition in [
        "selection AND NOT filter",
        "selection and NOT filter",
        "selection OR filter",
        "Not selection",
        "ALL OF them",
        "all OF them",
        "ANY of them",
        "1 OF them",
        "2 of selection*",
        "0 of selection*",
        "01 of selection",
        "10 of selection",
        "selection and 2 of filter",
    ] {
        assert_eq!(
            condition_codes(condition),
            [codes::SIGMA_PARSE_ERROR],
            "{condition}"
        );
    }
    // `THEM` is a pattern (pySigma: a selector that matches nothing), `NOT` and `AND` are names.
    assert_eq!(
        condition_codes("1 of THEM"),
        [
            codes::SIGMA_UNUSED_IDENTIFIER,
            codes::SIGMA_UNUSED_IDENTIFIER,
            codes::SIGMA_PATTERN_MATCHES_NONE
        ]
    );
    // The lower-case forms read.
    for condition in [
        "selection and not filter",
        "1 of them",
        "any of them",
        "all of selection*",
        "1 of selection*",
        "selection or filter",
    ] {
        assert!(
            !condition_codes(condition).contains(&codes::SIGMA_PARSE_ERROR.to_owned()),
            "{condition}"
        );
    }
}

/// The number before `of` is flagged at the number, once.
#[test]
fn a_quantifier_other_than_one_is_flagged_at_the_number() {
    let source = with_condition("2 of selection*");
    let found = syntax_diagnostics(&source);
    assert_eq!(found.len(), 1, "{found:?}");
    // The condition's line is the tenth, and the number follows `  condition: `.
    assert_eq!(
        (found[0].range.start.line, found[0].range.start.character),
        (9, 13)
    );
}

/// A condition's words are `[A-Za-z0-9_-]` (and `*` in a pattern), as pySigma's `Word`s are: a
/// dot, an accent, a `!` end the identifier and are one error.
#[test]
fn a_condition_word_is_ascii_alphanumerics_underscore_and_dash() {
    for condition in [
        "selection.1",
        "sélection",
        "selection!",
        "selection,filter",
        "selection:",
    ] {
        assert_eq!(
            condition_codes(condition),
            [codes::SIGMA_PARSE_ERROR],
            "{condition}"
        );
    }
    assert!(!condition_codes("1 of sel*").contains(&codes::SIGMA_PARSE_ERROR.to_owned()));
    // After the pipe nothing is read further.
    let found = condition_codes("selection | count(a.b) by c.d > 3");
    assert_eq!(
        found,
        [codes::SIGMA_UNUSED_IDENTIFIER, codes::SIGMA_AGGREGATION],
        "{found:?}"
    );
}

/// A rule with the search identifiers `selection`, `filter` and `A`, and this condition.
fn with_escaped(condition: &str) -> String {
    format!(
        "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    a: b\n  filter:\n    c: d\n  A:\n    e: f\n  condition: {condition}\n"
    )
}

/// The codes of the diagnostics of a rule with this condition, hints apart.
fn escaped_codes(condition: &str) -> Vec<String> {
    crate::analyze(&with_escaped(condition), Dialect::Standard)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity != Severity::Hint)
        .map(|d| d.code.clone())
        .collect()
}

/// A quoted condition with an escape is read as the grammar reads its decoded text: YAML decodes
/// the escapes first, so `\x41` is the identifier `A` and `\x61nd` is `and`. The tree is still the
/// source, and a reference is checked, not a reason to call every identifier unused.
#[test]
fn a_quoted_condition_with_an_escape_is_read() {
    for condition in [
        r#""selection and \x41 and filter""#,
        r#""selection and \u0041 and filter""#,
        r#""selection \x61nd filter and A""#,
        r#""selection and\x20filter and A""#,
        r#""\nselection and not filter and A""#,
        r#""selection\tand filter\nand A""#,
        r#""selection and filter and A\n""#,
        r#"'selection and filter and A'"#,
    ] {
        assert_eq!(
            escaped_codes(condition),
            Vec::<String>::new(),
            "{condition}"
        );
        let source = with_escaped(condition);
        assert_eq!(crate::debug_roundtrip(&source), (source, 0), "{condition}");
    }
    // The decoded name is the one that is compared, and the one the finding names.
    let source = with_escaped(r#""selection and \x42""#);
    let found = crate::findings(&source, Dialect::Standard);
    let unknown: Vec<_> = found
        .iter()
        .filter(|f| f.code == codes::SIGMA_UNKNOWN_IDENTIFIER)
        .collect();
    assert_eq!(unknown.len(), 1, "{found:?}");
    assert!(unknown[0].message.contains("`B`"), "{}", unknown[0].message);
    assert_eq!(
        source.get(unknown[0].span.start..unknown[0].span.end),
        Some(r"\x42")
    );
    // And a pattern: `\x2a` is a star.
    assert!(
        escaped_codes(r#""1 of sel\x65ction or filter or A""#)
            .iter()
            .all(|c| c != codes::SIGMA_UNUSED_IDENTIFIER)
    );
    assert!(escaped_codes(r#""1 of selecti\x2a and filter and A""#).is_empty());
}

/// What YAML or the grammar refuses in a quoted condition is the one `sigma_parse_error`, never
/// an identifier called unused because the condition could not be read.
#[test]
fn a_quoted_condition_that_does_not_read_is_one_parse_error() {
    for condition in [
        "'it''s and selection'",
        r#""selection and \q""#,
        r#""selection and \x4""#,
        r#""selection and \x41\x""#,
        r#""selection and \u00e9""#,
        r#""selection and \"""#,
    ] {
        assert_eq!(
            escaped_codes(condition),
            [codes::SIGMA_PARSE_ERROR],
            "{condition}"
        );
        let source = with_escaped(condition);
        assert_eq!(crate::debug_roundtrip(&source).0, source, "{condition}");
    }
}

/// An anchor or a tag on a mapping key belongs to the key: the mapping's column is the first
/// property's, so a plain value's continuation indented past it (and not past the key) continues
/// the value (YAML, and PyYAML).
#[test]
fn properties_on_a_key_are_the_keys_column() {
    for source in [
        "detection:\n  s:\n    &a Image: foo\n      bar\n  condition: s\n",
        "detection:\n  s:\n    !!str Image: foo\n      bar\n  condition: s\n",
        "detection:\n  s:\n    &a !!str Image: foo\n      bar\n    &b User: x\n      y\n  condition: s\n",
        "detection:\n  s:\n    - &a Image: foo\n        bar\n      User: x\n  condition: s\n",
        "a:\n  &x b: c\n    d\n",
    ] {
        assert!(
            parses(source),
            "{source:?}: {:?}",
            syntax_diagnostics(source)
        );
    }
    // A continuation at the key's own column is a key, as before.
    assert!(!parses("a:\n  &x b: c\n  d\n"));
    // The key is a field key: its modifiers are read.
    let source = "detection:\n  s:\n    &a Image|bogus: foo\n      bar\n  condition: s\n";
    assert!(codes_of(source).contains(&codes::SIGMA_UNKNOWN_MODIFIER));
}

/// A quoted key's colon needs no blank after it in a flow mapping, as in JSON: `{"User":b}`.
#[test]
fn a_quoted_key_in_a_flow_mapping_takes_its_colon_without_a_blank() {
    for source in [
        "detection:\n  s: {Image: a, \"User\":b}\n  condition: s\n",
        "detection:\n  s: {'Image':a, \"User\":b}\n  condition: s\n",
        "detection:\n  s: {\"User\":\"b\", Image: a}\n  condition: s\n",
        "a: [{\"b\":c}, {'d':e}]\n",
    ] {
        assert!(
            parses(source),
            "{source:?}: {:?}",
            syntax_diagnostics(source)
        );
    }
    // It is a key: its modifiers are read, and the value is the value.
    let source = "detection:\n  s: {\"Image|bogus\":b}\n  condition: s\n";
    assert!(codes_of(source).contains(&codes::SIGMA_UNKNOWN_MODIFIER));
}

/// What the `re` modifier takes is RE2's syntax, not the `regex` crate's: a brace that is no
/// repetition is a literal, `\Q…\E` quotes, octal and `\C` exist, and a repetition after a
/// repetition, over 1,000 or nested past it, is refused. Each verdict is google-re2's (the library
/// pySigma compiles with), checked against it when this table was written.
#[test]
fn a_regular_expression_is_read_as_re2_reads_it() {
    // RE2 takes these and `regex` does not.
    for pattern in [
        "a{",
        "{a}",
        "a{,3}",
        "a{1,",
        "x{1,2,3}",
        "a{ 1}",
        "a{01}",
        "a{2147483648}",
        r"\101",
        r"\0",
        r"\012",
        r"\Q.*\E",
        r"\Q(unclosed",
        r"a\Q\E*",
        r"\C",
        r"\C+",
        r"\x{10FFFF}",
        r"\x{D800}",
        r"\_\-\ \<\>\%",
        "(?P<n>a)(?P<n>b)",
        "(?<n>a)",
        "(?P<é>a)",
        "(?)",
        "a(?i)+",
        "a(?i)*",
        "^*",
        "[a&&b]",
        "[a[b]]",
        "[]a]",
        "[^]a]",
        "[a-z-9]",
        "[[:alpha:][:^digit:]]",
        r"[\d-z]",
        "a{1000}",
        "(a{10}){100}",
        "(a{500}){2}",
        "(a{2,}){500}",
        "x{0}",
        r"\pL\p{Greek}\p{^Lu}\PN\p{Any}",
    ] {
        assert_eq!(crate::search::regex_error(pattern), None, "{pattern}");
    }
}

/// Only RE2's own script names are scripts (#4299): `regex` also takes ISO aliases (`Latn`),
/// run-together names (`Olditalic`) and scripts newer than RE2's (`Garay`), which RE2 refuses
/// plain, negated and in a class, in these words. Each case is google-re2's answer.
#[test]
fn only_re2s_script_names_are_taken() {
    for name in [
        "Latin",
        "Han",
        "Old_Italic",
        "Tai_Tham",
        "Nko",
        "SignWriting",
        "Greek",
    ] {
        for pattern in [
            format!(r"\p{{{name}}}"),
            format!(r"\p{{^{name}}}"),
            format!(r"\P{{{name}}}"),
            format!(r"[\p{{{name}}}]"),
        ] {
            assert_eq!(crate::search::regex_error(&pattern), None, "{pattern}");
        }
    }
    for name in [
        "Latn",
        "Hani",
        "Olditalic",
        "Taitham",
        "N_Ko",
        "Garay",
        "Signwriting",
        "latin",
        "Qaac",
    ] {
        for (pattern, quoted) in [
            (format!(r"\p{{{name}}}"), format!(r"\p{{{name}}}")),
            (format!(r"\p{{^{name}}}"), format!(r"\p{{^{name}}}")),
            (format!(r"\P{{{name}}}"), format!(r"\P{{{name}}}")),
            (format!(r"[\p{{{name}}}]"), format!(r"\p{{{name}}}")),
        ] {
            assert_eq!(
                crate::search::regex_error(&pattern).as_deref(),
                Some(format!("invalid character class range: {quoted}").as_str()),
                "{pattern}"
            );
        }
    }
    // What a user sees: `sigma_invalid_regex` on the rule.
    let rule = |pattern: &str| {
        format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  s:\n    A|re: '{pattern}'\n  condition: s\n"
        )
    };
    let code = codes::SIGMA_INVALID_REGEX;
    assert_eq!(
        severity_of(&rule(r"\p{Latn}+"), Dialect::Standard, code),
        Some(Severity::Error)
    );
    assert_eq!(
        severity_of(&rule(r"\p{Latin}+"), Dialect::Standard, code),
        None
    );
}

/// The other direction: RE2 refuses these and `regex` does not (or says something else).
#[test]
fn a_regular_expression_re2_refuses_is_refused() {
    for pattern in [
        "a*+",
        "a++",
        "a?+",
        "a**",
        "a*??",
        "a{2}{3}",
        "a{1,}{2}",
        "a{2}*",
        "a{1001}",
        "a{1,1001}",
        "a{1001,}",
        "a{2,1}",
        "(a{1000}){1000}",
        "(a{1000}){2}",
        "(a{500}){3}",
        "(a{2,}){501}",
        "*a",
        "(*)",
        "a|*",
        "{2}",
        "a|{2}",
        "(?i)+",
        "(?=a)",
        "(?!a)",
        "(?<=a)",
        "(?<!a)",
        "(?x)a",
        "(?u)a",
        "(?-)a",
        "(?i-)a",
        "(?i-s-m)a",
        "(?#c)",
        "(?>a)",
        "(?P=n)",
        "(?P<>a)",
        "(?P<a-b>a)",
        r"\1",
        r"(a)\1",
        r"\78",
        r"\8",
        r"\E",
        r"\Z",
        r"\G",
        r"\e",
        r"\u0041",
        r"\x4",
        r"\x{}",
        r"\x{110000}",
        r"\pX",
        r"\p{IsLatin}",
        r"\p{Letter}",
        r"[\b]",
        r"[\C]",
        r"[a-\d]",
        "[b-a]",
        "[a--b]",
        "[[:foo:]]",
        "[a",
        "[]",
        "(a",
        "a)",
        "(?i:a",
        "a\\",
    ] {
        assert!(
            crate::search::regex_error(pattern).is_some(),
            "{pattern} is refused"
        );
    }
}

/// The groups are on a stack of the heap's: a pattern nested thousands deep is not the call
/// stack's, and `regex`'s own nesting limit is not a fault of the pattern.
#[test]
fn a_deeply_nested_regular_expression_is_neither_an_overflow_nor_an_error() {
    let deep = format!("{}a{}", "(".repeat(5000), ")".repeat(5000));
    assert_eq!(crate::search::regex_error(&deep), None);
    assert!(crate::search::regex_error(&format!("{}a", "(".repeat(5000))).is_some());
}

/// RE2 quotes the whole pattern in an unclosed-group error: the message shows its start.
#[test]
fn a_regular_expression_error_quotes_a_bounded_start_of_the_pattern() {
    let message = crate::search::regex_error(&format!("({}", "a".repeat(5000))).expect("refused");
    assert!(message.starts_with("missing ): (aaa"), "{message}");
    assert!(message.chars().count() < 80, "{message}");
}

/// `'…'` is the kernel's `Escape::Doubled` scan: a `''` pair is a quote, a backslash is a byte,
/// and a quote that closes nowhere takes the rest of the text, once.
#[test]
fn single_quoted_scalars_are_the_kernels_doubled_scan() {
    let kinds = |text: &str| {
        crate::debug_lex(text)
            .into_iter()
            .map(|(kind, range)| (kind, text.get(range).unwrap_or_default().to_owned()))
            .filter(|(kind, _)| matches!(kind, K::SQUOTED | K::UNCLOSED_QUOTED))
            .collect::<Vec<_>>()
    };
    let squoted = |s: &str| (K::SQUOTED, s.to_owned());
    assert_eq!(kinds("a: 'it''s'\n"), [squoted("'it''s'")]);
    assert_eq!(kinds("a: 'C:\\'\n"), [squoted("'C:\\'")]);
    assert_eq!(kinds("a: ''\n"), [squoted("''")]);
    assert_eq!(kinds("a: ''''\n"), [squoted("''''")]);
    assert_eq!(kinds("a: 'x'''\n"), [squoted("'x'''")]);
    assert_eq!(kinds("a: 'x' 'y'\n"), [squoted("'x'"), squoted("'y'")]);
    // A pair that never closes: one token to the end, whatever follows.
    let text = format!("a: 'x{}", "''".repeat(1000));
    assert_eq!(
        kinds(&text),
        [(
            K::UNCLOSED_QUOTED,
            text.get(3..).unwrap_or_default().to_owned()
        )]
    );
    let rest = "a: 'x ''y\nb: z\n";
    assert_eq!(
        kinds(rest),
        [(
            K::UNCLOSED_QUOTED,
            rest.get(3..).unwrap_or_default().to_owned()
        )]
    );
    // A string runs over line breaks, as YAML's does: the next line's quote closes it.
    let two = "a: 'x ''y\nb: 'z'\n";
    assert_eq!(kinds(two), [squoted("'x ''y\nb: '")]);
}

/// The character loop `has_wildcard` and `split_wildcards` were before the byte loops: a backslash
/// takes the character after it.
fn bare_wildcards_by_characters(text: &str) -> Vec<usize> {
    let mut found = Vec::new();
    let mut escaped = false;
    for (i, c) in text.char_indices() {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c == '*' || c == '?' {
            found.push(i);
        }
    }
    found
}

#[test]
fn a_wildcard_is_a_star_or_a_question_mark_after_an_even_run_of_backslashes() {
    use crate::wildcard::{has_wildcard, wildcards};
    for (text, at) in [
        ("*", vec![0]),
        ("a?b", vec![1]),
        ("\\*", vec![]),
        ("\\?", vec![]),
        ("\\\\*", vec![2]),
        ("\\\\\\*", vec![]),
        ("\\\\\\\\?", vec![4]),
        ("\\a*", vec![2]),
        ("a\\", vec![]),
        ("é*é?", vec![2, 5]),
        ("\\é*", vec![3]),
        ("**", vec![0, 1]),
        ("", vec![]),
    ] {
        assert_eq!(wildcards(text), at, "{text:?}");
        assert_eq!(has_wildcard(text), !at.is_empty(), "{text:?}");
    }
}

#[test]
fn the_byte_loops_read_what_the_character_loop_did() {
    use crate::wildcard::{has_wildcard, wildcards};
    let pieces = ["*", "?", "\\", "a", "é", "日", "\u{1F600}", "\\\\", " "];
    let mut texts = vec![String::new()];
    let mut layer = vec![String::new()];
    for _ in 0..6 {
        layer = layer
            .iter()
            .flat_map(|s| pieces.iter().map(move |p| format!("{s}{p}")))
            .collect();
        texts.extend(layer.iter().cloned());
    }
    for text in texts {
        let want = bare_wildcards_by_characters(&text);
        assert_eq!(has_wildcard(&text), !want.is_empty(), "{text:?}");
        assert_eq!(wildcards(&text), want, "{text:?}");
    }
}

/// A lexer that does not tile gets the source as one error token, and the count says so: the
/// test above would fail.
#[test]
fn the_gate_replaces_lexemes_that_do_not_tile_and_counts_it() {
    crate::lexer::reset_repairs();
    let source = "a: b\n";
    let input = crate::lexer::gated(source, Vec::new(), crate::parser::GRAMMAR);
    assert_eq!(crate::lexer::repairs(), 1);
    let [only] = input.lexemes() else {
        panic!("one lexeme: {:?}", input.lexemes());
    };
    assert_eq!(only.kind, K::ERROR_TOKEN.raw());
    assert_eq!(usize::from(only.range.end()), source.len());
}

#[test]
fn the_engine_highlights_and_hovers_as_the_crate_does() {
    use opentide_highlight::{HighlightSpec, QueryEngine, Setting};
    let engine = crate::Engine;
    let spec = HighlightSpec::shared().expect("the shared highlight spec");
    let tokens = engine.highlight(RULE);
    assert_eq!(tokens, crate::highlight(spec, RULE));
    let first = tokens.first().expect("a token");
    assert_eq!((first.span.start, first.span.end), (0, 5));
    assert_eq!(first.capture, "property");
    let at = RULE.find("logsource").expect("the key") + 1;
    let hovered = engine.hover(RULE, at, &Setting::default());
    assert_eq!(hovered, crate::hover(RULE, at, Dialect::Standard));
    assert!(hovered.is_some_and(|text| text.contains("logsource")));
}

#[test]
fn the_engine_completes_as_the_crate_does_under_the_platforms_dialect() {
    use opentide_highlight::{QueryEngine, Setting};
    let source = "title: t\nstatus: ";
    let items = crate::Engine.completions(source, source.len(), &Setting::default());
    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    assert_eq!(
        labels,
        [
            "stable",
            "test",
            "experimental",
            "deprecated",
            "unsupported"
        ]
    );
    assert_eq!(
        items,
        crate::completions(source, source.len(), Dialect::Standard)
    );
    // The platform picks the dialect: only the standard one has Sysmon as a service.
    let source = "title: t\nlogsource:\n  product: windows\n  service: ";
    let offers = |platform: &str| {
        let setting = Setting {
            platform,
            ..Setting::default()
        };
        crate::Engine
            .completions(source, source.len(), &setting)
            .iter()
            .map(|i| i.label.clone())
            .collect::<Vec<_>>()
    };
    assert!(offers("splunk").iter().any(|l| l == "sysmon"));
    let harfanglab = offers("harfanglab");
    assert!(harfanglab.iter().any(|l| l == "security"), "{harfanglab:?}");
    assert!(!harfanglab.iter().any(|l| l == "sysmon"), "{harfanglab:?}");
}

#[test]
fn a_filter_without_rules_is_reported() {
    let source = "title: f\nlogsource:\n  product: windows\nfilter:\n  condition: x\n";
    let missing: Vec<String> = crate::findings(source, Dialect::Standard)
        .into_iter()
        .filter(|f| f.code == codes::SIGMA_MISSING_ATTRIBUTE)
        .map(|f| f.message)
        .collect();
    assert_eq!(missing, ["the filter has no `filter.rules`"]);
}

#[test]
fn a_document_that_is_no_mapping_is_reported_at_its_value() {
    for source in ["- a\n", "a\n"] {
        let found: Vec<(&str, String, &str)> = crate::findings(source, Dialect::Standard)
            .into_iter()
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.code, f.message, at)
            })
            .collect();
        assert_eq!(
            found,
            [(
                codes::SIGMA_ATTRIBUTE_TYPE,
                "a Sigma document is a mapping of attributes (title, logsource, detection, ...)"
                    .to_owned(),
                source.trim_end()
            )],
            "{source:?}"
        );
    }
}

/// The text of `span` in `source`, empty when it is not on a character boundary.
fn text_at(source: &str, span: opentide_core::ByteSpan) -> &str {
    source.get(span.start..span.end).unwrap_or("")
}

/// A rule whose `selection`, `filter` and `other` are all defined, with this condition.
fn upper_rule(condition: &str) -> String {
    format!(
        "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  sel1:\n    Image: b\n  sel2:\n    CommandLine: d\n  sel3:\n    ParentImage: f\n  condition: {condition}\n"
    )
}

/// The kinds of the condition's expression nodes and keyword tokens, in order.
fn condition_kinds(condition: &str) -> Vec<K> {
    let (root, parse) = crate::parser::parse(&upper_rule(condition));
    assert!(parse.errors.is_empty(), "{condition}: {:?}", parse.errors);
    root.descendants_with_tokens()
        .map(|e| e.kind())
        .filter(|k| {
            matches!(
                k,
                K::OR_EXPR | K::AND_EXPR | K::NOT_EXPR | K::AND_KW | K::OR_KW | K::NAME_REF
            )
        })
        .collect()
}

/// HarfangLab's tenant reads `AND` and `OR` between two operands (6.3.25): no finding at all.
#[test]
fn harfanglab_reads_upper_case_and_and_or_between_operands() {
    for condition in [
        "sel1 AND sel2 and sel3",
        "sel1 OR sel2 or sel3",
        "(sel1 AND sel2) OR sel3",
        "sel1 and sel2 OR sel3",
        "sel1 AND not sel2 AND not sel3",
        "sel1 AND (sel2 OR sel3)",
    ] {
        let found = crate::analyze(&upper_rule(condition), Dialect::HarfangLab).diagnostics;
        assert!(found.is_empty(), "{condition}: {found:?}");
    }
}

/// An upper-case keyword is the same node as the lower-case one, with the same precedence.
#[test]
fn an_upper_case_keyword_builds_the_lower_case_tree() {
    assert_eq!(
        condition_kinds("sel1 AND sel2"),
        condition_kinds("sel1 and sel2")
    );
    assert_eq!(
        condition_kinds("sel1 OR sel2"),
        condition_kinds("sel1 or sel2")
    );
    // `or` binds looser than `and`: an OR_EXPR over an AND_EXPR.
    assert_eq!(
        condition_kinds("sel1 OR sel2 AND sel3"),
        [
            K::OR_EXPR,
            K::NAME_REF,
            K::OR_KW,
            K::AND_EXPR,
            K::NAME_REF,
            K::AND_KW,
            K::NAME_REF
        ]
    );
    assert_eq!(
        condition_kinds("sel1 AND sel2 OR sel3"),
        [
            K::OR_EXPR,
            K::AND_EXPR,
            K::NAME_REF,
            K::AND_KW,
            K::NAME_REF,
            K::OR_KW,
            K::NAME_REF
        ]
    );
}

/// The standard dialect refuses each upper-case keyword once, at its span; lower case is as it was.
#[test]
fn standard_refuses_upper_case_keywords_at_their_span() {
    // The first upper-case keyword of the document, alone: it breaks the document.
    for (condition, word, lower, at) in [
        ("sel1 AND sel2 and sel3", "AND", "and", 5),
        ("sel1 OR sel2 or sel3", "OR", "or", 5),
        ("(sel1 AND sel2) OR sel3", "AND", "and", 6),
        ("sel1 and sel2 OR sel3", "OR", "or", 14),
        ("sel1 AND sel2 AND sel3", "AND", "and", 5),
        ("sel1 OR sel2 AND sel3", "OR", "or", 5),
        ("sel1 AND sel2 OR sel1", "AND", "and", 5),
    ] {
        let source = upper_rule(condition);
        let found = crate::analyze(&source, Dialect::Standard).diagnostics;
        assert_eq!(found.len(), 1, "{condition}: {found:?}");
        let d = &found[0];
        assert_eq!(d.code, codes::SIGMA_PARSE_ERROR, "{condition}");
        assert_eq!(d.severity, Severity::Error, "{condition}");
        assert_eq!(
            d.message,
            format!(
                "`{word}` is not a keyword in standard Sigma: pySigma's keywords are lower case, write `{lower}`"
            ),
            "{condition}"
        );
        let findings = crate::findings(&source, Dialect::Standard);
        assert_eq!(findings.len(), 1, "{condition}: {findings:?}");
        let start = source
            .find("condition: ")
            .map(|c| c + "condition: ".len() + at);
        assert_eq!(Some(findings[0].span.start), start, "{condition}");
        assert_eq!(text_at(&source, findings[0].span), word, "{condition}");
    }
    let source = upper_rule("sel1 and sel2 or sel3");
    assert!(
        crate::analyze(&source, Dialect::Standard)
            .diagnostics
            .is_empty()
    );
}

/// Under `standard` an upper-case keyword breaks its document as a syntax error does: no other
/// check of it runs (an unknown or unused identifier, a repeated key before the keyword), and
/// the next document is still checked.
#[test]
fn an_upper_case_keyword_breaks_its_document_alone() {
    let broken = "title: t\ntitle: u\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  sel1:\n    Image: b\n  sel2:\n    CommandLine: d\n  condition: sel1 AND missing\n";
    let found = crate::analyze(broken, Dialect::Standard).diagnostics;
    let codes_found: Vec<_> = found.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes_found, [codes::SIGMA_PARSE_ERROR], "{found:?}");
    // HarfangLab reads the keyword, and the document's other checks run.
    let harfanglab = crate::analyze(broken, Dialect::HarfangLab).diagnostics;
    let harfanglab: Vec<_> = harfanglab.iter().map(|d| d.code.as_str()).collect();
    assert!(
        harfanglab.contains(&codes::SIGMA_UNKNOWN_IDENTIFIER),
        "{harfanglab:?}"
    );
    assert!(
        !harfanglab.contains(&codes::SIGMA_PARSE_ERROR),
        "{harfanglab:?}"
    );
    // The next document is checked: its unknown identifier is reported.
    let two = format!("{broken}---\n{}", broken.replace(" AND ", " and "));
    let found = crate::analyze(&two, Dialect::Standard).diagnostics;
    let found: Vec<_> = found.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(found.first(), Some(&codes::SIGMA_PARSE_ERROR), "{found:?}");
    assert_eq!(
        found
            .iter()
            .filter(|c| **c == codes::SIGMA_PARSE_ERROR)
            .count(),
        1,
        "{found:?}"
    );
    assert!(
        found.contains(&codes::SIGMA_UNKNOWN_IDENTIFIER),
        "{found:?}"
    );
    assert!(found.contains(&codes::SIGMA_DUPLICATE_KEY), "{found:?}");
    // The document before it keeps its findings, the walk's own (a repeated key) among them.
    let checked = broken.replace(" AND ", " and ");
    for source in [
        format!("{checked}---\n{broken}"),
        format!("{checked}---\n{checked}---\n{broken}"),
    ] {
        let documents = source.matches("---").count();
        let found = crate::analyze(&source, Dialect::Standard).diagnostics;
        let count = |code: &str| found.iter().filter(|d| d.code == code).count();
        assert_eq!(count(codes::SIGMA_PARSE_ERROR), 1, "{found:?}");
        assert_eq!(count(codes::SIGMA_DUPLICATE_KEY), documents, "{found:?}");
        assert_eq!(
            count(codes::SIGMA_UNKNOWN_IDENTIFIER),
            documents,
            "{found:?}"
        );
    }
}

/// A missing operand names the operator as written.
#[test]
fn a_missing_operand_names_the_operator_as_written() {
    for (condition, word) in [
        ("sel1 AND", "AND"),
        ("sel1 and", "and"),
        ("sel1 OR", "OR"),
        ("sel1 or", "or"),
    ] {
        let (_, parse) = crate::parser::parse(&upper_rule(condition));
        let messages: Vec<_> = parse.errors.iter().map(|e| e.message.as_str()).collect();
        let expected = format!("expected a condition after `{word}`");
        assert!(
            messages.contains(&expected.as_str()),
            "{condition}: {messages:?}"
        );
    }
}

/// A quoted condition's escaped upper-case word is the same keyword.
#[test]
fn an_escaped_upper_case_keyword_is_a_keyword() {
    let condition = "\"sel1 \\x41ND sel2 \\x6Fr sel3\"";
    assert_eq!(
        condition_kinds(condition),
        condition_kinds("sel1 and sel2 or sel3")
    );
    let source = upper_rule(condition);
    let found = crate::findings(&source, Dialect::Standard);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, codes::SIGMA_PARSE_ERROR);
    assert_eq!(text_at(&source, found[0].span), "\\x41ND");
    assert!(
        crate::findings(&source, Dialect::HarfangLab).is_empty(),
        "harfanglab"
    );
}

/// In an operand position `AND` and `OR` are identifiers, in both dialects.
#[test]
fn an_upper_case_word_in_an_operand_position_is_a_name() {
    for dialect in [Dialect::Standard, Dialect::HarfangLab] {
        for condition in [
            "AND",
            "OR",
            "not AND",
            "AND and OR",
            "AND or OR",
            "1 of AND*",
        ] {
            let source = format!(
                "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  AND:\n    Image: b\n  OR:\n    CommandLine: d\n  AND2:\n    ParentImage: f\n  condition: {condition}\n"
            );
            let found: Vec<_> = crate::findings(&source, dialect)
                .into_iter()
                .filter(|f| f.code != codes::SIGMA_UNUSED_IDENTIFIER)
                .collect();
            assert!(found.is_empty(), "{dialect:?} {condition}: {found:?}");
            assert!(crate::parses(&source), "{dialect:?} {condition}");
        }
        // The identifier named `AND` is the one used.
        let source = "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  AND:\n    Image: b\n  condition: AND\n";
        let found = crate::findings(source, dialect);
        assert!(found.is_empty(), "{dialect:?}: {found:?}");
    }
}

/// An identifier that an upper-case keyword joins is checked as one joined by the lower case:
/// unknown and unused names are found in HarfangLab.
#[test]
fn harfanglab_checks_the_operands_of_an_upper_case_keyword() {
    let codes_of = |condition: &str| -> Vec<(&'static str, String)> {
        let source = upper_rule(condition);
        crate::findings(&source, Dialect::HarfangLab)
            .into_iter()
            .map(|f| (f.code, text_at(&source, f.span).to_owned()))
            .collect()
    };
    assert_eq!(codes_of("sel1 AND missing"), codes_of("sel1 and missing"));
    assert_eq!(
        codes_of("sel1 AND missing"),
        [
            (codes::SIGMA_UNKNOWN_IDENTIFIER, "missing".to_owned()),
            (codes::SIGMA_UNUSED_IDENTIFIER, "sel2".to_owned()),
            (codes::SIGMA_UNUSED_IDENTIFIER, "sel3".to_owned()),
        ]
    );
    assert_eq!(codes_of("sel1 OR sel2"), codes_of("sel1 or sel2"));
    assert_eq!(codes_of("sel1 OR sel2 OR sel3"), []);
}

/// Only `AND` and `OR`, exactly: `And`, `Or`, `NOT` stay what they were, in both dialects.
#[test]
fn only_the_exact_upper_case_and_and_or_are_keywords() {
    for dialect in [Dialect::Standard, Dialect::HarfangLab] {
        for condition in [
            "sel1 And sel2",
            "sel1 aND sel2",
            "sel1 Or sel2",
            "sel1 and NOT sel2",
            "NOT sel1",
            "sel1 oR sel2",
        ] {
            let found = crate::analyze(&upper_rule(condition), dialect).diagnostics;
            assert_eq!(found.len(), 1, "{dialect:?} {condition}: {found:?}");
            assert_eq!(found[0].code, codes::SIGMA_PARSE_ERROR, "{condition}");
            assert!(
                found[0].message.contains("unexpected in a condition"),
                "{condition}: {}",
                found[0].message
            );
        }
    }
}

/// The upper-case keyword is highlighted as a keyword.
#[test]
fn an_upper_case_keyword_is_highlighted_as_a_keyword() {
    let source = upper_rule("sel1 AND sel2 OR sel3");
    let captures = crate::highlight_captures(&source);
    for word in ["AND", "OR"] {
        let at = source.find(word).expect("word");
        assert!(
            captures.iter().any(|(span, c)| span.start == at
                && span.end == at + word.len()
                && *c == "keyword"),
            "{word}: {captures:?}"
        );
    }
}

#[test]
fn the_engine_reads_the_dialect_from_the_platform() {
    use opentide_highlight::{QueryEngine, Setting};
    let source = "title: t\nlogsource:\n  product: 12\n  category: process_creation\ndetection:\n  sel:\n    Image: x\n  condition: sel\n";
    let codes = |diagnostics: &[opentide_core::Diagnostic]| {
        diagnostics
            .iter()
            .map(|d| d.code.clone())
            .collect::<Vec<_>>()
    };
    let setting = Setting {
        platform: "harfanglab",
        ..Setting::default()
    };
    let result = crate::Engine.analyze_for(source, &setting);
    assert_eq!(
        codes(&result.diagnostics),
        ["sigma_unknown_logsource", "sigma_attribute_type"]
    );
    assert_eq!(
        codes(&result.diagnostics),
        codes(&crate::analyze(source, Dialect::HarfangLab).diagnostics)
    );
    assert!(!result.tokens.is_empty());
}

#[test]
fn the_regex_check_takes_a_valid_pattern_and_names_an_invalid_ones_error() {
    assert_eq!(crate::debug_regex("a+b"), None);
    assert_eq!(crate::debug_regex("(a").as_deref(), Some("missing ): (a"));
}

#[test]
fn a_log_source_name_that_is_not_a_string_selects_nothing() {
    let source = "title: t\nlogsource:\n  product: null\n  category: process_creation\ndetection:\n  sel:\n    Image: x\n  condition: sel\n";
    let at = source.find("Image").map_or(0, |i| i + 1);
    assert_eq!(
        crate::hover(source, at, Dialect::Standard).as_deref(),
        Some("**`Image`** · field of `process_creation`\n\nFull path of the process image.")
    );
    assert!(crate::findings(source, Dialect::Standard).is_empty());
}

#[test]
fn a_scalars_value_is_its_text_past_its_anchor_and_tag() {
    for level in ["&x high", "!!str high", "&x !!str high"] {
        let source = format!(
            "title: t\nlogsource:\n  category: process_creation\ndetection:\n  sel:\n    Image: x\n  condition: sel\nlevel: {level}\n"
        );
        let found = crate::findings(&source, Dialect::Standard);
        assert!(found.is_empty(), "{level}: {found:?}");
    }
}

/// The documents after a broken one are checked, each by its own place in the file.
#[test]
fn the_document_after_a_broken_one_is_checked() {
    let source = "title: a\n]\n---\ntitle: b\n";
    let found: Vec<_> = crate::findings(source, Dialect::Standard)
        .into_iter()
        .map(|f| (f.code, f.message, f.span.start))
        .collect();
    let second = source.find("title: b").unwrap_or(0);
    assert_eq!(
        found,
        [
            (
                codes::SIGMA_MISSING_ATTRIBUTE,
                "the rule has no `logsource`, which the specification requires".to_owned(),
                second
            ),
            (
                codes::SIGMA_MISSING_ATTRIBUTE,
                "the rule has no `detection`, which the specification requires".to_owned(),
                second
            ),
        ]
    );
}

/// A mapping in a field's value is no field of the search identifier: its key is not checked as
/// one (the value's type is reported instead).
#[test]
fn a_field_key_inside_a_fields_value_is_no_field() {
    let source = "title: t\nlogsource:\n  product: linux\ndetection:\n  selection:\n    a:\n      b|bogus: c\n  condition: selection\n";
    let found = codes_of(source);
    assert!(!found.contains(&codes::SIGMA_UNKNOWN_MODIFIER), "{found:?}");
    assert!(found.contains(&codes::SIGMA_ATTRIBUTE_TYPE), "{found:?}");
    // The same key as a field of the identifier is one.
    let field = "title: t\nlogsource:\n  product: linux\ndetection:\n  selection:\n    b|bogus: c\n  condition: selection\n";
    assert!(codes_of(field).contains(&codes::SIGMA_UNKNOWN_MODIFIER));
}

/// The names of a Sigma 1 aggregation are no references to search identifiers.
#[test]
fn an_aggregations_names_are_not_identifiers() {
    let source = "title: t\nlogsource:\n  product: linux\ndetection:\n  selection:\n    a: b\n  condition: selection | count(foo) by bar > 3\n";
    assert_eq!(codes_of(source), [codes::SIGMA_AGGREGATION]);
    // `near` takes a condition: its names are still the aggregation's.
    let source = "title: t\nlogsource:\n  product: linux\ndetection:\n  selection:\n    a: b\n  condition: selection | near unknown\n";
    assert_eq!(codes_of(source), [codes::SIGMA_AGGREGATION]);
}

/// The pieces of `source`'s highlight from `from` on: each its text and capture.
fn pieces(source: &str, from: &str) -> Vec<(String, &'static str)> {
    let start = source.find(from).unwrap_or(0);
    crate::highlight_captures(source)
        .into_iter()
        .filter(|(span, _)| span.start >= start)
        .map(|(span, capture)| {
            (
                source.get(span.start..span.end).unwrap_or("?").to_owned(),
                capture,
            )
        })
        .collect()
}

/// A value of a field with the modifier `re` is a regular expression: its `*` is no wildcard.
/// Any other modifier, or a field named `re`, leaves the wildcards.
#[test]
fn a_regular_expressions_star_is_no_wildcard() {
    let owned = |v: &[(&str, &'static str)]| -> Vec<(String, &'static str)> {
        v.iter().map(|(t, c)| ((*t).to_owned(), *c)).collect()
    };
    let source = "detection:\n  s:\n    a|re: 'a*b'\n";
    assert_eq!(pieces(source, "'a"), owned(&[("'a*b'", "string")]));
    let source = "detection:\n  s:\n    a|contains: 'a*b'\n";
    assert_eq!(
        pieces(source, "'a"),
        owned(&[("'a", "string"), ("*", "operator"), ("b'", "string")])
    );
    let source = "detection:\n  s:\n    re: 'a*b'\n";
    assert_eq!(
        pieces(source, "'a"),
        owned(&[("'a", "string"), ("*", "operator"), ("b'", "string")])
    );
}

/// The pattern of an `of` selector has its wildcards highlighted as operators.
#[test]
fn a_selectors_wildcard_is_an_operator() {
    let source = "detection:\n  condition: 1 of sel*x\n";
    assert_eq!(
        pieces(source, "sel"),
        [
            ("sel".to_owned(), "constant"),
            ("*".to_owned(), "operator"),
            ("x".to_owned(), "constant")
        ]
    );
}

/// A field key is cut into its name and modifiers after YAML reads its escapes, as pySigma
/// does (opentide#4331): `"Image|\x65ndswith"` is `Image|endswith`, and an escaped pipe
/// (`\x7c`) separates two pieces. A single-quoted key reads its doubled quotes the same way.
#[test]
fn a_field_keys_escapes_are_read_before_it_is_cut() {
    let messages = |key: &str| -> Vec<(&'static str, String)> {
        let source = format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  sel:\n    {key}: a\n  condition: sel\n"
        );
        crate::findings(&source, Dialect::Standard)
            .into_iter()
            .map(|f| (f.code, f.message))
            .collect()
    };
    let plain = messages("Image|endswith");
    for key in [
        "\"Image|\\x65ndswith\"",
        "\"Image\\x7cendswith\"",
        "\"\\u0049mage|endswith\"",
        "!!str \"Image|\\x65ndswith\"",
        "&k \"Image\\x7cendswith\"",
    ] {
        assert_eq!(messages(key), plain, "{key}");
    }
    let unknown = |name: &str| {
        vec![(
            codes::SIGMA_UNKNOWN_MODIFIER,
            format!("`{name}` is not a Sigma modifier"),
        )]
    };
    let bogus = messages("Image|bogus");
    assert_eq!(
        bogus
            .iter()
            .filter(|(c, _)| *c == codes::SIGMA_UNKNOWN_MODIFIER)
            .cloned()
            .collect::<Vec<_>>(),
        unknown("bogus")
    );
    assert_eq!(messages("\"Image|\\x62ogus\""), bogus);
    // A single-quoted key reads `''` as one quote, and no backslash escape.
    let quoted = messages("'Image|ends''with'");
    assert!(quoted.contains(&unknown("ends'with")[0]), "{quoted:?}");
    let backslash = messages("'Image|\\x65ndswith'");
    assert!(
        backslash.contains(&unknown("\\x65ndswith")[0]),
        "{backslash:?}"
    );
    // A plain key reads no escape either.
    let plain_backslash = messages("Image|\\x65ndswith");
    assert!(
        plain_backslash.contains(&unknown("\\x65ndswith")[0]),
        "{plain_backslash:?}"
    );
}

/// The tokens of an escaped field key cover the characters they came from: `\x7c` is the pipe.
#[test]
fn an_escaped_field_keys_pieces_cover_their_source() {
    let source = "detection:\n  s:\n    \"Image\\x7c\\x65ndswith\": a\n";
    assert_eq!(
        pieces(source, "\"Image"),
        [
            ("\"".to_owned(), "variable"),
            ("Image".to_owned(), "variable"),
            ("\\x7c".to_owned(), "operator.pipe"),
            ("\\x65ndswith".to_owned(), "function"),
            ("\"".to_owned(), "variable"),
            (":".to_owned(), "punctuation.delimiter"),
            ("a".to_owned(), "string"),
        ]
    );
    // An escaped `re` modifier makes the value a regular expression: its `*` is no wildcard.
    let source = "detection:\n  s:\n    \"a|\\x72e\": 'a*b'\n";
    assert_eq!(pieces(source, "'a"), [("'a*b'".to_owned(), "string")]);
}

/// A field key's name is read with its escapes too: it is checked against the log source's
/// fields as the name it spells, and two spellings of one key are one key, as PyYAML reads them.
#[test]
fn an_escaped_field_name_is_the_field_it_spells() {
    let field_findings = |keys: &[&str]| -> Vec<(&'static str, String)> {
        let mut source = String::from(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  sel:\n",
        );
        for key in keys {
            source.push_str(&format!("    {key}: a\n"));
        }
        source.push_str("  condition: sel\n");
        crate::findings(&source, Dialect::Standard)
            .into_iter()
            .filter(|f| [codes::SIGMA_UNKNOWN_FIELD, codes::SIGMA_DUPLICATE_KEY].contains(&f.code))
            .map(|f| (f.code, f.message))
            .collect()
    };
    assert_eq!(field_findings(&["\"\\x49mage|endswith\""]), []);
    assert_eq!(
        field_findings(&["\"Bogus\\x7cendswith\""]),
        [(
            codes::SIGMA_UNKNOWN_FIELD,
            "`Bogus` is not a field of the windows process_creation log source".to_owned()
        )]
    );
    assert_eq!(
        field_findings(&["Image|endswith", "\"Image|\\x65ndswith\""]),
        field_findings(&["Image|endswith", "Image|endswith"])
    );
    assert_eq!(
        field_findings(&["Image|endswith", "\"Image|\\x65ndswith\""])
            .iter()
            .filter(|(c, _)| *c == codes::SIGMA_DUPLICATE_KEY)
            .count(),
        1
    );
}

/// Every spelling of null is no condition, as PyYAML reads it (opentide#4354): one finding on the
/// null, and no search identifier is looked up by its word. Quoted, tagged a string or beside other
/// words, it is one.
#[test]
fn a_null_condition_is_no_identifier() {
    let found = |condition: &str| -> Vec<(String, String)> {
        let source = format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  sel:\n    a: 1\n  condition: {condition}\n"
        );
        crate::findings(&source, Dialect::Standard)
            .into_iter()
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (format!("{}: {}", f.code, f.message), at.to_owned())
            })
            .collect()
    };
    let not_null = "sigma_attribute_type: `condition` is a string, or a list of strings, not null";
    let item = "sigma_attribute_type: a condition is a string";
    for null in ["~", "null", "Null", "NULL"] {
        let on = |message: &str| vec![(message.to_owned(), null.to_owned())];
        assert_eq!(found(null), on(not_null), "{null}");
        assert_eq!(found(&format!("&a {null}")), on(not_null), "{null}");
        assert_eq!(found(&format!("[{null}]")), on(item), "{null}");
        assert_eq!(found(&format!("[sel, {null}]")), on(item), "{null}");
        assert_eq!(
            found(&format!("\n    - sel\n    - {null}")),
            on(item),
            "{null}"
        );
    }
    // An item of nothing is a null too, each reported on its dash.
    assert_eq!(
        found("\n    - sel\n    -"),
        [(item.to_owned(), "-".to_owned())]
    );
    assert_eq!(
        found("\n    -\n    -"),
        vec![(item.to_owned(), "-".to_owned()); 2]
    );
    // `!!null` makes a null of any scalar, and `!` leaves one a null.
    for (null, at) in [
        ("!!null null", "null"),
        ("!!null ~", "~"),
        ("! null", "null"),
        ("! ~", "~"),
    ] {
        let on = |message: &str| vec![(message.to_owned(), at.to_owned())];
        assert_eq!(found(null), on(not_null), "{null}");
        assert_eq!(found(&format!("[sel, {null}]")), on(item), "{null}");
    }
    assert_eq!(found("!!null sel").len(), 1, "{:?}", found("!!null sel"));
    assert_eq!(found("! sel"), []);
    let unknown = |word: &str| {
        vec![
            (
                format!(
                    "sigma_unknown_identifier: the condition names `{word}`, which `detection` does not define"
                ),
                word.to_owned(),
            ),
            (
                "sigma_unused_identifier: no condition uses the search identifier `sel`".to_owned(),
                "sel".to_owned(),
            ),
        ]
    };
    for (condition, word) in [
        ("\"null\"", "null"),
        ("'NULL'", "NULL"),
        ("!!str null", "null"),
        ("nULL", "nULL"),
        ("[\"null\"]", "null"),
        ("|\n    null", "null"),
    ] {
        assert_eq!(found(condition), unknown(word), "{condition}");
    }
    assert_eq!(
        found("null or sel"),
        unknown("null").get(..1).unwrap_or_default()
    );
    // A search identifier of that name is found by the quoted word.
    let source = "title: t\nlogsource:\n  product: linux\ndetection:\n  \"null\":\n    a: 1\n  condition: \"null\"\n";
    assert_eq!(crate::findings(source, Dialect::Standard), []);
}

/// The null of a condition is coloured as any other null.
#[test]
fn a_null_condition_is_coloured_as_a_null() {
    for null in ["~", "null"] {
        let source = format!("detection:\n  condition: {null}\n");
        let last = crate::highlight_captures(&source).pop();
        assert_eq!(
            last.map(|(span, capture)| (span.start..span.end, capture)),
            Some((24..24 + null.len(), "constant")),
            "{null}"
        );
    }
}

/// The pieces of a field key or a condition cut from a double-quoted scalar tile it, whatever its
/// escapes, and together read as the scalar does (opentide#4354): an escaped line break, which
/// stands for no character, is in the piece before it, or in the first.
#[test]
fn the_pieces_of_an_escaped_scalar_tile_it_and_read_as_it() {
    let read = |body: &str| {
        crate::model::unquote(crate::SyntaxKind::DQUOTED, &format!("\"{body}\"")).into_owned()
    };
    for body in [
        "a\\\n  b",
        "\\\n  a",
        "a\\\r\n  ",
        "a\\\n|re",
        "a|\\\n  re",
        "a\\\n\n  |re",
        "\\\n\n  a",
        "\\\n",
        "\\\n \t",
        "\\\n\\\n",
        "\\\u{2028} a\\Lb",
        "a\\_\\N\\U0001F600|\\x72e",
        "\\\n\\x7c",
    ] {
        for source in [
            format!("detection: {{s: {{\"{body}\": 1}}}}\n"),
            format!("detection:\n  condition: \"{body}\"\n"),
        ] {
            for lexing in crate::debug_lexings(&source) {
                let mut end = 0;
                for (kind, range) in lexing {
                    assert_eq!(range.start, end, "{source:?}: {kind:?}");
                    end = range.end;
                }
                assert_eq!(end, source.len(), "{source:?}");
            }
        }
        let source = format!("detection: {{s: {{\"{body}\": 1}}}}\n");
        let (root, _) = crate::debug_syntax(&source);
        let pieces: String = root
            .descendants_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|t| {
                t.parent()
                    .is_some_and(|p| p.kind() == crate::SyntaxKind::FIELD_KEY)
                    && t.kind() != crate::SyntaxKind::QUOTE
            })
            .map(|t| read(t.text()))
            .collect();
        assert_eq!(pieces, read(body), "{body:?}");
    }
}

/// A condition folded with escaped line breaks is the condition it spells, and each name is
/// reported where it stands.
#[test]
fn a_condition_folded_with_escaped_line_breaks_is_read() {
    let source = "title: t\nlogsource:\n  product: linux\ndetection:\n  sel:\n    a: 1\n  condition: \"\\\n    s\\\n    el a\\\n    nd \\x6eope\"\n";
    let (diagnostics, tokens) = {
        let r = crate::analyze(source, Dialect::Standard);
        (r.diagnostics, r.tokens)
    };
    let found: Vec<(&str, &str)> = diagnostics
        .iter()
        .map(|d| (d.code.as_ref(), d.message.as_str()))
        .collect();
    assert_eq!(
        found,
        [(
            "sigma_unknown_identifier",
            "the condition names `nope`, which `detection` does not define"
        )]
    );
    assert_eq!(
        (
            diagnostics[0].range.start.line,
            diagnostics[0].range.start.character
        ),
        (9, 7)
    );
    assert_eq!(
        (
            diagnostics[0].range.end.line,
            diagnostics[0].range.end.character
        ),
        (9, 14)
    );
    assert!(tokens.iter().all(|t| t.span.end <= source.len()));
}

/// A key and a value are read with every escape: the condition's key by its eight digits, two keys
/// one spells with an escape are one, and `\r` is one character.
#[test]
fn keys_and_values_read_every_escape() {
    let codes = |source: &str| -> Vec<String> {
        crate::analyze(source, Dialect::Standard)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect()
    };
    let rule = |body: &str| format!("title: t\nlogsource:\n  product: linux\ndetection:\n{body}");
    assert_eq!(
        codes(&rule("  sel:\n    a: 1\n  \"\\U00000063ondition\": sel\n")),
        Vec::<String>::new()
    );
    assert_eq!(
        codes(&rule(
            "  sel:\n    \"a\\/b\": 1\n    a/b: 2\n  condition: sel\n"
        )),
        ["sigma_duplicate_key"]
    );
    // A refused escape is the document's one diagnostic; the next document is still checked.
    let bad = rule("  sel:\n    a: \"C:\\Windows\"\n  condition: nope\n");
    assert_eq!(codes(&bad), ["sigma_parse_error"]);
    let after = rule("  sel:\n    a: 1\n  condition: nope and sel\n");
    assert_eq!(
        codes(&format!("{bad}---\n{after}")),
        ["sigma_parse_error", "sigma_unknown_identifier"]
    );
}

/// A field key with an escape YAML refuses stays whole, in the colour of a field.
#[test]
fn a_field_key_with_a_refused_escape_is_one_token() {
    let source = "detection:\n  s:\n    \"Image|\\qre\": a\n";
    let captures: Vec<(&str, &str)> = crate::highlight_captures(source)
        .into_iter()
        .map(|(span, capture)| (source.get(span.start..span.end).unwrap_or("?"), capture))
        .collect();
    assert!(
        captures.contains(&("\"Image|\\qre\"", "variable")),
        "{captures:?}"
    );
}

/// The findings of `source` under `dialect`: each its code and the text it is at.
fn found_at(source: &str, dialect: Dialect) -> Vec<(&'static str, &str)> {
    crate::findings(source, dialect)
        .into_iter()
        .map(|f| {
            let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
            (f.code, at)
        })
        .collect()
}

/// pySigma refuses a field value that is no finite number, under any modifier: one
/// `sigma_attribute_type` at the value, and no second finding for the modifier.
#[test]
fn an_infinite_or_not_a_number_value_is_one_error() {
    let rule = |search: &str| {
        format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  s:{search}\n  condition: s\n"
        )
    };
    let code = codes::SIGMA_ATTRIBUTE_TYPE;
    for value in [
        ".inf",
        "-.inf",
        "+.INF",
        ".nan",
        ".NaN",
        "1.0e+999",
        "-1_0.0e+400",
    ] {
        for modifier in ["", "|gt", "|neq", "|contains", "|exists", "|re", "|minute"] {
            let source = rule(&format!("\n    a{modifier}: {value}"));
            assert_eq!(
                found_at(&source, Dialect::Standard),
                [(code, value)],
                "{source}"
            );
        }
        // In a list, and as a keyword.
        for search in [
            format!("\n    a: [1, {value}]"),
            format!(" {value}"),
            format!("\n    - {value}\n    - b"),
        ] {
            let source = rule(&search);
            assert_eq!(
                found_at(&source, Dialect::Standard),
                [(code, value)],
                "{source}"
            );
        }
    }
    for value in [
        "'.inf'",
        "!!str .inf",
        ".info",
        "-.nan",
        "1.5",
        ".5",
        "1:30.5",
        "1.0e+3",
        "1e999",
    ] {
        for search in [format!("\n    a: {value}"), format!(" [{value}]")] {
            let source = rule(&search);
            assert_eq!(found_at(&source, Dialect::Standard), [], "{source}");
        }
    }
    // An unknown modifier hides nothing.
    assert_eq!(
        found_at(&rule("\n    a|bogus: .inf"), Dialect::Standard),
        [(codes::SIGMA_UNKNOWN_MODIFIER, "bogus"), (code, ".inf")]
    );
}

/// HarfangLab's own code is the one finding of a comparison with `.inf`; beside `version`, and
/// with any other modifier, the value is no number to compare as elsewhere.
#[test]
fn harfanglab_reports_an_infinite_comparison_as_a_decimal() {
    let rule = |key: &str| {
        format!(
            "title: t\nlogsource:\n  product: windows\n  category: file_written_executable\n  service: security\ndetection:\n  s:\n    {key}: .inf\n  condition: s\n"
        )
    };
    for (key, code) in [
        ("a|gt", codes::SIGMA_COMPARISON_DECIMAL),
        ("a|lte", codes::SIGMA_COMPARISON_DECIMAL),
        ("a|gte|version", codes::SIGMA_ATTRIBUTE_TYPE),
        ("a|contains", codes::SIGMA_ATTRIBUTE_TYPE),
        ("a", codes::SIGMA_ATTRIBUTE_TYPE),
    ] {
        assert_eq!(
            refused(&rule(key), Dialect::HarfangLab),
            [(code, ".inf")],
            "{key}"
        );
    }
}

#[test]
fn a_value_tagged_str_is_a_string() {
    let rule = |entry: &str| {
        format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  s:\n    {entry}\n  condition: s\n"
        )
    };
    assert_eq!(
        found_at(&rule("a|contains: !!str 5"), Dialect::Standard),
        []
    );
    assert_eq!(
        found_at(&rule("a|gt: !!str 5"), Dialect::Standard),
        [(codes::SIGMA_MODIFIER_COMBINATION, "5")]
    );
    // Another tag, or an anchor, leaves the type as it is.
    for entry in ["a|contains: !!int 5", "a|contains: &x 5"] {
        assert_eq!(
            found_at(&rule(entry), Dialect::Standard),
            [(codes::SIGMA_MODIFIER_COMBINATION, "5")],
            "{entry}"
        );
    }
}

/// Every modifier that reads text refuses a number, a boolean and a null, as pySigma does: one
/// finding a value, at the value, under both dialects (#4529).
#[test]
fn a_text_modifier_takes_a_string() {
    let rule = |entry: &str| {
        format!(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    {entry}\n  condition: s\n"
        )
    };
    let errors = |entry: &str, dialect: Dialect| -> Vec<String> {
        crate::findings(&rule(entry), dialect)
            .into_iter()
            .filter(|f| f.severity == Severity::Error)
            .map(|f| format!("{} {}", f.code, f.message))
            .collect()
    };
    for modifier in [
        "contains",
        "startswith",
        "endswith",
        "windash",
        "cased",
        "expand",
        "base64",
        "base64offset",
        "utf16|base64",
        "utf16le|base64",
        "utf16be|base64",
        "wide|base64offset",
        "cidr",
        "re",
        "fieldref",
    ] {
        let name = modifier.split('|').next().unwrap();
        for (value, ty) in [
            ("5", "an integer"),
            ("1.5", "a number"),
            ("true", "a boolean"),
            ("null", "null"),
            ("", "null"),
        ] {
            let found = errors(&format!("Image|{modifier}: {value}"), Dialect::Standard);
            assert_eq!(found.len(), 1, "{modifier}: {value}: {found:?}");
            let message = format!("sigma_modifier_combination `{name}` takes a string, not {ty}: ");
            assert!(found[0].starts_with(&message), "{found:?}");
        }
        // The text of each value is a string, but for a network.
        if name != "cidr" {
            for value in ["'5'", "abc", "!!str 5"] {
                let entry = format!("Image|{modifier}: {value}");
                assert_eq!(errors(&entry, Dialect::Standard), [""; 0], "{entry}");
            }
        }
    }
    // Only a network is written another way than quoted.
    assert_eq!(
        errors("Image|contains: 10", Dialect::Standard),
        ["sigma_modifier_combination `contains` takes a string, not an integer: quote the value"]
    );
    assert_eq!(
        errors("Image|cidr: 10", Dialect::HarfangLab),
        [
            "sigma_modifier_combination `cidr` takes a string, not an integer: write a network, such as `10.0.0.0/8`"
        ]
    );
    assert_eq!(
        errors("Image|contains: null", Dialect::HarfangLab),
        [
            "sigma_modifier_combination `contains` takes a string, not null: to match an empty field, write the field without a modifier"
        ]
    );
    // Each value of a list has its own finding, and a string beside it has none.
    assert_eq!(
        found_at(&rule("Image|contains: [a, 5, true]"), Dialect::Standard)
            .into_iter()
            .filter(|(code, _)| *code == codes::SIGMA_MODIFIER_COMBINATION)
            .map(|(_, text)| text)
            .collect::<Vec<_>>(),
        ["5", "true"]
    );
    // No modifier reads these as text, an alias's type is unknown, and `!!str` makes a string of
    // what follows it, or of nothing.
    for entry in [
        "Image: 5",
        "Image: null",
        "Image|all: [1, 2]",
        "Image|neq: 5",
        "Image|contains: *x",
        "Image|contains: !!str",
        "Image|cased: !<tag:yaml.org,2002:str> 5",
    ] {
        assert_eq!(errors(entry, Dialect::Standard), [""; 0], "{entry}");
    }
}

/// A modifier that takes a string beside one that takes a boolean or a number: pySigma refuses
/// every value, so the one finding is about the modifiers, not the value (#4529).
#[test]
fn a_text_modifier_beside_another_kind_is_one_finding() {
    let errors = |key: &str, value: &str, dialect: Dialect| -> Vec<String> {
        crate::findings(
            &format!(
                "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  s:\n    {key}: {value}\n  condition: s\n"
            ),
            dialect,
        )
        .into_iter()
        .filter(|f| f.severity == Severity::Error)
        .map(|f| f.message)
        .collect()
    };
    for value in ["true", "5", "null", "a", "[a, 5]"] {
        for (key, message) in [
            (
                "Image|exists|contains",
                "`contains` takes a string and `exists` true or false: keep one of them",
            ),
            (
                "Image|cased|gt",
                "`cased` takes a string and `gt` a number: keep one of them",
            ),
            (
                "Image|minute|endswith",
                "`endswith` takes a string and `minute` a number: keep one of them",
            ),
        ] {
            assert_eq!(
                errors(key, value, Dialect::Standard),
                [message],
                "{key}: {value}"
            );
        }
    }
    // HarfangLab's `version` makes a comparison one of strings.
    assert_eq!(
        errors(
            "AgentVersion|gt|version|contains",
            "'3.2'",
            Dialect::HarfangLab
        ),
        [""; 0]
    );
}

/// `!!str` with nothing after it is a set value, the empty string (pySigma loads the rule).
#[test]
fn an_empty_str_tag_is_a_value() {
    let source =
        "title: t\nlogsource: {product: !!str }\ndetection:\n  s:\n    a: b\n  condition: s\n";
    assert!(!codes_of(source).contains(&codes::SIGMA_MISSING_ATTRIBUTE));
}

/// A `logsource` names a category, a product or a service (pySigma: "log source can't be empty").
#[test]
fn a_log_source_that_names_nothing_is_a_missing_attribute() {
    let detection = "detection:\n  s:\n    a: 1\n  condition: s\n";
    let filter = "filter:\n  rules: any\n  s:\n    a: 1\n  condition: s\n";
    let missing = [(codes::SIGMA_MISSING_ATTRIBUTE, "logsource")];
    for section in [detection, filter] {
        for (logsource, expected) in [
            ("{}", &missing[..]),
            ("{definition: x}", &missing),
            ("{product: }", &missing),
            ("{product: ~, category: null}", &missing),
            ("{definition: x, product: linux}", &[]),
            ("{product: ~, category: process_creation}", &[]),
        ] {
            let source = format!("title: t\nlogsource: {logsource}\n{section}");
            // The taxonomy's hints are not this test's.
            let mut found = found_at(&source, Dialect::Standard);
            found.retain(|(code, _)| *code == codes::SIGMA_MISSING_ATTRIBUTE);
            assert_eq!(found, expected, "{source}");
        }
    }
    // Another taxonomy still names a log source.
    let source = format!("title: t\ntaxonomy: x\nlogsource: {{definition: x}}\n{detection}");
    assert_eq!(found_at(&source, Dialect::Standard), missing);
    // No check looks through an alias, a merged one included.
    for logsource in ["\n  product: *p", "\n  <<: *l"] {
        let source =
            format!("title: &p t\nx: &l {{product: linux}}\nlogsource:{logsource}\n{detection}");
        let codes: Vec<&str> = found_at(&source, Dialect::Standard)
            .iter()
            .map(|(code, _)| *code)
            .collect();
        assert_eq!(codes, [codes::SIGMA_UNKNOWN_ATTRIBUTE], "{source}");
    }
}

/// A `related` entry has both keys.
#[test]
fn a_related_entry_without_its_id_or_type_is_an_error() {
    let id = "929a690e-bef0-4204-a928-ef5e620d6fcc";
    let messages = |related: &str| {
        let source = format!(
            "title: t\nrelated: [{related}]\nlogsource:\n  product: linux\ndetection:\n  s:\n    a: 1\n  condition: s\n"
        );
        crate::findings(&source, Dialect::Standard)
            .into_iter()
            .map(|f| {
                assert_eq!(f.code, codes::SIGMA_ATTRIBUTE_TYPE);
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.message, at.to_owned())
            })
            .collect::<Vec<_>>()
    };
    let no = |key: &str, at: &str| {
        (
            format!("a `related` entry has an `id` and a `type`: this one has no `{key}`"),
            at.to_owned(),
        )
    };
    assert_eq!(messages(&format!("{{id: {id}, type: derived}}")), []);
    for entry in [
        "{type: derived}",
        "{id: ~, type: derived}",
        "{id: , type: derived}",
    ] {
        assert_eq!(messages(entry), [no("id", entry)]);
    }
    let entry = format!("{{id: {id}}}");
    assert_eq!(messages(&entry), [no("type", &entry)]);
    assert_eq!(messages("{}"), [no("id", "{}"), no("type", "{}")]);
    // Each entry on its own.
    assert_eq!(
        messages(&format!("{{id: {id}, type: similar}}, {{type: merged}}")),
        [no("id", "{type: merged}")]
    );
}

/// A filter's `condition` is one string; a rule's may be a list of them.
#[test]
fn a_filter_condition_is_one_string() {
    let filter = |condition: &str| {
        format!(
            "title: t\nlogsource:\n  product: linux\nfilter:\n  rules: any\n  s:\n    a: 1\n  condition:{condition}\n"
        )
    };
    let code = codes::SIGMA_ATTRIBUTE_TYPE;
    for (condition, at) in [
        (" [s]", "[s]"),
        ("\n    - s", "- s"),
        (" [s, s]", "[s, s]"),
        (" ~", "~"),
        ("", "condition"),
    ] {
        let source = filter(condition);
        let found: Vec<(&str, &str)> = found_at(&source, Dialect::Standard)
            .into_iter()
            .filter(|(c, _)| *c == code)
            .collect();
        assert_eq!(found, [(code, at)], "{source}");
    }
    assert_eq!(found_at(&filter(" s"), Dialect::Standard), []);
    let rule =
        "title: t\nlogsource:\n  product: linux\ndetection:\n  s:\n    a: 1\n  condition: [s, s]\n";
    assert_eq!(found_at(rule, Dialect::Standard), []);
}

/// pySigma reads a `timespan` as text, quoted or not, and refuses an infinite comparison.
#[test]
fn a_correlation_reads_its_timespan_as_text_and_compares_finite_numbers() {
    let rule = |timespan: &str, value: &str| {
        format!(
            "title: t\ncorrelation:\n  type: event_count\n  rules: a\n  group-by: [b]\n  timespan: {timespan}\n  condition: {{gte: {value}}}\n"
        )
    };
    let code = codes::SIGMA_ATTRIBUTE_TYPE;
    for timespan in ["5m", "'5m'", "\"5m\"", "!!str 5m"] {
        let source = rule(timespan, "1");
        assert_eq!(found_at(&source, Dialect::Standard), [], "{source}");
    }
    for (timespan, at) in [
        ("'0m'", "'0m'"),
        ("!!str 0m", "0m"),
        ("'5 m'", "'5 m'"),
        ("5", "5"),
    ] {
        let source = rule(timespan, "1");
        assert_eq!(
            found_at(&source, Dialect::Standard),
            [(code, at)],
            "{source}"
        );
    }
    for value in [
        ".inf",
        ".nan",
        "1.0e+999",
        "2024-01-31",
        "2024-13-31",
        "0b_",
    ] {
        let source = rule("5m", value);
        assert_eq!(
            found_at(&source, Dialect::Standard),
            [(code, value)],
            "{source}"
        );
    }
    // A count may be an integer past what a float holds.
    for value in [&"9".repeat(400), "!!int '5'", "!!float '5'"] {
        let source = rule("5m", value);
        assert_eq!(found_at(&source, Dialect::Standard), [], "{source}");
    }
    let source = rule("5m", "!foo 5");
    assert_eq!(found_at(&source, Dialect::Standard), [(code, "!foo")]);
}

/// What `found_at` finds, but for the advice on an attribute Sigma does not name (these tests put
/// values in one) and on a placeholder field.
fn refused(source: &str, dialect: Dialect) -> Vec<(&'static str, &str)> {
    let mut found = found_at(source, dialect);
    found.retain(|(code, _)| {
        *code != codes::SIGMA_UNKNOWN_ATTRIBUTE && *code != codes::SIGMA_UNKNOWN_FIELD
    });
    found
}

/// A rule with the search identifier `s` written as `search`. Its fields are placeholders (`a`):
/// the standard dialect checks none (the taxonomy's `security` service lists none), and
/// HarfangLab's `file_written_executable` lists its fields (#4197), so [`refused`] sets
/// `sigma_unknown_field` aside.
fn search_rule(search: &str) -> String {
    format!(
        "title: t\nlogsource:\n  product: windows\n  category: file_written_executable\n  service: security\ndetection:\n  s:{search}\n  condition: s\n"
    )
}

/// The one finding of `source` under both dialects is a `sigma_attribute_type` error at `at`; its
/// message.
#[track_caller]
fn one_type_error(source: &str, at: &str) -> String {
    for dialect in [Dialect::Standard, Dialect::HarfangLab] {
        assert_eq!(
            refused(source, dialect),
            [(codes::SIGMA_ATTRIBUTE_TYPE, at)],
            "{dialect:?} {source}"
        );
    }
    let mut findings = crate::findings(source, Dialect::Standard);
    findings.retain(|f| f.code != codes::SIGMA_UNKNOWN_ATTRIBUTE);
    let finding = findings.remove(0);
    assert_eq!(finding.severity, Severity::Error);
    finding.message
}

/// Where a value stands in a search: a field's, one of a list's, a keyword, one of a list.
fn search_positions(value: &str) -> [String; 5] {
    [
        search_rule(&format!("\n    a: {value}")),
        search_rule(&format!("\n    a: [b, {value}]")),
        search_rule(&format!("\n    a|contains:\n      - b\n      - {value}")),
        search_rule(&format!(" {value}")),
        search_rule(&format!("\n    - b\n    - {value}")),
    ]
}

/// pySigma has no type for a date: PyYAML makes one of an unquoted text its resolver reads as a
/// timestamp, and the rule is refused (#4529).
#[test]
fn an_unquoted_date_is_no_value_to_compare() {
    for value in [
        "2024-01-31",
        "2024-1-3 10:00:00",
        "2024-01-31T10:00:00Z",
        "2024-01-31 10:00:00.5 +05:30",
    ] {
        for source in search_positions(value) {
            assert_eq!(
                one_type_error(&source, value),
                format!(
                    "`{value}` is a date to YAML, and Sigma compares no date: quote it to match the text"
                )
            );
        }
    }
    // Quoted, tagged as text, or in a form the resolver leaves as text.
    for value in [
        "'2024-01-31'",
        "\"2024-13-45\"",
        "!!str 2024-01-31",
        "2024-1-31",
        "2024-01-31T 10:00:00",
        "2024/01/31",
    ] {
        for source in search_positions(value) {
            for dialect in [Dialect::Standard, Dialect::HarfangLab] {
                assert_eq!(refused(&source, dialect), [], "{source}");
            }
        }
    }
}

/// A modifier that refuses a date in its own words reports it once; under any other, known or
/// not, the date is the finding.
#[test]
fn a_date_under_a_modifier_is_one_finding() {
    let found = |key: &str| {
        let source = search_rule(&format!("\n    {key}: 2024-01-31"));
        crate::findings(&source, Dialect::Standard)
            .into_iter()
            .map(|f| f.code)
            .collect::<Vec<_>>()
    };
    for key in ["a|contains", "a|neq", "a|cidr", "a|cased|contains"] {
        assert_eq!(found(key), [codes::SIGMA_ATTRIBUTE_TYPE], "{key}");
    }
    for key in ["a|re", "a|fieldref", "a|exists", "a|gt", "a|minute"] {
        assert_eq!(found(key), [codes::SIGMA_MODIFIER_COMBINATION], "{key}");
    }
    assert_eq!(
        found("a|bogus|re"),
        [codes::SIGMA_UNKNOWN_MODIFIER, codes::SIGMA_ATTRIBUTE_TYPE]
    );
}

/// PyYAML stops at a date the calendar does not have, and at a radix without digits, wherever it
/// is in the document.
#[test]
fn a_value_yaml_cannot_load_is_reported_wherever_it_is() {
    for value in ["2024-13-45", "2023-02-29", "2024-01-31T24:00:00"] {
        let custom = format!("{}x: [1, {{y: {value}}}]\n", search_rule(" b"));
        for source in search_positions(value).into_iter().chain([custom]) {
            assert_eq!(
                one_type_error(&source, value),
                format!(
                    "`{value}` is not a calendar date, so YAML cannot load the file: correct it, or quote it if it is text"
                )
            );
        }
    }
    for value in ["0b_", "0x_", "-0x__"] {
        let custom = format!("{}x: {value}\n", search_rule(" b"));
        for source in search_positions(value).into_iter().chain([custom]) {
            assert_eq!(
                one_type_error(&source, value),
                format!(
                    "`{value}` is a number without digits, so YAML cannot load the file: quote it if it is text"
                )
            );
        }
    }
    // Each of them, and none in a document that does not parse: its syntax error is its finding.
    let source = format!("{}x: 2024-13-45\ny: 0b_\n", search_rule(" 2024-00-01"));
    assert_eq!(refused(&source, Dialect::Standard).len(), 3);
    let source = format!("{}x: [2024-13-45\n", search_rule(" b"));
    assert_eq!(refused(&source, Dialect::Standard), []);
}

/// pySigma makes a float of an integer, and refuses one no float holds.
#[test]
fn an_integer_past_a_float_is_no_value_to_compare() {
    let zeros = "0".repeat(309);
    for value in [
        format!("1{zeros}"),
        format!("-1{zeros}"),
        format!("0x1{zeros}"),
        format!("1{}", ":0".repeat(200)),
    ] {
        for source in search_positions(&value) {
            // `contains` refuses any number in its own words, and that one is left to this check.
            assert_eq!(
                one_type_error(&source, &value),
                "a number this large is not a value Sigma compares: keep it within 1.8e308 of zero, or quote it to match the text"
            );
        }
    }
    let fits = format!("1{}", "0".repeat(308));
    for value in [
        fits.clone(),
        format!("'1{zeros}'"),
        format!("!!str 1{zeros}"),
    ] {
        for source in [
            search_rule(&format!("\n    a: {value}")),
            search_rule(&format!(" [{value}]")),
        ] {
            assert_eq!(refused(&source, Dialect::Standard), [], "{source}");
        }
    }
    assert_eq!(
        refused(
            &search_rule(&format!("\n    a|gt: {fits}")),
            Dialect::HarfangLab
        ),
        []
    );
    // A short one is named, up to 40 characters.
    let long = format!("1.0e+{}", "9".repeat(35));
    assert!(one_type_error(&search_rule(&format!("\n    a: {long}")), &long).contains(&long));
    assert_eq!(
        one_type_error(&search_rule("\n    a: 1.0e+999"), "1.0e+999"),
        "`1.0e+999` is not a value Sigma compares: write a finite number, or quote it to match the text"
    );
}

/// A tag decides a scalar's type, quoted or not.
#[test]
fn a_tagged_value_is_judged_as_what_the_tag_makes_of_it() {
    for (value, at) in [
        ("!!float '.inf'", "'.inf'"),
        ("!!float nan", "nan"),
        ("!!timestamp '2024-01-31'", "'2024-01-31'"),
        ("!!timestamp 2024-1-3", "2024-1-3"),
        ("! '2024-01-31'", "'2024-01-31'"),
        ("!!binary aGk=", "aGk="),
        ("&x !!binary 'aGk='", "'aGk='"),
        ("!!binary 5", "5"),
    ] {
        for source in search_positions(value) {
            one_type_error(&source, at);
        }
    }
    assert_eq!(
        one_type_error(&search_rule("\n    a: !!binary aGk="), "aGk="),
        "`!!binary` data is not a value Sigma compares: write the text itself, without the tag"
    );
    // A block scalar is judged without the blanks around it, and reported whole.
    one_type_error(
        &search_rule("\n    a: !!timestamp |\n      2024-01-31"),
        "!!timestamp |\n      2024-01-31",
    );
    for value in [
        "!!int '5'",
        "!!int 5",
        "!!float '1.5'",
        "!!bool 'yes'",
        "!!null ''",
        "! 5",
        "! 'b'",
        "!!str .inf",
        "!!int |\n      5",
        "!!str |\n      2024-01-31",
        "!!%73tr b",
    ] {
        let source = search_rule(&format!("\n    a: {value}"));
        assert_eq!(refused(&source, Dialect::Standard), [], "{source}");
    }
    // The type a modifier reads is the tag's.
    for (entry, at) in [("a|contains: !!int '5'", "'5'"), ("a|contains: ! ''", "''")] {
        assert_eq!(
            refused(&search_rule(&format!("\n    {entry}")), Dialect::Standard),
            [(codes::SIGMA_MODIFIER_COMBINATION, at)],
            "{entry}"
        );
    }
    for entry in ["a|gt: !!int '5'", "a|exists: !!bool 'yes'"] {
        assert_eq!(
            refused(&search_rule(&format!("\n    {entry}")), Dialect::Standard),
            [],
            "{entry}"
        );
    }
}

/// PyYAML's safe loader stops at a tag it has no constructor for, and at one that does not fit.
#[test]
fn a_tag_yaml_cannot_read_is_reported_wherever_it_is() {
    let unknown = |tag: &str| {
        format!(
            "Sigma's YAML loader does not know the tag `{tag}`, so it cannot load the file: remove the tag"
        )
    };
    let misfit = |tag: &str| {
        format!(
            "`{tag}` does not fit the value it is on, so the rule does not load: remove the tag, or correct the value"
        )
    };
    for tag in ["!foo", "!!foo", "!<int>", "!e!x"] {
        for source in search_positions(&format!("{tag} b")) {
            assert_eq!(one_type_error(&source, tag), unknown(tag));
        }
    }
    for (value, tag) in [
        ("!!int x", "!!int"),
        ("!!int ''", "!!int"),
        ("!!int", "!!int"),
        ("!!float 2024-01-31", "!!float"),
        ("!!bool 1", "!!bool"),
        ("!!timestamp b", "!!timestamp"),
        ("!!timestamp 2024-13-45", "!!timestamp"),
        ("!!seq b", "!!seq"),
        ("!!map b", "!!map"),
        ("!!set b", "!!set"),
        ("!!value b", "!!value"),
    ] {
        for source in search_positions(value) {
            assert_eq!(one_type_error(&source, tag), misfit(tag));
        }
    }
    let top = |entry: &str| format!("{}{entry}\n", search_rule(" b"));
    for (entry, tag) in [
        ("x: !foo b", "!foo"),
        ("x: !foo", "!foo"),
        ("x: !foo [b]", "!foo"),
        ("x: !foo {b: c}", "!foo"),
        ("x: !foo\n  b: c", "!foo"),
        ("x: !foo\n  - b", "!foo"),
        ("x: !foo |\n  b", "!foo"),
        ("x: &y !foo b", "!foo"),
        ("!foo x: b", "!foo"),
    ] {
        assert_eq!(one_type_error(&top(entry), tag), unknown(tag), "{entry}");
    }
    for (entry, tag) in [
        ("x: !!int [b]", "!!int"),
        ("x: !!seq {b: c}", "!!seq"),
        ("x: !!map [b]", "!!map"),
        ("x: !!int |\n  b", "!!int"),
        ("!!int x: b", "!!int"),
        ("x: !!value b", "!!value"),
    ] {
        assert_eq!(one_type_error(&top(entry), tag), misfit(tag), "{entry}");
    }
    for entry in [
        "x: !!seq [b]",
        "x: ! [b]",
        "x: !!omap [b: c]",
        "x: !!map {b: c}",
        "x: ! {b: c}",
        "x: !!set {b}",
        "x: !!null",
        "x: !",
        "x: !!str",
        "x: !!binary aGk=",
        "x: !!timestamp 2024-1-3",
        "x: !!float .inf",
        "!!str x: b",
        "!!value x: b",
        "x: 2024-01-31",
    ] {
        assert_eq!(refused(&top(entry), Dialect::Standard), [], "{entry}");
    }
}

/// Sigma's own mappings and lists take the plain YAML ones, and a condition or a field is text.
#[test]
fn a_tag_on_a_sigma_structure_is_the_one_it_has() {
    let fits =
        search_rule("\n    !!str a: !!seq [b]").replace("condition: s", "condition: !!str s");
    assert_eq!(refused(&fits, Dialect::Standard), []);
    let whole = search_rule(" !!map\n    a: b").replace("condition: s", "condition: ! s");
    assert_eq!(refused(&whole, Dialect::Standard), []);
    for (source, at) in [
        (search_rule("\n    a: !!omap [b]"), "!!omap"),
        (search_rule(" !!set\n    a: b"), "!!set"),
        (search_rule("\n    !!int a: b"), "!!int"),
        // A tag that reads any text makes none of it.
        (search_rule("\n    !!binary a: b"), "!!binary"),
        (
            search_rule(" b").replace("condition: s", "condition: !!binary s"),
            "!!binary",
        ),
        (search_rule("\n    !foo a: b"), "!foo"),
        (
            search_rule(" b").replace("condition: s", "condition: !!int s"),
            "!!int",
        ),
        (
            search_rule(" b").replace("condition: s", "condition: !foo s"),
            "!foo",
        ),
    ] {
        one_type_error(&source, at);
    }
}

/// A `%TAG` directive gives the tags of its document other names, which are not judged.
#[test]
fn the_tags_of_a_document_that_renames_them_are_not_judged() {
    let rule = search_rule("\n    a: !e!int 5");
    let renamed = format!("%TAG !e! tag:yaml.org,2002:\n---\n{rule}");
    assert_eq!(refused(&renamed, Dialect::Standard), []);
    // The next document's are, and so are a date and a number of the first.
    assert_eq!(
        refused(&format!("{renamed}---\n{rule}"), Dialect::Standard),
        [(codes::SIGMA_ATTRIBUTE_TYPE, "!e!int")]
    );
    assert_eq!(
        refused(&format!("{renamed}x: 2024-13-45\n"), Dialect::Standard),
        [(codes::SIGMA_ATTRIBUTE_TYPE, "2024-13-45")]
    );
    assert_eq!(
        refused(&format!("%YAML 1.1\n---\n{rule}"), Dialect::Standard),
        [(codes::SIGMA_ATTRIBUTE_TYPE, "!e!int")]
    );
}

/// The properties of a mapping's first key are the key's, though the mapping has its own on the
/// line above.
#[test]
fn a_mappings_properties_leave_its_first_keys_to_the_key() {
    for own in ["&q", "!!map", "!", "&q !!map", "!!map\n    &q"] {
        for first in ["!!str a", "&k a", "! a", "&k !!str a"] {
            for second in ["", "\n    c: d", "\n    !!str c: d"] {
                for source in [
                    search_rule(&format!(" {own}\n    {first}: b{second}")),
                    format!("{}x: {own}\n    {first}: b{second}\n", search_rule(" b")),
                ] {
                    assert!(parses(&source), "{source}");
                    assert_eq!(refused(&source, Dialect::Standard), [], "{source}");
                }
            }
        }
    }
    // The mapping's own tag is judged, whatever its first key has; and so is the key's.
    let top = |value: &str| format!("{}x: {value}\n", search_rule(" b"));
    one_type_error(&top("!!str\n  ! k: b"), "!!str");
    one_type_error(&top("&q\n  !!int k: b"), "!!int");
    // Properties alone, and the next key's.
    let source = format!("{}x: &q\n!!str y: b\n", search_rule(" b"));
    assert!(parses(&source));
    assert_eq!(refused(&source, Dialect::Standard), []);
}

/// `!` types the text YAML loads: a line break or a blank in it makes it a string.
#[test]
fn a_block_or_an_escaped_text_is_typed_as_yaml_loads_it() {
    let field = |value: &str| search_rule(&format!("\n    a: {value}"));
    for value in [
        "! |-\n      2024-01-31\n      10:00:00",
        "! |\r\n      2024-01-31\r\n      10:00:00",
        "! \"2024-01-31\\n10:00:00\"",
        "! \"2024-01-31\\r10:00:00\"",
        "! \"2024-01-31\\n\\n\"",
        "! |-\n\n      2024-01-31",
        "! >-\n\n      2024-01-31",
        "! |2-\n        2024-01-31",
        "! |+\n      2024-01-31\n\n",
        "! >-\n      2024-01-31\n        10:00:00",
        "!!timestamp x",
    ] {
        let source = field(value);
        if value == "!!timestamp x" {
            one_type_error(&source, "!!timestamp");
            continue;
        }
        assert_eq!(found_at(&source, Dialect::Standard), [], "{source}");
    }
    for value in [
        "! |-\n      2024-01-31",
        "! |\n      2024-01-31",
        "! |+\n      2024-01-31",
        // One break is kept, whatever follows it.
        "! |\n      2024-01-31\n\n",
        // A plain scalar's is a blank.
        "! 2024-01-31\n      10:00:00",
        "! >-\n      2024-01-31\n      10:00:00",
        "!!timestamp >\n      2024-01-31\n      10:00:00",
        "!!timestamp |2\n        2024-01-31",
        "! \"2024-01-31\\n\"",
    ] {
        let source = field(value);
        let found = found_at(&source, Dialect::Standard);
        assert_eq!(found.len(), 1, "{source}");
        assert_eq!(found[0].0, codes::SIGMA_ATTRIBUTE_TYPE, "{source}");
    }
    // PyYAML's booleans and infinities take no line break, and its numbers do.
    for value in [
        "! |\n      yes",
        "!!bool |\n      yes",
        "!!float |\n      .inf",
        "!!timestamp |-\n      2024-01-31\n      10:00:00",
    ] {
        let tag = value.split(' ').next().unwrap_or_default();
        one_type_error(&field(value), tag);
    }
    for value in ["! |-\n      yes", "!!int |\n      5", "!!float |\n      5"] {
        assert_eq!(found_at(&field(value), Dialect::Standard), [], "{value}");
    }
    let compared = |value: &str| {
        let source = search_rule(&format!("\n    a|gt: {value}"));
        found_at(&source, Dialect::Standard).len()
    };
    // An empty block scalar is the empty string, no null.
    for value in ["|", ">-", "!!str |"] {
        let source = search_rule(&format!("\n    a|contains: {value}"));
        assert_eq!(found_at(&source, Dialect::Standard), [], "{source}");
    }
    assert_eq!(compared("! |\n      5"), 0);
    assert_eq!(compared("! |-\n\n      5"), 1);
}

/// A collection or a condition its tag stops is one finding, as a scalar is.
#[test]
fn a_tag_that_stops_the_load_is_the_one_finding_of_its_value() {
    let field = |value: &str| search_rule(&format!("\n    a: {value}"));
    for (source, at) in [
        (field("!foo {}"), "!foo"),
        (field("&x !foo {}"), "!foo"),
        (field("!!str {a: b}"), "!!str"),
        (field("!!omap [a: b]"), "!!omap"),
        (field("[!foo [b]]"), "!foo"),
        (field("!foo\n      b: c"), "!foo"),
        (field("[!foo {b: c}]"), "!foo"),
        (search_rule(" !foo {a: b}"), "!foo"),
        (
            search_rule(" b").replace("title: t", "title: !foo {a: b}"),
            "!foo",
        ),
        (format!("{}tags: !!map [x]\n", search_rule(" b")), "!!map"),
        ("!foo x\n".to_owned(), "!foo"),
        ("2024-13-45\n".to_owned(), "2024-13-45"),
    ] {
        one_type_error(&source, at);
    }
    for condition in [
        "!!int 5",
        "[s, !!int 5]",
        "!!timestamp 2024-01-31",
        "!foo |\n    nope",
        "!foo x | count() > 5",
        "!!omap [s: a]",
    ] {
        let source = search_rule(" b").replace("condition: s", &format!("condition: {condition}"));
        let tag = condition.split('!').next_back().unwrap_or_default();
        let tag = tag.split(' ').next().unwrap_or_default();
        let found = found_at(&source, Dialect::Standard);
        assert_eq!(found.len(), 1, "{source}: {found:?}");
        assert!(found[0].1.trim_start_matches('!') == tag, "{found:?}");
    }
    // The next condition's names are checked.
    let source = search_rule(" b").replace("condition: s", "condition: [!foo x, s, nope]");
    assert_eq!(
        found_at(&source, Dialect::Standard),
        [
            (codes::SIGMA_ATTRIBUTE_TYPE, "!foo"),
            (codes::SIGMA_UNKNOWN_IDENTIFIER, "nope")
        ]
    );
    // An anchor hides nothing, and of two tags the last is the value's.
    one_type_error(&field("&x 2024-13-45"), "2024-13-45");
    one_type_error(&field("!foo !bar b"), "!bar");
    // An empty `!!omap` is an empty list.
    assert_eq!(found_at(&field("!!omap []"), Dialect::Standard), []);
}

/// What the messages tell to do is what makes the value text.
#[test]
fn a_message_says_to_remove_the_tag_that_types_a_quoted_value() {
    let message =
        |value: &str, at: &str| one_type_error(&search_rule(&format!("\n    a: {value}")), at);
    assert_eq!(
        message("! '2024-01-31'", "'2024-01-31'"),
        "`2024-01-31` is a date to YAML, and Sigma compares no date: remove the tag to match the text"
    );
    assert_eq!(
        message("!!float '.inf'", "'.inf'"),
        "`.inf` is not a value Sigma compares: write a finite number, or remove the tag to match the text"
    );
    assert_eq!(
        message("2024-01-31\n      10:00:00", "2024-01-31\n      10:00:00"),
        "`2024-01-31 10:00:00` is a date to YAML, and Sigma compares no date: quote it to match the text"
    );
}

/// Every check reads the text YAML loads: a block scalar without its indentation, folded where it
/// folds, with the last line breaks its header keeps, and a quoted or a plain scalar's lines
/// folded. What PyYAML loads is on the right, a line break as the message writes it.
#[test]
fn a_value_s_text_is_the_one_yaml_loads() {
    for (value, loaded) in [
        ("|-\n  a", "a"),
        ("|\n  a\n", "a\\n"),
        ("|\n  a", "a"),
        (">\n  a\n  b\n", "a b\\n"),
        (">-\n  a\n\n\n  b\n", "a\\n\\nb"),
        (">-\n  a\n    b\n  c\n", "a\\n  b\\nc"),
        (">-\n  a\n\n    b\n", "a\\n\\n  b"),
        (">-\n  a\n  \tb\n", "a\\n\tb"),
        ("|-\n  a\n  b\n", "a\\nb"),
        ("|-\n  a\n\n    b\n", "a\\n\\n  b"),
        ("|+\n  a\n\n\n", "a\\n\\n\\n"),
        ("|+\n  a", "a"),
        ("|\n  a\n\n\n", "a\\n"),
        ("|-\n  a\n\n", "a"),
        ("|2-\n    a\n", "  a"),
        ("|1\n  a\n", " a\\n"),
        ("|-2\n   a\n", " a"),
        ("|-\n\n  a\n", "\\na"),
        ("|-\r\n  a\r\n  b\r\n", "a\\nb"),
        ("|\r  a\r", "a\\n"),
        ("|-\n  a\n     \n", "a\\n   "),
        ("|-\n  a\n     ", "a\\n   "),
        ("|\n  a\n     ", "a\\n   "),
        ("|\n  a\n ", "a\\n"),
        ("|- # c\n  a  \n", "a  "),
        // Blank lines alone: `+` keeps their breaks, and blanks past the indentation are text.
        ("|+\n\n\n", "\\n\\n"),
        (">+ # c\n  \n", "\\n"),
        ("|2\n     \n", "   \\n"),
        ("|\n\n\n", ""),
        // What follows it is no part of it.
        ("|+\n\nauthor: x\n", "\\n"),
        ("|+\n\n# c\nauthor: x\n", "\\n"),
        ("|-", ""),
        ("'a\n  b'", "a b"),
        ("'a  \n\n \n  b  c'", "a\\n\\nb  c"),
        ("'a\n  '", "a "),
        ("' a\n  \\\n  ''b'", " a \\ 'b"),
        ("\"a\n  b\"", "a b"),
        ("\"a \\\n  b\"", "a b"),
        ("\"a\\\n\n  b\"", "a\\nb"),
        ("\"a\\ \n  b\\\\\n  c\"", "a  b\\ c"),
        ("\"a\\n\n  b\\t\"", "a\\n b\t"),
        ("a\n  b", "a b"),
        ("a\n\n  b\\\n  c", "a\\nb\\ c"),
        ("'a\r\n  b\r  c'", "a b c"),
        ("'a \t b\n  c'", "a \t b c"),
        ("\"é\n  b\"", "é b"),
    ] {
        let source = format!("{}level: {value}", search_rule("\n    a: b"));
        let message = one_type_error_at(&source);
        let shown = message
            .strip_prefix("`level` is `")
            .and_then(|rest| rest.split_once("`, which is not one of"))
            .map(|(text, _)| text);
        assert_eq!(shown, Some(loaded), "{value:?}");
    }
    // The digit of a header counts from the mapping or the sequence the scalar is in.
    for (tags, loaded) in [
        ("\n  - |1-\n    x", " x"),
        ("\n  - |2-\n    x", "x"),
        ("\n- |1-\n  x", " x"),
        (" &a\n  - &b |1-\n    x", " x"),
        ("\n  - y.z\n  - |1-\n    x", " x"),
    ] {
        let source = format!("{}tags:{tags}\n", search_rule("\n    a: b"));
        let message = one_type_error_at(&source);
        assert_eq!(
            message,
            format!("the tag `{loaded}` has no namespace (`namespace.name`)"),
            "{tags:?}"
        );
    }
}

/// A byte-order mark takes no column of the line a header's digit counts from.
#[test]
fn a_byte_order_mark_is_no_indentation() {
    let source = format!("\u{FEFF}level: |1-\n   high\n{}", search_rule("\n    a: b"));
    assert!(one_type_error_at(&source).starts_with("`level` is `  high`, "));
}

/// A block scalar with a wrong value is reported, from its header to its last line of text, and
/// the message is on one line.
#[test]
fn a_wrong_block_scalar_is_reported_whole() {
    let rule = search_rule("\n    a: b");
    for (source, block) in [
        (
            format!("{rule}related:\n  - id: |-\n      1234\n    type: derived\n"),
            "|-\n      1234",
        ),
        (
            format!("{rule}level: |-\n  severe\nauthor: x\n"),
            "|-\n  severe",
        ),
        (format!("{rule}id: |-\n  1234\nauthor: x\n"), "|-\n  1234"),
        (format!("{rule}date: |-\n  soon\nauthor: x\n"), "|-\n  soon"),
        (
            search_rule("\n    a|cidr: |-\n      10.0.0.300/8"),
            "|-\n      10.0.0.300/8",
        ),
    ] {
        let found = crate::findings(&source, Dialect::Standard);
        assert_eq!(found.len(), 1, "{source:?}: {found:?}");
        let span = found[0].span;
        assert_eq!(source.get(span.start..span.end), Some(block));
    }
    let product = rule.replace("product: windows", "product: |\n    windows");
    let decimal = search_rule("\n    a|gte: !!float |\n      1.5");
    for (source, message) in [
        (product, "`windows\\n` is not a HarfangLab product"),
        (
            decimal,
            "HarfangLab's tenant refuses a decimal with `gte`: `1.5\\n`",
        ),
    ] {
        let found = crate::findings(&source, Dialect::HarfangLab);
        assert!(
            found.iter().any(|f| f.message.starts_with(message)),
            "{found:?}"
        );
        assert!(found.iter().all(|f| !f.message.contains('\n')), "{found:?}");
    }
}

/// `!` on a block scalar of blank lines alone: a line break is text, and nothing is null.
#[test]
fn a_block_scalar_of_line_breaks_is_text() {
    for (value, text) in [
        ("! |+\n", true),
        ("! |+\n\n", true),
        ("! |3\n         ", true),
        ("! |\n\n", false),
        ("! |-", false),
    ] {
        let source = format!("{}custom: 1\n", search_rule("\n    a: b"))
            .replace("a: b\n", &format!("a|contains: {value}\n"));
        let codes = refused(&source, Dialect::Standard);
        assert_eq!(codes.is_empty(), text, "{source:?}: {codes:?}");
    }
}

/// A date and a time with one line break between them is a time; with an empty line between them
/// the text has a line break, which makes it a string, `!` or not.
#[test]
fn a_time_over_two_lines_is_one_and_over_three_is_text() {
    for tag in ["", "! ", "!<!> ", "! &z "] {
        for (br, text) in [
            ("\n      ", false),
            ("\r\n      ", false),
            ("\r      ", false),
            ("\n\n      ", true),
            ("\r\n\r\n      ", true),
            ("\r\r      ", true),
        ] {
            // No calendar has the first: a time YAML cannot load, and a string like any other.
            for date in ["2000-12-32", "2000-12-31"] {
                let source = search_rule(&format!("\n    a: {tag}{date}{br}10:00:00"));
                let codes: Vec<_> = refused(&source, Dialect::Standard);
                assert_eq!(codes.is_empty(), text, "{source:?}: {codes:?}");
            }
        }
    }
}

/// The message of the one error of `source`, a `sigma_attribute_type`.
#[track_caller]
fn one_type_error_at(source: &str) -> String {
    let errors: Vec<_> = crate::findings(source, Dialect::Standard)
        .into_iter()
        .filter(|f| f.severity == Severity::Error)
        .collect();
    assert_eq!(errors.len(), 1, "{source:?}: {errors:?}");
    assert_eq!(errors[0].code, codes::SIGMA_ATTRIBUTE_TYPE);
    errors[0].message.clone()
}

/// A value written as a block scalar is the value, whatever the check: its indentation is no part
/// of it, and the line break `|` keeps is.
#[test]
fn a_block_scalar_is_checked_as_the_quoted_value_it_loads_as() {
    const ID: &str = "929a690e-bef0-4204-a928-ef5e620d6fcc";
    let rule = search_rule("\n    a: b");
    let top = |line: &str, value: &str| format!("{rule}{line}: |-\n      {value}\n");
    let titled = |chars: usize| {
        rule.replace(
            "title: t",
            &format!("title: |-\n      {}", "é".repeat(chars)),
        )
    };
    for source in [
        top("id", ID),
        top("level", "high"),
        top("status", "test"),
        top("date", "2024-01-31"),
        format!("{rule}tags:\n  - |-\n    attack.t1059\n"),
        format!("{rule}related:\n  - id: |-\n      {ID}\n    type: |-\n      derived\n"),
        titled(256),
        rule.replace("product: windows", "product: |-\n    windows"),
        search_rule("\n    a|cidr: |-\n      10.0.0.0/8"),
        search_rule("\n    a|cidr: >-\n      10.0.0.0/8"),
        search_rule("\n    a|cidr: |2-\n      10.0.0.0/8"),
        search_rule("\n    - a|cidr: |2-\n        10.0.0.0/8"),
        search_rule("\n    a|cidr:\n      - |-\n        10.0.0.0/8\n      - fe80::/10"),
        search_rule("\n    a|re: |-\n      ^a$"),
    ] {
        assert_eq!(found_at(&source, Dialect::Standard), [], "{source}");
    }
    assert_eq!(
        one_type_error_at(&titled(257)),
        "`title` is longer than 256 characters"
    );
    // The line break is in the value.
    let source = search_rule("\n    a|cidr: |\n      10.0.0.0/8");
    let messages: Vec<String> = crate::findings(&source, Dialect::Standard)
        .into_iter()
        .map(|f| f.message)
        .collect();
    assert_eq!(messages, [r"`10.0.0.0/8\n` is not an IPv4 or IPv6 network"]);
    // A correlation's.
    let correlation = |kind: &str, span: &str| {
        format!(
            "title: r\nname: r\n{}---\ntitle: c\ncorrelation:\n  type: {kind}\n  rules: [r]\n  group-by: [u]\n  timespan: {span}\n  condition:\n    gte: 5\n",
            rule.replace("title: t\n", "")
        )
    };
    let source = correlation("|-\n    event_count", ">-\n    5m");
    assert_eq!(refused(&source, Dialect::Standard), [], "{source}");
}

/// #5053: a comment under an empty value was read as its text when no key stood before the
/// value's colon.
#[test]
fn a_comment_is_no_text_of_a_value_with_no_key_before_its_colon() {
    let at = |source: &str| {
        let found = crate::findings(source, Dialect::Standard);
        let mut spans = found
            .iter()
            .filter(|f| f.code == codes::SIGMA_ATTRIBUTE_TYPE);
        let span = spans.next().unwrap().span;
        assert!(spans.next().is_none(), "{found:?}");
        source.get(span.start..span.end).unwrap().to_owned()
    };
    assert_eq!(at(": |\n"), ": |");
    assert_eq!(at(": |\n\n# note"), ": |");
    assert_eq!(at(": |\n text\n\n# note"), ": |\n text");
}
