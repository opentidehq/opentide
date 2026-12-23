//! HarfangLab's `sigma` block in Tide objects, checked by the Sigma engine on the document
//! deploy sends (harfanglab-1.0, "Sigma language and dialect", #1561): each finding of the
//! document is reported on the block field it is about, at the exact bytes of the Tide file.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]
#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::cast_possible_truncation,
    reason = "a char is one or two UTF-16 units"
)]

use opentide_analysis::tide::{AnalyzeInput, analyze};
use opentide_core::{Diagnostic, Severity};

const BLOCK: &str = "configurations.harfanglab.sigma";

/// A rule with `block` under `harfanglab:`, written as `opentide new` writes one.
fn rule(block: &str) -> String {
    format!(
        "name: Whoami\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n  author: Me\n\
         description: Runs whoami.\nresponse:\n  alert_severity: High\nconfigurations:\n  harfanglab:\n    status: STAGING\n    \
         tags:\n      - attack.execution\n    sigma:\n{block}"
    )
}

const PROCESS: &str =
    "      logsource:\n        category: process_creation\n        product: windows\n";

/// A block with `logsource`, `selections` (each `[name, field, modifiers, value]`) and a condition.
fn block(logsource: &str, selections: &[[&str; 4]], condition: &str) -> String {
    let mut text = logsource.to_owned();
    text.push_str("      selections:\n");
    for [name, field, modifiers, value] in selections {
        text.push_str(&format!(
            "        - name: {name}\n          field: {field}\n"
        ));
        if !modifiers.is_empty() {
            text.push_str(&format!("          modifiers: {modifiers}\n"));
        }
        text.push_str(&format!("          value: {value}\n"));
    }
    text.push_str(&format!("      condition: {condition}\n"));
    text
}

/// What a finding is: its code, severity, field path, the text its range covers, and where it
/// is (line, start column, end column: 0-based, UTF-16).
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Found {
    code: String,
    severity: String,
    path: String,
    text: String,
    at: (u32, u32, u32),
}

fn sigma(source: &str) -> Vec<Found> {
    let diagnostics: Vec<Diagnostic> = analyze(AnalyzeInput {
        path: "objects/rules/whoami.yaml",
        source,
        elastic_tenants: &[],
    })
    .diagnostics;
    // No decoder or assembly needed a repair (a map of the wrong length, a position out of
    // order): zero in this process, whatever runs alongside.
    assert_eq!(opentide_analysis::tide::repairs(), 0, "a repair: {source}");
    let mut out: Vec<Found> = diagnostics
        .into_iter()
        .filter(|d| d.code.starts_with("sigma_"))
        .map(|d| {
            let line = source
                .lines()
                .nth(d.range.start.line as usize)
                .unwrap_or("");
            let byte = |units: u32| {
                let mut n = 0;
                for (i, c) in line.char_indices() {
                    if n >= units {
                        return i;
                    }
                    n += c.len_utf16() as u32;
                }
                line.len()
            };
            let (start, end) = (byte(d.range.start.character), byte(d.range.end.character));
            assert_eq!(d.range.start.line, d.range.end.line, "{d:?}");
            Found {
                code: d.code,
                severity: match d.severity {
                    Severity::Error => "error",
                    Severity::Warning => "warning",
                    _ => "other",
                }
                .to_owned(),
                path: d.field_path.unwrap_or_default().join("."),
                text: line.get(start..end).unwrap_or("").to_owned(),
                at: (
                    d.range.start.line,
                    d.range.start.character,
                    d.range.end.character,
                ),
            }
        })
        .collect();
    out.sort();
    out
}

/// The (line, start column, end column) of the `nth` `needle` in `source`.
fn at(source: &str, needle: &str, nth: usize) -> (u32, u32, u32) {
    let offset = source.match_indices(needle).nth(nth).unwrap().0;
    let line = source[..offset].matches('\n').count();
    let column = offset - source[..offset].rfind('\n').map_or(0, |i| i + 1);
    (line as u32, column as u32, (column + needle.len()) as u32)
}

fn found(code: &str, severity: &str, path: &str, text: &str, at: (u32, u32, u32)) -> Found {
    Found {
        code: code.to_owned(),
        severity: severity.to_owned(),
        path: format!("{BLOCK}.{path}"),
        text: text.to_owned(),
        at,
    }
}

#[test]
fn a_clean_block_has_no_finding() {
    let source = rule(&block(
        PROCESS,
        &[
            ["selection", "Image", "[endswith]", "'\\whoami.exe'"],
            ["selection", "CommandLine", "[contains, all]", "[a, b]"],
            ["filter", "User", "", "SYSTEM"],
        ],
        "selection and not filter",
    ));
    assert_eq!(sigma(&source), []);
}

/// #4286's review: a datetime `created` or `modified`, which the rule's schema accepts, is sent
/// as its day, so the Sigma engine finds nothing in its `date` or `modified`.
#[test]
fn a_datetime_created_or_modified_is_no_finding() {
    for dates in [
        "  created: 2026-01-01T10:00:00Z\n  modified: 2026-01-02 10:00:00\n",
        "  created: 2026-01-01\n",
        "  created: ''\n",
    ] {
        let source = rule(&block(
            PROCESS,
            &[["selection", "Image", "", "x.exe"]],
            "selection",
        ))
        .replace("  author: Me\n", &format!("  author: Me\n{dates}"));
        assert_eq!(sigma(&source), [], "{dates:?}");
    }
}

#[test]
fn a_condition_names_a_selection_the_block_lacks() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "[endswith]", "cmd.exe"]],
        "selection and not filter",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_unknown_identifier",
            "error",
            "condition",
            "filter",
            at(&source, "filter", 0)
        )]
    );
}

#[test]
fn a_pattern_that_matches_no_selection_is_reported_on_the_condition() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "", "cmd.exe"]],
        "selection and not 1 of filter_*",
    ));
    let found = sigma(&source);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "sigma_pattern_matches_none");
    assert_eq!(found[0].path, format!("{BLOCK}.condition"));
    assert_eq!(found[0].severity, "error");
    assert!(found[0].text.contains("filter_*"), "{found:?}");
}

#[test]
fn an_unknown_modifier_is_reported_on_that_modifier() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "[contains, contians]", "cmd.exe"]],
        "selection",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_unknown_modifier",
            "error",
            "selections.0.modifiers.1",
            "contians",
            at(&source, "contians", 0)
        )]
    );
}

#[test]
fn a_modifier_harfanglab_lacks_is_an_error_on_that_modifier() {
    let source = rule(&block(
        PROCESS,
        &[
            ["selection", "Image", "", "cmd.exe"],
            [
                "selection",
                "ParentImage",
                "\n            - neq",
                "explorer.exe",
            ],
        ],
        "selection",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_modifier_unsupported",
            "error",
            "selections.1.modifiers.0",
            "neq",
            at(&source, "neq", 0)
        )]
    );
    // Listed by HarfangLab's documentation, refused by a 6.3.25 tenant (#4196).
    let windash = rule(&block(
        PROCESS,
        &[["selection", "CommandLine", "[windash, contains]", "' -e '"]],
        "selection",
    ));
    assert_eq!(
        sigma(&windash),
        [found(
            "sigma_modifier_unsupported",
            "error",
            "selections.0.modifiers.0",
            "windash",
            at(&windash, "windash", 0)
        )]
    );
}

#[test]
fn a_field_outside_the_category_is_reported_on_its_field() {
    let source = rule(&block(
        PROCESS,
        &[
            ["selection", "Image", "", "cmd.exe"],
            ["selection", "Imagee", "[endswith]", "cmd.exe"],
        ],
        "selection",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_unknown_field",
            "warning",
            "selections.1.field",
            "Imagee",
            at(&source, "Imagee", 0)
        )]
    );
}

#[test]
fn a_category_the_product_lacks_is_reported_on_the_category() {
    let source = rule(&block(
        "      logsource:\n        category: dns\n        product: windows\n",
        &[["selection", "Image", "", "cmd.exe"]],
        "selection",
    ));
    let findings = sigma(&source);
    assert_eq!(
        findings
            .iter()
            .filter(|f| f.code == "sigma_unknown_logsource")
            .collect::<Vec<_>>(),
        [&found(
            "sigma_unknown_logsource",
            "warning",
            "logsource.category",
            "dns",
            at(&source, "dns", 0)
        )]
    );
}

#[test]
fn a_repeated_field_is_reported_on_the_second_entrys_field() {
    let source = rule(&block(
        PROCESS,
        &[
            ["selection", "Image", "", "a.exe"],
            ["selection", "Image", "", "b.exe"],
        ],
        "selection",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_duplicate_key",
            "error",
            "selections.1.field",
            "Image",
            // The second `field: Image`.
            at(&source, "Image", 1)
        )]
    );
}

/// `group` (#4204): one key in two groups of a name is two maps, not a repeat; twice in one group
/// it is, and is reported on the second entry's `field`, as without groups.
#[test]
fn a_repeated_field_in_one_group_is_reported_and_in_two_groups_is_not() {
    let grouped = |groups: [&str; 3]| {
        let text = block(
            PROCESS,
            &[
                ["selection", "Image", "", "a.exe"],
                ["selection", "Image", "", "b.exe"],
                ["selection", "User", "", "u"],
            ],
            "selection",
        );
        let mut at = 0;
        let mut out = String::new();
        for line in text.split_inclusive('\n') {
            out.push_str(line);
            if line.starts_with("        - name: ") {
                out.push_str(&format!("          group: {}\n", groups[at]));
                at += 1;
            }
        }
        rule(&out)
    };
    assert_eq!(sigma(&grouped(["a", "b", "a"])), []);
    let source = grouped(["a", "a", "b"]);
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_duplicate_key",
            "error",
            "selections.1.field",
            "Image",
            at(&source, "Image", 1)
        )]
    );
}

#[test]
fn the_same_field_with_other_modifiers_is_a_second_key() {
    let source = rule(&block(
        PROCESS,
        &[
            ["selection", "Image", "", "a.exe"],
            ["selection", "Image", "[endswith]", "b.exe"],
        ],
        "selection",
    ));
    assert_eq!(sigma(&source), []);
}

#[test]
fn an_unused_selection_is_reported_on_the_first_entry_of_its_name() {
    let source = rule(&block(
        PROCESS,
        &[
            ["selection", "Image", "", "a.exe"],
            ["filter", "User", "", "SYSTEM"],
            ["filter", "ParentImage", "", "cmd.exe"],
        ],
        "selection",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_unused_identifier",
            "warning",
            "selections.1.name",
            "filter",
            at(&source, "filter", 0)
        )]
    );
}

#[test]
fn a_value_is_reported_on_its_item() {
    let source = rule(&block(
        PROCESS
            .replace("process_creation", "network_connection")
            .as_str(),
        &[[
            "selection",
            "DestinationIp",
            "[cidr]",
            "\n            - 10.0.0.0/8\n            - 10.0.0.300/8",
        ]],
        "selection",
    ));
    assert_eq!(
        sigma(&source),
        [found(
            "sigma_invalid_cidr",
            "error",
            "selections.0.value.1",
            "10.0.0.300/8",
            at(&source, "10.0.0.300/8", 0)
        )]
    );
}

/// An unquoted version is a number in the rule as in a `.sigma` file: `3.10` is the float `3.1`,
/// which a deploy would send, so it is a warning on that value; a quoted one is a version (#4303).
/// `version` alone the tenant refuses: an error on that modifier (#4196).
#[test]
fn an_unquoted_version_is_a_warning_on_its_value() {
    let source = |value: &str| {
        rule(&block(
            PROCESS,
            &[["selection", "AgentVersion", "[gte, version]", value]],
            "selection",
        ))
    };
    let unquoted = source("3.10");
    assert_eq!(
        sigma(&unquoted),
        [found(
            "sigma_modifier_combination",
            "warning",
            "selections.0.value",
            "3.10",
            at(&unquoted, "3.10", 0)
        )]
    );
    for value in ["'3.10'", "\"3.2.1\"", "3.2.1"] {
        assert_eq!(sigma(&source(value)), [], "{value}");
    }
    let alone = rule(&block(
        PROCESS,
        &[["selection", "AgentVersion", "[version]", "'3.10'"]],
        "selection",
    ));
    assert_eq!(
        sigma(&alone),
        [found(
            "sigma_modifier_combination",
            "error",
            "selections.0.modifiers.0",
            "version",
            at(&alone, "version", 0)
        )]
    );
}

#[test]
fn a_count_is_an_error_and_another_aggregation_a_warning_on_the_condition() {
    for (condition, severity) in [
        ("selection | count() > 5", "error"),
        ("selection | count(Image) by User > 5", "error"),
        ("selection | max(Size) > 5", "warning"),
    ] {
        let source = rule(&block(
            PROCESS,
            &[["selection", "Image", "", "a.exe"]],
            condition,
        ));
        let found = sigma(&source);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].code, "sigma_aggregation");
        assert_eq!(found[0].severity, severity, "{condition}");
        assert_eq!(found[0].path, format!("{BLOCK}.condition"));
    }
}

#[test]
fn a_quoted_value_with_escapes_maps_onto_the_file() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "[re]", "'(unclosed\\'"]],
        "selection",
    ));
    let found = sigma(&source);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].code, "sigma_invalid_regex");
    assert_eq!(found[0].path, format!("{BLOCK}.selections.0.value"));
    assert!(source.contains(&found[0].text), "{found:?}");
}

#[test]
fn a_block_deploy_cannot_read_is_left_to_the_schema_check() {
    // No `field`: the model reports it, and the engine reads no document.
    let source = rule(
        "      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: selection\n          value: a\n      condition: selection\n",
    );
    assert_eq!(sigma(&source), []);
}

#[test]
fn a_condition_that_does_not_parse_is_reported_on_the_condition() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "", "a.exe"]],
        "selection and",
    ));
    let findings = sigma(&source);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0].code, "sigma_parse_error");
    assert_eq!(findings[0].severity, "error");
    assert_eq!(findings[0].path, format!("{BLOCK}.condition"));
    // On the condition's own bytes, never on text deploy writes.
    assert!(
        "selection and".contains(findings[0].text.as_str()),
        "{findings:?}"
    );
    assert_eq!(findings[0].at.0, at(&source, "selection and", 0).0);
}

/// The engine's tokens colour the block's own text, and the rule's own fields stay Tide's.
#[test]
fn the_blocks_text_is_coloured_by_the_sigma_engine() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "[endswith]", "'\\whoami.exe'"]],
        "selection and not 1 of filter*",
    ));
    let tokens = analyze(AnalyzeInput {
        path: "objects/rules/whoami.yaml",
        source: &source,
        elastic_tenants: &[],
    })
    .tokens;
    let capture = |needle: &str, nth: usize| -> Vec<String> {
        let start = source.match_indices(needle).nth(nth).unwrap().0;
        tokens
            .iter()
            .filter(|t| t.span.start == start && t.span.end == start + needle.len())
            .map(|t| t.capture.clone())
            .collect()
    };
    // The condition's words, and a modifier, as Sigma's captures.
    assert_eq!(capture("not", 0), ["keyword"]);
    assert_eq!(capture("endswith", 0), ["function"]);
    // No token overlaps another: the YAML highlighter leaves the block's text to the engine.
    let mut sorted: Vec<_> = tokens.iter().map(|t| (t.span.start, t.span.end)).collect();
    sorted.sort_unstable();
    for pair in sorted.windows(2) {
        assert!(pair[0].1 <= pair[1].0, "{pair:?}");
    }
    // The rule's `name` is the YAML highlighter's alone: one token, a string.
    let name = source.find("Whoami").unwrap();
    let on_name: Vec<_> = tokens
        .iter()
        .filter(|t| t.span.start <= name && name < t.span.end)
        .collect();
    assert_eq!(on_name.len(), 1, "{on_name:?}");
    assert_eq!(on_name[0].capture, "string");
}

/// The block's `tags` are Sigma's tags in the document deploy sends, so a tag the Sigma
/// specification refuses (no `namespace.`) is the engine's `sigma_attribute_type` on that tag's
/// own bytes, whatever else deploy writes (sigma-1.0 lists it for both dialects; the platform
/// model accepts any string, which is for the specification to settle: the finding's severity is
/// not asserted here).
#[test]
fn a_tag_without_a_namespace_is_reported_on_that_tag() {
    let source = rule(&block(
        PROCESS,
        &[["selection", "Image", "[endswith]", "'\\whoami.exe'"]],
        "selection",
    ))
    .replace(
        "- attack.execution",
        "- attack.execution\n      - ransomware\n      - cve.2024-1234\n      - Some_Tag",
    );
    let found: Vec<_> = sigma(&source)
        .into_iter()
        .map(|f| (f.code, f.path, f.text, f.at))
        .collect();
    assert_eq!(
        found,
        [
            (
                "sigma_attribute_type".to_owned(),
                "configurations.harfanglab.tags.1".to_owned(),
                "ransomware".to_owned(),
                at(&source, "ransomware", 0),
            ),
            (
                "sigma_attribute_type".to_owned(),
                "configurations.harfanglab.tags.3".to_owned(),
                "Some_Tag".to_owned(),
                at(&source, "Some_Tag", 0),
            ),
        ]
    );
}
