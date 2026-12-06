//! Placing many findings or hints of one object stays linear: the object's
//! analysis and its inlay hints convert them through one line table
//! (`opentide_core::with_line_index`), never by a scan of the object from its
//! start each. The guards count the scans, not time.

use opentide_analysis::tide::{AnalyzeInput, analyze, index_object, inlay_hints};
use opentide_core::scans_from_the_start;

const RULE: &str = include_str!(
    "../../testdata/workspaces/falco/objects/rules/terminal-shell-in-container-ci-runners-excluded.yaml"
);

/// The rule with `n` more exceptions, all named as its first: each repeat is
/// Falco's "Multiple definitions of exception" finding.
fn rule_with_repeated_exceptions(n: usize) -> String {
    let one = "    - name: build_namespaces\n      fields: k8s.ns.name\n      comps: in\n      values: [ci, builds]\n";
    RULE.replacen(
        "    exceptions:\n",
        &format!("    exceptions:\n{}", one.repeat(n)),
        1,
    )
}

#[test]
fn many_exception_findings_are_placed_through_one_table() {
    let n = 300;
    let source = rule_with_repeated_exceptions(n);
    let before = scans_from_the_start();
    let result = analyze(AnalyzeInput {
        path: "objects/rules/rule.yaml",
        source: &source,
        elastic_tenants: &[],
    });
    assert_eq!(
        scans_from_the_start(),
        before,
        "a finding was placed by a scan"
    );
    let repeats = result
        .diagnostics
        .iter()
        .filter(|d| d.message.contains("Multiple definitions of exception"))
        .count();
    assert!(repeats >= n, "{repeats} repeated-exception findings");
}

#[test]
fn many_inlay_hints_are_placed_through_one_table() {
    let target = index_object("objects/rules/target.yaml", RULE).expect("the fixture indexes");
    let uuid = target.uuid.clone();
    let n = 500;
    let source = format!("name: x\nrelated:\n{}", format!("  - {uuid}\n").repeat(n));
    let before = scans_from_the_start();
    let hints = inlay_hints(&source, &[target]);
    assert_eq!(
        scans_from_the_start(),
        before,
        "a hint was placed by a scan"
    );
    assert_eq!(hints.len(), n);
    assert_eq!(hints[n - 1].position.line, u32::try_from(n + 1).unwrap());
}

/// An Elastic EQL rule whose query is a long `in` list, on ECS indices: a finding per element
/// from the engine (`eql_field_comparison`) and from ECS (an unknown field), each placed back
/// in the YAML through the query's line table (#1497: 20,000 elements took 37 s, and 87 s on ECS
/// indices, when each was placed by a scan of the query from its start).
#[test]
fn a_long_in_list_in_a_rule_is_placed_through_one_table() {
    let n = 1_000;
    let list: Vec<String> = (0..n).map(|i| format!("process.nmae{i}")).collect();
    let source = format!(
        "name: In list\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000002\n  schema: rule::1.0\nconfigurations:\n  elastic:\n    type: eql\n    index: [logs-endpoint.events.*]\n    query: |\n      process where process.name in ({})\n",
        list.join(" , ")
    );
    let before = scans_from_the_start();
    let result = analyze(AnalyzeInput {
        path: "objects/rules/rule.yaml",
        source: &source,
        elastic_tenants: &[],
    });
    assert_eq!(
        scans_from_the_start(),
        before,
        "a query's finding was placed by a scan"
    );
    let comparisons = result
        .diagnostics
        .iter()
        .filter(|d| d.code == "eql_field_comparison")
        .count();
    assert_eq!(comparisons, n, "{:?}", result.diagnostics.first());
}

/// The Tide editor requests (hover, completion, signature help) answer a byte
/// offset of a large rule without scanning it from its start: whatever they
/// place in the text goes through a line table (#2825).
#[test]
fn tide_editor_requests_do_not_scan_from_the_start() {
    use opentide_analysis::{LanguageId, MemoryWorkspace, completions, hover, signature_help};
    let source = rule_with_repeated_exceptions(300);
    let host = MemoryWorkspace {
        files: vec![("objects/rules/rule.yaml".into(), source.clone())],
    };
    let before = scans_from_the_start();
    for offset in [0, source.len() / 3, source.len() / 2, source.len()] {
        let offset = source.floor_char_boundary(offset);
        let _ = hover(&host, LanguageId::TideYaml, &source, offset);
        let _ = completions(&host, LanguageId::TideYaml, &source, offset);
        let _ = signature_help(&host, LanguageId::TideYaml, &source, offset);
    }
    assert_eq!(
        scans_from_the_start(),
        before,
        "a Tide editor request scanned the rule from its start"
    );
}

/// The name's range keeps UTF-16 columns and line counts through the table:
/// an astral character is two units, CRLF ends a line at its `\n`, and a lone
/// `\r` does not end one (the table breaks on `\n` only, as before; #2849).
#[test]
fn indexed_name_ranges_keep_utf16_columns() {
    let head = "metadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n";
    for (eol, name, line, start, end) in [("\n", "😀rule", 3, 6, 12), ("\r\n", "😀rule", 3, 6, 12)]
    {
        let source = format!("{}name: {name}{eol}", head.replace('\n', eol));
        let indexed = index_object("objects/rules/r.yaml", &source);
        let range = indexed
            .unwrap_or_else(|| panic!("{name:?} with {eol:?} indexes"))
            .name_range;
        assert_eq!(
            (
                range.start.line,
                range.start.character,
                range.end.line,
                range.end.character
            ),
            (line, start, line, end),
            "{name:?} with {eol:?}"
        );
    }
}

/// A lone `\r` is no line break for the table or the scan alike: both place
/// the offset after `a\rb` on line 0 (behaviour kept as is; #2849).
#[test]
fn a_lone_carriage_return_does_not_end_a_line() {
    let text = "a\rb\nc";
    let lines = opentide_core::LineIndex::new(text);
    for offset in 0..=text.len() {
        assert_eq!(
            lines.position(offset),
            opentide_core::offset_to_position(text, offset)
        );
    }
    assert_eq!(lines.position(3).line, 0);
}
