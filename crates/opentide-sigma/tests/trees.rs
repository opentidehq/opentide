//! The parser's trees as snapshots: a SigmaHQ detection rule, a correlation rule, a filter,
//! block scalars, flow collections, and broken inputs.

use opentide_sigma::debug_tree;

const PROCESS_CREATION: &str = r"title: Suspicious Encoded PowerShell
id: 0e95725d-7320-415d-80f7-004da920fc11
status: test
description: Detects a base64 encoded command
logsource:
    category: process_creation
    product: windows
detection:
    selection_img:
        - Image|endswith: '\powershell.exe'
        - OriginalFileName: 'PowerShell.EXE'
    selection_cli:
        CommandLine|contains|all:
            - ' -enc'
            - 'FromBase64String'
        '|re': 'a+'
    filter_main:
        ParentImage|endswith: '\sccm.exe'
    keywords:
        - 'mimikatz'
    condition: all of selection_* and not 1 of filter_* or keywords
level: high
";

#[test]
fn trees() {
    insta::assert_snapshot!("process_creation", debug_tree(PROCESS_CREATION));
    insta::assert_snapshot!(
        "correlation",
        debug_tree(
            "title: Many failed logins\ncorrelation:\n    type: event_count\n    rules:\n        - 5638f7c0-ac70-491d-8465-2a65075e0d86\n    group-by:\n        - Host\n    timespan: 1h\n    condition:\n        gte: 100\n"
        )
    );
    insta::assert_snapshot!(
        "filter",
        debug_tree(
            "title: Filter admins\nlogsource:\n    category: process_creation\n    product: windows\nfilter:\n    rules:\n        - 6f3e2987-db24-4c78-a860-b4f4095a7095 # rar\n    selection:\n        User|startswith: 'adm_'\n    condition: selection\n"
        )
    );
    insta::assert_snapshot!(
        "block_scalars",
        debug_tree(
            "description: |\n    line one\n\n    line two\ndetection:\n    selection:\n        a: b\n    condition: >-\n        selection\n        and not other\nlevel: low\n"
        )
    );
    insta::assert_snapshot!(
        "flow",
        debug_tree("detection: {selection: {EventID: [1, 2], 'A|re': x}, condition: selection}\n")
    );
    insta::assert_snapshot!(
        "multi_document",
        debug_tree("title: a\n---\ntitle: b\n...\n---\ntitle: c\n")
    );
    insta::assert_snapshot!(
        "aggregation",
        debug_tree(
            "detection:\n    s:\n        a: b\n    condition: s | count(user) by host > 5\n"
        )
    );
}

/// `AND` and `OR` between two operands are the keywords `and` and `or` are (HarfangLab's tenant
/// reads them; the standard dialect's checks refuse them): the same tree, the word kept as written.
#[test]
fn upper_case_keywords() {
    insta::assert_snapshot!(
        "upper_case_keywords",
        debug_tree("detection:\n    a:\n        x: 1\n    condition: a AND b OR c and AND\n")
    );
}

#[test]
fn broken_inputs() {
    insta::assert_snapshot!("tab", debug_tree("detection:\n\tselection: a\n"));
    insta::assert_snapshot!("unclosed_quote", debug_tree("title: 'abc\nlevel: low\n"));
    insta::assert_snapshot!("bad_indent", debug_tree("a: 1\n  b: 2\nc: 3\n"));
    insta::assert_snapshot!("unclosed_flow", debug_tree("a: [1, 2\nb: 3\n"));
    insta::assert_snapshot!(
        "bad_condition",
        debug_tree("detection:\n    s:\n        a: b\n    condition: s and (not\n")
    );
    insta::assert_snapshot!("duplicate_dash", debug_tree("- a\nb: 1\n"));
    insta::assert_snapshot!("keys_on_one_line", debug_tree("a: b: c: d\ne: 1\n"));
    insta::assert_snapshot!("explicit_key", debug_tree("? a\n: b\nc: 1\n"));
    insta::assert_snapshot!("undefined_alias", debug_tree("a: *x\nb: &y 1\nc: *y\n"));
    insta::assert_snapshot!("nested_flow_key", debug_tree("a: {{b: 1}: 2}\n"));
}
