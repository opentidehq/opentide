//! A parenthesis glued to an alias is part of its name, so the name is a
//! variable; a call elsewhere is a function. A search's comparison is an
//! operator, however loosely it is spelt.

use opentide_spl::analyze;

fn capture_of(src: &str, text: &str, nth: usize) -> Option<String> {
    analyze(src)
        .tokens
        .iter()
        .filter(|t| src.get(t.span.start..t.span.end) == Some(text))
        .nth(nth)
        .map(|t| t.capture.clone())
}

#[test]
fn an_alias_after_as_is_a_variable() {
    let src = "| stats values(x) as aceFlags(inheritance) by user";
    assert_eq!(capture_of(src, "aceFlags", 0).as_deref(), Some("variable"));
}

#[test]
fn a_call_that_no_as_precedes_is_a_function() {
    // A name the catalog does not know, so only the tree decides its capture.
    for src in [
        "| eval x=zzcustom(a)",
        "| stats values(x) as y zzcustom(a)",
        "| stats values(x) as y, zzcustom(a)",
    ] {
        assert_eq!(
            capture_of(src, "zzcustom", 0).as_deref(),
            Some("function"),
            "{src}"
        );
    }
}

#[test]
fn every_comparison_of_a_search_is_an_operator() {
    // `spl_search_operator` reports the last five: Splunk reads them, so they
    // are operators all the same (#4337).
    for op in [
        "=", "!=", "<", ">", "<=", ">=", "==", "=<", "=>", "<>", "!~",
    ] {
        for src in [
            format!("index=main status{op}200"),
            format!("index=main status {op} 200"),
        ] {
            assert_eq!(
                capture_of(&src, op, usize::from(op == "=")).as_deref(),
                Some("operator"),
                "{src}"
            );
        }
    }
}

#[test]
fn only_rex_s_field_option_is_a_keyword_of_its_own() {
    let src = r#"| rex field=_raw max_match=2 "(?<a>.)""#;
    assert_eq!(capture_of(src, "field", 0), None);
    assert_eq!(capture_of(src, "max_match", 0).as_deref(), Some("property"));
}
