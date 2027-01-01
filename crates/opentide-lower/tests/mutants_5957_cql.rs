//! CQL: the calls that are not proved, and what a stage says of itself (#5957).

use opentide_lower::cql::{Definitions, lower};

/// The module of a query that is lowered without giving up, without where its parts are.
fn module(query: &str) -> String {
    let lowered =
        lower(query, &Definitions::default()).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    let written = lowered.module.write();
    let mut parts = written.split(",\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        out.push_str(part.split_once(']').map_or("", |(_, after)| after));
    }
    out
}

/// A call with a parameter twice is the vendor's; its column is a number where the function's
/// name says so.
#[test]
fn a_vendors_call_is_a_number_where_the_name_says_so() {
    let compared = |call: &str| module(&format!("x := 1 | x := {call} | test(x == c)"));
    for call in ["math:cosh(field=a, field=b)", "hash(field=a, field=b)"] {
        let of = compared(call);
        assert!(of.contains(r#""as":"number","written":"==""#), "{of}");
    }
    let of = compared("unknown:thing(field=a, field=b)");
    assert!(of.contains(r#""id":"cql:expression_equality""#), "{of}");
}

/// A call stands one deeper than what holds it, and the next one beside it no deeper.
#[test]
fn calls_beside_each_other_are_no_deeper_than_one() {
    let calls: Vec<String> = (0..25).map(|i| format!("unknown:thing(a{i})")).collect();
    let of = module(&format!("y := concat([{}])", calls.join(", ")));
    assert_eq!(of.matches(r#""box":"unknown:thing""#).count(), 25, "{of}");
}

#[test]
fn a_call_whose_as_is_no_name_is_left_to_the_vendor() {
    let of = module(r#"shannonEntropy(a, as="")"#);
    assert!(of.contains(r#""box":"cql""#), "{of}");
}

#[test]
fn a_quoted_name_of_a_field_parameter_reads_the_field() {
    let of = module(r#"parseTimestamp(field="ts", format=seconds)"#);
    assert!(
        of.contains(r#"{"present":{"call":"cast","args":[{"field":"ts"}],"to":"real"}}"#),
        "{of}"
    );
}

/// A stage of which only the text is known carries that text.
#[test]
fn a_box_of_a_whole_stage_holds_its_text() {
    let of = module("b=1 | case { a=1 | stats(count()) ; * }");
    assert!(
        of.contains(r#""args":[{"const":"case { a=1 | stats(count()) ; * }"}]"#),
        "{of}"
    );
}

/// A stage that adds many plans at once gets a name of its own.
#[test]
fn a_plan_that_a_stage_makes_deep_is_named_after_the_stage() {
    let filters: Vec<String> = (0..13).map(|i| format!("f{i}=*")).collect();
    let of = module(&format!(
        "{} | timeChart(a, function=sum(b), span=1h)",
        filters.join(" | ")
    ));
    assert!(of.contains(r#""stage::"#), "{of}");
}
