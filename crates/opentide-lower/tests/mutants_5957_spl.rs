//! SPL: what a call lowers to where the code of a function decides on its arguments (#5957).

use opentide_lower::spl::{Context, lower};

/// The module of a search that is lowered without giving up, without where its parts are.
fn module(search: &str) -> String {
    let lowered = lower(search, &Context::default()).unwrap_or_else(|e| panic!("{search}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{search}");
    let written = lowered.module.write();
    let mut parts = written.split(",\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        out.push_str(part.split_once(']').map_or("", |(_, after)| after));
    }
    out
}

/// What the last `eval` of a search sets.
fn set(expression: &str) -> String {
    module(&format!("index=a | eval r={expression}"))
        .split_once(r#""set":[["r","#)
        .map(|(_, after)| after.to_owned())
        .unwrap_or_default()
}

fn boxed(expression: &str, name: &str) -> bool {
    set(expression).starts_with(&format!(r#"{{"box":"{name}""#))
}

/// A module has 64 levels, so a call of more than 44 is a box.
#[test]
fn a_call_is_a_box_from_the_level_past_the_deepest() {
    let nested = |calls: usize| format!("{}x{}", "abs(".repeat(calls), ")".repeat(calls));
    // 21 calls are 44 levels, which is the deepest that stays.
    assert!(!set(&nested(21)).contains(r#""box""#));
    assert!(boxed(&nested(22), "abs"));
}

#[test]
fn a_box_is_a_test_where_the_profile_says_that_the_function_gives_a_boolean() {
    assert!(set("isjson(a)").starts_with(r#"{"bool":{"truth":{"box":"isjson""#));
    assert!(boxed("pow(a,2)", "pow"));
}

#[test]
fn a_row_that_gives_a_number_is_no_text() {
    let of = module("index=a | where isint(abs(x))");
    assert!(of.contains(r#""truth":{"box":"isint""#), "{of}");
}

#[test]
fn mvfilter_is_lowered_where_its_condition_reads_one_field() {
    assert!(set("mvfilter(a>1 AND a<5)").contains(r#""call":"list_filter""#));
    assert!(boxed("mvfilter(a>1 AND b<5)", "mvfilter"));
}

/// A pattern that is a constant without being written as a text is still the pattern.
#[test]
fn like_takes_a_pattern_that_is_a_constant() {
    let of = set(r#"like(a, +"x%")"#);
    assert!(
        of.contains(r#""op":"glob","values":[{"const":"x%"}]"#),
        "{of}"
    );
}

#[test]
fn isint_of_a_computed_number_that_may_be_no_whole_one_is_a_box() {
    let of = module("index=a | where isint(2.5*a)");
    assert!(of.contains(r#""truth":{"box":"isint""#), "{of}");
    let whole = module("index=a | where isint(round(a))");
    assert!(whole.contains(r#""present":{"call":"cast""#), "{whole}");
}

#[test]
fn mvindex_of_a_range_is_a_slice_from_either_end() {
    // One value.
    assert!(
        set("mvindex(a,2,2)")
            .contains(r#"{"call":"slice","args":[{"field":"a"},{"const":2},{"const":1}]}"#)
    );
    // The end before the start.
    assert!(boxed("mvindex(a,3,1)", "mvindex"));
    // To the last value: no count.
    assert!(
        set("mvindex(a,1,-1)").contains(r#"{"call":"slice","args":[{"field":"a"},{"const":1}]}"#)
    );
    // To the one before the last: cut to there, then from the start.
    let head = r#"{"call":"slice","args":[{"field":"a"},{"const":0},{"call":"subtract","args":[{"call":"size","args":[{"field":"a"}]},{"const":1}]}]}"#;
    assert!(set("mvindex(a,1,-2)").contains(&format!(
        r#"{{"call":"slice","args":[{head},{{"const":1}}]}}"#
    )));
    // Both from the end: the last two of what is cut.
    assert!(set("mvindex(a,-3,-2)").contains(&format!(
        r#"{{"call":"slice","args":[{head},{{"const":-2}}]}}"#
    )));
}

#[test]
fn mvzip_takes_one_delimiter_and_no_more() {
    let delimited = set(r#"mvzip(a,b,";")"#);
    assert!(
        delimited.contains(r#"[{"element":"it"},{"const":";"}]"#),
        "{delimited}"
    );
    assert!(boxed("mvzip(a,b,c,d)", "mvzip"));
}

#[test]
fn a_number_function_with_an_argument_too_many_or_too_few_is_a_box() {
    assert!(boxed("round(a,2,3)", "round"));
    assert!(boxed("log(a,2,3)", "log"));
    assert!(boxed("log(a,1)", "log"));
    assert!(boxed("min()", "min"));
}

/// A count and a place in a list are whole numbers.
#[test]
fn isint_of_a_count_or_a_place_asks_only_whether_it_is_there() {
    for of in ["ceil(x)", r#"mvfind(x, "a")"#] {
        let made = module(&format!("index=a | where isint({of})"));
        assert!(made.contains(r#""present":{"call":"cast""#), "{made}");
    }
}

/// `\1` is a group and a dollar sign is one; a `\` before another character stays.
#[test]
fn sed_writes_its_groups_and_dollar_signs_as_the_module_does() {
    let of = module(r#"index=a | rex field=x mode=sed "s/(a)b/\1$x\n/""#);
    assert!(of.contains(r#"{"const":"${1}$$x\\n"}"#), "{of}");
}
