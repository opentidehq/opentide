//! `cargo xtask verify --compare`'s reading of a run and its comparisons (#4116).

use std::collections::BTreeMap;
use xtask_verus::compare::{
    Counts, Plan, callsite_lines_erased, disagreements, item_differences, items_of, parse_results,
};

fn counts(verified: u64, errors: u64) -> Counts {
    Counts { verified, errors }
}

#[test]
fn a_results_line_is_read_among_the_cargo_output() {
    let output =
        "   Compiling vstd v0.0.0\nverification results:: 12 verified, 0 errors\nverify: done\n";
    assert_eq!(parse_results(output).unwrap(), counts(12, 0));
    assert_eq!(
        parse_results("verification results:: 3 verified, 2 errors\n").unwrap(),
        counts(3, 2)
    );
}

#[test]
fn the_lines_of_every_target_are_added_and_a_missing_one_is_an_error() {
    assert!(parse_results("nothing here\n").is_err());
    // A package with a library and a binary prints a line for each target.
    assert_eq!(
        parse_results(
            "verification results:: 1 verified, 0 errors\nverification results:: 2 verified, 1 errors\n"
        )
        .unwrap(),
        counts(3, 1)
    );
    assert!(parse_results("verification results:: many verified, 0 errors\n").is_err());
    assert!(parse_results("verification results:: 1 checked, 0 errors\n").is_err());
}

fn map(rows: &[(&str, Counts)]) -> BTreeMap<String, Counts> {
    rows.iter()
        .map(|(name, c)| ((*name).to_string(), *c))
        .collect()
}

#[test]
fn the_same_counts_agree_and_a_changed_one_is_named() {
    let before = map(&[("a", counts(12, 0)), ("b", counts(40, 0))]);
    assert!(disagreements(&before, &before.clone()).is_empty());
    let after = map(&[("a", counts(11, 0)), ("b", counts(40, 0))]);
    let problems = disagreements(&before, &after);
    assert_eq!(problems.len(), 1);
    assert!(
        problems[0].starts_with("a: 12 verified, 0 errors before; 11 verified"),
        "{problems:?}"
    );
}

#[test]
fn a_crate_on_one_side_only_and_an_error_count_fail() {
    let before = map(&[("a", counts(1, 0))]);
    assert_eq!(disagreements(&before, &map(&[])).len(), 1);
    assert_eq!(disagreements(&map(&[]), &before).len(), 1);
    // Equal counts with errors are still failures.
    let broken = map(&[("a", counts(1, 1))]);
    assert_eq!(disagreements(&broken, &broken.clone()).len(), 1);
}

#[test]
fn an_impl_split_in_two_and_reordered_items_read_as_the_same_crate() {
    let before = items_of(
        "fn a() -> u8 { 1 }\nstruct S;\nimpl S { fn x(&self) {} fn y(&self) {} }\nmod m { fn z() {} }\n",
    )
    .unwrap();
    let after = items_of(
        "mod m { fn z() {} }\nimpl S { fn y(&self) {} }\nstruct S;\nimpl S { fn x(&self) {} }\nfn a() -> u8 { 1 }\n",
    )
    .unwrap();
    assert_eq!(item_differences(&before, &after), Vec::<String>::new());
}

#[test]
fn a_changed_body_or_a_lost_item_is_named() {
    let before = items_of("fn a() -> u8 { 1 }\nfn b() {}\n").unwrap();
    let after = items_of("fn a() -> u8 { 2 }\n").unwrap();
    let differences = item_differences(&before, &after);
    assert_eq!(differences.len(), 3, "{differences:?}");
    assert!(
        differences
            .iter()
            .any(|d| d.starts_with("only before: fn a"))
    );
    assert!(
        differences
            .iter()
            .any(|d| d.starts_with("only after: fn a"))
    );
    assert!(
        differences
            .iter()
            .any(|d| d.starts_with("only before: fn b"))
    );
}

#[test]
fn trait_impls_with_the_same_methods_agree() {
    let before = items_of("impl core::fmt::Debug for S { fn fmt(&self) {} }\n").unwrap();
    let after = items_of("impl core::fmt::Debug for S {\n    fn fmt(&self) {}\n}\n").unwrap();
    assert!(item_differences(&before, &after).is_empty());
}

#[test]
fn a_doc_comment_written_another_way_is_not_a_difference_but_code_is() {
    let before = "#[doc = \" It\\'s here.\"] pub fn f() -> u8 { 1 }\n\
                  struct S;\n\
                  #[doc = \" The impl.\"] impl S { #[doc = \" A method.\"] fn g(&self) -> u8 { 2 } }\n";
    let after = "#[doc = \" It's here.\"] pub fn f() -> u8 { 1 }\n\
                 struct S;\n\
                 impl S { fn g(&self) -> u8 { 2 } }\n";
    let (before, after) = (items_of(before).unwrap(), items_of(after).unwrap());
    assert_eq!(item_differences(&before, &after), Vec::<String>::new());

    let changed =
        items_of("pub fn f() -> u8 { 3 }\nstruct S;\nimpl S { fn g(&self) -> u8 { 2 } }\n")
            .unwrap();
    assert!(!item_differences(&before, &changed).is_empty());
}

#[test]
fn what_a_proof_erases_to_is_not_a_difference_but_a_real_statement_is() {
    // A normal build leaves `{}` where a proof block stood; the attribute form leaves nothing.
    let before =
        items_of("fn f(a: u8) -> u8 { { } let b = a + 1; { }; if a > 0 { { } b } else { a } }\n")
            .unwrap();
    let after =
        items_of("fn f(a: u8) -> u8 { let b = a + 1; if a > 0 { b } else { a } }\n").unwrap();
    assert_eq!(item_differences(&before, &after), Vec::<String>::new());

    // A block that does something is code, and a lost one is named.
    let kept =
        items_of("fn f(a: u8) -> u8 { { g(); } let b = a + 1; if a > 0 { b } else { a } }\n")
            .unwrap();
    assert!(!item_differences(&kept, &after).is_empty());
}

#[test]
fn lint_levels_and_a_semicolon_after_a_loop_are_not_differences() {
    let before = items_of(
        "#[expect(clippy::too_many_lines, reason = \"a [bracket] and a \\\"quote\\\"\")] fn f() { let mut i = 0; while i < 3 { i += 1; }; }\n",
    )
    .unwrap();
    let after = items_of("fn f() { let mut i = 0; while i < 3 { i += 1; } }\n").unwrap();
    assert_eq!(item_differences(&before, &after), Vec::<String>::new());

    // Another attribute is part of the item.
    let inline = items_of("#[inline] fn f() { let mut i = 0; while i < 3 { i += 1; } }\n").unwrap();
    assert!(!item_differences(&inline, &after).is_empty());
}

#[test]
fn a_difference_shows_where_two_items_part() {
    let before = items_of("fn long_enough_name_to_pair_them_up_here() -> u8 { 1 + 2 }\n").unwrap();
    let after = items_of("fn long_enough_name_to_pair_them_up_here() -> u8 { 1 - 2 }\n").unwrap();
    let found = item_differences(&before, &after);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("differs:"), "{found:?}");
    assert!(found[0].contains("before: ...+ 2"), "{found:?}");
    assert!(found[0].contains("after:  ...- 2"), "{found:?}");
}

#[test]
fn a_difference_shows_the_eighty_characters_before_the_two_items_part() {
    let name = format!("{}{}", "a".repeat(10), "b".repeat(70));
    let items = |sum: &str| items_of(&format!("fn {name}() -> u8 {{ {sum} }}\n")).unwrap();
    let shared = format!("{} () -> u8 {{ 1 ", "b".repeat(66));
    assert_eq!(
        item_differences(&items("1 + 2"), &items("1 - 2")),
        [format!(
            "differs: ...{shared}\n      before: ...+ 2 }}\n      after:  ...- 2 }}"
        )]
    );
}

#[test]
fn each_method_of_an_impl_is_counted() {
    let items =
        items_of("struct S;\nimpl S { fn g() {} }\nimpl S { fn g() {} fn h() {} }\n").unwrap();
    let mut counts: Vec<_> = items.values().copied().collect();
    counts.sort_unstable();
    assert_eq!(counts, [1, 1, 2]);
}

#[test]
fn braces_that_do_more_than_group_are_a_difference() {
    let plain = items_of("fn f(a: bool) { h(|| 3); }\n").unwrap();
    assert_eq!(items_of("fn f(a: bool) { h(|| { 3 }); }\n").unwrap(), plain);
    for body in ["'out: { 3 }", "#[cold] { 3 }", "{ if a { g(); } 3 }"] {
        let kept = items_of(&format!("fn f(a: bool) {{ h(|| {body}); }}\n")).unwrap();
        assert_ne!(kept, plain, "{body}");
    }
}

#[test]
fn a_semicolon_after_an_if_whose_value_is_used_is_a_difference() {
    // One branch ends in a statement and the other in a value.
    for branches in ["{ return 3; } else { 2 }", "{ 2 } else { return 3; }"] {
        let value = items_of(&format!("fn f(a: u8) -> u8 {{ if a > 1 {branches} }}\n")).unwrap();
        let unit = items_of(&format!("fn f(a: u8) -> u8 {{ if a > 1 {branches}; }}\n")).unwrap();
        assert_ne!(value, unit, "{branches}");
    }
}

#[test]
fn braces_rustfmt_puts_round_a_closure_or_an_arm_body_are_not_differences() {
    let before = items_of(
        "fn f(v: Vec<u8>, k: u8) -> String { v.get(0).map_or_else(String::new, |w| { format!(\"{w}\") }) + match k { 0 => { \"a\" } _ => { \"b\" } } }\n",
    )
    .unwrap();
    let after = items_of(
        "fn f(v: Vec<u8>, k: u8) -> String { v.get(0).map_or_else(String::new, |w| format!(\"{w}\")) + match k { 0 => \"a\", _ => \"b\" } }\n",
    )
    .unwrap();
    assert_eq!(item_differences(&before, &after), Vec::<String>::new());

    // A block with a statement before its value is not just braces.
    let work = items_of(
        "fn f(v: Vec<u8>, k: u8) -> String { v.get(0).map_or_else(String::new, |w| { g(); format!(\"{w}\") }) + match k { 0 => \"a\", _ => \"b\" } }\n",
    )
    .unwrap();
    assert!(!item_differences(&work, &after).is_empty());
}

#[test]
fn a_semicolon_where_a_proof_statement_stood_and_an_empty_inherent_impl_are_not_differences() {
    let before = items_of("struct S;\nimpl S { fn g(&self) -> u8 { let x = 1; x } }\n").unwrap();
    let after = items_of("struct S;\nimpl S { fn g(&self) -> u8 { let x = 1; ; x } }\nimpl S {}\n")
        .unwrap();
    assert!(item_differences(&before, &after).is_empty());
    // An empty trait impl is a statement about the type: it is kept.
    let marker = items_of("struct S;\nimpl Copy for S {}\n").unwrap();
    let none = items_of("struct S;\n").unwrap();
    assert!(!item_differences(&none, &marker).is_empty());
}

#[test]
fn a_semicolon_after_a_block_like_statement_is_not_a_difference() {
    let before = items_of(
        "fn f(a: u8) -> u8 { if a > 1 { g(); } else { h(); } let b = a; match b { 1 => { if a > 2 { g(); } } _ => {} } b }\n",
    )
    .unwrap();
    let after = items_of(
        "fn f(a: u8) -> u8 { if a > 1 { g(); } else { h(); } ; let b = a; match b { 1 => { if a > 2 { g(); } ; } _ => {} } b }\n",
    )
    .unwrap();
    assert!(item_differences(&before, &after).is_empty());
    // The value of a block ending in an `if`/`else` is not hidden by it.
    let tail = items_of("fn f(a: u8) -> u8 { if a > 1 { 1 } else { 2 } }\n").unwrap();
    let dropped = items_of("fn f(a: u8) -> u8 { if a > 1 { 1 } else { 2 }; }\n").unwrap();
    assert!(!item_differences(&tail, &dropped).is_empty());
}

#[test]
fn a_lone_semicolon_after_a_block_like_statement_is_dropped_before_the_statement_is_judged_last() {
    // `h();` stood where a proof block did, after the `match`: the `match` is
    // then last in the block, as it is in the other expansion.
    let before = items_of("fn f(a: u8) { match a { 1 => { g(); } _ => {} } ; }\n").unwrap();
    let after = items_of("fn f(a: u8) { match a { 1 => { g(); } _ => {} } ; ; }\n").unwrap();
    assert!(item_differences(&before, &after).is_empty());
}

#[test]
fn an_arm_comma_after_a_block_and_a_unit_valued_tail_if_are_not_differences() {
    let braced = items_of("fn f(a: u8) { match a { 1 => { g(); } _ => {} } }\n").unwrap();
    let comma = items_of("fn f(a: u8) { match a { 1 => { g(); }, _ => {}, } }\n").unwrap();
    assert!(item_differences(&braced, &comma).is_empty());
    // An `if` whose branches end in statements is `()`, with or without `;`.
    let tail = items_of("fn f(a: u8) { if a > 1 { g(); } else { h(); } }\n").unwrap();
    let semi = items_of("fn f(a: u8) { if a > 1 { g(); } else { h(); }; }\n").unwrap();
    assert!(item_differences(&tail, &semi).is_empty());
}

#[test]
fn the_line_of_a_tracing_event_is_not_part_of_what_a_move_must_keep() {
    let event = |line: u32| {
        format!(
            "::tracing_core::metadata::Metadata::new(\"event crates/a/src/plan.rs:{line}\",\n    \"a::plan\", ::tracing::Level::ERROR,\n    ::tracing_core::__macro_support::Option::Some(\"crates/a/src/plan.rs\"),\n    ::tracing_core::__macro_support::Option::Some({line}u32),\n    ::tracing_core::__macro_support::Option::Some(\"a::plan\"),\n    Option::Some(7u32))"
        )
    };
    assert_eq!(
        callsite_lines_erased(&event(477)),
        callsite_lines_erased(&event(1253))
    );
    // Anything else in the event is still compared.
    assert_ne!(
        callsite_lines_erased(&event(477)),
        callsite_lines_erased(&event(477).replace("ERROR", "WARN"))
    );
    assert_eq!(callsite_lines_erased("let x = 1;"), "let x = 1;");
}

#[test]
fn only_the_number_of_a_tracing_events_line_is_taken_out() {
    let event = |line: &str, rest: &str| {
        format!("Metadata::new(\"event src/a.rs:{line}\", Option::Some(\"src/a.rs\"), {rest})")
    };
    // A value with no number and a number of another type are not the line.
    let others = "Option::Some(u32), Option::Some(12u64)";
    assert_eq!(
        callsite_lines_erased(&event("7", &format!("{others}, Option::Some(7u32)"))),
        event("0", &format!("{others}, Option::Some(0u32)"))
    );
}

#[test]
fn a_bracket_inside_a_documentation_string_does_not_end_its_attribute() {
    let plain = items_of("fn f() {}\n").unwrap();
    assert_eq!(items_of("#[doc = \"a ] b\"]\nfn f() {}\n").unwrap(), plain);
    assert_eq!(
        items_of("#[doc = \"a \\\" ] b\"]\nfn f() {}\n").unwrap(),
        plain
    );
}

#[test]
fn a_module_declared_without_a_body_is_an_item_of_its_own() {
    let items = items_of("mod a;\nmod b {\n    fn f() {}\n}\n").unwrap();
    assert_eq!(items.values().sum::<usize>(), 2, "{items:?}");
    assert!(items.keys().any(|key| key.starts_with("b::")), "{items:?}");
    assert!(
        items.keys().any(|key| key.starts_with("mod a")),
        "{items:?}"
    );
}

#[test]
fn an_event_name_with_no_line_after_its_colon_is_kept() {
    for name in ["src/a.rs:", ":", "src/a.rs:x1", "nocolon"] {
        let text = format!(
            "Metadata::new(\"event {name}\", \"t\", Level::ERROR, Option::Some(\"src/a.rs\"), Option::Some(12u32))"
        );
        assert_eq!(callsite_lines_erased(&text), text, "{name}");
    }
    assert_eq!(
        callsite_lines_erased(
            "Metadata::new(\"event src/a.rs:7\", Option::Some(\"src/a.rs\"), Option::Some(7u32))"
        ),
        "Metadata::new(\"event src/a.rs:0\", Option::Some(\"src/a.rs\"), Option::Some(0u32))"
    );
}

#[test]
fn a_rev_that_is_no_commit_stops_the_comparison() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(manifest.join("../verus.toml")).unwrap();
    let pin = xtask_verus::pin::Pin::parse(&text).unwrap();
    let target = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("compare-no-commit");
    let plan = Plan {
        root: manifest,
        target: &target,
        pin: &pin,
        crates: &["opentide-core"],
        rev: "refs/heads/no-such-branch-of-compare-tests",
        erased: false,
    };
    let error = xtask_verus::compare::run(&plan).unwrap_err();
    assert!(error.to_string().contains("is not a commit"), "{error:#}");
}
