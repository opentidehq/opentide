//! Kusto: what each aggregate reads and gives, which `let`s are tables, and where a `let` of a
//! function is made.

use opentide_kql::Dialect;
use opentide_lower::kql::lower;

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered = lower(query, Dialect::Sentinel).unwrap_or_else(|e| panic!("{query}: {e}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// Whether the call of this name is left as a box.
fn boxed(query: &str, name: &str) -> bool {
    module(query).contains(&format!(r#"{{"box":"{name}""#))
}

#[test]
fn a_count_reads_no_more_than_it_has() {
    let rows = module("T | summarize countif()");
    assert!(rows.contains(r#""agg":"count","at""#), "{rows}");
    let of = module("T | summarize count(a)");
    // It counts rows: Kusto counts those where `a` is null too.
    assert!(of.contains(r#""agg":"count","at""#), "{of}");
    assert!(!boxed("T | summarize sumif(a)", "sumif"));
    assert!(boxed("T | summarize count(a, b)", "count"));
    assert!(!boxed("T | summarize percentile(a, 50)", "percentile"));
}

/// The accuracy of `dcount()` is a literal, or a name of a whole number with no parentheses.
#[test]
fn the_accuracy_of_dcount_is_a_literal_or_the_name_of_one() {
    let odd = |accuracy: &str| {
        boxed(
            &format!("let x = 2; T | summarize dcount(a, {accuracy})"),
            "dcount",
        )
    };
    assert!(!odd("2"));
    assert!(!odd("x"));
    assert!(odd("(x)"));
    assert!(odd("y"));
    assert!(odd("a + 1"));
    assert!(odd("tolong(2)"));
}

#[test]
fn each_accuracy_of_dcount_says_how_far_off_it_usually_is() {
    for (accuracy, typical) in [
        ("0", "1.6"),
        ("1", "0.8"),
        ("2", "0.4"),
        ("3", "0.28"),
        ("4", "0.2"),
    ] {
        let made = module(&format!("T | summarize dcount(a, {accuracy})"));
        let says = format!(r#""estimate":{{"typical":{typical}}}"#);
        assert!(made.contains(&says), "{accuracy}: {made}");
    }
}

#[test]
fn a_sum_converts_only_what_may_be_of_several_types() {
    let typed = module("T | extend n = strlen(a) | summarize sum(n)");
    assert!(
        typed.contains(r#""agg":"sum","of":{"field":"n""#),
        "{typed}"
    );
}

/// A sum of whole numbers is a `long`, and a sum of anything else keeps its type.
#[test]
fn a_sum_keeps_the_type_of_what_it_adds() {
    let halved = |of: &str| {
        module(&format!(
            "T | summarize s = sum({of}) | extend d = s / 2 | project d"
        ))
    };
    assert!(halved("toreal(a)").contains(r#""result":"real""#));
    assert!(!halved("toint(a)").contains(r#""result":"real""#));
    let empty = r#""empty":0"#;
    assert!(module("T | summarize sum(a)").contains(empty));
    assert!(!module("T | summarize sum(totimespan(a))").contains(empty));
}

/// `min` passes over an empty string, which `max` need not.
#[test]
fn only_the_least_of_strings_passes_over_the_empty_one() {
    let passes = r#","empty":true},"empty":"""#;
    assert!(module("T | summarize min(tostring(a))").contains(passes));
    assert!(!module("T | summarize max(tostring(a))").contains(passes));
}

/// A string is `""` where no row gave one: of an aggregate with a condition, and of one with no
/// keys. Nothing else is read that way.
#[test]
fn a_string_of_no_row_is_empty() {
    for query in [
        "T | summarize m = max(tostring(a))",
        "T | summarize m = max(tostring(a)) by k",
        "T | summarize m = maxif(tostring(a), b) by k",
    ] {
        let made = module(query);
        assert!(made.contains(r#","empty":"""#), "{query}: {made}");
    }
    let number = module("T | summarize s = strlen(tostring(count()))");
    assert!(
        !number.contains(r#"{"call":"coalesce","args":[{"field":"agg::1""#),
        "{number}"
    );
}

#[test]
fn a_list_is_not_a_set() {
    let list = module("T | summarize make_list(a)");
    assert!(list.contains(r#""agg":"list""#), "{list}");
    let set = module("T | summarize make_set(a)");
    assert!(set.contains(r#""agg":"set""#), "{set}");
}

/// Inside an expression Kusto gives an `arg_max` as an array of what it picks, and `+ 1` of that is
/// null: neither is a value of the row.
#[test]
fn a_row_that_is_picked_inside_an_expression_is_a_box() {
    for name in ["arg_max", "arg_min"] {
        let query = format!("T | summarize x = tostring({name}(a, b))");
        assert!(boxed(&query, name), "{query}");
    }
}

/// What gives several columns: a form without what it needs is a box, and a condition is not lost.
#[test]
fn several_columns_need_what_they_are_made_of() {
    assert!(!boxed("T | summarize percentiles(a, 50)", "percentiles"));
    assert!(boxed("T | summarize percentiles(a)", "percentiles"));
    assert!(boxed("T | summarize arg_max()", "arg_max"));
    let some = module("T | summarize take_anyif(a, b > 1)");
    assert!(some.contains(r#""where":{"test""#), "{some}");
}

#[test]
fn only_the_least_compares_without_the_empty_string() {
    let passes = r#""op":"eq","values":[{"const":""}]"#;
    let least = module("T | summarize arg_min(tostring(a), b) by k");
    assert!(least.contains(passes), "{least}");
    let greatest = module("T | summarize arg_max(tostring(a), b) by k");
    assert!(!greatest.contains(passes), "{greatest}");
}

/// The columns of the older names, of `any`, and of what has no name of its own.
#[test]
fn several_columns_are_named_for_what_they_are() {
    for (query, names) in [
        ("T | summarize argmax(t, a) by k", vec!["max_t", "max_t_a"]),
        ("T | summarize argmin(t, a) by k", vec!["min_t", "min_t_a"]),
        ("T | summarize arg_max(t, a) by k", vec!["t", "a"]),
        ("T | summarize any(a, b)", vec!["any_a", "any_b"]),
        ("T | summarize take_any(a, b)", vec!["a", "b"]),
        (
            "T | project a, b | summarize any(*)",
            vec!["any_a", "any_b"],
        ),
        ("T | project a, b | summarize take_any(*)", vec!["a", "b"]),
    ] {
        let made = module(query);
        for name in names {
            let says = format!(r#""name":"{name}","agg":"first""#);
            assert!(made.contains(&says), "{query}: {made}");
        }
    }
    let one = module("T | summarize take_any(a)");
    assert!(one.contains(r#""name":"a","agg":"any""#), "{one}");
    let many = module("T | summarize percentiles(a, 5, 95)");
    assert!(many.contains(r#""name":"percentile_a_5""#), "{many}");
    assert!(many.contains(r#""name":"percentile_a_95""#), "{many}");
}

/// A `let` is a table where it reads one of the workspace, a `_CL` one, an alias of a table, or
/// a call that gives one.
#[test]
fn a_let_of_a_table_is_a_plan() {
    for (query, plan) in [
        (
            "let a = Foo_CL; T | where c in (a)",
            r#""let::a":{"node":"source""#,
        ),
        (
            "let a = SecurityEvent; T | where c in (a)",
            r#""let::a":{"node":"source""#,
        ),
        (
            "let a = Foo_CL; let b = a; T | where c in (b)",
            r#""let::b":{"node":"ref","plan":"let::a""#,
        ),
        (
            "let x = _GetWatchlist('w'); T | where c in (x)",
            r#""let::x":{"node":"reference""#,
        ),
        (
            "let x = table(\"T\"); T | where c in (x)",
            r#""let::x":{"node":"source""#,
        ),
        (
            "let x = materialize(T); T | where c in (x)",
            r#""let::x":{"node":"ref""#,
        ),
        (
            "let x = external_table(\"T\"); T | where c in (x)",
            r#""let::x":{"node":"box""#,
        ),
        (
            "let x = _Im_Dns(); T | where c in (x)",
            r#""let::x":{"node":"box""#,
        ),
    ] {
        let made = module(query);
        assert!(made.contains(plan), "{query}: {made}");
    }
    // A name that stands for itself is the table of that name.
    let own = module("let T = T; print x = 1 | where x in (T)");
    assert!(own.contains(r#""let::T":{"node":"source""#), "{own}");
}

/// A `let` of a function's body is made in the expansions that it stands in, and in none that
/// are inside those: one that a function of the body reads is in the outer call only.
#[test]
fn a_let_of_a_function_is_made_in_that_function_only() {
    let made = module("let f = () { let x = T | where a == 1; let g = () { x }; g() }; f()");
    let plan = made
        .split(r#""let::x":"#)
        .nth(1)
        .and_then(|rest| rest.split(r#","main":"#).next())
        .unwrap_or_else(|| panic!("{made}"));
    assert!(plan.contains(r#""via":[{"name":"f""#), "{plan}");
    assert!(!plan.contains(r#""name":"g""#), "{plan}");
}

/// Two calls of one function make its `let`s at their own depths.
#[test]
fn each_call_of_a_function_makes_its_lets_at_its_own_depth() {
    let made = module(
        "let f = () { let x = T | where a == 1; let y = T | where b == 1; let g = () { x | union y }; g() }; \
         let h = () { f() }; f() | union h()",
    );
    for plan in [r#""let::x":"#, r#""let::y":"#] {
        let plan_of = made.split(plan).nth(1).unwrap_or_else(|| panic!("{made}"));
        let first = plan_of.split(r#""let::"#).next().unwrap_or_default();
        assert!(!first.contains(r#""name":"g""#), "{first}");
    }
}

/// Parentheses change no connective, and a list of the pairs of keys of a `join` is none.
#[test]
fn a_chain_of_one_connective_is_one_whatever_its_parentheses() {
    for query in [
        "T | where (a or b) or c",
        "T | where ((a == 1 and b == 2) and c == 3) or d == 4",
        "T | where (a == 1 or b == 2) and not(c == 1 or d == 2)",
        "T | where a and (b or (c and d))",
        "T | join (U) on (($left.a == $right.b) and ($left.c == $right.d))",
        "T | lookup (U) on (($left.a == $right.b) and ($left.c == $right.d))",
    ] {
        module(query);
    }
}

/// The `let`s of a function's body are each made in its call, and a `let` of the query that the
/// body reads is made outside of it.
#[test]
fn a_let_is_made_where_it_is_declared() {
    let made = module(
        "let f = () { let x = T | where a == 1; let y = T | where b == 1; x | union y }; f()",
    );
    for plan in [r#""let::x":"#, r#""let::y":"#] {
        let of = made.split(plan).nth(1).unwrap_or_else(|| panic!("{made}"));
        let of = of.split(r#""let::"#).next().unwrap_or_default();
        assert!(of.contains(r#""via":[{"name":"f""#), "{plan}: {made}");
    }
    for query in [
        "let t = T | where a == 1; let f = () { t }; f()",
        "let t = T | where a == 1; let f = () { let u = T | where b == 1; u | union t }; f()",
    ] {
        let made = module(query);
        let of = made
            .split(r#""let::t":"#)
            .nth(1)
            .unwrap_or_else(|| panic!("{made}"));
        let of = of.split(r#""let::"#).next().unwrap_or_default();
        let of = of.split(r#""main":"#).next().unwrap_or_default();
        assert!(!of.contains(r#""via""#), "{query}: {of}");
    }
}

/// What an ignored value reads is left out with it: the parts that stand elsewhere, and none
/// of those that it holds or that only say where a name is read.
#[test]
fn an_ignored_value_leaves_out_what_it_reads_elsewhere() {
    let left = |query: &str| {
        let lowered = lower(query, Dialect::Sentinel).unwrap();
        let mut left: Vec<String> = lowered
            .left_out
            .iter()
            .map(|one| {
                query
                    .get(one.at.start..one.at.end)
                    .unwrap_or_default()
                    .to_owned()
            })
            .collect();
        left.sort();
        left
    };
    assert_eq!(
        left("T | extend r = replace_string(s, \"\", a + 1)"),
        ["a + 1"]
    );
    let query = "let z = \"q\"; let y = strcat(a, z); T | extend r = replace_string(s, \"\", y)";
    assert_eq!(left(query), ["\"q\"", "strcat(a, z)", "y"]);
}

/// A `let` of a function's body is looked for among the `let`s of the functions that are entered,
/// and those of the query are not counted twice for it: with 400 in a body, 3974 of the query are
/// not yet too much, and 3975 are.
#[test]
fn the_lets_of_a_body_are_counted_beside_those_of_functions_only() {
    let is_one_box = |top: usize| {
        let outer: String =
            (0..top).fold(String::new(), |out, k| out + &format!("let a{k} = {k};\n"));
        let inner: String =
            (0..400).fold(String::new(), |out, k| out + &format!("let b{k} = {k}; "));
        let query = format!("{outer}let f = () {{ {inner}1 }};\nprint x = f()");
        let lowered = lower(&query, Dialect::Sentinel).unwrap();
        lowered.module.write().contains(r#""box":"kql""#)
    };
    assert!(!is_one_box(3974));
    assert!(is_one_box(3975));
}
