//! CQL's functions that read what is in a text: `parseJson()` and its names, `array:eval()` and
//! `array:reduceColumn()`, a length of time, `lowercase()`, and what a saved search may not be in a
//! `correlate()`: each is lowered or a box, and the line between is held here.

use opentide_lower::cql::{Definitions, lower};

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered =
        lower(query, &Definitions::default()).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// Whether the module of a query has a box of this name.
fn has_box(query: &str, name: &str) -> bool {
    module(query).contains(&format!("\"box\":\"{name}\""))
}

/// What `handleNull` takes: the three words, as a text or a word; anything else, or what is not one
/// text, is a box.
#[test]
fn parse_json_takes_three_words_for_a_null() {
    let query = |null: &str| format!("parseJson(handleNull={null}) | table([a])");
    for word in ["keep", "empty", "discard", "\"keep\""] {
        assert!(!has_box(&query(word), "parseJson"), "{word}");
    }
    for other in ["other", "?p", "a+1"] {
        assert!(has_box(&query(other), "parseJson"), "{other}");
    }
    assert!(!has_box("parseJson() | table([a])", "parseJson"));
    // A null that is kept and one that is emptied are not the same module.
    assert_ne!(module(&query("keep")), module(&query("empty")));
}

/// A name is read as a path of at most five keys and indices, a key before each index; what else is
/// in it is a box.
#[test]
fn parse_json_reads_a_name_as_a_path_of_keys_and_indices() {
    let boxed = |name: &str| has_box(&format!("parseJson() | table([{name}])"), "parseJson");
    for name in ["a.b.c.d.e", "a[0][1][2][3][4]", "a.b[0].c", "\"a[1]\""] {
        assert!(!boxed(name), "{name}");
    }
    for name in [
        // Six keys, and six indices.
        "a.b.c.d.e.f",
        "a[0][1][2][3][4][5]",
        // No key before an index, and an index that is not a number, or is empty.
        "[0]",
        "a[]",
        "\"a[-1]\"",
        "\"a[+1]\"",
        "\"a[x]\"",
        "\"a[ 1]\"",
        // Something after an index, and a bracket where a key is.
        "a[0]b",
        "\"a[1]]\"",
        "\"a]b[0]\"",
        "\"a]b\"",
        // No name.
        "\"\"",
    ] {
        assert!(boxed(name), "{name}");
    }
}

/// The columns that `parseJson()` makes are the names of the query that follows, one path each.
#[test]
fn parse_json_writes_a_column_for_each_name() {
    let made = module("parseJson() | table([a.b, c[1]])");
    assert!(made.contains(r#""a.b""#), "{made}");
    assert!(made.contains(r#""c[1]""#), "{made}");
}

/// `array:eval()` takes an array, what it writes and its variable: another parameter is a box.
#[test]
fn array_eval_takes_what_it_names_and_no_more() {
    // Arrays that are one column each: one that the event holds as fields also asks the
    // vendor where it is longer than what is read, the one written too, whose rest may stay.
    let query = |more: &str| {
        format!(
            r#"a := splitString(field=x, by=",") | b := splitString(field=y, by=",") | array:eval("a[]", asArray="b[]", function={{b := a*2}}{more}) | table([b])"#
        )
    };
    assert!(!has_box(&query(""), "array:eval"));
    assert!(has_box(&query(", bogus=1"), "array:eval"));
}

/// Each `array:eval()` of a pipeline is as deep as the first: a call that has returned is no level.
#[test]
fn array_eval_one_after_another_never_nests() {
    let each = r#"array:eval("a[]", function={a := a*2})"#;
    let all = vec![each; 18];
    let query = format!(
        r#"a := splitString(field=x, by=",") | {} | table([a])"#,
        all.join(" | ")
    );
    assert!(!has_box(&query, "array:eval"));
}

/// `array:reduceColumn()` folds the elements with one aggregate that gives one column.
#[test]
fn array_reduce_column_takes_one_aggregate_of_one_column() {
    let reduce = |function: &str| {
        let query = format!("array:reduceColumn(a, var=x, function={function}, as=c) | table([c])");
        has_box(&query, "array:reduceColumn")
    };
    assert!(!reduce("count(x)"));
    assert!(!reduce("[min(x)]"));
    assert!(!reduce("collect(x)"));
    // Two columns, a function that is not one, and one that gives several rows.
    assert!(reduce("[min(x), max(x)]"));
    assert!(reduce("[count(x), collect(x)]"));
    assert!(reduce("foo(x)"));
    assert!(reduce("groupBy(x)"));
    assert!(reduce("[count(x), groupBy(y)]"));
}

/// A length of time has a unit of seconds, minutes, hours, days or weeks, in any way it is written;
/// a week is seven days; none is no time.
#[test]
fn a_length_of_time_is_in_whole_units_of_at_least_one_second() {
    let within =
        |length: &str| format!("correlate(a: {{x=1}}, b: {{y=2 | k <=> a.k}}, within={length})");
    assert_eq!(module(&within("1w")), module(&within("7d")));
    assert_eq!(module(&within("1week")), module(&within("7days")));
    assert_eq!(module(&within("2weeks")), module(&within("14days")));
    assert!(!has_box(&within("1w"), "correlate"));
    for none in ["0s", "0w", "1y"] {
        assert!(has_box(&within(none), "correlate"), "{none}");
    }
}

/// `lowercase()` of values is in place; of the names of fields it is a box.
#[test]
fn lowercase_is_of_values_and_no_other() {
    assert!(!has_box(
        "lowercase(field=a, include=values) | table([a])",
        "lowercase"
    ));
    assert!(!has_box("lowercase(field=a) | table([a])", "lowercase"));
    assert!(has_box(
        "lowercase(field=a, include=names) | table([a])",
        "lowercase"
    ));
}

/// An aggregation of a `correlate()` is filters, links and one aggregate: a call of a saved search
/// in it is not.
#[test]
fn a_correlate_aggregation_has_no_call_of_a_saved_search() {
    let query = |stage: &str| {
        format!(
            "correlate(L: {{act=login}}, C: {{act=checkout | u <=> L.u}}, aggregation=[v: {{act=view | u <=> L.u | {stage} | count()}}], sequence=true) | select([L.u, v._count])"
        )
    };
    let mut definitions = Definitions::default();
    definitions
        .saved_searches
        .insert("s".to_owned(), "x=1".to_owned());
    let boxed = |stage: &str| {
        let lowered = lower(&query(stage), &definitions).unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(lowered.gave_up, None);
        lowered.module.write().contains("\"box\":\"correlate\"")
    };
    assert!(boxed("$s()"));
    assert!(!boxed("x=1"));
}

/// Each stage that adds all columns of a file has those read after it, also where a later stage
/// adds all columns of another file.
#[test]
fn two_files_of_match_each_have_the_columns_read_after_them() {
    let made =
        module("match(file=\"a.csv\", field=x) | match(file=\"b.csv\", field=y) | table([zz])");
    assert!(
        made.contains("\"name\":\"a.csv\",\"columns\":[\"x\",\"y\",\"zz\"]"),
        "{made}"
    );
    assert!(
        made.contains("\"name\":\"b.csv\",\"columns\":[\"y\",\"zz\"]"),
        "{made}"
    );
}
